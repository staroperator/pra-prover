//! Decode object records into constructor trees for the kernel.

use crate::syntax::{tree, Res, R, TAGS, X};
use std::fs::File;
use std::io::{BufRead, BufReader, Read};
use std::path::Path;
use std::rc::Rc;

pub(crate) const DEFAULT_LIMIT: usize = 256 * 1024 * 1024;

struct Parser<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn byte(&mut self) -> Res<u8> {
        let b = *self.data.get(self.pos).ok_or("truncated input")?;
        self.pos += 1;
        Ok(b)
    }

    fn vi(&mut self) -> Res<u64> {
        let mut n = 0u64;
        for i in 0..10 {
            let b = self.byte()?;
            if i == 9 && b > 1 {
                return Err("integer overflow".into());
            }
            n |= u64::from(b & 127) << (7 * i);
            if b < 128 {
                if i > 0 && b == 0 {
                    return Err("noncanonical integer".into());
                }
                return Ok(n);
            }
        }
        Err("integer overflow".into())
    }

    fn index(&mut self) -> Res<usize> {
        usize::try_from(self.vi()?).map_err(|_| "index overflow".into())
    }

    fn string(&mut self) -> Res<String> {
        let n = self.index()?;
        let end = self.pos.checked_add(n).ok_or("length overflow")?;
        let bytes = self.data.get(self.pos..end).ok_or("truncated string")?;
        self.pos = end;
        Ok(std::str::from_utf8(bytes)
            .map_err(|_| "invalid UTF-8")?
            .to_string())
    }
}

fn parse(data: &[u8]) -> Res<R> {
    const FIRST_REF: usize = 64;
    let mut p = Parser::new(data);
    let atoms: [R; TAGS.len()] = std::array::from_fn(|i| Rc::new(X::A(i as u8)));
    // Each row stores the syntax, height and size of the tree it represents.
    let mut rows: Vec<(R, usize, usize)> = Vec::new();
    while p.pos < data.len() {
        let n = p.index()?;
        if n > data.len() - p.pos {
            return Err("list exceeds frame".into());
        }
        let mut fields = Vec::with_capacity(n);
        let mut size = 1usize;
        let mut height = 1;
        for _ in 0..n {
            let (value, h, s) = match p.index()? {
                0 => (Rc::new(X::N(p.vi()?)), 1, 1),
                1 => (Rc::new(X::S(p.string()?)), 1, 1),
                t if t < 2 + TAGS.len() => (atoms[t - 2].clone(), 1, 1),
                t @ FIRST_REF.. => {
                    let distance = t - FIRST_REF + 1;
                    let i = rows
                        .len()
                        .checked_sub(distance)
                        .ok_or("invalid object reference")?;
                    rows[i].clone()
                }
                _ => return Err("unknown object tag".into()),
            };
            size = size.checked_add(s).ok_or("object size overflow")?;
            height = height.max(h + 1);
            fields.push(value);
        }
        if height > 2048 {
            return Err("syntax depth exhausted".into());
        }
        rows.push((Rc::new(tree(fields)), height, size));
    }
    let (root, _, _) = rows.pop().ok_or("empty object record")?;
    // A row owned only by the table has no parent. The root is the last row.
    if rows.iter().any(|(r, _, _)| Rc::strong_count(r) == 1) {
        return Err("unused object row".into());
    }
    Ok(root)
}

pub(crate) struct Records {
    r: BufReader<File>,
    limit: usize,
    remaining: u64,
}

impl Records {
    pub(crate) fn open(p: &Path, limit: usize) -> Res<Self> {
        let mut r = BufReader::new(File::open(p).map_err(|e| format!("{}: {e}", p.display()))?);
        let size = r.get_ref().metadata().map_err(|e| e.to_string())?.len();
        let mut magic = [0; 4];
        r.read_exact(&mut magic).map_err(|e| e.to_string())?;
        if &magic != b"PRAD" {
            return Err("object magic".into());
        }
        Ok(Self {
            r,
            limit,
            remaining: size.saturating_sub(4),
        })
    }

    pub(crate) fn next(&mut self) -> Res<Option<R>> {
        if self.r.fill_buf().map_err(|e| e.to_string())?.is_empty() {
            return Ok(None);
        }
        let mut data = Vec::new();
        let mut len = Vec::new();
        loop {
            let mut b = [0];
            self.r.read_exact(&mut b).map_err(|_| "truncated frame")?;
            self.remaining = self.remaining.checked_sub(1).ok_or("truncated frame")?;
            len.push(b[0]);
            if b[0] < 128 {
                break;
            }
            if len.len() == 10 {
                return Err("frame overflow".into());
            }
        }
        let mut p = Parser::new(&len);
        let n = usize::try_from(p.vi()?).map_err(|_| "frame overflow")?;
        if n > self.limit {
            return Err(format!(
                "record too large: {n} bytes exceeds {}; use --max-record-mib to adjust the limit",
                self.limit
            ));
        }
        if n as u64 > self.remaining {
            return Err("truncated frame".into());
        }
        data.try_reserve_exact(n)
            .map_err(|e| format!("cannot allocate object record: {e}"))?;
        data.resize(n, 0);
        self.r
            .read_exact(&mut data)
            .map_err(|_| "truncated frame")?;
        self.remaining -= n as u64;
        parse(&data).map(Some)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::list;

    #[test]
    fn repeated_subtrees_share_storage() {
        let atom = 2 + TAGS.iter().position(|&tag| tag == "zero").unwrap() as u8;
        let tree = parse(&[1, atom, 2, 64, 64]).unwrap();
        assert!(Rc::ptr_eq(&list(&tree)[0], &list(&tree)[1]));
        let different = parse(&[1, atom, 1, atom + 1, 2, 65, 64]).unwrap();
        assert_ne!(list(&different)[0], list(&different)[1]);
        for width in 0..7 {
            let mut bytes = vec![width];
            for n in 0..width {
                bytes.extend([0, n + 64]);
            }
            bytes.extend([2, 64, 64]);
            let tree = parse(&bytes).unwrap();
            assert!(Rc::ptr_eq(&list(&tree)[0], &list(&tree)[1]));
        }
    }
}
