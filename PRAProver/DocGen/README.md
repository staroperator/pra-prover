# PRA documentation

Build the documentation for `PRAProver.lean` and its imports:

```sh
lake build PRAProver:docs
```

Open `.lake/build/doc/index.html`. Navigation uses relative links and name search runs in the
browser.

The **Module dependencies** tab opens the full graph from the index. From a module page, it
opens that module's direct imports and importers. Select **Overview** to return to the full graph,
a namespace to see its modules, or a module to see its neighbors.
Arrows point from prerequisite to importer. Namespace views omit an arrow when
another path in the same view connects its endpoints. A selected module shows every direct import.

Each of the three tabs remembers the page last visited under it, so a click on another tab
returns to that page instead of the tab's first page. The tab of the page being read leads to
its first page. From a module page, **Module dependencies** still opens that module. The
browser keeps the remembered pages in its local storage.

The **Declaration dependencies** tab works on single declarations. Each declaration on a
module page has buttons that open it there:

- **specification**, for a theorem, shows every definition needed to read the statement: the
  definitions the statement mentions, the definitions those mention, and so on. The list shows
  them with their docstrings, each after the definitions it mentions, with modules in the
  order of their imports.
- **dependencies** lists what the declaration mentions: for a definition the definitions in its
  body, and for a theorem the definitions in its statement, the theorems its proof uses, and the
  definitions that appear only in the proof.
- **uses** lists the declarations that mention it, in a definition body, a theorem statement,
  or a proof.

Each view opens as a list, and **Graph** draws the same declarations. The graph puts each
declaration left of everything that mentions it, so a theorem is at the right of its
specification and of its dependencies, and a declaration is at the left of its uses. An arrow
leads from a declaration to one that mentions it, and a mention that a chain of arrows already
implies has no arrow. The graphs of dependencies and of uses show the declarations of the list
and the mentions among them, in statements, bodies and proofs. A declaration mentioned several
columns away sends out one line, and the declarations that mention it branch off that line.
Select a box to read its docstring and its direct mentions among the boxes. A heavy border
marks what the statement itself mentions, in the graphs of a specification and of dependencies,
and what mentions the declaration in a statement or body instead of only in a proof, in the
graph of uses; the tooltip of the box says so.

A declaration appears there as on its module page: a theorem with its full statement and
docstring, and a definition with its signature, its docstring, and its body folded under
**Definition**. The page shows bodies of up to 20,000 characters, which covers every definition
written by hand. A longer body is a generated program, and its place shows a link to the module
page.

On that page, the name of a declaration opens the same view of that declaration, so following
names stays in the dependencies, the uses, or the specifications. A definition has no
specification view and opens in its dependencies. The `documentation` link beside a declaration
returns to its module page.

To add a `source` link beside each declaration, pass the URL of the source tree. For example,
this builds links to the current commit on GitHub:

```sh
revision=$(git rev-parse HEAD)
lake -R "-KsourceUrlBase=https://github.com/staroperator/pra-prover/blob/$revision" \
  build PRAProver:docs
```

Each link opens the module's Lean file at the recorded declaration line. A declaration without
a recorded position links to the file. The GitHub Pages workflow uses the commit it checked out.
Use `lake -R build PRAProver:docs` to build again without source links.
When calling `praDocGen site` directly, put `--source-url-base URL` before the module names.

To extract documentation data for one module:

```sh
lake build PRAProver.Library.Nat.Defs:docs
```

This writes `.lake/build/doc-data/PRAProver.Library.Nat.Defs.json`. The library facet collects these
per-module files and assembles the website. Lake tracks the compiled generator and module artifacts.
Site assembly caches input file sizes and modification times, renderer code, assets, and the output
file inventory in `.lake/build/doc.cache.json`. The generated directory is replaced when rebuilt.

## Content

Each module containing PRA declarations gets one page. Pages show function and predicate
definitions with collapsed bodies, and theorems with their parameters and conclusions. A
declaration is laid out as in doc-gen4: its signature comes first as plain monospace text with the
keyword and the name in bold, the docstring follows, and a colored bar on the left marks the kind
(blue for a definition, green for a theorem). Signatures and definition bodies have no box
around them, so the shaded box of a code block always belongs to a docstring. Declarations
follow their Core export order, including declarations generated by tactics. Module comments appear
between declarations according to their source positions. Docstrings and module comments support
Markdown paragraphs, headings, lists, blockquotes, emphasis, links, inline code, and fenced code
blocks. Raw HTML is escaped. The docstring of a first-order definition or axiom ends with a
code block that shows the declaration in first-order syntax; the `fol_def` and `fol_theory`
commands add it when they elaborate the declaration.

The left sidebar shows the module tree. On a module page, **Imports** lists the first module
with PRA declarations on each Lean import path. For example, if `A` imports a tactic module
that imports `B`, the page for `A` lists `B` once, even if several paths reach it. **Imported by**
links back from `B` to each module that lists it. Both lists use alphabetical order.

The right sidebar lists the page's declarations. Search covers every declaration in the site.
`manifest.json` records the module and declaration counts.
`declaration-dependencies-data.js` holds the data of the declaration dependency page: for every
declaration its module, the declarations it mentions, its docstring, and for a definition its
signature. Theorem statements and definition bodies are larger, so each module has a file
`MODULE.code.js` with its own, which the page loads when it first shows a declaration of that
module.

Each page refers to the stylesheet and the scripts with a version number in the address, such
as `style.css?v=…`. The number changes whenever these files change, so a browser that stored an
older copy loads the new file together with the new page.

The printer reconstructs expressions from Core syntax. It uses fresh binder names and named implicit
schema arguments. Registered binary notation displays fully applied definitions with their symbols,
such as `x ≤ y` for `LE x y`, using the parser's precedence and associativity. Other notation forms,
bare names, and partial applications use ordinary names and application. Global references link to
declarations included in the site, including references displayed as notation symbols.

For a written local definition, Surface records its binder, value, body, and the occurrences that
use its name. The printer expands these annotations and checks that it recovers the declaration's
Core expression before using them. It prints the checked expression directly when annotations
are absent or disagree. For a generated declaration, it can display a numerical lambda applied
to its argument as a let. Links come from global names in the expressions the printer visits.

## Implementation

Lake builds the `praDocGen` executable for extraction and site assembly. Extraction reads the
target's `.olean` file for its direct imports and PRA export. A module with no PRA declarations
writes its import list immediately. A populated module loads its imports for notation, docstrings,
and declaration context. When assembling a site by hand, include the modules with empty exports
so the generator can follow their imports.

- `Pretty.lean` reconstructs signatures and definition bodies from Core syntax. Its `Context`,
  `CodeSpan`, and `render` interfaces carry global reference identities through formatting.
  `Context.withNotations` reads binary notation from Surface's registry.
- `Writer.lean` extracts declarations, module comments, and editor docstrings. It records the
  names each declaration mentions, in its statement or body and in its proof. A stored proof
  keeps one copy of each repeated part, and the walk visits each stored part once. Declarations
  without source locations are placed alongside the next located declaration; trailing ones
  stay at the end. If a module has no declaration locations, its comments appear first.
- `Site.lean` renders Markdown, resolves links, and writes pages, navigation, the search index,
  the declaration dependency data with its file per module, and the manifest.
- `Driver.lean` dispatches build operations; `Main.lean` is the executable's entry point.
- `style.css` supplies both site themes. `search.js` handles declaration search,
  `dependencies.js` draws the module graph, `declaration-dependencies.js` draws the
  declaration dependency page, and `tabs.js` makes the header tabs remember their last page.
