# MetaPRL

**MetaPRL** is a logical framework and tactic-based proof assistant developed
from 1997–2017, begun at Cornell as "Nuprl-Light" (a reimplementation of the
Nuprl proof system) and carried forward at Caltech by Jason Hickey and
collaborators. It implements Nuprl-style constructive/intuitionistic type
theory (ITT) and hosts a remarkable range of related formal theories in one
system — Aczel's constructive set theory (CZF), the Edinburgh Logical Framework
(LF), the Calculus of Inductive Constructions (CIC), higher-order and
first-order logic, Kleene algebra with tests, justification logic, a compiler
intermediate representation (FIR), and a POPLmark-challenge development — with
theories connected by derived-rule model translations. Its defining ideas were
modular theories, computational reflection, and a tight weave of formal
statements with OCaml code. The sources of LF, higher-order logic and Kleene
algebra with tests are kept here but are not in the build today (see below).

**Status: archived in 2017; refreshed in 2026 (see below). GPL-2.0-or-later.**
Preserved as a research artifact and a record of two decades of
proof-assistant engineering. Reading the `theories/` and `refiner/` sources is
the best way in.

## The 2026 refresh: building on OCaml 4.14.4 and 5.4.1

Since October 2026 MetaPRL builds again, on OCaml 4.14.4 and 5.4.1 with
camlp5 8.05.02 and OMake 0.10.7 (all from opam). The build checks the versions
of OCaml and camlp5 and stops on one that it does not list: `CAML_VERSIONS` in
`mk/defaults` has exactly these two of OCaml, and 8.05.02 is the only camlp5 8
in `OMakefile_common`. MetaPRL needs
[libmojave](https://github.com/jyh/libmojave) checked out beside it:

```sh
# in an opam switch with OCaml 4.14.4 or 5.4.1; on Ubuntu, CI also installs
# libncurses-dev and libreadline-dev
opam install omake.0.10.7 ocamlfind camlp5.8.05.02 camlp-streams
git clone https://github.com/jyh/metaprl.git
git clone https://github.com/jyh/libmojave.git
ln -s ../libmojave metaprl/libmojave
cd metaprl
printf 'CAMLP5 = camlp5\nSSL_ENABLED = false\n' > mk/config.local
omake            # the first run writes mk/config and stops
# optional: set THEORIES = all in mk/config to build the theories that
# THEORIES_ALL lists in mk/defaults
omake -j4
editor/ml/mp -cli    # the MetaPRL shell
```

CI builds this on Linux with both OCaml versions, and runs the unit tests and
the shell tests in `editor/ml/tests/`. A second job builds the theories in
`THEORIES_ALL` and replays the proofs of their modules, comparing each rule's
status with `editor/ml/tests/proof_census.expected`. On 2026-12-22 that file
recorded 5,440 rule statuses in 272 modules: 3,612 rules whose proof replays
complete (148 of them are theorems that the reflection compiler generates),
1,265 primitive rules, 522 with no stored proof, and 41 whose proof replays
unfinished. It checks status, not the content of the proofs.

Not every proof in the tree is replayed. 38 of its 235 proof archives
(`.prla`) belong to modules that the file does not name, such as those of
`theories/mesa` and `theories/itt/reflection/obsolete`. The theories `hol`,
`ilc`, `kat`, `lf`, `mesa`, `experimental/mcc` and `experimental/unity` are not
in `THEORIES_ALL`; when 1.0.0 was released, only `hol` of these compiled.
[`CHANGES.md`](./CHANGES.md) lists what changed and what is known not to work.

### On Windows (MinGW)

MetaPRL also builds and runs on Windows with opam's MinGW toolchain, on both
OCaml versions. The tested recipe is the workflow
[`.github/workflows/windows.yml`](./.github/workflows/windows.yml) (GitHub's
`windows-latest`); in outline, from opam's Cygwin shell:

```sh
opam pin add omake git+https://github.com/ocaml-omake/omake.git#master  # 0.10.7 does not build here
# camlp5 needs the Perl modules IPC::System::Simple and String::ShellQuote in
# Cygwin's perl; the workflow copies them from CPAN (sha256-pinned)
opam install ocamlfind camlp5.8.05.02 camlp-streams
# then the steps above, from `git clone` to `omake -j4`, except that the
# workflow clones libmojave into metaprl/libmojave instead of linking it
cd editor/ml && cmd /c mp.bat   # the MetaPRL shell; mp.bat runs from editor/ml
                                # (the Windows build is bytecode)
```

On every push to `master` that workflow builds the default configuration on
OCaml 5.4.1 and runs the unit tests and its shell tests. Every week, on both
OCaml versions, it also builds every theory in `THEORIES_ALL` and runs the
proof census against the Linux expected file; the run of 2026-12-21 matched.
MSVC does not build (last tried 2026-12-23): OMake does not build on OCaml 5.4.1
there, and OCaml 4.14.4 itself does not compile with the runner's MSVC 14.52
(with 14.51 it did, and camlp5 did not install).

### Why OMake, not dune

MetaPRL stays on OMake. A port to dune was priced at about 30 to 37
engineer-days (the build generates code, runs its own filter over every theory
and writes proof archives), and OMake already builds the tree on Linux and
Windows. The proof census is not part of that build: it is a shell script,
`editor/ml/tests/proof_census.sh`, that CI runs after it. Two things would
reopen the question: if OMake stops building from opam on a supported OCaml, or
if an opam release of MetaPRL is decided.

### The Nuprl-5 library link

`library/` (with `support/editor/nuprl_eval.ml` and `nuprl_run.ml`) is the
client side of MetaPRL's link to a Nuprl-5 library process: MathBus terms
over a socket, broadcasts of definitions, and the library's database
files. It builds and its pure parts have unit tests, but it is not
maintained: using it needs a running Nuprl-5 library peer, which the 2026
refresh did not have, so none of it was run against one in the refresh.

The last tree of 2017 accepted OCaml 4.02.3 and 4.05.0. The plain-text
[`README`](./README), [`README.MACOSX`](./README.MACOSX) and
[`README.WIN32`](./README.WIN32) are kept as they were then. They are older
still: `README.MACOSX` asks for OCaml 3.08.

## Authors

Jason Hickey is the main author and architect of MetaPRL; Aleksey Nogin took
over the coordination of the project in 1999. The project's own page of
[history and people](./doc/htmlman/mp-people.html) says who did what, as of 2003.

The credit lines of the source files name seventeen people: Jason Hickey,
Aleksey Nogin, Alexei Kopylov, Yegor Bryukhov, Xin Yu, Brian Emre Aydemir, Lori
Lorigo, Richard Eaton, Adam Granicz, Stephan Schmitt, Vladimir N. Krupski, Eli
Barzilay, Carl Witty, Nathaniel Gray, Limin Jia, Mark Hayden and Justin David
Smith. The page also names Robert Constable, Sergei Artemov, Christoph Kreitz
and Cristian Tapus.

Some files are the work of others, or start from it, and say so at the top.
Among them:

- `mllib/sort.ml` and `mllib/sort.mli`: OCaml, INRIA.
- `util/ocamldep.mll`: from code by Xavier Leroy, INRIA.
- `mllib/env_arg.ml` and `mllib/env_arg.mli`: from Ensemble.
- `editor/emacs/nuprl.el`: in part from GNU Emacs's `shell.el`, by Olin
  Shivers.
- `editor/java/lucidaSansUnicode.html`: by Vladimir Batagelj.
- In `support/shell/inputs/`: the MD5 of `md5.js` is by Joseph Myers;
  `cookie.js` is from the 24 Hour JavaScripts Site, and names Eric Jarvies,
  Lewis Sellers, Giuseppe Lombardo, Kurt Anderson and David Medinets;
  `mojave.js` uses code from www.howtocreate.co.uk.

The 2026 refresh was written by Claude models of Anthropic under Jason Hickey's
direction; the co-author lines of the commits name them.

## License

GPL-2.0-or-later. Most source files carry a GNU General Public License header
("either version 2 of the License, or (at your option) any later version"):
1,138 of the 1,869 OCaml and C files on 2026-12-22. Two, `mllib/sort.ml` and
`mllib/sort.mli`, are copied from OCaml 4.07.1 under the licence in their own
header (LGPL 2.1 with OCaml's linking exception). The other 729 have no licence
header; they are under GPL-2.0-or-later too. The full text of GPL version 2 is in
[`COPYING`](./COPYING).
