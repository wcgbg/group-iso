# Isomorphism of finite groups given by multiplication tables

Youming Qiao and Chuanqi Zhang [prove](https://group-iso.github.io/) that one can decide whether two finite groups of order *N*, given by their multiplication tables, are isomorphic in deterministic time polynomial in *N*. This repository contains a revised version of their manuscript with a Lean formalization, and a second paper showing that the problem is in NC. The original manuscript and related material are at [group-iso.github.io](https://group-iso.github.io/).

## Polynomial time

[polytime/paper/](polytime/paper/) contains a revised, simplified version of the original manuscript. [polytime/lean/](polytime/lean/) contains its formalization. [Paper (PDF)](polytime/paper/main.pdf) · [LaTeX source](polytime/paper/main.tex)

The Lean theorem `GroupIso.headline` gives one polynomial-time Turing machine for the decision problem. The two tables are encoded as a bit string of length polynomial in *N*. The proof uses 41 cited project axioms and Lean’s three standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Some cited axioms include mathematical deductions from the literature. The axiom guide identifies those deductions and the sources checked. [Theorem](polytime/lean/GroupIso/Main.lean) · [Axiom guide](polytime/lean/axiom-review.md)

- **Build and verify the proof.** Follow the commands in the [Lean README](polytime/lean/README.md).
- **Find the Lean result corresponding to a paper statement.** Look up its manuscript label in the [formalization map](polytime/lean/formalization-map.md). The map records differences in scope and hypotheses.
- **Check a citation.** The [reference index](polytime/lean/references.md) gives editions, theorem locators, reading notes, and links to the sources.

## NC

[nc/paper/](nc/paper/) shows that Cayley-table group isomorphism is in NC. It gives deterministic logspace-uniform Boolean circuits of size *N*<sup>*O*(1)</sup> and depth (1 + log *N*)<sup>*O*(1)</sup>. On isomorphic inputs the circuits return one isomorphism and generators of the first group's automorphism group. The paper parallelizes the Qiao–Zhang algorithm and cites the original manuscript. This result is not formalized in Lean. [Paper (PDF)](nc/paper/main.pdf) · [LaTeX source](nc/paper/main.tex) · [Overview](nc/paper/README.md)

## Repository layout

- `polytime/paper/`: revised Qiao–Zhang manuscript. Build it with `latexmk -pdf main.tex`.
- `polytime/lean/`: Lean formalization of the polynomial-time theorem. Build it with `lake exe cache get && lake build`.
- `nc/paper/`: the NC paper, one file per section in `sections/`. Build it with `latexmk -pdf main.tex`.

GitHub Actions builds both papers and the Lean project, and replays the axiom checks, whenever the corresponding folder changes.

## License

The Lean formalization in [polytime/lean/](polytime/lean/) is licensed under the [Apache License 2.0](LICENSE). The vendored modules in [polytime/lean/GroupIso/Vendor/](polytime/lean/GroupIso/Vendor/) keep their upstream copyright notices and license files, which are also Apache 2.0. Both papers, in [polytime/paper/](polytime/paper/) and [nc/paper/](nc/paper/), are licensed under the [Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
