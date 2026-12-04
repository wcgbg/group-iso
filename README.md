# Testing isomorphism of finite groups in time polynomial in the group order

Youming Qiao and Chuanqi Zhang [prove](https://group-iso.github.io/) that one can decide whether two finite groups of order *N*, given by their multiplication tables, are isomorphic in deterministic time polynomial in *N*. This repository contains a revised, simplified version of the original manuscript in [manuscript/](manuscript/), and a formalization in [lean/](lean/).

The Lean theorem `GroupIso.headline` gives one polynomial-time Turing machine for the decision problem. The two tables are encoded as a bit string of length polynomial in *N*. The proof uses 41 cited project axioms and Lean’s three standard axioms `propext`, `Classical.choice`, and `Quot.sound`. Some cited axioms include mathematical deductions from the literature. The axiom guide identifies those deductions and the sources checked. [Theorem](lean/GroupIso/Main.lean) · [Axiom guide](lean/axiom-review.md)

- **Build and verify the proof.** Follow the commands in the [Lean README](lean/README.md).
- **Find the Lean result corresponding to a paper statement.** Look up its manuscript label in the [formalization map](lean/formalization-map.md). The map records differences in scope and hypotheses.
- **Check a citation.** The [reference index](lean/references.md) gives editions, theorem locators, reading notes, and links to the sources.

## License

The Lean formalization in [lean/](lean/) is licensed under the [Apache License 2.0](LICENSE). The vendored modules in [lean/GroupIso/Vendor/](lean/GroupIso/Vendor/) keep their upstream copyright notices and license files, which are also Apache 2.0. The manuscript in [manuscript/](manuscript/) is licensed under the [Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/).
