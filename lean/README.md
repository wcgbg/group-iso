# Lean proof of polynomial-time group isomorphism

For finite groups given by their multiplication tables, the paper’s main theorem is `GroupIso.headline`. To inspect it in Lean, import the library and print its assumptions. [Paper](../manuscript/main.pdf) · [Declaration and proof](GroupIso/Main.lean)

```lean
import GroupIso

#check GroupIso.headline
#print axioms GroupIso.headline
```

One machine accepts exactly the pairs of valid isomorphic group tables. The formal bound uses bit-string length. Two valid tables of order *N* occupy `6N³ + 3N + 1` bits under this encoding, which gives the polynomial bound in the group order. The decision checks table validity and then tests whether the isomorphism coset contains a representative. [Encoding and decision theorem](axiom-review.md#the-headline) · [Coset theorem](GroupIso/GroupIsoSec/Main.lean)

## Reproduce the build

Install [elan](https://github.com/leanprover/elan) and Git. Starting in the directory containing the paper and the `lean/` folder, run:

```sh
cd lean
lake exe cache get
lake build
```

Elan selects Lean `v4.36.0-rc2` from the toolchain file. Lake obtains cslib-frontier, CSLib, Mathlib, and their dependencies at the locked revisions. The first command retrieves compiled Mathlib dependencies. The second builds both the library and its verification target. The first build needs access to the dependencies and space for their build products. [Toolchain](lean-toolchain) · [Package configuration](lakefile.toml) · [Dependency revisions](lake-manifest.json)

## Inspect the proof and its assumptions

`GroupIso.Verification` checks the recorded results for unapproved axioms, requires project axioms to be in `GroupIso.Cited`, and checks the exact axiom set of the headline theorem. After building, you can replay these checks and print the project’s axiom inventory:

```sh
lake env lean GroupIso/Verification.lean
```

The project declares 45 cited axioms. The headline uses 41, plus `propext`, `Classical.choice`, and `Quot.sound`. The other four support the presentation construction and the three separate isomorphism corollaries for cubic forms, quadratic maps, and algebras. The axiom guide explains where the formal assumption includes a deduction from a published theorem. [Verification](GroupIso/Verification.lean) · [Axiom guide](axiom-review.md)

For individual results, start with the [paper-to-Lean map](formalization-map.md). For instance encodings, cost bounds, and the treatment of internal algorithm steps, see the [formalization conventions](conventions.md).

## Vendored code

The vendored modules identify their upstream revisions and adaptations in their headers. The upstream license texts accompany the source. [AxiomMath/CFSG](GroupIso/Vendor/CFSG/LICENSE) · [Qiuzhen-CFSG](GroupIso/Vendor/CFSG/ThirdParty/QiuzhenCFSG/LICENSE) · [Tau Ceti](GroupIso/Vendor/TauCeti/LICENSE)
