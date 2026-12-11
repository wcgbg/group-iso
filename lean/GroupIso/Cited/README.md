# Cited results in Lean

The 45 project axioms are declared in `GroupIso.Cited`. The [axiom guide](../../axiom-review.md) links each declaration to the source, describes its hypotheses and any additional deductions, and marks the 41 used by `GroupIso.headline`. The [reference index](../../references.md) gives publication details and reading notes.

The files are grouped by [algorithms](Algorithmic), [structural results](Structural), and [textbook results](Textbook). Three frequently cited declarations in this namespace have Lean proofs:

| Declaration | Proof |
| --- | --- |
| `sims71_succinctGens` | Greedily keep generators outside the subgroup generated so far. Each retained generator at least doubles the subgroup order. [Sims71](Algorithmic/Sims71.lean) |
| `wil09_aut_alternating` | Automorphisms of alternating groups in the stated degree range, from the vendored Qiuzhen-CFSG proof. [Wilson](Structural/Wil09.lean) |
| `taylor92_dickson_mul` | Additivity of the Dickson invariant, from the vendored CFSG proof. [Taylor](Textbook/Taylor92.lean) |

The five headline axioms whose cited proofs use the classification of finite simple groups are `bcq12_isoCoset`, `gmp17_simpleSection_bound`, `jzp11_largePrimitive`, `kl90_centralizer` and `kl90_compositionSeries`. The dependency check runs with the default Lake build. [Verification](../Verification.lean)
