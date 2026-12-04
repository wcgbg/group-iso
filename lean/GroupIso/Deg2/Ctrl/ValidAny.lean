import GroupIso.Deg2.Controlled

/-!
# The data of `quadratic:evaluation-problem` with any number of active factors

`transport:tree-general`: the recursion is run "on the data of Definition
`quadratic:evaluation-problem`, allowing any `b_σ ≥ 0` with `a_σ + b_σ ≤ r`". `ValidAny` is
`EvalQTMTInst.Valid` without the restriction `b_σ ≤ 2` on the number of active factors (original
modules) per summand; the bound `a_σ + b_σ ≤ r` is the degree bound `r` of the base instance.
The root-call lemmas of `transport:tree-general` (`Deg2/Ctrl/EvalRoot*.lean`) use only these
conditions.
-/

namespace GroupIso.Deg2.EvalQTMTInst

variable (I : EvalQTMTInst)

/-- **The data of `quadratic:evaluation-problem` with any `b_σ`** (`quadratic:evaluation-problem`, `transport:tree-general`): a valid quotient tensor module transporter instance over `F_p` of degree at most `r`
(so `a_σ + b_σ ≤ r` for every summand `σ`, with any number `b_σ` of original factors) and a
controlled catalogue with constants `κ, β` and threshold `p^{C d}`. -/
structure ValidAny (r κ β C : ℕ) : Prop where
  base : I.base.ValidFp r
  catalogue : ∀ ρ, I.base.RepOK (decFp I.base.field.p) ρ →
    CatalogueOK I.base.field.p I.base.m I.base.gens I.base.dims I.s I.cat ρ κ β C

variable {I}

/-- An instance of `quadratic:evaluation-problem` (`b_σ ≤ 2`) is valid with any `b_σ`. -/
theorem Valid.toAny {r κ β C : ℕ} (hI : I.Valid r κ β C) : I.ValidAny r κ β C :=
  ⟨hI.base, hI.catalogue⟩

end GroupIso.Deg2.EvalQTMTInst
