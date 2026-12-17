import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.ZMod

/-!
# Restriction to a subgroup of index prime to `p`

`group:cohomology-proof` (`group:restriction-average` and its proof). It is used in §9 (`group:restriction-sylow-subgroup`)
and in Appendix C (`family:trivial-h2`, `family:first-cohomology-characteristic-two`, `tensor:gl-cohomology`, `family:cohomology-cubic-pairing-quotients`).

Cohomology in degrees one and two is written with Mathlib's cocycle and coboundary predicates
`groupCohomology.IsCocycle₁`, `IsCoboundary₁`, `IsCocycle₂`, `IsCoboundary₂` for an action
`[DistribMulAction Q B]`. The restriction of a cochain to `S ≤ Q` is its composition with the
inclusion, and `S` acts on `B` through `Q`. Restriction sends cocycles to cocycles and coboundaries
to coboundaries (`RestrictionAverage.isCocycle₁_restrict`, …), so it induces a map
`H^j(Q, B) → H^j(S, B)`. The theorems below say that this map is injective.

* `group_restriction_average_one`, `group_restriction_average_two`: the lemma as stated in the
  paper, for an `F_p Q`-module `B` and an index coprime to `p`.
* `restriction_average_one_of_isUnit`, `restriction_average_two_of_isUnit`: the same for a module
  over any semiring `k` on which `Q` acts `k`-linearly (`SMulCommClass Q k B`), when the index is
  finite and a unit of `k`. Appendix C applies the lemma to `K[G]`-modules over `K = F_q`
  (`tensor:gl-cohomology`, `family:cohomology-cubic-pairing-quotients`), which this form covers directly.

The proofs follow the paper. Fix representatives `r_x ∈ x` of the left cosets `x ∈ X = Q/S` and
put `s(g, x) = r_{gx}⁻¹ g r_x ∈ S`, so `g r_x = r_{gx} s(g, x)` and
`s(gh, x) = s(g, hx) s(h, x)`.

* Degree one: if `z(s) = s b - b` on `S`, then `v_x = r_x b - z(r_x)` satisfies
  `g v_x - v_{gx} = z(g)`, and averaging over `X` gives `z(g) = g v - v` with
  `v = m⁻¹ Σ_x v_x`.
* Degree two: if `f = δb` on `S × S`, then
  `u(g, x) = f(g, r_x) - f(r_{gx}, s(g, x)) + r_{gx} b(s(g, x))` satisfies
  `u(g, hx) + g u(h, x) - u(gh, x) = f(g, h)`, and `a(g) = m⁻¹ Σ_x u(g, x)` has `δa = f`.

Here `m = [Q : S]` is invertible in `F_p`. The group `Q` need not be finite: an index coprime to
`p` is in particular finite.

The auxiliary definitions and lemmas are in the namespace `GroupIso.RestrictionAverage`.
-/

namespace GroupIso

open groupCohomology

namespace RestrictionAverage

variable {Q B : Type*} [Group Q] [AddCommGroup B] [DistribMulAction Q B]

/-! ## Restriction of cochains -/

section Restrict

variable (S : Subgroup Q)

theorem isCocycle₁_restrict {z : Q → B} (hz : IsCocycle₁ z) : IsCocycle₁ fun s : S => z s :=
  fun s t => hz s t

theorem isCoboundary₁_restrict {z : Q → B} (hz : IsCoboundary₁ z) :
    IsCoboundary₁ fun s : S => z s :=
  let ⟨b, hb⟩ := hz; ⟨b, fun s => hb s⟩

theorem isCocycle₂_restrict {f : Q × Q → B} (hf : IsCocycle₂ f) :
    IsCocycle₂ fun x : S × S => f (x.1, x.2) :=
  fun s t u => hf s t u

theorem isCoboundary₂_restrict {f : Q × Q → B} (hf : IsCoboundary₂ f) :
    IsCoboundary₂ fun x : S × S => f (x.1, x.2) :=
  let ⟨b, hb⟩ := hf; ⟨fun s => b s, fun s t => hb s t⟩

end Restrict

/-! ## Scalars -/

section Scalars

variable {p : ℕ} [Module (ZMod p) B]

/-- Elements of `Q` commute with scalars of `F_p` on `B`. -/
theorem smul_zmod_comm (g : Q) (c : ZMod p) (v : B) : g • c • v = c • g • v :=
  ((AddMonoidHom.mk' (fun w : B => g • w) (smul_add g)).toZModLinearMap p).map_smul c v

/-- `Q` acts `F_p`-linearly on an `F_p`-module: every additive action does. -/
theorem smulCommClass_zmod : SMulCommClass Q (ZMod p) B := ⟨smul_zmod_comm⟩

/-- An index prime to `p` is finite, and it is a unit of `F_p`. -/
theorem finiteIndex_isUnit_of_coprime [hp : Fact p.Prime] {S : Subgroup Q}
    (hS : S.index.Coprime p) : S.FiniteIndex ∧ IsUnit (S.index : ZMod p) := by
  refine ⟨⟨fun h0 => ?_⟩, (ZMod.unitOfCoprime _ hS).isUnit⟩
  rw [h0, Nat.coprime_zero_left] at hS
  exact hp.out.one_lt.ne' hS

end Scalars

/-! ## Coset representatives -/

section Cosets

variable {S : Subgroup Q}

/-- The chosen representative `r_x` of a left coset `x` (`group:restriction-average`). -/
noncomputable def cosetRep (S : Subgroup Q) (x : Q ⧸ S) : Q := Quotient.out x

theorem cosetRep_mk (x : Q ⧸ S) : ((cosetRep S x : Q) : Q ⧸ S) = x := Quotient.out_eq' x

theorem cosetRep_mem (g : Q) (x : Q ⧸ S) : (cosetRep S (g • x))⁻¹ * (g * cosetRep S x) ∈ S := by
  rw [← QuotientGroup.leftRel_apply, ← Quotient.eq'']
  change ((cosetRep S (g • x) : Q) : Q ⧸ S) = ((g * cosetRep S x : Q) : Q ⧸ S)
  rw [cosetRep_mk, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, cosetRep_mk]

/-- `s(g, x) = r_{gx}⁻¹ g r_x ∈ S` (`group:restriction-average`). -/
noncomputable def cosetCocycle (S : Subgroup Q) (g : Q) (x : Q ⧸ S) : S :=
  ⟨(cosetRep S (g • x))⁻¹ * (g * cosetRep S x), cosetRep_mem g x⟩

/-- `g r_x = r_{gx} s(g, x)` (`group:restriction-average`). -/
theorem cosetRep_mul_cosetCocycle (g : Q) (x : Q ⧸ S) :
    cosetRep S (g • x) * (cosetCocycle S g x : Q) = g * cosetRep S x := by
  simp [cosetCocycle]

/-- `s(gh, x) = s(g, hx) s(h, x)` (`group:restriction-average`). -/
theorem cosetCocycle_mul (g h : Q) (x : Q ⧸ S) :
    cosetCocycle S (g * h) x = cosetCocycle S g (h • x) * cosetCocycle S h x := by
  apply Subtype.ext
  simp only [cosetCocycle, Subgroup.coe_mul, mul_smul]
  group

end Cosets

/-! ## The averaged cochains -/

/-- `v_x = r_x b - z(r_x)` (`group:restriction-average`): `g v_x - v_{gx} = z(g)` when `z` is a 1-cocycle
and `z(s) = s b - b` on `S`. -/
theorem cocycle₁_eq_average_term (S : Subgroup Q) {z : Q → B} (hz : IsCocycle₁ z) {b : B}
    (hb : ∀ s : S, z s = s • b - b) (g : Q) (x : Q ⧸ S) :
    z g = g • (cosetRep S x • b - z (cosetRep S x)) -
      (cosetRep S (g • x) • b - z (cosetRep S (g • x))) := by
  have e1 := hz g (cosetRep S x)
  have e2 := hz (cosetRep S (g • x)) (cosetCocycle S g x)
  rw [cosetRep_mul_cosetCocycle, hb (cosetCocycle S g x), Subgroup.smul_def, smul_sub,
    ← mul_smul, cosetRep_mul_cosetCocycle, e1] at e2
  simp only [smul_sub, ← mul_smul]
  rw [← sub_eq_zero, ← sub_eq_zero.2 e2]
  abel

/-- `u(g, x) = f(g, r_x) - f(r_{gx}, s(g, x)) + r_{gx} b(s(g, x))` (`group:restriction-average`). -/
noncomputable def averageTerm (S : Subgroup Q) (f : Q × Q → B) (b : S → B) (g : Q) (x : Q ⧸ S) :
    B :=
  f (g, cosetRep S x) - f (cosetRep S (g • x), cosetCocycle S g x) +
    cosetRep S (g • x) • b (cosetCocycle S g x)

/-- The identity `u(g, hx) + g u(h, x) - u(gh, x) = f(g, h)` in the proof of
`group:restriction-average`, when `f` is a 2-cocycle and `f = δb` on
`S × S`. It uses the cocycle identity at `(g, h, r_x)`, `(g, r_{hx}, s)` and `(r_{ghx}, t, s)`,
with `t = s(g, hx)` and `s = s(h, x)`. -/
theorem averageTerm_cocycle (S : Subgroup Q) {f : Q × Q → B} (hf : IsCocycle₂ f)
    {b : S → B} (hb : ∀ s t : S, s • b t - b (s * t) + b s = f (s, t)) (g h : Q) (x : Q ⧸ S) :
    averageTerm S f b g (h • x) + g • averageTerm S f b h x - averageTerm S f b (g * h) x =
      f (g, h) := by
  simp only [averageTerm]
  have hr : cosetRep S ((g * h) • x) = cosetRep S (g • h • x) := by rw [mul_smul]
  rw [hr, cosetCocycle_mul g h x]
  set y := h • x
  set rx := cosetRep S x
  set ry := cosetRep S y
  set rz := cosetRep S (g • y)
  set t := cosetCocycle S g y
  set s := cosetCocycle S h x
  have hs : ry * (s : Q) = h * rx := cosetRep_mul_cosetCocycle h x
  have ht : rz * (t : Q) = g * ry := cosetRep_mul_cosetCocycle g y
  have e1 : f (g * h, rx) = g • f (h, rx) + f (g, h * rx) - f (g, h) :=
    eq_sub_of_add_eq (hf g h rx)
  have e2 : f (g, ry) = g • f (ry, s) + f (g, h * rx) - f (rz * t, s) := by
    have := hf g ry s
    rw [← ht, hs] at this
    rw [eq_sub_iff_add_eq, add_comm]
    exact this
  have e3 : f (rz, t * s) = f (rz * t, s) + f (rz, t) - rz • f (t, s) := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact (hf rz t s).symm
  have e4 : rz • f (t, s) = rz • (t : Q) • b s - rz • b (t * s) + rz • b t := by
    rw [← hb t s, Subgroup.smul_def, smul_add, smul_sub]
  rw [Subgroup.coe_mul, e1, e2, e3, e4, smul_add, smul_sub, ← mul_smul g ry, ← ht,
    mul_smul rz (t : Q)]
  abel

end RestrictionAverage

open RestrictionAverage

variable {Q B : Type*} [Group Q] [AddCommGroup B] [DistribMulAction Q B]

/-! ## Injectivity of restriction over a general scalar ring -/

section General

variable {k : Type*} [Semiring k] [Module k B] [SMulCommClass Q k B]

/-- `group:restriction-average`, degree one, over a general scalar ring: if `S ≤ Q`
has finite index `m`, `m` is a unit of `k`, and `Q` acts `k`-linearly on `B`, then a 1-cocycle of
`Q` whose restriction to `S` is a coboundary is a coboundary. -/
theorem restriction_average_one_of_isUnit (S : Subgroup Q) [S.FiniteIndex]
    (hm : IsUnit (S.index : k)) {z : Q → B} (hz : IsCocycle₁ z)
    (hres : IsCoboundary₁ fun s : S => z s) : IsCoboundary₁ z := by
  classical
  have : Fintype (Q ⧸ S) := Fintype.ofFinite _
  obtain ⟨b, hb⟩ := hres
  set v : Q ⧸ S → B := fun x => cosetRep S x • b - z (cosetRep S x)
  have key : ∀ (g : Q) (x : Q ⧸ S), z g = g • v x - v (g • x) :=
    cocycle₁_eq_average_term S hz fun s => (hb s).symm
  -- average over `Q/S`
  set V : B := ∑ x : Q ⧸ S, v x
  have hsum : ∀ g : Q, (S.index : k) • z g = g • V - V := by
    intro g
    rw [Subgroup.index, Nat.card_eq_fintype_card]
    calc ((Fintype.card (Q ⧸ S) : ℕ) : k) • z g = ∑ _x : Q ⧸ S, z g := by
          rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      _ = ∑ x : Q ⧸ S, (g • v x - v (g • x)) := Finset.sum_congr rfl fun x _ => key g x
      _ = g • V - V := by
          rw [Finset.sum_sub_distrib, Finset.smul_sum]
          congr 1
          exact Equiv.sum_comp (MulAction.toPerm g) v
  refine ⟨(↑hm.unit⁻¹ : k) • V, fun g => ?_⟩
  rw [smul_comm, ← smul_sub, ← hsum, smul_smul, hm.val_inv_mul, one_smul]

/-- `group:restriction-average`, degree two, over a general scalar ring: if `S ≤ Q`
has finite index `m`, `m` is a unit of `k`, and `Q` acts `k`-linearly on `B`, then a 2-cocycle of
`Q` whose restriction to `S × S` is a coboundary is a coboundary. -/
theorem restriction_average_two_of_isUnit (S : Subgroup Q) [S.FiniteIndex]
    (hm : IsUnit (S.index : k)) {f : Q × Q → B} (hf : IsCocycle₂ f)
    (hres : IsCoboundary₂ fun x : S × S => f (x.1, x.2)) : IsCoboundary₂ f := by
  classical
  have : Fintype (Q ⧸ S) := Fintype.ofFinite _
  obtain ⟨b, hb⟩ := hres
  have key := averageTerm_cocycle S hf (b := b) fun s t => hb s t
  set u := averageTerm S f b
  -- average over `Q/S`: `a(g) = m⁻¹ Σ_x u(g, x)` has `δa = f`
  set c : k := ↑hm.unit⁻¹
  refine ⟨fun g => c • ∑ x : Q ⧸ S, u g x, fun g h => ?_⟩
  show g • (c • ∑ x : Q ⧸ S, u h x) - c • ∑ x : Q ⧸ S, u (g * h) x + c • ∑ x : Q ⧸ S, u g x =
    f (g, h)
  have hsum : ∑ x : Q ⧸ S, u g x = ∑ x : Q ⧸ S, u g (h • x) :=
    (Equiv.sum_comp (MulAction.toPerm h) (u g)).symm
  have h1 : g • (c • ∑ x : Q ⧸ S, u h x) = c • ∑ x : Q ⧸ S, g • u h x := by
    rw [smul_comm, Finset.smul_sum]
  have hterm : ∀ x : Q ⧸ S, g • u h x - u (g * h) x + u g (h • x) = f (g, h) := fun x => by
    rw [← key g h x]; abel
  calc g • (c • ∑ x : Q ⧸ S, u h x) - c • ∑ x : Q ⧸ S, u (g * h) x + c • ∑ x : Q ⧸ S, u g x
      = c • ((∑ x : Q ⧸ S, g • u h x) - ∑ x : Q ⧸ S, u (g * h) x +
          ∑ x : Q ⧸ S, u g (h • x)) := by
        rw [h1, hsum, smul_add, smul_sub]
    _ = c • ∑ x : Q ⧸ S, (g • u h x - u (g * h) x + u g (h • x)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = c • ∑ _x : Q ⧸ S, f (g, h) := by rw [Finset.sum_congr rfl fun x _ => hterm x]
    _ = f (g, h) := by
        rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
          ← Nat.card_eq_fintype_card, ← Subgroup.index, hm.val_inv_mul, one_smul]

end General

/-! ## The lemma over `F_p` -/

section Fp

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) B]

/-- **`group:restriction-average`**, degree one. Let `S ≤ Q` have index `m`
coprime to `p`, and let `B` be an `F_p Q`-module. If the restriction to `S` of a 1-cocycle `z` of
`Q` is a coboundary, then `z` is a coboundary: restriction `H^1(Q, B) → H^1(S, B)` is
injective. -/
theorem group_restriction_average_one (S : Subgroup Q) (hS : S.index.Coprime p)
    {z : Q → B} (hz : IsCocycle₁ z) (hres : IsCoboundary₁ fun s : S => z s) : IsCoboundary₁ z := by
  obtain ⟨hfin, hm⟩ := finiteIndex_isUnit_of_coprime hS
  have := smulCommClass_zmod (Q := Q) (B := B) (p := p)
  exact restriction_average_one_of_isUnit S hm hz hres

/-- **`group:restriction-average`**, degree two. Let `S ≤ Q` have index `m`
coprime to `p`, and let `B` be an `F_p Q`-module. If the restriction to `S × S` of a 2-cocycle `f`
of `Q` is a coboundary, then `f` is a coboundary: restriction `H^2(Q, B) → H^2(S, B)` is
injective. -/
theorem group_restriction_average_two (S : Subgroup Q) (hS : S.index.Coprime p)
    {f : Q × Q → B} (hf : IsCocycle₂ f) (hres : IsCoboundary₂ fun x : S × S => f (x.1, x.2)) :
    IsCoboundary₂ f := by
  obtain ⟨hfin, hm⟩ := finiteIndex_isUnit_of_coprime hS
  have := smulCommClass_zmod (Q := Q) (B := B) (p := p)
  exact restriction_average_two_of_isUnit S hm hf hres

end Fp

end GroupIso
