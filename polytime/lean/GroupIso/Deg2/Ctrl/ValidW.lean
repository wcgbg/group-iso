import GroupIso.Deg2.Ctrl.ValidAny
import GroupIso.Deg2.WeakSep

/-!
# The evaluation problem under the weaker separation hypothesis

`evaluation:weaker-exclusion`, for the data of
`quadratic:evaluation-problem` and `evaluation:controlled-catalogue`
(`evaluation:controlled-catalogue`).

The remark replaces alternating-dominance by the requirement that, at every local call, no section
`B₀/K` of the joint image `B` of the selected auxiliary spaces is isomorphic to a selected
classical simple group `C_i/Z(C_i)`; "the dimension and summand-stabilizer bounds are still
required". The selected classical simple groups are those that step R2 selects: simple central
quotients of classical groups over fields of characteristic `p` in the stable range, nonalternating
and of order above `T_cl = p^{C d}` (`Alg.Prepared`, `transport:structural-guarantees-recursive-data`). The joint auxiliary
image of every call is built from sections of the joint catalogue image and of alternating-dominant
images (`transport:hereditary`, `transport:structural-guarantees-recursive-data`, and step R2(c)), so the requirement holds at
every local call as soon as no simple section of the joint catalogue image is such a group. This
is the input condition used here (`WeakGood`); the run carries it to every call
(`Alg.Pre.hered` with `RootPar.weak = true`), where `R4.quasisimple_sep_good` gives
`B₀/K ≇ C_i/Z(C_i)` for the factors selected in that call.

* `CatalogueOKW`: `CatalogueOK` with its last condition (alternating-dominance of the joint image
  `B`) replaced by `SecGood (WeakGood p (p^{C d})) B`: every simple section of `B` that is
  nonabelian, nonalternating and of order above `p^{C d}` is not isomorphic to a selected
  classical simple group.
* `EvalQTMTInst.ValidAnyW`, `EvalQTMTInst.ValidW`: `ValidAny` and `Valid` with `CatalogueOKW`.
* `catalogueOK_of_W`: the other catalogue conditions are those of `CatalogueOK` for a threshold
  exponent large enough that alternating-dominance holds trivially (`ValidAnyW.toAny`); this lets
  the root lemmas of `Deg2/Ctrl/EvalRoot.lean`, which use only those conditions, apply.
-/

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- **The controlled catalogue under the weaker separation hypothesis** (`evaluation:controlled-catalogue`, `evaluation:weaker-exclusion`): the conditions of `CatalogueOK` (decompositions, summand permutations, the
summand-stabilizer bound `p^{β d}`, semilinear lines, the dimension bound `κ d`), with
alternating-dominance of the joint image `B` of `H` on the catalogue modules replaced by: every
simple section of `B` is abelian, alternating, of order at most `p^{C d}`, or not isomorphic to a
selected classical simple group (`WeakGood`, `NotSelClassical`). -/
def CatalogueOKW (p m : ℕ) (gens : List (List ℕ)) (dims : List ℕ) (s : ℕ) (cat : CataloguePres)
    (ρ : (i : ℕ) → genGroup m gens →* Matrix (Fin (dimFn dims i)) (Fin (dimFn dims i)) (ZMod p))
    (κ β C : ℕ) : Prop :=
  let d := ((dims.take s).sum)
  let R : (t : ℕ) → Fin (cat.nSummands t) →
      Submodule (ZMod p) (Fin (dimFn dims (s + t)) → ZMod p) :=
    fun t α => spanVecs (decFp p) _ ((cat.summands.getD t []).getD α [])
  -- layout
  s + cat.nR + cat.nL = dims.length ∧ cat.summands.length = cat.nR ∧
  -- direct-sum decompositions into nonzero summands
  (∀ t < cat.nR, DirectSum.IsInternal (R t) ∧ ∀ α, R t α ≠ ⊥) ∧
  -- summand permutations, and the summand-stabilizer bound
  (∃ σ : (t : ℕ) → genGroup m gens →* Equiv.Perm (Fin (cat.nSummands t)),
    (∀ t < cat.nR, ∀ (g : ℕ) (hg : g < gens.length) (π : Equiv.Perm (Fin m))
        (hπ : PermRep m gens[g] π),
      PermRep (cat.nSummands t) ((cat.perms.getD g []).getD t [])
        (σ t ⟨π, mem_genGroup_of_permRep (List.getElem_mem hg) hπ⟩)) ∧
    (∀ t < cat.nR, ∀ h α, (R t α).map (Matrix.toLin' (ρ (s + t) h)) = R t (σ t h α)) ∧
    ∀ t < cat.nR, ∀ α,
      (Set.range fun h : {h : genGroup m gens // σ t h α = α} =>
        fun v : R t α => (ρ (s + t) h.1).mulVec (v : Fin _ → ZMod p)).ncard ≤ p ^ (β * d)) ∧
  -- semilinear lines
  (∀ ℓ < cat.nL, (cat.lineField p ℓ).Valid ∧
    dimFn dims (s + cat.nR + ℓ) = (cat.lineField p ℓ).deg ∧
    ∃ b : Module.Basis (Fin (dimFn dims (s + cat.nR + ℓ))) (ZMod p) (cat.lineField p ℓ).K,
      (∀ i, b i = AdjoinRoot.root (cat.lineField p ℓ).toPoly ^ (i : ℕ)) ∧
      ∀ (g : ℕ) (hg : g < gens.length) (π : Equiv.Perm (Fin m)) (hπ : PermRep m gens[g] π),
        let lj := ((cat.lines.getD ℓ ([], [])).2.getD g ([], 0))
        (cat.lineField p ℓ).dec lj.1 ≠ 0 ∧
        ∀ a, (ρ (s + cat.nR + ℓ) ⟨π, mem_genGroup_of_permRep (List.getElem_mem hg) hπ⟩).mulVec
            (b.equivFun a) = b.equivFun ((cat.lineField p ℓ).dec lj.1 * a ^ p ^ lj.2)) ∧
  -- dimension budget
  ((dims.drop s).sum ≤ κ * d) ∧
  -- the weaker separation hypothesis for the joint auxiliary image
  SecGood (WeakGood p (p ^ (C * d)))
    (MonoidHom.pi fun i : Fin (cat.nR + cat.nL) => ρ (s + i)).toHomUnits.range

/-- A finite group of order at most `T` is alternating-dominant with threshold `T`. -/
theorem simpleSectionBound_of_card_le {B : Type} [Group B] [Finite B] {T : ℕ}
    (h : Nat.card B ≤ T) : SimpleSectionBound B T := by
  intro S _ hS _ _ _
  obtain ⟨B₀, f, hf⟩ := hS
  exact (Nat.card_le_card_of_surjective f hf).trans
    ((Nat.card_le_card_of_injective _ B₀.subtype_injective).trans h)

/-- The units of a finite product of matrix rings over `ZMod p` are at most as many as its
elements. -/
theorem card_units_pi_matrix_le {p k : ℕ} [NeZero p] (n : Fin k → ℕ) :
    Nat.card ((i : Fin k) → Matrix (Fin (n i)) (Fin (n i)) (ZMod p))ˣ ≤
      Nat.card ((i : Fin k) → Matrix (Fin (n i)) (Fin (n i)) (ZMod p)) :=
  Nat.card_le_card_of_injective _ Units.val_injective

/-- **The catalogue conditions other than the separation hypothesis are those of `CatalogueOK`**
for a threshold exponent `C'` large enough that every subgroup of the ambient group of the joint
image has order at most `p^{C' d}`: alternating-dominance then holds trivially. Here `C'` is the
order of that ambient group, which depends only on `p` and the dimensions. -/
theorem catalogueOK_of_W {p m : ℕ} [Fact p.Prime] {gens : List (List ℕ)} {dims : List ℕ} {s : ℕ}
    {cat : CataloguePres}
    {ρ : (i : ℕ) → genGroup m gens →* Matrix (Fin (dimFn dims i)) (Fin (dimFn dims i)) (ZMod p)}
    {κ β C : ℕ} (h : CatalogueOKW p m gens dims s cat ρ κ β C) :
    CatalogueOK p m gens dims s cat ρ κ β
      (Nat.card ((i : Fin (cat.nR + cat.nL)) →
        Matrix (Fin (dimFn dims (s + i))) (Fin (dimFn dims (s + i))) (ZMod p))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
  set N := Nat.card ((i : Fin (cat.nR + cat.nL)) →
    Matrix (Fin (dimFn dims (s + i))) (Fin (dimFn dims (s + i))) (ZMod p)) with hN
  set d := (dims.take s).sum
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine simpleSectionBound_of_card_le ?_
  refine (Nat.card_le_card_of_injective _ (Subgroup.subtype_injective _)).trans
    ((card_units_pi_matrix_le (p := p) _).trans ?_)
  rw [← hN]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rcases Nat.eq_zero_or_pos d with hd | hd
  · -- `d = 0`: all catalogue modules are zero-dimensional
    have hz : ∀ i : Fin (cat.nR + cat.nL), dimFn dims (s + i) = 0 := by
      intro i
      have hle : dimFn dims (s + i) ≤ (dims.drop s).sum := by
        unfold dimFn
        rw [List.getD_eq_getElem?_getD]
        rcases hget : dims[s + (i : ℕ)]? with _ | x
        · simp
        · have hmem : x ∈ dims.drop s := by
            rw [List.mem_iff_getElem?]
            exact ⟨i, by rw [List.getElem?_drop]; exact hget⟩
          simpa using List.le_sum_of_mem hmem
      have h0 : (dims.drop s).sum ≤ κ * d := h6
      rw [hd, mul_zero] at h0
      omega
    have : Subsingleton ((i : Fin (cat.nR + cat.nL)) →
        Matrix (Fin (dimFn dims (s + i))) (Fin (dimFn dims (s + i))) (ZMod p)) := by
      refine ⟨fun x y => funext fun i => ?_⟩
      ext a
      exact absurd (Nat.lt_of_lt_of_eq a.2 (hz i)) (Nat.not_lt_zero _)
    have h1 : N = 1 := Nat.card_of_subsingleton (0 : (i : Fin (cat.nR + cat.nL)) →
      Matrix (Fin (dimFn dims (s + i))) (Fin (dimFn dims (s + i))) (ZMod p))
    rw [hd, mul_zero, pow_zero, h1]
  · calc N ≤ 2 ^ N := (Nat.lt_two_pow_self).le
      _ ≤ p ^ N := Nat.pow_le_pow_left hp _
      _ ≤ p ^ (N * d) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ hd)

namespace EvalQTMTInst

variable (I : EvalQTMTInst)

/-- **The data of `quadratic:evaluation-problem` with any `b_σ`, under the weaker separation
hypothesis** (`transport:tree-general`, `evaluation:weaker-exclusion`): `ValidAny` with the controlled catalogue
`CatalogueOKW` in place of `CatalogueOK`. -/
structure ValidAnyW (r κ β C : ℕ) : Prop where
  base : I.base.ValidFp r
  catalogue : ∀ ρ, I.base.RepOK (decFp I.base.field.p) ρ →
    CatalogueOKW I.base.field.p I.base.m I.base.gens I.base.dims I.s I.cat ρ κ β C

/-- **`quadratic:evaluation-problem` under the weaker separation hypothesis** (`quadratic:evaluation-problem`, `evaluation:weaker-exclusion`): `Valid` (at most two active factors per summand) with the controlled catalogue
`CatalogueOKW` in place of `CatalogueOK`. -/
structure ValidW (r κ β C : ℕ) : Prop where
  base : I.base.ValidFp r
  active : ∀ c ∈ I.base.shape, (c.filter fun f => f.idx < I.s).length ≤ 2
  catalogue : ∀ ρ, I.base.RepOK (decFp I.base.field.p) ρ →
    CatalogueOKW I.base.field.p I.base.m I.base.gens I.base.dims I.s I.cat ρ κ β C

variable {I}

theorem ValidW.toAnyW {r κ β C : ℕ} (hI : I.ValidW r κ β C) : I.ValidAnyW r κ β C :=
  ⟨hI.base, hI.catalogue⟩

/-- The threshold exponent of `catalogueOK_of_W`. -/
noncomputable def bigC (I : EvalQTMTInst) : ℕ :=
  Nat.card ((i : Fin (I.cat.nR + I.cat.nL)) →
    Matrix (Fin (dimFn I.base.dims (I.s + i))) (Fin (dimFn I.base.dims (I.s + i)))
      (ZMod I.base.field.p))

/-- Under the weaker separation hypothesis, the instance is valid with any `b_σ` for the
threshold exponent `bigC I`, for which alternating-dominance of the catalogue holds trivially. -/
theorem ValidAnyW.toAny {r κ β C : ℕ} (hI : I.ValidAnyW r κ β C) : I.ValidAny r κ β I.bigC := by
  have : Fact I.base.field.p.Prime := ⟨hI.base.1⟩
  exact ⟨hI.base, fun ρ hρ => catalogueOK_of_W (hI.catalogue ρ hρ)⟩

/-- Under the weaker separation hypothesis, the instance is valid (at most two active factors per
summand) for the threshold exponent `bigC I`. -/
theorem ValidW.toValid {r κ β C : ℕ} (hI : I.ValidW r κ β C) : I.Valid r κ β I.bigC := by
  have : Fact I.base.field.p.Prime := ⟨hI.base.1⟩
  exact ⟨hI.base, hI.active, fun ρ hρ => catalogueOK_of_W (hI.catalogue ρ hρ)⟩

/-- Alternating-dominance implies the weaker separation hypothesis: an instance valid with any
`b_σ` is valid under the weaker hypothesis. -/
theorem ValidAny.toAnyW {r κ β C : ℕ} (hI : I.ValidAny r κ β C) : I.ValidAnyW r κ β C := by
  refine ⟨hI.base, fun ρ hρ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI.catalogue ρ hρ
  exact ⟨h1, h2, h3, h4, h5, h6, SecGood.mono (P := SSBClause _) h7 fun _ _ _ hS => Or.inl hS⟩

/-- Alternating-dominance implies the weaker separation hypothesis. -/
theorem Valid.toW {r κ β C : ℕ} (hI : I.Valid r κ β C) : I.ValidW r κ β C := by
  refine ⟨hI.base, hI.active, fun ρ hρ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI.catalogue ρ hρ
  exact ⟨h1, h2, h3, h4, h5, h6, SecGood.mono (P := SSBClause _) h7 fun _ _ _ hS => Or.inl hS⟩

/-- Validity under the weaker hypothesis is monotone in the number `r` of positions. -/
theorem ValidW.mono {r r' κ β C : ℕ} (hI : I.ValidW r κ β C) (hr : r ≤ r') :
    I.ValidW r' κ β C := by
  obtain ⟨⟨hp, hf, hv⟩, hact, hcat⟩ := hI
  exact ⟨⟨hp, hf, { hv with degree := hv.degree.trans hr }⟩, hact, hcat⟩

end EvalQTMTInst

end GroupIso.Deg2
