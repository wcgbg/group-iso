import GroupIso.ThreeTensor.Alg3.W19KerR.FpIns
import GroupIso.ThreeTensor.F2Tens.Semi

/-!
# No type of degree at most two over any factor embeds in `T/J(T)`, for the cover

`cubic:detection` ("no type in `𝓛₂` embeds in any `C_j`"; proof of `cubic:detection`, from `tensor:insertion-support` (ii), `tensor:insertion-support`), for the
cover `∏ G_i` of an explicit central product in the stable range and a cubic tensor product
`T = V₁ ⊗ V₂ ⊗ V₃` of natural or dual modules of the factors `j₁, j₂, j₃` over `F_p`.

`W19KerR.fp_socle` (the prime-field socle assertion of `tensor:insertion-support` (ii)) excludes
from the socle of `T/J(T)` every type occurring in degree at most two over the factors
`j₁, j₂, j₃` of the three positions. The set `𝓛₂` of `cubic:detection` is formed over all the
given representations, so `cover_socle_all` adds the types that involve a factor `i` outside
`{j₁, j₂, j₃}`:

* `G_i` acts trivially on `T` (`cube_single_trivial`), hence on every subquotient of `T`;
* a constituent of the natural module `X` of `G_i`, or of `X ⊗ X'` with `X'` also of `G_i`, on
  which `G_i` acts trivially, is trivial for the whole cover (the cover acts through `G_i`), so it
  is the trivial type, excluded by `fp_socle`;
* a constituent of `X ⊗ Y` with `Y` of another factor cannot be trivial for `G_i`: as a
  `G_i`-module `X ⊗ Y` is a sum of copies of the simple module `X`
  (`W4Bridge.natActD_addIrreducible`) without fixed vectors (`W5Cubic.fp_h0Zero_single`), so a
  `G_i`-trivial subquotient is zero (`tmul_left_le_of_trivial`, `tmul_right_le_of_trivial`).
-/

namespace GroupIso.ThreeTensor.F2Tens

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W5Cubic GroupIso.W9Cubic
  GroupIso.W19KerR GroupIso.Deg2 Matrix
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres}

/-- **The natural and dual modules of a stable factor are irreducible over `F_p`**, for a
prime-field representation of the cover that is such a module (`Cited.IsNatFp`). -/
theorem irred_of_isNatFp (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {X : Type}
    [AddCommGroup X] [Module (ZMod p) X] {ρX : Representation (ZMod p) cp.Cover X} {j : cp.ι}
    {b : Bool} (hX : Cited.IsNatFp cp j b ρX) (U : Submodule (ZMod p) X)
    (hU : ∀ x, ∀ u ∈ U, ρX x u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  obtain ⟨eX, heX⟩ := natAct_of hX
  let W : AddSubgroup (Fin (cp.factors[j]).n → (cp.factors[j]).K) :=
    U.toAddSubgroup.map eX.toAddMonoidHom
  have hW : ∀ x : cp.Cover, ∀ w ∈ W, Alg.natActD cp j b x *ᵥ w ∈ W := by
    rintro x _ ⟨u, hu, rfl⟩
    exact ⟨ρX x u, hU x u hu, heX x u⟩
  rcases W4Bridge.natActD_addIrreducible cp hcp hst j b W hW with h | h
  · left
    rw [eq_bot_iff]
    intro u hu
    have hmem : eX u ∈ W := ⟨u, hu, rfl⟩
    rw [h, AddSubgroup.mem_bot] at hmem
    exact (Submodule.mem_bot _).2 (eX.map_eq_zero_iff.1 hmem)
  · right
    rw [eq_top_iff]
    intro u _
    have hmem : eX u ∈ W := h ▸ AddSubgroup.mem_top _
    obtain ⟨u', hu', he⟩ := hmem
    rwa [eX.injective he] at hu'

/-- A representation depending only on the coordinate `j` is determined by the factor `G_j`. -/
theorem depOn_sgl {X : Type} [AddCommGroup X] [Module (ZMod p) X]
    {ρX : Representation (ZMod p) cp.Cover X} {j : cp.ι} (h : DepOn ρX j) (x : cp.Cover) :
    ρX x = ρX (sgl cp j (x j)) :=
  h _ _ (by simp [sgl])

/-- **Irreducibility under the factor alone.** -/
theorem irred_single (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {X : Type}
    [AddCommGroup X] [Module (ZMod p) X] {ρX : Representation (ZMod p) cp.Cover X} {j : cp.ι}
    {b : Bool} (hX : Cited.IsNatFp cp j b ρX) (U : Submodule (ZMod p) X)
    (hU : ∀ a, ∀ u ∈ U, ρX (sgl cp j a) u ∈ U) : U = ⊥ ∨ U = ⊤ := by
  obtain ⟨eX, heX⟩ := natAct_of hX
  refine irred_of_isNatFp hcp hst hX U fun x u hu => ?_
  rw [depOn_sgl (depOn_of heX) x]
  exact hU _ u hu

variable {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂]
  [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]
  {ρ₁ : Representation (ZMod p) cp.Cover V₁} {ρ₂ : Representation (ZMod p) cp.Cover V₂}
  {ρ₃ : Representation (ZMod p) cp.Cover V₃}

/-- **A factor outside the three positions acts trivially on `T`.** -/
theorem cube_single_trivial {j₁ j₂ j₃ : cp.ι} (d₁ : DepOn ρ₁ j₁) (d₂ : DepOn ρ₂ j₂)
    (d₃ : DepOn ρ₃ j₃) {i : cp.ι} (hi : i ∉ [j₁, j₂, j₃]) (a : ↥(cp.factors[i]).group) :
    cubeRep ρ₁ ρ₂ ρ₃ (sgl cp i a) = 1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  show TensorProduct.map (ρ₁ (sgl cp i a)) (TensorProduct.map (ρ₂ (sgl cp i a))
    (ρ₃ (sgl cp i a))) = 1
  rw [d₁.single_ne (Ne.symm hi.1) a, d₂.single_ne (Ne.symm hi.2.1) a,
    d₃.single_ne (Ne.symm hi.2.2) a]
  simp only [Module.End.one_eq_id, TensorProduct.map_id]

/-- **No type of degree at most two over any factors embeds in `T/J(T)`** (`cubic:detection`,
for the cover). Let `cp` be a valid explicit central product in the stable range, `V₁, V₂, V₃`
natural or dual modules of its factors `j₁, j₂, j₃` over `F_p` (`Cited.IsNatFp`), and `js` any list
of factors. No nonzero simple submodule `S/J(T)` of `T/J(T)` occurs in degree at most two over
the factors in `js` (`Cited.OccursDeg2Fp`): it is not trivial, and not isomorphic to a simple
subquotient of a natural or dual module of a factor in `js` or of the tensor product of two such.
This extends `W19KerR.fp_socle` (the case `js = [j₁, j₂, j₃]`). -/
theorem cover_socle_all (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    {j₁ j₂ j₃ : cp.ι} {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp j₁ b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp j₂ b₂ ρ₂) (h₃ : Cited.IsNatFp cp j₃ b₃ ρ₃) (js : List cp.ι)
    (S : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) S (pairingSub ρ₁ ρ₂ ρ₃))
    (hne : S ≠ pairingSub ρ₁ ρ₂ ρ₃) :
    ¬Cited.OccursDeg2Fp cp js (cubeRep ρ₁ ρ₂ ρ₃) S (pairingSub ρ₁ ρ₂ ρ₃) := by
  obtain ⟨e₁, he₁⟩ := natAct_of h₁
  obtain ⟨e₂, he₂⟩ := natAct_of h₂
  obtain ⟨e₃, he₃⟩ := natAct_of h₃
  have hsoc := fp_socle hcp hst h₁ h₂ h₃ S hs hne
  have htrivT : ∀ i, i ∉ [j₁, j₂, j₃] → ∀ (a : ↥(cp.factors[i]).group),
      ∀ x ∈ S, cubeRep ρ₁ ρ₂ ρ₃ (sgl cp i a) x - x ∈ pairingSub ρ₁ ρ₂ ρ₃ := by
    intro i hi a x _
    rw [cube_single_trivial (depOn_of he₁) (depOn_of he₂) (depOn_of he₃) hi a,
      one_apply_eq_self, sub_self]
    exact zero_mem _
  intro hd
  rcases hd with htriv | ⟨i, -, b, X, iX, mX, ρX, hX, N', P', hsq, hiso⟩ |
    ⟨i, -, i', -, b, b', X, Y, iX, mX, iY, mY, ρX, ρY, hX, hY, N', P', hsq, hiso⟩
  · exact hsoc (Or.inl htriv)
  · by_cases hi : i ∈ [j₁, j₂, j₃]
    · exact hsoc (Or.inr (Or.inl ⟨i, hi, b, X, iX, mX, ρX, hX, N', P', hsq, hiso⟩))
    obtain ⟨eX, heX⟩ := natAct_of hX
    obtain ⟨hsq', -⟩ := (isq_iff _ _ _).1 hsq
    have hiso' := sqIso_symm hs hsq' hiso
    have hallN : ∀ x, ∀ y ∈ N', ρX x y - y ∈ P' := by
      intro x
      rw [depOn_sgl (depOn_of heX) x]
      exact fix_of_sqIso hsq'.invN hiso' (htrivT i hi (x i))
    exact hsoc (Or.inl fun x => fix_of_sqIso hs.invN hiso (hallN x))
  · by_cases hin : i ∈ [j₁, j₂, j₃] ∧ i' ∈ [j₁, j₂, j₃]
    · exact hsoc (Or.inr (Or.inr ⟨i, hin.1, i', hin.2, b, b', X, Y, iX, mX, iY, mY, ρX, ρY, hX,
        hY, N', P', hsq, hiso⟩))
    obtain ⟨eX, heX⟩ := natAct_of hX
    obtain ⟨eY, heY⟩ := natAct_of hY
    have := finiteDimensional_of hcp eX
    have := finiteDimensional_of hcp eY
    have dX := depOn_of heX
    have dY := depOn_of heY
    obtain ⟨hsq', hne'⟩ := (isq_iff _ _ _).1 hsq
    have hiso' := sqIso_symm hs hsq' hiso
    have hfacN : ∀ k, k ∉ [j₁, j₂, j₃] → ∀ (a : ↥(cp.factors[k]).group),
        ∀ y ∈ N', (ρX.tprod ρY) (sgl cp k a) y - y ∈ P' := fun k hk a =>
      fix_of_sqIso hsq'.invN hiso' (htrivT k hk a)
    by_cases hi : i ∈ [j₁, j₂, j₃]
    · -- `i' ∉ {j₁, j₂, j₃}`, so `i' ≠ i`: `G_{i'}` acts on `Y` only
      have hi' : i' ∉ [j₁, j₂, j₃] := fun h => hin ⟨hi, h⟩
      have hii' : i ≠ i' := fun h => hi' (h ▸ hi)
      refine hne' (le_antisymm ?_ hsq'.le)
      refine tmul_right_le_of_trivial (fun a => ρY (sgl cp i' a))
        (A := fun a => (ρX.tprod ρY) (sgl cp i' a)) (fun a => ?_)
        (irred_single hcp hst hY) (fun v hv => ?_) (fun a => hsq'.invP _) hsq'.le (hfacN i' hi')
      · rw [Representation.tprod_apply, dX.single_ne hii' a]
        rfl
      · have h0 := h0Zero_tprod_right ρX ρY (sgl cp i') (fun a => dX.single_ne hii' a)
          (fp_h0Zero_single hcp hst heY) v (AddSubgroup.mem_top _) fun a => by
            rw [MonoidHom.comp_apply, hv a, sub_self]
            exact AddSubgroup.zero_mem _
        exact AddSubgroup.mem_bot.1 h0
    by_cases hii' : i' = i
    · -- the cover acts on `X ⊗ Y` through `G_i`
      subst hii'
      have hallN : ∀ x, ∀ y ∈ N', (ρX.tprod ρY) x y - y ∈ P' := by
        intro x
        have e : (ρX.tprod ρY) x = (ρX.tprod ρY) (sgl cp i' (x i')) := by
          rw [Representation.tprod_apply, Representation.tprod_apply, depOn_sgl dX x,
            depOn_sgl dY x]
        rw [e]
        exact hfacN i' hi (x i')
      exact hsoc (Or.inl fun x => fix_of_sqIso hs.invN hiso (hallN x))
    · -- `G_i` acts on `X` only
      refine hne' (le_antisymm ?_ hsq'.le)
      refine tmul_left_le_of_trivial (fun a => ρX (sgl cp i a))
        (A := fun a => (ρX.tprod ρY) (sgl cp i a)) (fun a => ?_)
        (irred_single hcp hst hX) (fun v hv => ?_) (fun a => hsq'.invP _) hsq'.le (hfacN i hi)
      · rw [Representation.tprod_apply, dY.single_ne hii' a]
        rfl
      · have h0 := h0Zero_tprod_left ρX ρY (sgl cp i) (fp_h0Zero_single hcp hst heX)
          (fun a => dY.single_ne hii' a) v (AddSubgroup.mem_top _) fun a => by
            rw [MonoidHom.comp_apply, hv a, sub_self]
            exact AddSubgroup.zero_mem _
        exact AddSubgroup.mem_bot.1 h0

end GroupIso.ThreeTensor.F2Tens
