import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Coord
import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Facts
import GroupIso.ThreeTensor.TTI2.Deep.W16Pair.Defs

/-!
# The balanced one-pair pattern: the slices of the calls of Step G7

The setting of `W17Bal.Math` on the comparison `g = W9Deep.tCall C f` of a call `f` on which
Step G7 runs (`W12G7.G7Hyp`) in the one-pair pattern with unpaired argument `i` (`tensor:affine-reduction`; `tensor:pairing-coordinate-formulas`(iii)):

* `slcN_L`: the action `ρ_h` on `Z` is the action on slices (`W17Bal.slcN_shapeMat`);
* `slcN_insV`, `unslcN_single`: the slices of a listed insertion `κ_i(e_a ⊗ η)` (`W9Deep.insV`);
* `irrOn_g`: the arguments of the call are irreducible under the preimage `D̂` of the selected
  classical product (`W13Cover.arg_D`, `tensor:pairing-map-its-parameters`);
* `mem_jSpan_iff`: when only the arguments `j`, `l` other than `i` are paired, `J(Z)` is the space
  of vectors whose slices are invariant pairings (`tensor:pairing-map-its-parameters`,
  `(tensor:g7-one-pairing)`);
* `setting_g`: the first listed basis vector of `B_i` is a nonzero invariant pairing, and with
  `D̂` normal and the paired arguments irreducible under `D̂` this is a `W17Bal.Setting`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Bal

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (Tri eG eG_val shapeDim_root)
open GroupIso.W9Deep (othJ othL insG insV jPart jBasis bSp lcC1 tCall zDim)
open GroupIso.W10Deep (jSpan)
open GroupIso.W12Cubic (Dh vmat vmat_apply)
open GroupIso.W16Jz (IrrOn pairSp commSub)
open GroupIso.W12G7 (G7Hyp)

/-! ### The action -/

/-- **The action `ρ_h` on `Z` is the action on slices.** -/
theorem slcN_L {K : Type*} [Field K] {I : QTMTInst} (hs : I.shape = rootShape) {i : ℕ}
    (hi : i < 3) (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (h : I.H)
    (t : Fin I.D → K) :
    slcN I.d i (I.L ρ h *ᵥ t) = act (ρ i) (ρ (othJ i)) (ρ (othL i)) h (slcN I.d i t) := by
  obtain ⟨field, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩ := I
  simp only at hs
  subst hs
  exact slcN_shapeMat _ _ (fun i => ρ i h) hi t

theorem D_eq {I : QTMTInst} (hs : I.shape = rootShape) : I.D = I.d 0 * I.d 1 * I.d 2 := by
  rw [QTMTInst.D, hs, shapeDim_root]

/-! ### Insertions -/

section Ins

variable {p : ℕ} [Fact p.Prime]

/-- **The slices of a listed insertion** `κ_i(e_a ⊗ η)`: the slice `a` is the matrix of `η`, the
other slices vanish. -/
theorem slcN_insV {I : QTMTInst} (hD : I.D = I.d 0 * I.d 1 * I.d 2) {i : ℕ} (hi : i < 3)
    {a : ℕ} (η : FVec) (k : Fin (I.d i)) :
    slcN I.d i (decVec (decFp p) I.D (insV I i a η)) k =
      if (k : ℕ) = a then vmat (decVec (decFp p) (I.d (othJ i) * I.d (othL i)) η) else 0 := by
  funext r s
  obtain ⟨h1, h2, h3, h4⟩ := idx_spec I.d hi k.2 r.2 s.2
  have hz : idx I.d i k r s < I.D := hD ▸ h1
  show vN _ (idx I.d i k r s) = _
  simp only [vN]
  rw [dite_eq_left hz]
  simp only [decVec, insV, zDim]
  revert k r s
  interval_cases i
  · intro (k : Fin (I.d 0)) (r : Fin (I.d 1)) (s : Fin (I.d 2)) h1 h2 h3 h4 hz
    have e1 : idx I.d 0 k r s = s + I.d 2 * r + I.d 1 * I.d 2 * k := by simp [idx]
    obtain ⟨-, e2, -, -⟩ := GroupIso.W10Deep.tri_arith (t0 := (k : ℕ)) r.2 s.2
    obtain ⟨e3, -, -, -⟩ := GroupIso.W10Deep.tri_arith (t0 := (k : ℕ)) r.2 s.2
    rw [insG, GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ (hD ▸ hz), e1, e3, e2]
    by_cases hk : (k : ℕ) = a
    · rw [ite_eq_left (by simpa using hk), ite_eq_left hk]
      change _ = decVec (decFp p) (I.d 1 * I.d 2) η (finProdFinEquiv (r, s))
      simp only [decVec, finProdFinEquiv_apply_val]
      rfl
    · rw [ite_eq_right (by simpa using hk), ite_eq_right hk]
      exact Nat.cast_zero
  · intro (k : Fin (I.d 1)) (r : Fin (I.d 0)) (s : Fin (I.d 2)) h1 h2 h3 h4 hz
    have e1 : idx I.d 1 k r s = s + I.d 2 * k + I.d 1 * I.d 2 * r := by simp [idx]
    obtain ⟨e3, e4, e5, e6⟩ := GroupIso.W10Deep.tri_arith (t0 := (r : ℕ)) k.2 s.2
    have e7 : (s + I.d 2 * k + I.d 1 * I.d 2 * r) / I.d 2 % I.d 1 = k := by
      rw [e5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
    rw [insG, GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ (hD ▸ hz), e1, e7, e3, e6]
    by_cases hk : (k : ℕ) = a
    · rw [ite_eq_left (by simpa using hk), ite_eq_left hk]
      change _ = decVec (decFp p) (I.d 0 * I.d 2) η (finProdFinEquiv (r, s))
      simp only [decVec, finProdFinEquiv_apply_val]
      rw [show (r : ℕ) * I.d 2 + s = s + I.d 2 * r by ring]
      rfl
    · rw [ite_eq_right (by simpa using hk), ite_eq_right hk]
      exact Nat.cast_zero
  · intro (k : Fin (I.d 2)) (r : Fin (I.d 0)) (s : Fin (I.d 1)) h1 h2 h3 h4 hz
    have e1 : idx I.d 2 k r s = k + I.d 2 * s + I.d 1 * I.d 2 * r := by simp [idx]
    obtain ⟨-, -, e5, e6⟩ := GroupIso.W10Deep.tri_arith (t0 := (r : ℕ)) s.2 k.2
    have hI : insG 2 (I.d 0 * I.d 1 * I.d 2) (I.d 1) (I.d 2) a η =
        (List.range (I.d 0 * I.d 1 * I.d 2)).map fun z =>
          if z % I.d 2 == a then [GroupIso.Deg2.Alg2.FpA.vel η (z / I.d 2)] else [0] := rfl
    rw [hI, GroupIso.Deg2.Alg2.FpA.getD_map_range _ _ (hD ▸ hz), e1, e6, e5]
    by_cases hk : (k : ℕ) = a
    · rw [ite_eq_left (by simpa using hk), ite_eq_left hk]
      change _ = decVec (decFp p) (I.d 0 * I.d 1) η (finProdFinEquiv (r, s))
      simp only [decVec, finProdFinEquiv_apply_val]
      rfl
    · rw [ite_eq_right (by simpa using hk), ite_eq_right hk]
      exact Nat.cast_zero

/-- **The vector of a single slice** `vmat η` at `k` is the listed insertion `κ_i(e_k ⊗ η)`. -/
theorem unslcN_single {I : QTMTInst} (hD : I.D = I.d 0 * I.d 1 * I.d 2) {i : ℕ} (hi : i < 3)
    (η : FVec) (k : Fin (I.d i)) :
    unslcN I.d i I.D (Pi.single k (vmat (decVec (decFp p) (I.d (othJ i) * I.d (othL i)) η))) =
      decVec (decFp p) I.D (insV I i k η) := by
  rw [← unslcN_slcN hi hD (decVec (decFp p) I.D (insV I i k η))]
  congr 1
  funext k'
  rw [slcN_insV hD hi η k', Pi.single_apply]
  by_cases h : k' = k
  · rw [ite_eq_left h, ite_eq_left (congrArg Fin.val h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (Fin.ext e))]

end Ins

/-! ### The calls of Step G7 -/

/-- **The pairing `N₀`**: the first listed basis vector of `B_i = (V_j ⊗ V_l)^D`. -/
noncomputable def eta0 (C : ℕ) (I : QTMTInst) (i : ℕ) : FVec := (bSp C I (othJ i) (othL i)).headD []

section Calls

variable {R : TRoot} {C : ℕ} {f : CallSt}

/-- **The arguments of the comparison of Step G7 are irreducible under `D̂`** (`W13Cover.arg_D`,
as in `W16Jz.jz_correct`). -/
theorem irrOn_g (hC : lcC1 ≤ C) (hf : G7Hyp R C f) [Fact (tCall C f).1.field.p.Prime]
    {ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i)) (Fin ((tCall C f).1.d i))
      (ZMod (tCall C f).1.field.p)}
    (hρ : (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ) :
    ∀ k < 3, IrrOn (Dh C (tCall C f) ρ) (ρ k) := by
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  intro k hk
  have hmult : ∀ sg w, GroupIso.W6Deep.locK (tCall C f).1 k = some (sg, w) → w.length < 2 := by
    intro sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hf.exit2 k hk
    exact hf.paper k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  obtain ⟨hD, -⟩ := GroupIso.W13Cover.arg_D hg hk (hf.irr k hk) (hf.prim k hk) hC hf.init
    (hf.exit2 k hk) hmult hρ
  exact GroupIso.W16Jz.irrOn_of hD

/-- The listed basis of `B_i` is empty when `B_i` is not paired. -/
theorem jPart_nil {I : QTMTInst} {i : ℕ} (h : GroupIso.W16Pair.pairB C I i = false) :
    jPart C I i = [] := by
  unfold GroupIso.W16Pair.pairB at h
  have h0 : (bSp C I (othJ i) (othL i)).length = 0 := by simpa using h
  rw [jPart, List.length_eq_zero_iff.1 h0, List.flatMap_nil]

/-! ### The pairing submodule in the one-pair pattern -/

section JSpan

variable {g : CallSt} (hg : TInv R g) (hC : lcC1 ≤ C) [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg g k)
  {i : ℕ} (hi : i < 3) (hpo : ∀ i' < 3, i' ≠ i → GroupIso.W16Pair.pairB C g.1 i' = false)
include hg hC hρ hirr hi hpo

omit hpo hi in
/-- The decoded listed basis vectors of `B_i` are invariant pairings. -/
theorem vmat_mem {η : FVec} (hη : η ∈ bSp C g.1 (othJ i) (othL i)) :
    vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) η) ∈
      pairSp (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) :=
  (GroupIso.W16Jz.span_bB hg hC hρ hirr i _).1 (Submodule.subset_span ⟨η, hη, rfl⟩)

/-- **In the one-pair pattern, `J(Z)` is the space of vectors whose slices are invariant
pairings** (`tensor:pairing-map-its-parameters`). -/
theorem mem_jSpan_iff (t : Fin g.1.D → ZMod g.1.field.p) :
    t ∈ jSpan C g ↔ InJ (ρ (othJ i)) (ρ (othL i)) (Dh C g ρ) (slcN g.1.d i t) := by
  have hD : g.1.D = g.1.d 0 * g.1.d 1 * g.1.d 2 := D_eq hg.shape
  have hjB : ∀ v ∈ jBasis C g.1, v ∈ jPart C g.1 i := by
    intro v hv
    simp only [jBasis, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · by_cases h0 : i = 0
      · subst h0; exact hv
      · rw [jPart_nil (hpo 0 (by norm_num) (Ne.symm h0))] at hv; simp at hv
    · by_cases h1 : i = 1
      · subst h1; exact hv
      · rw [jPart_nil (hpo 1 (by norm_num) (Ne.symm h1))] at hv; simp at hv
    · by_cases h2 : i = 2
      · subst h2; exact hv
      · rw [jPart_nil (hpo 2 (by norm_num) (Ne.symm h2))] at hv; simp at hv
  constructor
  · intro ht
    let S : Submodule (ZMod g.1.field.p) (Fin g.1.D → ZMod g.1.field.p) :=
      { carrier := {t | InJ (ρ (othJ i)) (ρ (othL i)) (Dh C g ρ) (slcN g.1.d i t)}
        add_mem' := fun {a b} ha hb k => by
          rw [slcN_add]; exact Submodule.add_mem _ (ha k) (hb k)
        zero_mem' := fun k => by
          have : slcN (K := ZMod g.1.field.p) g.1.d i (0 : Fin g.1.D → ZMod g.1.field.p) = 0 := by
            have := slcN_smul (K := ZMod g.1.field.p) (d := g.1.d) (i := i) 0
              (0 : Fin g.1.D → ZMod g.1.field.p)
            rwa [zero_smul, zero_smul] at this
          rw [this]; exact Submodule.zero_mem _
        smul_mem' := fun c a ha k => by
          rw [slcN_smul]; exact Submodule.smul_mem _ _ (ha k) }
    refine (Submodule.span_le (p := S)).2 ?_ ht
    rintro _ ⟨v, hv, rfl⟩ k
    obtain ⟨η, hη, hv'⟩ := List.mem_flatMap.1 (hjB v hv)
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv'
    rw [slcN_insV hD hi η k]
    split_ifs
    · exact vmat_mem hg hC hρ hirr hη
    · exact Submodule.zero_mem _
  · intro hT
    rw [← unslcN_slcN hi hD t]
    have hsum : slcN g.1.d i t = ∑ k, Pi.single k (slcN g.1.d i t k) :=
      (Finset.univ_sum_single _).symm
    rw [hsum, show unslcN g.1.d i g.1.D (∑ k, Pi.single k (slcN g.1.d i t k)) =
      unslcL g.1.d i g.1.D (∑ k, Pi.single k (slcN g.1.d i t k)) from rfl, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    have key : ∀ η' ∈ spanVecs (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
        (bSp C g.1 (othJ i) (othL i)), unslcL g.1.d i g.1.D (Pi.single k (vmat η')) ∈ jSpan C g := by
      intro η' hη'
      refine Submodule.span_induction (fun w hw => ?_) ?_ (fun x y _ _ hx hy => ?_)
        (fun c x _ hx => ?_) hη'
      · obtain ⟨η, hη, rfl⟩ := hw
        show unslcN _ _ _ _ ∈ _
        rw [unslcN_single hD hi η k]
        refine Submodule.subset_span ⟨_, ?_, rfl⟩
        simp only [jBasis, List.mem_append]
        have hm : insV g.1 i k η ∈ jPart C g.1 i :=
          List.mem_flatMap.2 ⟨η, hη, List.mem_map.2 ⟨k, List.mem_range.2 k.2, rfl⟩⟩
        interval_cases i
        · exact Or.inl (Or.inl hm)
        · exact Or.inl (Or.inr hm)
        · exact Or.inr hm
      · rw [map_zero, Pi.single_zero, map_zero]; exact Submodule.zero_mem _
      · rw [map_add, Pi.single_add, map_add]; exact Submodule.add_mem _ hx hy
      · rw [map_smul, Pi.single_smul, map_smul]; exact Submodule.smul_mem _ _ hx
    have hk := hT k
    have e : vmat (vmat.symm (slcN g.1.d i t k)) = slcN g.1.d i t k := LinearEquiv.apply_symm_apply _ _
    rw [← e]
    refine key _ ((GroupIso.W16Jz.span_bB hg hC hρ hirr i _).2 ?_)
    rw [e]; exact hk

omit hpo hi in
/-- **The setting of `W17Bal.Math`**: `D̂` is normal, the paired arguments are irreducible under
`D̂`, and the first listed basis vector of `B_i` is a nonzero invariant pairing. -/
theorem setting_g (hD : ∀ k < 3, IrrOn (Dh C g ρ) (ρ k))
    (hp : GroupIso.W16Pair.pairB C g.1 i = true) :
    Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) := by
  have hlen : 0 < (bSp C g.1 (othJ i) (othL i)).length := by
    simpa [GroupIso.W16Pair.pairB] using hp
  have hmem : eta0 C g.1 i ∈ bSp C g.1 (othJ i) (othL i) := by
    unfold eta0
    obtain ⟨a, l, e⟩ := List.exists_cons_of_length_pos hlen
    rw [e]; exact List.mem_cons_self
  refine ⟨GroupIso.W16Jz.dh_normal hg hC hρ, hD _ (GroupIso.W16Jz.othJ_lt' i),
    hD _ (GroupIso.W16Jz.othL_lt' i), vmat_mem hg hC hρ hirr hmem, ?_⟩
  intro h0
  have hli := FpLA.kernel_linearIndependent (p := g.1.field.p)
    (GroupIso.W9Deep.bRows C g.1 (othJ i) (othL i)).length (g.1.d (othJ i) * g.1.d (othL i))
    (GroupIso.W9Deep.bRows C g.1 (othJ i) (othL i))
  have h1 := hli.ne_zero ⟨0, hlen⟩
  apply h1
  have e0 : ∀ (L : List FVec) (h : 0 < L.length), L[(⟨0, h⟩ : Fin L.length)] = L.headD [] := by
    intro L h
    cases L with
    | nil => simp at h
    | cons a l => rfl
  have e1 := e0 (bSp C g.1 (othJ i) (othL i)) hlen
  change decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
    (bSp C g.1 (othJ i) (othL i))[(⟨0, hlen⟩ : Fin _)] = 0
  rw [e1]
  exact vmat.injective (by rw [show (bSp C g.1 (othJ i) (othL i)).headD [] = eta0 C g.1 i from rfl,
    h0, map_zero])

end JSpan

end Calls

end GroupIso.W17Bal
