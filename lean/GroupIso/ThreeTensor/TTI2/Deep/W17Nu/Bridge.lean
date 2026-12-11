import GroupIso.ThreeTensor.TTI2.Deep.W17Nu.Types
import GroupIso.ThreeTensor.TTI2.Deep.W14Run.Nu
import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Arg
import GroupIso.ThreeTensor.TTI2.Deep.G6.W13Cover.Joint

/-!
# The two forms of the measure `ν` agree on the calls reaching Step G6

The measure `ν` of `tensor:tensor-details` ("the dimension of one copy of each distinct selected
natural module; repeated occurrences are counted once", with the required duals of `tensor:g7-offdiagonal-progress` and the tagging of the six occurrences of `tensor:g7-image-budget`) appears in two forms:
`W14Run.nu` (the sum of the dimensions of the distinct types of the six occurrences, the three
arguments and their formal duals, for the preimage `D̂` of the selected classical product) and
`W14G7P.nuSel` (the sum of the prime-field dimensions of the distinct nontrivial simple
constituents of the selected classical product `D` on `V ⊕ V^*`, `V = V_0 ⊕ V_1 ⊕ V_2`).

`nu_eq_nuSel_of`: on a call whose arguments are irreducible natural modules of large classical
components of multiplicity one (the calls reaching Step G6), the two agree. Proof: `V ⊕ V^*` is the
direct sum of the six occurrences (`occEmb`, `occPrj`, `occDecomp`), each embedded equivariantly
(`occ_equivariant`); each occurrence is simple and nontrivial for `D̂` (`W13Cover.arg_D` for the
arguments, and by orthogonality for the duals, `dual_irr`); so `typeSum` is the sum over the
isomorphism classes (`Decomp.typeSum_eq`), and an isomorphism of two occurrences inside `V ⊕ V^*`
is an intertwiner of the occurrences (`Decomp.iso_iff`), which is `W14Run.SameType`.

Not a numbered environment.
-/

namespace GroupIso.W17Nu

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.MatrixGroup (GLin Vec liftGroup)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.W13Cover (ιK rhoJ_embed)
open GroupIso.Deg2.R2bStruct (embed embed_apply)
open GroupIso.W14Run (occIdx occDim occMat SameType reps nu)
open GroupIso.W14G7P (nuSel selD withDual typeSum IsoSQ)

/-! ### Blocks of `V = V_0 ⊕ V_1 ⊕ V_2` and of its dual -/

section Blocks

variable (I : QTMTInst)

/-- The projection of `V_0 ⊕ V_1 ⊕ V_2` onto `V_k`. -/
def blkP {k : ℕ} (hk : k < 3) :
    Vec I.field.p (jDim I) →ₗ[ZMod I.field.p] (Fin (I.d k) → ZMod I.field.p) :=
  LinearMap.funLeft (ZMod I.field.p) (ZMod I.field.p)
    (fun t : Fin (I.d k) => (⟨offJ I k + t, by have := offJ_add_le I hk; omega⟩ : Fin (jDim I)))

theorem blkP_apply {k : ℕ} (hk : k < 3) (w : Vec I.field.p (jDim I)) (t : Fin (I.d k)) :
    blkP I hk w t = w ⟨offJ I k + t, by have := offJ_add_le I hk; omega⟩ := rfl

theorem blkP_ιK {k : ℕ} (hk : k < 3) (v : Fin (I.d k) → ZMod I.field.p) :
    blkP I hk (ιK I k v) = v := by
  funext t
  rw [blkP_apply, embed_apply, dite_eq_left (by simp)]
  congr 1; ext; simp

theorem blkP_ιK_ne {k k' : ℕ} (hk : k < 3) (hk' : k' < 3) (hne : k ≠ k')
    (v : Fin (I.d k) → ZMod I.field.p) : blkP I hk' (ιK I k v) = 0 := by
  funext t
  rw [blkP_apply, embed_apply, dite_eq_right]
  · rfl
  rintro ⟨h1, h2⟩
  have ht := t.2
  simp only at h1 h2
  interval_cases k <;> interval_cases k' <;> simp_all [offJ] <;> omega

theorem sum_ιK_blkP (w : Vec I.field.p (jDim I)) :
    ιK I 0 (blkP I (by norm_num) w) + ιK I 1 (blkP I (by norm_num) w) +
      ιK I 2 (blkP I (by norm_num) w) = w := by
  funext i
  have hi := i.2
  simp only [Pi.add_apply, embed_apply, blkP_apply, offJ, List.getD_cons_zero,
    List.getD_cons_succ]
  unfold jDim at hi
  by_cases h0 : (i : ℕ) < I.d 0
  · rw [dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
    simp only [add_zero]; congr 1; ext; simp
  · by_cases h1 : (i : ℕ) < I.d 0 + I.d 1
    · rw [dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_right (by omega)]
      simp only [zero_add, add_zero]; congr 1; ext; simp; omega
    · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      simp only [zero_add]; congr 1; ext; simp; omega

/-- The embedding of `V_k^*` into `V^*`: `v ↦ (w ↦ v ⬝ (w restricted to V_k))`. -/
def dualE {k : ℕ} (hk : k < 3) :
    (Fin (I.d k) → ZMod I.field.p) →ₗ[ZMod I.field.p]
      Module.Dual (ZMod I.field.p) (Vec I.field.p (jDim I)) :=
  LinearMap.mk₂ (ZMod I.field.p) (fun v w => v ⬝ᵥ blkP I hk w)
    (fun v v' w => by rw [add_dotProduct])
    (fun c v w => by rw [smul_dotProduct])
    (fun v w w' => by rw [map_add, dotProduct_add])
    (fun c v w => by rw [map_smul, dotProduct_smul])

theorem dualE_apply {k : ℕ} (hk : k < 3) (v : Fin (I.d k) → ZMod I.field.p)
    (w : Vec I.field.p (jDim I)) : dualE I hk v w = v ⬝ᵥ blkP I hk w := rfl

/-- The projection of `V^*` onto `V_k^*`: the values on the unit vectors of `V_k`. -/
noncomputable def dualP {k : ℕ} (_hk : k < 3) :
    Module.Dual (ZMod I.field.p) (Vec I.field.p (jDim I)) →ₗ[ZMod I.field.p]
      (Fin (I.d k) → ZMod I.field.p) where
  toFun l t := l (ιK I k (Pi.single t 1))
  map_add' l l' := by funext t; simp
  map_smul' c l := by funext t; simp

theorem dualP_apply {k : ℕ} (hk : k < 3) (l : Module.Dual (ZMod I.field.p) (Vec I.field.p (jDim I)))
    (t : Fin (I.d k)) : dualP I hk l t = l (ιK I k (Pi.single t 1)) := rfl

theorem dualP_dot {k : ℕ} (hk : k < 3) (l : Module.Dual (ZMod I.field.p) (Vec I.field.p (jDim I)))
    (u : Fin (I.d k) → ZMod I.field.p) : dualP I hk l ⬝ᵥ u = l (ιK I k u) := by
  conv_rhs => rw [← Finset.univ_sum_single u]
  rw [map_sum, map_sum, dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : Pi.single t (u t) = u t • Pi.single t (1 : ZMod I.field.p) := by
    ext s
    by_cases hs : s = t
    · subst hs; simp
    · simp [hs]
  rw [dualP_apply, e, map_smul, map_smul, smul_eq_mul, mul_comm]

theorem dualP_dualE {k : ℕ} (hk : k < 3) (v : Fin (I.d k) → ZMod I.field.p) :
    dualP I hk (dualE I hk v) = v := by
  funext t
  rw [dualP_apply, dualE_apply, blkP_ιK, dotProduct_single, mul_one]

theorem dualP_dualE_ne {k k' : ℕ} (hk : k < 3) (hk' : k' < 3) (hne : k ≠ k')
    (v : Fin (I.d k) → ZMod I.field.p) : dualP I hk' (dualE I hk v) = 0 := by
  funext t
  rw [dualP_apply, dualE_apply, blkP_ιK_ne I hk' hk (Ne.symm hne), dotProduct_zero]
  rfl

theorem sum_dualE_dualP (l : Module.Dual (ZMod I.field.p) (Vec I.field.p (jDim I))) :
    dualE I (by norm_num : (0 : ℕ) < 3) (dualP I (by norm_num) l) +
      dualE I (by norm_num : (1 : ℕ) < 3) (dualP I (by norm_num) l) +
      dualE I (by norm_num : (2 : ℕ) < 3) (dualP I (by norm_num) l) = l := by
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.add_apply, dualE_apply, dualP_dot]
  rw [← map_add, ← map_add, sum_ιK_blkP]

end Blocks

/-! ### The six occurrences inside `V ⊕ V^*` -/

section Occ

variable (I : QTMTInst)

theorem occIdx_lt (a : Fin 6) : occIdx a < 3 := Nat.mod_lt _ (by norm_num)

/-- The space `V ⊕ V^*` on which `nuSel` is computed. -/
abbrev WW : Type := Vec I.field.p (jDim I) × Module.Dual (ZMod I.field.p) (Vec I.field.p (jDim I))

/-- **The embedding of the occurrence `a`** into `V ⊕ V^*`: the argument `V_a` (`a < 3`) into
`V`, the formal dual `V_{a-3}^*` (`a ≥ 3`) into `V^*`. -/
noncomputable def occEmb (a : Fin 6) :
    (Fin (I.d (occIdx a)) → ZMod I.field.p) →ₗ[ZMod I.field.p] WW I :=
  if a.val < 3 then (LinearMap.inl (ZMod I.field.p) _ _).comp (ιK I (occIdx a))
  else (LinearMap.inr (ZMod I.field.p) _ _).comp (dualE I (occIdx_lt a))

/-- **The projection onto the occurrence `a`.** -/
noncomputable def occPrj (a : Fin 6) :
    WW I →ₗ[ZMod I.field.p] (Fin (I.d (occIdx a)) → ZMod I.field.p) :=
  if a.val < 3 then (blkP I (occIdx_lt a)).comp (LinearMap.fst (ZMod I.field.p) _ _)
  else (dualP I (occIdx_lt a)).comp (LinearMap.snd (ZMod I.field.p) _ _)

theorem occEmb_lt {a : Fin 6} (ha : a.val < 3) (v : Fin (I.d (occIdx a)) → ZMod I.field.p) :
    occEmb I a v = (ιK I (occIdx a) v, 0) := by
  simp [occEmb, ha]

theorem occEmb_ge {a : Fin 6} (ha : ¬ a.val < 3) (v : Fin (I.d (occIdx a)) → ZMod I.field.p) :
    occEmb I a v = (0, dualE I (occIdx_lt a) v) := by
  simp [occEmb, ha]

theorem occPrj_lt {a : Fin 6} (ha : a.val < 3) (x : WW I) :
    occPrj I a x = blkP I (occIdx_lt a) x.1 := by
  simp [occPrj, ha]

theorem occPrj_ge {a : Fin 6} (ha : ¬ a.val < 3) (x : WW I) :
    occPrj I a x = dualP I (occIdx_lt a) x.2 := by
  simp [occPrj, ha]

theorem occIdx_inj {a b : Fin 6} (hab : a ≠ b) (h : (a.val < 3 ↔ b.val < 3)) :
    occIdx a ≠ occIdx b := by
  intro e
  apply hab
  unfold occIdx at e
  ext
  have := a.2; have := b.2
  by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3 <;> simp_all <;> omega

/-- **`V ⊕ V^*` is the direct sum of the six occurrences.** -/
theorem occDecomp [Fact I.field.p.Prime] : Decomp (K := ZMod I.field.p) (occEmb I) (occPrj I) where
  pi a v := by
    by_cases ha : a.val < 3
    · rw [occEmb_lt I ha, occPrj_lt I ha, blkP_ιK]
    · rw [occEmb_ge I ha, occPrj_ge I ha, dualP_dualE]
  po a b hab v := by
    by_cases ha : a.val < 3 <;> by_cases hb : b.val < 3
    · rw [occEmb_lt I ha, occPrj_lt I hb]
      exact blkP_ιK_ne I (occIdx_lt a) (occIdx_lt b) (occIdx_inj hab (by simp [ha, hb])) v
    · rw [occEmb_lt I ha, occPrj_ge I hb]; exact map_zero _
    · rw [occEmb_ge I ha, occPrj_lt I hb]; exact map_zero _
    · rw [occEmb_ge I ha, occPrj_ge I hb]
      exact dualP_dualE_ne I (occIdx_lt a) (occIdx_lt b) (occIdx_inj hab (by simp [ha, hb])) v
  sum x := by
    rw [Fin.sum_univ_six]
    rw [occEmb_lt I (a := 0) (by decide), occEmb_lt I (a := 1) (by decide),
      occEmb_lt I (a := 2) (by decide), occEmb_ge I (a := 3) (by decide),
      occEmb_ge I (a := 4) (by decide), occEmb_ge I (a := 5) (by decide),
      occPrj_lt I (a := 0) (by decide), occPrj_lt I (a := 1) (by decide),
      occPrj_lt I (a := 2) (by decide), occPrj_ge I (a := 3) (by decide),
      occPrj_ge I (a := 4) (by decide), occPrj_ge I (a := 5) (by decide)]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, add_zero]
      exact sum_ιK_blkP I x.1
    · simp only [Prod.snd_add, zero_add]
      exact sum_dualE_dualP I x.2

end Occ

/-! ### The action of the preimage of the selected classical product -/

section Act

variable {f : CallSt} [Fact f.1.field.p.Prime]
  (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p))

/-- The joint action of `h` maps the block `V_k` by `ρ_k(h)`:
`blkP_k (ρ_J(h) w) = ρ_k(h) blkP_k w`. -/
theorem blkP_rhoJ {k : ℕ} (hk : k < 3) (h : f.1.H) (w : Vec f.1.field.p (jDim f.1)) :
    blkP f.1 hk (((rhoJ ρ h : GLin (ZMod f.1.field.p) (Vec f.1.field.p (jDim f.1))) :
      Vec f.1.field.p (jDim f.1) →ₗ[ZMod f.1.field.p] _) w) = ρ k h *ᵥ blkP f.1 hk w := by
  set g := ((rhoJ ρ h : GLin (ZMod f.1.field.p) (Vec f.1.field.p (jDim f.1))) :
      Vec f.1.field.p (jDim f.1) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (jDim f.1)) with hg
  have e0 := rhoJ_embed ρ h (k := 0) (by norm_num) (blkP f.1 (by norm_num) w)
  have e1 := rhoJ_embed ρ h (k := 1) (by norm_num) (blkP f.1 (by norm_num) w)
  have e2 := rhoJ_embed ρ h (k := 2) (by norm_num) (blkP f.1 (by norm_num) w)
  rw [← hg] at e0 e1 e2
  conv_lhs => rw [← sum_ιK_blkP f.1 w]
  rw [map_add g, map_add g, e0, e1, e2, map_add (blkP f.1 hk), map_add (blkP f.1 hk)]
  interval_cases k
  · rw [blkP_ιK, blkP_ιK_ne _ (by norm_num) (by norm_num) (by norm_num),
      blkP_ιK_ne _ (by norm_num) (by norm_num) (by norm_num), add_zero, add_zero]
  · rw [blkP_ιK, blkP_ιK_ne _ (by norm_num) (by norm_num) (by norm_num),
      blkP_ιK_ne _ (by norm_num) (by norm_num) (by norm_num), add_zero, zero_add]
  · rw [blkP_ιK, blkP_ιK_ne _ (by norm_num) (by norm_num) (by norm_num),
      blkP_ιK_ne _ (by norm_num) (by norm_num) (by norm_num), zero_add, zero_add]

/-- **The occurrences are embedded equivariantly**: the action `withDual` of the joint matrix of
`h` on `V ⊕ V^*` maps the occurrence `a` by `occMat f ρ a h`. -/
theorem occ_equivariant (a : Fin 6) (h : f.1.H) (v : Fin (f.1.d (occIdx a)) → ZMod f.1.field.p) :
    withDual (rhoJ ρ h : GLin (ZMod f.1.field.p) (Vec f.1.field.p (jDim f.1))) (occEmb f.1 a v) =
      occEmb f.1 a (occMat f ρ a h *ᵥ v) := by
  by_cases ha : a.val < 3
  · rw [occEmb_lt _ ha, occEmb_lt _ ha]
    simp only [withDual, LinearMap.prodMap_apply, map_zero]
    rw [rhoJ_embed ρ h (occIdx_lt a)]
    simp [occMat, ha]
  · rw [occEmb_ge _ ha, occEmb_ge _ ha]
    simp only [withDual, LinearMap.prodMap_apply, map_zero]
    refine Prod.ext rfl ?_
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.dualMap_apply, dualE_apply, dualE_apply]
    rw [← map_inv, blkP_rhoJ ρ (occIdx_lt a), dotProduct_mulVec, ← mulVec_transpose]
    simp [occMat, ha]

end Act

/-! ### Duals of irreducible modules -/

section Dual

variable {K : Type*} [Field K] {n : ℕ} {J : Type*}

/-- The vectors orthogonal to `N` for the dot product. -/
def orthD (N : Submodule K (Fin n → K)) : Submodule K (Fin n → K) where
  carrier := {u | ∀ x ∈ N, x ⬝ᵥ u = 0}
  add_mem' ha hb x hx := by rw [dotProduct_add, ha x hx, hb x hx, add_zero]
  zero_mem' x _ := dotProduct_zero x
  smul_mem' c u hu x hx := by rw [dotProduct_smul, hu x hx, smul_zero]

theorem dot_single_eq (φ : (Fin n → K) →ₗ[K] K) (x : Fin n → K) :
    x ⬝ᵥ (fun t => φ (Pi.single t 1)) = φ x := by
  conv_rhs => rw [← Finset.univ_sum_single x]
  rw [map_sum, dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e : Pi.single t (x t) = x t • Pi.single t (1 : K) := by
    ext s
    by_cases hs : s = t
    · subst hs; simp
    · simp [hs]
  rw [e, map_smul, smul_eq_mul]

/-- **The dual of an irreducible module is irreducible**: if the matrices `A j` act irreducibly
on `K^n` and every transpose `(A j)ᵀ` is some `B j'`, then the matrices `B j` act irreducibly. -/
theorem dual_irr (A B : J → Matrix (Fin n) (Fin n) K) (hAB : ∀ j, ∃ j', B j' = (A j)ᵀ)
    (hA : ∀ W : Submodule K (Fin n → K), (∀ j, ∀ v ∈ W, A j *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤)
    (N : Submodule K (Fin n → K)) (hN : ∀ j, ∀ v ∈ N, B j *ᵥ v ∈ N) : N = ⊥ ∨ N = ⊤ := by
  rcases hA (orthD N) (fun j u hu x hx => by
      obtain ⟨j', hj'⟩ := hAB j
      rw [dotProduct_mulVec, ← mulVec_transpose, ← hj']
      exact hu _ (hN j' x hx)) with h | h
  · right
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := N.exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hne)
    have hu : (fun t => φ (Pi.single t 1)) ∈ orthD N := fun x hx => by
      rw [dot_single_eq]; exact hle hx
    rw [h, Submodule.mem_bot] at hu
    apply hφ
    refine LinearMap.ext fun x => ?_
    rw [← dot_single_eq φ x, hu, dotProduct_zero, LinearMap.zero_apply]
  · left
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    funext t
    have : x ⬝ᵥ Pi.single t 1 = 0 := (h ▸ Submodule.mem_top : Pi.single t 1 ∈ orthD N) x hx
    rwa [dotProduct_single, mul_one] at this

end Dual

/-! ### The two forms of `ν` -/

section Main

variable {R : TRoot} {f : CallSt}

/-- The preimage `D̂` acts on the joint matrix group through `GJ`: the selected classical product
is a subgroup of the joint matrix group. -/
theorem liftGroup_le_GJ (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C) :
    liftGroup (GJ f.1) (dG C f.1) ≤ GJ f.1 := by
  refine sup_le ?_ (Subgroup.map_subtype_le _)
  rw [GroupIso.MatrixGroup.matGroup, Subgroup.closure_le]
  rintro g ⟨M, hM, hgM⟩
  obtain ⟨g', hg', e⟩ := dG_mem hf hC hM
  have : g = g' := Units.ext (hgM.trans e.symm)
  rw [this]; exact hg'

/-- **On a call reaching Step G6 the two forms of `ν` agree** (`tensor:tensor-details`): if the
arguments are irreducible natural modules of large classical components (`W11Deep.G2Exit`) of
multiplicity one (`¬ W7Deep.G5Paper`), then `W14Run.nu C f = W14G7P.nuSel C f`. -/
theorem nu_eq_nuSel_of (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C) (hini : Initialized f)
    (hirr : ∀ k < 3, IrredArg f k) (hprim : ∀ k < 3, PrimArg f k)
    (hex : GroupIso.W11Deep.G2Exit C f) (hnp : ∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) :
    nu C f = nuSel C f := by
  classical
  have : Fact f.1.field.p.Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  -- the action of the preimage `D̂` on the occurrences
  let J := {h : f.1.H // GroupIso.W11Deep.InD C f ρ h}
  let c : J → selD C f := fun j => ⟨rhoJ ρ j.1, j.2⟩
  have hc : Function.Surjective c := by
    rintro ⟨δ, hδ⟩
    obtain ⟨h, rfl⟩ := (mem_jInst_iff hρ hv.reps_len hv.perms (dims3 hf) δ).1
      (liftGroup_le_GJ hf hC hδ)
    exact ⟨⟨h, hδ⟩, rfl⟩
  let τ : ∀ a : Fin 6, J → ((Fin (f.1.d (occIdx a)) → ZMod f.1.field.p) →ₗ[ZMod f.1.field.p]
      (Fin (f.1.d (occIdx a)) → ZMod f.1.field.p)) :=
    fun a j => Matrix.toLin' (occMat f ρ a j.1)
  have heq : ∀ a j v, (fun δ : selD C f => withDual (δ : GLin (ZMod f.1.field.p)
      (Vec f.1.field.p (jDim f.1)))) (c j) (occEmb f.1 a v) = occEmb f.1 a (τ a j v) := by
    intro a j v
    exact occ_equivariant ρ a j.1 v
  have hD := occDecomp f.1
  -- each occurrence is simple and nontrivial
  have hmult : ∀ k < 3, ∀ sg w, GroupIso.W6Deep.locK f.1 k = some (sg, w) → w.length < 2 := by
    intro k hk sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hex k hk
    exact hnp k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  have hargD := fun k (hk : k < 3) => GroupIso.W13Cover.arg_D hf hk (hirr k hk) (hprim k hk) hC
    hini (hex k hk) (hmult k hk) hρ
  have hinvJ : ∀ j : J, GroupIso.W11Deep.InD C f ρ j.1⁻¹ := fun j => by
    show rhoJ ρ j.1⁻¹ ∈ _
    rw [map_inv]; exact Subgroup.inv_mem _ j.2
  have hirrO : ∀ a, ∀ N : Submodule (ZMod f.1.field.p) (Fin (f.1.d (occIdx a)) → ZMod f.1.field.p),
      (∀ j, ∀ v ∈ N, τ a j v ∈ N) → N = ⊥ ∨ N = ⊤ := by
    intro a N hN
    have hA : ∀ W : Submodule (ZMod f.1.field.p) (Fin (f.1.d (occIdx a)) → ZMod f.1.field.p),
        (∀ j : J, ∀ v ∈ W, ρ (occIdx a) j.1 *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤ :=
      fun W hW => (hargD _ (occIdx_lt a)).1 W fun h hh v hv => hW ⟨h, hh⟩ v hv
    by_cases ha : a.val < 3
    · refine hA N fun j v hv => ?_
      have := hN j v hv
      simpa [τ, occMat, ha, Matrix.toLin'_apply] using this
    · refine dual_irr (fun j : J => ρ (occIdx a) j.1) (fun j : J => (ρ (occIdx a) j.1⁻¹)ᵀ)
        (fun j => ⟨⟨j.1⁻¹, hinvJ j⟩, by simp⟩) hA N fun j v hv => ?_
      have := hN j v hv
      simpa [τ, occMat, ha, Matrix.toLin'_apply] using this
  have hnt : ∀ a, ∃ j v, τ a j v ≠ v := by
    intro a
    obtain ⟨h, hh, v, hv⟩ := (hargD _ (occIdx_lt a)).2
    by_cases ha : a.val < 3
    · exact ⟨⟨h, hh⟩, v, by simpa [τ, occMat, ha, Matrix.toLin'_apply] using hv⟩
    · by_contra hall
      push Not at hall
      have h1 : ∀ u, (ρ (occIdx a) h)ᵀ *ᵥ u = u := fun u => by
        have := hall ⟨h⁻¹, hinvJ ⟨h, hh⟩⟩ u
        simpa [τ, occMat, ha, Matrix.toLin'_apply] using this
      have h2 : (ρ (occIdx a) h)ᵀ = 1 := by
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun u => ?_
        rw [Matrix.toLin'_apply, h1, Matrix.toLin'_one, LinearMap.id_apply]
      apply hv
      rw [← Matrix.transpose_transpose (ρ (occIdx a) h), h2, Matrix.transpose_one, one_mulVec]
  -- `nuSel` is the sum over the isomorphism classes
  have hts := hD.typeSum_eq (σ := fun δ : selD C f => withDual (δ : GLin (ZMod f.1.field.p)
      (Vec f.1.field.p (jDim f.1)))) hc heq hirrO hnt
  -- the isomorphism classes are the types
  have hiso : ∀ a b, SameType C f a b ↔ IsoSQ (fun δ : selD C f => withDual (δ : GLin
      (ZMod f.1.field.p) (Vec f.1.field.p (jDim f.1)))) ⊥ (LinearMap.range (occEmb f.1 a)) ⊥
      (LinearMap.range (occEmb f.1 b)) := by
    intro a b
    -- for every representation with the listed matrices, an intertwiner is an isomorphism
    have key : ∀ (ρ' : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i))
        (ZMod f.1.field.p)), f.1.RepOK (decFp f.1.field.p) ρ' →
        ((∃ e : (Fin (f.1.d (occIdx a)) → ZMod (pOf f)) ≃ₗ[ZMod (pOf f)]
            (Fin (f.1.d (occIdx b)) → ZMod (pOf f)),
          ∀ h, GroupIso.W11Deep.InD C f ρ' h → ∀ v, e (occMat f ρ' a h *ᵥ v) =
            occMat f ρ' b h *ᵥ e v) ↔
        IsoSQ (fun δ : selD C f => withDual (δ : GLin (ZMod f.1.field.p)
          (Vec f.1.field.p (jDim f.1)))) ⊥ (LinearMap.range (occEmb f.1 a)) ⊥
          (LinearMap.range (occEmb f.1 b))) := by
      intro ρ' hρ'
      let J' := {h : f.1.H // GroupIso.W11Deep.InD C f ρ' h}
      let c' : J' → selD C f := fun j => ⟨rhoJ ρ' j.1, j.2⟩
      have hc' : Function.Surjective c' := by
        rintro ⟨δ, hδ⟩
        obtain ⟨h, rfl⟩ := (mem_jInst_iff hρ' hv.reps_len hv.perms (dims3 hf) δ).1
          (liftGroup_le_GJ hf hC hδ)
        exact ⟨⟨h, hδ⟩, rfl⟩
      let τ' : ∀ a : Fin 6, J' → ((Fin (f.1.d (occIdx a)) → ZMod f.1.field.p) →ₗ[ZMod f.1.field.p]
          (Fin (f.1.d (occIdx a)) → ZMod f.1.field.p)) :=
        fun a j => Matrix.toLin' (occMat f ρ' a j.1)
      have heq' : ∀ a j v, (fun δ : selD C f => withDual (δ : GLin (ZMod f.1.field.p)
          (Vec f.1.field.p (jDim f.1)))) (c' j) (occEmb f.1 a v) = occEmb f.1 a (τ' a j v) :=
        fun a j v => occ_equivariant ρ' a j.1 v
      rw [hD.iso_iff hc' heq' a b]
      constructor
      · rintro ⟨e, he⟩
        exact ⟨e, fun j v => by simpa [τ', Matrix.toLin'_apply] using he j.1 j.2 v⟩
      · rintro ⟨e, he⟩
        exact ⟨e, fun h hh v => by simpa [τ', Matrix.toLin'_apply] using he ⟨h, hh⟩ v⟩
    constructor
    · intro hs
      exact (key ρ hρ).1 (hs inferInstance ρ hρ)
    · intro hi _ ρ' hρ'
      exact (key ρ' hρ').2 hi
  have hreps : reps C f = repsO (σ := fun δ : selD C f => withDual (δ : GLin (ZMod f.1.field.p)
      (Vec f.1.field.p (jDim f.1)))) (fun a => LinearMap.range (occEmb f.1 a)) := by
    ext a
    rw [GroupIso.W14Run.mem_reps, mem_repsO]
    exact forall_congr' fun b => imp_congr_right fun _ => not_congr (hiso b a)
  unfold nu nuSel
  rw [hts, hreps]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [occDim]

end Main

end GroupIso.W17Nu
