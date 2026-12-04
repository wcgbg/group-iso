import GroupIso.GroupIsoSec.ModuleTransport.SocleLists

/-!
# The faithful action of `GL(a, p) × Sym(m)` on `F_p^a ⊔ Ω`

`prelim:matrix-to-permutation`, `prelim:permutation-model` (`struct:permutation-operations`: matrix groups are handled as
permutation groups on their vectors). A pair `(A, g) ∈ GL(a, p) × Sym(m)` acts on `F_p^a ⊔ Ω`:
the matrix on the vectors, the permutation on the points. The vectors are numbered by their
position in `allVecs` (all `p^a` of them when `p^a ≤ budget`), so the action is a permutation of
`p^a + m` points (`pairPermK`); it is faithful (`pairHomK_injective`), and an element fixes every
vector exactly when its matrix is `1` (`pairHomK_fix_iff`).

This file is a copy, in the namespace `GroupIso.Deg2.R4b`, of the action part of
`GroupIso/GroupIsoSec/ModuleTransport/LiftSuccinct.lean`, which imports `thm:deg3` and cannot be
imported here; the names carry the suffix `K`.
-/

namespace GroupIso.Deg2.R4b

open GroupIso.GroupIsoSec.ModAlg Matrix Turing.MultiTapeTM ComputableInPolyTime

/-- The image list of `A` on the vectors, numbered by their position in `allVecs`. -/
def vecPermK (p a budget : ℕ) (A : FMat) : List ℕ :=
  (allVecs p a budget).map fun w =>
    @List.idxOf _ instBEqOfDecidableEq (mulVecF p a A w) (allVecs p a budget)

/-- The image list of a pair `(A, g)` on `F_p^a ⊔ Ω`: the vectors first, then the points. -/
def pairPermK (p a budget m : ℕ) (e : FMat × List ℕ) : List ℕ :=
  vecPermK p a budget e.1 ++ (List.range m).map fun i => (allVecs p a budget).length + e.2.getD i 0

/-- The image list of a permutation of `F_p^a ⊔ Ω` restricted to `Ω`. -/
def projL (V : ℕ) (l : List ℕ) : List ℕ := (l.drop V).map (· - V)

section Action

variable {p : ℕ} [Fact p.Prime] {a : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

/-- `GL(a, p)` acting on `F_p^a`. -/
def glPermK : GL (Fin a) (ZMod p) →* Equiv.Perm (Fin a → ZMod p) where
  toFun A :=
    { toFun := fun v => A.val *ᵥ v
      invFun := fun v => (A⁻¹).val *ᵥ v
      left_inv := fun v => by simp [Matrix.mulVec_mulVec]
      right_inv := fun v => by simp [Matrix.mulVec_mulVec] }
  map_one' := by ext v; simp
  map_mul' A B := by ext v; simp [Matrix.mulVec_mulVec]

theorem glPermK_apply (A : GL (Fin a) (ZMod p)) (v : Fin a → ZMod p) :
    glPermK A v = A.val *ᵥ v := rfl

theorem glPermK_injective : Function.Injective (glPermK (p := p) (a := a)) := by
  intro A B h
  refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
  have := DFunLike.congr_fun h v
  simpa [Matrix.toLin'_apply, glPermK_apply] using this

omit [Fact p.Prime] in
theorem dotRow_ltK (A : FMat) (i : ℕ) (v : FVec) (n : ℕ) : dotRow p A i v n < max p 1 := by
  unfold dotRow
  have key : ∀ (l : List ℕ) (init : ℕ), init < max p 1 →
      l.foldl (fun acc j => (acc + FpLA.entry p A i j * velt v j) % max p 1) init < max p 1 := by
    intro l
    induction l with
    | nil => intro init h; exact h
    | cons j l ih => intro init _; exact ih _ (Nat.mod_lt _ (by omega))
  exact key _ 0 (by omega)

theorem mulVecF_digitK (A : FMat) (w : FVec) : IsDigitVec p a (mulVecF p a A w) := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  refine ⟨by simp [mulVecF], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨_, lt_of_lt_of_eq (dotRow_ltK A i w a) hp, rfl⟩

variable {budget : ℕ} (hb : p ^ a ≤ budget)
include hb

theorem mem_allVecs_iffK (w : FVec) : w ∈ allVecs p a budget ↔ IsDigitVec p a w :=
  (allVecs_iter budget (Fact.out : p.Prime).one_lt.le a hb).2 w

/-- The numbering of the vectors of `F_p^a` by their position in `allVecs`. -/
noncomputable def vecEquivK : Fin (allVecs p a budget).length ≃ (Fin a → ZMod p) :=
  Equiv.ofBijective (fun k => V[a] (allVecs p a budget)[k]) <| by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun y => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := allVecs_complete hb y
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      exact ⟨⟨k, hk⟩, rfl⟩
    · rw [Fintype.card_fin]
      unfold allVecs
      rw [(allVecs_iter budget (Fact.out : p.Prime).one_lt.le a hb).1]
      simp [ZMod.card]

theorem vecEquivK_apply (k : Fin (allVecs p a budget).length) :
    vecEquivK hb k = V[a] (allVecs p a budget)[k] := rfl

/-- **The action of the pairs on `F_p^a ⊔ Ω`**, as permutations of `p^a + m` points. -/
noncomputable def pairHomK (m : ℕ) :
    GL (Fin a) (ZMod p) × Equiv.Perm (Fin m) →*
      Equiv.Perm (Fin ((allVecs p a budget).length + m)) :=
  (Equiv.permCongrHom finSumFinEquiv).toMonoidHom.comp ((Equiv.Perm.sumCongrHom _ _).comp
    (MonoidHom.prodMap ((Equiv.permCongrHom (vecEquivK hb).symm).toMonoidHom.comp glPermK)
      (MonoidHom.id _)))

theorem pairHomK_apply (m : ℕ) (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin m))
    (t : Fin ((allVecs p a budget).length + m)) :
    (pairHomK hb m x t : ℕ) = finSumFinEquiv (Equiv.sumCongr
      ((vecEquivK hb).symm.permCongr (glPermK x.1)) x.2 (finSumFinEquiv.symm t)) := by
  simp only [pairHomK, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.coe_prodMap, Prod.map, MonoidHom.id_apply, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply, Equiv.Perm.sumCongrHom_apply]

/-- **The action is faithful.** -/
theorem pairHomK_injective (m : ℕ) : Function.Injective (pairHomK hb m) := by
  refine (Equiv.permCongrHom finSumFinEquiv).injective.comp
    (Equiv.Perm.sumCongrHom_injective.comp ?_)
  exact Function.Injective.prodMap ((Equiv.permCongrHom _).injective.comp glPermK_injective)
    Function.injective_id

/-- On the points of `Ω`, a pair acts by its permutation. -/
theorem pairHomK_natAdd (m : ℕ) (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin m)) (t : Fin m) :
    (pairHomK hb m x (Fin.natAdd _ t) : ℕ) = (allVecs p a budget).length + x.2 t := by
  rw [pairHomK_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
    finSumFinEquiv_apply_right]
  rfl

/-- **A pair fixes every vector exactly when its matrix is `1`.** -/
theorem pairHomK_fix_iff (m : ℕ) (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin m)) :
    (∀ t : Fin ((allVecs p a budget).length + m), (t : ℕ) < (allVecs p a budget).length →
      pairHomK hb m x t = t) ↔ x.1 = 1 := by
  constructor
  · intro h
    apply glPermK_injective
    rw [map_one]
    refine Equiv.ext fun v => ?_
    obtain ⟨k, rfl⟩ := (vecEquivK hb).surjective v
    have hk := h (Fin.castAdd m k) (by simp)
    have h2 : (pairHomK hb m x (Fin.castAdd m k) : ℕ) = (vecEquivK hb).symm (glPermK x.1
        (vecEquivK hb k)) := by
      rw [pairHomK_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
        finSumFinEquiv_apply_left]
      rfl
    rw [hk] at h2
    have h3 : (vecEquivK hb).symm (glPermK x.1 (vecEquivK hb k)) = k :=
      Fin.ext (by simpa using h2.symm)
    exact ((Equiv.symm_apply_eq (vecEquivK hb)).1 h3).trans rfl
  · intro h1 t ht
    apply Fin.ext
    have hs : finSumFinEquiv.symm t = Sum.inl ⟨t, ht⟩ := by
      rw [Equiv.symm_apply_eq]; ext; simp
    rw [pairHomK_apply, hs, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left, h1,
      map_one]
    simp

/-- **The listed action**: `pairPermK` lists the permutation of a pair. -/
theorem pairPermK_rep {m : ℕ} {A : FMat} {g : List ℕ}
    {x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin m)}
    (hA : (M[a] A) = x.1.val) (hg : PermRep m g x.2) :
    PermRep ((allVecs p a budget).length + m) (pairPermK p a budget m (A, g)) (pairHomK hb m x) := by
  refine ⟨by simp [pairPermK, vecPermK], fun t => ?_⟩
  by_cases ht : (t : ℕ) < (allVecs p a budget).length
  · have hs : finSumFinEquiv.symm t = Sum.inl ⟨t, ht⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
    have hmem : mulVecF p a A (allVecs p a budget)[(t : ℕ)] ∈ allVecs p a budget :=
      (mem_allVecs_iffK hb _).2 (mulVecF_digitK A _)
    set j := @List.idxOf _ instBEqOfDecidableEq (mulVecF p a A (allVecs p a budget)[(t : ℕ)])
      (allVecs p a budget) with hjdef
    have hj : j < (allVecs p a budget).length :=
      @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ hmem
    have hval : (pairPermK p a budget m (A, g)).getD t 0 = j := by
      rw [pairPermK, List.getD_append _ _ _ _ (by simpa [vecPermK] using ht), vecPermK,
        List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map]
    have hsymm : (vecEquivK hb).symm (x.1.val *ᵥ vecEquivK hb ⟨t, ht⟩) = ⟨j, hj⟩ := by
      have hjx : (allVecs p a budget)[j]'hj = mulVecF p a A (allVecs p a budget)[(t : ℕ)] :=
        @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ hj
      rw [Equiv.symm_apply_eq, vecEquivK_apply, vecEquivK_apply]
      simp only [Fin.getElem_fin]
      rw [hjx, mulVecF_dec, hA]
    rw [hval, pairHomK_apply, hs, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left, Equiv.permCongr_apply, Equiv.symm_symm, glPermK_apply, hsymm]
    rfl
  · have hs : finSumFinEquiv.symm t = Sum.inr ⟨t - (allVecs p a budget).length, by omega⟩ := by
      rw [Equiv.symm_apply_eq]
      ext
      simp
      omega
    have hval : (pairPermK p a budget m (A, g)).getD t 0 =
        (allVecs p a budget).length + g.getD (t - (allVecs p a budget).length) 0 := by
      rw [pairPermK, List.getD_append_right _ _ _ _ (by simp [vecPermK]; omega)]
      simp only [vecPermK, List.length_map]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
    rw [hval, hg.2 ⟨t - (allVecs p a budget).length, by omega⟩, pairHomK_apply, hs,
      Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right]
    simp [Fin.natAdd]

/-- **The restriction to `Ω`**: `projL` lists the permutation part of a pair. -/
theorem projL_rep {m : ℕ} {l : List ℕ} {x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin m)}
    (hl : PermRep ((allVecs p a budget).length + m) l (pairHomK hb m x)) :
    PermRep m (projL (allVecs p a budget).length l) x.2 := by
  refine ⟨by simp [projL, hl.1], fun t => ?_⟩
  have h := hl.2 (Fin.natAdd _ t)
  have hlt : (allVecs p a budget).length + (t : ℕ) < l.length := by rw [hl.1]; simp
  rw [pairHomK_natAdd, Fin.val_natAdd, List.getD_eq_getElem _ _ hlt] at h
  rw [projL, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_drop, h]
  omega

end Action

/-! ### Polynomial time -/

section PolyTime

theorem vecPermK_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => vecPermK x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) (encList encUnary) := by
  have hbody : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × FMat) × FVec =>
      @List.idxOf _ instBEqOfDecidableEq (mulVecF q.1.1 q.1.2.1 q.1.2.2.2 q.2)
        (allVecs q.1.1 q.1.2.1 q.1.2.2.1))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFVec)
      encUnary := by
    have h : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × FMat) × FVec =>
        (allVecs q.1.1 q.1.2.1 q.1.2.2.1, mulVecF q.1.1 q.1.2.1 q.1.2.2.2 q.2))
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFVec)
        (encPair (encList encFVec) encFVec) := by
      polytime
    exact (ComputableInPolyTime.idxOf encFVec).comp h
  have hl : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × FMat => allVecs x.1 x.2.1 x.2.2.1)
      (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) (encList encFVec) := by
    polytime
  exact mapWithInput (f := fun (x : ℕ × ℕ × ℕ × FMat) (w : FVec) =>
    @List.idxOf _ instBEqOfDecidableEq (mulVecF x.1 x.2.1 x.2.2.2 w) (allVecs x.1 x.2.1 x.2.2.1))
    hl hbody

theorem pairPermK_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List ℕ) => pairPermK x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair encFMat (encList encUnary))) (encList encUnary) := by
  have h1 : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List ℕ) =>
      vecPermK x.1.1 x.1.2.1 x.1.2.2.1 x.2.1)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair encFMat (encList encUnary))) (encList encUnary) :=
    vecPermK_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List ℕ) =>
      (x.1.1, x.1.2.1, x.1.2.2.1, x.2.1)) (by polytime)
  have h2 : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List ℕ) =>
      (List.range x.1.2.2.2).map fun i => (allVecs x.1.1 x.1.2.1 x.1.2.2.1).length + x.2.2.getD i 0)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
        (encPair encFMat (encList encUnary))) (encList encUnary) := by
    polytime
  unfold pairPermK
  exact (ComputableInPolyTime.listAppend encUnary).comp
    (g := fun x : (ℕ × ℕ × ℕ × ℕ) × (FMat × List ℕ) => (vecPermK x.1.1 x.1.2.1 x.1.2.2.1 x.2.1,
      (List.range x.1.2.2.2).map fun i => (allVecs x.1.1 x.1.2.1 x.1.2.2.1).length +
        x.2.2.getD i 0)) (h1.prod h2)

theorem projL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => projL x.1 x.2)
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold projL
  polytime

end PolyTime

end GroupIso.Deg2.R4b
