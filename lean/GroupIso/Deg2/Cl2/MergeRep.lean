import GroupIso.Deg2.Cl2.MergeIdx
import GroupIso.Deg2.Cl2.MergeTensor
import GroupIso.Deg2.Cl.Defs

/-!
# The merge of the classical solver: representations

For the proof of `Cl2.merge_rewrite` (`sec:deg2-classical`, `app:classical-transporter`):

* `hom_eq_of_gens`, `repOK_unique`: representations of `H` are determined by their values on the
  generators;
* `rel_all`: the intertwining `T ρ_k(h) = ρ_i(h)^{-t} T` of correct merge data, which `MergeOK`
  states on the generators, holds for every `h ∈ H`;
* `newRep ρ`: the representations of the merged instance, `ρ` at the kept argument spaces; they
  satisfy `RepOK` (`newRep_repOK`), so they are the only ones.
-/

namespace GroupIso.Deg2.W3Cl

open GroupIso.GroupIsoSec.CohomAlg2 GroupIso.Deg2.Cl2 Matrix

/-! ### Uniqueness of representations -/

/-- Homomorphisms on `genGroup m gens` that agree on the generators are equal. -/
theorem hom_eq_of_gens {m : ℕ} {gens : List (List ℕ)} {M : Type*} [Monoid M]
    {f f' : genGroup m gens →* M}
    (h : ∀ (j : ℕ) (hj : j < gens.length) (σ : Equiv.Perm (Fin m)) (hσ : PermRep m gens[j] σ),
      f ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
        f' ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) : f = f' := by
  ext1 ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    exact h j hj x hxl
  | one => exact (map_one f).trans (map_one f').symm
  | mul x y hx hy ihx ihy =>
    have e := map_mul f ⟨x, hx⟩ ⟨y, hy⟩
    have e' := map_mul f' ⟨x, hx⟩ ⟨y, hy⟩
    exact e.trans (ihx ▸ ihy ▸ e'.symm)
  | inv x hx ih =>
    have h1 : f ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ * f ⟨x, hx⟩ = 1 := by
      rw [← map_mul, ← map_one f]; congr 1; ext1; simp
    have h2 : f' ⟨x, hx⟩ * f' ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ = 1 := by
      rw [← map_mul, ← map_one f']; congr 1; ext1; simp
    calc f ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩
        = f ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ *
            (f' ⟨x, hx⟩ * f' ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩) := by rw [h2, mul_one]
      _ = (f ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ * f ⟨x, hx⟩) *
            f' ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ := by rw [ih, mul_assoc]
      _ = f' ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ := by rw [h1, one_mul]

/-- The representations with the listed values on the generators are unique. -/
theorem repOK_unique {J : QTMTInst} {K : Type*} [CommRing K] {dec : FElt → K}
    {ρ ρ' : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) K} (hρ : J.RepOK dec ρ)
    (hρ' : J.RepOK dec ρ') : ρ = ρ' := by
  funext i
  by_cases hi : i < J.dims.length
  · exact hom_eq_of_gens fun j hj σ hσ => (hρ i hi j hj σ hσ).trans (hρ' i hi j hj σ hσ).symm
  · have : J.d i = 0 := by simp [QTMTInst.d, List.getD_eq_getElem?_getD, hi]
    ext h a b
    exact absurd a.2 (by omega)

theorem getD_map_lt {α β : Type*} (f : α → β) (l : List α) (d : β) (d' : α) {j : ℕ}
    (hj : j < l.length) : (l.map f).getD j d = f (l.getD j d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-- Homomorphisms on the group of an instance that agree on the generators are equal. -/
theorem hom_eq_of_gensJ {J : QTMTInst} {M : Type*} [Monoid M] {f f' : J.H →* M}
    (h : ∀ (j : ℕ) (hj : j < J.gens.length) (σ : Equiv.Perm (Fin J.m)) (hσ : PermRep J.m J.gens[j] σ),
      f ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
        f' ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) : f = f' :=
  hom_eq_of_gens h

/-! ### Casts between equal dimensions -/

section Casts

variable {K : Type*} [CommRing K]

theorem heq_of_idx {β : ℕ → Type*} (F : (a : ℕ) → β a) {a b : ℕ} (h : a = b) :
    HEq (F a) (F b) := by
  subst h
  rfl

omit [CommRing K] in
theorem reindex_heq {m n : ℕ} (e : m = n) (X : Matrix (Fin m) (Fin m) K) :
    HEq (reindex (finCongr e) (finCongr e) X) X := by
  subst e
  simp

omit [CommRing K] in
theorem reindex_decMat {m n : ℕ} (e : m = n) (dec : FElt → K) (A : FMat) :
    reindex (finCongr e) (finCongr e) (decMat dec m m A) = decMat dec n n A := by
  subst e
  simp

theorem invT_heq {m n : ℕ} (e : m = n) {X : Matrix (Fin m) (Fin m) K}
    {Y : Matrix (Fin n) (Fin n) K} (h : HEq X Y) : HEq ((X⁻¹)ᵀ) ((Y⁻¹)ᵀ) := by
  subst e
  rw [eq_of_heq h]

theorem ite_invT_heq {m n : ℕ} (e : m = n) {X : Matrix (Fin m) (Fin m) K}
    {Y : Matrix (Fin n) (Fin n) K} (h : HEq X Y) (δ : Bool) :
    HEq (if δ then (X⁻¹)ᵀ else X) (if δ then (Y⁻¹)ᵀ else Y) := by
  subst e
  rw [eq_of_heq h]

/-- Conjugating by the square form `Tsq` of an invertible `T` with `T R_k = R_i^{-t} T` gives
`R_i^{-t}`. -/
theorem conj_heq {m n : ℕ} (e : m = n) (T : Matrix (Fin m) (Fin n) K)
    (Tsq : Matrix (Fin n) (Fin n) K) (hT : HEq T Tsq) (T' : Matrix (Fin n) (Fin m) K)
    (h1 : T' * T = 1) (h2 : T * T' = 1) (Rk : Matrix (Fin n) (Fin n) K)
    (Ri : Matrix (Fin m) (Fin m) K) (hrel : T * Rk = (Ri⁻¹)ᵀ * T) :
    HEq (Tsq * Rk * Tsq⁻¹) ((Ri⁻¹)ᵀ) := by
  subst e
  rw [← eq_of_heq hT]
  have hinv : T⁻¹ = T' := Matrix.inv_eq_left_inv h1
  rw [hrel, hinv, Matrix.mul_assoc, h2, Matrix.mul_one]

theorem heq_mulVec {n n' : ℕ} (e : n' = n) {A : Matrix (Fin n') (Fin n') K}
    {B : Matrix (Fin n) (Fin n) K} (h : HEq A B) (v : Fin n → K) :
    A *ᵥ (v ∘ Fin.cast e) = (B *ᵥ v) ∘ Fin.cast e := by
  subst e
  rw [eq_of_heq h]
  rfl

end Casts

/-! ### The intertwining of the merge data on all of `H` -/

section Rel

variable {I : ClassicalQTMTInst} {md : MergeData}

local notation "pp" => I.qtmt.field.p

theorem repOK_apply {ρ : Cl.Reps I.qtmt} (hρ : I.qtmt.RepOK (decFp pp) ρ)
    (hlen : I.qtmt.reps.length = I.qtmt.gens.length) {i : ℕ} (hi : i < I.qtmt.dims.length)
    {j : ℕ} (hj : j < I.qtmt.gens.length) (σ : Equiv.Perm (Fin I.qtmt.m))
    (hσ : PermRep I.qtmt.m I.qtmt.gens[j] σ) :
    ρ i ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
      decMat (decFp pp) (I.qtmt.d i) (I.qtmt.d i) ((I.qtmt.reps.getD j []).getD i []) := by
  refine (hρ i hi j hj σ hσ).trans ?_
  rw [getD_map_lt _ _ _ [] (by rw [hlen]; exact hj)]

/-- **The merge data intertwine on all of `H`**: `T ρ_k(h) = ρ_i(h)^{-t} T`. -/
theorem rel_all (hmd : MergeOK I md) {ρ : Cl.Reps I.qtmt} (hρ : I.qtmt.RepOK (decFp pp) ρ)
    (hlen : I.qtmt.reps.length = I.qtmt.gens.length) {e : ℕ × ℕ × FMat} (he : e ∈ md)
    (h : I.qtmt.H) :
    decMat (decFp pp) (I.qtmt.d e.2.1) (I.qtmt.d e.1) e.2.2 * ρ e.1 h =
      ((ρ e.2.1 h)⁻¹)ᵀ * decMat (decFp pp) (I.qtmt.d e.2.1) (I.qtmt.d e.1) e.2.2 := by
  obtain ⟨⟨T', h1, h2⟩, hgen⟩ := hmd.2.2 e he
  set T := decMat (decFp pp) (I.qtmt.d e.2.1) (I.qtmt.d e.1) e.2.2
  have hk := (dualPair_of_mem hmd he).1
  have hi := (dualPair_of_mem hmd he).2.1
  let f₁ : I.qtmt.H →* Matrix (Fin (I.qtmt.d e.2.1)) (Fin (I.qtmt.d e.2.1)) (ZMod pp) :=
    { toFun := fun g => T * ρ e.1 g * T'
      map_one' := by simp [h2]
      map_mul' := fun g g' => by
        rw [map_mul]
        calc T * (ρ e.1 g * ρ e.1 g') * T' = T * ρ e.1 g * (T' * T) * ρ e.1 g' * T' := by
              rw [h1]; simp [Matrix.mul_assoc]
          _ = T * ρ e.1 g * T' * (T * ρ e.1 g' * T') := by simp [Matrix.mul_assoc] }
  let f₂ : I.qtmt.H →* Matrix (Fin (I.qtmt.d e.2.1)) (Fin (I.qtmt.d e.2.1)) (ZMod pp) :=
    { toFun := fun g => ((ρ e.2.1 g)⁻¹)ᵀ
      map_one' := by simp
      map_mul' := fun g g' => by rw [map_mul, Matrix.mul_inv_rev, Matrix.transpose_mul] }
  have hf : f₁ = f₂ := hom_eq_of_gensJ fun j hj σ hσ => by
    have ek := repOK_apply hρ hlen hk hj σ hσ
    have ei := repOK_apply hρ hlen hi hj σ hσ
    change T * ρ e.1 _ * T' = ((ρ e.2.1 _)⁻¹)ᵀ
    rw [ek, ei, hgen j hj, Matrix.mul_assoc, h2, Matrix.mul_one]
  have : f₁ h * T = f₂ h * T := by rw [hf]
  change T * ρ e.1 h * T' * T = ((ρ e.2.1 h)⁻¹)ᵀ * T at this
  rw [← this, Matrix.mul_assoc, h1, Matrix.mul_one]

end Rel

/-! ### The representations of the merged instance -/

section NewRep

variable (I : ClassicalQTMTInst) (md : MergeData)

local notation "pp" => I.qtmt.field.p
local notation "nn" => I.qtmt.dims.length
local notation "kp" => keepOf md I.qtmt.dims.length

theorem dimNew {a' : ℕ} (h : a' < (kp).length) :
    (mgAlg (I, md)).qtmt.d a' = I.qtmt.d (kp)[a'] := by
  change (keepL md nn I.qtmt.dims 0).getD a' 0 = I.qtmt.dims.getD (kp)[a'] 0
  rw [keepL_getD md _ _ _ h]

theorem dimNew_of_le {a' : ℕ} (h : (kp).length ≤ a') : (mgAlg (I, md)).qtmt.d a' = 0 := by
  change (keepL md nn I.qtmt.dims 0).getD a' 0 = 0
  rw [keepL_getD_of_le md _ _ _ h]

theorem dimsNew_length : (mgAlg (I, md)).qtmt.dims.length = (kp).length :=
  length_keepL md _ _ _

/-- **The representations of the merged instance**: `ρ` at the kept argument spaces. -/
noncomputable def newRep (ρ : Cl.Reps I.qtmt) : Cl.Reps (mgAlg (I, md)).qtmt := fun a' =>
  if h : a' < (kp).length then
    ((Matrix.reindexAlgEquiv (ZMod pp) (ZMod pp) (finCongr (dimNew I md h).symm) :
      Matrix (Fin (I.qtmt.d (kp)[a'])) (Fin (I.qtmt.d (kp)[a'])) (ZMod pp) →*
        Matrix (Fin ((mgAlg (I, md)).qtmt.d a')) (Fin ((mgAlg (I, md)).qtmt.d a')) (ZMod pp))).comp
      (ρ (kp)[a'])
  else 1

theorem newRep_heq (ρ : Cl.Reps I.qtmt) {a' : ℕ} (h : a' < (kp).length) (g : I.qtmt.H) :
    HEq (newRep I md ρ a' g) (ρ (kp)[a'] g) := by
  have e : newRep I md ρ a' g = reindex (finCongr (dimNew I md h).symm)
      (finCongr (dimNew I md h).symm) (ρ (kp)[a'] g) := by
    simp only [newRep, h, ↓reduceDIte]
    rfl
  rw [e]
  exact reindex_heq _ _

theorem newRep_repOK (hv : I.qtmt.ValidOver (decFp pp) 2) {ρ : Cl.Reps I.qtmt}
    (hρ : I.qtmt.RepOK (decFp pp) ρ) :
    (mgAlg (I, md)).qtmt.RepOK (decFp pp) (newRep I md ρ) := by
  intro a' ha' j hj σ hσ
  rw [dimsNew_length] at ha'
  have hk := (keepOf_getElem_mem md ha').1
  have e : newRep I md ρ a' ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
      reindex (finCongr (dimNew I md ha').symm) (finCongr (dimNew I md ha').symm)
        (ρ (kp)[a'] ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) := by
    simp only [newRep, ha', ↓reduceDIte]
    rfl
  refine e.trans ?_
  rw [repOK_apply hρ hv.reps_len hk hj σ hσ, reindex_decMat]
  have hj' : j < (mgAlg (I, md)).qtmt.reps.length := by
    rw [mg_reps, List.length_map, hv.reps_len]; exact hj
  rw [getD_map_lt _ _ _ [] hj']
  congr 1
  rw [mg_reps, getD_map_lt _ _ _ [] (by rw [hv.reps_len]; exact hj), keepL_getD md _ _ _ ha']

end NewRep

end GroupIso.Deg2.W3Cl
