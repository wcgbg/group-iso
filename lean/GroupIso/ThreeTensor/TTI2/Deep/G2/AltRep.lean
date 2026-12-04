import GroupIso.ThreeTensor.TTI2.Deep.G2.AltPerm
import GroupIso.ThreeTensor.TTI2.Deep.G2.Main
import GroupIso.MatrixGroup.AltDom.ActAssemble

/-!
# Step G2 for an alternating component: the representation of the presentation

`tensor:degree-two-exit`. The catalogue module `R = F_p^a ⊗ F_p^m` carries
`h ↦ perm(π_h) ⊗ μ_h`, where `π, μ` are the homomorphisms of
`app:matrix-alternating-realization` on the image `P` of `H` on `V_k`, composed with
`ψ : H → P` (`psiK`).

* `range_toGL`: the image of `H` under a representation with listed generator matrices is the
  matrix group of these matrices;
* `psiK`: the homomorphism `H → P` of a representation of the call;
* `decMat_rMatJ`: the listed generator matrices of `R` decode to `perm(π_g) ⊗ μ_g`.

The representation of the presentation (`repA`, `repOK_repA`) is in
`TTI2/Deep/G2/AltRepA.lean`.
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.MatrixGroup (GLin Vec matLin matGroup HomOnMats decPerm decMatP AltRealOut)
open GroupIso.MatrixGroup.W3Coords (genL)
open GroupIso.MatrixGroup.LCLinks (IsLift)
open GroupIso.W10DeepG2 (toGL toGL_val genMats castHom getD_map_lt)
open GroupIso.W5Deep (matK)

/-! ### The image of `H` on an argument -/

section Range

variable {p : ℕ} [Fact p.Prime] {m n : ℕ} {gens : List (List ℕ)}

/-- **The image of `H`** under a representation with listed generator matrices `xs` is the
matrix group `⟨xs⟩`. -/
theorem range_toGL {xs : List FMat} (hperms : PermsOK m gens) (hlen : xs.length = gens.length)
    (φ : genGroup m gens →* Matrix (Fin n) (Fin n) (ZMod p))
    (hφ : HomOnGens gens (xs.map (decMat (decFp p) n n)) φ) :
    (toGL φ).range = genL p n xs := by
  set S : Set (Equiv.Perm (Fin m)) := {σ | ∃ l ∈ gens, PermRep m l σ}
  have htop : (⊤ : Subgroup (genGroup m gens)) =
      Subgroup.closure (((↑) : genGroup m gens → Equiv.Perm (Fin m)) ⁻¹' S) :=
    Subgroup.closure_closure_coe_preimage.symm
  rw [MonoidHom.range_eq_map, htop, MonoidHom.map_closure]
  unfold genL
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ⟨l, hl, hlt⟩, rfl⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have e := hφ j hj t.1 hlt
    have hjx : j < xs.length := hlen ▸ hj
    refine ⟨xs[j], List.getElem_mem hjx, ?_⟩
    unfold IsLift matLin
    rw [toGL_val]
    have ht : t = ⟨t.1, mem_genGroup_of_permRep (List.getElem_mem hj) hlt⟩ := rfl
    rw [ht, e, List.getD_eq_getElem _ _ (by simpa using hjx), List.getElem_map]
  · rintro ⟨X, hX, hg⟩
    obtain ⟨j, hjx, rfl⟩ := List.getElem_of_mem hX
    have hj : j < gens.length := hlen ▸ hjx
    obtain ⟨σ, hσ⟩ := hperms _ (List.getElem_mem hj)
    refine ⟨⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩, ⟨_, List.getElem_mem hj, hσ⟩,
      Units.ext ?_⟩
    rw [toGL_val, hφ j hj σ hσ, List.getD_eq_getElem _ _ (by simpa using hjx), List.getElem_map]
    exact hg

end Range

/-! ### The homomorphism `H → P` -/

section Psi

variable {I : QTMTInst} [Fact I.field.p.Prime]

omit [Fact I.field.p.Prime] in
theorem genL_eq_matK (k : ℕ) : genL I.field.p (I.d k) (genMats I k) = (matK I k).H := by
  unfold GroupIso.MatrixGroup.MatGrpInst.H matGroup genL
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, IsLift]
  constructor
  · rintro ⟨M, hM, h⟩; exact ⟨M, hM, h.symm⟩
  · rintro ⟨M, hM, h⟩; exact ⟨M, hM, h.symm⟩

theorem homOnGens_k {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) {k : ℕ} (hk : k < I.dims.length) :
    HomOnGens I.gens ((genMats I k).map (decMat (decFp I.field.p) (I.d k) (I.d k))) (ρ k) := by
  have h := hρ k hk
  rwa [show (I.reps.map fun r => decMat (decFp I.field.p) (I.d k) (I.d k) (r.getD k [])) =
      (genMats I k).map (decMat (decFp I.field.p) (I.d k) (I.d k)) by
    simp only [genMats, List.map_map]; rfl] at h

/-- **The homomorphism `ψ : H → P`** to the image `P` of `H` on `V_k`. -/
noncomputable def psiK (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (k : ℕ) (hrange : (toGL (ρ k)).range = (matK I k).H) : I.H →* (matK I k).H :=
  (toGL (ρ k)).codRestrict (matK I k).H fun h => hrange ▸ ⟨h, rfl⟩

theorem psiK_val {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    {k : ℕ} (hrange : (toGL (ρ k)).range = (matK I k).H) (h : I.H) :
    ((psiK ρ k hrange h).1 :
      Vec (matK I k).p (matK I k).d →ₗ[ZMod (matK I k).p] Vec (matK I k).p (matK I k).d) =
      Matrix.toLin' (ρ k h) :=
  rfl

theorem range_toGL_k (hV : I.ValidOver (decFp I.field.p) 3)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) {k : ℕ} (hk : k < I.dims.length) :
    (toGL (ρ k)).range = (matK I k).H := by
  rw [← genL_eq_matK]
  exact range_toGL hV.perms (by simp [genMats, hV.reps_len]) (ρ k) (homOnGens_k hρ hk)

/-- The image under `ψ` of a generator is the matrix group element of its listed matrix. -/
theorem psiK_gen {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) {k : ℕ} (hk : k < I.dims.length)
    (hrange : (toGL (ρ k)).range = (matK I k).H) (hlen : I.reps.length = I.gens.length)
    {j : ℕ} (hj : j < I.gens.length) {σ : Equiv.Perm (Fin I.m)} (hσ : PermRep I.m I.gens[j] σ) :
    ((psiK ρ k hrange ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩).1 :
      Vec (matK I k).p (matK I k).d →ₗ[ZMod (matK I k).p] Vec (matK I k).p (matK I k).d) =
      matLin (matK I k).p (matK I k).d ((genMats I k).getD j []) := by
  rw [psiK_val hrange]
  have e := homOnGens_k hρ hk j hj σ hσ
  rw [getD_map_lt _ _ _ [] (by simp [genMats, hlen, hj])] at e
  exact congrArg Matrix.toLin' e

end Psi

/-! ### The listed matrices of the catalogue module -/

section Decode

variable {p : ℕ} [Fact p.Prime]

theorem getD_map_range {α : Type*} (f : ℕ → α) {n i : ℕ} (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem decMat_unitRows (n : ℕ) :
    decMat (decFp p) n n (GroupIso.W10DeepG2.unitRows n) = 1 := by
  ext i j
  have := congrFun (GroupIso.W10DeepG2.decVec_unitV (p := p) n i) j
  show decVec (decFp p) n ((GroupIso.W10DeepG2.unitRows n).getD i []) j = _
  rw [GroupIso.W10DeepG2.unitRows, getD_map_range _ i.2, this, Pi.single_apply, Matrix.one_apply]
  by_cases h : j = i
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm)]

theorem permRep_fixPerm (a : ℕ) (l : List ℕ) :
    PermRep a (GroupIso.W4AltDom.fixPerm a l) (decPerm a l) := by
  refine ⟨?_, fun i => GroupIso.W4AltDom.fixPerm_getD a l i i.2⟩
  unfold GroupIso.W4AltDom.fixPerm
  split_ifs with h
  · obtain ⟨σ, hσ⟩ := GroupIso.W4AltDom.permRep_of_isPerm h
    exact hσ.1
  · simp

theorem decMat_rMat {a m : ℕ} {l : List ℕ} {σ : Equiv.Perm (Fin a)} (hl : PermRep a l σ)
    (M : FMat) :
    decMat (decFp p) (a * m) (a * m) (rMat p a m l M) = permMat σ (decMat (decFp p) m m M) := by
  ext i i'
  have hi := i.2
  have hi' := i'.2
  simp only [decMat, rMat]
  rw [getD_map_range _ hi, getD_map_range _ hi', permMat_apply]
  have hlσ : l.getD (i' / m) 0 = (σ (blk i') : ℕ) := hl.2 (blk i')
  unfold rEntry
  by_cases hb : σ (blk i') = blk i
  · have : l.getD (i' / m) 0 = i / m := by rw [hlσ, hb]; rfl
    rw [ite_eq_left this, ite_eq_left hb]
    simp only [decFp, List.headD_cons, ZMod.natCast_mod]
    rfl
  · have : ¬ l.getD (i' / m) 0 = i / m := by
      rw [hlσ]; intro h; exact hb (Fin.ext (by rw [h]; rfl))
    rw [ite_eq_right this, ite_eq_right hb]
    simp [decFp]

/-- The listed perm values of `HomOnMats` as a decoded permutation. -/
theorem getD_map_decPerm (a : ℕ) (l : List (List ℕ)) (j : ℕ) :
    (l.map (decPerm a)).getD j 1 = decPerm a (l.getD j []) := by
  by_cases hj : j < l.length
  · rw [getD_map_lt _ _ _ [] hj]
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]
    unfold decPerm
    split_ifs with h
    · obtain ⟨σ, hσ⟩ := h
      have ha : a = 0 := by have := hσ.1; simpa using this.symm
      subst ha
      exact Subsingleton.elim _ _
    · rfl

theorem getD_map_decMatP (o : AltRealOut) (j : ℕ) :
    (o.2.2.2.2.2.map (decMatP p o.2.1)).getD j 1 = decMat (decFp p) o.2.1 o.2.1 (muL o j) := by
  unfold muL
  by_cases hj : j < o.2.2.2.2.2.length
  · rw [getD_map_lt _ _ _ [] hj, ite_eq_left hj]; rfl
  · rw [List.getD_eq_default _ _ (by simpa using hj), ite_eq_right hj, decMat_unitRows]

/-- **The listed matrices of the catalogue module decode to `perm(π_g) ⊗ μ_g`.** -/
theorem decMat_rMatJ (o : AltRealOut) (j : ℕ) :
    decMat (decFp p) (o.1 * o.2.1) (o.1 * o.2.1) (rMatJ p o j) =
      permMat ((o.2.2.2.2.1.map (decPerm o.1)).getD j 1)
        ((o.2.2.2.2.2.map (decMatP p o.2.1)).getD j 1) := by
  rw [getD_map_decPerm, getD_map_decMatP, rMatJ]
  exact decMat_rMat (permRep_fixPerm _ _) _

end Decode

end GroupIso.W11DeepG2
