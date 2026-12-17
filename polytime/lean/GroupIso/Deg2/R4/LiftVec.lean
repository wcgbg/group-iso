import GroupIso.Deg2.R4b.KerPolyTime
import GroupIso.GroupIsoSec.ModuleTransport.Twist

/-!
# Lifting matrices on the factor modules to the group of a call

`lem:joint-separation` (the constructive part of the proof of `lem:joint-separation`: "constructive
membership and lifting give, for each chosen generator `e` of `E`, an original element mapping
to `(e, 1)`"), `prelim:permutation-model` (straight-line programs evaluate any additional action) and `prelim:permutation-model`
(`struct:permutation-operations`, constructive membership). Not a numbered environment.

The group `H` of a call acts on the vectors of `F_p^a`, `a = Σ d_i`, through the block-diagonal
matrices of its elements on `V_0 ⊕ ⋯ ⊕ V_{s-1}` (degree `p^a ≤ budget`). A block-diagonal
matrix `X` in the image of `H` is lifted to `H` by a straight-line program for the permutation
of `X` in the generators of this action (`Cited.sims71_membership`), evaluated on the generators
of `H` (`betaOf` of `GroupIso/GroupIsoSec/ModuleTransport/Twist.lean`).

* `bdMat p I M`: the block-diagonal matrix of a family of factor matrices; `bdMat_inj`.
* `vecPerm`, `vecGens`, `vecGrp`: the action on the vectors, as a permutation group.
* `liftMat memb I X`: the lift; `liftMat_spec`: it lies in `H` and acts on every factor module as
  `X` does, when `X` is the block-diagonal matrix of an element of `H`.
* `betaOf_slp`: the straight-line program behind `betaOf`, in any group.
* `liftMat_polyTime`.
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4b GroupIso.GroupIsoSec.ModAlg Matrix
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### Block-diagonal matrices -/

section Block

variable {K : Type*} [CommRing K]

theorem kron_one_right_inj {a : ℕ} {A B : Matrix (Fin a) (Fin a) K}
    (h : kron A (1 : Matrix (Fin 1) (Fin 1) K) = kron B 1) : A = B := by
  have h2 := (Matrix.reindex finProdFinEquiv finProdFinEquiv).injective h
  ext i j
  have := congrFun (congrFun h2 (i, 0)) (j, 0)
  simpa only [kroneckerMap_apply, one_apply_eq, mul_one] using this

theorem blockSum_inj {a b : ℕ} {A A' : Matrix (Fin a) (Fin a) K} {B B' : Matrix (Fin b) (Fin b) K}
    (h : blockSum A B = blockSum A' B') : A = A' ∧ B = B' := by
  have h2 := (Matrix.reindex finSumFinEquiv finSumFinEquiv).injective h
  obtain ⟨h1, -, -, h4⟩ := Matrix.fromBlocks_inj.1 h2
  exact ⟨h1, h4⟩

variable {p : ℕ} {d : ℕ → ℕ}

/-- **The matrix of a direct sum of factor modules determines the factor matrices.** -/
theorem shapeMat_sumShape_inj (M M' : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (l : List ℕ)
    (h : shapeMat p d M (l.map fun i => [⟨i, false, 0⟩]) =
      shapeMat p d M' (l.map fun i => [⟨i, false, 0⟩])) :
    ∀ i ∈ l, M i = M' i := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have h' : blockSum (compMat p d M [⟨i, false, 0⟩])
        (shapeMat p d M (l.map fun i => [⟨i, false, 0⟩])) =
        blockSum (compMat p d M' [⟨i, false, 0⟩])
          (shapeMat p d M' (l.map fun i => [⟨i, false, 0⟩])) := h
    obtain ⟨h1, h2⟩ := blockSum_inj h'
    rw [List.forall_mem_cons]
    refine ⟨?_, ih h2⟩
    have hf : ∀ N : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K,
        compMat p d N [⟨i, false, 0⟩] = kron (N i) (1 : Matrix (Fin 1) (Fin 1) K) := fun N => by
      show kron (factorMat p d N ⟨i, false, 0⟩) (1 : Matrix (Fin 1) (Fin 1) K) = _
      have : factorMat p d N ⟨i, false, 0⟩ = N i := by simp [factorMat]
      rw [this]
    rw [hf, hf] at h1
    exact kron_one_right_inj h1

end Block

/-- **The block-diagonal matrix** on `V_0 ⊕ ⋯ ⊕ V_{s-1}` of a family of factor matrices (the
matrix of `bdHom`, `bdHom_apply`). -/
noncomputable def bdMat (p : ℕ) (I : QTMTInst)
    (M : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)) :
    Matrix (Fin (dimSum I.dims)) (Fin (dimSum I.dims)) (ZMod p) :=
  Matrix.reindex (finCongr (shapeDim_sumShape (I := I))) (finCongr (shapeDim_sumShape (I := I)))
    (shapeMat p I.d M (sumShape I.dims.length))

theorem bdMat_inj {p : ℕ} {I : QTMTInst} {M M' : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i))
    (ZMod p)} (h : bdMat p I M = bdMat p I M') (i : ℕ) : M i = M' i := by
  have h2 := (Matrix.reindex (finCongr (shapeDim_sumShape (I := I)))
    (finCongr (shapeDim_sumShape (I := I)))).injective h
  by_cases hi : i < I.dims.length
  · exact shapeMat_sumShape_inj M M' _ h2 i (List.mem_range.2 hi)
  · have h0 : I.d i = 0 := by
      rw [QTMTInst.d]; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
    exact matrix_subsingleton' h0 _ _

theorem bdHom_apply {I : QTMTInst} [Fact I.field.p.Prime]
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) (h : I.H) :
    bdHom ρ h = bdMat I.field.p I (fun i => ρ i h) := rfl

/-! ### The action on the vectors and the lift -/

/-- The permutation of the vectors of `F_p^a`, `a = Σ d_i`, induced by the matrix `X` (the
vectors numbered by their position in `allVecs`). -/
def vecPerm (I : QTMTInst) (X : FMat) : List ℕ :=
  pairPermK I.field.p (dimSum I.dims) I.budget 0 (X, [])

/-- The generators of `H` acting on the vectors by their block-diagonal matrices. -/
def vecGens (I : QTMTInst) : List (List ℕ) :=
  (List.range I.gens.length).map fun j => vecPerm I (bdGen I j)

/-- The image of `H` on the vectors of `F_p^a`, a permutation group of degree `p^a`. The degree
is written `nVec I + 0`, the degree of the action `pairHomK` of `R4b` on `F_p^a ⊔ Ω` with `Ω`
empty, so that the two agree definitionally. -/
def vecGrp (I : QTMTInst) : PermGrp := ⟨nVec I + 0, vecGens I⟩

/-- **A lift of a block-diagonal matrix** (`lem:joint-separation`): a straight-line program for the
permutation of `X` on the vectors, in the generators of `vecGrp I`, evaluated on the generators
of `H`. -/
def liftMat (memb : PermGrp × List ℕ → Option SLP) (I : QTMTInst) (X : FMat) : List ℕ :=
  betaOf memb I.m (nVec I + 0) (vecGens I) I.gens (vecPerm I X)

/-! ### Straight-line programs -/

section Slp

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
include hmemb

/-- **The program behind `betaOf`.** If `σ ∈ Γ`, the membership program `P` computes `σ` from
the generators of `Γ`, and `betaOf` lists the output of `P` on any listed elements `bs`. -/
theorem betaOf_slp {Γ : PermGrp} (hΓ : Γ.Valid) {g : List ℕ} {σ : Equiv.Perm (Fin Γ.m)}
    (hσ : PermRep Γ.m g σ) (hmem : σ ∈ Γ.G) {n : ℕ} {βgens : List (List ℕ)}
    {bs : List (Equiv.Perm (Fin n))} (hβ : List.Forall₂ (PermRep n) βgens bs) :
    ∃ P : SLP, P.eval (Γ.gens.map (decPerm Γ.m)) = [σ] ∧
      ∃ u, P.eval bs = [u] ∧ PermRep n (betaOf memb n Γ.m Γ.gens βgens g) u := by
  have hP : (slpOf memb Γ g).eval (Γ.gens.map (decPerm Γ.m)) = [σ] := slpOf_eval hmemb hΓ hσ hmem
  have hlen : (slpOf memb Γ g).outs.length = 1 := by
    have := congrArg List.length hP
    simpa [SLP.eval] using this
  obtain ⟨u, hu⟩ : ∃ u, (slpOf memb Γ g).eval bs = [u] :=
    List.length_eq_one_iff.1 (by simp [SLP.eval, hlen])
  refine ⟨slpOf memb Γ g, hP, u, hu, ?_⟩
  have hE := permOps_evalL_spec hβ (slpOf memb Γ g)
  rw [hu] at hE
  obtain ⟨X, hX, hXu⟩ := forall₂_singleton_right hE
  unfold betaOf
  rw [hX, List.headD_cons]
  exact hXu

end Slp

section Sem

variable {I : QTMTInst} [Fact I.field.p.Prime] {k : ℕ}

/-- The action of `H` on the vectors of `F_p^a`. -/
noncomputable def vecHom (hb : I.field.p ^ dimSum I.dims ≤ I.budget)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) :
    I.H →* Equiv.Perm (Fin (nVec I + 0)) :=
  (pairHomK hb 0).comp ((bdHom ρ).toHomUnits.prod 1)

theorem vecPerm_rep (hb : I.field.p ^ dimSum I.dims ≤ I.budget) {X : FMat}
    {A : GL (Fin (dimSum I.dims)) (ZMod I.field.p)}
    (hA : decMat (decFp I.field.p) (dimSum I.dims) (dimSum I.dims) X = A.val) :
    PermRep (nVec I + 0) (vecPerm I X) (pairHomK hb 0 (A, 1)) :=
  pairPermK_rep hb (x := (A, 1)) hA ⟨rfl, fun i => i.elim0⟩

variable (hv : I.ValidOver (decFp I.field.p) k)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
  (hρ : I.RepOK (decFp I.field.p) ρ)
include hv hρ

theorem vecGens_rep (hb : I.field.p ^ dimSum I.dims ≤ I.budget) {j : ℕ}
    (hj : j < I.gens.length) {σ : Equiv.Perm (Fin I.m)}
    (hσ : PermRep I.m (I.gens.getD j []) σ) (hσH : σ ∈ I.H) :
    PermRep (nVec I + 0) ((vecGens I).getD j []) (vecHom hb ρ ⟨σ, hσH⟩) := by
  rw [vecGens, getD_map_range _ _ _ hj]
  exact vecPerm_rep hb (A := (bdHom ρ).toHomUnits ⟨σ, hσH⟩) (decMat_bdGen hv hρ hj hσ hσH)

theorem vecGrp_valid (hb : I.field.p ^ dimSum I.dims ≤ I.budget) : (vecGrp I).Valid := by
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hl
  have hj' := List.mem_range.1 hj
  obtain ⟨σ, hσ, hσH⟩ := exists_gen hv hj'
  have := vecGens_rep hv hρ hb hj' hσ hσH
  rw [vecGens, getD_map_range _ _ _ hj'] at this
  exact ⟨_, this⟩

/-- The generators of `H`, as elements of `H`. -/
noncomputable def hGens (I : QTMTInst) (hv : I.ValidOver (decFp I.field.p) k) : List I.H :=
  I.gens.attach.map fun l => ⟨decPerm I.m l.1, by
    obtain ⟨τ, hτ⟩ := hv.perms l.1 l.2
    rw [decPerm_eq hτ]
    exact mem_genGroup_of_permRep l.2 hτ⟩

omit [Fact I.field.p.Prime] hρ in
theorem hGens_val : (hGens I hv).map I.H.subtype = I.gens.map (decPerm I.m) := by
  simp [hGens]

omit [Fact I.field.p.Prime] hρ in
theorem hGens_rep : List.Forall₂ (PermRep I.m) I.gens ((hGens I hv).map I.H.subtype) := by
  rw [hGens_val hv]
  exact forall₂_decPerm hv.perms

theorem vecGens_map (hb : I.field.p ^ dimSum I.dims ≤ I.budget) :
    (vecGens I).map (decPerm (nVec I + 0)) = (hGens I hv).map (vecHom hb ρ) := by
  have hlen : (hGens I hv).length = I.gens.length := by simp [hGens]
  refine List.ext_getElem (by simp [vecGens, hlen]) fun j h1 h2 => ?_
  have hj : j < I.gens.length := by simpa [vecGens] using h1
  obtain ⟨τ, hτ⟩ := hv.perms _ (List.getElem_mem hj)
  have hτ' : PermRep I.m (I.gens.getD j []) τ := by rwa [List.getD_eq_getElem _ _ hj]
  have hτH : τ ∈ I.H := mem_genGroup_of_permRep (List.getElem_mem hj) hτ
  have hrep := vecGens_rep hv hρ hb hj hτ' hτH
  have hg : (hGens I hv)[j]'(by rw [hlen]; exact hj) = ⟨τ, hτH⟩ :=
    Subtype.ext (by simp [hGens, decPerm_eq hτ])
  rw [List.getElem_map, List.getElem_map, hg]
  rw [List.getD_eq_getElem _ _ (by simpa [vecGens] using hj)] at hrep
  exact decPerm_eq hrep

theorem vecGrp_G (hb : I.field.p ^ dimSum I.dims ≤ I.budget) :
    (vecGrp I).G = (vecHom hb ρ).range := by
  have hval : PermsOK (nVec I + 0) (vecGens I) := vecGrp_valid hv hρ hb
  show genGroup (nVec I + 0) (vecGens I) = _
  rw [genGroup_eq_closure_decPerm hval, vecGens_map hv hρ hb]
  have htop : Subgroup.closure {x | x ∈ hGens I hv} = ⊤ := by
    apply Subgroup.map_injective I.H.subtype_injective
    rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    have : I.H.subtype '' {x | x ∈ hGens I hv} = {g | g ∈ (hGens I hv).map I.H.subtype} := by
      ext g; simp
    rw [this, hGens_val hv, ← genGroup_eq_closure_decPerm hv.perms]
    rfl
  rw [MonoidHom.range_eq_map, ← htop, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]

/-- **The lift is correct.** If `X` is the block-diagonal matrix of some `h₀ ∈ H`, then
`liftMat memb I X` lists an element `h ∈ H` with the same block-diagonal matrix, hence the same
matrix on every factor module. -/
theorem liftMat_spec {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
    (hb : I.field.p ^ dimSum I.dims ≤ I.budget)
    {X : FMat} {h₀ : I.H}
    (hX : decMat (decFp I.field.p) (dimSum I.dims) (dimSum I.dims) X = bdHom ρ h₀) :
    ∃ h : I.H, PermRep I.m (liftMat memb I X) h.1 ∧ ∀ i, ρ i h = ρ i h₀ := by
  have hσ : PermRep (vecGrp I).m (vecPerm I X) (vecHom hb ρ h₀) :=
    vecPerm_rep hb (A := (bdHom ρ).toHomUnits h₀) hX
  have hmem : vecHom hb ρ h₀ ∈ (vecGrp I).G := by
    rw [vecGrp_G hv hρ hb]; exact ⟨h₀, rfl⟩
  obtain ⟨P, hP, u, hu, hrep⟩ := betaOf_slp hmemb (vecGrp_valid hv hρ hb) hσ hmem (hGens_rep hv)
  change P.eval ((vecGens I).map (decPerm (nVec I + 0))) = [vecHom hb ρ h₀] at hP
  rw [vecGens_map hv hρ hb, SLP.eval_map, List.map_eq_singleton_iff] at hP
  obtain ⟨x, hx, hψx⟩ := hP
  rw [SLP.eval_map, hx, List.map_cons, List.map_nil, List.cons.injEq] at hu
  refine ⟨x, ?_, ?_⟩
  · rw [show x.1 = u from hu.1]; exact hrep
  · have h1 := pairHomK_injective hb 0 hψx
    have h2 : bdHom ρ x = bdHom ρ h₀ := congrArg Units.val (congrArg Prod.fst h1)
    rw [bdHom_apply, bdHom_apply] at h2
    exact bdMat_inj h2

end Sem

/-! ### Polynomial time -/

section PolyTime

theorem vecPerm_polyTime : ComputableInPolyTime (fun q : QTMTInst × FMat => vecPerm q.1 q.2)
    (encPair QTMTInst.enc QTMTInst.encFMat) (encList encUnary) := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1)
    (encPair QTMTInst.enc QTMTInst.encFMat) QTMTInst.enc := fst _ _
  have hpar : ComputableInPolyTime (fun q : QTMTInst × FMat =>
      (q.1.field.p, dimSum q.1.dims, q.1.budget, 0))
      (encPair QTMTInst.enc QTMTInst.encFMat)
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) :=
    (qp_polyTime.comp hI).prod ((dimSum_polyTime.comp (qdims_polyTime.comp hI)).prod
      ((qbud_polyTime.comp hI).prod (const _)))
  have hX : ComputableInPolyTime (fun q : QTMTInst × FMat => ((q.2, []) : FMat × List ℕ))
      (encPair QTMTInst.enc QTMTInst.encFMat) (encPair QTMTInst.encFMat (encList encUnary)) :=
    (snd _ _).prod (const _)
  exact pairPermK_polyTime.comp (g := fun q : QTMTInst × FMat =>
    ((q.1.field.p, dimSum q.1.dims, q.1.budget, 0), (q.2, []))) (hpar.prod hX)

theorem vecGens_polyTime : ComputableInPolyTime vecGens QTMTInst.enc encPermLs := by
  have hbody : ComputableInPolyTime (fun q : QTMTInst × ℕ => vecPerm q.1 (bdGen q.1 q.2))
      (encPair QTMTInst.enc encUnary) (encList encUnary) :=
    vecPerm_polyTime.comp (g := fun q : QTMTInst × ℕ => (q.1, bdGen q.1 q.2))
      ((fst _ _).prod bdGen_polyTime)
  have hl : ComputableInPolyTime (fun I : QTMTInst => List.range I.gens.length) QTMTInst.enc
      (encList encUnary) := by
    have h1 : ComputableInPolyTime (fun l : List (List ℕ) => List.range l.length) encPermLs
        (encList encUnary) := by polytime
    exact h1.comp qgens_polyTime
  exact mapWithInput (f := fun (I : QTMTInst) (j : ℕ) => vecPerm I (bdGen I j)) hl hbody

theorem liftMat_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (fun q : QTMTInst × FMat => liftMat memb q.1 q.2)
      (encPair QTMTInst.enc QTMTInst.encFMat) encPermL := by
  have hI : ComputableInPolyTime (fun q : QTMTInst × FMat => q.1)
    (encPair QTMTInst.enc QTMTInst.encFMat) QTMTInst.enc := fst _ _
  have hn : ComputableInPolyTime (fun q : QTMTInst × FMat => nVec q.1 + 0)
      (encPair QTMTInst.enc QTMTInst.encFMat) encUnary := by
    have ha : ComputableInPolyTime (fun z : ℕ => z + 0) encUnary encUnary := by polytime
    exact ha.comp (nVec_polyTime.comp hI)
  have hargs : ComputableInPolyTime (fun q : QTMTInst × FMat =>
      (q.1.m, nVec q.1 + 0, vecGens q.1, q.1.gens, vecPerm q.1 q.2))
      (encPair QTMTInst.enc QTMTInst.encFMat) encBP :=
    (qm_polyTime.comp hI).prod (hn.prod ((vecGens_polyTime.comp hI).prod
      ((qgens_polyTime.comp hI).prod vecPerm_polyTime)))
  exact (betaOf_polyTime hmembPT).comp (g := fun q : QTMTInst × FMat =>
    (q.1.m, nVec q.1 + 0, vecGens q.1, q.1.gens, vecPerm q.1 q.2)) hargs

end PolyTime

end GroupIso.Deg2.W3R4
