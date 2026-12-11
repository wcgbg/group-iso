import GroupIso.ThreeTensor.Alg3.CubicHomMath

/-!
# The detected equations: generic correctness of the list operations

* `genL_dec`: the computed matrix of a generator on the tensor module of a valid instance.
* `pairs_mulVec_iff`: a linear system listed as pairs (row, right-hand side).
* `n2P_mem`, `n2P_len`, `n2P_wf`: `n2P` lists a basis of the vectors of `N` on which given
  functionals vanish.
-/

namespace GroupIso.ThreeTensor.W3Cubic

open GroupIso Matrix GroupIso.GroupIsoSec.CohomAlg2

/-- **The matrix of a generator** on the tensor module of a valid instance. -/
theorem genL_dec {J : QTMTInst} {k : ℕ} (hJ : J.ValidFp k)
    {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod J.field.p)}
    (hρ : J.RepOK (decFp J.field.p) ρ) {j : ℕ} (hj : j < J.gens.length)
    {σ : Equiv.Perm (Fin J.m)} (hσ : PermRep J.m J.gens[j] σ) :
    decMat (decFp J.field.p) J.D J.D
        (Alg2.lMat (Alg2.aparOf J) (Alg2.rdGen J.field.p J.dims J.reps j)) =
      J.L ρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
  obtain ⟨ch, hch⟩ := hJ.2.2.cocycle ρ hρ
  have hrel := Alg2.genAData_rel hJ hρ hch
  have hlen1 : j < (Alg2.genAData J).length := by simpa [Alg2.genAData] using hj
  have hlen2 : j < (Alg2.gensIn J.gens hJ.2.2.perms).length := by
    simpa [Alg2.length_gensIn] using hj
  have hR := hrel.get hlen1 hlen2
  have e1 : (Alg2.genAData J).get ⟨j, hlen1⟩ = Alg2.adGen (Alg2.aparOf J) J.reps J.c j := by
    simp [Alg2.genAData]
  have e2 : (Alg2.gensIn J.gens hJ.2.2.perms).get ⟨j, hlen2⟩ =
      ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
    apply Subtype.ext
    show ((Alg2.gensIn J.gens hJ.2.2.perms)[j]).1 = σ
    rw [Alg2.getElem_gensIn, List.getD_eq_getElem _ _ hj, decPerm_eq hσ]
  rw [e1] at hR
  exact (Alg2.decMat_lMat hJ hR.1).trans (congrArg (J.L ρ) e2)

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

theorem dotP_lt' (n : ℕ) (r v : FVec) : dotP p n r v < p := by
  unfold dotP
  have : ∀ (L : List ℕ) (a : ℕ), a < p → L.foldl (dotStep p r v) a < p := by
    intro L
    induction L with
    | nil => intro a ha; exact ha
    | cons l L ih => intro a _; exact ih _ (md_lt _)
  exact this _ _ (Fact.out : p.Prime).pos

/-- **A linear system listed as pairs** (row, right-hand side). -/
theorem pairs_mulVec_iff (m : ℕ) (prs : List (FVec × FElt)) (x : Fin m → ZMod p) :
    decMat (decFp p) prs.length m (prs.map Prod.fst) *ᵥ x =
        decVec (decFp p) prs.length (prs.map Prod.snd) ↔
      ∀ pr ∈ prs, (V[m] pr.1) ⬝ᵥ x = decFp p pr.2 := by
  have hk : ∀ k : Fin prs.length, (decMat (decFp p) prs.length m (prs.map Prod.fst) *ᵥ x) k =
      (V[m] (prs[(k : ℕ)]).1) ⬝ᵥ x := by
    intro k
    simp only [mulVec, dotProduct, decMat, decVec]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  have hk' : ∀ k : Fin prs.length, decVec (decFp p) prs.length (prs.map Prod.snd) k =
      decFp p (prs[(k : ℕ)]).2 := by
    intro k
    simp only [decVec]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  constructor
  · intro h pr hpr
    obtain ⟨k, hk0, rfl⟩ := List.getElem_of_mem hpr
    have := congrFun h ⟨k, hk0⟩
    rw [hk, hk'] at this
    exact this
  · intro h
    funext k
    rw [hk, hk']
    exact h _ (List.getElem_mem _)

/-! ### `N₂` -/

/-- `Σ_i a_i u_i`, as a linear map. -/
def comboLin (D : ℕ) (Nb : List FVec) : (Fin Nb.length → ZMod p) →ₗ[ZMod p] (Fin D → ZMod p) where
  toFun a := ∑ i : Fin Nb.length, a i • (V[D] (Nb.getD i []))
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [mul_smul, Finset.smul_sum]

theorem spanVecs_eq_range (D : ℕ) (Nb : List FVec) :
    spanVecs (decFp p) D Nb = LinearMap.range (comboLin (p := p) D Nb) := by
  rw [spanVecs]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    refine ⟨Pi.single ⟨i, hi⟩ 1, ?_⟩
    simp only [comboLin, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => by simp [hb]) (by simp)]
    rw [Pi.single_eq_same, one_smul, List.getD_eq_getElem _ _ hi]
  · rintro _ ⟨a, rfl⟩
    simp only [comboLin, LinearMap.coe_mk, AddHom.coe_mk]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_, List.getElem_mem i.2, by rw [List.getD_eq_getElem _ _ i.2]⟩

theorem n2P_mem (D : ℕ) (Nl zs : List FVec) (v : Fin D → ZMod p) :
    v ∈ spanVecs (decFp p) D (n2P p D Nl zs) ↔
      v ∈ spanVecs (decFp p) D Nl ∧ ∀ z ∈ zs, (V[D] z) ⬝ᵥ v = 0 := by
  set Nb := FpLA.spanBasis p D Nl with hNb
  have hspan : spanVecs (decFp p) D Nl = LinearMap.range (comboLin (p := p) D Nb) := by
    rw [← spanVecs_eq_range, hNb, FpLA.spanBasis_span]
  have hker := FpLA.kernel_span (p := p) zs.length Nb.length (coefRowsP p D Nb zs)
  -- the listed vectors are the images of the kernel vectors
  have himg : spanVecs (decFp p) D (n2P p D Nl zs) =
      (spanVecs (decFp p) Nb.length (FpLA.kernel p zs.length Nb.length
        (coefRowsP p D Nb zs))).map (comboLin (p := p) D Nb) := by
    rw [spanVecs, spanVecs, Submodule.map_span]
    congr 1
    ext w
    simp only [n2P, ← hNb, Set.mem_ofPred_eq, Set.mem_image, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
      rw [decVec_comboP]
      rfl
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
      rw [decVec_comboP]
      rfl
  rw [himg, hker, hspan]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, coefRowsP_mulVec_eq_zero] at ha
    exact ha
  · rintro ⟨⟨a, rfl⟩, hz⟩
    refine ⟨a, ?_, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, coefRowsP_mulVec_eq_zero]
    exact hz

theorem n2P_len (D : ℕ) (Nl zs : List FVec) : (n2P p D Nl zs).length ≤ D := by
  have h1 := (FpLA.kernel_linearIndependent (p := p) zs.length (FpLA.spanBasis p D Nl).length
    (coefRowsP p D (FpLA.spanBasis p D Nl) zs)).fintype_card_le_finrank
  have h2 := (FpLA.spanBasis_linearIndependent (p := p) D Nl).fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fin_fun] at h1 h2
  simp only [n2P, List.length_map]
  omega

theorem n2P_wf (D : ℕ) (Nl zs : List FVec) : ∀ v ∈ n2P p D Nl zs, WellFormedVec p 1 D v := by
  intro v hv
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hv
  refine ⟨by simp [comboP], fun e he => ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton.1 hx]; exact dotP_lt' _ _ _⟩

end GroupIso.ThreeTensor.W3Cubic
