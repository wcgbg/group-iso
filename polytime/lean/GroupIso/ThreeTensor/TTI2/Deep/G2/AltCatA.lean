import GroupIso.ThreeTensor.TTI2.Deep.G2.AltValid
import GroupIso.MatrixGroup.AltDom.Sections
import GroupIso.Deg2.Alg3.LblPreAux

/-!
# Step G2 for an alternating component: the catalogue

`tensor:degree-two-exit`: "The entire `R_i` is one catalogue module. Its
dimension is at most `4 dim A_i/3`. The setwise stabilizer in `H` of `F_p e_ν ⊗ F_p^{m_i}` has
image of order at most `p^{5 dim A_i}` on that subspace. The same theorem makes the action on
`R_i` alternating-dominant."

* `spanVecs_summL`: the listed summands span the blocks `F_p e_ν ⊗ F_p^m` (`blockSub`);
* `blk_internal`, `blk_map`, `blk_stab`: the decomposition, the permutation of the summands and
  the summand-stabilizer bound, for matrices given by their entries (`rv`) as `perm(σ) ⊗ M`;
* `simpleSectionBound_of_sectionBound`: the section bounds of `MatrixGroup` give those of
  `Deg2` (the nonalternating hypothesis of `Deg2.SimpleSectionBound` is the stronger one);
* `catA_ok`: the catalogue conditions (`Deg2.CatalogueOK`) of the presentation of an alternating
  argument, with the dimension budget `a m ≤ 2 dim V_k`, the summand-stabilizer bound
  `|μ(P)| ≤ p^{5 dim V_k}` and the section bound `AltDom.sectionBound_permProd` (`3^a ≤ T_cl`).
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.MatrixGroup (AltRealOut DeletedPresentation GLin Vec tensLin SectionBound)
open GroupIso.Deg2 (CatalogueOK CataloguePres dimFn SimpleSectionBound IsSection)
open GroupIso.Deg2.Alg2.FpA (unitV)
open GroupIso.W5Deep (matK)
open GroupIso.W10DeepG2 (genMats)

/-! ### The blocks -/

section Blocks

variable {p : ℕ} [Fact p.Prime] {a m : ℕ}

theorem decVec_unitV_fpe (ν : Fin a) (κ : Fin m) :
    decVec (decFp p) (a * m) (unitV (a * m) (κ + m * ν)) =
      Pi.single (finProdFinEquiv (ν, κ)) 1 := by
  have h := GroupIso.W10DeepG2.decVec_unitV (p := p) (a * m) (finProdFinEquiv (ν, κ))
  have hv : ((finProdFinEquiv (ν, κ) : Fin (a * m)) : ℕ) = κ + m * ν := rfl
  rw [hv] at h
  exact h

/-- **The listed summands span the blocks** `F_p e_ν ⊗ F_p^m`. -/
theorem spanVecs_summL (ν : Fin a) :
    spanVecs (decFp p) (a * m) ((summL a m).getD ν []) = blockSub ν := by
  rw [summL, getD_map_range _ ν.2]
  unfold spanVecs
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨κ, hκ, rfl⟩ := List.mem_map.1 hv
    rw [decVec_unitV_fpe ν ⟨κ, List.mem_range.1 hκ⟩]
    intro i hi
    rw [Pi.single_apply, ite_eq_right]
    rintro rfl
    exact hi (blk_fpe _ _)
  · intro v hv
    have hsum : v = ∑ κ : Fin m, v (finProdFinEquiv (ν, κ)) •
        (Pi.single (finProdFinEquiv (ν, κ)) 1 : Fin (a * m) → ZMod p) := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      by_cases hb : blk i = ν
      · rw [Finset.sum_eq_single (crd i)]
        · rw [ite_eq_left (by rw [← hb, fpe_blk_crd])]
          rw [← hb, fpe_blk_crd]
        · intro κ _ hκ
          rw [ite_eq_right]
          intro he
          apply hκ
          rw [he, crd_fpe]
        · simp
      · rw [hv i hb]
        refine (Finset.sum_eq_zero fun κ _ => ?_).symm
        rw [ite_eq_right]
        intro he
        apply hb
        rw [he, blk_fpe]
    rw [hsum]
    refine Submodule.sum_mem _ fun κ _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_, List.mem_map.2 ⟨κ, List.mem_range.2 κ.2, rfl⟩, decVec_unitV_fpe ν κ⟩

theorem nSummands_catA (o : AltRealOut) (g : ℕ) : (catA o g).nSummands 0 = o.1 := by
  simp [CataloguePres.nSummands, catA, summL]

omit [Fact p.Prime] in
/-- A matrix given by its entries is `perm(σ) ⊗ M`. -/
theorem eq_permMat_of_rv {B : Matrix (Fin (a * m)) (Fin (a * m)) (ZMod p)}
    {σ : Equiv.Perm (Fin a)} {M : Matrix (Fin m) (Fin m) (ZMod p)}
    (hB : ∀ i j, rv B i j = rv (permMat σ M) i j) : B = permMat σ M := by
  ext i j
  have := hB i j
  simpa [rv] using this

/-- **The decomposition into the blocks.** -/
theorem blk_internal {n N : ℕ} (hn : n = a * m) (hN : N = a) (hm : 0 < m)
    (R : Fin N → Submodule (ZMod p) (Fin n → ZMod p))
    (hR : ∀ ν : Fin N, R ν = spanVecs (decFp p) n ((summL a m).getD ν [])) :
    DirectSum.IsInternal R ∧ ∀ ν, R ν ≠ ⊥ := by
  subst n N
  have e : R = fun ν => blockSub ν := funext fun ν => by rw [hR, spanVecs_summL]
  subst e
  exact ⟨blockSub_isInternal, fun ν => (blockSub_ne_bot hm ν).2 inferInstance⟩

/-- **`perm(σ) ⊗ M` permutes the blocks**, through `σ'`, the permutation `σ` of the block
indices `Fin N = Fin a`. -/
theorem blk_map {n N : ℕ} (hn : n = a * m) (hN : N = a)
    (R : Fin N → Submodule (ZMod p) (Fin n → ZMod p))
    (hR : ∀ ν : Fin N, R ν = spanVecs (decFp p) n ((summL a m).getD ν []))
    {B : Matrix (Fin n) (Fin n) (ZMod p)} {σ : Equiv.Perm (Fin a)} {σ' : Equiv.Perm (Fin N)}
    (hσ : σ' = Equiv.permCongrHom (finCongr hN.symm) σ)
    {M M' : Matrix (Fin m) (Fin m) (ZMod p)} (hMM : M * M' = 1)
    (hB : ∀ i j, rv B i j = rv (permMat σ M) i j) (ν : Fin N) :
    (R ν).map (Matrix.toLin' B) = R (σ' ν) := by
  subst n N hσ
  rw [eq_permMat_of_rv hB, hR, hR, spanVecs_summL, spanVecs_summL,
    map_permMat_blockSub σ M M' hMM]
  rfl

/-- `perm(σ) ⊗ M` acts on a block fixed by `σ` as `M` on every block. -/
theorem permMat_block_fixed {σ : Equiv.Perm (Fin a)} {M : Matrix (Fin m) (Fin m) (ZMod p)}
    {ν : Fin a} (hσ : σ ν = ν) {v : Fin (a * m) → ZMod p} (hv : v ∈ blockSub ν) :
    permMat σ M *ᵥ v = permMat 1 M *ᵥ v := by
  funext i
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i' _ => ?_
  by_cases hb : blk i' = ν
  · simp only [permMat_apply, Equiv.Perm.one_apply, hb, hσ]
  · rw [hv i' hb, mul_zero, mul_zero]

/-- **The summand-stabilizer bound**: the image of the stabilizer of a block acting on it is
determined by `M`. -/
theorem blk_stab {G : Type*} {n N : ℕ} (hn : n = a * m) (hN : N = a)
    (R : Fin N → Submodule (ZMod p) (Fin n → ZMod p))
    (hR : ∀ ν : Fin N, R ν = spanVecs (decFp p) n ((summL a m).getD ν []))
    (B : G → Matrix (Fin n) (Fin n) (ZMod p)) (σ : G → Equiv.Perm (Fin a))
    (σ' : G → Equiv.Perm (Fin N)) (hσ : ∀ g, σ' g = Equiv.permCongrHom (finCongr hN.symm) (σ g))
    (Mf : G → Matrix (Fin m) (Fin m) (ZMod p))
    (hB : ∀ g i j, rv (B g) i j = rv (permMat (σ g) (Mf g)) i j) (ν : Fin N) :
    (Set.range fun h : {h : G // σ' h ν = ν} =>
        fun v : R ν => (B h.1).mulVec (v : Fin n → ZMod p)).ncard ≤ Nat.card (Set.range Mf) := by
  subst n N
  have hB' : ∀ g, B g = permMat (σ g) (Mf g) := fun g => eq_permMat_of_rv (hB g)
  refine GroupIso.W10DeepG2.ncard_range_le_of_factor Mf
    (fun M (v : R ν) => permMat 1 M *ᵥ (v : Fin (a * m) → ZMod p)) Subtype.val
    fun h => funext fun v => ?_
  have hv : (v : Fin (a * m) → ZMod p) ∈ blockSub ν := by
    have h1 : (v : Fin (a * m) → ZMod p) ∈ R ν := v.2
    have h2 := hR ν
    rw [spanVecs_summL] at h2
    exact h2 ▸ h1
  have hfix : σ h.1 ν = ν := by
    have := h.2
    rw [hσ] at this
    exact this
  rw [hB', permMat_block_fixed hfix hv]

end Blocks

/-! ### Section bounds -/

/-- **The section bounds of `MatrixGroup` give those of `Deg2`.** -/
theorem simpleSectionBound_of_sectionBound {B : Type} [Group B] {T : ℕ}
    (h : SectionBound B T) : SimpleSectionBound B T := by
  intro S _ hS hsimp _ hna
  obtain ⟨B₀, f, hf⟩ := hS
  have e := QuotientGroup.quotientKerEquivOfSurjective f hf
  have : IsSimpleGroup (B₀ ⧸ f.ker) := e.isSimpleGroup
  have hna' : GroupIso.MatrixGroup.IsNonalternating (B₀ ⧸ f.ker) := by
    intro n _
    exact ⟨fun e' => (hna n).false (e.symm.trans e')⟩
  rw [← Nat.card_congr e.toEquiv]
  exact h B₀ f.ker this hna'

/-! ### The catalogue conditions -/

/-- The multiplicity `m` is positive: `ε` maps onto `V_k ≠ 0`. -/
theorem m_pos_of_del {p d : ℕ} [Fact p.Prime] {o : AltRealOut}
    {P : Subgroup (GLin (ZMod p) (Vec p d))}
    {ε : GroupIso.MatrixGroup.Tens p o.1 o.2.1 →ₗ[ZMod p] Vec p d}
    {π : P →* Equiv.Perm (Fin o.1)} {μ : P →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod p)}
    (hD : DeletedPresentation ⊥ ⊤ P o.1 o.2.1 ε π μ) (hd : 0 < d) : 0 < o.2.1 := by
  by_contra h0
  have hm : o.2.1 = 0 := by omega
  obtain ⟨Y, -, hY⟩ := hD.onto (Pi.single ⟨0, hd⟩ 1) Submodule.mem_top
  have hY0 : Y = 0 := by
    funext ν κ
    exact absurd κ.2 (by omega)
  rw [hY0, map_zero, sub_zero, Submodule.mem_bot] at hY
  have := congrFun hY ⟨0, hd⟩
  simp at this

theorem permRep_congr {N a : ℕ} (hN : N = a) {l : List ℕ} {σ : Equiv.Perm (Fin a)}
    (h : PermRep a l σ) : PermRep N l (Equiv.permCongrHom (finCongr hN.symm) σ) := by
  subst hN
  refine ⟨h.1, fun i => ?_⟩
  rw [h.2 i]
  rfl

section Cat

variable {I : QTMTInst} {k : ℕ} {o : AltRealOut}
  {π : (matK I k).H →* Equiv.Perm (Fin o.1)}
  {μ : (matK I k).H →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod I.field.p)}

/-- **The catalogue conditions of the presentation of an alternating argument**
(`tensor:degree-two-exit`): the module `R = F_p^a ⊗ F_p^m` with its `a` summands permuted through
`π`, summand stabilizers acting through `μ` (`|μ(P)| ≤ p^{5 dim V_k} ≤ p^{β d}`), dimension
`a m ≤ 2 dim V_k ≤ κ d`, no semilinear lines, and the joint image satisfying the section bound
`T_cl = p^{C d}` (`AltDom.sectionBound_permProd`: `3^a ≤ T_cl` and `|μ(P)| ≤ T_cl`). -/
theorem catA_ok (hI : I.ValidFp 3) (hs : 3 ≤ I.dims.length) (hk : k < 3) (hdk : 0 < I.d k)
    (hr : RealOK I k o π μ) (hdim : 3 * (o.1 * o.2.1) ≤ 4 * I.d k)
    (hμc : Nat.card (MonoidHom.mrange μ) ≤ I.field.p ^ (5 * I.d k)) {κ β C : ℕ}
    (hκ : 2 ≤ κ) (hβ : 5 ≤ β) (hC : 5 ≤ C) :
    ∀ ρ', (altBase I k o).RepOK (decFp I.field.p) ρ' →
      CatalogueOK I.field.p I.m I.gens (altBase I k o).dims I.dims.length
        (catA o I.gens.length) ρ' κ β C := by
  intro ρ' hρ'
  obtain ⟨hp, hF, hV⟩ := hI
  have : Fact I.field.p.Prime := ⟨hp⟩
  have : Fact (matK I k).p.Prime := ⟨hp⟩
  have hks : k < I.dims.length := by omega
  have hwf : ∀ r ∈ I.reps, r.length = I.dims.length := fun r hr => (hV.reps_wf r hr).1
  obtain ⟨ρ₀, hρ₀⟩ := hV.rep
  have hrange := range_toGL_k hV hρ₀ hks
  set ψ := psiK ρ₀ k hrange with hψ
  have hρJ := repOK_repA (k := k) hρ₀ hV.reps_len hwf (rhoR_gen hr hρ₀ hks hrange hV.reps_len)
  obtain rfl := GroupIso.Deg2.W3Cl.repOK_unique hρ' hρJ
  have hm : 0 < o.2.1 := m_pos_of_del hr.del hdk
  have hN : (catA o I.gens.length).nSummands 0 = o.1 := nSummands_catA o _
  have hn : dimFn (altBase I k o).dims (I.dims.length + 0) = o.1 * o.2.1 := altBase_d_s
  have hrv : ∀ h i j, rv (repA (k := k) ρ₀ (rhoR π μ ρ₀ hrange) (I.dims.length + 0) h) i j =
      rv (permMat (π (ψ h)) (μ (ψ h))) i j := fun h i j =>
    rv_repA_s (I := I) (k := k) (o := o) ρ₀ (rhoR π μ ρ₀ hrange) h i j
  have hd : ((altBase I k o).dims.take I.dims.length).sum = I.dims.sum := by
    simp [altBase]
  have hdkd : I.d k ≤ I.dims.sum := GroupIso.W10DeepG2.d_le_sum hks
  have hp2 : 2 ≤ I.field.p := hp.two_le
  have ham : o.1 ≤ o.1 * o.2.1 := Nat.le_mul_of_pos_right _ hm
  have hμle : Nat.card (MonoidHom.mrange μ) ≤ I.field.p ^ (C * I.dims.sum) :=
    hμc.trans (Nat.pow_le_pow_right hp.pos (by nlinarith))
  -- the summand permutations
  let σ : (t : ℕ) → genGroup I.m I.gens →*
      Equiv.Perm (Fin ((catA o I.gens.length).nSummands t)) := fun t =>
    if h : (catA o I.gens.length).nSummands t = o.1 then
      (Equiv.permCongrHom (finCongr h.symm)).toMonoidHom.comp (π.comp ψ)
    else 1
  have hσ0 : ∀ h, σ 0 h = Equiv.permCongrHom (finCongr hN.symm) (π (ψ h)) := by
    intro h
    simp only [σ, hN, ↓reduceDIte]
    rfl
  unfold CatalogueOK
  intro d R
  have hR : ∀ ν : Fin ((catA o I.gens.length).nSummands 0),
      R 0 ν = spanVecs (decFp I.field.p) (dimFn (altBase I k o).dims (I.dims.length + 0))
        ((summL o.1 o.2.1).getD ν []) := fun ν => rfl
  have hdd : d = I.dims.sum := hd
  refine ⟨by simp [altBase, catA, CataloguePres.nL], rfl, ?_, ⟨σ, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro t ht
    obtain rfl : t = 0 := by simp [catA] at ht; omega
    exact blk_internal hn hN hm (R 0) hR
  · intro t ht g hg π' hπ'
    obtain rfl : t = 0 := by simp [catA] at ht; omega
    rw [hσ0]
    have hgψ := psiK_gen hρ₀ hks hrange hV.reps_len hg hπ'
    have hjg : g < (genMats I k).length := by simp [genMats, hV.reps_len, hg]
    rw [List.getD_eq_getElem _ _ hjg, ← hψ] at hgψ
    have e : π (ψ ⟨π', mem_genGroup_of_permRep (List.getElem_mem hg) hπ'⟩) =
        decPerm o.1 (o.2.2.2.2.1.getD g []) := by
      rw [hr.homπ g hjg _ hgψ, getD_map_decPerm]
    have hperms : ((catA o I.gens.length).perms.getD g []).getD 0 [] =
        GroupIso.W4AltDom.fixPerm o.1 (o.2.2.2.2.1.getD g []) := by
      simp only [catA]
      rw [getD_map_range _ hg]
      rfl
    rw [hperms]
    have := permRep_congr hN (permRep_fixPerm o.1 (o.2.2.2.2.1.getD g []))
    rw [← e] at this
    exact this
  · intro t ht h ν
    obtain rfl : t = 0 := by simp [catA] at ht; omega
    refine blk_map hn hN (R 0) hR (hσ0 h) (M' := μ (ψ h⁻¹)) ?_ (hrv h) ν
    have e1 : ψ h * ψ h⁻¹ = 1 :=
      (map_mul ψ h h⁻¹).symm.trans (by rw [mul_inv_cancel]; exact map_one ψ)
    exact ((map_mul μ _ _).symm.trans (congrArg μ e1)).trans (map_one μ)
  · intro t ht ν
    obtain rfl : t = 0 := by simp [catA] at ht; omega
    refine (blk_stab hn hN (R 0) hR (fun h => repA (k := k) ρ₀ (rhoR π μ ρ₀ hrange)
      (I.dims.length + 0) h) (fun h => π (ψ h)) (fun h => σ 0 h) hσ0 (fun h => μ (ψ h))
      hrv ν).trans ?_
    have hsub : Set.range (fun h => μ (ψ h)) ⊆ (MonoidHom.mrange μ : Set _) := by
      rintro _ ⟨h, rfl⟩; exact ⟨ψ h, rfl⟩
    refine (Nat.card_mono (Set.toFinite _) hsub).trans (hμc.trans ?_)
    rw [hdd]
    exact Nat.pow_le_pow_right hp.pos (by nlinarith)
  · intro ℓ hℓ
    simp [catA, CataloguePres.nL] at hℓ
  · rw [hdd]
    simp only [altBase, List.drop_left', List.sum_cons, List.sum_nil, add_zero]
    nlinarith
  · -- alternating-dominance
    set α' := (π.comp ψ).prod (μ.comp ψ).toHomUnits with hα'
    have h3 : 3 ^ o.1 ≤ I.field.p ^ (C * d) := by
      rw [hdd]
      exact GroupIso.MatrixGroup.W3AltDom.three_pow_le hp2 (by nlinarith)
    have hμψ : Nat.card (MonoidHom.mrange (μ.comp ψ)) ≤ I.field.p ^ (C * d) := by
      have hle : MonoidHom.mrange (μ.comp ψ) ≤ MonoidHom.mrange μ := by
        rintro _ ⟨x, rfl⟩; exact ⟨ψ x, rfl⟩
      rw [hdd]
      exact (Nat.card_le_card_of_injective (Submonoid.inclusion hle)
        (Submonoid.inclusion_injective hle)).trans hμle
    have hsb := GroupIso.MatrixGroup.W3AltDom.sectionBound_permProd (π.comp ψ) (μ.comp ψ) h3 hμψ
    refine GroupIso.Deg2.Alg3.simpleSectionBound_of_ker_le α' _ ?_
      (simpleSectionBound_of_sectionBound hsb)
    intro x hx
    rw [MonoidHom.mem_ker, hα', MonoidHom.prod_apply, Prod.mk_eq_one] at hx
    obtain ⟨hx1, hx2⟩ := hx
    have hx2' : μ (ψ x) = 1 := by
      have := congrArg Units.val hx2
      simpa using this
    have hρR : rhoR π μ ρ₀ hrange x = 1 := by
      rw [rhoR_apply]
      have hx1' : π (ψ x) = 1 := hx1
      rw [hx1', hx2', permMat_one]
    refine MonoidHom.mem_ker.2 ?_
    ext1
    funext i
    have hi : (i : ℕ) = 0 := by have := i.2; simp [catA, CataloguePres.nL] at this; omega
    have key : ∀ j, j = I.dims.length →
        repA (k := k) ρ₀ (rhoR π μ ρ₀ hrange) j x = 1 := by
      rintro j rfl
      simp only [repA, ↓reduceDIte, GroupIso.W10DeepG2.castHom]
      erw [MonoidHom.comp_apply, hρR]
      exact map_one _
    exact key _ (by omega)

end Cat

end GroupIso.W11DeepG2
