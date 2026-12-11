import GroupIso.ThreeTensor.Alg4.LowDecode

/-!
# The construction of `cubic:low-presentation` is correct

`tensor:cubic-targets-semisimple-comparison`. For a valid `HeadInst` `y` and an `Ĥ`-invariant `N₂` with `P ≤ N₂ ≤ N`
such that `M₂ = N₂/P` is of degree at most two (`Alg3.LowOK`), the output of `lowPres` is a
quadratic presentation (`Alg3.PresOK`, `lowPres_spec`):

* `W' = r s` copies of `W₂` (`shape_lowPres`), of degree at most two on the natural modules;
* `N' = ι(A^r)` (`spanVecs_lowN`) and `P' = ι(A^r ∩ ψ⁻¹(P))` (`spanVecs_lowP`), invariant since
  `A` is stable under left multiplication by `phi g` and `ψ(phi g β) = L_g ψ(β)`;
* `Θ v = ι(σ v)` for the section `σ v = ((x_j · v) 1)_j`, with `ψ(σ v) = v` on `N₂`;
* the key step (`cubic:low-presentation`): if `β ∈ A^r` and `ι β = 0`, then every `W₂`-block of `β`
  vanishes, so each `β_j = Σ_g c_g phi g` with `Σ_g c_g ρ_{W₂}(g) = 0`; every component of the
  degree-≤2 module `W₂'` of `LowOK` lies in `W₂` up to twists, so `Σ_g c_g` annihilates `W₂'`
  and hence `N₂/P`, and `ψ(β) ∈ P` (`psiL_mem_of_iotaL_eq_zero`).

`lowAlg_spec`: the same for `lowAlg`, which reads `dim W₂ = w2Dim` and `D = |x|`.
-/

namespace GroupIso.ThreeTensor.Alg4

open Turing.MultiTapeTM GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.ThreeTensor.Alg2 GroupIso.ThreeTensor.Alg3 Matrix

/-! ### Generalities -/

section Gen

theorem degree_le_of_forall {Z : TensorShape} {k : ℕ} (h : ∀ c ∈ Z, c.length ≤ k) :
    Z.degree ≤ k := by
  induction Z with
  | nil => exact Nat.zero_le _
  | cons c Z ih =>
    simp only [TensorShape.degree, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h c (List.mem_cons_self ..)) (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

theorem shapeOfT_shapeW (n c : ℕ) :
    shapeOfT (shapeW n c) = (List.replicate c (shOfT (w2T n))).flatten := by
  simp only [shapeOfT, shapeW, shOfT, List.flatMap_def, List.map_flatten, List.map_map]
  congr 1
  refine List.eq_replicate_iff.2 ⟨by simp, fun b hb => ?_⟩
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
  rfl

theorem mem_shapeOfT_shapeW {n c : ℕ} {comp : Component} (h : comp ∈ shapeOfT (shapeW n c)) :
    comp ∈ shOfT (w2T n) := by
  rw [shapeOfT_shapeW] at h
  obtain ⟨l, hl, hc⟩ := List.mem_flatten.1 h
  rw [List.eq_of_mem_replicate hl] at hc
  exact hc

variable {p : ℕ} [Fact p.Prime]

theorem dotP_lt (n : ℕ) (r v : FVec) : dotP p n r v < p := by
  unfold dotP
  have : ∀ (L : List ℕ) (a : ℕ), a < p → L.foldl (dotStep p r v) a < p := by
    intro L
    induction L with
    | nil => intro a ha; exact ha
    | cons l L ih => intro a _; exact ih _ (md_lt _)
  exact this _ _ (Fact.out : p.Prime).pos

theorem wellFormed_rmvP (R C : ℕ) (A : FMat) (v : FVec) : WellFormedVec p 1 R (rmvP p R C A v) := by
  refine ⟨by simp [rmvP], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  exact dotP_lt _ _ _

theorem wellFormed_thetaM (s r D : ℕ) (L : FMat) : WellFormedMat p 1 (r * s * s) D (thetaM p s r D L) := by
  refine ⟨by simp [thetaM], fun row hrow => ?_⟩
  obtain ⟨idx, -, rfl⟩ := List.mem_map.1 hrow
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨m, -, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha, thetaE]
  split_ifs
  · exact md_lt _
  · exact (Fact.out : p.Prime).pos

end Gen

/-! ### Group-algebra sums of block matrices -/

section GSum

variable {K : Type*} [CommRing K] {G : Type*} (c : G →₀ K) {s D : ℕ}

theorem topM_gsum (X : G → Matrix (Fin (s + D)) (Fin (s + D)) K) :
    topM (gsum c X) = gsum c fun g => topM (X g) := by
  ext l i
  simp [topM, gsum, Finsupp.sum, Matrix.sum_apply]

theorem botM_gsum (X : G → Matrix (Fin (s + D)) (Fin (s + D)) K) :
    botM (gsum c X) = gsum c fun g => botM (X g) := by
  ext l i
  simp [botM, gsum, Finsupp.sum, Matrix.sum_apply]

theorem gsum_mulVec {n : ℕ} (X : G → Matrix (Fin n) (Fin n) K) (v : Fin n → K) :
    gsum c X *ᵥ v = c.sum fun g a => a • (X g *ᵥ v) := by
  simp only [gsum, Finsupp.sum, Matrix.sum_mulVec, Matrix.smul_mulVec]

end GSum

/-! ### The presentation -/

section Spec

variable {y : HeadInst} (hy : y.Valid) {N₂ : List FVec}

/-- The computed basis of the algebra on `W₂ ⊕ Z`. -/
abbrev lowAB (y : HeadInst) : List FMat :=
  envBasis y.p (sW y + y.base.D) (lowGens y (sW y) y.base.D)

/-- The computed basis of `N₂`. -/
abbrev lowU (y : HeadInst) (N₂ : List FVec) : List FVec := FpLA.spanBasis y.p y.base.D N₂

/-- The dimension of `W'`. -/
abbrev lowN (y : HeadInst) (N₂ : List FVec) : ℕ :=
  shapeDim y.nd (shapeOfT (lowPres y N₂ (sW y) y.base.D).1)

theorem shape_lowPres (y : HeadInst) (N₂ : List FVec) :
    shapeOfT (lowPres y N₂ (sW y) y.base.D).1 =
      (List.replicate ((lowU y N₂).length * sW y) (W2 y)).flatten :=
  shapeOfT_shapeW _ _

theorem lowN_eq (y : HeadInst) (N₂ : List FVec) :
    lowN y N₂ = (lowU y N₂).length * sW y * sW y := by
  rw [lowN, shape_lowPres, shapeDim_rep]

/-- `ι` into `W'`. -/
noncomputable abbrev lowι (y : HeadInst) (N₂ : List FVec) :
    (Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p))
      →ₗ[ZMod y.p] (Fin (lowN y N₂) → ZMod y.p) :=
  iotaL (sW y) y.base.D (lowU y N₂).length (lowN y N₂)

/-- `ψ`, for the computed basis of `N₂`. -/
noncomputable abbrev lowψ (y : HeadInst) (N₂ : List FVec) :
    (Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p))
      →ₗ[ZMod y.p] (Fin y.base.D → ZMod y.p) :=
  psiL fun j : Fin (lowU y N₂).length => uN (p := y.p) y.base.D (lowU y N₂) j

/-- `A^r`. -/
abbrev lowAr (y : HeadInst) (N₂ : List FVec) :
    Submodule (ZMod y.p)
      (Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)) :=
  Submodule.pi Set.univ fun _ => algSp y

/-- `A^r ∩ ψ⁻¹(P)`. -/
noncomputable abbrev lowS (y : HeadInst) (N₂ : List FVec) :
    Submodule (ZMod y.p)
      (Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)) :=
  lowAr y N₂ ⊓ (y.base.Psp (decFp y.p)).comap (lowψ y N₂)

/-- The section `σ v = ((x_j · v) 1)_j`. -/
noncomputable abbrev lowσ (y : HeadInst) (N₂ : List FVec) (v : Fin y.base.D → ZMod y.p) :
    Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p) :=
  fun j => (xN (p := y.p) y.base.D (lamM y.p y.base.D (lowU y N₂)) j ⬝ᵥ v) • 1

include hy in
/-- **`N' = ι(A^r)`.** -/
theorem spanVecs_lowN :
    spanVecs (decFp y.p) (lowN y N₂) (lowPres y N₂ (sW y) y.base.D).2.1 =
      (lowAr y N₂).map (lowι y N₂) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  exact spanVecs_nVecs (lowN y N₂)

include hy in
/-- **`P' = ι(A^r ∩ ψ⁻¹(P))`.** -/
theorem spanVecs_lowP :
    spanVecs (decFp y.p) (lowN y N₂) (lowPres y N₂ (sW y) y.base.D).2.2.1 =
      (lowS y N₂).map (lowι y N₂) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  show spanVecs (decFp y.p) (lowN y N₂) ((kerS y.p y.base.D y.base.P
    (cvecs y.p (sW y) y.base.D (lowAB y) (lowU y N₂))).map _) = _
  rw [spanVecs_map_rmvP (D := y.base.D), Submodule.map_comp]
  congr 1
  have hK : spanVecs (decFp y.p) ((lowU y N₂).length * (lowAB y).length)
      (kerS y.p y.base.D y.base.P (cvecs y.p (sW y) y.base.D (lowAB y) (lowU y N₂))) =
      (lowS y N₂).comap (coefL (sW y) y.base.D (lowU y N₂).length (lowAB y)) := by
    ext γ
    rw [mem_spanVecs_kerS, Submodule.mem_comap, Submodule.mem_inf, Submodule.mem_comap]
    have hγ : coefL (sW y) y.base.D (lowU y N₂).length (lowAB y) γ ∈ lowAr y N₂ := by
      rw [lowAr, algSp, ← range_coefL]
      exact ⟨γ, rfl⟩
    exact ⟨fun h => ⟨hγ, h⟩, fun h => h.2⟩
  rw [hK, Submodule.map_comap_eq, range_coefL]
  exact inf_eq_right.2 inf_le_left

include hy in
/-- **`Θ v = ι(σ v)`.** -/
theorem theta_lowPres (v : Fin y.base.D → ZMod y.p) :
    decMat (decFp y.p) (lowN y N₂) y.base.D (lowPres y N₂ (sW y) y.base.D).2.2.2 *ᵥ v =
      lowι y N₂ (lowσ y N₂ v) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  exact mulVec_thetaM (lowN y N₂) _ v

include hy in
theorem lowσ_mem (v : Fin y.base.D → ZMod y.p) : lowσ y N₂ v ∈ lowAr y N₂ :=
  fun _ _ => Submodule.smul_mem _ _ (one_mem_algSp hy)

include hy in
theorem uN_mem (j : ℕ) :
    uN (p := y.p) y.base.D (lowU y N₂) j ∈ Alg.NUsp y.base N₂ := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  by_cases hj : j < (lowU y N₂).length
  · rw [Alg.NUsp, ← FpLA.spanBasis_span]
    refine Submodule.subset_span ⟨_, List.getElem_mem hj, ?_⟩
    rw [uN, List.getD_eq_getElem _ _ hj]
  · rw [uN, List.getD_eq_default _ _ (by omega), decVec_nil]
    exact zero_mem _

include hy in
/-- **`ψ(σ v) = v` on `N₂`.** -/
theorem lowψ_lowσ {v : Fin y.base.D → ZMod y.p} (hv : v ∈ Alg.NUsp y.base N₂) :
    lowψ y N₂ (lowσ y N₂ v) = v := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  simp only [lowψ]
  rw [psiL_smul_one]
  refine sum_lamM_smul (lowU y N₂) (FpLA.spanBasis_linearIndependent _ _) ?_
  rw [FpLA.spanBasis_span]
  exact hv

variable {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
  {ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)}

/-- **The matrix of `W'` intertwines `ι`.** -/
theorem shapeMat_lowι (g : y.base.H)
    (β : Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)) :
    shapeMat y.p y.nd (fun k => ρN k g) (shapeOfT (lowPres y N₂ (sW y) y.base.D).1) *ᵥ
        lowι y N₂ β = lowι y N₂ (fun j => phi hy ρ ρN g * β j) :=
  iotaL_blockSum_mul (W2 y) (shape_lowPres y N₂) (y.base.L ρ g) β

theorem lowψ_phi (g : y.base.H)
    (β : Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)) :
    lowψ y N₂ (fun j => phi hy ρ ρN g * β j) = y.base.L ρ g *ᵥ lowψ y N₂ β :=
  psiL_blockSum_mul _ _ _ β

variable (hρ : y.base.RepOK (decFp y.p) ρ) (hρN : y.NatRepOK ρN)

include hρ hρN in
theorem phi_mem_lowAr (g : y.base.H)
    {β : Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)}
    (hβ : β ∈ lowAr y N₂) : (fun j => phi hy ρ ρN g * β j) ∈ lowAr y N₂ :=
  fun j _ => phi_mul_mem_algSp hy hρ hρN g (hβ j (Set.mem_univ _))

include hρ hρN in
theorem phi_mem_lowS (g : y.base.H)
    {β : Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)}
    (hβ : β ∈ lowS y N₂) : (fun j => phi hy ρ ρN g * β j) ∈ lowS y N₂ := by
  refine Submodule.mem_inf.2 ⟨phi_mem_lowAr hy hρ hρN g hβ.1, ?_⟩
  rw [Submodule.mem_comap, lowψ_phi]
  exact Psp_mulVec_mem hy.base hρ g hβ.2

include hy hρ hρN in
/-- **The key step** (`cubic:low-presentation`): if `β ∈ A^r` and `ι β = 0`, then `ψ(β) ∈ P`. -/
theorem psiL_mem_of_iotaL_eq_zero (hlow : LowOK y N₂)
    {β : Fin (lowU y N₂).length → Matrix (Fin (sW y + y.base.D)) (Fin (sW y + y.base.D)) (ZMod y.p)}
    (hβ : β ∈ lowAr y N₂) (h0 : lowι y N₂ β = 0) :
    lowψ y N₂ β ∈ y.base.Psp (decFp y.p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  obtain ⟨sh₂, hdeg, hidx, hann⟩ := hlow
  rw [lowψ, psiL_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  have htop := topM_eq_zero_of_iotaL (lowN_eq y N₂) h0 j
  obtain ⟨c, hc⟩ := exists_gsum_of_mem_algSp hy hρ hρN (hβ j (Set.mem_univ _))
  rw [hc, topM_gsum] at htop
  simp only [phi_apply, topM_blockSum] at htop
  have h2 : gsum c (fun g => shapeMat y.p y.nd (fun k => ρN k g) sh₂) = 0 :=
    gsum_shapeMat_of_untw c y.nd (fun g k => ρN k g)
      (fun comp hcomp => untw_mem_w2 ((TensorShape.length_le_degree hcomp).trans hdeg)
        (hidx comp hcomp)) htop
  have h3 := hann ρ hρ ρN hρN c h2 _ (uN_mem hy j)
  rw [hc, botM_gsum, gsum_mulVec]
  simp only [phi_apply, botM_blockSum]
  exact h3

end Spec

section Main

variable {y : HeadInst} (hy : y.Valid) {N₂ : List FVec} (hpre : Alg.FibPre y.base N₂)
  (hlow : LowOK y N₂)

include hy hpre hlow in
/-- **The presentation computed by `lowPres` is correct** (`cubic:low-presentation`,
`tensor:cubic-targets-semisimple-comparison`). -/
theorem lowPres_spec : PresOK y N₂ (lowPres y N₂ (sW y) y.base.D) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  obtain ⟨ρ₀, hρ₀⟩ := hy.base.2.2.rep
  obtain ⟨ρN₀, hρN₀⟩ := hy.natRep
  have hN := lowN_eq y N₂
  refine
    { degree := ?_
      factors := ?_
      vecs_wf := ?_
      theta_wf := ?_
      P_le := ?_
      maps := ?_
      ker := ?_
      equivariant := ?_
      invariant := ?_ }
  · exact degree_le_of_forall fun c hc => degree_shOfT_w2 _ c (mem_shapeOfT_shapeW hc)
  · exact fun c hc => idx_shOfT_w2 _ c (mem_shapeOfT_shapeW hc)
  · intro v hv
    rw [List.mem_append] at hv
    change WellFormedVec y.p 1 (lowN y N₂) v
    rw [hN]
    rcases hv with hv | hv
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hv
      exact wellFormed_rmvP _ _ _ _
    · obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hv
      exact wellFormed_rmvP _ _ _ _
  · change WellFormedMat y.p 1 (lowN y N₂) y.base.D _
    rw [hN]
    exact wellFormed_thetaM _ _ _ _
  · change spanVecs (decFp y.p) (lowN y N₂) _ ≤ spanVecs (decFp y.p) (lowN y N₂) _
    rw [spanVecs_lowN hy, spanVecs_lowP hy]
    exact Submodule.map_mono inf_le_left
  · intro v _
    change decMat (decFp y.p) (lowN y N₂) y.base.D _ *ᵥ v ∈ spanVecs (decFp y.p) (lowN y N₂) _
    rw [theta_lowPres hy, spanVecs_lowN hy]
    exact Submodule.mem_map_of_mem (lowσ_mem hy v)
  · intro v hv
    change decMat (decFp y.p) (lowN y N₂) y.base.D _ *ᵥ v ∈ spanVecs (decFp y.p) (lowN y N₂) _ ↔ _
    rw [theta_lowPres hy, spanVecs_lowP hy]
    constructor
    · rintro ⟨β, hβ, heq⟩
      have hδ : lowσ y N₂ v - β ∈ lowAr y N₂ := sub_mem (lowσ_mem hy v) hβ.1
      have h0 : lowι y N₂ (lowσ y N₂ v - β) = 0 := by rw [map_sub, heq, sub_self]
      have h1 := psiL_mem_of_iotaL_eq_zero hy hρ₀ hρN₀ hlow hδ h0
      rw [map_sub, lowψ_lowσ hy hv] at h1
      have h2 : lowψ y N₂ β ∈ y.base.Psp (decFp y.p) := hβ.2
      have := add_mem h1 h2
      rwa [sub_add_cancel] at this
    · intro hvP
      refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨lowσ_mem hy v, ?_⟩)
      rw [Submodule.mem_comap, lowψ_lowσ hy hv]
      exact hvP
  · intro ρ hρ ρN hρN g v hv
    change decMat (decFp y.p) (lowN y N₂) y.base.D _ *ᵥ _ - shapeMat y.p y.nd (fun k => ρN k g)
      (shapeOfT (lowPres y N₂ (sW y) y.base.D).1) *ᵥ
        (decMat (decFp y.p) (lowN y N₂) y.base.D _ *ᵥ v) ∈ spanVecs (decFp y.p) (lowN y N₂) _
    rw [theta_lowPres hy, theta_lowPres hy, shapeMat_lowι hy, ← map_sub, spanVecs_lowP hy]
    refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨sub_mem (lowσ_mem hy _)
      (phi_mem_lowAr hy hρ hρN g (lowσ_mem hy v)), ?_⟩)
    have hLv : y.base.L ρ g *ᵥ v ∈ Alg.NUsp y.base N₂ := hpre.invariant ρ hρ g ⟨v, hv, rfl⟩
    rw [Submodule.mem_comap, map_sub, lowψ_phi, lowψ_lowσ hy hLv, lowψ_lowσ hy hv, sub_self]
    exact zero_mem _
  · intro ρN hρN g
    constructor
    · change (spanVecs (decFp y.p) (lowN y N₂) _).map _ ≤ spanVecs (decFp y.p) (lowN y N₂) _
      rw [spanVecs_lowN hy]
      rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      rw [Matrix.toLin'_apply, shapeMat_lowι hy (ρ := ρ₀)]
      exact Submodule.mem_map_of_mem (phi_mem_lowAr hy hρ₀ hρN g hβ)
    · change (spanVecs (decFp y.p) (lowN y N₂) _).map _ ≤ spanVecs (decFp y.p) (lowN y N₂) _
      rw [spanVecs_lowP hy]
      rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
      rw [Matrix.toLin'_apply, shapeMat_lowι hy (ρ := ρ₀)]
      exact Submodule.mem_map_of_mem (phi_mem_lowS hy hρ₀ hρN g hβ)

include hy hpre hlow in
/-- **The construction `lowAlg` is correct.** -/
theorem lowAlg_spec : PresOK y N₂ (lowAlg (y, N₂)) := by
  have h := lowPres_spec hy hpre hlow
  rwa [sW_eq, ← aparOf_D hy.base] at h

end Main

end GroupIso.ThreeTensor.Alg4
