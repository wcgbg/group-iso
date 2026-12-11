import GroupIso.MatrixGroup.LC.FacCentPair

/-!
# `app:matrix-links`: the local component in block coordinates

For a block `j` of a valid instance, with the basis `cBas` and the block homomorphism
`ψ = LC.stabHom : Stab_j → GL(F_p^n)`:

* `localS_eq_sup`: `Ŝ_j = ⟨sg⟩·Ker_j` for the listed lifts `sg = sgOf loc j` (none for a bounded
  block);
* `S̄ = matGroup p n ys`, the group of the block matrices `ys` of `sg`, is the image of `Ŝ_j`
  (`mem_sbar_of_localS`, `exists_localS_of_mem_sbar`);
* `sbar_semisimple`, `sbar_homogeneous`: `S̄ ⊴ P_j` with `P_j` linearly primitive, so `F_p^n` is
  semisimple and homogeneous under `S̄` (`app_matrix_homogeneous`);
* `cen_iff_comm`: an element `k` of `Ŝ_j` is central modulo `Ker_j` in `Ŝ_j` iff `ψ k` centralises
  `S̄`.
-/

namespace GroupIso.MatrixGroup.LCLinks

open Matrix GroupIso.GroupIsoSec.ModAlg

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- `Ŝ_j = ⟨sg⟩·Ker_j`. -/
theorem localS_eq_sup (loc : List LocalOut) (j : ℕ) :
    localS H o loc j = matGroup p d (sgOf loc j) ⊔
      blockKer H (FlagOut.L p d o j) (FlagOut.U p d o j) := by
  unfold localS sgOf
  cases loc.getD j none with
  | none =>
    simp only [Option.getD_none]
    rw [show matGroup p d [] = ⊥ by
      rw [matGroup, eq_bot_iff, Subgroup.closure_le]
      rintro _ ⟨M, hM, -⟩
      simp at hM, bot_sup_eq]
  | some sw => rfl

/-- The listed lifts of `Ŝ_j` lie in `H` and in the block stabiliser. -/
theorem sgOf_lifts (hS : FlagOut.Spec p d o H) {c₀ : ℕ} {loc : List LocalOut} {j : ℕ}
    (hj : j < FlagOut.t o) (hloc : LocalSpec H o c₀ j (loc.getD j none)) :
    ∃ sgG : List (GLin (ZMod p) (Vec p d)), List.Forall₂ (IsLift p d) (sgOf loc j) sgG ∧
      ∀ s ∈ sgG, s ∈ localS H o loc j ∧ s ∈ stabSub H (FlagOut.U p d o j) := by
  have hLK := localS_blockKer H o hS c₀ loc j hj hloc
  have hlifts : LiftsOK p d H (sgOf loc j) := by
    unfold sgOf
    revert hloc
    cases loc.getD j none with
    | none => intro _ M hM; simp at hM
    | some sw => intro hloc; exact hloc.2.1
  obtain ⟨sgG, hsg, -⟩ := exists_forall₂_lifts hlifts
  refine ⟨sgG, hsg, fun s hs => ?_⟩
  obtain ⟨M, hM, hMs⟩ := forall₂_mem_right hsg hs
  have hsl : s ∈ localS H o loc j := by
    rw [localS_eq_sup]
    exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨M, hM, hMs.symm⟩)
  exact ⟨hsl, hLK.2.1 hsl⟩

section Block

variable (hS : FlagOut.Spec p d o H) {c₀ : ℕ} {loc : List LocalOut} {j : ℕ}
  (hj : j < FlagOut.t o) (hloc : LocalSpec H o c₀ j (loc.getD j none))

/-- The block homomorphism of block `j`, in the basis `cBas`. -/
noncomputable abbrev psiOf : stabSub H (FlagOut.U p d o j) →*
    GLin (ZMod p) (Vec p (cBas p d o j).length) :=
  LC.stabHom (cBas_basOK hS hj) (fun h hh => flag_L_map H o hS j hj h hh)

/-- The block matrices of the listed lifts of `Ŝ_j`. -/
abbrev ysL (p d : ℕ) (o : FlagOut) (loc : List LocalOut) (j : ℕ) : List FMat :=
  (sgOf loc j).map (cBlk p d o j)

include hloc in
/-- Every block matrix of a listed lift is the matrix of its image. -/
theorem ysL_lifts : ∀ y ∈ ysL p d o loc j, ∃ s : stabSub H (FlagOut.U p d o j),
    (s : GLin (ZMod p) (Vec p d)) ∈ localS H o loc j ∧
      IsLift p (cBas p d o j).length y (psiOf hS hj s) := by
  obtain ⟨sgG, hsg, hsgS⟩ := sgOf_lifts hS hj hloc
  intro y hy
  obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hy
  obtain ⟨s, hs, hMs⟩ := forall₂_mem_left hsg hM
  exact ⟨⟨s, (hsgS s hs).2⟩, (hsgS s hs).1, cBlk_isLift hS hj (hsgS s hs).2 hMs⟩

/-- The group of the block matrices of the listed lifts. -/
abbrev sbar (p d : ℕ) (o : FlagOut) (loc : List LocalOut) (j : ℕ) :
    Subgroup (GLin (ZMod p) (Vec p (cBas p d o j).length)) :=
  matGroup p (cBas p d o j).length (ysL p d o loc j)

include hloc in
/-- **The image of `Ŝ_j` lies in `S̄`.** -/
theorem mem_sbar_of_localS {l : GLin (ZMod p) (Vec p d)} (hl : l ∈ localS H o loc j)
    (hlS : l ∈ stabSub H (FlagOut.U p d o j)) : psiOf hS hj ⟨l, hlS⟩ ∈ sbar p d o loc j := by
  obtain ⟨sgG, hsg, hsgS⟩ := sgOf_lifts hS hj hloc
  have hLK := localS_blockKer H o hS c₀ loc j hj hloc
  set St := stabSub H (FlagOut.U p d o j)
  -- the preimage of `S̄` in the stabiliser, as a subgroup of the ambient group
  let T : Subgroup (GLin (ZMod p) (Vec p d)) := ((sbar p d o loc j).comap (psiOf hS hj)).map St.subtype
  have hT : ∀ x, x ∈ T ↔ ∃ hx : x ∈ St, psiOf hS hj ⟨x, hx⟩ ∈ sbar p d o loc j := by
    intro x
    constructor
    · rintro ⟨⟨y, hy⟩, hyS, rfl⟩
      exact ⟨hy, hyS⟩
    · rintro ⟨hx, hxS⟩
      exact ⟨⟨x, hx⟩, hxS, rfl⟩
  have hle : localS H o loc j ≤ T := by
    rw [localS_eq_sup]
    refine sup_le ?_ ?_
    · rw [matGroup, Subgroup.closure_le]
      rintro s ⟨M, hM, hMs⟩
      obtain ⟨s', hs', hMs'⟩ := forall₂_mem_left hsg hM
      have hss' : s = s' := isLift_unique hMs.symm hMs'
      subst hss'
      refine (hT s).2 ⟨(hsgS s hs').2, Subgroup.subset_closure ⟨cBlk p d o j M,
        List.mem_map.2 ⟨M, hM, rfl⟩, ?_⟩⟩
      exact (cBlk_isLift hS hj (hsgS s hs').2 hMs.symm).symm
    · intro k hk
      have hkS : k ∈ St := ⟨hk.1, hk.2.1⟩
      refine (hT k).2 ⟨hkS, ?_⟩
      have : (⟨k, hkS⟩ : St) ∈ (psiOf hS hj).ker := by
        rw [LC.stabHom_ker, Subgroup.mem_subgroupOf]
        exact hk
      rw [MonoidHom.mem_ker.1 this]
      exact Subgroup.one_mem _
  obtain ⟨hx, hxS⟩ := (hT l).1 (hle hl)
  exact hxS

include hloc in
/-- **`S̄` lies in the image of `Ŝ_j`.** -/
theorem exists_localS_of_mem_sbar {x : GLin (ZMod p) (Vec p (cBas p d o j).length)}
    (hx : x ∈ sbar p d o loc j) :
    ∃ l : stabSub H (FlagOut.U p d o j), (l : GLin (ZMod p) (Vec p d)) ∈ localS H o loc j ∧
      psiOf hS hj l = x := by
  set St := stabSub H (FlagOut.U p d o j)
  let T : Subgroup (GLin (ZMod p) (Vec p (cBas p d o j).length)) :=
    ((localS H o loc j).subgroupOf St).map (psiOf hS hj)
  have hle : sbar p d o loc j ≤ T := by
    rw [sbar, matGroup, Subgroup.closure_le]
    rintro s ⟨y, hy, hys⟩
    obtain ⟨s', hs'l, hs'⟩ := ysL_lifts hS hj hloc y hy
    exact ⟨s', Subgroup.mem_subgroupOf.2 hs'l, isLift_unique hs' hys.symm⟩
  obtain ⟨l, hl, rfl⟩ := hle hx
  exact ⟨l, Subgroup.mem_subgroupOf.1 hl, rfl⟩

include hloc in
/-- `S̄` is normal in the block group `P_j`. -/
theorem sbar_normal :
    ((sbar p d o loc j).subgroupOf (psiOf hS hj).range).Normal := by
  have hLK := localS_blockKer H o hS c₀ loc j hj hloc
  -- `Ŝ_j` is normal in the stabiliser
  have hn : ∀ g ∈ stabSub H (FlagOut.U p d o j), ∀ l ∈ localS H o loc j,
      g * l * g⁻¹ ∈ localS H o loc j := by
    intro g hg l hl
    have hbot : matGroup p d ([] : List FMat) = ⊥ := by
      rw [matGroup, eq_bot_iff, Subgroup.closure_le]
      rintro _ ⟨M, hM, -⟩
      simp at hM
    rw [localS_eq_sup] at hl ⊢
    cases hcase : loc.getD j none with
    | none =>
      have hsg : sgOf loc j = [] := by unfold sgOf; rw [hcase]; rfl
      rw [hsg, hbot, bot_sup_eq] at hl ⊢
      exact blockKer_conj H o hS j hj hg hl
    | some sw =>
      rw [hcase] at hloc
      obtain ⟨-, -, hSSt, hSn, -⟩ := hloc
      have hsg : sgOf loc j = sw.1 := by unfold sgOf; rw [hcase]; rfl
      rw [hsg] at hl ⊢
      have := hSn.conj_mem ⟨l, hSSt hl⟩ (Subgroup.mem_subgroupOf.2 hl) ⟨g, hg⟩
      exact Subgroup.mem_subgroupOf.1 this
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hx ⊢
  obtain ⟨l, hl, hlx⟩ := exists_localS_of_mem_sbar hS hj hloc hx
  obtain ⟨h, hh⟩ := g.2
  have hcl : ((h * l * h⁻¹ : stabSub H (FlagOut.U p d o j)) : GLin (ZMod p) (Vec p d)) ∈
      localS H o loc j := by
    simpa using hn h h.2 l hl
  have := mem_sbar_of_localS hS hj hloc hcl (h * l * h⁻¹).2
  rw [Subtype.coe_eta, map_mul, map_mul, map_inv, hh, hlx] at this
  exact this

include hloc in
theorem sbar_le_range : sbar p d o loc j ≤ (psiOf hS hj).range := by
  intro x hx
  obtain ⟨l, -, rfl⟩ := exists_localS_of_mem_sbar hS hj hloc hx
  exact ⟨l, rfl⟩

theorem range_primitive : IsLinearlyPrimitiveRel (psiOf hS hj).range ⊥ ⊤ := by
  obtain ⟨hi, ha⟩ := blockIdx_getD o j hj
  exact LC.blockHom_primitive _ _ _ _ (hS.primitive _ hi _ ha)

instance finite_glin (n : ℕ) : Finite (GLin (ZMod p) (Vec p n)) := by
  have : Finite (Module.End (ZMod p) (Vec p n)) := Module.finite_of_finite (ZMod p)
  exact Finite.of_injective _ Units.val_injective

include hS hj hloc in
/-- **`F_p^n` is semisimple under `S̄`** (`app:matrix-homogeneous`). -/
theorem sbar_semisimple : IsSemisimpleRestr (sbar p d o loc j) :=
  app_matrix_homogeneous_semisimple _ (range_primitive hS hj) _ (sbar_le_range hS hj hloc)
    (sbar_normal hS hj hloc)

include hS hj hloc in
/-- **`F_p^n` is homogeneous under `S̄`** (`app:matrix-homogeneous`). -/
theorem sbar_homogeneous : IsHomogeneousRestr (sbar p d o loc j) :=
  app_matrix_homogeneous_homogeneous _ (range_primitive hS hj) _ (sbar_le_range hS hj hloc)
    (sbar_normal hS hj hloc)

include hloc in
/-- **Centrality in block coordinates**: an element `k` of the stabiliser is central modulo the
block kernel in `Ŝ_j` iff `ψ k` centralises `S̄`. -/
theorem cen_iff_comm (k : stabSub H (FlagOut.U p d o j)) :
    CentralMod (localS H o loc j) (blockKer H (FlagOut.L p d o j) (FlagOut.U p d o j))
      (k : GLin (ZMod p) (Vec p d)) ↔
      ∀ s ∈ sbar p d o loc j, psiOf hS hj k * s = s * psiOf hS hj k := by
  have hLK := localS_blockKer H o hS c₀ loc j hj hloc
  have hker : ∀ x : stabSub H (FlagOut.U p d o j), psiOf hS hj x = 1 ↔
      (x : GLin (ZMod p) (Vec p d)) ∈ blockKer H (FlagOut.L p d o j) (FlagOut.U p d o j) := by
    intro x
    rw [← MonoidHom.mem_ker, LC.stabHom_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hc s hs
    obtain ⟨l, hl, rfl⟩ := exists_localS_of_mem_sbar hS hj hloc hs
    have h1 := (hker (k * l * k⁻¹ * l⁻¹)).2 (by simpa using hc _ hl)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv] at h1
    calc psiOf hS hj k * psiOf hS hj l
        = psiOf hS hj k * psiOf hS hj l * (psiOf hS hj k)⁻¹ * (psiOf hS hj l)⁻¹ *
            (psiOf hS hj l * psiOf hS hj k) := by group
      _ = psiOf hS hj l * psiOf hS hj k := by rw [h1, one_mul]
  · intro hc l hl
    have hlS := hLK.2.1 hl
    have hm := mem_sbar_of_localS hS hj hloc hl hlS
    have h1 := hc _ hm
    have : psiOf hS hj (k * ⟨l, hlS⟩ * k⁻¹ * ⟨l, hlS⟩⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, h1]
      group
    simpa using (hker _).1 this

end Block

/-! ### The units of the centre as group elements -/

section Units

theorem exists_isLift_of_isUnit {n : ℕ} {Z : FMat} (h : IsUnit (decMat (decFp p) n n Z)) :
    ∃ z : GLin (ZMod p) (Vec p n), IsLift p n Z z := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) (ZMod p) ≃ₐ[ZMod p]
    Module.End (ZMod p) (Vec p n)).toMonoidHom u, ?_⟩
  show matLin p n Z = Matrix.toLinAlgEquiv' (u : Matrix (Fin n) (Fin n) (ZMod p))
  rw [hu, matLin]
  rfl

theorem exists_forall₂_isLift {n : ℕ} {l : List FMat}
    (h : ∀ Z ∈ l, ∃ z : GLin (ZMod p) (Vec p n), IsLift p n Z z) :
    ∃ zs : List (GLin (ZMod p) (Vec p n)), List.Forall₂ (IsLift p n) l zs := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons Z l ih =>
    obtain ⟨zs, hzs⟩ := ih fun Z' hZ' => h Z' (List.mem_cons_of_mem _ hZ')
    obtain ⟨z, hz⟩ := h Z List.mem_cons_self
    exact ⟨z :: zs, List.Forall₂.cons hz hzs⟩

/-- A lift commuting with the listed matrices centralises the group they generate. -/
theorem comm_matGroup {n : ℕ} {ys : List FMat} {Z : FMat} {z : GLin (ZMod p) (Vec p n)}
    (hZ : IsLift p n Z z)
    (hc : ∀ y ∈ ys, decMat (decFp p) n n y * decMat (decFp p) n n Z =
      decMat (decFp p) n n Z * decMat (decFp p) n n y) :
    ∀ s ∈ matGroup p n ys, z * s = s * z := by
  have hle : matGroup p n ys ≤ Subgroup.centralizer {z} := by
    rw [matGroup, Subgroup.closure_le]
    rintro s ⟨y, hy, hys⟩ x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, hys, ← hZ, matLin, matLin, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hc y hy]
  intro s hs
  exact (Subgroup.mem_centralizer_singleton_iff.1 (hle hs)).symm

/-- **Central elements of `S̄` are listed units of the centre**: if `x ∈ S̄` centralises `S̄`
and the centre has at most `budget` elements, then `x` is the element of a listed unit. -/
theorem exists_fUnits_of_central {n budget : ℕ} {ys : List FMat}
    (hys : ∀ y ∈ ys, ∃ s : GLin (ZMod p) (Vec p n), IsLift p n y s)
    (hb : p ^ (fVecs p n ys).length ≤ budget) {x : GLin (ZMod p) (Vec p n)}
    (hx : x ∈ matGroup p n ys) (hcx : ∀ s ∈ matGroup p n ys, x * s = s * x) :
    ∃ Z ∈ fUnits p n budget ys, IsLift p n Z x := by
  set Y := LinearMap.toMatrix' (x : Vec p n →ₗ[ZMod p] Vec p n) with hY
  have hYy : ∀ y ∈ ys, decMat (decFp p) n n y * Y = Y * decMat (decFp p) n n y := by
    intro y hy
    obtain ⟨s, hs⟩ := hys y hy
    have hsS : s ∈ matGroup p n ys := Subgroup.subset_closure ⟨y, hy, hs.symm⟩
    have h1 := congrArg (fun g : GLin (ZMod p) (Vec p n) =>
      LinearMap.toMatrix' (g : Vec p n →ₗ[ZMod p] Vec p n)) (hcx s hsS)
    simp only [Units.val_mul, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp] at h1
    have hsM : LinearMap.toMatrix' (s : Vec p n →ₗ[ZMod p] Vec p n) =
        decMat (decFp p) n n y := by
      rw [← hs, matLin, LinearMap.toMatrix'_toLin']
    rw [hsM] at h1
    exact h1.symm
  have hYe : ∀ e ∈ eMats p n ys, decMat (decFp p) n n e * Y = Y * decMat (decFp p) n n e := by
    intro e he
    have heE : ∀ y ∈ ys, decMat (decFp p) n n y * decMat (decFp p) n n e =
        decMat (decFp p) n n e * decMat (decFp p) n n y :=
      (mem_eSpan_iff ys _).1 (Submodule.subset_span ⟨e, he, rfl⟩)
    have hle : matGroup p n ys ≤ centOf (Matrix.toLin' (decMat (decFp p) n n e)) := by
      rw [matGroup, Subgroup.closure_le]
      rintro s ⟨y, hy, hys⟩
      change Matrix.toLin' (decMat (decFp p) n n e) * (s : Vec p n →ₗ[ZMod p] Vec p n) =
        (s : Vec p n →ₗ[ZMod p] Vec p n) * Matrix.toLin' (decMat (decFp p) n n e)
      rw [hys, matLin, Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
        ← Matrix.toLin'_mul, heE y hy]
    have h1 : Matrix.toLin' (decMat (decFp p) n n e) * (x : Vec p n →ₗ[ZMod p] Vec p n) =
        (x : Vec p n →ₗ[ZMod p] Vec p n) * Matrix.toLin' (decMat (decFp p) n n e) := hle hx
    have h2 := congrArg LinearMap.toMatrix' h1
    simp only [Module.End.mul_eq_comp, LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
      at h2
    exact h2
  have hv : Alg.vecR Y ∈ spanVecs (decFp p) (n * n) (fVecs p n ys) := by
    rw [mem_fSpan_iff, Alg.unvecR_vecR]
    exact ⟨hYy, hYe⟩
  have hu : IsUnit (Alg.unvecR (Alg.vecR Y)) := by
    rw [Alg.unvecR_vecR]
    exact (Group.isUnit x).map (psiM (p := p) (d := n))
  obtain ⟨Z, hZ, hZY⟩ := exists_fUnits hb hv hu
  refine ⟨Z, hZ, ?_⟩
  rw [Alg.unvecR_vecR] at hZY
  show matLin p n Z = _
  rw [matLin, hZY, hY, Matrix.toLin'_toMatrix']

end Units

/-- The blocks have dimension at most `d`. -/
theorem cBas_length_le (hS : FlagOut.Spec p d o H) {j : ℕ} (hj : j < FlagOut.t o) :
    (cBas p d o j).length ≤ d := by
  have hb := cBas_basOK hS hj
  have hinj : Function.Injective (LC.liftL (basOf p d o j)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    exact hb.indep y (by rw [LinearMap.mem_ker.1 hy]; exact Submodule.zero_mem _)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

end GroupIso.MatrixGroup.LCLinks
