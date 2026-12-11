import GroupIso.MatrixGroup.Alg.HomogCorrect

/-!
# Homogeneous coordinates: the constituent and the isomorphism `X^{⊕ m} ≅ W`

* `homX_spec`: the invariant span of least dimension is a simple constituent `X`.
* `faithful_of_homog`: in a semisimple homogeneous module every simple submodule is faithful
  (`app:matrix-homogeneous`).
* `selH_spec`: the greedy choice among the maps `X → W` (`app:matrix-homogeneous`): the chosen maps
  `f_1, …, f_m` give a bijection `X^{⊕ m} → W`.
-/

namespace GroupIso.MatrixGroup.Alg

open GroupIso.GroupIsoSec.ModAlg Matrix Module

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

variable [Fact p.Prime] {d : ℕ}

/-- **The simple constituent** (`app:matrix-homogeneous`): an invariant span of least dimension. -/
theorem homX_spec {Sg : List FMat} (hSg : ∀ M ∈ Sg, MatOK p d M) {budget : ℕ}
    (hb : p ^ d ≤ budget) (hd : 0 < d) :
    IsBasisL (p := p) d (homX p d budget Sg) ∧ GInv d Sg (vecSpan p d (homX p d budget Sg)) ∧
      IsSimpleSub (matGroup p d Sg) (vecSpan p d (homX p d budget Sg)) := by
  have h0 : GInv d Sg (vecSpan p d ([] : List FVec)) := by rw [vecSpan_nil]; exact ginv_bot Sg
  obtain ⟨hB, hG, -, -⟩ := nextSub_spec Sg hb isBasisL_nil h0 (by simpa using hd)
  have hirr := nextSub_irreducible Sg hSg hb isBasisL_nil h0 (by simpa using hd)
  rw [vecSpan_nil] at hirr
  exact ⟨hB, hG, (invariant_iff_ginv Sg hSg _).2 hG, hirr⟩

/-- An invariant subspace of a module is a sum of copies of the given simple submodule. In a
semisimple homogeneous module, a simple submodule is faithful (`app:matrix-homogeneous`). -/
theorem faithful_of_homog (S : Subgroup (GLin (ZMod p) (Vec p d))) (hss : IsSemisimpleRestr S)
    (hhom : IsHomogeneousRestr S) {X : Submodule (ZMod p) (Vec p d)} (hX : IsSimpleSub S X) :
    ∀ s ∈ S, (∀ x ∈ X, (s : Vec p d →ₗ[ZMod p] Vec p d) x = x) → s = 1 := by
  intro s hs hfix
  set Fx : Submodule (ZMod p) (Vec p d) := LinearMap.ker ((s : Vec p d →ₗ[ZMod p] Vec p d) - 1)
  have hmem : ∀ v, v ∈ Fx ↔ (s : Vec p d →ₗ[ZMod p] Vec p d) v = v := fun v => by
    simp [Fx, sub_eq_zero]
  have hsimple : ∀ Y, IsSimpleSub S Y → Y ≤ Fx := by
    intro Y hY
    obtain ⟨f, hfY, -, hf⟩ := hhom X Y hX hY
    rintro _ hy
    rw [← hfY] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    rw [hmem, ← hf s hs w hw, hfix w hw]
  set T : Submodule (ZMod p) (Vec p d) := sSup {Y | IsSimpleSub S Y}
  have hTinv : IsInvariant S T := by
    intro g hg v hv
    have hle : T ≤ T.comap (g : Vec p d →ₗ[ZMod p] Vec p d) :=
      sSup_le fun Y hY y hy => le_sSup hY (hY.1 g hg y hy)
    exact hle hv
  have hT : T = ⊤ := by
    obtain ⟨C, hC, hc⟩ := hss T hTinv
    by_cases hCb : C = ⊥
    · have := hc.sup_eq_top; rwa [hCb, sup_bot_eq] at this
    · obtain ⟨Z, hZC, hZ⟩ := exists_simpleSub_le S hC hCb
      have hle : Z ≤ T ⊓ C := le_inf (le_sSup hZ) hZC
      rw [hc.inf_eq_bot] at hle
      exact absurd (le_bot_iff.1 hle) hZ.2.1.ne'
  have hFx : Fx = ⊤ := eq_top_iff.2 (hT ▸ sSup_le fun Y hY => hsimple Y hY)
  apply Units.ext
  refine LinearMap.ext fun v => ?_
  exact (hmem v).1 (by rw [hFx]; trivial)

/-! ### The greedy choice of maps -/

omit [Fact p.Prime] in
theorem mem_zip_map {α β : Type*} (l : List α) (f : α → β) {a : α} (ha : a ∈ l) :
    (a, f a) ∈ l.zip (l.map f) := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at ha ⊢
    rcases ha with rfl | ha
    · exact Or.inl rfl
    · exact Or.inr (ih ha)

section Greedy
omit [Fact p.Prime] in
theorem mem_zip_map_eq {α β : Type*} {l : List α} {f : α → β} {a : α} {c : β}
    (h : (a, c) ∈ l.zip (l.map f)) : a ∈ l ∧ c = f a := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨List.mem_cons_self, rfl⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩


variable {Sg : List FMat} {b : List FVec}

/-- The coordinate map of `b`, as a linear map. -/
noncomputable def βL (d : ℕ) (b : List FVec) : (Fin b.length → ZMod p) →ₗ[ZMod p] Vec p d :=
  (decMat (decFp p) d b.length (colsMatR d b)).mulVecLin

theorem βL_apply (y : Fin b.length → ZMod p) : βL (p := p) d b y = basisMap (d := d) b y := by
  rw [βL, Matrix.mulVecLin_apply, basisMap_eq]

/-- The invariant of the greedy choice. -/
structure SelHInv (Sg : List FMat) (b : List FVec) (processed : List FMat)
    (st : List FMat × List FVec) : Prop where
  memH : ∀ F ∈ st.1, F ∈ homH p d b Sg
  rank : finrank (ZMod p) (vecSpan p d st.2) = b.length * st.1.length
  cols : ∀ v ∈ st.2, ∃ F ∈ st.1, ∃ k : Fin b.length,
    (V[d] v) = decMat (decFp p) d b.length F *ᵥ Pi.single k 1
  done : ∀ H ∈ processed, ∀ k : Fin b.length, (V[d] (colOfR d H k)) ∈ vecSpan p d st.2
  inv : IsInvariant (matGroup p d Sg) (vecSpan p d st.2)

variable (hSg : ∀ M ∈ Sg, MatOK p d M) (hb : IsBasisL (p := p) d b)
  (hX : GInv d Sg (vecSpan p d b)) (hXs : IsSimpleSub (matGroup p d Sg) (vecSpan p d b))
include hSg hb hX hXs

omit hSg hXs in
/-- The listed maps intertwine. -/
theorem homH_equivariant {F : FMat} (hF : F ∈ homH p d b Sg) :
    ∀ s ∈ matGroup p d Sg, ∀ y y', basisMap (d := d) b y' =
      (s : Vec p d →ₗ[ZMod p] Vec p d) (basisMap (d := d) b y) →
        (s : Vec p d →ₗ[ZMod p] Vec p d) (decMat (decFp p) d b.length F *ᵥ y) =
          decMat (decFp p) d b.length F *ᵥ y' := by
  have hmem : decMat (decFp p) d b.length F ∈ (Submodule.span (ZMod p)
      {M | ∃ N ∈ homH p d b Sg, decMat (decFp p) d b.length N = M} :
        Set (Matrix (Fin d) (Fin b.length) (ZMod p))) := Submodule.subset_span ⟨F, hF, rfl⟩
  rw [homH, span_interBasis_mats] at hmem
  refine gens_equivariant hb hX (fun y => decMat (decFp p) d b.length F *ᵥ y) fun M hM y => ?_
  have hpair : (M, matOn p d b M) ∈ Sg.zip (homRho p d b Sg) := mem_zip_map Sg _ hM
  have := hmem _ hpair
  rw [Matrix.mulVec_mulVec, this, ← Matrix.mulVec_mulVec]

omit hSg hb hX in
theorem exists_coord {s : GLin (ZMod p) (Vec p d)} (hs : s ∈ matGroup p d Sg)
    (y : Fin b.length → ZMod p) : ∃ y', basisMap (d := d) b y' =
      (s : Vec p d →ₗ[ZMod p] Vec p d) (basisMap (d := d) b y) := by
  have hy : basisMap (d := d) b y ∈ vecSpan p d b := by
    rw [← SetLike.mem_coe, ← range_basisMap]; exact ⟨y, rfl⟩
  have := hXs.1 s hs _ hy
  rw [← SetLike.mem_coe, ← range_basisMap] at this
  exact this

omit hSg hb hX hXs in
/-- The range of a listed map is spanned by its columns. -/
theorem vecSpan_cols (F : FMat) : vecSpan p d ((List.range b.length).map (colOfR d F)) =
    LinearMap.range (decMat (decFp p) d b.length F).mulVecLin := by
  rw [Matrix.range_mulVecLin, vecSpan, spanVecs]
  congr 1
  ext v
  simp only [List.mem_map, List.mem_range, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨⟨k, hk⟩, by rw [colOfR_dec (n := b.length) d F ⟨k, hk⟩, Matrix.mulVec_single_one]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨_, ⟨k, k.2, rfl⟩, by rw [colOfR_dec (n := b.length) d F k, Matrix.mulVec_single_one]⟩

omit hSg in
/-- The range of a listed map is invariant. -/
theorem range_homH_invariant {F : FMat} (hF : F ∈ homH p d b Sg) :
    IsInvariant (matGroup p d Sg) (LinearMap.range (decMat (decFp p) d b.length F).mulVecLin) := by
  rintro s hs _ ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := exists_coord hXs hs y
  refine ⟨y', ?_⟩
  simp only [Matrix.mulVecLin_apply]
  exact (homH_equivariant hb hX hF s hs y y' hy').symm

omit hSg in
/-- **The preimage of an invariant subspace under a listed map** is `0` when one column of the map
lies outside it: its image in the simple `X` is invariant. -/
theorem comap_homH_eq_bot {F : FMat} (hF : F ∈ homH p d b Sg) {Y : Submodule (ZMod p) (Vec p d)}
    (hY : IsInvariant (matGroup p d Sg) Y) {k : Fin b.length}
    (hk : decMat (decFp p) d b.length F *ᵥ Pi.single k 1 ∉ Y) :
    Y.comap (decMat (decFp p) d b.length F).mulVecLin = ⊥ := by
  set Z := Y.comap (decMat (decFp p) d b.length F).mulVecLin
  have hinj := basisMap_injective (p := p) (d := d) hb.indep
  have hWX : Z.map (βL d b) ≤ vecSpan p d b := by
    rintro _ ⟨z, -, rfl⟩
    rw [βL_apply, ← SetLike.mem_coe, ← range_basisMap]
    exact ⟨z, rfl⟩
  have hWinv : IsInvariant (matGroup p d Sg) (Z.map (βL d b)) := by
    rintro s hs _ ⟨z, hz, rfl⟩
    rw [βL_apply]
    obtain ⟨z', hz'⟩ := exists_coord hXs hs z
    refine ⟨z', ?_, by rw [βL_apply, hz']⟩
    show (decMat (decFp p) d b.length F).mulVecLin z' ∈ Y
    rw [Matrix.mulVecLin_apply, ← homH_equivariant hb hX hF s hs z z' hz']
    exact hY s hs _ hz
  rcases hXs.2.2 _ hWinv bot_le hWX with h | h
  · rw [eq_bot_iff]
    intro z hz
    have : βL d b z ∈ Z.map (βL d b) := ⟨z, hz, rfl⟩
    rw [h, Submodule.mem_bot, βL_apply] at this
    rw [Submodule.mem_bot]
    exact hinj (by rw [this]; simp [basisMap])
  · exfalso
    apply hk
    have hmem : basisMap (d := d) b (Pi.single k 1) ∈ Z.map (βL d b) := by
      rw [h, ← SetLike.mem_coe, ← range_basisMap]; exact ⟨_, rfl⟩
    obtain ⟨z, hz, hz'⟩ := hmem
    rw [βL_apply] at hz'
    rw [← hinj hz']
    exact hz

omit hSg in
theorem selHInv_step (processed : List FMat) (st : List FMat × List FVec) {F : FMat}
    (hF : F ∈ homH p d b Sg) (h : SelHInv (p := p) (d := d) Sg b processed st) :
    SelHInv (p := p) (d := d) Sg b (processed ++ [F]) (selHStep p d b.length st F) := by
  obtain ⟨hmemH, hrank, hcols, hdone, hinv⟩ := h
  unfold selHStep
  split_ifs with hall
  · refine ⟨hmemH, hrank, hcols, fun H hH k => ?_, hinv⟩
    rcases List.mem_append.1 hH with hH | hH
    · exact hdone H hH k
    · rw [List.mem_singleton.1 hH]
      have := List.all_eq_true.1 hall k (List.mem_range.2 k.2)
      rwa [FpLA.memSpan_iff] at this
  · obtain ⟨k₀, hk₀, hk₀'⟩ : ∃ k ∈ List.range b.length,
        ¬ FpLA.memSpan p d st.2 (colOfR d F k) = true := by
      simpa [List.all_eq_true] using hall
    have hk₀n : k₀ < b.length := List.mem_range.1 hk₀
    have hnot : decMat (decFp p) d b.length F *ᵥ Pi.single ⟨k₀, hk₀n⟩ 1 ∉ vecSpan p d st.2 := by
      rw [← colOfR_dec, vecSpan, ← FpLA.memSpan_iff]; exact hk₀'
    have hbot := comap_homH_eq_bot hb hX hXs hF hinv hnot
    set Fm := decMat (decFp p) d b.length F
    have hFinj : Function.Injective Fm.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff, ← hbot]
      intro y hy
      simp only [LinearMap.mem_ker] at hy
      simp [hy]
    have hdisj : vecSpan p d st.2 ⊓ LinearMap.range Fm.mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨h1, y, rfl⟩
      have : y ∈ (vecSpan p d st.2).comap Fm.mulVecLin := h1
      rw [hbot, Submodule.mem_bot] at this
      rw [this, map_zero]; exact Submodule.zero_mem _
    have hspan : vecSpan p d (st.2 ++ (List.range b.length).map (colOfR d F)) =
        vecSpan p d st.2 ⊔ LinearMap.range Fm.mulVecLin := by
      rw [vecSpan_append, vecSpan_cols]
    refine ⟨fun F' hF' => ?_, ?_, fun v hv => ?_, fun H hH k => ?_, ?_⟩
    · rcases List.mem_append.1 hF' with hF' | hF'
      · exact hmemH F' hF'
      · rw [List.mem_singleton.1 hF']; exact hF
    · simp only
      rw [hspan, List.length_append, List.length_singleton]
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq (vecSpan p d st.2)
        (LinearMap.range Fm.mulVecLin)
      rw [hdisj, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hFinj,
        Module.finrank_fin_fun, hrank] at h1
      rw [h1]; ring
    · rcases List.mem_append.1 hv with hv | hv
      · obtain ⟨F', hF', k, hk⟩ := hcols v hv
        exact ⟨F', List.mem_append_left _ hF', k, hk⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hv
        exact ⟨F, List.mem_append_right _ (List.mem_singleton_self _),
          ⟨k, List.mem_range.1 hk⟩, colOfR_dec (n := b.length) d F ⟨k, List.mem_range.1 hk⟩⟩
    · rcases List.mem_append.1 hH with hH | hH
      · have hle : vecSpan p d st.2 ≤
            vecSpan p d (st.2 ++ (List.range b.length).map (colOfR d F)) := by
          rw [hspan]; exact le_sup_left
        exact hle (hdone H hH k)
      · rw [List.mem_singleton.1 hH]
        exact mem_vecSpan_of_mem (List.mem_append_right _
          (List.mem_map.2 ⟨k, List.mem_range.2 k.2, rfl⟩))
    · simp only
      rw [hspan]
      intro s hs v hv
      obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
      rw [map_add]
      exact Submodule.add_mem_sup (hinv s hs a ha) (range_homH_invariant hb hX hXs hF s hs c hc)

omit hSg in
theorem selHInv_fold : ∀ (l processed : List FMat) (st : List FMat × List FVec),
    (∀ F ∈ l, F ∈ homH p d b Sg) → SelHInv (p := p) (d := d) Sg b processed st →
      SelHInv (p := p) (d := d) Sg b (processed ++ l) (l.foldl (selHStep p d b.length) st)
  | [], processed, st, _, h => by simpa using h
  | F :: l, processed, st, hl, h => by
    rw [List.foldl_cons, show processed ++ F :: l = (processed ++ [F]) ++ l by simp]
    exact selHInv_fold l _ _ (fun F' hF' => hl F' (List.mem_cons_of_mem _ hF'))
      (selHInv_step hb hX hXs processed st (hl F List.mem_cons_self) h)

/-- **The images of the chosen maps exhaust `W`** (`app:matrix-homogeneous`): otherwise an invariant
complement contains a copy of `X`, which is the image of a map in the span of the listed maps. -/
theorem selH_top (hss : IsSemisimpleRestr (matGroup p d Sg))
    (hhom : IsHomogeneousRestr (matGroup p d Sg)) :
    vecSpan p d ((homH p d b Sg).foldl (selHStep p d b.length) ([], [])).2 = ⊤ := by
  have h0 : SelHInv (p := p) (d := d) Sg b [] ([], []) :=
    ⟨fun _ h => absurd h List.not_mem_nil, by simp [vecSpan_nil],
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      by simp only [vecSpan_nil]; exact fun _ _ _ hv => by rw [Submodule.mem_bot] at hv ⊢; simp [hv]⟩
  obtain ⟨-, -, -, hdone, hinv⟩ := selHInv_fold hb hX hXs (homH p d b Sg) [] ([], [])
    (fun _ h => h) h0
  set Y := vecSpan p d ((homH p d b Sg).foldl (selHStep p d b.length) ([], [])).2
  by_contra hY
  obtain ⟨C, hC, hc⟩ := hss Y hinv
  have hCb : C ≠ ⊥ := fun h => hY (by have := hc.sup_eq_top; rwa [h, sup_bot_eq] at this)
  obtain ⟨Z, hZC, hZ⟩ := exists_simpleSub_le _ hC hCb
  obtain ⟨f, hfZ, -, hf⟩ := hhom _ Z hXs hZ
  set G : Matrix (Fin d) (Fin b.length) (ZMod p) := LinearMap.toMatrix' (f ∘ₗ βL d b)
  have hG : ∀ y, G *ᵥ y = f (basisMap (d := d) b y) := by
    intro y; rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, βL_apply]
  -- `G` is in the span of the listed maps
  have hGmem : G ∈ (Submodule.span (ZMod p)
      {M | ∃ N ∈ homH p d b Sg, decMat (decFp p) d b.length N = M} :
        Set (Matrix (Fin d) (Fin b.length) (ZMod p))) := by
    rw [homH, span_interBasis_mats]
    intro AB hAB
    obtain ⟨hA, hB⟩ := mem_zip_map_eq (f := matOn p d b) (by rw [homRho] at hAB; exact hAB)
    obtain ⟨g, hg, hgA⟩ := gen_mem Sg hSg hA
    rw [hB]
    apply Matrix.ext_of_mulVec_single
    intro k
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hG, hG, gen_matOn hX hA, ← matLin_apply,
      ← hgA, ← matLin_apply, ← hgA]
    have hx : basisMap (d := d) b (Pi.single k 1) ∈ vecSpan p d b := by
      rw [← SetLike.mem_coe, ← range_basisMap]; exact ⟨_, rfl⟩
    exact (hf g hg _ hx).symm
  -- every listed map has its range in `Y`, hence so does `G`
  let Q : Submodule (ZMod p) (Matrix (Fin d) (Fin b.length) (ZMod p)) :=
    { carrier := {M | ∀ y, M *ᵥ y ∈ Y}
      add_mem' := fun {M N} hM hN y => by rw [Matrix.add_mulVec]; exact Y.add_mem (hM y) (hN y)
      zero_mem' := fun y => by rw [Matrix.zero_mulVec]; exact Y.zero_mem
      smul_mem' := fun c M hM y => by rw [Matrix.smul_mulVec]; exact Y.smul_mem c (hM y) }
  have hspanQ : Submodule.span (ZMod p)
      {M | ∃ N ∈ homH p d b Sg, decMat (decFp p) d b.length N = M} ≤ Q := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨H, hH, rfl⟩ y
    have hy : y = ∑ k, y k • Pi.single k 1 := by
      funext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [hy, Matrix.mulVec_sum]
    refine Y.sum_mem fun k _ => ?_
    rw [Matrix.mulVec_smul, ← colOfR_dec]
    exact Y.smul_mem _ (hdone H hH k)
  have hGQ : ∀ y, G *ᵥ y ∈ Y := hspanQ hGmem
  have hZY : Z ≤ Y := by
    rintro _ hz
    rw [← hfZ] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [← range_basisMap] at hx
    obtain ⟨y, rfl⟩ := hx
    rw [← hG]; exact hGQ y
  have : Z ≤ Y ⊓ C := le_inf hZY hZC
  rw [hc.inf_eq_bot] at this
  exact hZ.2.1.ne' (le_bot_iff.1 this)

/-- **The chosen maps give `X^{⊕ m} ≅ W`** (`app:matrix-homogeneous`). -/
theorem selH_spec (hss : IsSemisimpleRestr (matGroup p d Sg))
    (hhom : IsHomogeneousRestr (matGroup p d Sg)) :
    (∀ F ∈ selH p d b.length (homH p d b Sg), F ∈ homH p d b Sg) ∧
      Function.Bijective fun y : Fin (selH p d b.length (homH p d b Sg)).length →
        Fin b.length → ZMod p => ∑ j : Fin (selH p d b.length (homH p d b Sg)).length,
          decMat (decFp p) d b.length (selH p d b.length (homH p d b Sg))[j] *ᵥ y j := by
  have h0 : SelHInv (p := p) (d := d) Sg b [] ([], []) :=
    ⟨fun _ h => absurd h List.not_mem_nil, by simp [vecSpan_nil],
      fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil,
      by simp only [vecSpan_nil]; exact fun _ _ _ hv => by rw [Submodule.mem_bot] at hv ⊢; simp [hv]⟩
  obtain ⟨hmemH, hrank, hcols, -, -⟩ := selHInv_fold hb hX hXs (homH p d b Sg) [] ([], [])
    (fun _ h => h) h0
  have htop := selH_top hSg hb hX hXs hss hhom
  set st := (homH p d b Sg).foldl (selHStep p d b.length) ([], [])
  have hsel : selH p d b.length (homH p d b Sg) = st.1 := rfl
  refine ⟨hsel ▸ hmemH, ?_⟩
  set sel := selH p d b.length (homH p d b Sg)
  let Φ : (Fin sel.length → Fin b.length → ZMod p) →ₗ[ZMod p] Vec p d :=
    ∑ j : Fin sel.length, (decMat (decFp p) d b.length sel[j]).mulVecLin ∘ₗ LinearMap.proj j
  have hΦ : ∀ y, Φ y = ∑ j : Fin sel.length, decMat (decFp p) d b.length sel[j] *ᵥ y j := by
    intro y; simp [Φ]
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← htop]
    rw [vecSpan, spanVecs, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨F, hF, k, hk⟩ := hcols v hv
    rw [← hsel] at hF
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hF
    refine ⟨Pi.single ⟨j, hj⟩ (Pi.single k 1), ?_⟩
    rw [hΦ, hk, Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro j' _ hj'; simp [hj']
    · simp
  have hdim : finrank (ZMod p) (Fin sel.length → Fin b.length → ZMod p) =
      finrank (ZMod p) (Vec p d) := by
    have h1 : finrank (ZMod p) (vecSpan p d st.2) = d := by rw [htop, finrank_top]; simp
    rw [hrank, ← hsel] at h1
    rw [Module.finrank_pi_fintype, finrank_fin_fun, ← h1]
    simp [mul_comm]
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj
  have hfun : (fun y : Fin sel.length → Fin b.length → ZMod p =>
      ∑ j : Fin sel.length, decMat (decFp p) d b.length sel[j] *ᵥ y j) = Φ := by
    funext y; rw [hΦ]
  rw [hfun]
  exact ⟨hinj, hsurj⟩

end Greedy

end GroupIso.MatrixGroup.Alg
