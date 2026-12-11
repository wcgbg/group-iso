import GroupIso.Deg2.R2.ConvAltAxis
import GroupIso.Deg2.R2.ConvLayer

/-!
# The conversion: the group action on the auxiliary presentation of an alternating factor

Case (iii) of Appendix `rewrite:conversion` (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`), with
`thm:alternating-dominant-actions` item 2 (`thm:alternating-dominant-actions`) and the axis argument of its proof
(`thm:alternating-dominant-actions`). The representation of `H` on `R = ⊕_α A_α` is the corner of the assembled
representation `ρ_A` on the coordinates of `R` (the submatrix on `cf`); under the hypotheses of `grp_rep`
(the assembled module permutes the axes of the blocks of the layer compatibly with `ε_α`, and
the stabilizer of a block acts through the multiplicity images `μ`), it leaves `Y` invariant,
`q` is equivariant, the axes are permuted, and the axis stabilizer images have at most `bnd`
elements (`a_α ≥ 5`).

Everything here is proved.
-/

namespace GroupIso.W4Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix GroupIso.Deg2.Alg2
  GroupIso.Deg2.R2bStruct GroupIso.Deg2.W3Convert

variable {p : ℕ} {d off e : ℕ} {vs : List FVec} {blks : List Blk}
  {Bk : ℕ → Submodule (ZMod p) (Vec p d)}

local notation "Qm'" => decMat (decFp p) e (nB blks) (qB p d off e vs blks)

/-- Two homomorphisms with the same values on the listed generators are equal. -/
theorem homOnGens_eq' {m : ℕ} {M : Type*} [Monoid M] {gens : List (List ℕ)} {vals : List M}
    {φ ψ : genGroup m gens →* M} (hφ : HomOnGens gens vals φ) (hψ : HomOnGens gens vals ψ) :
    φ = ψ := by
  refine MonoidHom.eq_of_eqOn_dense (s := ((↑) : genGroup m gens → Equiv.Perm (Fin m)) ⁻¹'
    {σ | ∃ l ∈ gens, PermRep m l σ}) (Subgroup.closure_closure_coe_preimage) ?_
  rintro ⟨σ, hσ⟩ ⟨l, hl, hrep⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
  exact (hφ j hj σ hrep).trans (hψ j hj σ hrep).symm

theorem rst_embed {N c0 n : ℕ} (h : c0 + n ≤ N) (y : Fin n → ZMod p) :
    (fun i => embed (p := p) N c0 n y (cf c0 n N h i)) = y := by
  funext i
  rw [embed_apply, dite_eq_left ⟨by simp [cf], by simp [cf]⟩]
  congr 1
  ext
  simp [cf]

theorem inAug_sub' {a m : ℕ} {Y Z : Tens p a m} (hY : InAug Y) (hZ : InAug Z) : InAug (Y - Z) := by
  intro k
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hY k, hZ k, sub_zero]

theorem inAug_zero' {a m : ℕ} : InAug (0 : Tens p a m) := fun k => by simp

theorem inAug_single_sub {a m : ℕ} (l l₂ : Fin a) (v : Fin m → ZMod p) :
    InAug (Pi.single l v - Pi.single l₂ v : Tens p a m) := by
  intro k
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single l, Finset.sum_eq_single l₂]
  · simp
  · intro b _ hb; simp [hb]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem exists_ne4 {a : ℕ} (ha : 5 ≤ a) (x1 x2 x3 x4 : Fin a) :
    ∃ x, x ≠ x1 ∧ x ≠ x2 ∧ x ≠ x3 ∧ x ≠ x4 := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset (Fin a)) ⊆ {x1, x2, x3, x4} := by
    intro x _
    by_cases h1 : x = x1
    · simp [h1]
    by_cases h2 : x = x2
    · simp [h2]
    by_cases h3 : x = x3
    · simp [h3]
    simp [h x h1 h2 h3]
  have := (Finset.card_le_card hsub).trans Finset.card_le_four
  simp at this
  omega

variable [hp : Fact p.Prime]

/-- **The group action on the presentation of an alternating factor** (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`, `thm:alternating-dominant-actions`). -/
theorem grp_rep {m : ℕ} {gens : List (List ℕ)} {N c0 bnd : ℕ} {alt6 Bm : List FMat}
    (hL : LinHyp p d off e vs blks Bk)
    (ρA : genGroup m gens →* Matrix (Fin N) (Fin N) (ZMod p))
    (hρA : HomOnGens gens (alt6.map (decMat (decFp p) N N)) ρA)
    (ρB0 : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p))
    (hρB0 : HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB0)
    (gL : genGroup m gens →* GLin (ZMod p) (Vec p d))
    (hemb : ∀ h v, embed (p := p) d off e (ρB0 h *ᵥ v) =
      (gL h : Vec p d →ₗ[ZMod p] Vec p d) (embed (p := p) d off e v))
    (hF : ∀ h, ∀ w ∈ spanVecs (decFp p) d vs,
      (gL h : Vec p d →ₗ[ZMod p] Vec p d) w ∈ spanVecs (decFp p) d vs)
    (hc0 : c0 + nB blks ≤ N)
    (hasm : ∀ h, ∀ α < blks.length, ∃ β < blks.length,
      (Bk α).map (gL h : Vec p d →ₗ[ZMod p] Vec p d) = Bk β ∧
      ∃ σ : Fin (aB blks α) → Fin (aB blks β), ∀ Y : Tens p (aB blks α) (mB blks α),
        ∃ Y' : Tens p (aB blks β) (mB blks β),
          ρA h *ᵥ embed (p := p) N c0 (nB blks) (locE (aB blks) (mB blks) (nB blks) α Y) =
            embed (p := p) N c0 (nB blks) (locE (aB blks) (mB blks) (nB blks) β Y') ∧
          (∀ l, (∀ l₀, l₀ ≠ l → Y l₀ = 0) → ∀ l₀, l₀ ≠ σ l → Y' l₀ = 0) ∧
          (InAug Y → InAug Y' ∧ (gL h : Vec p d →ₗ[ZMod p] Vec p d) (epsB p d blks α Y) -
            epsB p d blks β Y' ∈ spanVecs (decFp p) d vs))
    (hstab : ∀ α < blks.length, ∃ M : Set (Matrix (Fin (mB blks α)) (Fin (mB blks α)) (ZMod p)),
      Nat.card M ≤ bnd ∧ ∀ h, (Bk α).map (gL h : Vec p d →ₗ[ZMod p] Vec p d) = Bk α →
        ∃ π : Equiv.Perm (Fin (aB blks α)), ∃ μ ∈ M, ∀ Y : Tens p (aB blks α) (mB blks α),
          InAug Y → (gL h : Vec p d →ₗ[ZMod p] Vec p d) (epsB p d blks α Y) -
            epsB p d blks α (permTens π μ Y) ∈ spanVecs (decFp p) d vs) :
    (∀ ρB : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p),
      HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB →
      ∃ ρR : genGroup m gens →* Matrix (Fin (nB blks)) (Fin (nB blks)) (ZMod p),
        HomOnGens gens ((alt6.map (corner p c0 (nB blks))).map
          (decMat (decFp p) (nB blks) (nB blks))) ρR ∧
        (∀ h, (spanVecs (decFp p) (nB blks) (ybB p blks)).map (Matrix.toLin' (ρR h)) ≤
          spanVecs (decFp p) (nB blks) (ybB p blks)) ∧
        (∀ h, ∀ y ∈ spanVecs (decFp p) (nB blks) (ybB p blks),
          Qm' *ᵥ (ρR h *ᵥ y) = ρB h *ᵥ (Qm' *ᵥ y)) ∧
        (∀ h, ∀ α < (bsB blks).length, ∃ β < (bsB blks).length,
          (blockSub p (nB blks) (bsB blks) α).map (Matrix.toLin' (ρR h)) =
            blockSub p (nB blks) (bsB blks) β) ∧
        ∀ α < (bsB blks).length,
          Nat.card {M | ∃ h, (blockSub p (nB blks) (bsB blks) α).map (Matrix.toLin' (ρR h)) =
            blockSub p (nB blks) (bsB blks) α ∧ M = blockPart (bsB blks) α (ρR h)} ≤ bnd) ∧
    matKer p m gens N alt6 ≤ presKer p m gens (altCore p d off e vs blks c0 alt6) := by
  classical
  have hn : oo (aB blks) (mB blks) blks.length = nB blks := (nB_eq blks).symm
  -- the coordinates of `R` are invariant under the assembled representation
  have hinv : ∀ h v, ρA h *ᵥ embed (p := p) N c0 (nB blks) v ∈
      LinearMap.range (embed (p := p) N c0 (nB blks)) := by
    intro h v
    rw [eq_sum_locE hn v, map_sum, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun α _ => ?_
    obtain ⟨β, -, -, σ, hσ⟩ := hasm h α α.2
    obtain ⟨Y', h1, -⟩ := hσ (restrE (aB blks) (mB blks) (nB blks) α v)
    rw [h1]
    exact LinearMap.mem_range_self _ _
  -- the representation on `R`
  let ρR : genGroup m gens →* Matrix (Fin (nB blks)) (Fin (nB blks)) (ZMod p) :=
    { toFun := fun h => (ρA h).submatrix (cf c0 (nB blks) N hc0) (cf c0 (nB blks) N hc0)
      map_one' := by simp only [map_one]; exact corner_one hc0
      map_mul' := fun h h' => by simp only [map_mul]; exact corner_mul hc0 _ _ (hinv h') }
  have hρR : ∀ h v, ρR h *ᵥ v = fun i =>
      (ρA h *ᵥ embed (p := p) N c0 (nB blks) v) (cf c0 (nB blks) N hc0 i) :=
    fun h v => corner_mulVec hc0 _ v
  have hloc : ∀ h (α β : ℕ) (Y : Tens p (aB blks α) (mB blks α))
      (Y' : Tens p (aB blks β) (mB blks β)),
      ρA h *ᵥ embed (p := p) N c0 (nB blks) (locE (aB blks) (mB blks) (nB blks) α Y) =
        embed (p := p) N c0 (nB blks) (locE (aB blks) (mB blks) (nB blks) β Y') →
      ρR h *ᵥ locE (aB blks) (mB blks) (nB blks) α Y = locE (aB blks) (mB blks) (nB blks) β Y' := by
    intro h α β Y Y' heq
    rw [hρR, heq, rst_embed hc0]
  have hinj : ∀ h, Function.Injective (ρR h *ᵥ ·) := by
    intro h x y hxy
    have e : ρR h⁻¹ * ρR h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have := congrArg (ρR h⁻¹ *ᵥ ·) hxy
    simp only [Matrix.mulVec_mulVec, e, Matrix.one_mulVec] at this
    exact this
  -- the values on the generators
  have hgen : HomOnGens gens ((alt6.map (corner p c0 (nB blks))).map
      (decMat (decFp p) (nB blks) (nB blks))) ρR := by
    intro j hj σ hσ
    show (ρA _).submatrix _ _ = _
    rw [hρA j hj σ hσ]
    by_cases hj6 : j < alt6.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hj6), List.getElem_map,
        List.getD_eq_getElem _ _ (by simpa using hj6), List.getElem_map, List.getElem_map,
        decMat_corner hc0]
    · rw [List.getD_eq_default _ _ (by simpa using hj6),
        List.getD_eq_default _ _ (by simpa using hj6)]
      exact corner_one hc0
  -- `Y`
  have hlocY : ∀ β < blks.length, ∀ Y' : Tens p (aB blks β) (mB blks β), InAug Y' →
      locE (aB blks) (mB blks) (nB blks) β Y' ∈ spanVecs (decFp p) (nB blks) (ybB p blks) := by
    intro β hβ Y' hY'
    rw [hL.mem_ysp_iff]
    intro γ
    by_cases hγ : (γ : ℕ) = β
    · subst hγ
      rw [restrE_locE_self hn hβ]
      exact hY'
    · rw [restrE_locE_ne hn hβ γ.2 (Ne.symm hγ)]
      exact inAug_zero'
  have hYdec : ∀ y ∈ spanVecs (decFp p) (nB blks) (ybB p blks), ∀ α : Fin blks.length,
      InAug (restrE (aB blks) (mB blks) (nB blks) α y) := fun y hy => (hL.mem_ysp_iff y).1 hy
  -- the axes
  have hax := fun α (hα : α < blks.length) (l : ℕ) (hl : l < aB blks α) =>
    blockSub_axis (p := p) blks hα hl
  have hax_ne : ∀ α (hα : α < blks.length) (l : ℕ) (hl : l < aB blks α),
      blockSub p (nB blks) (bsB blks) (aaB blks α + l) ≠ ⊥ := by
    intro α hα l hl h0
    have hm := hL.mpos α hα
    have hmem : locE (aB blks) (mB blks) (nB blks) α (tsingle ⟨l, hl⟩ ⟨0, hm⟩) ∈
        blockSub p (nB blks) (bsB blks) (aaB blks α + l) := by
      rw [hax α hα l hl]
      refine ⟨_, ?_, rfl⟩
      intro l₀ hl₀
      funext k
      rw [tsingle_apply, ite_eq_right (fun h => hl₀ h.1)]
      rfl
    rw [h0, Submodule.mem_bot] at hmem
    have := congrArg (restrE (aB blks) (mB blks) (nB blks) α) hmem
    rw [restrE_locE_self hn hα, map_zero] at this
    have h1 := congrFun (congrFun this ⟨l, hl⟩) ⟨0, hm⟩
    simp [tsingle_apply] at h1
  have hidx : ∀ {i i' : ℕ}, blockSub p (nB blks) (bsB blks) i ≠ ⊥ →
      blockSub p (nB blks) (bsB blks) i ≤ blockSub p (nB blks) (bsB blks) i' → i = i' := by
    intro i i' hne hle
    by_contra hii
    apply hne
    rw [← inf_eq_left.2 hle, blockSub_disj _ hii]
  -- the image of an axis lies in an axis
  have hP1 : ∀ h α (hα : α < blks.length) β (σ : Fin (aB blks α) → Fin (aB blks β))
      (hσ : ∀ Y : Tens p (aB blks α) (mB blks α), ∃ Y' : Tens p (aB blks β) (mB blks β),
        ρA h *ᵥ embed (p := p) N c0 (nB blks) (locE (aB blks) (mB blks) (nB blks) α Y) =
          embed (p := p) N c0 (nB blks) (locE (aB blks) (mB blks) (nB blks) β Y') ∧
        (∀ l, (∀ l₀, l₀ ≠ l → Y l₀ = 0) → ∀ l₀, l₀ ≠ σ l → Y' l₀ = 0) ∧
        (InAug Y → InAug Y' ∧ (gL h : Vec p d →ₗ[ZMod p] Vec p d) (epsB p d blks α Y) -
          epsB p d blks β Y' ∈ spanVecs (decFp p) d vs)) (l : Fin (aB blks α)),
      Submodule.map (Matrix.toLin' (ρR h))
        (Submodule.map (locE (aB blks) (mB blks) (nB blks) α) (axisT (m := mB blks α) l)) ≤
        Submodule.map (locE (aB blks) (mB blks) (nB blks) β) (axisT (m := mB blks β) (σ l)) := by
    intro h α hα β σ hσ l
    rintro _ ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    obtain ⟨Y', h1, h2, -⟩ := hσ Y
    rw [Matrix.toLin'_apply, hloc h α β Y Y' h1]
    exact ⟨Y', h2 l hY, rfl⟩
  have hP1' : ∀ h α (hα : α < blks.length) β (hβ : β < blks.length)
      (σ : Fin (aB blks α) → Fin (aB blks β))
      (hσ : ∀ Y : Tens p (aB blks α) (mB blks α), ∃ Y' : Tens p (aB blks β) (mB blks β),
        ρA h *ᵥ embed (p := p) N c0 (nB blks) (locE (aB blks) (mB blks) (nB blks) α Y) =
          embed (p := p) N c0 (nB blks) (locE (aB blks) (mB blks) (nB blks) β Y') ∧
        (∀ l, (∀ l₀, l₀ ≠ l → Y l₀ = 0) → ∀ l₀, l₀ ≠ σ l → Y' l₀ = 0) ∧
        (InAug Y → InAug Y' ∧ (gL h : Vec p d →ₗ[ZMod p] Vec p d) (epsB p d blks α Y) -
          epsB p d blks β Y' ∈ spanVecs (decFp p) d vs)) (l : ℕ) (hl : l < aB blks α),
      Submodule.map (Matrix.toLin' (ρR h)) (blockSub p (nB blks) (bsB blks) (aaB blks α + l)) ≤
        blockSub p (nB blks) (bsB blks) (aaB blks β + σ ⟨l, hl⟩) := by
    intro h α hα β hβ σ hσ l hl
    rw [hax α hα l hl, hax β hβ _ (σ ⟨l, hl⟩).2]
    exact hP1 h α hα β σ hσ ⟨l, hl⟩
  have hmapinv : ∀ h (S T : Submodule (ZMod p) (Fin (nB blks) → ZMod p)),
      Submodule.map (Matrix.toLin' (ρR h⁻¹)) T = S → Submodule.map (Matrix.toLin' (ρR h)) S = T := by
    intro h S T hST
    rw [← hST, ← Submodule.map_comp, ← Matrix.toLin'_mul, ← map_mul, mul_inv_cancel, map_one,
      Matrix.toLin'_one, Submodule.map_id]
  refine ⟨fun ρB hB => ?_, ?_⟩
  · obtain rfl : ρB = ρB0 := homOnGens_eq' hB hρB0
    refine ⟨ρR, hgen, ?_, ?_, ?_, ?_⟩
    · -- `Y` is invariant
      intro h
      rintro _ ⟨y, hy, rfl⟩
      rw [Matrix.toLin'_apply, eq_sum_locE hn y, Matrix.mulVec_sum]
      refine Submodule.sum_mem _ fun α _ => ?_
      obtain ⟨β, hβ, -, σ, hσ⟩ := hasm h α α.2
      obtain ⟨Y', h1, -, h3⟩ := hσ (restrE (aB blks) (mB blks) (nB blks) α y)
      rw [hloc h α β _ Y' h1]
      exact hlocY β hβ Y' (h3 (hYdec y hy α)).1
    · -- `q` is equivariant
      intro h y hy
      have key : ∀ α (hα : α < blks.length) (Y : Tens p (aB blks α) (mB blks α)), InAug Y →
          Qm' *ᵥ (ρR h *ᵥ locE (aB blks) (mB blks) (nB blks) α Y) =
            ρB h *ᵥ (Qm' *ᵥ locE (aB blks) (mB blks) (nB blks) α Y) := by
        intro α hα Y hY
        obtain ⟨β, hβ, -, σ, hσ⟩ := hasm h α hα
        obtain ⟨Y', h1, -, h3⟩ := hσ Y
        obtain ⟨hY', hgY⟩ := h3 hY
        rw [hloc h α β Y Y' h1]
        refine hL.emb_eq_of_mem _ _ ?_
        have e1 := hL.qx_locE β hβ Y'
        rw [augL_of_inAug (hL.apos' β hβ) hY'] at e1
        have e2 := hL.qx_locE α hα Y
        rw [augL_of_inAug (hL.apos' α hα) hY] at e2
        have e3 := hF h _ e2
        rw [map_sub, ← hemb] at e3
        have := Submodule.sub_mem _ (Submodule.sub_mem _ e1 e3) hgY
        convert this using 1
        abel
      rw [eq_sum_locE hn y, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum,
        Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun α _ => key α α.2 _ (hYdec y hy α)
    · -- the axes are permuted
      intro h α' hα'
      obtain ⟨α, hα, l, hl, rfl⟩ := axis_index blks hα'
      obtain ⟨β, hβ, -, σ, hσ⟩ := hasm h α hα
      refine ⟨aaB blks β + σ ⟨l, hl⟩, ?_, ?_⟩
      · rw [bsB_length]
        have : aaB blks (β + 1) ≤ aaB blks blks.length :=
          Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hβ)
        rw [aaB, Finset.sum_range_succ, ← aaB] at this
        have := (σ ⟨l, hl⟩).2
        omega
      · have hi := hP1' h α hα β hβ σ hσ l hl
        obtain ⟨β', hβ', -, σ', hσ'⟩ := hasm h⁻¹ β hβ
        have hii := hP1' h⁻¹ β hβ β' hβ' σ' hσ' _ (σ ⟨l, hl⟩).2
        have hiii : blockSub p (nB blks) (bsB blks) (aaB blks α + l) ≤
            Submodule.map (Matrix.toLin' (ρR h⁻¹))
              (blockSub p (nB blks) (bsB blks) (aaB blks β + σ ⟨l, hl⟩)) := by
          intro v hv
          refine ⟨ρR h *ᵥ v, hi ⟨v, hv, rfl⟩, ?_⟩
          rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one,
            Matrix.one_mulVec]
        have hidx' := hidx (hax_ne α hα l hl) (hiii.trans hii)
        rw [← hidx'] at hii
        exact hmapinv h _ _ (le_antisymm hii hiii)
    · -- the axis stabilizers act through `μ`
      intro α' hα'
      obtain ⟨α, hα, l, hl, rfl⟩ := axis_index blks hα'
      obtain ⟨M, hMcard, hM⟩ := hstab α hα
      have hm := hL.mpos α hα
      have hle := oo_add_le (aB blks) (mB blks) hα
      rw [hn] at hle
      have hlm : l * mB blks α + mB blks α ≤ aB blks α * mB blks α := by
        have := Nat.mul_le_mul_right (mB blks α) (show l + 1 ≤ aB blks α by omega)
        rw [add_mul, one_mul] at this
        exact this
      let Φ : Matrix (Fin (mB blks α)) (Fin (mB blks α)) (ZMod p) →
          Matrix (Fin (nB blks)) (Fin (nB blks)) (ZMod p) := fun μ c c' =>
        if hc : inBlock (bsB blks) (aaB blks α + l) c ∧ inBlock (bsB blks) (aaB blks α + l) c' then
          μ ⟨c - (oo (aB blks) (mB blks) α + l * mB blks α), by
            have := (inBlock_axis blks hα hl c).1 hc.1; omega⟩
            ⟨c' - (oo (aB blks) (mB blks) α + l * mB blks α), by
              have := (inBlock_axis blks hα hl c').1 hc.2; omega⟩
        else 0
      have hsub : {M' | ∃ h, (blockSub p (nB blks) (bsB blks) (aaB blks α + l)).map
          (Matrix.toLin' (ρR h)) = blockSub p (nB blks) (bsB blks) (aaB blks α + l) ∧
          M' = blockPart (bsB blks) (aaB blks α + l) (ρR h)} ⊆ Φ '' M := by
        rintro _ ⟨h, hfix, rfl⟩
        obtain ⟨β, hβ, hβmap, σ, hσ⟩ := hasm h α hα
        have hi := hP1' h α hα β hβ σ hσ l hl
        rw [hfix] at hi
        obtain ⟨hαβ, hlσ⟩ := aaB_inj blks hl (σ ⟨l, hl⟩).2 (hidx (hax_ne α hα l hl) hi)
        subst hαβ
        obtain ⟨π, μ, hμM, hequiv⟩ := hM h hβmap
        refine ⟨μ, hμM, ?_⟩
        set L0 : Fin (aB blks α) := ⟨l, hl⟩ with hL0
        have hσl : σ L0 = L0 := Fin.ext hlσ.symm
        -- the induced map on `A_α`
        let T : Tens p (aB blks α) (mB blks α) →ₗ[ZMod p] Tens p (aB blks α) (mB blks α) :=
          (restrE (aB blks) (mB blks) (nB blks) α).comp
            ((Matrix.toLin' (ρR h)).comp (locE (aB blks) (mB blks) (nB blks) α))
        have hT : ∀ Y, ρR h *ᵥ locE (aB blks) (mB blks) (nB blks) α Y =
            locE (aB blks) (mB blks) (nB blks) α (T Y) ∧
            (∀ l₁, (∀ l₀, l₀ ≠ l₁ → Y l₀ = 0) → ∀ l₀, l₀ ≠ σ l₁ → T Y l₀ = 0) ∧
            (InAug Y → InAug (T Y) ∧ (gL h : Vec p d →ₗ[ZMod p] Vec p d) (epsB p d blks α Y) -
              epsB p d blks α (T Y) ∈ spanVecs (decFp p) d vs) := by
          intro Y
          obtain ⟨Y', h1, h2, h3⟩ := hσ Y
          have hY' : T Y = Y' := by
            simp only [T, LinearMap.comp_apply, Matrix.toLin'_apply]
            rw [hloc h α α Y Y' h1, restrE_locE_self hn hα]
          rw [hY']
          exact ⟨hloc h α α Y Y' h1, h2, h3⟩
        have hlocinj : Function.Injective (locE (p := p) (aB blks) (mB blks) (nB blks) α) := by
          intro Y Z hYZ
          have := congrArg (restrE (aB blks) (mB blks) (nB blks) α) hYZ
          rwa [restrE_locE_self hn hα, restrE_locE_self hn hα] at this
        set v0 : Fin (mB blks α) → ZMod p := Pi.single ⟨0, hm⟩ 1
        have hv0 : v0 ≠ 0 := by
          intro h0
          have := congrFun h0 ⟨0, hm⟩
          simp [v0] at this
        -- other letters are not mapped to `L0`
        have hσne : ∀ l₂, l₂ ≠ L0 → σ l₂ ≠ L0 := by
          intro l₂ hl₂ hσ2
          set Y : Tens p (aB blks α) (mB blks α) := Pi.single l₂ v0
          have hTY := (hT Y).2.1 l₂ (fun l₀ hl₀ => by simp [Y, hl₀])
          have hmem : ρR h *ᵥ locE (aB blks) (mB blks) (nB blks) α Y ∈
              blockSub p (nB blks) (bsB blks) (aaB blks α + l) := by
            rw [(hT Y).1, hax α hα l hl]
            refine ⟨T Y, fun l₀ hl₀ => hTY l₀ (by rw [hσ2]; exact hl₀), rfl⟩
          rw [← hfix] at hmem
          obtain ⟨w, hw, hwe⟩ := hmem
          rw [Matrix.toLin'_apply] at hwe
          have hw' := hinj h hwe
          rw [hw', hax α hα l hl] at hw
          obtain ⟨Z, hZ, hZe⟩ := hw
          have := hlocinj hZe
          have h1 := congrFun this l₂
          rw [hZ l₂ hl₂] at h1
          simp [Y] at h1
          exact hv0 h1.symm
        -- the letters of the four-letter argument
        obtain ⟨l₂, hl₂a, hl₂b, -, -⟩ := exists_ne4 (hL.apos α hα) L0 (π.symm L0) L0 L0
        obtain ⟨x, hxa, hxb, hxc, hxd⟩ := exists_ne4 (hL.apos α hα) L0 (σ l₂) (π L0) (π l₂)
        have hY2 : ∀ v : Fin (mB blks α) → ZMod p,
            (Pi.single L0 v - Pi.single l₂ v : Tens p (aB blks α) (mB blks α)) (π.symm L0) =
              if π.symm L0 = L0 then v else 0 := by
          intro v
          have h2 : π.symm L0 ≠ l₂ := fun h => hl₂b (h ▸ rfl)
          by_cases h1 : π.symm L0 = L0
          · rw [ite_eq_left h1, Pi.sub_apply, h1, Pi.single_eq_same,
              Pi.single_eq_of_ne hl₂a.symm, sub_zero]
          · rw [ite_eq_right h1, Pi.sub_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2,
              sub_zero]
        have hgen' : ∀ v : Fin (mB blks α) → ZMod p,
            T (Pi.single L0 v) L0 = μ *ᵥ (if π.symm L0 = L0 then v else 0) := by
          intro v
          set Y : Tens p (aB blks α) (mB blks α) := Pi.single L0 v - Pi.single l₂ v
          have hY : InAug Y := inAug_single_sub L0 l₂ v
          obtain ⟨hTY, hgY⟩ := (hT Y).2.2 hY
          have hD : InAug (T Y - permTens π μ Y) := inAug_sub' hTY (inAug_permTens hY)
          have hεD : epsB p d blks α (T Y - permTens π μ Y) ∈ spanVecs (decFp p) d vs := by
            have := Submodule.sub_mem _ (hequiv Y hY) hgY
            rw [map_sub]
            convert this using 1
            abel
          have hconst := (hL.ker α hα _ hD).1 hεD
          have hsupp1 := (hT (Pi.single L0 v)).2.1 L0 (fun l₀ hl₀ => by simp [hl₀])
          have hsupp2 := (hT (Pi.single l₂ v)).2.1 l₂ (fun l₀ hl₀ => by simp [hl₀])
          have hTlin : T Y = T (Pi.single L0 v) - T (Pi.single l₂ v) := map_sub _ _ _
          have hP : ∀ j, permTens π μ Y j = μ *ᵥ Y (π.symm j) := fun j => rfl
          have hDx : (T Y - permTens π μ Y) x = 0 := by
            rw [Pi.sub_apply, hTlin, Pi.sub_apply, hsupp1 x (by rw [hσl]; exact hxa),
              hsupp2 x hxb, hP]
            have h1 : π.symm x ≠ L0 := fun h => hxc (by rw [← h]; simp)
            have h2 : π.symm x ≠ l₂ := fun h => hxd (by rw [← h]; simp)
            simp [Y, h1, h2]
          have hD0 : ∀ j, (T Y - permTens π μ Y) j = 0 := by
            intro j
            funext k
            rw [hconst k j x, hDx]
          have hL0eq := hD0 L0
          rw [Pi.sub_apply, hTlin, Pi.sub_apply, hsupp2 L0 (hσne l₂ hl₂a).symm, sub_zero, hP,
            sub_eq_zero] at hL0eq
          rw [hL0eq]
          congr 1
          exact hY2 v
        have hsuppL0 : ∀ v : Fin (mB blks α) → ZMod p,
            T (Pi.single L0 v) = Pi.single L0 (T (Pi.single L0 v) L0) := by
          intro v
          have hsupp1 := (hT (Pi.single L0 v)).2.1 L0 (fun l₀ hl₀ => by simp [hl₀])
          funext l₀
          by_cases h0 : l₀ = L0
          · subst h0; simp
          · rw [Pi.single_eq_of_ne h0, hsupp1 l₀ (by rw [hσl]; exact h0)]
        have hπ : π.symm L0 = L0 := by
          by_contra h1
          have hz : T (Pi.single L0 v0) = 0 := by
            rw [hsuppL0 v0, hgen' v0, ite_eq_right h1, Matrix.mulVec_zero, Pi.single_zero]
          have h3 := (hT (Pi.single L0 v0)).1
          rw [hz, map_zero, ← Matrix.mulVec_zero (ρR h)] at h3
          have h4 := hlocinj (hinj h (h3.trans (by rw [map_zero])))
          have := congrFun h4 L0
          simp at this
          exact hv0 this
        have hTL0 : ∀ v : Fin (mB blks α) → ZMod p, T (Pi.single L0 v) = Pi.single L0 (μ *ᵥ v) := by
          intro v
          rw [hsuppL0 v, hgen' v, ite_eq_left hπ]
        -- the matrix on the axis
        have hA : ∀ k : Fin (mB blks α),
            (oo (aB blks) (mB blks) α + l * mB blks α + k : ℕ) =
              oo (aB blks) (mB blks) α + finProdFinEquiv (L0, k) := by
          intro k
          rw [finProdFinEquiv_apply_val]
          simp only [hL0]
          ring
        have hlocv : ∀ (w : Fin (mB blks α) → ZMod p) (c : Fin (nB blks)) (k : Fin (mB blks α)),
            (c : ℕ) = oo (aB blks) (mB blks) α + l * mB blks α + k →
            locE (aB blks) (mB blks) (nB blks) α (Pi.single L0 w) c = w k := by
          intro w c k hck
          have hlt := (finProdFinEquiv (L0, k)).2
          rw [locE_apply, dite_eq_left ⟨by omega, by omega⟩]
          have e : (⟨(c : ℕ) - oo (aB blks) (mB blks) α, by omega⟩ : Fin (aB blks α * mB blks α)) =
              finProdFinEquiv (L0, k) := by
            ext
            simp only
            have := hA k
            omega
          rw [e, flattenT_apply']
          simp
        ext c c'
        simp only [Φ, blockPart]
        by_cases hc : inBlock (bsB blks) (aaB blks α + l) c ∧ inBlock (bsB blks) (aaB blks α + l) c'
        · rw [dite_eq_left hc, ite_eq_left hc]
          have hc1 := (inBlock_axis blks hα hl c).1 hc.1
          have hc2 := (inBlock_axis blks hα hl c').1 hc.2
          set k : Fin (mB blks α) := ⟨c - (oo (aB blks) (mB blks) α + l * mB blks α), by omega⟩
          set k' : Fin (mB blks α) := ⟨c' - (oo (aB blks) (mB blks) α + l * mB blks α), by omega⟩
          have hc' : (Pi.single c' 1 : Fin (nB blks) → ZMod p) =
              locE (aB blks) (mB blks) (nB blks) α (tsingle L0 k') := by
            rw [locE_tsingle _ _ hn hα]
            congr 1
            ext
            simp only
            rw [← hA k']
            simp [k']
            omega
          have := congrFun (congrArg (ρR h *ᵥ ·) hc') c
          rw [Matrix.mulVec_single_one, Matrix.col_apply, (hT _).1] at this
          rw [this]
          rw [show (tsingle L0 k' : Tens p (aB blks α) (mB blks α)) = Pi.single L0 (Pi.single k' 1)
            from rfl, hTL0, hlocv _ c k (by simp [k]; omega), Matrix.mulVec_single_one,
            Matrix.col_apply]
        · rw [dite_eq_right hc, ite_eq_right hc]
      calc Nat.card {M' | ∃ h, (blockSub p (nB blks) (bsB blks) (aaB blks α + l)).map
            (Matrix.toLin' (ρR h)) = blockSub p (nB blks) (bsB blks) (aaB blks α + l) ∧
            M' = blockPart (bsB blks) (aaB blks α + l) (ρR h)}
          ≤ Nat.card (Φ '' M) := Nat.card_mono (Set.toFinite _) hsub
        _ ≤ Nat.card M := Nat.card_image_le (Set.toFinite _)
        _ ≤ bnd := hMcard
  · -- the kernel
    intro g hg
    have hA : ρA g = 1 := by
      have := (Subgroup.mem_iInf.1 hg) ρA
      exact (Subgroup.mem_iInf.1 this) hρA
    simp only [presKer, Subgroup.mem_iInf]
    intro ρ' hρ'
    rw [homOnGens_eq' hρ' hgen]
    show (ρA g).submatrix _ _ = 1
    rw [hA]
    exact corner_one hc0

end GroupIso.W4Convert
