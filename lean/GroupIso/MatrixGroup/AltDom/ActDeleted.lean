import GroupIso.MatrixGroup.AltDom.ActCEl

/-!
# `thm:alternating-dominant-actions`, item 2: an alternating block in block coordinates

`sec:matrix-alternating-dominant`, `app:matrix-alternating-realization` (the hypotheses of `app:matrix-alternating-realization`). The
local component `S` of an alternating block acts on `W = U/L ≅ X^{⊕ m}` with `X = U_a` the fully
deleted permutation module (item 1 of `thm:large-component`). In block
coordinates, the image of `S` acts faithfully on `F_p^{d_s}` as `U_a ⊗ F_p^m`
(`isDeletedSum_of_constituent`): the coordinate vectors of the copies of `X` give a basis of
`U/L`, and `ε(Y) = Σ_c Σ_k (π Y_{·c})_k · x_{c k}` is the presentation.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup
open Matrix

section Deleted

variable {p : ℕ} [Fact p.Prime] {d n0 : ℕ} {L U : Submodule (ZMod p) (Vec p d)}
  {e0 : Fin n0 → Vec p d}

theorem mem_constSub_iff {a : ℕ} (v : Fin a → ZMod p) :
    v ∈ constSub (ZMod p) a ↔ ∀ j j', v j = v j' := by
  unfold constSub
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨t, rfl⟩ j j'
    simp
  · intro h
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨0, funext fun j => j.elim0⟩
    · refine ⟨v ⟨0, ha⟩, funext fun j => ?_⟩
      simp [h j ⟨0, ha⟩]

theorem mem_augSub_iff {a : ℕ} (v : Fin a → ZMod p) :
    v ∈ augSub (ZMod p) a ↔ ∑ j, v j = 0 := by
  unfold augSub
  rw [LinearMap.mem_ker]
  simp

/-- **The image of an alternating local component in block coordinates is a deleted sum.** Let
`e0` be a basis of `U` modulo `L`, `φS` the action of `S` on `U/L` in these coordinates with kernel
`Ker`, and `U/L ≅ X^{⊕ M}` explicit coordinates on which `S` acts through `S/Ker` as the fully
deleted permutation module `X` of `Alt_a`, with `M n = n0`. Then the image of `S` acts on
`F_p^{n0}` as `U_a ⊗ F_p^M`. -/
theorem isDeletedSum_of_constituent (hb : LC.BasOK L U e0)
    {S Ker : Subgroup (GLin (ZMod p) (Vec p d))}
    (hSL : ∀ q ∈ S, ∀ l ∈ L, (q : Vec p d →ₗ[ZMod p] Vec p d) l ∈ L)
    (φS : S →* GLin (ZMod p) (Vec p n0))
    (hφS : ∀ (q : S) y, ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
      (LC.liftL e0 y) - LC.liftL e0 (((φS q : GLin (ZMod p) (Vec p n0)) :
        Vec p n0 →ₗ[ZMod p] Vec p n0) y) ∈ L)
    [hN : (Ker.subgroupOf S).Normal] (hker : φS.ker = Ker.subgroupOf S)
    {w : List (List FVec)}
    (hmem : ∀ c < coordM w, ∀ k < coordN w, coordVec (p := p) (d := d) w c k ∈ U)
    (hspan : L ⊔ Submodule.span (ZMod p)
      {v | ∃ c < coordM w, ∃ k < coordN w, coordVec (p := p) w c k = v} = U)
    (hcard : coordM w * coordN w = n0)
    (x : S →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)) (hx : CoordRep L S w x)
    (ρ : (S ⧸ Ker.subgroupOf S) →* (Vec p (coordN w) →ₗ[ZMod p] Vec p (coordN w)))
    (hρ : ∀ q : S, ρ (QuotientGroup.mk q) = Matrix.toLin' (x q)) {a : ℕ}
    (ι : (S ⧸ Ker.subgroupOf S) ≃* alternatingGroup (Fin a))
    (π : (Fin a → ZMod p) →ₗ[ZMod p] Vec p (coordN w))
    (hπon : (augSub (ZMod p) a).map π = ⊤)
    (hπker : augSub (ZMod p) a ⊓ LinearMap.ker π = augSub (ZMod p) a ⊓ constSub (ZMod p) a)
    (hπeq : ∀ s : S ⧸ Ker.subgroupOf S, ∀ v ∈ augSub (ZMod p) a,
      π (permLin (ZMod p) a (ι s : Equiv.Perm (Fin a)) v) = ρ s (π v)) :
    IsDeletedSum φS.range a := by
  classical
  -- block coordinates of the coordinate vectors
  have hcB : ∀ ck : Fin (coordM w) × Fin (coordN w), ∃ y, coordVec (p := p) (d := d) w ck.1 ck.2 -
      LC.liftL e0 y ∈ L := fun ck => hb.exists_coord (hmem _ ck.1.2 _ ck.2.2)
  choose cB hcBs using hcB
  -- `Λ λ = Σ λ_{ck} cB_{ck}` is bijective
  let Λ : (Fin (coordM w) × Fin (coordN w) → ZMod p) →ₗ[ZMod p] Vec p n0 := Fintype.linearCombination (ZMod p) cB
  have hΛ : ∀ l, Λ l = ∑ ck, l ck • cB ck := fun l => Fintype.linearCombination_apply _ _ _
  have hsurj : Function.Surjective Λ := by
    intro y
    have hy : LC.liftL e0 y ∈ U := hb.liftL_mem y
    rw [← hspan, Submodule.mem_sup] at hy
    obtain ⟨l, hl, v, hv, hlv⟩ := hy
    have hset : {v | ∃ c < coordM w, ∃ k < coordN w, coordVec (p := p) w c k = v} =
        Set.range (fun ck : Fin (coordM w) × Fin (coordN w) => coordVec (p := p) (d := d) w ck.1 ck.2) := by
      ext v
      constructor
      · rintro ⟨c, hc, k, hk, rfl⟩; exact ⟨(⟨c, hc⟩, ⟨k, hk⟩), rfl⟩
      · rintro ⟨ck, rfl⟩; exact ⟨ck.1, ck.1.2, ck.2, ck.2.2, rfl⟩
    rw [hset, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨μc, hμc⟩ := hv
    refine ⟨μc, (sub_eq_zero.1 (hb.indep _ ?_)).symm⟩
    have h1 : LC.liftL e0 (y - Λ μc) = l + ∑ ck, μc ck • (coordVec (p := p) (d := d) w ck.1 ck.2 -
        LC.liftL e0 (cB ck)) := by
      rw [map_sub, ← hlv, ← hμc, hΛ, map_sum]
      simp only [map_smul, smul_sub, Finset.sum_sub_distrib]
      abel
    rw [h1]
    exact L.add_mem hl (L.sum_mem fun ck _ => L.smul_mem _ (hcBs ck))
  have hinj : Function.Injective Λ := by
    have hf : Module.finrank (ZMod p) (Fin (coordM w) × Fin (coordN w) → ZMod p) =
        Module.finrank (ZMod p) (Vec p n0) := by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, hcard]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).2 hsurj
  -- the coefficients of a tensor and the presentation
  let colM : Fin (coordM w) → (Tens p a (coordM w) →ₗ[ZMod p] (Fin a → ZMod p)) := fun c =>
    LinearMap.pi fun j => (LinearMap.proj c : (Fin (coordM w) → ZMod p) →ₗ[ZMod p] ZMod p).comp
      (LinearMap.proj j : Tens p a (coordM w) →ₗ[ZMod p] (Fin (coordM w) → ZMod p))
  have hcolM : ∀ c Y, colM c Y = fun j => Y j c := fun c Y => rfl
  let coef : Tens p a (coordM w) →ₗ[ZMod p] (Fin (coordM w) × Fin (coordN w) → ZMod p) :=
    LinearMap.pi fun ck => (LinearMap.proj ck.2 : Vec p (coordN w) →ₗ[ZMod p] ZMod p).comp
      (π.comp (colM ck.1))
  have hcoef : ∀ Y ck, coef Y ck = π (fun j => Y j ck.1) ck.2 := fun Y ck => rfl
  let ε : Tens p a (coordM w) →ₗ[ZMod p] Vec p n0 := Λ.comp coef
  have hε : ∀ Y, ε Y = Λ (coef Y) := fun Y => rfl
  -- the letter action of the image
  let ι' : φS.range ≃* alternatingGroup (Fin a) :=
    (QuotientGroup.quotientKerEquivRange φS).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hker).trans ι)
  have hι' : ∀ q : S, ι' ⟨φS q, ⟨q, rfl⟩⟩ = ι (QuotientGroup.mk q) := by
    intro q
    have : (QuotientGroup.quotientKerEquivRange φS).symm ⟨φS q, ⟨q, rfl⟩⟩ =
        QuotientGroup.mk q := by
      rw [MulEquiv.symm_apply_eq]; rfl
    simp only [ι', MulEquiv.trans_apply, this, QuotientGroup.quotientMulEquivOfEq_mk]
  have hcolAug : ∀ Y : Tens p a (coordM w), InAug Y → ∀ c, (fun j => Y j c) ∈ augSub (ZMod p) a :=
    fun Y hY c => (mem_augSub_iff _).2 (hY c)
  -- the action of the image on the coordinate vectors
  have hact : ∀ (q : S) (ck : Fin (coordM w) × Fin (coordN w)), ((φS q : GLin (ZMod p) (Vec p n0)) :
      Vec p n0 →ₗ[ZMod p] Vec p n0) (cB ck) = ∑ l, x q l ck.2 • cB (ck.1, l) := by
    intro q ck
    apply sub_eq_zero.1
    apply hb.indep
    have hA := hφS q (cB ck)
    have hB := hSL q q.2 _ (hcBs ck)
    have hC := hx q ck.1 ck.1.2 ck.2
    have hD : ∑ l, x q l ck.2 • (coordVec (p := p) (d := d) w ck.1 l -
        LC.liftL e0 (cB (ck.1, l))) ∈ L :=
      L.sum_mem fun l _ => L.smul_mem _ (hcBs (ck.1, l))
    convert L.add_mem (L.add_mem (L.neg_mem (L.add_mem hA hB)) hC) hD using 1
    simp only [map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
    abel
  refine ⟨coordM w, ι', ε, ⟨fun _ _ => Submodule.mem_top, fun u _ => ?_, fun Y hY => ?_,
    fun h Y hY => ?_⟩⟩
  · -- onto
    obtain ⟨l, rfl⟩ := hsurj u
    have hz : ∀ c : Fin (coordM w), ∃ z ∈ augSub (ZMod p) a, π z = fun k => l (c, k) := by
      intro c
      have : (fun k => l (c, k)) ∈ (augSub (ZMod p) a).map π := by
        rw [hπon]; exact Submodule.mem_top
      obtain ⟨z, hz, hzl⟩ := this
      exact ⟨z, hz, hzl⟩
    choose z hzA hzl using hz
    refine ⟨fun j c => z c j, fun c => (mem_augSub_iff _).1 (hzA c), ?_⟩
    have : coef (fun j c => z c j) = l := by
      funext ck
      rw [hcoef]
      show π (z ck.1) ck.2 = l ck
      rw [hzl]
    rw [hε, this, sub_self]
    exact Submodule.zero_mem _
  · -- kernel
    rw [hε, Submodule.mem_bot, ← map_zero Λ]
    rw [show (Λ (coef Y) = Λ 0) ↔ coef Y = 0 from hinj.eq_iff]
    constructor
    · intro h0 c j j'
      have hc : (fun j => Y j c) ∈ augSub (ZMod p) a ⊓ LinearMap.ker π := by
        refine ⟨hcolAug Y hY c, ?_⟩
        show π (fun j => Y j c) = 0
        funext k
        have := congrFun h0 (c, k)
        rw [hcoef] at this
        exact this
      rw [hπker] at hc
      exact (mem_constSub_iff _).1 hc.2 j j'
    · intro hconst
      funext ck
      rw [hcoef]
      have hc : (fun j => Y j ck.1) ∈ augSub (ZMod p) a ⊓ constSub (ZMod p) a :=
        ⟨hcolAug Y hY ck.1, (mem_constSub_iff _).2 fun j j' => hconst ck.1 j j'⟩
      rw [← hπker] at hc
      have h0 : π (fun j => Y j ck.1) = 0 := hc.2
      rw [h0]
      rfl
  · -- equivariance
    obtain ⟨_, q, rfl⟩ := h
    rw [Submodule.mem_bot, sub_eq_zero]
    set σ : Equiv.Perm (Fin a) := (ι (QuotientGroup.mk q) : Equiv.Perm (Fin a)) with hσ
    have hσ' : ((alternatingGroup (Fin a)).subtype.comp ι'.toMonoidHom) ⟨φS q, ⟨q, rfl⟩⟩ = σ := by
      simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        MulEquiv.coe_toMonoidHom]
      rw [hι']
    rw [hσ']
    -- coefficients of the permuted tensor
    have hcol' : ∀ c, (fun j => permTens σ (1 : Matrix (Fin (coordM w)) (Fin (coordM w)) (ZMod p)) Y j c) =
        permLin (ZMod p) a σ (fun j => Y j c) := by
      intro c
      funext j
      simp [permTens, permLin, LinearMap.funLeft]
    have hcoef' : ∀ c l, coef (permTens σ 1 Y) (c, l) = ∑ k, x q l k * coef Y (c, k) := by
      intro c l
      rw [hcoef]
      simp only
      rw [hcol' c, hπeq _ _ (hcolAug Y hY c), hρ]
      simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, hcoef]
    show ((φS q : GLin (ZMod p) (Vec p n0)) : Vec p n0 →ₗ[ZMod p] Vec p n0) (Λ (coef Y)) =
      Λ (coef (permTens σ 1 Y))
    rw [hΛ, hΛ, map_sum]
    simp only [map_smul, hact, Finset.smul_sum, smul_smul]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcoef' c l, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm]

end Deleted

end GroupIso.W4AltDom
