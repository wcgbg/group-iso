import GroupIso.Deg2.R2b.StructSel

/-!
# The structural part of `transport:joint-core`: an irreducible module moved by `D`

`transport:joint-core` (the proof of `transport:joint-core`). Let `U ≤ F_p^d` be an `H`-invariant
subspace, irreducible under `H`, on which the selected product `D` acts nontrivially (a kept
active factor). This file shows that `U`, as a module for `D`, is a direct sum of natural or dual
modules of the classical groups `T_t` of `GroupIso.Deg2.R2bStruct.selT`, through an additive
isomorphism (`block_equiv`):

* `layer_exists` (Jordan–Hölder for a submodule): `U` is a complement of `V_j` in `V_{j+1}` for
  a layer `V_{j+1}/V_j` of the invariant composition flag of `thm:group-1`.
* `layer_selected`: every block of that layer lies in the support of a selected factor. Otherwise
  `D` (normal in `H`) acts trivially on one block, hence on all blocks of the layer (`H` permutes
  them transitively), hence on `U`.
* `layerMap`: the multiplicity coordinates of the blocks of the layer give an isomorphism onto
  `V_{j+1}` modulo `V_j` (`layerMap_indep`, `layerMap_span`).
* `exists_coordEquiv`, `coordEquiv_comm`: an isomorphism of `U` with the coordinates, compatible
  with every element of `D`.
* `block_equiv`: composing with the natural coordinates of item 4 and the links
  (`chain_rel`, `twistEquiv`), `U ≅ ⊕ X_{t}` or duals, additively, compatibly with `D → ∏_t T_t`.

Everything here is proved.
-/

namespace GroupIso.Deg2.R2bStruct

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCLink GroupIso.MatrixGroup.LC Matrix

noncomputable section

/-! ### Coordinates modulo a subspace -/

section Generic

variable {K V X Y : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]

/-- **Coordinates of a complement.** If `U` is a complement of `L` in `U'`, and `Λ : Y → V` maps
injectively modulo `L` onto `U'` modulo `L`, then `X ≅ U` (through `ι`) is isomorphic to `Y`, with
`Λ(e v) ≡ ι v` modulo `L`. -/
theorem exists_coordEquiv (L U' U : Submodule K V) (hUL : U ⊓ L = ⊥) (hLU : L ⊔ U = U')
    (Λ : Y →ₗ[K] V) (hΛ : ∀ y, Λ y ∈ L → y = 0) (hΛU : L ⊔ LinearMap.range Λ = U')
    (ι : X →ₗ[K] V) (hι : Function.Injective ι) (hιU : LinearMap.range ι = U) :
    ∃ e : X ≃ₗ[K] Y, ∀ v, Λ (e v) - ι v ∈ L := by
  have h1 : Function.Injective (L.mkQ ∘ₗ ι) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hv
    have : ι v ∈ U ⊓ L := ⟨hιU ▸ LinearMap.mem_range_self ι v, hv⟩
    rw [hUL, Submodule.mem_bot] at this
    exact (Submodule.mem_bot K).2 (hι (this.trans (map_zero ι).symm))
  have h2 : Function.Injective (L.mkQ ∘ₗ Λ) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hy
    exact (Submodule.mem_bot K).2 (hΛ y hy)
  have hmap : ∀ W : Submodule K V, (L ⊔ W).map L.mkQ = W.map L.mkQ := fun W => by
    rw [Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  have h3 : LinearMap.range (L.mkQ ∘ₗ ι) = LinearMap.range (L.mkQ ∘ₗ Λ) := by
    have e1 : U.map L.mkQ = U'.map L.mkQ := by rw [← hLU, hmap]
    have e2 : (LinearMap.range Λ).map L.mkQ = U'.map L.mkQ := by rw [← hΛU, hmap]
    rw [LinearMap.range_comp, LinearMap.range_comp, hιU, e1, e2]
  refine ⟨(LinearEquiv.ofInjective _ h1).trans ((LinearEquiv.ofEq _ _ h3).trans
    (LinearEquiv.ofInjective _ h2).symm), fun v => ?_⟩
  set z : LinearMap.range (L.mkQ ∘ₗ Λ) :=
    LinearEquiv.ofEq _ _ h3 (LinearEquiv.ofInjective _ h1 v) with hz
  have hz' : (L.mkQ ∘ₗ Λ) ((LinearEquiv.ofInjective _ h2).symm z) = (L.mkQ ∘ₗ ι) v := by
    have := congrArg Subtype.val ((LinearEquiv.ofInjective _ h2).apply_symm_apply z)
    rw [LinearEquiv.ofInjective_apply] at this
    rw [this, hz]
    rfl
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply] at hz'
  rw [← Submodule.Quotient.eq]
  exact hz'

/-- **The isomorphism of `exists_coordEquiv` is compatible with the actions**: if `g` preserves
`L`, `M` is the action of `g` on `X` (through `ι`) and `A` its action on `Y` modulo `L` (through
`Λ`), then `e ∘ M = A ∘ e`. -/
theorem coordEquiv_comm (L : Submodule K V) (Λ : Y →ₗ[K] V) (hΛ : ∀ y, Λ y ∈ L → y = 0)
    (ι : X →ₗ[K] V) (e : X ≃ₗ[K] Y) (he : ∀ v, Λ (e v) - ι v ∈ L) (g : V →ₗ[K] V)
    (hgL : ∀ l ∈ L, g l ∈ L) (M : X → X) (hM : ∀ v, ι (M v) = g (ι v)) (A : Y → Y)
    (hA : ∀ y, Λ (A y) - g (Λ y) ∈ L) (v : X) : e (M v) = A (e v) := by
  have ha : Λ (A (e v)) - ι (M v) ∈ L := by
    have : Λ (A (e v)) - ι (M v) = (Λ (A (e v)) - g (Λ (e v))) + g (Λ (e v) - ι v) := by
      rw [map_sub, hM]; abel
    rw [this]
    exact L.add_mem (hA _) (hgL _ (he v))
  have hb := he (M v)
  have := L.sub_mem ha hb
  rw [sub_sub_sub_cancel_right, ← map_sub] at this
  exact (sub_eq_zero.1 (hΛ _ this)).symm

end Generic

/-! ### The layer of an irreducible invariant subspace -/

section Layer

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- **An irreducible invariant subspace is a complement in a layer of the flag**
(Jordan–Hölder, `transport:joint-core`: a kept factor is isomorphic to a layer of the flag of
`thm:group-1`). -/
theorem layer_exists (hS : FlagOut.Spec p d o H) (U : Submodule (ZMod p) (Vec p d))
    (hUinv : IsInvariant H U)
    (hUirr : ∀ W ≤ U, IsInvariant H W → W = ⊥ ∨ W = U) (hU0 : U ≠ ⊥) :
    ∃ j < FlagOut.len o, U ⊓ FlagOut.flag p d o j = ⊥ ∧
      FlagOut.flag p d o j ⊔ U = FlagOut.flag p d o (j + 1) := by
  classical
  have hF := hS.isFlag
  have hlen : 0 < FlagOut.len o := by
    by_contra h0
    have htop := hF.top
    rw [show FlagOut.len o = 0 by omega, hF.zero] at htop
    exact hU0 (eq_bot_iff.2 (htop ▸ le_top))
  have hex : ∃ j, U ⊓ FlagOut.flag p d o (j + 1) ≠ ⊥ :=
    ⟨FlagOut.len o - 1, by rw [Nat.sub_add_cancel hlen, hF.top, inf_top_eq]; exact hU0⟩
  set j := Nat.find hex with hjdef
  have hj := Nat.find_spec hex
  have hjle : j ≤ FlagOut.len o - 1 := Nat.find_min' hex
    (by rw [Nat.sub_add_cancel hlen, hF.top, inf_top_eq]; exact hU0)
  have hjlt : j < FlagOut.len o := by omega
  have hinv : ∀ i ≤ FlagOut.len o, IsInvariant H (FlagOut.flag p d o i) := hF.invariant
  have hUle : U ≤ FlagOut.flag p d o (j + 1) := by
    have hI : IsInvariant H (U ⊓ FlagOut.flag p d o (j + 1)) := fun h hh v hv =>
      ⟨hUinv h hh v hv.1, hinv (j + 1) (by omega) h hh v hv.2⟩
    rcases hUirr _ inf_le_left hI with h | h
    · exact absurd h hj
    · rw [← h]; exact inf_le_right
  have hUL : U ⊓ FlagOut.flag p d o j = ⊥ := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0, hF.zero, inf_bot_eq]
    · have := Nat.find_min hex (show j - 1 < j by omega)
      rw [Nat.sub_add_cancel hpos] at this
      exact not_not.1 this
  refine ⟨j, hjlt, hUL, ?_⟩
  have hirr := (hF.irreducible j hjlt).2
  have hI : IsInvariant H (FlagOut.flag p d o j ⊔ U) := by
    intro h hh v hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup (hinv j hjlt.le h hh a ha) (hUinv h hh b hb)
  rcases hirr _ hI le_sup_left
    (sup_le (hF.irreducible j hjlt).1.le hUle) with h | h
  · exfalso
    apply hU0
    rw [← inf_eq_left.2 (h ▸ le_sup_right : U ≤ FlagOut.flag p d o j), hUL]
  · exact h

/-- The block `(j, a)` of the layer `j` is one of the blocks `W_s`. -/
theorem exists_blockIdx {j a : ℕ} (hj : j < FlagOut.len o) (ha : a < FlagOut.nblocks o j) :
    ∃ s < FlagOut.t o, (FlagOut.blockIdx o).getD s (0, 0) = (j, a) := by
  have hmem : (j, a) ∈ FlagOut.blockIdx o := by
    unfold FlagOut.blockIdx
    simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    exact ⟨j, hj, a, ha, rfl, rfl⟩
  obtain ⟨s, hs, hsj⟩ := List.mem_iff_getElem.1 hmem
  exact ⟨s, hs, by rw [List.getD_eq_getElem _ _ hs, hsj]⟩

variable {comp : LargeCompOut} {c₀ Cs : ℕ}

omit [Fact p.Prime] in
theorem flag_L_of {s j a : ℕ} (hsj : (FlagOut.blockIdx o).getD s (0, 0) = (j, a)) :
    FlagOut.L p d o s = FlagOut.flag p d o j := by
  unfold FlagOut.L; rw [hsj]

omit [Fact p.Prime] in
theorem flag_U_of {s j a : ℕ} (hsj : (FlagOut.blockIdx o).getD s (0, 0) = (j, a)) :
    FlagOut.U p d o s = FlagOut.block p d o j a := by
  unfold FlagOut.U; rw [hsj]

/-- **Every block of the layer of a kept factor lies in a selected support** (`transport:joint-core`: `U|_D` has no trivial constituent). If `D` acted trivially on one block, it would act
trivially on every block of the layer (`D` is normal and `H` permutes the blocks transitively),
hence on `U`. -/
theorem layer_selected (hS : FlagOut.Spec p d o H) (hcomp : LargeCompSpec H o c₀ Cs comp)
    (U : Submodule (ZMod p) (Vec p d)) (hUinv : IsInvariant H U) {j : ℕ}
    (hj : j < FlagOut.len o) (hUL : U ⊓ FlagOut.flag p d o j = ⊥)
    (hLU : FlagOut.flag p d o j ⊔ U = FlagOut.flag p d o (j + 1))
    (hmov : ∃ g ∈ selD H comp, ∃ v ∈ U, (g : Vec p d →ₗ[ZMod p] Vec p d) v ≠ v) {s a : ℕ} (hs : s < FlagOut.t o)
    (hsj : (FlagOut.blockIdx o).getD s (0, 0) = (j, a)) :
    ∃ t, s ∈ (selF H o comp Cs t).1 := by
  by_contra hno
  simp only [not_exists] at hno
  have hF := hS.isFlag
  have ha : a < FlagOut.nblocks o j := by
    have := (blockIdx_getD o s hs).2; rw [hsj] at this; exact this
  have hDK : selD H comp ≤ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
    rw [selD_eq Cs hcomp]
    refine sup_le (flag_opc_le_blockKer H o hS s hs) (iSup₂_le fun f hf => iSup_le fun hsel => ?_)
    obtain ⟨t, rfl⟩ := exists_selF Cs hf hsel
    exact not_not.1 (mt (hcomp.item2.supp _ hf s hs).2 (hno t))
  rw [flag_L_of hsj, flag_U_of hsj] at hDK
  have hinvj := hF.invariant j hj.le
  have hblock : ∀ g ∈ selD H comp, ∀ b : Fin (FlagOut.nblocks o j),
      ∀ u ∈ FlagOut.block p d o j b,
        (g : Vec p d →ₗ[ZMod p] Vec p d) u - u ∈ FlagOut.flag p d o j := by
    intro g hg b u hu
    obtain ⟨h, hh, hhb⟩ := hS.transitive j hj ⟨a, ha⟩ b
    have hhb' : (FlagOut.block p d o j a).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
        FlagOut.block p d o j b := hhb
    rw [← hhb'] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    have hg' : h⁻¹ * g * h ∈ selD H comp := by
      have := hcomp.item3.normal h⁻¹ (H.inv_mem hh) g hg
      rwa [inv_inv] at this
    have hk := (hDK hg').2.2.2 u' hu'
    have e : (g : Vec p d →ₗ[ZMod p] Vec p d) ((h : Vec p d →ₗ[ZMod p] Vec p d) u') -
        (h : Vec p d →ₗ[ZMod p] Vec p d) u' = (h : Vec p d →ₗ[ZMod p] Vec p d)
          (((h⁻¹ * g * h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) u' - u') := by
      rw [map_sub, glin_mul_apply, glin_mul_apply, glin_apply_inv_apply]
    rw [e]
    exact hinvj h hh _ hk
  have hall : ∀ g ∈ selD H comp, ∀ u ∈ FlagOut.flag p d o (j + 1),
      (g : Vec p d →ₗ[ZMod p] Vec p d) u - u ∈ FlagOut.flag p d o j := by
    intro g hg
    have hgH := selD_le Cs hcomp hg
    let Sg : Submodule (ZMod p) (Vec p d) :=
      (FlagOut.flag p d o j).comap ((g : Vec p d →ₗ[ZMod p] Vec p d) - LinearMap.id)
    have hle : FlagOut.flag p d o (j + 1) ≤ Sg := by
      rw [← (hS.decomp j hj).2.1]
      refine sup_le (fun u hu => ?_) (iSup_le fun b u hu => ?_)
      · show (g : Vec p d →ₗ[ZMod p] Vec p d) u - u ∈ FlagOut.flag p d o j
        exact Submodule.sub_mem _ (hinvj g hgH u hu) hu
      · exact hblock g hg b u hu
    intro u hu
    exact hle hu
  obtain ⟨g, hg, v, hv, hne⟩ := hmov
  apply hne
  have h1 := hall g hg v (hLU ▸ Submodule.mem_sup_right hv)
  have h2 : (g : Vec p d →ₗ[ZMod p] Vec p d) v - v ∈ U :=
    Submodule.sub_mem _ (hUinv g (selD_le Cs hcomp hg) v hv) hv
  have : (g : Vec p d →ₗ[ZMod p] Vec p d) v - v ∈ U ⊓ FlagOut.flag p d o j := ⟨h2, h1⟩
  rw [hUL, Submodule.mem_bot] at this
  exact sub_eq_zero.1 this

end Layer

/-! ### The multiplicity coordinates of a layer -/

section LayerMap

variable {p d : ℕ} (nb : ℕ) (w : Fin nb → List (List FVec))

/-- The copies of the blocks of a layer: a block `a` and a copy `c < m_a`. -/
abbrev LIdx : Type := Σ a : Fin nb, Fin (coordM (w a))

/-- The coordinates of a layer: one vector of `F_p^{n_a}` per copy. -/
abbrev LY (p : ℕ) : Type := (σ : LIdx nb w) → Fin (coordN (w σ.1)) → ZMod p

/-- The map `y ↦ Σ_{a, c, k} y_{a,c,k} w_{a,c,k}` from the coordinates of a layer to `F_p^d`. -/
def layerMap : LY nb w p →ₗ[ZMod p] Vec p d where
  toFun y := ∑ σ : LIdx nb w, ∑ k : Fin (coordN (w σ.1)),
    y σ k • coordVec (p := p) (d := d) (w σ.1) σ.2 k
  map_add' y y' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c y := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

theorem layerMap_apply (y : LY nb w p) :
    layerMap (d := d) nb w y = ∑ σ : LIdx nb w, ∑ k : Fin (coordN (w σ.1)),
      y σ k • coordVec (p := p) (d := d) (w σ.1) σ.2 k := rfl

variable {nb w}

/-- The block part of `layerMap` is the lift of the coordinates of that block. -/
theorem layer_block_sum (y : LY nb w p) (a : Fin nb) :
    ∑ c : Fin (coordM (w a)), ∑ k : Fin (coordN (w a)),
        y ⟨a, c⟩ k • coordVec (p := p) (d := d) (w a) c k =
      LC.liftL (allCoord (p := p) (d := d) (w a))
        (fun i => y ⟨a, (finProdFinEquiv.symm i).1⟩ (finProdFinEquiv.symm i).2) := by
  rw [LC.liftL_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [allCoord]
  rw [Equiv.symm_apply_apply]

theorem layerMap_eq_sum (y : LY nb w p) :
    layerMap (d := d) nb w y = ∑ a : Fin nb,
      LC.liftL (allCoord (p := p) (d := d) (w a))
        (fun i => y ⟨a, (finProdFinEquiv.symm i).1⟩ (finProdFinEquiv.symm i).2) := by
  rw [layerMap_apply, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun a _ => layer_block_sum y a

variable {L U' : Submodule (ZMod p) (Vec p d)} {Y : Fin nb → Submodule (ZMod p) (Vec p d)}

/-- **The coordinates of a layer are independent modulo `V_j`.** -/
theorem layerMap_indep (hdec : IsDecompRel L U' Y)
    (hbas : ∀ a, LC.BasOK L (Y a) (allCoord (p := p) (d := d) (w a))) (y : LY nb w p)
    (hy : layerMap (d := d) nb w y ∈ L) : y = 0 := by
  classical
  set z : Fin nb → Vec p d := fun a => LC.liftL (allCoord (p := p) (d := d) (w a))
    (fun i => y ⟨a, (finProdFinEquiv.symm i).1⟩ (finProdFinEquiv.symm i).2) with hz
  have hsum : layerMap (d := d) nb w y = ∑ a, z a := layerMap_eq_sum y
  have hzY : ∀ a, z a ∈ Y a := fun a => (hbas a).liftL_mem _
  have hzL : ∀ a, z a ∈ L := by
    intro a
    have e : z a = layerMap (d := d) nb w y - ∑ b ∈ Finset.univ.erase a, z b := by
      rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]; abel
    have hmem : z a ∈ L ⊔ ⨆ (b : Fin nb) (_ : b ≠ a), Y b := by
      rw [e]
      refine Submodule.sub_mem _ (Submodule.mem_sup_left hy)
        (Submodule.sum_mem _ fun b hb => Submodule.mem_sup_right ?_)
      exact Submodule.mem_iSup_of_mem b
        (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hb) (hzY b))
    have := hdec.2.2 a
    rw [← this]
    exact ⟨hzY a, hmem⟩
  funext σ k
  have h0 := (hbas σ.1).indep _ (hzL σ.1)
  have := congrFun h0 (finProdFinEquiv (σ.2, k))
  rw [Equiv.symm_apply_apply] at this
  exact this

/-- **The coordinates of a layer span it modulo `V_j`.** -/
theorem layerMap_span (hdec : IsDecompRel L U' Y)
    (hbas : ∀ a, LC.BasOK L (Y a) (allCoord (p := p) (d := d) (w a))) :
    L ⊔ LinearMap.range (layerMap (d := d) nb w) = U' := by
  classical
  have hLU' : L ≤ U' := hdec.2.1 ▸ le_sup_left
  apply le_antisymm
  · refine sup_le hLU' ?_
    rintro _ ⟨y, rfl⟩
    rw [layerMap_eq_sum]
    exact Submodule.sum_mem _ fun a _ => (hdec.1 a).2 ((hbas a).liftL_mem _)
  · rw [← hdec.2.1]
    refine sup_le le_sup_left (iSup_le fun a => ?_)
    rw [← (hbas a).span]
    refine sup_le le_sup_left (le_sup_of_le_right (Submodule.span_le.2 ?_))
    rintro _ ⟨i, rfl⟩
    obtain ⟨⟨c, k₀⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hv : allCoord (p := p) (d := d) (w a) (finProdFinEquiv (c, k₀)) =
        coordVec (p := p) (d := d) (w a) c k₀ := by
      unfold allCoord; rw [Equiv.symm_apply_apply]
    rw [hv]
    refine ⟨Pi.single (⟨a, c⟩ : LIdx nb w) (Pi.single k₀ 1), ?_⟩
    rw [layerMap_apply, Finset.sum_eq_single (⟨a, c⟩ : LIdx nb w)]
    · rw [Finset.sum_eq_single k₀]
      · rw [Pi.single_eq_same, Pi.single_eq_same, one_smul]
      · intro k _ hk; rw [Pi.single_eq_same, Pi.single_eq_of_ne hk, zero_smul]
      · simp
    · intro σ _ hσ
      rw [Pi.single_eq_of_ne hσ]
      simp
    · simp

end LayerMap

/-! ### The action on the coordinates -/

section Action

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- `Σ_l (x y)_l v_l - g(Σ_k y_k v_k) = -Σ_k y_k (g v_k - Σ_l x_{lk} v_l)`. -/
theorem sum_mulVec_smul {n : ℕ} (x : Matrix (Fin n) (Fin n) R) (y : Fin n → R) (v : Fin n → M)
    (g : M →ₗ[R] M) :
    ∑ l, (x *ᵥ y) l • v l - g (∑ k, y k • v k) =
      -∑ k, y k • (g (v k) - ∑ l, x l k • v l) := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, map_sum, map_smul, smul_sub,
    Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, neg_sub]
  congr 1
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]

end Action

section Main

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}
  {comp : LargeCompOut} {c₀ : ℕ} (Cs : ℕ)

/-- The coordinate map `y ↦ ξ y` of item 4, as an additive map. -/
def coordMapAdd (poly : List ℕ) (a n : ℕ) (ξ : FMat) :
    (Fin n → ZMod p) →+ (Fin a → (coordField p poly).K) where
  toFun := coordMap poly a n ξ
  map_zero' := by
    funext i
    simp [coordMap, Matrix.mulVec, dotProduct]
  map_add' y y' := by
    unfold coordMap
    rw [← Matrix.mulVec_add]
    congr 1
    funext k
    simp

/-- **The action of `D` on the coordinates of a layer**: the matrices `x_s(g)` of `CoordRep` on
every copy, modulo `V_j`. -/
theorem layerMap_comm {j nb : ℕ} (sb : Fin nb → ℕ) (g : GLin (ZMod p) (Vec p d))
    (hL : ∀ a, FlagOut.L p d o (sb a) = FlagOut.flag p d o j)
    (hx : ∀ a, CoordRep (FlagOut.L p d o (sb a)) (localS H o comp.1 (sb a)) (wOf comp (sb a))
      (xs H o comp (sb a)))
    (hg : ∀ a, g ∈ localS H o comp.1 (sb a)) (y : LY nb (fun a => wOf comp (sb a)) p) :
    layerMap (d := d) nb (fun a => wOf comp (sb a))
        (fun σ => xs H o comp (sb σ.1) ⟨g, hg σ.1⟩ *ᵥ y σ) -
      (g : Vec p d →ₗ[ZMod p] Vec p d) (layerMap (d := d) nb (fun a => wOf comp (sb a)) y) ∈
        FlagOut.flag p d o j := by
  rw [layerMap_apply, layerMap_apply, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun σ _ => ?_
  rw [sum_mulVec_smul]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
  have := hx σ.1 ⟨g, hg σ.1⟩ σ.2 σ.2.2 k
  rw [hL] at this
  exact this

/-- **A kept factor is a sum of natural and dual modules of the selected classical groups**
(the structural part of `transport:joint-core`). Let `U ≤ F_p^d` be
invariant and irreducible under `H`, moved by `D`, and `ι : F_p^{n_U} ≅ U`. There are copies
`s < m` with factors `fac s` and alternatives `dual s`, and an additive isomorphism `e` of
`F_p^{n_U}` with `⊕_s K_{fac s}^{a_{fac s}}`, such that whenever `M` is the matrix of `g ∈ D` on
`U` (through `ι`), `e` carries `M` to the natural or dual action of `Ξ(g) ∈ ∏_t T_t`. -/
theorem block_equiv (hS : FlagOut.Spec p d o H) (hcomp : LargeCompSpec H o c₀ Cs comp)
    (U : Submodule (ZMod p) (Vec p d)) (hUinv : IsInvariant H U)
    (hUirr : ∀ W ≤ U, IsInvariant H W → W = ⊥ ∨ W = U)
    (hmov : ∃ g ∈ selD H comp, ∃ v ∈ U, (g : Vec p d →ₗ[ZMod p] Vec p d) v ≠ v)
    {nU : ℕ} (ι : (Fin nU → ZMod p) →ₗ[ZMod p] Vec p d) (hι : Function.Injective ι)
    (hιU : LinearMap.range ι = U) :
    ∃ (m : ℕ) (fac : Fin m → Fin (selK H o comp Cs)) (dual : Fin m → Bool)
      (e : (Fin nU → ZMod p) ≃+
        ((s : Fin m) → Fin (selN H o comp Cs (fac s)) → (selFd H o comp Cs (fac s)).K)),
      ∀ (g : selD H comp) (M : Matrix (Fin nU) (Fin nU) (ZMod p)),
        (∀ v, ι (M *ᵥ v) = ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (ι v)) →
        ∀ v, e (M *ᵥ v) = fun s => natM (dual s)
          ((Ξ H o comp Cs g (fac s) : selT H o comp Cs (fac s)) :
            GL (Fin (selN H o comp Cs (fac s))) (selFd H o comp Cs (fac s)).K) *ᵥ e v s := by
  classical
  have hU0 : U ≠ ⊥ := by
    obtain ⟨g, -, v, hv, hne⟩ := hmov
    rintro rfl
    rw [Submodule.mem_bot] at hv
    subst hv
    exact hne (map_zero _)
  obtain ⟨j, hj, hUL, hLU⟩ := layer_exists hS U hUinv hUirr hU0
  have hblk : ∀ a : Fin (FlagOut.nblocks o j), ∃ s < FlagOut.t o,
      (FlagOut.blockIdx o).getD s (0, 0) = (j, a.1) := fun a => exists_blockIdx hj a.2
  choose sb hsbt hsb using hblk
  have hsel : ∀ a, ∃ t, sb a ∈ (selF H o comp Cs t).1 := fun a =>
    layer_selected hS hcomp U hUinv hj hUL hLU hmov (hsbt a) (hsb a)
  choose ta hta using hsel
  have hch := fun a => chain_rel Cs hS hcomp (ta a) (hta a)
  choose σa δa Pa Sa hPS hSP hrel using hch
  have hY : IsDecompRel (FlagOut.flag p d o j) (FlagOut.flag p d o (j + 1))
      (fun a : Fin (FlagOut.nblocks o j) => FlagOut.block p d o j a) := hS.decomp j hj
  have hL : ∀ a : Fin (FlagOut.nblocks o j), FlagOut.L p d o (sb a) = FlagOut.flag p d o j :=
    fun a => flag_L_of (hsb a)
  have hbas : ∀ a : Fin (FlagOut.nblocks o j), LC.BasOK (FlagOut.flag p d o j) (FlagOut.block p d o j a)
      (allCoord (p := p) (d := d) (wOf comp (sb a))) := by
    intro a
    have hco := (xs_sel Cs hcomp (ta a) (hta a)).2
    have hLU' := (flag_U_le H o hS (sb a) (hsbt a)).1.le
    have hdim : FlagOut.dim p d o (sb a) = Module.finrank (ZMod p) (FlagOut.block p d o j a) -
        Module.finrank (ZMod p) (FlagOut.flag p d o j) := by
      unfold FlagOut.dim; rw [flag_L_of (hsb a), flag_U_of (hsb a)]
    rw [flag_L_of (hsb a), flag_U_of (hsb a)] at hco hLU'
    exact allCoord_basOK hco hLU' hdim
  obtain ⟨e₁, he₁⟩ := exists_coordEquiv (FlagOut.flag p d o j) (FlagOut.flag p d o (j + 1)) U
    hUL hLU (layerMap (d := d) _ (fun a => wOf comp (sb a))) (layerMap_indep hY hbas)
    (layerMap_span hY hbas) ι hι hιU
  -- the natural coordinates of each block, followed by the link to the first block
  have hnat := fun a => natRep_sel Cs hS hcomp (ta a) (hta a)
  let E : (a : Fin (FlagOut.nblocks o j)) → (Fin (coordN (wOf comp (sb a))) → ZMod p) ≃+
      (Fin (selN H o comp Cs (ta a)) → (selFd H o comp Cs (ta a)).K) := fun a =>
    (AddEquiv.ofBijective (coordMapAdd (polyOf comp (sb a)) (aOf comp (sb a))
      (coordN (wOf comp (sb a))) (ξOf comp (sb a))) (hnat a).bij).trans
      (twistEquiv (σa a) (hPS a) (hSP a)).symm
  have hE : ∀ a (g : selD H comp) (y : Fin (coordN (wOf comp (sb a))) → ZMod p),
      E a (xs H o comp (sb a) ⟨g, selD_le_localS Cs hS hcomp (hsbt a) g.2⟩ *ᵥ y) =
        natM (δa a) (ρD H o comp (s0 H o comp Cs (ta a)) g) *ᵥ E a y := by
    intro a g y
    show (twistEquiv (σa a) (hPS a) (hSP a)).symm (coordMap _ _ _ _ _) =
      natM (δa a) _ *ᵥ (twistEquiv (σa a) (hPS a) (hSP a)).symm (coordMap _ _ _ _ _)
    rw [(hnat a).spec (xs_sel Cs hcomp (ta a) (hta a)).1,
      ← ρD_eq H o comp (selD_le_localS Cs hS hcomp (hsbt a))]
    exact twistEquiv_symm_mulVec (σa a) (δa a) (hPS a) (hSP a) (hrel a g) _
  -- reindexing the copies
  let Sig := LIdx (FlagOut.nblocks o j) (fun a => wOf comp (sb a))
  obtain ⟨m, ⟨eqv⟩⟩ : ∃ m, Nonempty (Fin m ≃ Sig) := ⟨_, ⟨(Fintype.equivFin Sig).symm⟩⟩
  let P : Sig → Type := fun σ => Fin (selN H o comp Cs (ta σ.1)) → (selFd H o comp Cs (ta σ.1)).K
  let e₂ : LY (FlagOut.nblocks o j) (fun a => wOf comp (sb a)) p ≃+ ((σ : Sig) → P σ) :=
    AddEquiv.piCongrRight fun σ => E σ.1
  let e₃ : ((σ : Sig) → P σ) ≃+ ((s : Fin m) → P (eqv s)) :=
    AddEquiv.mk' (Equiv.piCongrLeft P eqv).symm fun x y => by
      funext s
      simp only [Equiv.piCongrLeft_symm_apply, Pi.add_apply]
  refine ⟨m, fun s => ta (eqv s).1, fun s => δa (eqv s).1,
    e₁.toAddEquiv.trans (e₂.trans e₃), fun g M hM v => ?_⟩
  have hgL : ∀ l ∈ FlagOut.flag p d o j,
      ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) l ∈
      FlagOut.flag p d o j := hS.isFlag.invariant j hj.le g (selD_le Cs hcomp g.2)
  have hA := layerMap_comm (o := o) sb (g : GLin (ZMod p) (Vec p d)) hL
    (fun a => (xs_sel Cs hcomp (ta a) (hta a)).1)
    (fun a => selD_le_localS Cs hS hcomp (hsbt a) g.2)
  have hc := coordEquiv_comm (FlagOut.flag p d o j)
    (layerMap (d := d) (FlagOut.nblocks o j) (fun a => wOf comp (sb a)))
    (layerMap_indep hY hbas) ι e₁ he₁
    ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) hgL
    (fun v => M *ᵥ v) hM _ hA v
  funext s
  show e₃ (e₂ (e₁ (M *ᵥ v))) s = _
  rw [hc]
  exact hE (eqv s).1 g _

end Main

end

end GroupIso.Deg2.R2bStruct
