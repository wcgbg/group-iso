import GroupIso.Deg2.R2.ConvRBGeom

/-!
# The conversion: simple sections of the image of a group on a factor with a block system

The extension argument of the proof of `thm:alternating-dominant-actions` for the image of a group `Γ ≤ GL(V)` on an invariant subspace `J` that maps
isomorphically onto a layer `V'/F` of a flag, whose blocks `B_α ⊇ F` are permuted by `Γ`: the
image is an extension of the block permutation image (a subgroup of `Sym(k)`) by a subgroup of
the product of the block images `P_α = Stab_Γ(B_α)/Ker_α`.

* `sectionBound_pi`: the section bound passes to finite products.
* `BlockSys`: the hypotheses on the block system.
* `blockPerm`: the permutation action of `Γ` on the blocks.
* `fixJ`: the elements of `Γ` fixing `J` pointwise.
* `sectionBound_fixJ`: the section bound for `Γ / fixJ`.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.MatrixGroup

universe u

/-! ### Finite products -/

/-- `∀ α : Fin (k + 1), P α ≃* P 0 × ∀ α : Fin k, P α.succ`. -/
def piFinSuccEquiv {k : ℕ} (P : Fin (k + 1) → Type*) [∀ α, Group (P α)] :
    (∀ α, P α) ≃* P 0 × ∀ α : Fin k, P α.succ where
  toFun f := (f 0, fun α => f α.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv f := Fin.cons_self_tail f
  right_inv x := by
    obtain ⟨a, g⟩ := x
    simp
  map_mul' _ _ := rfl

theorem sectionBound_mono {G : Type*} [Group G] {T T' : ℕ} (h : SectionBound G T)
    (hT : T ≤ T') : SectionBound G T' :=
  fun J N _ hs hna => (h J N hs hna).trans hT

/-- **The section bound passes to finite products.** -/
theorem sectionBound_pi {T : ℕ} : ∀ (k : ℕ) (P : Fin k → Type u) [∀ α, Group (P α)],
    (∀ α, SectionBound (P α) T) → SectionBound (∀ α, P α) T
  | 0, P, _, _ => by
    intro J N _ hs _
    exfalso
    have : Subsingleton (∀ α : Fin 0, P α) := ⟨fun a b => funext fun α => α.elim0⟩
    obtain ⟨a, b, hab⟩ := hs.toNontrivial.exists_pair_ne
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    exact hab (by rw [Subsingleton.elim x y])
  | k + 1, P, _, h =>
    (SectionBound.prod (h 0) (sectionBound_pi k (fun α => P α.succ) fun α => h α.succ)).congr
      (piFinSuccEquiv P).symm

/-! ### Block systems -/

section Blocks

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- **A block system** of `Γ` modulo `F`: the blocks `B_α` properly contain `F`, are independent
modulo `F`, and are permuted by `Γ`. -/
structure BlockSys (Γ : Subgroup (GLin K V)) (F : Submodule K V) {k : ℕ}
    (Bk : Fin k → Submodule K V) : Prop where
  lt : ∀ α, F < Bk α
  indep : ∀ α, Bk α ⊓ (F ⊔ ⨆ (β : Fin k) (_ : β ≠ α), Bk β) = F
  perm : ∀ g ∈ Γ, ∀ α, ∃ β, (Bk α).map (g : V →ₗ[K] V) = Bk β

variable {Γ : Subgroup (GLin K V)} {F : Submodule K V} {k : ℕ} {Bk : Fin k → Submodule K V}

theorem BlockSys.inj (h : BlockSys Γ F Bk) {α β : Fin k} (he : Bk α = Bk β) : α = β := by
  by_contra hne
  have hle : Bk α ≤ F ⊔ ⨆ (γ : Fin k) (_ : γ ≠ α), Bk γ :=
    le_sup_of_le_right (le_iSup₂_of_le β (Ne.symm hne) he.le)
  have h1 := h.indep α
  rw [inf_eq_left.2 hle] at h1
  exact (h.lt α).ne h1.symm

/-- The image of the block `α` under `g ∈ Γ`. -/
noncomputable def BlockSys.img (h : BlockSys Γ F Bk) (g : Γ) (α : Fin k) : Fin k :=
  (h.perm g g.2 α).choose

theorem BlockSys.img_spec (h : BlockSys Γ F Bk) (g : Γ) (α : Fin k) :
    (Bk α).map ((g : GLin K V) : V →ₗ[K] V) = Bk (h.img g α) :=
  (h.perm g g.2 α).choose_spec

theorem BlockSys.img_one (h : BlockSys Γ F Bk) (α : Fin k) : h.img 1 α = α := by
  apply h.inj
  rw [← h.img_spec]
  exact map_one_eq _

theorem BlockSys.img_mul (h : BlockSys Γ F Bk) (g g' : Γ) (α : Fin k) :
    h.img (g * g') α = h.img g (h.img g' α) := by
  apply h.inj
  rw [← h.img_spec, ← h.img_spec, ← h.img_spec]
  exact map_mul_eq _ _ _

/-- **The permutation action of `Γ` on the blocks.** -/
noncomputable def BlockSys.perm' (h : BlockSys Γ F Bk) : Γ →* Equiv.Perm (Fin k) where
  toFun g :=
    { toFun := h.img g
      invFun := h.img g⁻¹
      left_inv := fun α => by rw [← h.img_mul, inv_mul_cancel, h.img_one]
      right_inv := fun α => by rw [← h.img_mul, mul_inv_cancel, h.img_one] }
  map_one' := Equiv.ext fun α => h.img_one α
  map_mul' g g' := Equiv.ext fun α => h.img_mul g g' α

theorem BlockSys.mem_ker_perm' (h : BlockSys Γ F Bk) {g : Γ} (hg : g ∈ h.perm'.ker) (α : Fin k) :
    (Bk α).map ((g : GLin K V) : V →ₗ[K] V) = Bk α := by
  rw [h.img_spec]
  have := congrArg (fun σ : Equiv.Perm (Fin k) => σ α) (MonoidHom.mem_ker.1 hg)
  exact congrArg Bk this

/-- The elements of `Γ` fixing every vector of `J`. -/
def fixJ (Γ : Subgroup (GLin K V)) (J : Submodule K V) : Subgroup Γ := (fixSub J).subgroupOf Γ

theorem mem_fixJ {J : Submodule K V} {g : Γ} :
    g ∈ fixJ Γ J ↔ ∀ v ∈ J, ((g : GLin K V) : V →ₗ[K] V) v = v := Iff.rfl

theorem fixJ_normal {J : Submodule K V}
    (hJ : ∀ g ∈ Γ, ∀ v ∈ J, (g : V →ₗ[K] V) v ∈ J) : (fixJ Γ J).Normal := by
  constructor
  intro x hx g v hv
  have hv' : (((g⁻¹ : Γ) : GLin K V) : V →ₗ[K] V) v ∈ J := hJ _ (g⁻¹).2 v hv
  have hx' : (((x : Γ) : GLin K V) : V →ₗ[K] V) ((((g⁻¹ : Γ) : GLin K V) : V →ₗ[K] V) v) =
      (((g⁻¹ : Γ) : GLin K V) : V →ₗ[K] V) v := hx _ hv'
  show (((g * x * g⁻¹ : Γ) : GLin K V) : V →ₗ[K] V) v = v
  rw [Subgroup.coe_mul, Subgroup.coe_mul, glin_mul_apply, glin_mul_apply, hx',
    ← glin_mul_apply, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, glin_one_apply]

/-- **The extension argument for a factor with a block system** (`thm:alternating-dominant-actions`). Let `J` be
a `Γ`-invariant subspace with `J ∩ F = 0` and `J = Σ_α (J ∩ B_α)`, where `F ⊔ (J ∩ B_α) = B_α`
for a block system `B_α` of `Γ` modulo the invariant subspace `F`. If the block images
`P_α = Stab_Γ(B_α)/Ker_α` and `Sym(k)` satisfy the section bound `T`, so does the image
`Γ / fixJ` of `Γ` on `J`. -/
theorem sectionBound_fixJ {T : ℕ} (hBS : BlockSys Γ F Bk) {J : Submodule K V}
    (hJinv : ∀ g ∈ Γ, ∀ v ∈ J, (g : V →ₗ[K] V) v ∈ J)
    (hFinv : ∀ g ∈ Γ, F.map (g : V →ₗ[K] V) = F) (hdisj : J ⊓ F = ⊥)
    (hW : ∀ α, F ⊔ (J ⊓ Bk α) = Bk α) (hJsum : J ≤ ⨆ α, (J ⊓ Bk α))
    (hP : ∀ α, ∃ _ : ((blockKer Γ F (Bk α)).subgroupOf (stabSub Γ (Bk α))).Normal,
      SectionBound (stabSub Γ (Bk α) ⧸ (blockKer Γ F (Bk α)).subgroupOf (stabSub Γ (Bk α))) T)
    (hperm : 3 ^ k ≤ T) :
    ∃ _ : (fixJ Γ J).Normal, SectionBound (Γ ⧸ fixJ Γ J) T := by
  classical
  have hN : (fixJ Γ J).Normal := fixJ_normal hJinv
  refine ⟨hN, ?_⟩
  set ψ := hBS.perm' with hψ
  -- elements fixing `J` fix every block
  have hle1 : fixJ Γ J ≤ ψ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    refine Equiv.ext fun α => ?_
    show hBS.img g α = α
    apply hBS.inj
    rw [← hBS.img_spec, ← hW α, Submodule.map_sup, hFinv _ g.2]
    congr 1
    refine le_antisymm ?_ fun v hv => ⟨v, hv, mem_fixJ.1 hg v hv.1⟩
    rintro _ ⟨v, hv, rfl⟩
    have hg' := mem_fixJ.1 hg
    rw [hg' v hv.1]
    exact hv
  -- the quotient by the block kernel
  have hQ : SectionBound ((Γ ⧸ fixJ Γ J) ⧸ ψ.ker.map (QuotientGroup.mk' (fixJ Γ J))) T := by
    have e₁ := QuotientGroup.quotientQuotientEquivQuotient (fixJ Γ J) ψ.ker hle1
    have e₂ := QuotientGroup.quotientKerEquivRange ψ
    exact (sectionBound_mono ((sectionBound_perm k).subgroup ψ.range) hperm).congr
      (e₁.trans e₂).symm
  -- the block kernel modulo the kernel on `J`
  choose hNα hSBα using hP
  let _ := hNα
  let incl : ∀ α, ψ.ker →* stabSub Γ (Bk α) := fun α =>
    { toFun := fun x => ⟨((x : Γ) : GLin K V), (x : Γ).2, hBS.mem_ker_perm' x.2 α⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let χ : ψ.ker →* ∀ α, (stabSub Γ (Bk α) ⧸ (blockKer Γ F (Bk α)).subgroupOf (stabSub Γ (Bk α))) :=
    MonoidHom.pi fun α => (QuotientGroup.mk' _).comp (incl α)
  have hχ : SectionBound χ.range T :=
    (sectionBound_pi k _ hSBα).subgroup χ.range
  have hker : ∀ x ∈ χ.ker, ((x : Γ) : Γ) ∈ fixJ Γ J := by
    intro x hx
    have hxα : ∀ α, ((x : Γ) : GLin K V) ∈ blockKer Γ F (Bk α) := by
      intro α
      have := congrFun (MonoidHom.mem_ker.1 hx) α
      simp only [χ, MonoidHom.pi_apply, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        Pi.one_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at this
      exact this
    have hfixW : ∀ α, ∀ w ∈ J ⊓ Bk α, (((x : Γ) : GLin K V) : V →ₗ[K] V) w = w := by
      intro α w hw
      have h1 := (hxα α).2.2.2 w hw.2
      have h2 : (((x : Γ) : GLin K V) : V →ₗ[K] V) w - w ∈ J :=
        J.sub_mem (hJinv _ (x : Γ).2 w hw.1) hw.1
      have : (((x : Γ) : GLin K V) : V →ₗ[K] V) w - w ∈ J ⊓ F := ⟨h2, h1⟩
      rw [hdisj, Submodule.mem_bot, sub_eq_zero] at this
      exact this
    have hsup : (⨆ α, (J ⊓ Bk α)) ≤
        LinearMap.ker ((((x : Γ) : GLin K V) : V →ₗ[K] V) - LinearMap.id) :=
      iSup_le fun α w hw => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hfixW α w hw, sub_self]
    intro v hv
    have := hsup (hJsum hv)
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this
  let θ : ψ.ker →* ψ.ker.map (QuotientGroup.mk' (fixJ Γ J)) :=
    ((QuotientGroup.mk' (fixJ Γ J)).comp ψ.ker.subtype).codRestrict _ fun x =>
      ⟨x, x.2, rfl⟩
  have hθ : χ.ker ≤ θ.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    show (QuotientGroup.mk' (fixJ Γ J)) (x : Γ) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hker x hx
  let θ' := QuotientGroup.lift χ.ker θ hθ
  have hθ' : Function.Surjective θ' := by
    rintro ⟨_, ⟨y, hy, rfl⟩⟩
    exact ⟨QuotientGroup.mk ⟨y, hy⟩, rfl⟩
  have hB : SectionBound (ψ.ker.map (QuotientGroup.mk' (fixJ Γ J))) T :=
    (hχ.congr (QuotientGroup.quotientKerEquivRange χ).symm).of_surjective θ' hθ'
  have hBn : (ψ.ker.map (QuotientGroup.mk' (fixJ Γ J))).Normal :=
    (MonoidHom.normal_ker ψ).map _ (QuotientGroup.mk'_surjective _)
  exact SectionBound.extension _ hB hQ

end Blocks

end GroupIso.Deg2.W3Convert
