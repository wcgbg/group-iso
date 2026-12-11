import GroupIso.MatrixGroup.LC.LocalCoords

/-!
# `thm:large-component`, item 1: the preimage of the local component

`thm:large-component`, `app:matrix-group`: the local component `S_s ⊴ P_s` is represented by its full
preimage `Ŝ_s` in the block stabiliser. For a homomorphism `ψ : St → G'` (the block
homomorphism, with kernel `K`) and `S ≤ ψ(St)`:

* `spre ψ S`: the preimage of `S`, as a subgroup of the ambient group;
* `spre_normal`, `spre_relIndex`, `spre_quasisimpleMod`: normality, index and quasisimplicity
  pass to the preimage;
* `spre_eq_of_lifts`: listed lifts of generators of `S`, together with `K`, generate the
  preimage.

All proved.
-/

namespace GroupIso.MatrixGroup.LC

section Pre

variable {G G' : Type*} [Group G] [Group G'] {St K : Subgroup G} (ψ : St →* G')
  (S : Subgroup G')

/-- The preimage of `S` under `ψ`, as a subgroup of `G`. -/
def spre : Subgroup G := (S.comap ψ).map St.subtype

variable {ψ S}

theorem spre_le : spre ψ S ≤ St := by rintro _ ⟨x, -, rfl⟩; exact x.2

theorem mem_spre {g : G} : g ∈ spre ψ S ↔ ∃ h : g ∈ St, ψ ⟨g, h⟩ ∈ S := by
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
  · rintro ⟨h, hg⟩; exact ⟨⟨g, h⟩, hg, rfl⟩

theorem spre_subgroupOf : (spre ψ S).subgroupOf St = S.comap ψ := by
  ext x
  rw [Subgroup.mem_subgroupOf]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [this] at hy
  · intro hx; exact ⟨x, hx, rfl⟩

theorem K_le_spre (hKer : ψ.ker = K.subgroupOf St) (hKSt : K ≤ St) : K ≤ spre ψ S := by
  intro k hk
  refine mem_spre.2 ⟨hKSt hk, ?_⟩
  have : ψ ⟨k, hKSt hk⟩ = 1 := by
    rw [← MonoidHom.mem_ker, hKer, Subgroup.mem_subgroupOf]; exact hk
  rw [this]; exact S.one_mem

theorem spre_normal (hN : (S.subgroupOf ψ.range).Normal) :
    ((spre ψ S).subgroupOf St).Normal := by
  rw [spre_subgroupOf]
  refine ⟨fun x hx g => ?_⟩
  rw [Subgroup.mem_comap] at hx ⊢
  have := hN.conj_mem ⟨ψ x, x, rfl⟩ (by rw [Subgroup.mem_subgroupOf]; exact hx) ⟨ψ g, g, rfl⟩
  rw [Subgroup.mem_subgroupOf] at this
  simpa using this

theorem spre_relIndex : (spre ψ S).relIndex St = S.relIndex ψ.range := by
  rw [Subgroup.relIndex, spre_subgroupOf, Subgroup.relIndex]
  have h : S.comap ψ = (S.subgroupOf ψ.range).comap ψ.rangeRestrict := by
    ext x; simp [Subgroup.mem_subgroupOf]
  rw [h, Subgroup.index_comap_of_surjective _ ψ.rangeRestrict_surjective]

/-- The induced map from the preimage onto `S`. -/
def spreHom : spre ψ S →* S where
  toFun a := ⟨ψ ⟨a, spre_le a.2⟩, (mem_spre.1 a.2).2⟩
  map_one' := Subtype.ext ψ.map_one
  map_mul' a b := Subtype.ext (ψ.map_mul ⟨a, spre_le a.2⟩ ⟨b, spre_le b.2⟩)

theorem spreHom_surjective (hSP : S ≤ ψ.range) :
    Function.Surjective (spreHom (ψ := ψ) (S := S)) := by
  rintro ⟨s, hs⟩
  obtain ⟨x, hx⟩ := hSP hs
  refine ⟨⟨x, mem_spre.2 ⟨x.2, by simpa [hx] using hs⟩⟩, ?_⟩
  ext; simp [spreHom, hx]

theorem spreHom_ker (hKer : ψ.ker = K.subgroupOf St) :
    (spreHom (ψ := ψ) (S := S)).ker = K.subgroupOf (spre ψ S) := by
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  have : spreHom (ψ := ψ) (S := S) a = 1 ↔ ψ ⟨a, spre_le a.2⟩ = 1 := by
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  rw [this, ← MonoidHom.mem_ker, hKer, Subgroup.mem_subgroupOf]

/-- The preimage modulo the kernel is isomorphic to `S`. -/
noncomputable def spreEquiv [(K.subgroupOf (spre ψ S)).Normal] (hSP : S ≤ ψ.range)
    (hKer : ψ.ker = K.subgroupOf St) : spre ψ S ⧸ K.subgroupOf (spre ψ S) ≃* S :=
  (QuotientGroup.quotientMulEquivOfEq (spreHom_ker hKer).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (spreHom_surjective hSP))

theorem spreEquiv_mk [(K.subgroupOf (spre ψ S)).Normal] (hSP : S ≤ ψ.range)
    (hKer : ψ.ker = K.subgroupOf St) (a : spre ψ S) :
    (spreEquiv hSP hKer (QuotientGroup.mk a) : G') = ψ ⟨a, spre_le a.2⟩ := rfl

theorem spre_kernel_normal (hKer : ψ.ker = K.subgroupOf St) :
    (K.subgroupOf (spre ψ S)).Normal := by
  refine ⟨fun k hk a => ?_⟩
  rw [Subgroup.mem_subgroupOf] at hk ⊢
  have hk' : ψ ⟨k, spre_le k.2⟩ = 1 := by
    rw [← MonoidHom.mem_ker, hKer, Subgroup.mem_subgroupOf]; exact hk
  have h1 : ψ ⟨(a : G) * k * (a : G)⁻¹, spre_le (a * k * a⁻¹).2⟩ = 1 := by
    have : (⟨(a : G) * k * (a : G)⁻¹, spre_le (a * k * a⁻¹).2⟩ : St) =
        ⟨a, spre_le a.2⟩ * ⟨k, spre_le k.2⟩ * (⟨a, spre_le a.2⟩ : St)⁻¹ := rfl
    rw [this, map_mul, map_mul, hk']; simp
  rw [← MonoidHom.mem_ker, hKer, Subgroup.mem_subgroupOf] at h1
  exact h1

/-- **The local component modulo the block kernel is quasisimple.** -/
theorem spre_quasisimpleMod (hq : IsQuasisimple S) (hSP : S ≤ ψ.range)
    (hKer : ψ.ker = K.subgroupOf St) (hKSt : K ≤ St) : IsQuasisimpleMod (spre ψ S) K := by
  have hN := spre_kernel_normal (S := S) hKer
  exact ⟨K_le_spre hKer hKSt, hN, isQuasisimple_of_mulEquiv (spreEquiv hSP hKer).symm hq⟩

end Pre

/-! ### Lifts of generators -/

section Lifts

variable {p d ds : ℕ} {St K : Subgroup (GLin (ZMod p) (Vec p d))}
  {ψ : St →* GLin (ZMod p) (Vec p ds)}

/-- **The listed lifts generate the preimage** (`app:matrix-group`): if each listed lift lies in
`St` and maps to the corresponding listed generator of `S = ⟨ys⟩`, then the lifts and the kernel
`K` generate the preimage of `S`. -/
theorem spre_eq_of_lifts (hKer : ψ.ker = K.subgroupOf St) (hKSt : K ≤ St) (gs ys : List FMat)
    (hlen : gs.length = ys.length)
    (hl : ∀ j (hj : j < ys.length), ∃ (g : GLin (ZMod p) (Vec p d)) (hg : g ∈ St),
      (g : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d (gs.getD j []) ∧
      ((ψ ⟨g, hg⟩ : GLin (ZMod p) (Vec p ds)) : Vec p ds →ₗ[ZMod p] Vec p ds) =
        matLin p ds ys[j]) :
    matGroup p d gs ⊔ K = spre ψ (matGroup p ds ys) := by
  have hgen : ∀ x : GLin (ZMod p) (Vec p d), ∀ M ∈ gs,
      (x : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M →
      ∃ hx : x ∈ St, ψ ⟨x, hx⟩ ∈ matGroup p ds ys := by
    intro x M hM hxM
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hM
    obtain ⟨g, hg, hg1, hg2⟩ := hl j (hlen ▸ hj)
    have hxg : x = g := Units.ext (hxM.trans ((List.getD_eq_getElem _ _ hj).symm ▸ hg1.symm))
    subst hxg
    exact ⟨hg, Subgroup.subset_closure ⟨_, List.getElem_mem _, hg2⟩⟩
  apply le_antisymm
  · refine sup_le ((Subgroup.closure_le _).2 ?_) (K_le_spre hKer hKSt)
    rintro x ⟨M, hM, hxM⟩
    obtain ⟨hx, hψ⟩ := hgen x M hM hxM
    exact mem_spre.2 ⟨hx, hψ⟩
  · intro x hx
    obtain ⟨hxSt, hψx⟩ := mem_spre.1 hx
    set T : Subgroup St := (matGroup p d gs ⊔ K).subgroupOf St
    have hST : matGroup p ds ys ≤ T.map ψ := by
      refine (Subgroup.closure_le _).2 ?_
      rintro y ⟨M, hM, hyM⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hM
      obtain ⟨g, hg, hg1, hg2⟩ := hl j hj
      have hgM : g ∈ matGroup p d gs := Subgroup.subset_closure
        ⟨gs.getD j [], by rw [List.getD_eq_getElem _ _ (hlen ▸ hj)]; exact List.getElem_mem _, hg1⟩
      exact ⟨⟨g, hg⟩, Subgroup.mem_subgroupOf.2 (Subgroup.mem_sup_left hgM),
        Units.ext (hg2.trans hyM.symm)⟩
    obtain ⟨t, ht, hte⟩ := hST hψx
    have hker : t⁻¹ * ⟨x, hxSt⟩ ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hte, inv_mul_cancel]
    rw [hKer] at hker
    have hker' := Subgroup.mem_subgroupOf.1 hker
    have ht' := Subgroup.mem_subgroupOf.1 ht
    have : x = (t : GLin (ZMod p) (Vec p d)) *
        ((t⁻¹ * ⟨x, hxSt⟩ : St) : GLin (ZMod p) (Vec p d)) := by
      simp
    rw [this]
    exact Subgroup.mul_mem _ ht' (Subgroup.mem_sup_right hker')

end Lifts

end GroupIso.MatrixGroup.LC
