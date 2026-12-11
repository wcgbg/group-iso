import GroupIso.MatrixGroup.CentralProduct

/-!
# The image of a product of quasisimple groups

Group theory for `GroupIso.Deg2.R2b.selected_index` (`lem:multiplicity-bound`, the index bound,
`lem:multiplicity-bound`, proof of `lem:multiplicity-bound`). All proved.

* `ker_le_center_of_range_ne_bot`, `quasisimple_range`: a nontrivial homomorphic image of a
  quasisimple group `T` is quasisimple, with central quotient isomorphic to `T/Z(T)` (`lem:multiplicity-bound`: `D/Z(D)` is the product of the simple central quotients of the selected
  factors; a proper normal subgroup of a quasisimple group is central).
* `factorQ π t`: the image of the `t`-th factor under `π : ∏_t N_t → G`; these images pairwise
  commute (`factorQ_commute`) and generate the image of `π` (`range_eq_iSup_factorQ`).
* `index_range_le`: if every `N_t` is quasisimple and the image `D` of `π` is normal in the finite
  group `G`, then `[G : D] ≤ r^r · ∏_t |Out(N_t/Z(N_t))| · |C_G(D)|`, the product over the `r`
  factors with nontrivial image (from `GroupIso.MatrixGroup.normaliser_index_le`).
-/

namespace GroupIso.Deg2.R2bIndex

open GroupIso.MatrixGroup

section Quasisimple

variable {T G H : Type*} [Group T] [Group G] [Group H]

/-- A homomorphism with nontrivial image from a quasisimple group has central kernel. -/
theorem ker_le_center_of_range_ne_bot (hT : IsQuasisimple T) (φ : T →* G) (hne : φ.range ≠ ⊥) :
    φ.ker ≤ Subgroup.center T := by
  refine hT.le_center_of_normal φ.normal_ker fun h => hne ?_
  rw [eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  have : x ∈ φ.ker := h ▸ Subgroup.mem_top x
  exact (Subgroup.mem_bot).2 ((MonoidHom.mem_ker).1 this)

/-- **The central quotients agree** (`lem:multiplicity-bound`): a surjection with central
kernel from a quasisimple group induces `T/Z(T) ≅ H/Z(H)`. An element whose image is central has
central commutators, and the commutator map with it is a homomorphism from the perfect group `T`
into `Z(T)`, hence trivial (the argument of
`GroupIso.MatrixGroup.LC.card_center_quot_eq_of_surj`). -/
noncomputable def centerQuotEquiv (hT : IsQuasisimple T) (f : T →* H) (hf : Function.Surjective f)
    (hker : f.ker ≤ Subgroup.center T) :
    T ⧸ Subgroup.center T ≃* H ⧸ Subgroup.center H := by
  let ψ := (QuotientGroup.mk' (Subgroup.center H)).comp f
  have hψs : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hf
  have hkerψ : ψ.ker = Subgroup.center T := by
    apply le_antisymm
    · intro x hx
      have hx' : f x ∈ Subgroup.center H := by
        rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff] at hx
        exact hx
      have hc : ∀ y, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center T := fun y => hker (by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
          ← Subgroup.mem_center_iff.1 hx' (f y)]
        group)
      let c : T →* Subgroup.center T :=
        { toFun := fun y => ⟨x * y * x⁻¹ * y⁻¹, hc y⟩
          map_one' := by ext; simp
          map_mul' := fun y z => by
            ext
            have hw := Subgroup.mem_center_iff.1 (hc z) y⁻¹
            simp only [Subgroup.coe_mul]
            calc x * (y * z) * x⁻¹ * (y * z)⁻¹ =
                x * y * x⁻¹ * ((x * z * x⁻¹ * z⁻¹) * y⁻¹) := by group
              _ = x * y * x⁻¹ * (y⁻¹ * (x * z * x⁻¹ * z⁻¹)) := by rw [hw]
              _ = x * y * x⁻¹ * y⁻¹ * (x * z * x⁻¹ * z⁻¹) := by group }
      have hle : commutator T ≤ c.ker := Group.Abelianization.commutator_le_ker c
      rw [hT.1] at hle
      rw [Subgroup.mem_center_iff]
      intro y
      have h1 : c y = 1 := hle (Subgroup.mem_top y)
      have h2 : x * y * x⁻¹ * y⁻¹ = 1 := congrArg Subtype.val h1
      have h3 : x * y = y * x := by
        calc x * y = x * y * x⁻¹ * y⁻¹ * (y * x) := by group
          _ = y * x := by rw [h2, one_mul]
      exact h3.symm
    · intro z hz
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Subgroup.map_center_le_center hf ⟨z, hz, rfl⟩
  exact (QuotientGroup.quotientMulEquivOfEq hkerψ.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψs)

/-- **A nontrivial image of a quasisimple group is quasisimple** (`lem:multiplicity-bound`),
with the same central quotient. -/
theorem quasisimple_range (hT : IsQuasisimple T) (φ : T →* G) (hne : φ.range ≠ ⊥) :
    IsQuasisimple φ.range ∧
      Nonempty (φ.range ⧸ Subgroup.center φ.range ≃* T ⧸ Subgroup.center T) := by
  have hker : φ.rangeRestrict.ker ≤ Subgroup.center T := by
    rw [MonoidHom.ker_rangeRestrict]
    exact ker_le_center_of_range_ne_bot hT φ hne
  let iso := centerQuotEquiv hT φ.rangeRestrict φ.rangeRestrict_surjective hker
  refine ⟨⟨?_, ?_⟩, ⟨iso.symm⟩⟩
  · have := congrArg (Subgroup.map φ.rangeRestrict) hT.1
    rw [_root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ φ.rangeRestrict_surjective] at this
    rw [_root_.commutator_def]
    exact this
  · have := hT.2
    exact iso.symm.isSimpleGroup

end Quasisimple

section Factors

variable {G : Type*} [Group G] {k : ℕ} {N : Fin k → Type*} [∀ t, Group (N t)]

/-- The image of the `t`-th factor of `∏_t N_t` under `π`. -/
def factorQ (π : ((t : Fin k) → N t) →* G) (t : Fin k) : Subgroup G :=
  (π.comp (MonoidHom.mulSingle N t)).range

/-- The images of different factors commute. -/
theorem factorQ_commute (π : ((t : Fin k) → N t) →* G) {t t' : Fin k} (h : t ≠ t') :
    ∀ x ∈ factorQ π t, ∀ y ∈ factorQ π t', x * y = y * x := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ((Pi.mulSingle_commute h x y).map π).eq

/-- The image of `π` is generated by the images of the factors. -/
theorem range_eq_iSup_factorQ (π : ((t : Fin k) → N t) →* G) :
    π.range = ⨆ t, factorQ π t := by
  have hcomm : Pairwise fun t t' => ∀ (x : N t) (y : N t'),
      Commute ((π.comp (MonoidHom.mulSingle N t)) x) ((π.comp (MonoidHom.mulSingle N t')) y) :=
    fun t t' h x y => (Pi.mulSingle_commute h x y).map π
  have hπ : MonoidHom.noncommPiCoprod (fun t => π.comp (MonoidHom.mulSingle N t)) hcomm = π :=
    MonoidHom.pi_ext fun t x => by simp
  have h := MonoidHom.noncommPiCoprod_range (fun t => π.comp (MonoidHom.mulSingle N t))
    (hcomm := hcomm)
  rw [hπ] at h
  exact h

open Classical in
/-- The factors with nontrivial image. -/
noncomputable def nontrivFactors (π : ((t : Fin k) → N t) →* G) : Finset (Fin k) :=
  Finset.univ.filter fun t => factorQ π t ≠ ⊥

theorem mem_nontrivFactors {π : ((t : Fin k) → N t) →* G} {t : Fin k} :
    t ∈ nontrivFactors π ↔ factorQ π t ≠ ⊥ := by
  classical
  simp [nontrivFactors]

/-- **The index of the image of a product of quasisimple groups** (`lem:multiplicity-bound`). If every
`N_t` is quasisimple and the image `D` of `π` is normal in the finite group `G`, then
`[G : D] ≤ r^r · ∏_t |Out(N_t/Z(N_t))| · |C_G(D)|`, the product over the `r` factors with nontrivial
image. The nontrivial images `Q_t` are quasisimple with `Q_t/Z(Q_t) ≅ N_t/Z(N_t)`
(`quasisimple_range`), commute pairwise and generate `D`, so
`GroupIso.MatrixGroup.normaliser_index_le` applies with `A₀ = G`. -/
theorem index_range_le [Finite G] (hN : ∀ t, IsQuasisimple (N t))
    (π : ((t : Fin k) → N t) →* G) (hnorm : ∀ a : G, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range) :
    π.range.index ≤ (nontrivFactors π).card ^ (nontrivFactors π).card *
      (∏ t ∈ nontrivFactors π, outCard (N t ⧸ Subgroup.center (N t))) *
      Nat.card {c : G // ∀ g ∈ π.range, c * g = g * c} := by
  classical
  set S := nontrivFactors π
  let e : Fin S.card ≃ S := S.equivFin.symm
  let Q : Fin S.card → Subgroup G := fun i => factorQ π (e i)
  have hS : ∀ i, factorQ π (e i) ≠ ⊥ := fun i => mem_nontrivFactors.1 (e i).2
  have hQ : ∀ i, IsQuasisimple (Q i) := fun i => (quasisimple_range (hN _) _ (hS i)).1
  have hcomm : ∀ i j, i ≠ j → ∀ x ∈ Q i, ∀ y ∈ Q j, x * y = y * x := fun i j hij =>
    factorQ_commute π fun h => hij (e.injective (Subtype.ext h))
  have hD : π.range = ⨆ i, Q i := by
    rw [range_eq_iSup_factorQ]
    apply le_antisymm
    · refine iSup_le fun t => ?_
      by_cases ht : t ∈ S
      · refine le_iSup_of_le (e.symm ⟨t, ht⟩) ?_
        show factorQ π t ≤ factorQ π (e (e.symm ⟨t, ht⟩))
        rw [e.apply_symm_apply]
      · have : factorQ π t = ⊥ := by
          by_contra h
          exact ht (mem_nontrivFactors.2 h)
        rw [this]
        exact bot_le
    · exact iSup_le fun i => le_iSup (fun t => factorQ π t) (e i : Fin k)
  have h := normaliser_index_le Q hQ hcomm π.range ⊤ hD le_top (fun a _ g hg => hnorm a g hg)
  rw [Subgroup.relIndex_top_right] at h
  refine h.trans (le_of_eq ?_)
  congr 2
  rw [← Finset.prod_coe_sort S]
  exact Fintype.prod_equiv e _ _ fun i => outCard_congr (quasisimple_range (hN _) _ (hS i)).2.some

end Factors

end GroupIso.Deg2.R2bIndex
