import GroupIso.Deg2.Basic

/-!
# Simple sections of extensions and of direct products

`transport:hereditary` and its proof of `transport:hereditary`, which combines the bounds
of the individual actions for the joint image (the extension argument of
`app:matrix-alternating-dominant`, `thm:alternating-dominant-actions`). For the bound `SimpleSectionBound` of
`Deg2/Basic.lean` (nonalternating nonabelian simple sections):

* `simpleSectionBound_extension`: if `B ⊴ A`, a simple section of `A` is a simple section of `B`
  or of `A/B`, so the bound passes to extensions;
* `simpleSectionBound_prod`: the bound passes to direct products;
* `simpleSectionBound_of_ker_le'`: the bound passes to images with larger kernels.

Used for `subst_hered` (`Deg2/R2/ConvSubstMain.lean`): the joint auxiliary image of the
substituted call is a quotient of a subgroup of the product of the old joint auxiliary image and
the joint image on the new auxiliary modules.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2

universe u

/-- **Simple sections of an extension** (`thm:alternating-dominant-actions`). If `B ⊴ A`, every simple section of
`A` is a simple section of `B` or of `A/B`; hence the bound passes to extensions. -/
theorem simpleSectionBound_extension {A : Type u} [Group A] {T : ℕ} (B : Subgroup A) [B.Normal]
    (hB : SimpleSectionBound B T) (hQ : SimpleSectionBound (A ⧸ B) T) :
    SimpleSectionBound A T := by
  intro S _ hsec hs hnc hna
  obtain ⟨J, π, hπ⟩ := hsec
  have hM : ((B.subgroupOf J).map π).Normal := (Subgroup.Normal.subgroupOf ‹_› J).map π hπ
  rcases hs.eq_bot_or_eq_top_of_normal ((B.subgroupOf J).map π) with hbot | htop
  · -- `J ∩ B` lies in the kernel: `S` is a section of `A/B`.
    let φ : J →* A ⧸ B := (QuotientGroup.mk' B).comp J.subtype
    have hker : φ.ker ≤ π.ker := by
      intro x hx
      have hxB : (x : A) ∈ B := by
        simpa [φ, QuotientGroup.eq_one_iff] using hx
      have : π x ∈ (B.subgroupOf J).map π := ⟨x, hxB, rfl⟩
      rw [hbot] at this
      exact this
    let g : φ.range →* S :=
      (QuotientGroup.lift φ.ker π hker).comp (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom
    have hg : Function.Surjective g := by
      intro y
      obtain ⟨x, rfl⟩ := hπ y
      refine ⟨(QuotientGroup.quotientKerEquivRange φ) (QuotientGroup.mk x), ?_⟩
      simp [g]
    exact hQ S ⟨φ.range, g, hg⟩ hs hnc hna
  · -- `J ∩ B` maps onto `S`: it is a section of `B`.
    let J₁ : Subgroup B := J.subgroupOf B
    let ι : J₁ →* J :=
      { toFun := fun x => ⟨(x : B), x.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hg : Function.Surjective (π.comp ι) := by
      intro y
      have : y ∈ (B.subgroupOf J).map π := by rw [htop]; trivial
      obtain ⟨x, hxB, rfl⟩ := this
      exact ⟨⟨⟨x, hxB⟩, x.2⟩, rfl⟩
    exact hB S ⟨J₁, π.comp ι, hg⟩ hs hnc hna

/-- **Simple sections of a direct product** (`thm:alternating-dominant-actions`). -/
theorem simpleSectionBound_prod {A B : Type u} [Group A] [Group B] {T : ℕ}
    (hA : SimpleSectionBound A T) (hB : SimpleSectionBound B T) :
    SimpleSectionBound (A × B) T := by
  let f : A × B →* A := MonoidHom.fst A B
  have hf : Function.Surjective f := fun a => ⟨(a, 1), rfl⟩
  have hker : SimpleSectionBound f.ker T := by
    let g : B →* f.ker :=
      { toFun := fun b => ⟨(1, b), rfl⟩
        map_one' := rfl
        map_mul' := fun _ _ => by ext <;> simp }
    refine hB.of_surjective g ?_
    rintro ⟨⟨a, b⟩, hab⟩
    have : a = 1 := hab
    subst this
    exact ⟨b, rfl⟩
  have hq : SimpleSectionBound ((A × B) ⧸ f.ker) T :=
    hA.of_surjective (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.toMonoidHom
      (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.surjective
  exact simpleSectionBound_extension f.ker hker hq

/-- Homomorphisms with nested kernels: simple sections of the second image are bounded when those
of the first are (the second image is a quotient of the first). -/
theorem simpleSectionBound_of_ker_le' {G A B : Type} [Group G] [Group A] [Group B]
    (α : G →* A) (β : G →* B) (hk : α.ker ≤ β.ker) {T : ℕ}
    (h : SimpleSectionBound α.range T) : SimpleSectionBound β.range T := by
  let φ : α.range →* β.range := (QuotientGroup.quotientKerEquivRange β).toMonoidHom.comp
    ((QuotientGroup.map α.ker β.ker (MonoidHom.id G) hk).comp
      (QuotientGroup.quotientKerEquivRange α).symm.toMonoidHom)
  refine h.of_surjective φ fun y => ?_
  obtain ⟨_, x, rfl⟩ := y
  refine ⟨⟨α x, x, rfl⟩, ?_⟩
  have e1 : (QuotientGroup.quotientKerEquivRange α).symm ⟨α x, x, rfl⟩ = (x : G ⧸ α.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e1]
  rfl

end GroupIso.Deg2.W3Convert
