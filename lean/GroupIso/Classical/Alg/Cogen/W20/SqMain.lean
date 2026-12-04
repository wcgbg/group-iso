import GroupIso.Classical.Alg.Cogen.W20.SqQuot
import GroupIso.Classical.Alg.Cogen.W20.SqKill

/-!
# One square component of a special linear factor: maps from the dual of `A_ρ`

A helper for `W17Cogen.envCoverK_fqOut_square` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. For the single component `V^δ ⊗ V^δ` of a special linear factor in
characteristic two (`sqJ`, field data `SqData`), `D(A_ρ)` maps to `M` as required by `EnvCovM`
(`envCovM_sq`). The maps (`family:representation-reduction`: identity maps on the nontrivial injectives):

* `f ↦ piT E_kl (fK f)` (the identity of the injective `T`, `family:general-linear-symplectic-unitary-tensor-squares`);
* `f ↦ P + Pᵀ`, `P = piS E_kk (fK f)` (the map `x = 1 + τ` on the injective `T/A`, whose kernel
  is the socle `Γ/A`, of natural type). This deviates from the paper, which uses the identity of
  `T/A` (`family:representation-reduction`): the Lean target `M` has no summand `T/A`, so `T/A` is mapped to
  `T` by `x`, whose kernel `Γ/A` is spanned by type images, as the specification allows;
* the coordinates of a section of the twisted part (`exists_twistedMaps`; identity maps of the
  simple twisted products).

They are equivariant; they kill the type images, since `M` has no fixed vectors and no natural,
dual or trivial submodules (`sq_fix_zero`, `sq_hom_zero`); and their common kernel `R` lies in the
span of the type images: together with `f ↦ [P] ∈ T/A` they are jointly injective
(`W15Cogen.sqDual_jointKer`, `elemOf_decomp`), and on `R` the classes `[P]` lie in `Γ/A`, which is
spanned by type images (`sym_eq_typeQ`), so `W18Cogen.mem_closure_of_inj` applies.

All proved; the cited inputs are those of `SLPieces.lean`.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

/-- The product of two representations. -/
noncomputable def prodRep {G V₁ V₂ : Type*} [Group G] [AddCommGroup V₁] [AddCommGroup V₂]
    (ρ₁ : Representation ℤ G V₁) (ρ₂ : Representation ℤ G V₂) : Representation ℤ G (V₁ × V₂) where
  toFun g := (ρ₁ g).prodMap (ρ₂ g)
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp

theorem prodRep_apply {G V₁ V₂ : Type*} [Group G] [AddCommGroup V₁] [AddCommGroup V₂]
    (ρ₁ : Representation ℤ G V₁) (ρ₂ : Representation ℤ G V₂) (g : G) (x : V₁ × V₂) :
    prodRep ρ₁ ρ₂ g x = (ρ₁ g x.1, ρ₂ g x.2) := rfl

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a δ t₁ t₂).p]
  [Algebra (ZMod I.p) L]

local notation "𝒥" => sqJ I a δ t₁ t₂

variable (hp : I.p = 2) (S : SqData (sqJ I a δ t₁ t₂) a L)

include hp in
omit hcI in
/-- **`f ∈ D(A_ρ)` is determined by `fK f` and `(1 - e) f`.** -/
theorem eq_zero_of_fK {w : DualA 𝒥} (h1 : fK hp S w = 0) (h2 : (1 - eT hp S) • w = 0) :
    w = 0 := by
  refine DualReg.ext fun c => ?_
  obtain ⟨x, rfl⟩ := elemOf_surj c
  rw [elemOf_decomp hp S x, map_add, fK_eq_zero hp S h1, zero_add, DualReg.zero_apply]
  have := congrArg (fun w' : DualA 𝒥 => w'.toDual (elemOf x)) h2
  simpa [DualReg.smul_apply] using this

include hp S in
omit hcI in
/-- **The square component** (`family:combined-characteristic-two-action`, `family:representation-reduction`): maps from `D(A_ρ)` as in
`EnvCovM`. -/
theorem envCovM_sq (hJ : (𝒥).Valid) (ha : a < (𝒥).t) : EnvCovM 𝒥 := by
  classical
  have h2L : (2 : L) = 0 := two_eq_zero_of hp
  obtain ⟨πW, hπWe, hπWk⟩ := exists_twistedMaps hp S
  let e0 := emb0 I a δ t₁ t₂ S.hf S.hf1 (S.hU δ)
  -- all the maps to `M`
  let ι := (Fin S.n × Fin S.n) ⊕ Fin S.n ⊕ Fin (𝒥).D
  let πA : ι → (DualA 𝒥 →+ (Fin (𝒥).D → ZMod I.p)) := fun i =>
    match i with
    | Sum.inl kl => e0.comp (piTF hp S (Matrix.single kl.1 kl.2 1))
    | Sum.inr (Sum.inl k) => e0.comp (piXF hp S k)
    | Sum.inr (Sum.inr b) => πW b
  have hπA : ∀ i g w, πA i (σA 𝒥 g w) = (𝒥).repM g (πA i w) := by
    rintro (kl | k | b) g w
    · change e0 (piTF hp S _ (σA 𝒥 g w)) = (𝒥).repM g (e0 (piTF hp S _ w))
      rw [piTF_equivariant, emb0_repM]
    · change e0 (piXF hp S k (σA 𝒥 g w)) = (𝒥).repM g (e0 (piXF hp S k w))
      rw [piXF_equivariant, emb0_repM]
    · exact hπWe b g w
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let π : Fin (Fintype.card ι) → (DualA 𝒥 →+ (Fin (𝒥).D → ZMod I.p)) := fun k => πA (eι.symm k)
  have hπ : ∀ k g w, π k (σA 𝒥 g w) = (𝒥).repM g (π k w) := fun k => hπA _
  have hπ0 : ∀ w, (∀ k, π k w = 0) → ∀ i, πA i w = 0 := by
    intro w h i
    have := h (eι i)
    simpa [π] using this
  refine ⟨Fintype.card ι, π, fun k g w => ?_, fun w hw => ?_, fun k w hw => ?_⟩
  · rw [hπ, sub_self]
    exact zero_mem _
  · -- the common kernel
    have hw0 : ∀ k, π k w = 0 := fun k => sq_fix_zero h2L S _ (hw k)
    let W := (Fin (Fintype.card ι) → Fin (𝒥).D → ZMod I.p) × (Fin S.n → QT (L := L) S.n)
    let σW : Representation ℤ (𝒥).grp W :=
      prodRep (W9Cogen.piRep (𝒥).repM (Fintype.card ι)) (W9Cogen.piRep (rhoQ S) S.n)
    let Φ : DualA 𝒥 →+ W :=
      AddMonoidHom.prod
        { toFun := fun w k => π k w
          map_zero' := by funext k; simp
          map_add' := fun w w' => by funext k; simp }
        { toFun := fun w k => QuotientAddGroup.mk (piSF hp S k w)
          map_zero' := by funext k; simp
          map_add' := fun w w' => by funext k; simp }
    have hΦe : ∀ g w, Φ (σA 𝒥 g w) = σW g (Φ w) := by
      intro g w
      refine Prod.ext (funext fun k => hπ k g w) (funext fun k => ?_)
      change QuotientAddGroup.mk (piSF hp S k (σA 𝒥 g w)) =
        rhoQ S g (QuotientAddGroup.mk (piSF hp S k w))
      rw [rhoQ_mk]
      exact (QuotientAddGroup.eq.2 (by
        have := (altA (L := L) S.n).neg_mem (piSF_equivariant hp S k g w)
        rwa [neg_sub, sub_eq_neg_add] at this))
    have hΦinj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro w hw'
      have hA : ∀ k, π k w = 0 := fun k => congrFun (congrArg Prod.fst hw') k
      have hQ : ∀ k, piSF hp S k w ∈ (altSub : Submodule L (Matrix (Fin S.n) (Fin S.n) L)) :=
        fun k => (QuotientAddGroup.eq_zero_iff _).1 (congrFun (congrArg Prod.snd hw') k)
      have hA' := hπ0 w hA
      have hT : ∀ k l : Fin S.n, piT (Matrix.single k l 1) (fK hp S w) = 0 := by
        intro k l
        have := hA' (Sum.inl (k, l))
        exact emb0_injective S (this.trans (map_zero e0).symm)
      have hfK : fK hp S w = 0 := @sqDual_jointKer L _ S.n (charP_two_of hp) _ hT hQ
      exact eq_zero_of_fK hp S hfK (hπWk w fun b => hA' (Sum.inr (Sum.inr b)))
    -- the common kernel and its image
    let R : AddSubgroup (DualA 𝒥) :=
      { carrier := {w | ∀ k, π k w = 0}
        zero_mem' := fun k => map_zero _
        add_mem' := fun {w w'} hw hw' k => by rw [map_add, hw k, hw' k, add_zero]
        neg_mem' := fun {w} hw k => by rw [map_neg, hw k, neg_zero] }
    have hR : IsInv (σA 𝒥) R := fun g w hw k => by
      change π k (σA 𝒥 g w) = 0
      rw [hπ, hw k, map_zero]
    have hRK : ∀ x ∈ R, Φ x ∈ AddSubgroup.closure (typeImgs 𝒥 σW) := by
      intro x hx
      have hA' := hπ0 x hx
      -- the `T/A` coordinates lie in `Γ/A`
      have hsym : ∀ k, (piSF hp S k x)ᵀ = piSF hp S k x := by
        intro k
        have h1 := hA' (Sum.inr (Sum.inl k))
        have h2 : piXF hp S k x = 0 := emb0_injective S (h1.trans (map_zero e0).symm)
        change piSF hp S k x + (piSF hp S k x)ᵀ = 0 at h2
        have := eq_neg_of_add_eq_zero_right h2
        rw [this]
        ext i j
        simp only [Matrix.neg_apply]
        rw [neg_eq_iff_add_eq_zero, ← two_mul, h2L, zero_mul]
      have hΦx : Φ x = ∑ k, ((0 : Fin (Fintype.card ι) → Fin (𝒥).D → ZMod I.p),
          Pi.single k (QuotientAddGroup.mk (piSF hp S k x) : QT (L := L) S.n)) := by
        refine Prod.ext ?_ ?_
        · funext k
          simp only [Prod.fst_sum, Finset.sum_const_zero, Pi.zero_apply]
          exact hx k
        · funext k
          simp only [Prod.snd_sum, Finset.sum_apply, Pi.single_apply,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rfl
      rw [hΦx]
      refine sum_mem fun k _ => AddSubgroup.subset_closure ?_
      obtain ⟨v, hv⟩ := sym_eq_typeQ hp S _ (hsym k)
      refine ⟨some (a, δ), fun u hu => by cases hu; exact ha,
        (AddMonoidHom.inr _ _).comp ((AddMonoidHom.single _ k).comp (typeQ hp S)),
        fun g v' => ?_, v, ?_⟩
      · rw [kerTypeRep_eq_natMat]
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.inr_apply, AddMonoidHom.single_apply]
        rw [typeQ_equivariant]
        refine Prod.ext (funext fun k' => ?_) (funext fun k' => ?_)
        · change (0 : Fin (𝒥).D → ZMod I.p) = (𝒥).repM g 0
          rw [map_zero]
        · change (Pi.single k (rhoQ S g (typeQ hp S v')) : Fin S.n → QT (L := L) S.n) k' =
            rhoQ S g ((Pi.single k (typeQ hp S v') : Fin S.n → QT (L := L) S.n) k')
          by_cases hk : k' = k
          · subst hk; simp
          · simp [Pi.single_eq_of_ne hk]
      · simp [hv]
    exact W18Cogen.mem_closure_of_inj 𝒥 hJ σW (σA 𝒥) Φ hΦinj hΦe R hR hRK w hw0
  · -- the type images are killed
    obtain ⟨τ, hτ, X, hX, x, rfl⟩ := hw
    have := sq_hom_zero h2L S hJ τ hτ ((π k).comp X) fun g x' => by
      simp only [AddMonoidHom.comp_apply, hX, hπ]
    rw [show π k (X x) = ((π k).comp X) x from rfl, this, AddMonoidHom.zero_apply]
    exact zero_mem _

end GroupIso.W20CogenSL
