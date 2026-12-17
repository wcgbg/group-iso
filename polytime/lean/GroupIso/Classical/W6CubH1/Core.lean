import GroupIso.Classical.W6CubH1.Grade
import GroupIso.Classical.W6CubH1.Homog

/-!
# The cubic quotient on a parabolic with abelian radical (wave 6, key `CubH1`)

The common core of the even-dimensional unitary case of `tensor:su-cubic-cohomology` and the split orthogonal case of `tensor:omega-cubic-cohomology`,
namespace `GroupIso.W6CubH1`. Abstract setting:

* a group `G` with three finite-dimensional representations `ρ_i` whose pairing map is injective;
* a group `P → G` (the parabolic) with a Levi homomorphism `ℓ : L → P` from
  `SL_m(K) ≤ L ≤ GL_m(K)` and an additive parametrization `υ : Mat_m(K) → P` of the radical,
  with `ℓ(A) υ(X) ℓ(A)⁻¹ = υ(A X (A^{[s]})ᵀ)` and `P = ℓ(L) υ(Mat_m(K))` (the radical parameters
  `Z = X + X^†` or `X + Xᵀ` of `tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`);
* coordinates `V_i ≅ K^m × K^m` in which the Levi acts by `E^{[a_i]} ⊕ E^{[b_i]*}` (`IsBlock`) and
  the radical by `(x, y) ↦ (x + N y, y)`.

Then `H^1(P, T/J(T)) = 0` (`block_core`), given `tensor:gl-cohomology` for `L` (`GLInputs`). The
proof is the paper's: normalize on the Levi (`H^1(L, T) = 0`, `H^2(L, J(T)) = 0`,
`family:quotient-cocycles`), grade by the number of upper blocks (`piW`), and kill every leading
weight of the radical cocycle (`radical_mem_of_grading`) by `add_hom_mem`: the additive Levi maps
from the radical parameters to `T/J(T)` vanish, by odd-length-five invariants and cubic `H^1`.

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` are hypotheses).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

variable {K : Type} [Field K] {m : ℕ} {G : Type} [Group G] {L0 : Subgroup (GL (Fin m) K)}
  {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃]

/-- **The weight projections preserve `J(T)`** (`tensor:su-cubic-cohomology`, "`J(T)` is homogeneous"). -/
theorem piW_mem_pairingSub [CharP K 2]
    (hH : ∀ a b d, H0Zero (tp (bas L0 (a, d)) (bas L0 (b, d)))) (ψ : L0 →* G)
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) (ρ₃ : Representation K G V₃)
    {e₁ e₂ e₃} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} (hb₁ : IsBlock L0 (ρ₁.comp ψ) e₁ a₁ b₁)
    (hb₂ : IsBlock L0 (ρ₂.comp ψ) e₂ a₂ b₂) (hb₃ : IsBlock L0 (ρ₃.comp ψ) e₃ a₃ b₃) (d : ℕ)
    (x : V₁ ⊗[K] (V₂ ⊗[K] V₃)) (hx : x ∈ pairingSub ρ₁ ρ₂ ρ₃) :
    piW e₁ e₂ e₃ d x ∈ pairingSub ρ₁ ρ₂ ρ₃ := by
  obtain ⟨⟨y₁, y₂, y₃⟩, rfl⟩ := hx
  have hite : ∀ (c : Prop) [Decidable c] (z : V₁ ⊗[K] (V₂ ⊗[K] V₃)),
      z ∈ pairingSub ρ₁ ρ₂ ρ₃ → (if c then z else 0) ∈ pairingSub ρ₁ ρ₂ ρ₃ := by
    intro c _ z hz
    split_ifs
    · exact hz
    · exact Submodule.zero_mem _
  simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply, map_add]
  refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
  · induction y₁ using TensorProduct.inductionOn with
    | tmul v η =>
      obtain ⟨hTT, hFF⟩ := pair_homog hH ψ ρ₂ ρ₃ hb₂ hb₃ (η : V₂ ⊗[K] V₃) fun g => by
        have := η.2 g
        rwa [Representation.tprod_apply] at this
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, piW_tmul_left e₁ e₂ e₃ v _ hTT hFF]
      refine Submodule.add_mem _ (hite _ _ ?_) (hite _ _ ?_)
      · exact ⟨(bq e₁ true v ⊗ₜ η, 0, 0), by simp [pairingMap]⟩
      · exact ⟨(bq e₁ false v ⊗ₜ η, 0, 0), by simp [pairingMap]⟩
    | add y y' hy hy' =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ hy hy'
  · induction y₂ using TensorProduct.inductionOn with
    | tmul η y =>
      obtain ⟨hTT, hFF⟩ := pair_homog hH ψ ρ₁ ρ₃ hb₁ hb₃ (η : V₁ ⊗[K] V₃) fun g => by
        have := η.2 g
        rwa [Representation.tprod_apply] at this
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, piW_kappa₂ e₁ e₂ e₃ _ y hTT hFF]
      refine Submodule.add_mem _ (hite _ _ ?_) (hite _ _ ?_)
      · exact ⟨(0, η ⊗ₜ bq e₂ true y, 0), by simp [pairingMap]⟩
      · exact ⟨(0, η ⊗ₜ bq e₂ false y, 0), by simp [pairingMap]⟩
    | add y y' hy hy' =>
      rw [map_add, map_add, map_add]
      exact Submodule.add_mem _ hy hy'
  · induction y₃ using TensorProduct.inductionOn with
    | tmul η z =>
      obtain ⟨hTT, hFF⟩ := pair_homog hH ψ ρ₁ ρ₂ hb₁ hb₂ (η : V₁ ⊗[K] V₂) fun g => by
        have := η.2 g
        rwa [Representation.tprod_apply] at this
      rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, piW_kappa₃ e₁ e₂ e₃ _ z hTT hFF]
      refine Submodule.add_mem _ (hite _ _ ?_) (hite _ _ ?_)
      · exact ⟨(0, 0, η ⊗ₜ bq e₃ true z), by simp [pairingMap]⟩
      · exact ⟨(0, 0, η ⊗ₜ bq e₃ false z), by simp [pairingMap]⟩
    | add y y' hy hy' =>
      rw [map_add, map_add, map_add]
      exact Submodule.add_mem _ hy hy'

/-- **The cubic quotient on a parabolic with abelian radical** (`tensor:su-cubic-cohomology`, `tensor:omega-cubic-cohomology`): `H^1(P, T/J(T)) = 0` in the abstract setting of the module docstring. -/
theorem block_core [Fintype K] [CharP K 2] (hm : 4 ≤ m) (hSL : slG K m ≤ L0)
    (hGL : GLInputs L0) {P : Type} [Group P] [FiniteDimensional K V₁] [FiniteDimensional K V₂]
    [FiniteDimensional K V₃] (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂)
    (ρ₃ : Representation K G V₃) (hinj : Function.Injective (pairingMap ρ₁ ρ₂ ρ₃))
    (ι : P →* G) (ℓ : L0 →* P) (υ : Matrix (Fin m) (Fin m) K → P) (s : ℕ)
    (hυ : ∀ X Y, υ (X + Y) = υ X * υ Y)
    (hconj : ∀ A X, ℓ A * υ X * (ℓ A)⁻¹ =
      υ ((A : GL (Fin m) K) * X * (tw s (A : GL (Fin m) K))ᵀ))
    (hdec : ∀ g, ∃ A X, g = ℓ A * υ X)
    (e₁ : V₁ ≃ₗ[K] (Fin m → K) × (Fin m → K)) (e₂ : V₂ ≃ₗ[K] (Fin m → K) × (Fin m → K))
    (e₃ : V₃ ≃ₗ[K] (Fin m → K) × (Fin m → K)) {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (hb₁ : IsBlock L0 (ρ₁.comp (ι.comp ℓ)) e₁ a₁ b₁) (hb₂ : IsBlock L0 (ρ₂.comp (ι.comp ℓ)) e₂ a₂ b₂)
    (hb₃ : IsBlock L0 (ρ₃.comp (ι.comp ℓ)) e₃ a₃ b₃)
    (hr₁ : ∀ X, ∃ N : (Fin m → K) →ₗ[K] (Fin m → K),
      ∀ v, e₁ (ρ₁ (ι (υ X)) v) = ((e₁ v).1 + N (e₁ v).2, (e₁ v).2))
    (hr₂ : ∀ X, ∃ N : (Fin m → K) →ₗ[K] (Fin m → K),
      ∀ v, e₂ (ρ₂ (ι (υ X)) v) = ((e₂ v).1 + N (e₂ v).2, (e₂ v).2))
    (hr₃ : ∀ X, ∃ N : (Fin m → K) →ₗ[K] (Fin m → K),
      ∀ v, e₃ (ρ₃ (ι (υ X)) v) = ((e₃ v).1 + N (e₃ v).2, (e₃ v).2)) :
    H1QuotZero ((cubeRep ρ₁ ρ₂ ρ₃).comp ι) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  set ψ := ι.comp ℓ
  set ρP := (cubeRep ρ₁ ρ₂ ρ₃).comp ι
  set J := pairingSub ρ₁ ρ₂ ρ₃
  have hJ : ∀ g, ∀ x ∈ J, ρP g x ∈ J := by
    rintro g _ ⟨y, rfl⟩
    exact ⟨paramRep ρ₁ ρ₂ ρ₃ (ι g) y, LinearMap.congr_fun (pairingMap_equivariant ρ₁ ρ₂ ρ₃ (ι g)) y⟩
  have hEq : ρP.comp ℓ = (cubeRep ρ₁ ρ₂ ρ₃).comp ψ := MonoidHom.comp_assoc _ _ _
  have hEq' : (cubeRep ρ₁ ρ₂ ρ₃).comp ψ = tp (ρ₁.comp ψ) (tp (ρ₂.comp ψ) (ρ₃.comp ψ)) :=
    MonoidHom.ext fun _ => rfl
  -- the Levi step
  have hL : H1QuotZero (ρP.comp ℓ) ⊤ J.toAddSubgroup := by
    have T1 : H1Zero (ρP.comp ℓ) := by
      rw [hEq, hEq']
      exact cube_h1 hGL hb₁ hb₂ hb₃
    have J2 : H2QuotZero (ρP.comp ℓ) J.toAddSubgroup ⊥ := by
      rw [hEq]
      exact pairing_h2 ψ ρ₁ ρ₂ ρ₃ hinj (block_h2 hGL hb₁) (block_h2 hGL hb₂) (block_h2 hGL hb₃)
    refine (family_quotient_cocycles (ρP.comp ℓ) J.toAddSubgroup ⊤ le_top).2.2 ?_ ?_
    · intro f hfJ hf _
      obtain ⟨b, hbJ, hb⟩ := J2 f hfJ fun g h l => by rw [hf g h l]; exact AddSubgroup.zero_mem _
      exact ⟨b, hbJ, fun g h => by simpa [sub_eq_zero] using hb g h⟩
    · intro c _ hc
      obtain ⟨b, -, hb⟩ := T1 c (fun _ => AddSubgroup.mem_top _) fun g h => by
        rw [hc g h, AddSubgroup.mem_bot]; abel
      refine ⟨0, fun _ => J.toAddSubgroup.zero_mem, fun g h => by simp, b,
        AddSubgroup.mem_top _, fun g => ?_⟩
      simpa [sub_eq_zero] using hb g
  -- the radical step
  have hπL : ∀ d A w, piW e₁ e₂ e₃ d (ρP (ℓ A) w) = ρP (ℓ A) (piW e₁ e₂ e₃ d w) := by
    intro d A w
    exact piW_comm e₁ e₂ e₃ _ _ _ (bas L0 (a₁, false) A) (bas L0 (b₁, true) A)
      (bas L0 (a₂, false) A) (bas L0 (b₂, true) A) (bas L0 (a₃, false) A) (bas L0 (b₃, true) A)
      (fun v => hb₁ A v) (fun v => hb₂ A v) (fun v => hb₃ A v) d w
  have hπU : ∀ X d d' w, d' ≤ d →
      piW e₁ e₂ e₃ d' (ρP (υ X) (piW e₁ e₂ e₃ d w) - piW e₁ e₂ e₃ d w) = 0 := by
    intro X d d' w hd
    obtain ⟨N₁, hN₁⟩ := hr₁ X
    obtain ⟨N₂, hN₂⟩ := hr₂ X
    obtain ⟨N₃, hN₃⟩ := hr₃ X
    exact piW_rad e₁ e₂ e₃ _ _ _ N₁ N₂ N₃ hN₁ hN₂ hN₃ d d' hd w
  have hH2 : ∀ a b d, H0Zero (tp (bas L0 (a, d)) (bas L0 (b, d))) :=
    fun a b d => pair_h0 hSL hm a b d
  have hπJ : ∀ d w, w ∈ J → piW e₁ e₂ e₃ d w ∈ J :=
    fun d w hw => piW_mem_pairingSub hH2 ψ ρ₁ ρ₂ ρ₃ hb₁ hb₂ hb₃ d w hw
  have hHV : ∀ d, ∀ f : Matrix (Fin m) (Fin m) K → V₁ ⊗[K] (V₂ ⊗[K] V₃),
      (∀ X, piW e₁ e₂ e₃ d (f X) = f X) → (∀ X Y, f (X + Y) - (f X + f Y) ∈ J) →
      (∀ (A : L0) X,
        f ((A : GL (Fin m) K) * X * (tw s (A : GL (Fin m) K))ᵀ) - ρP (ℓ A) (f X) ∈ J) →
      ∀ X, f X ∈ J := by
    intro d f _ hadd heq
    refine add_hom_mem L0 (ρP.comp ℓ) J (fun A x hx => hJ (ℓ A) x hx) s (fun a => ?_)
      (fun a => ?_) f hadd heq
    · rw [hEq, hEq']
      exact cube_pre_h0 hGL hb₁ hb₂ hb₃ a (a + s)
    · rw [hEq]
      exact pairing_pre_h1 ψ _ ρ₁ ρ₂ ρ₃ hinj (block_pre_h1 hGL hb₁ a (a + s))
        (block_pre_h1 hGL hb₂ a (a + s)) (block_pre_h1 hGL hb₃ a (a + s))
  exact h1QuotZero_of_levi_radical ρP J hJ ℓ υ hdec hL fun c hc hcL =>
    radical_mem_of_grading ρP J hJ ℓ υ hυ
      (fun A X => (A : GL (Fin m) K) * X * (tw s (A : GL (Fin m) K))ᵀ) hconj 4 (piW e₁ e₂ e₃)
      (piW_sum e₁ e₂ e₃) (piW_mul e₁ e₂ e₃) hπL hπU hπJ hHV c hc hcL

end GroupIso.W6CubH1
