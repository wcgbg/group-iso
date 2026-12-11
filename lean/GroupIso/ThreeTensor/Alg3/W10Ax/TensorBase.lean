import GroupIso.ThreeTensor.Alg3.W8Cubic.SQ
import GroupIso.Classical.Cocycles

/-!
# Tensor products with a module: layers and simple layers

Generic helpers for `GroupIso.W10Ax.cubic_witness_two_one` and `GroupIso.W10Ax.cubic_witness`
(`cubic:detection`), in the language of `GroupIso.W7Cubic.SQ` (families
`A : G → V →ₗ[F] V`). For a `K`-submodule `X ≤ M`, `tsub C X` is `X ⊗ C ≤ M ⊗_K C`. This file
does not import the consumers of `cubic:detection`, so that the one-factor witness
`W10Ax.cubic_witness` can be imported by `W8Cubic.KDetect`.

* `sq_map_inj`, `sq_comap_inj`: simple subquotients along an injective equivariant map.
* `layer`: a nonzero simple subquotient of `V` lying between `ι(P_M)` and `ι(N_M)`, for a monotone
  map `ι` from invariant submodules of `M` to invariant submodules of `V`, is isomorphic to one
  lying between `ι(P₀)` and `ι(N₀)` for a nonzero simple subquotient `N₀/P₀` of `M` in
  `[P_M, N_M]` (composition series of `M`, without quotient modules). With `ι = tsub C` this
  says that the composition factors of `X ⊗ C` lie in the layers `(N₀/P₀) ⊗ C`.
* `tsub_sq`: Steinberg's tensor-product step of `cubic:independent-factors` for independent factors, in
  its elementary form: if `N₀/P₀` is absolutely irreducible for a group acting on `M` and
  trivially on `C`, and `C` is simple for a group acting on `C` and trivially on `M`, then
  `(N₀ ⊗ C)/(P₀ ⊗ C)` is simple.
-/

namespace GroupIso.W10Ax

open GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.Classical
open scoped TensorProduct

section Coord

variable {k X Y : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- A coordinate of an element of `I ⊗ Y` lies in `I` (a copy of `W9Cubic.coord_mem`, which lives
in a module that imports the consumers of this file). -/
theorem coord_mem {I : Submodule k X} {t : X ⊗[k] Y}
    (ht : t ∈ LinearMap.range (LinearMap.rTensor Y I.subtype)) (β : Module.Dual k Y) :
    tensorCoord β t ∈ I := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.inductionOn with
  | tmul x y => simpa using I.smul_mem (β y) x.2
  | add s s' hs hs' => rw [map_add, map_add]; exact I.add_mem hs hs'

/-- An element of `X ⊗ Y` all of whose coordinates lie in `I` lies in `I ⊗ Y` (a copy of
`W9Cubic.mem_of_coord`). -/
theorem mem_of_coord [FiniteDimensional k Y] {I : Submodule k X} {t : X ⊗[k] Y}
    (h : ∀ β : Module.Dual k Y, tensorCoord β t ∈ I) :
    t ∈ LinearMap.range (LinearMap.rTensor Y I.subtype) := by
  let b := Module.finBasis k Y
  rw [tensor_eq_sum_coord b t]
  exact Submodule.sum_mem _ fun i _ => ⟨⟨_, h (b.coord i)⟩ ⊗ₜ b i, rfl⟩

end Coord

section Basic

variable {F G V V' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V']

theorem sqIso_refl {A : G → V →ₗ[F] V} {N P : Submodule F V} : SQIso A N P A N P :=
  ⟨LinearMap.id, fun _ hx => hx, fun _ _ => Iff.rfl, fun y hy => ⟨y, hy, by simp⟩,
    fun _ _ _ => by simp⟩

/-- A simple subquotient maps to a simple subquotient along an injective equivariant map. -/
theorem sq_map_inj {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} (ι : V →ₗ[F] V')
    (hι : Function.Injective ι) (hιe : ∀ g x, ι (A g x) = B g (ι x)) {N P : Submodule F V}
    (hs : SQ A N P) : SQ B (N.map ι) (P.map ι) ∧ SQIso A N P B (N.map ι) (P.map ι) := by
  have hiso : SQIso A N P B (N.map ι) (P.map ι) := by
    refine ⟨ι, fun x hx => ⟨x, hx, rfl⟩, fun x _ => ⟨?_, fun hx => ⟨x, hx, rfl⟩⟩,
      fun y hy => ?_, fun g x _ => ?_⟩
    · rintro ⟨x', hx', he⟩
      exact hι he ▸ hx'
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, by simp⟩
    · simp [hιe]
  refine ⟨⟨Submodule.map_mono hs.le, inv_map ι hιe hs.invN, inv_map ι hιe hs.invP,
    fun X hPX hXN hX => ?_⟩, hiso⟩
  have hXr : X ≤ LinearMap.range ι := fun y hy => by
    obtain ⟨x, -, rfl⟩ := hXN hy
    exact ⟨x, rfl⟩
  have hc : Inv A (X.comap ι) := fun g x hx => by
    show ι (A g x) ∈ X
    rw [hιe]
    exact hX g _ hx
  rcases hs.simple (X.comap ι) (fun x hx => hPX ⟨x, hx, rfl⟩) (fun x hx => by
      obtain ⟨x', hx', he⟩ := hXN hx
      exact hι he ▸ hx') hc with h | h
  · left
    rw [← h, Submodule.map_comap_eq_self hXr]
  · right
    rw [← h, Submodule.map_comap_eq_self hXr]

/-- A simple subquotient inside the image of an injective equivariant map comes from one of the
source. -/
theorem sq_comap_inj {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} (ι : V' →ₗ[F] V)
    (hι : Function.Injective ι) (hιe : ∀ g y, ι (B g y) = A g (ι y)) {N P : Submodule F V}
    (hs : SQ A N P) (hN : N ≤ LinearMap.range ι) :
    SQ B (N.comap ι) (P.comap ι) ∧ SQIso B (N.comap ι) (P.comap ι) A N P := by
  have hPm : (P.comap ι).map ι = P := Submodule.map_comap_eq_self (hs.le.trans hN)
  have hc : ∀ X : Submodule F V, Inv A X → Inv B (X.comap ι) := fun X hX g x hx => by
    show ι (B g x) ∈ X
    rw [hιe]
    exact hX g _ hx
  have hs' : SQ B (N.comap ι) (P.comap ι) := by
    refine ⟨Submodule.comap_mono hs.le, hc N hs.invN, hc P hs.invP, fun X hPX hXN hX => ?_⟩
    rcases hs.simple (X.map ι) (fun y hy => by
        rw [← hPm] at hy
        exact Submodule.map_mono hPX hy) (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := hy
        exact hXN hx) (inv_map ι hιe hX) with h | h
    · left
      rw [← Submodule.comap_map_eq_of_injective hι X, h]
    · right
      rw [← Submodule.comap_map_eq_of_injective hι X, h]
  refine ⟨hs', ?_⟩
  have := (sq_map_inj ι hι hιe hs').2
  rwa [Submodule.map_comap_eq_self hN, hPm] at this

end Basic

section Layer

variable {K M F V G : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
  [Field F] [AddCommGroup V] [Module F V]

/-- **Composition layers** (`cubic:different-twists`: "a Frobenius-natural type times the occurrence
… a trivial type …", the layers of a square submodule tensored with the third position). Let
`ι` be a monotone map from submodules of `M` to submodules of `V` preserving invariance. A
nonzero simple subquotient `N/P` of `V` with `ι(P_M) ≤ P`, `N ≤ ι(N_M)` (`P_M ≤ N_M` invariant)
is isomorphic to a nonzero simple subquotient `N₂/P₂` with `ι(P₀) ≤ P₂`, `N₂ ≤ ι(N₀)` for a
nonzero simple subquotient `N₀/P₀` of `M` with `P_M ≤ P₀`, `N₀ ≤ N_M`. -/
theorem layer {AM : G → M →ₗ[K] M} {A : G → V →ₗ[F] V} (ι : Submodule K M → Submodule F V)
    (hmono : Monotone ι) (hinv : ∀ X, Inv AM X → Inv A (ι X)) (NM PM : Submodule K M)
    (hNM : Inv AM NM) (hPM : Inv AM PM) (hle : PM ≤ NM) (N P : Submodule F V) (hs : SQ A N P)
    (hne : N ≠ P) (hP : ι PM ≤ P) (hN : N ≤ ι NM) :
    ∃ N₀ P₀ : Submodule K M, SQ AM N₀ P₀ ∧ N₀ ≠ P₀ ∧ PM ≤ P₀ ∧ N₀ ≤ NM ∧
      ∃ N₂ P₂ : Submodule F V, SQ A N₂ P₂ ∧ N₂ ≠ P₂ ∧ ι P₀ ≤ P₂ ∧ N₂ ≤ ι N₀ ∧
        SQIso A N P A N₂ P₂ := by
  suffices H : ∀ m : ℕ, ∀ NM PM : Submodule K M, Inv AM NM → Inv AM PM → PM ≤ NM →
      Module.finrank K NM - Module.finrank K PM ≤ m →
      ∀ N P : Submodule F V, SQ A N P → N ≠ P → ι PM ≤ P → N ≤ ι NM →
      ∃ N₀ P₀ : Submodule K M, SQ AM N₀ P₀ ∧ N₀ ≠ P₀ ∧ PM ≤ P₀ ∧ N₀ ≤ NM ∧
        ∃ N₂ P₂ : Submodule F V, SQ A N₂ P₂ ∧ N₂ ≠ P₂ ∧ ι P₀ ≤ P₂ ∧ N₂ ≤ ι N₀ ∧
          SQIso A N P A N₂ P₂ from H _ NM PM hNM hPM hle le_rfl N P hs hne hP hN
  intro m
  induction m with
  | zero =>
    intro NM PM _ _ hle hd N P hs hne hP hN
    have hEq : PM = NM := Submodule.eq_of_le_of_finrank_le hle (by omega)
    exact absurd (le_antisymm (hN.trans (hEq ▸ hP)) hs.le) hne
  | succ m ih =>
    intro NM PM hNM hPM hle hd N P hs hne hP hN
    by_cases hX : ∃ X : Submodule K M, Inv AM X ∧ PM < X ∧ X < NM
    · obtain ⟨X, hXi, hPX, hXN⟩ := hX
      have h1 := Submodule.finrank_lt_finrank_of_lt hPX
      have h2 := Submodule.finrank_lt_finrank_of_lt hXN
      have hιX := hinv X hXi
      rcases hs.simple (N ⊓ (ι X ⊔ P)) (le_inf hs.le le_sup_right) inf_le_left
          (hs.invN.inf (hιX.sup hs.invP)) with h | h
      · obtain ⟨hs', hiso⟩ := sq_sup hs hιX h.le
        obtain ⟨N₀, P₀, hs₀, hne₀, hXP₀, hN₀, N₂, P₂, hs₂, hne₂, hP₂, hN₂, hiso₂⟩ :=
          ih NM X hNM hXi hXN.le (by omega) (N ⊔ ι X) (P ⊔ ι X) hs'
            (ne_of_sqIso hs hne hiso) le_sup_right (sup_le hN (hmono hXN.le))
        exact ⟨N₀, P₀, hs₀, hne₀, hPX.le.trans hXP₀, hN₀, N₂, P₂, hs₂, hne₂, hP₂, hN₂,
          sqIso_trans (sup_le_sup_right hs.le _) hiso hiso₂⟩
      · obtain ⟨hs', hiso⟩ := sq_inf hs hιX (h.symm.le.trans inf_le_right)
        obtain ⟨N₀, P₀, hs₀, hne₀, hPP₀, hN₀X, N₂, P₂, hs₂, hne₂, hP₂, hN₂, hiso₂⟩ :=
          ih X PM hXi hPM hPX.le (by omega) (N ⊓ ι X) (P ⊓ ι X) hs'
            (ne_of_sqIso hs hne hiso) (le_inf hP (hmono hPX.le)) inf_le_right
        exact ⟨N₀, P₀, hs₀, hne₀, hPP₀, hN₀X.trans hXN.le, N₂, P₂, hs₂, hne₂, hP₂, hN₂,
          sqIso_trans (inf_le_inf_right _ hs.le) hiso hiso₂⟩
    · have hsM : SQ AM NM PM := by
        refine ⟨hle, hNM, hPM, fun X hPX hXN hXi => ?_⟩
        by_contra hc
        push Not at hc
        exact hX ⟨X, hXi, lt_of_le_of_ne hPX (Ne.symm hc.1), lt_of_le_of_ne hXN hc.2⟩
      have hneM : NM ≠ PM := fun h => hne (le_antisymm (hN.trans (h ▸ hP)) hs.le)
      exact ⟨NM, PM, hsM, hneM, le_rfl, le_rfl, N, P, hs, hne, hP, hN, sqIso_refl⟩

end Layer

section Tensor

variable {K G M U C : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup U]
  [Module K U] [AddCommGroup C] [Module K C]

variable (C) in
/-- `X ⊗ C`, as a submodule of `M ⊗_K C`. -/
noncomputable abbrev tsub (X : Submodule K M) : Submodule K (M ⊗[K] C) :=
  LinearMap.range (LinearMap.rTensor C X.subtype)

theorem tmul_mem_tsub {X : Submodule K M} {x : M} (hx : x ∈ X) (c : C) :
    x ⊗ₜ[K] c ∈ tsub C X :=
  ⟨⟨x, hx⟩ ⊗ₜ c, rfl⟩

/-- Induction on the elements of `X ⊗ C`. -/
theorem tsub_induction {X : Submodule K M} {q : M ⊗[K] C → Prop} (_h0 : q 0)
    (htmul : ∀ x ∈ X, ∀ c, q (x ⊗ₜ c)) (hadd : ∀ s t, q s → q t → q (s + t)) {t : M ⊗[K] C}
    (ht : t ∈ tsub C X) : q t := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.inductionOn with
  | tmul x c => exact htmul x x.2 c
  | add s s' hs hs' => rw [map_add]; exact hadd _ _ hs hs'

theorem tsub_mono {X Y : Submodule K M} (h : X ≤ Y) : tsub C X ≤ tsub C Y := fun _ ht =>
  tsub_induction (q := (· ∈ tsub C Y)) (Submodule.zero_mem _) (fun _ hx c => tmul_mem_tsub (h hx) c)
    (fun _ _ => Submodule.add_mem _) ht

theorem tsub_bot : tsub C (⊥ : Submodule K M) = ⊥ := by
  refine le_antisymm (fun t ht => ?_) bot_le
  refine tsub_induction (q := (· ∈ (⊥ : Submodule K (M ⊗[K] C)))) (Submodule.zero_mem _)
    (fun x hx c => ?_) (fun _ _ => Submodule.add_mem _) ht
  rw [(Submodule.mem_bot K).1 hx, TensorProduct.zero_tmul]
  exact Submodule.zero_mem _

theorem tsub_top : tsub C (⊤ : Submodule K M) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun t => ?_
  induction t using TensorProduct.inductionOn with
  | tmul x c => exact tmul_mem_tsub Submodule.mem_top c
  | add s s' hs hs' => exact Submodule.add_mem _ hs hs'

/-- The family `g ↦ A g ⊗ B g` on `M ⊗ C`. -/
noncomputable def tfam (A : G → M →ₗ[K] M) (B : G → C →ₗ[K] C) : G → M ⊗[K] C →ₗ[K] M ⊗[K] C :=
  fun g => TensorProduct.map (A g) (B g)

@[simp] theorem tfam_tmul (A : G → M →ₗ[K] M) (B : G → C →ₗ[K] C) (g : G) (x : M) (c : C) :
    tfam A B g (x ⊗ₜ c) = A g x ⊗ₜ B g c := rfl

theorem inv_tsub {A : G → M →ₗ[K] M} {B : G → C →ₗ[K] C} {X : Submodule K M} (hX : Inv A X) :
    Inv (tfam A B) (tsub C X) := fun g _ ht =>
  tsub_induction (q := fun t => tfam A B g t ∈ tsub C X) (by simp) (fun x hx c => by rw [tfam_tmul]; exact tmul_mem_tsub (hX g x hx) _)
    (fun s t hs ht => by rw [map_add]; exact Submodule.add_mem _ hs ht) ht

theorem tensorCoord_rTensor (β : Module.Dual K C) (f : M →ₗ[K] U) (t : M ⊗[K] C) :
    tensorCoord β (LinearMap.rTensor C f t) = f (tensorCoord β t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x c => simp
  | add s s' hs hs' => simp only [map_add, hs, hs']

/-- An element of `N₀ ⊗ C` whose image under `f ⊗ 1` lies in `P_U ⊗ C` lies in `P₀ ⊗ C`, if
`f` maps `N₀` to `U` with `f⁻¹(P_U) ∩ N₀ = P₀`. -/
theorem mem_tsub_of_rTensor [FiniteDimensional K C] (f : M →ₗ[K] U) {N₀ P₀ : Submodule K M}
    {PU : Submodule K U} (hf : ∀ x ∈ N₀, f x ∈ PU ↔ x ∈ P₀) {z : M ⊗[K] C}
    (hz : z ∈ tsub C N₀) (hfz : LinearMap.rTensor C f z ∈ tsub C PU) : z ∈ tsub C P₀ :=
  mem_of_coord fun β => (hf _ (coord_mem hz β)).1
    (by rw [← tensorCoord_rTensor]; exact coord_mem hfz β)

theorem tsub_lt [Nontrivial C] {P₀ N₀ : Submodule K M} (h : P₀ < N₀) :
    tsub C P₀ < tsub C N₀ := by
  refine lt_of_le_of_ne (tsub_mono h.le) fun he => ?_
  obtain ⟨x, hx, hxP⟩ := IsConcreteLE.exists_of_lt h
  obtain ⟨c, hc⟩ := exists_ne (0 : C)
  obtain ⟨β, hβ⟩ : ∃ β : Module.Dual K C, β c ≠ 0 := by
    by_contra hb
    push Not at hb
    exact hc ((Module.forall_dual_apply_eq_zero_iff K c).1 hb)
  have hm : x ⊗ₜ[K] c ∈ tsub C P₀ := he ▸ tmul_mem_tsub hx c
  have := coord_mem hm β
  rw [tensorCoord_tmul] at this
  exact hxP (by simpa [hβ] using P₀.smul_mem (β c)⁻¹ this)

/-- **The layer of an absolutely irreducible subquotient is simple** (`cubic:different-twists`, `cubic:independent-factors`: "Steinberg's tensor-product theorem makes the restricted quadratic type times that
occurrence simple"; "simple external tensor products"). Suppose every `g` acts on `M ⊗ C` as
`A g₁ ⊗ 1` followed by `1 ⊗ B g₂` (`hsplit`), `N₀/P₀` is an absolutely irreducible subquotient of
`M` (the span of the `A g` induces every endomorphism of `N₀/P₀`), and `C` is simple. Then
`(N₀ ⊗ C)/(P₀ ⊗ C)` is a simple subquotient of `M ⊗ C`. -/
theorem tsub_sq [FiniteDimensional K C] {A : G → M →ₗ[K] M} {B : G → C →ₗ[K] C}
    (hsplit : ∀ g, ∃ g₁ g₂, A g₁ = A g ∧ B g₁ = 1 ∧ A g₂ = 1 ∧ B g₂ = B g)
    {N₀ P₀ : Submodule K M} (hs : SQ A N₀ P₀)
    (habs : ∀ φ : Module.End K M, (∀ x ∈ N₀, φ x ∈ N₀) → (∀ x ∈ P₀, φ x ∈ P₀) →
      ∃ a ∈ Submodule.span K (Set.range A), ∀ x ∈ N₀, a x - φ x ∈ P₀)
    (hC : ∀ W : Submodule K C, Inv B W → W = ⊥ ∨ W = ⊤) :
    SQ (tfam A B) (tsub C N₀) (tsub C P₀) := by
  refine ⟨tsub_mono hs.le, inv_tsub hs.invN, inv_tsub hs.invP, fun X hPX hXN hX => ?_⟩
  by_cases hXP : X ≤ tsub C P₀
  · exact Or.inl (le_antisymm hXP hPX)
  right
  refine le_antisymm hXN ?_
  obtain ⟨x, hxX, hxP⟩ := Set.not_subset.1 hXP
  obtain ⟨β, hβ⟩ : ∃ β : Module.Dual K C, tensorCoord β x ∉ P₀ := by
    by_contra h
    push Not at h
    exact hxP (mem_of_coord h)
  obtain ⟨l, hl, hlP⟩ := Submodule.exists_le_ker_of_notMem hβ
  -- `X` is invariant under `a ⊗ 1` for `a` in the span of the `A g`
  have hXa : ∀ a ∈ Submodule.span K (Set.range A), ∀ t ∈ X, LinearMap.rTensor C a t ∈ X := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨g, rfl⟩ := ha
      obtain ⟨g₁, -, h1, h2, -, -⟩ := hsplit g
      intro t ht
      have := hX g₁ t ht
      rwa [tfam, h1, h2, Module.End.one_eq_id] at this
    | zero => intro t _; simp
    | add a b _ _ ha hb =>
      intro t ht
      rw [LinearMap.rTensor_add, LinearMap.add_apply]
      exact X.add_mem (ha t ht) (hb t ht)
    | smul c a _ ha =>
      intro t ht
      rw [LinearMap.rTensor_smul, LinearMap.smul_apply]
      exact X.smul_mem c (ha t ht)
  -- the vector `c* = (l ⊗ 1)(x)`
  set cs : C := TensorProduct.lid K C (LinearMap.rTensor C l x) with hcs_def
  have hβcs : ∀ t : M ⊗[K] C, β (TensorProduct.lid K C (LinearMap.rTensor C l t)) =
      l (tensorCoord β t) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul y c => simp [mul_comm]
    | add s s' hs hs' => simp only [map_add, hs, hs']
  have hcs0 : cs ≠ 0 := by
    intro h0
    apply hl
    rw [← hβcs, ← hcs_def, h0, map_zero]
  have hφ : ∀ (z : M) (t : M ⊗[K] C), LinearMap.rTensor C (l.smulRight z) t =
      z ⊗ₜ TensorProduct.lid K C (LinearMap.rTensor C l t) := by
    intro z t
    induction t using TensorProduct.inductionOn with
    | tmul y c => simp [TensorProduct.smul_tmul]
    | add s s' hs hs' => simp only [map_add, hs, hs', TensorProduct.tmul_add]
  -- the subspace `W₀ = {c | N₀ ⊗ c ⊆ X}`
  let W₀ : Submodule K C :=
    { carrier := {c | ∀ z ∈ N₀, z ⊗ₜ[K] c ∈ X}
      add_mem' := fun ha hb z hz => by
        rw [TensorProduct.tmul_add]
        exact X.add_mem (ha z hz) (hb z hz)
      zero_mem' := fun z _ => by simp
      smul_mem' := fun r c hc z hz => by
        rw [TensorProduct.tmul_smul]
        exact X.smul_mem r (hc z hz) }
  have hW₀ : Inv B W₀ := by
    intro g c hc z hz
    obtain ⟨-, g₂, -, -, h3, h4⟩ := hsplit g
    have := hX g₂ _ (hc z hz)
    rwa [tfam_tmul, h3, h4, one_apply_eq_self] at this
  have hcsW : cs ∈ W₀ := by
    intro z hz
    obtain ⟨a, ha, haφ⟩ := habs (l.smulRight z) (fun y _ => N₀.smul_mem _ hz)
      (fun y hy => by
        rw [LinearMap.smulRight_apply, hlP hy, zero_smul]
        exact P₀.zero_mem)
    have h1 := hXa a ha x hxX
    have h2 : LinearMap.rTensor C (a - l.smulRight z) x ∈ X := by
      refine hPX ?_
      refine tsub_induction (q := fun t => LinearMap.rTensor C (a - l.smulRight z) t ∈ tsub C P₀)
        (by simp) (fun y hy c => ?_)
        (fun s t hs ht => by rw [map_add]; exact Submodule.add_mem _ hs ht) (hXN hxX)
      rw [LinearMap.rTensor_tmul]
      exact tmul_mem_tsub (haφ y hy) c
    have h3 := X.sub_mem h1 h2
    rwa [LinearMap.rTensor_sub, LinearMap.sub_apply, sub_sub_cancel, hφ] at h3
  rcases hC W₀ hW₀ with h | h
  · exact absurd ((Submodule.mem_bot K).1 (h ▸ hcsW)) hcs0
  · intro t ht
    refine tsub_induction (q := (· ∈ X)) (Submodule.zero_mem _) (fun z hz c => ?_)
      (fun _ _ => Submodule.add_mem _) ht
    have hc : c ∈ W₀ := h ▸ Submodule.mem_top
    exact hc z hz

end Tensor

end GroupIso.W10Ax
