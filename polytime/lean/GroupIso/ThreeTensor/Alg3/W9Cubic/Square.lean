import GroupIso.ThreeTensor.Alg3.W8Cubic.Distinct
import GroupIso.ThreeTensor.Alg3.W8Cubic.FpDescent
import GroupIso.Cited.Structural.SteinbergCubicMixed

/-!
# The square of one factor: no natural module in the socle of `A/A^G`, over `F_p`

A step of `GroupIso.W8Cubic.fp_detect_two_one` (`cubic:detection`, partition `2 + 1`): the
socle exclusion of `tensor:insertion-support` (ii) (`tensor:insertion-support`) for a cubic target with a
lonely position, reduced to the square `A = V_a ⊗ V_b` of the two positions on one factor. The
defining fields of the two factors of such a target may differ, so
`Classical.tensor_insertion_support` (stated for a common defining field, `KProd`) does not apply
to it directly; the square of one factor is handled instead, over its own defining field, and
descended (`tensor:insertion-support`).

* `sq_hom_K`: over the defining field `K`, a `K`-linear map from a twisted natural module `U` to
  `S/S^D` (`S` the product of two twisted natural modules of `D`) equivariant modulo `S^D` takes
  values in `S^D`. Proof with a second copy of `D`: `tensor_insertion_support` (ii) for the cubic
  target `S ⊗ W` of `D × D`, `W` natural for the copy (the pulled-back subquotient, `sq_pullback`).
* `square_descent`: prime-field descent. `V_a ⊗_{F_p} V_b` is the direct sum of the twisted
  components `K^n ⊗_K K^n[s]` (`W6Cubic.pairMap`), and an `F_p`-linear map out of `K^n` is the sum
  of its semilinear parts, `K`-linearized with trace-dual bases of `K/F_p` (`trace_dual_K`,
  `trace_klin`, `FiniteField.algebraMap_trace_eq_sum_pow`).
* `square_hom_inv`: the statement for natural or dual modules of a factor of the cover of an
  explicit central product.
-/

namespace GroupIso.W9Cubic

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W5Cubic GroupIso.W6Cubic
  GroupIso.Deg2 Matrix
open scoped TensorProduct

section Coord

variable {k X Y : Type*} [Field k] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- A coordinate of an element of `I ⊗ Y` lies in `I`. -/
theorem coord_mem {I : Submodule k X} {t : X ⊗[k] Y}
    (ht : t ∈ LinearMap.range (LinearMap.rTensor Y I.subtype)) (β : Module.Dual k Y) :
    tensorCoord β t ∈ I := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.inductionOn with
  | tmul x y => simpa using I.smul_mem (β y) x.2
  | add s s' hs hs' => rw [map_add, map_add]; exact I.add_mem hs hs'

/-- An element of `X ⊗ Y` all of whose coordinates lie in `I` lies in `I ⊗ Y`. -/
theorem mem_of_coord [FiniteDimensional k Y] {I : Submodule k X} {t : X ⊗[k] Y}
    (h : ∀ β : Module.Dual k Y, tensorCoord β t ∈ I) :
    t ∈ LinearMap.range (LinearMap.rTensor Y I.subtype) := by
  let b := Module.finBasis k Y
  rw [tensor_eq_sum_coord b t]
  exact Submodule.sum_mem _ fun i _ => ⟨⟨_, h (b.coord i)⟩ ⊗ₜ b i, rfl⟩

theorem rTensor_map_id {X' : Type*} [AddCommGroup X'] [Module k X'] (f : X →ₗ[k] X')
    (g : Y →ₗ[k] Y) (t : X ⊗[k] Y) :
    LinearMap.rTensor Y f (TensorProduct.map LinearMap.id g t) =
      TensorProduct.map LinearMap.id g (LinearMap.rTensor Y f t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add s s' hs hs' => simp only [map_add, hs, hs']

theorem comm_map_id (g : Y →ₗ[k] Y) (t : X ⊗[k] Y) :
    TensorProduct.comm k X Y (TensorProduct.map LinearMap.id g t) =
      TensorProduct.map g LinearMap.id (TensorProduct.comm k X Y t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add s s' hs hs' => simp only [map_add, hs, hs']

end Coord

section Nat

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres}

theorem natAct_of {X : Type} [AddCommGroup X] [Module (ZMod p) X]
    {ρX : Representation (ZMod p) cp.Cover X} {j : cp.ι} {b : Bool}
    (h : Cited.IsNatFp cp j b ρX) :
    ∃ eX : X ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K),
      ∀ x v, eX (ρX x v) = Alg.natActD cp j b x *ᵥ eX v := h

end Nat

section Pullback

variable {F G V V' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V']

/-- **A simple subquotient `Z/J` covered by the image of a map equivariant modulo `J`** is
isomorphic to the subquotient of preimages. -/
theorem sq_pullback {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} (h : V' →ₗ[F] V)
    {J Z : Submodule F V} (hs : SQ A Z J) (hZ : Z ≤ LinearMap.range h ⊔ J)
    (he : ∀ g y, h (B g y) - A g (h y) ∈ J) :
    SQ B (Z.comap h) (J.comap h) ∧ SQIso B (Z.comap h) (J.comap h) A Z J := by
  have hinv : ∀ X : Submodule F V, Inv A X → J ≤ X → Inv B (X.comap h) := by
    intro X hX hJX g y hy
    show h (B g y) ∈ X
    have e : h (B g y) = (h (B g y) - A g (h y)) + A g (h y) := by abel
    rw [e]
    exact X.add_mem (hJX (he g y)) (hX g _ hy)
  refine ⟨⟨Submodule.comap_mono hs.le, hinv Z hs.invN hs.le, hinv J hs.invP le_rfl,
    fun X hPX hXN hX => ?_⟩, ⟨h, fun y hy => hy, fun y _ => Iff.rfl, fun z hz => ?_, ?_⟩⟩
  · have hY : Inv A (X.map h ⊔ J) := by
      intro g y hy
      obtain ⟨a, ⟨x, hx, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      rw [map_add]
      refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (hs.invP g b hb))
      have e : A g (h x) = h (B g x) - (h (B g x) - A g (h x)) := by abel
      rw [e]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, hX g x hx, rfl⟩)
        (Submodule.mem_sup_right (he g x))
    rcases hs.simple (X.map h ⊔ J) le_sup_right
      (sup_le (fun y hy => by obtain ⟨x, hx, rfl⟩ := hy; exact hXN hx) hs.le) hY with hJ | hZ'
    · left
      refine le_antisymm (fun x hx => ?_) hPX
      show h x ∈ J
      rw [← hJ]
      exact Submodule.mem_sup_left ⟨x, hx, rfl⟩
    · right
      refine le_antisymm hXN (fun y hy => ?_)
      have hy' : h y ∈ X.map h ⊔ J := hZ' ▸ hy
      obtain ⟨a, ⟨x, hx, hxa⟩, b, hb, hab⟩ := Submodule.mem_sup.1 hy'
      have hyx : y - x ∈ J.comap h := by
        show h (y - x) ∈ J
        rw [map_sub, ← hab, ← hxa]
        simpa using hb
      have := X.add_mem (hPX hyx) hx
      simpa using this
  · obtain ⟨a, ⟨y, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 (hZ hz)
    refine ⟨y, ?_, by simpa using J.neg_mem hb⟩
    show h y ∈ Z
    have := Z.sub_mem hz (hs.le hb)
    simpa using this
  · intro g y _
    exact he g y

end Pullback

section KLevel

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **No twisted natural module in the socle of `S/S^D`, over the defining field** (`tensor:insertion-support` (ii)). Let `D = F.derived` be a stable derived classical
group over `K`, `S = V_{s₁} ⊗_K V_{s₂}` a product of two twisted natural or dual modules and `U`
a third one. A `K`-linear map `χ : U → S` that is equivariant modulo the invariants `S^D` takes
values in `S^D`.

Proof: let `W` be the natural module of a second copy of `D`. In the cubic target
`T = V_{s₁} ⊗ V_{s₂} ⊗ W` of `D × D` the pairing submodule is `J(T) = S^D ⊗ W`, and `χ ⊗ W` maps
`U ⊗ W` to `T` equivariantly modulo `J(T)`. If `χ` did not take values in `S^D`, the image would
leave `J(T)` and give a simple submodule of `T/J(T)` isomorphic to a subquotient of `U ⊗ W`,
which occurs in degree two; `Classical.tensor_insertion_support` (ii) excludes this. -/
theorem sq_hom_K (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) (s₁ s₂ u : ℕ × Bool)
    (χ : (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] (Fin n → K))
    (hχ : ∀ g w, χ (oneRep p F u g w) - ((oneRep p F s₁).tprod (oneRep p F s₂)) g (χ w) ∈
      ((oneRep p F s₁).tprod (oneRep p F s₂)).invariants) (w : Fin n → K) :
    χ w ∈ ((oneRep p F s₁).tprod (oneRep p F s₂)).invariants := by
  classical
  set ns : Fin 2 → ℕ := fun _ => n
  set Fm : ∀ i : Fin 2, ClForm K (ns i) := fun _ => F
  have hF : KProd.InRange Fm 64 32 := fun _ => ⟨hV, hS.1, hS.2⟩
  set ρ₁ := sRep (Fm := Fm) p ((0 : Fin 2), s₁.1, s₁.2)
  set ρ₂ := sRep (Fm := Fm) p ((0 : Fin 2), s₂.1, s₂.2)
  set ρ₃ := sRep (Fm := Fm) p ((1 : Fin 2), 0, false)
  set ρU := sRep (Fm := Fm) p ((0 : Fin 2), u.1, u.2)
  set ρT := cubeRep ρ₁ ρ₂ ρ₃
  set I := ((oneRep p F s₁).tprod (oneRep p F s₂)).invariants
  have hins := tensor_insertion_support (p := p) hF ((0 : Fin 2), s₁.1, s₁.2)
    ((0 : Fin 2), s₂.1, s₂.2) ((1 : Fin 2), 0, false)
  -- the invariants of the first two positions
  have hI : ∀ y, y ∈ pB₃ ρ₁ ρ₂ ↔ y ∈ I := by
    intro y
    constructor
    · intro hy g
      exact hy (fun _ => g)
    · intro hy x
      exact hy (x 0)
  -- the pairing submodule is `S^D ⊗ W`
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ := slot_pair_invariants_left hF _ _ (by simp)
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ := slot_pair_invariants_left hF _ _ (by simp)
  set e := TensorProduct.assoc K (Fin n → K) (Fin n → K) (Fin n → K)
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ =
      (LinearMap.range (LinearMap.rTensor (Fin n → K) (pB₃ ρ₁ ρ₂).subtype)).map e.toLinearMap := by
    rw [pairingSub_eq_sup, hB₁, hB₂]
    simp only [submodule_bot_subtype, LinearMap.lTensor_zero, LinearMap.rTensor_zero,
      LinearMap.comp_zero, LinearMap.range_zero, bot_sup_eq]
    rw [LinearMap.range_comp]
    rfl
  have he : ∀ x t, e (TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ x) t) = ρT x (e t) := by
    intro x t
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ x) =
        ρT x ∘ₗ e.toLinearMap from LinearMap.congr_fun h t
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, ρT, cubeRep, Representation.tprod_apply]
  -- the map `U ⊗ W → T`
  set h : (Fin n → K) ⊗[K] (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) :=
    e.toLinearMap ∘ₗ LinearMap.rTensor (Fin n → K) χ
  set J := pairingSub ρ₁ ρ₂ ρ₃
  have hJinv : Inv (fun g => ρT g) J := by
    intro g x hx
    obtain ⟨w, rfl⟩ := hx
    exact ⟨paramRep _ _ _ g w, by rw [← LinearMap.comp_apply, pairingMap_equivariant]; rfl⟩
  have hhe : ∀ g y, h ((ρU.tprod ρ₃) g y) - ρT g (h y) ∈ J := by
    intro g y
    induction y using TensorProduct.inductionOn with
    | tmul a c =>
      rw [hJ]
      refine ⟨LinearMap.rTensor _ (pB₃ ρ₁ ρ₂).subtype
        (⟨χ (ρU g a) - (ρ₁.tprod ρ₂) g (χ a), (hI _).2 (hχ (g 0) a)⟩ ⊗ₜ ρ₃ g c), ⟨_, rfl⟩, ?_⟩
      simp only [h, LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul,
        LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
      rw [← he, TensorProduct.map_tmul, ← map_sub, ← TensorProduct.sub_tmul]
      rfl
    | add y y' hy hy' =>
      have e1 : h ((ρU.tprod ρ₃) g (y + y')) - ρT g (h (y + y')) =
          (h ((ρU.tprod ρ₃) g y) - ρT g (h y)) + (h ((ρU.tprod ρ₃) g y') - ρT g (h y')) := by
        simp only [map_add]
        abel
      rw [e1]
      exact J.add_mem hy hy'
  by_contra hw
  -- the image leaves `J`
  have hn : 0 < n := lt_of_lt_of_le (by norm_num) hS.1
  set z₀ : Fin n → K := Pi.single ⟨0, hn⟩ 1
  have hz₀ : z₀ ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [z₀] at this
  obtain ⟨β, hβ⟩ : ∃ β : Module.Dual K (Fin n → K), β z₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hz₀ ((Module.forall_dual_apply_eq_zero_iff K z₀).1 hc)
  have hout : h (w ⊗ₜ z₀) ∉ J := by
    intro hmem
    rw [hJ] at hmem
    obtain ⟨t, ht, hte⟩ := hmem
    have ht' : χ w ⊗ₜ z₀ ∈ LinearMap.range (LinearMap.rTensor (Fin n → K) (pB₃ ρ₁ ρ₂).subtype) := by
      have : t = χ w ⊗ₜ z₀ := by
        apply e.injective
        simpa [h] using hte
      rw [← this]
      exact ht
    have hc := coord_mem ht' β
    rw [tensorCoord_tmul] at hc
    apply hw
    have := (pB₃ ρ₁ ρ₂).smul_mem (β z₀)⁻¹ hc
    rw [smul_smul, inv_mul_cancel₀ hβ, one_smul] at this
    exact (hI _).1 this
  set M := LinearMap.range h ⊔ J
  have hMinv : Inv (fun g => ρT g) M := by
    intro g y hy
    obtain ⟨a, ⟨x, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (hJinv g b hb))
    have e1 : ρT g (h x) = h ((ρU.tprod ρ₃) g x) - (h ((ρU.tprod ρ₃) g x) - ρT g (h x)) := by abel
    rw [e1]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right (hhe g x))
  have hJM : J < M := lt_of_le_of_ne le_sup_right fun he' =>
    hout (he' ▸ Submodule.mem_sup_left ⟨_, rfl⟩)
  obtain ⟨Z, hJZ, hZM, hsZ⟩ := exists_sq_above hJinv hMinv hJM
  obtain ⟨hs₀, hiso₀⟩ := sq_pullback (B := fun g => (ρU.tprod ρ₃) g) h hsZ hZM hhe
  have hne₀ : Z.comap h ≠ J.comap h := by
    intro he'
    exact absurd (ne_of_sqIso hsZ (ne_of_gt hJZ) (sqIso_symm hs₀ hsZ hiso₀)) (by simpa using he')
  apply hins.2.2 Z ⟨hJZ, hsZ.invN, hsZ.invP, hsZ.simple⟩
  exact ⟨some ((0 : Fin 2), u.1, u.2), some ((1 : Fin 2), 0, false), Z.comap h, J.comap h,
    ⟨lt_of_le_of_ne hs₀.le (Ne.symm hne₀), hs₀.invN, hs₀.invP, hs₀.simple⟩,
    sqIso_symm hs₀ hsZ hiso₀⟩

end KLevel

section Trace

variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Algebra (ZMod q) K]

/-- **Trace-dual bases** of `K/F_p`: `y = ∑ Tr(y c'_i) c_i = ∑ Tr(y c_i) c'_i`. -/
theorem trace_dual_K [FiniteDimensional (ZMod q) K] [Algebra.IsSeparable (ZMod q) K] :
    ∃ (m : ℕ) (c c' : Fin m → K),
      (∀ y, ∑ i, algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (y * c' i)) * c i = y) ∧
      (∀ y, ∑ i, algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (y * c i)) * c' i = y) := by
  classical
  set b := Module.finBasis (ZMod q) K
  have hB := traceForm_nondegenerate (ZMod q) K
  set b' := (Algebra.traceForm (ZMod q) K).dualBasis hB b
  have hd : ∀ i j, Algebra.trace (ZMod q) K (b i * b' j) = if i = j then 1 else 0 := fun i j =>
    LinearMap.BilinForm.apply_dualBasis_right hB (Algebra.traceForm_isSymm (ZMod q)) b i j
  have hrepr : ∀ y i, b.repr y i = Algebra.trace (ZMod q) K (y * b' i) := by
    intro y i
    conv_rhs => rw [← b.sum_repr y]
    simp only [Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, hd, smul_eq_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hrepr' : ∀ y i, b'.repr y i = Algebra.trace (ZMod q) K (y * b i) := fun y i =>
    LinearMap.BilinForm.dualBasis_repr_apply hB b y i
  refine ⟨_, b, b', fun y => ?_, fun y => ?_⟩
  · conv_rhs => rw [← b.sum_repr y]
    exact Finset.sum_congr rfl fun i _ => by rw [hrepr, Algebra.smul_def]
  · conv_rhs => rw [← b'.sum_repr y]
    exact Finset.sum_congr rfl fun i _ => by rw [hrepr', Algebra.smul_def]

variable {S : Type} [AddCommGroup S] [Module K S]

/-- An additive map out of `K` commutes with the scalars of the prime field. -/
theorem addHom_algebraMap (Θ : K →+ S) (r : ZMod q) (y : K) :
    Θ (algebraMap (ZMod q) K r * y) = algebraMap (ZMod q) K r • Θ y := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, (k : ZMod q) = r := ⟨r.val, ZMod.natCast_zmod_val r⟩
  rw [map_natCast, ← nsmul_eq_mul, map_nsmul, Nat.cast_smul_eq_nsmul]

/-- **`K`-linearization with trace-dual bases**: `y ↦ ∑ c_i Θ(c'_i y)` is `K`-linear. -/
theorem trace_klin {m : ℕ} {c c' : Fin m → K}
    (h1 : ∀ y, ∑ i, algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (y * c' i)) * c i = y)
    (h2 : ∀ y, ∑ i, algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (y * c i)) * c' i = y)
    (Θ : K →+ S) (d : K) : ∑ i, c i • Θ (c' i * d) = d • ∑ i, c i • Θ (c' i) := by
  have hc : ∀ i, Θ (c' i * d) =
      ∑ l, algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (c' i * d * c l)) • Θ (c' l) := by
    intro i
    conv_lhs => rw [← h2 (c' i * d)]
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => addHom_algebraMap Θ _ _
  calc ∑ i, c i • Θ (c' i * d)
      = ∑ l, (∑ i, algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (d * c l * c' i)) * c i) •
          Θ (c' l) := by
        simp only [hc, Finset.smul_sum, Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (c i), show c' i * d * c l = d * c l * c' i by ring]
    _ = d • ∑ i, c i • Θ (c' i) := by
        simp only [h1, Finset.smul_sum, smul_smul]

end Trace

section Frob

variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [CharP K q] {n : ℕ}

theorem fv_fv (a b : ℕ) (v : Fin n → K) : fv q a (fv q b v) = fv q (b + a) v := by
  funext i
  simp only [fv, fr_apply, ← pow_mul, pow_add]

end Frob

section Descent

variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Fintype K] [CharP K q]
  [Algebra (ZMod q) K] {f n : ℕ} {G : Type} [Group G] {V Va Vb : Type} [AddCommGroup V]
  [Module (ZMod q) V] [AddCommGroup Va] [Module (ZMod q) Va] [AddCommGroup Vb]
  [Module (ZMod q) Vb]

/-- **Prime-field descent of the square socle exclusion** (`tensor:insertion-support`). Let `V, V_a, V_b`
be `F_p`-representations identified additively with `K^n` so that their Frobenius twists are the
`K`-representations `τ(r), τ_a(r), τ_b(r)`. If, for every twisted component
`S_s = K^n[0] ⊗_K K^n[s]` of `V_a ⊗_{F_p} V_b` (`W6Cubic.pairMap`) and every twist `t`, a `K`-linear
map `K^n[t] → S_s` equivariant modulo `S_s^G` takes values in `S_s^G`, then every `F_p`-linear map
`V → V_a ⊗ V_b` equivariant modulo the invariants takes values in the invariants. An
`F_p`-linear map out of `K^n` is the sum of its semilinear parts, which are `K`-linearized with
trace-dual bases of `K/F_p`. -/
theorem square_descent (hK : Fintype.card K = q ^ f) (e : V ≃+ (Fin n → K))
    (ea : Va ≃+ (Fin n → K)) (eb : Vb ≃+ (Fin n → K)) {ρ : Representation (ZMod q) G V}
    {ρa : Representation (ZMod q) G Va} {ρb : Representation (ZMod q) G Vb}
    {τ τa τb : ℕ → Representation K G (Fin n → K)}
    (tw : ∀ r x v, fv q r (e (ρ x v)) = τ r x (fv q r (e v)))
    (twa : ∀ r x v, fv q r (ea (ρa x v)) = τa r x (fv q r (ea v)))
    (twb : ∀ r x v, fv q r (eb (ρb x v)) = τb r x (fv q r (eb v)))
    (hKs : ∀ (s : Fin f) (t : ℕ) (χ : (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] (Fin n → K)),
      (∀ x w, χ (τ t x w) - ((τa 0).tprod (τb s)) x (χ w) ∈ ((τa 0).tprod (τb s)).invariants) →
        ∀ w, χ w ∈ ((τa 0).tprod (τb s)).invariants)
    (F₀ : V →ₗ[ZMod q] Va ⊗[ZMod q] Vb)
    (hf : ∀ x v, F₀ (ρ x v) - (ρa.tprod ρb) x (F₀ v) ∈ (ρa.tprod ρb).invariants) :
    ∀ v, F₀ v ∈ (ρa.tprod ρb).invariants := by
  have : FiniteDimensional (ZMod q) K := Module.Finite.of_finite
  have hPM := pairMap_bijective (p := q) (f := f) ea eb hK 0
  -- it suffices to prove that every component of `F₀ v` is invariant
  suffices hcomp : ∀ (s : Fin f) v,
      pairMap f ea eb 0 (F₀ v) s ∈ ((τa 0).tprod (τb s)).invariants by
    intro v x
    apply hPM.1
    funext s
    rw [pairMap_equivariant ea eb ρa ρb τa τb twa twb 0 x (F₀ v) s]
    exact hcomp s v x
  intro s
  -- the component as a function on `V`
  have hφ : ∀ x v, pairMap f ea eb 0 (F₀ (ρ x v)) s -
      ((τa 0).tprod (τb s)) x (pairMap f ea eb 0 (F₀ v) s) ∈ ((τa 0).tprod (τb s)).invariants := by
    intro x v
    have h1 := pairMap_mem_invariants (p := q) ea eb ρa ρb τa τb twa twb 0 s (hf x v)
    rwa [map_sub, Pi.sub_apply, pairMap_equivariant ea eb ρa ρb τa τb twa twb 0 x (F₀ v) s] at h1
  -- in coordinates
  let ψ : (Fin n → K) →+ (Fin n → K) ⊗[K] (Fin n → K) :=
    ((Pi.evalAddMonoidHom _ s).comp ((pairMap f ea eb 0).comp F₀.toAddMonoidHom)).comp
      e.symm.toAddMonoidHom
  have hψe : ∀ w, ψ w = pairMap f ea eb 0 (F₀ (e.symm w)) s := fun w => rfl
  have h0 : ∀ x w, e.symm (τ 0 x w) = ρ x (e.symm w) := by
    intro x w
    apply e.injective
    have := tw 0 x (e.symm w)
    rw [fv_zero, fv_zero, AddEquiv.apply_symm_apply] at this
    rw [AddEquiv.apply_symm_apply, this]
  have hψ : ∀ x w, ψ (τ 0 x w) - ((τa 0).tprod (τb s)) x (ψ w) ∈
      ((τa 0).tprod (τb s)).invariants := by
    intro x w
    rw [hψe, hψe, h0]
    exact hφ x _
  -- trace-dual bases
  obtain ⟨m, c, c', h1, h2⟩ := trace_dual_K (q := q) (K := K)
  have hcancel : ∀ (t : Fin f) (w : Fin n → K), fv q t (fv q (f - t) w) = w := by
    intro t w
    rw [fv_fv, Nat.sub_add_cancel t.2.le, fv_mod hK, Nat.mod_self, fv_zero]
  have hkey : ∀ (t : Fin f) x w, fv q t (τ (f - t) x w) = τ 0 x (fv q t w) := by
    intro t x w
    obtain ⟨w₁, rfl⟩ := fv_surjective (K := K) (p := q) (n := n) (f - t) w
    obtain ⟨v, rfl⟩ := e.surjective w₁
    rw [← tw, hcancel, hcancel]
    have := tw 0 x v
    rwa [fv_zero, fv_zero] at this
  -- the `K`-linearized semilinear parts
  let θ : Fin f → (Fin n → K) → K →+ (Fin n → K) ⊗[K] (Fin n → K) := fun t w =>
    ψ.comp ((AddMonoidHom.mk' (fv q t) (fv_add t)).comp
      (AddMonoidHom.mk' (fun y : K => y • w) fun y y' => add_smul y y' w))
  have hθ : ∀ t w y, θ t w y = ψ (fv q t (y • w)) := fun _ _ _ => rfl
  let χ : Fin f → (Fin n → K) →ₗ[K] (Fin n → K) ⊗[K] (Fin n → K) := fun t =>
    { toFun := fun w => ∑ i, c i • θ t w (c' i)
      map_add' := fun w w' => by
        simp only [hθ, smul_add, fv_add, map_add, ← Finset.sum_add_distrib]
      map_smul' := fun d w => by
        have := trace_klin h1 h2 (θ t w) d
        simp only [hθ, smul_smul, RingHom.id_apply] at this ⊢
        rw [← this] }
  have hχ : ∀ t w, χ t w = ∑ i, c i • ψ (fv q t (c' i • w)) := fun _ _ => rfl
  have hχinv : ∀ t w, χ t w ∈ ((τa 0).tprod (τb s)).invariants := by
    intro t
    refine hKs s (f - t) (χ t) fun x w => ?_
    rw [hχ, hχ, map_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, ← smul_sub, ← map_smul, hkey]
    exact Submodule.smul_mem _ _ (hψ x _)
  -- the reconstruction `ψ = ∑_t χ_t ∘ fv (f - t)`
  have hfin : Module.finrank (ZMod q) K = f := by
    have hc := Module.card_eq_pow_finrank (K := ZMod q) (V := K)
    rw [hK, ZMod.card] at hc
    exact (Nat.pow_right_injective (Fact.out : q.Prime).two_le hc).symm
  have hfr : ∀ i, ∑ t : Fin f, fr q t (c' i) =
      algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (c' i)) := by
    intro i
    rw [FiniteField.algebraMap_trace_eq_sum_pow, hfin, Nat.card_zmod,
      ← Fin.sum_univ_eq_sum_range]
    rfl
  have hrec : ∀ w, ψ w = ∑ t : Fin f, χ t (fv q (f - t) w) := by
    intro w
    have hsm : ∀ r : ZMod q, ψ (algebraMap (ZMod q) K r • w) = algebraMap (ZMod q) K r • ψ w := by
      intro r
      have := addHom_algebraMap (ψ.comp (AddMonoidHom.mk' (fun y : K => y • w)
        fun y y' => add_smul y y' w)) r 1
      simpa using this
    have hsum : ∀ i, ∑ t : Fin f, ψ (fr q t (c' i) • w) =
        ψ ((∑ t : Fin f, fr q t (c' i)) • w) := by
      intro i
      rw [Finset.sum_smul, map_sum]
    simp only [hχ, fv_smul, hcancel]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hsum, hfr, hsm, smul_smul]
    rw [← Finset.sum_smul]
    have h11 := h1 1
    simp only [one_mul] at h11
    rw [show ∑ i, c i * algebraMap (ZMod q) K (Algebra.trace (ZMod q) K (c' i)) = 1 by
      rw [← h11]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _, one_smul]
  intro v
  have hv : pairMap f ea eb 0 (F₀ v) s = ψ (e v) := by rw [hψe, AddEquiv.symm_apply_apply]
  rw [hv, hrec]
  exact Submodule.sum_mem _ fun t _ => hχinv t _

end Descent

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres}

/-- **No natural module in the socle of `A/A^G`, over `F_p`** (`tensor:insertion-support` (ii), for a cubic target `T = V_a ⊗ V_b ⊗ W` whose third position `W`
lies on another factor; `tensor:insertion-support` for the prime-field module). Let `V`, `V_a`, `V_b` be
natural or dual modules (over `F_p`) of one stable factor `G_j` of the cover of a valid explicit
central product, and `A = V_a ⊗_{F_p} V_b`. Every `F_p`-linear map `f : V → A` that is equivariant
modulo the invariants `A^G` takes values in `A^G`: `Hom_G(V, A/A^G) = 0`.

Proved from `square_descent` (`tensor:insertion-support`: over `K = K_j`, `A` is the direct sum of the
twisted squares `V_a ⊗_K V_b^{[r]}`, and an `F_p`-linear equivariant map from `V` splits into
semilinear parts, each a `K`-linear map from a twist of `V`) and `sq_hom_K` (for the square of one
factor with a third position on an independent copy of the factor, `tensor_insertion_support`
(ii)). -/
theorem square_hom_inv (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {V Va Vb : Type}
    [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup Va] [Module (ZMod p) Va]
    [AddCommGroup Vb] [Module (ZMod p) Vb] {ρ : Representation (ZMod p) cp.Cover V}
    {ρa : Representation (ZMod p) cp.Cover Va} {ρb : Representation (ZMod p) cp.Cover Vb}
    {j : cp.ι} {b ba bb : Bool} (h : Cited.IsNatFp cp j b ρ) (ha : Cited.IsNatFp cp j ba ρa)
    (hb : Cited.IsNatFp cp j bb ρb) (f : V →ₗ[ZMod p] Va ⊗[ZMod p] Vb)
    (hf : ∀ x v, f (ρ x v) - (ρa.tprod ρb) x (f v) ∈ (ρa.tprod ρb).invariants) :
    ∀ v, f v ∈ (ρa.tprod ρb).invariants := by
  obtain ⟨e, he⟩ := natAct_of h
  obtain ⟨ea, hea⟩ := natAct_of ha
  obtain ⟨eb, heb⟩ := natAct_of hb
  obtain ⟨hFv, hFp⟩ := hcp.factors _ (List.getElem_mem j.2)
  have hS := hst _ (List.getElem_mem j.2)
  subst hFp
  have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
  have : CharP (cp.factors[j]).K (cp.factors[j]).field.p := Cl2.charP_K
  let _ : Fintype (cp.factors[j]).K := Cl2.fintypeK hFv.field
  have hd := Cl2.toClForm_derived hFv.field hFv.form
  have hV := Cl2.toClForm_valid hFv.field hFv.form
  have hSt := Cl2.toClForm_stable hFv.field hFv.form hS
  have hπ : Function.Surjective (piJ hd) := by
    intro y
    refine ⟨Pi.mulSingle (M := fun i : cp.ι => ↥(cp.factors[i]).group) j
      ((MulEquiv.subgroupCongr hd.symm).symm y), ?_⟩
    simp [piJ]
  refine square_descent (Cl2.card_K hFv.field) e ea eb (twist_slot hd ρ b e he)
    (twist_slot hd ρa ba ea hea) (twist_slot hd ρb bb eb heb) ?_ f hf
  intro s t χ hχ w x
  refine sq_hom_K (p := (cp.factors[j]).field.p) (Cl2.toClForm (cp.factors[j])) hV hSt
    (0, ba) (s, bb) (t, b) χ (fun g w => ?_) w (piJ hd x)
  obtain ⟨x', rfl⟩ := hπ g
  intro g'
  obtain ⟨x'', rfl⟩ := hπ g'
  exact hχ x' w x''

end GroupIso.W9Cubic
