import GroupIso.ThreeTensor.Alg3.W17Ax.Odd
import GroupIso.ThreeTensor.Alg3.W16Ax.Linear2

/-!
# Mixed products of `SL_n(K)` in characteristic two

`cubic_witness_linear_mixed_char2`: for `D = SL_n(K)` (`n ≥ 64`) over a finite field `K` of
characteristic `2` (any size, `F_2` included) and a cubic product `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}`
of twisted natural and dual modules with congruent exponents, neither all natural nor all dual,
every simple subquotient `N/P` of `T` that does not occur in degree at most two has an actual
submodule `Q ≤ T` as required by the socle argument of `cubic:socle-witness`. This is the case
`p = 2` of the mixed type-`A` product, `cubic:mixed-powers` ("For `p = 2`, the first listed simple
is `V^{[1]} ⊗ V^*` by Steinberg's theorem and is lower degree. The entire mixed product therefore
has at most one type outside the quadratic list, namely `ω₂ + ω_{n-1}`. The socle argument applies
directly"). Proof, in coordinates where `T` is `V ⊗ V ⊗ V^*` (the odd position last):

* the symmetric tensors `S = Tp` contain the alternating ones `Alt`; `1 - (12)` maps `T` into
  `Alt` with kernel `S`, and `f ↦ (f(i, i, k))` maps `S` to `V^{[1]} ⊗ V^*` with kernel `Alt`
  (the quadratic form of a symmetric bilinear form is additive when `2 = 0`, `phi2_act3`); this is
  the module `V^{[1]} ⊗ V^*` of `cubic:mixed-powers`, here an explicit layer;
* on `Alt`, the contraction maps onto `V` with kernel `KA`, and `KA / AA` is simple, `AA` being the
  intersection with the insertion of `V` (`GroupIso.W17Ax.simpleA`, by root elements);
* hence every simple subquotient of `T` occurs in degree at most two or is isomorphic to `KA / AA`
  (the type `ω₂ + ω_{n-1}`), and `KA` is the actual submodule (`witness_m2`).
-/

namespace GroupIso.W17Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W11Ax GroupIso.W12Ax Matrix
open scoped TensorProduct Kronecker

/-! ## The layer `V^{[1]} ⊗ V^*` -/

section Frob

variable {K : Type} [Field K] {n : ℕ}

/-- **`(f(i, i, k))` transforms by `h^{[1]} ⊗ C`** (`2 = 0`, `f` symmetric in its first two
positions), for the action `h ⊗ h ⊗ C`. -/
theorem phi2_act3 (h2 : (2 : K) = 0) {f : Idx n → K} (hf : ∀ a b c, f (b, a, c) = f (a, b, c))
    (h C : Matrix (Fin n) (Fin n) K) :
    W16Ax.phi2 (act3 h h C f) = (h.map (· ^ 2) ⊗ₖ C) *ᵥ W16Ax.phi2 f := by
  funext ⟨i, j⟩
  rw [W16Ax.phi2_apply, act3_apply]
  have hG : ∀ a b, (∑ c, C j c * f (b, a, c)) = ∑ c, C j c * f (a, b, c) := fun a b => by
    simp only [hf]
  have := W16Ax.bi_sq_sum h2 (G := fun a b => ∑ c, C j c * f (a, b, c)) hG (h i)
  simp only [W16Ax.bi] at this
  simp only
  rw [this]
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.map_apply,
    W16Ax.phi2_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

theorem alt_le_Tp (h2 : (2 : K) = 0) : (Alt : Submodule K (Idx n → K)) ≤ Tp := by
  intro f hf
  rw [mem_Tp']
  intro i j k
  rw [(mem_Alt.1 hf).1 i j k]
  linear_combination -f (i, j, k) * h2

theorem mem_Alt_of_Tp (h2 : (2 : K) = 0) {f : Idx n → K} (hf : f ∈ Tp)
    (hd : ∀ i k, f (i, i, k) = 0) : f ∈ Alt := by
  refine mem_Alt.2 ⟨fun i j k => ?_, hd⟩
  rw [mem_Tp'.1 hf i j k]
  linear_combination f (i, j, k) * h2

end Frob

/-! ## Simple subquotients in characteristic two -/

section Generic

variable {k G W V V' : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
  [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- **Classification of the simple subquotients of the mixed product in characteristic two.** `W`
has invariant subspaces `A ≤ S`, a map `u` into `A` with kernel `S`, a map `d` on `S` to a module
`V'` (of degree two) with kernel `A`, and a half `A ⊇ KA ⊇ AA` with a map `c` to `V`. Then every
simple subquotient of `W` is isomorphic to a simple subquotient of `V`, to one of `V'`, or to
`KA / AA`. -/
theorem classify_m2 {ρ : Representation k G W} {σ : Representation k G V}
    {σ' : Representation k G V'} {c : W →ₗ[k] V} {ι : V →ₗ[k] W} {S A KA AA : Submodule k W}
    (u : W →ₗ[k] W) (d : W →ₗ[k] V') (hS : Inv ρ S) (hA : Inv ρ A)
    (hu : ∀ g x, u (ρ g x) = ρ g (u x)) (huker : ∀ x, u x = 0 → x ∈ S) (huA : ∀ x, u x ∈ A)
    (hd : ∀ g, ∀ x ∈ S, d (ρ g x) = σ' g (d x)) (hdker : ∀ x ∈ S, d x = 0 → x ∈ A)
    (hAS : A ≤ S) (hc : ∀ g x, c (ρ g x) = σ g (c x)) (H : Half ρ σ c ι A KA AA)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) :
    (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') ∨
      (∃ N' P', IsSimpleSubquot σ' N' P' ∧ SubquotIso ρ N P σ' N' P') ∨
      SubquotIso ρ N P ρ KA AA := by
  rcases sq_split hs hS with ⟨hs₁, hi₁⟩ | ⟨hs₁, hi₁⟩
  · rcases sq_split hs₁ hA with ⟨hs₂, hi₂⟩ | ⟨hs₂, hi₂⟩
    · have hi₁₂ := subquotIso_trans hs.invN hs₁.invN hi₁ hi₂
      rcases classify_half hc H hs₂ inf_le_right with ⟨N', P', hs₃, hi₃⟩ | hi₃
      · exact Or.inl ⟨N', P', hs₃, subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃⟩
      · exact Or.inr (Or.inr (subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃))
    · have hle : N ⊓ S ⊔ A ≤ S := sup_le inf_le_right hAS
      obtain ⟨hs₃, hi₃⟩ := sq_map d hs₂ (fun g x hx => hd g x (hle hx))
        (fun x hx h0 => Submodule.mem_sup_right (hdker x (hle hx) h0))
      exact Or.inr (Or.inl ⟨_, _, hs₃, subquotIso_trans hs.invN hs₁.invN hi₁
        (subquotIso_trans hs₁.invN hs₂.invN hi₂ hi₃)⟩)
  · obtain ⟨hs₂, hi₂⟩ := sq_map u hs₁ (fun g x _ => hu g x)
      (fun x _ h0 => Submodule.mem_sup_right (huker x h0))
    have hle : (N ⊔ S).map u ≤ A := by
      rintro _ ⟨x, -, rfl⟩
      exact huA x
    have hi₁₂ := subquotIso_trans hs.invN hs₁.invN hi₁ hi₂
    rcases classify_half hc H hs₂ hle with ⟨N', P', hs₃, hi₃⟩ | hi₃
    · exact Or.inl ⟨N', P', hs₃, subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃⟩
    · exact Or.inr (Or.inr (subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃))

/-- **The witness for the socle argument** (`cubic:socle-witness`, `cubic:mixed-powers`): if a simple
subquotient `N/P` of the mixed product is not of degree type, then `KA` is an actual submodule
containing a copy of `N/P` all of whose simple subquotients are of degree type or isomorphic to
`N/P`. -/
theorem witness_m2 {ρ : Representation k G W} {σ : Representation k G V}
    {σ' : Representation k G V'} {c : W →ₗ[k] V} {ι : V →ₗ[k] W} {S A KA AA : Submodule k W}
    (u : W →ₗ[k] W) (d : W →ₗ[k] V') (hS : Inv ρ S) (hA : Inv ρ A)
    (hu : ∀ g x, u (ρ g x) = ρ g (u x)) (huker : ∀ x, u x = 0 → x ∈ S) (huA : ∀ x, u x ∈ A)
    (hd : ∀ g, ∀ x ∈ S, d (ρ g x) = σ' g (d x)) (hdker : ∀ x ∈ S, d x = 0 → x ∈ A)
    (hAS : A ≤ S) (hc : ∀ g x, c (ρ g x) = σ g (c x)) (H : Half ρ σ c ι A KA AA)
    (Deg : Submodule k W → Submodule k W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    (hDeg' : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ' N' P' ∧ SubquotIso ρ N P σ' N' P') → Deg N P)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule k W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  rcases classify_m2 u d hS hA hu huker huA hd hdker hAS hc H hs with h | h | hi
  · exact absurd (hDeg N P hs h) hnd
  · exact absurd (hDeg' N P hs h) hnd
  · have hsK : IsSimpleSubquot ρ KA AA := isSimpleSubquot_of_iso hs H.invK H.invA H.AK hi
    have hi' := subquotIso_symm hs.invN H.invK H.invA hi
    refine ⟨KA, H.invK, ⟨KA, AA, le_rfl, hsK, hi'⟩, fun N' P' hN' hs' => ?_⟩
    rcases classify_half hc H hs' (hN'.trans H.KT) with h | h
    · exact Or.inl (hDeg N' P' hs' h)
    · exact Or.inr (subquotIso_trans hs'.invN H.invK h hi')

end Generic

/-! ## The mixed product in coordinates -/

section Main

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- **The witness from coordinates of the cubic product in characteristic two.** -/
theorem witness_cube_char2 (hp : p = 2) (hn : 64 ≤ n) (s₁ s₂ s₃ s : Slot 1)
    (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) ≃ₗ[K] (Idx n → K))
    (he : ∀ g x, e (cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₃) g x) =
        actM (Hm p s.2.1 s.2.2 g) (e x)) :
    let ρT := cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  classical
  intro ρT N P hs hnd
  replace he : ∀ g x, e (ρT g x) = actM (Hm p s.2.1 s.2.2 g) (e x) := he
  have h2 : (2 : K) = 0 := by
    have := CharP.cast_eq_zero K p
    rw [hp] at this
    exact_mod_cast this
  set r := s.2.1
  set d := s.2.2
  set H := Hm (K := K) (n := n) p r d with hH
  have hdet : ∀ g, (H g).det = 1 := fun g => det_phi _ _ (g 0).2
  have hsurj : ∀ h : Matrix (Fin n) (Fin n) K, h.det = 1 → ∃ g, H g = h := by
    intro h hh
    obtain ⟨g₀, hg₀, hφ⟩ := exists_phi_eq (p := p) r d hh
    exact ⟨fun _ => ⟨g₀, hg₀⟩, hφ⟩
  let σ := sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s
  have hσ : ∀ g v, σ g v = H g *ᵥ v := by
    intro g v
    simp only [σ]
    rw [sRep_eq_Hm (Nat.ModEq.refl _)]
    rfl
  let σ' := (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p
    ((0 : Fin 1), r + 1, d)).tprod
    (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p
      ((0 : Fin 1), r, !d))
  have hσ' : ∀ g y, (W16Ax.basis2 n K).equivFun (σ' g y) =
      ((H g).map (· ^ 2) ⊗ₖ ((H g)⁻¹)ᵀ) *ᵥ (W16Ax.basis2 n K).equivFun y := by
    intro g y
    have hpow : (fun x : K => x ^ p) = fun x => x ^ 2 := by funext x; rw [hp]
    have h1 : Hm p (r + 1) d g = (Hm p r d g).map (· ^ 2) := by
      simp only [Hm]
      rw [W16Ax.twistDualHom_succ, hpow]
    simp only [σ', Representation.tprod_apply]
    rw [sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm_not (d := d) rfl (Nat.ModEq.refl _)]
    simp only
    rw [h1]
    exact W16Ax.basis2_equivariant _ _ y
  have he' : ∀ g y, ρT g (e.symm y) = e.symm (actM (H g) y) := fun g y => by
    apply e.injective
    rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  -- the maps
  let c : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] (Fin n → K) := con ∘ₗ (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K)
  have hc : ∀ g x, c (ρT g x) = σ g (c x) := fun g x => by
    simp only [c, LinearMap.comp_apply, LinearEquiv.coe_coe, he, con_actM (hdet g), hσ]
  let u : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) := (e.symm : (Idx n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))) ∘ₗ (LinearMap.id - swp) ∘ₗ
    (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K)
  have hu : ∀ g x, u (ρT g x) = ρT g (u x) := fun g x => by
    simp only [u, LinearMap.comp_apply, LinearEquiv.coe_coe, he, he', LinearMap.sub_apply,
      LinearMap.id_apply, map_sub, swp_actM]
  have huker : ∀ x, u x = 0 → x ∈ Tp.comap (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K) := fun x h0 => by
    simp only [u, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h0
    exact mem_Tp.2 h0.symm
  have huA : ∀ x, u x ∈ Alt.comap (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K) := fun x => by
    change e (e.symm _) ∈ Alt
    rw [LinearEquiv.apply_symm_apply]
    exact ⟨e x, rfl⟩
  let dd : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] ((Fin n → K) ⊗[K] (Fin n → K)) := ((W16Ax.basis2 n K).equivFun.symm : (Fin n × Fin n → K) →ₗ[K] ((Fin n → K) ⊗[K] (Fin n → K))) ∘ₗ
    W16Ax.phi2 ∘ₗ (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K)
  have hdd : ∀ g, ∀ x ∈ Tp.comap (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K), dd (ρT g x) = σ' g (dd x) := by
    intro g x hx
    apply (W16Ax.basis2 n K).equivFun.injective
    have hf : ∀ a b c', e x (b, a, c') = e x (a, b, c') := mem_Tp'.1 hx
    simp only [dd, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he,
      hσ', actM, phi2_act3 h2 hf]
  have hddker : ∀ x ∈ Tp.comap (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K), dd x = 0 →
      x ∈ Alt.comap (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K) := by
    intro x hx h0
    simp only [dd, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff] at h0
    exact mem_Alt_of_Tp h2 hx fun i j => congrFun h0 (i, j)
  have hins : ∀ g v, (e.symm : (Idx n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))) (insM (σ g v)) =
      ρT g ((e.symm : (Idx n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))) (insM v)) := fun g v => by
    simp only [LinearEquiv.coe_coe, he', hσ, insS_actM (hdet g)]
  have HA : Half ρT σ c ((e.symm : (Idx n → K) →ₗ[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))) ∘ₗ insM)
      (Alt.comap (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K)) (KA.comap (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K))
      (AA.comap (e : ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) →ₗ[K] Idx n → K)) := by
    refine ⟨inv_comap e he hdet slInv_KA, inv_comap e he hdet slInv_AA,
      Submodule.comap_mono inf_le_left, Submodule.comap_mono inf_le_left,
      fun x hx h0 => ⟨hx, h0⟩, e.symm.injective.comp (insS_injective (by omega) _), hins, ?_,
      simple_comap e he hsurj (fun Y hY h1 h3 => simpleA (by omega) hY h1 h3)⟩
    intro x hx
    obtain ⟨v, hv⟩ := (show e x ∈ AA from hx).2
    refine ⟨v, ?_⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hv, LinearEquiv.symm_apply_apply]
  exact witness_m2 u dd (inv_comap e he hdet slInv_Tp) (inv_comap e he hdet slInv_Alt) hu huker
    huA hdd hddker (Submodule.comap_mono (alt_le_Tp h2)) hc HA (OccursDeg2 (p := p) ρT)
    (fun N P hs h => occursDeg2_of_slot ρT s hs h)
    (fun N P _ h => by
      obtain ⟨N', P', hs', hi⟩ := h
      exact ⟨some ((0 : Fin 1), r + 1, d), some ((0 : Fin 1), r, !d), N', P', hs', hi⟩) hs hnd

/-- **The mixed products of `SL_n(K)` in characteristic two** (`cubic:mixed-powers`, with
`cubic:highest-weight-setup` and the socle argument of `cubic:socle-witness`). Let `D = SL_n(K)` (`n ≥ 64`) over a finite
field `K` of characteristic `2`, as the one-factor product `KProd K ns Fm`, and let
`T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}` be a product of twisted natural and dual modules with exponents
congruent modulo `[K : F_p]`, neither all natural nor all dual. If a simple subquotient `N/P` of
`T` does not occur in degree at most two, there is a `D`-submodule `Q ≤ T` that has a simple
subquotient isomorphic to `N/P` and every simple subquotient of which occurs in degree at most two
or is isomorphic to `N/P`. -/
theorem cubic_witness_linear_mixed_char2 (hp : p = 2) (hn : 64 ≤ n) (s₁ s₂ s₃ : Slot 1)
    (h₁₂ : s₁.2.1 ≡ s₂.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (h₁₃ : s₁.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)])
    (hmix : ¬(s₁.2.2 = s₂.2.2 ∧ s₁.2.2 = s₃.2.2)) :
    let ρT := cubeRep
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => (ClForm.linear : ClForm K n)) p s₃)
    ∀ N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
      IsSimpleSubquot ρT N P → ¬OccursDeg2 (p := p) ρT N P →
      ∃ Q : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))),
        (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
          OccursDeg2 (p := p) ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  have h₂₃ : s₂.2.1 ≡ s₃.2.1 [MOD Cited.twistPeriod p (ClForm.linear : ClForm K n)] :=
    h₁₂.symm.trans h₁₃
  have hnot : ∀ a b : Bool, a ≠ b → b = !a := by decide
  by_cases hd₁₂ : s₁.2.2 = s₂.2.2
  · -- the dual or natural odd position is the third
    have hd₃ := hnot _ _ (fun h => hmix ⟨hd₁₂, h⟩)
    refine witness_cube_char2 hp hn s₁ s₂ s₃ s₁ (basisT n K).equivFun fun g x => ?_
    simp only [cubeRep, Representation.tprod_apply]
    rw [sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm h₁₂, sRep_eq_Hm_not hd₃ h₁₃, ← hd₁₂,
      basisT_equivariant3]
    rfl
  · by_cases hd₁₃ : s₁.2.2 = s₃.2.2
    · -- the odd position is the second
      have hd₂ := hnot _ _ hd₁₂
      refine witness_cube_char2 hp hn s₁ s₂ s₃ s₁
        ((basisT n K).equivFun.trans (LinearEquiv.funCongrLeft K K (r23 n))) fun g x => ?_
      simp only [cubeRep, Representation.tprod_apply, LinearEquiv.trans_apply,
        LinearEquiv.funCongrLeft_apply]
      rw [sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm_not hd₂ h₁₂, sRep_eq_Hm h₁₃, ← hd₁₃,
        basisT_equivariant3]
      exact act3_r23 _ _ _ _
    · -- the odd position is the first
      have hd₂₃ : s₂.2.2 = s₃.2.2 := by
        revert hd₁₂ hd₁₃; cases s₁.2.2 <;> cases s₂.2.2 <;> cases s₃.2.2 <;> decide
      have hd₁ : s₁.2.2 = !s₂.2.2 := by
        have := hnot _ _ (Ne.symm hd₁₂); exact this
      refine witness_cube_char2 hp hn s₁ s₂ s₃ s₂
        ((basisT n K).equivFun.trans (LinearEquiv.funCongrLeft K K (r1 n))) fun g x => ?_
      simp only [cubeRep, Representation.tprod_apply, LinearEquiv.trans_apply,
        LinearEquiv.funCongrLeft_apply]
      rw [sRep_eq_Hm_not hd₁ h₁₂.symm, sRep_eq_Hm (Nat.ModEq.refl _), sRep_eq_Hm h₂₃, ← hd₂₃,
        basisT_equivariant3]
      exact act3_r1 _ _ _ _

end Main

end GroupIso.W17Ax
