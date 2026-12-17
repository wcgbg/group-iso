import GroupIso.Classical.Pairing.Assembly
import GroupIso.ThreeTensor.TTI2.Deep.G6.W12Cubic.FpH0
import GroupIso.Classical.F1ClCoh.DetSum

/-!
# `tensor:cubic-cohomology`: prime-field descent, multiplicities, central-product images

`tensor:cubic-cohomology`, the sentence "The assertions hold after prime-field descent, with fixed
multiplicities, and for a central-product image given with its quotient map." The defining-field
statement for one cubic product `T = T₁ ⊗ T₂ ⊗ T₃` of a product `KProd K ns Fm` with common field `K`
is `tensor_cubic_cohomology` (`Pairing/Assembly.lean`). Here:

* `h0QuotZero_sumRep`, `h1QuotZero_sumRep`: `H^0` and `H^1` of `(⊕_l T_l)/(⊕_l J_l)` vanish when they
  vanish for every summand (the assertions "apply componentwise with fixed multiplicities",
  `tensor:insertion-support`).
* `unique_primitive`: `H^0 = H^1 = 0` give the unique primitive `b` of a cocycle (`tensor:cubic-cohomology`).
* **`tensor_cubic_cohomology_sum`**: the defining-field statement for a finite direct sum of cubic
  products of `KProd K ns Fm` (any multiplicities), with the unique primitive.
* **`tensor_cubic_cohomology_fp`**: the prime-field statement for a central-product image. Let `cp`
  be a valid explicit central product of classical groups in the stable range, `π : ∏ G_i → Q` a
  surjective homomorphism (the quotient map onto the central product, or any image of the cover),
  and `T_l = V_{l,1} ⊗_{F_p} V_{l,2} ⊗_{F_p} V_{l,3}` finitely many prime-field cubic modules of
  `Q` whose positions are, through additive isomorphisms after pulling back along `π`, natural or
  dual modules of factors of `cp` (over `F_p` a Frobenius twist is isomorphic to the untwisted
  module through the additive bijection `x ↦ x^{p^r}`, so twisted positions are included). Then
  `H^0` and `H^1` of `Q` on `(⊕_l T_l)/(⊕_l J(T_l))` vanish, with `J` the prime-field pairing
  submodules, and every cocycle has a unique primitive modulo `J`.

The prime-field descent itself is `GroupIso.W5Cubic.fp_cubic_h1` and `GroupIso.W12Cubic.fp_cubic_h0`
(`tensor:cubic-cohomology`, through the twisted decomposition `GroupIso.W6Cubic.triMap`); the image is
handled by `h0QuotZero_of_comp_surj`, `h1QuotZero_of_comp_surj` and `pairingSub_comp_surj` (`tensor:cubic-cohomology`). All proved.
-/

namespace GroupIso.F1ClCoh

open GroupIso.Classical

/-! ## Direct sums and unique primitives -/

section Generic

variable {k G : Type} [CommRing k] [Group G] {ι : Type} {W : ι → Type} [∀ j, AddCommGroup (W j)]
  [∀ j, Module k (W j)]

/-- `(⊕_j W_j / ⊕_j P_j)^G = 0` when every `(W_j/P_j)^G = 0`. -/
theorem h0QuotZero_sumRep (ρ : ∀ j, Representation k G (W j)) (P : ∀ j, AddSubgroup (W j))
    (h : ∀ j, H0QuotZero (ρ j) ⊤ (P j)) : H0QuotZero (sumRep ρ) ⊤ (AddSubgroup.pi Set.univ P) := by
  intro x _ hx
  rw [AddSubgroup.mem_pi]
  intro j _
  refine h j (x j) (AddSubgroup.mem_top _) fun g => ?_
  have := hx g
  rw [AddSubgroup.mem_pi] at this
  simpa using this j (Set.mem_univ j)

/-- `H^1(G, ⊕_j W_j / ⊕_j P_j) = 0` when every `H^1(G, W_j/P_j) = 0`. -/
theorem h1QuotZero_sumRep (ρ : ∀ j, Representation k G (W j)) (P : ∀ j, AddSubgroup (W j))
    (h : ∀ j, H1QuotZero (ρ j) ⊤ (P j)) : H1QuotZero (sumRep ρ) ⊤ (AddSubgroup.pi Set.univ P) := by
  intro c _ hc
  have hb : ∀ j, ∃ b ∈ (⊤ : AddSubgroup (W j)), ∀ g, c g j - (ρ j g b - b) ∈ P j := fun j =>
    h j (fun g => c g j) (fun _ => AddSubgroup.mem_top _) fun g g' => by
      have := hc g g'
      rw [AddSubgroup.mem_pi] at this
      simpa using this j (Set.mem_univ j)
  choose b _ hb using hb
  refine ⟨b, AddSubgroup.mem_top _, fun g => ?_⟩
  rw [AddSubgroup.mem_pi]
  intro j _
  simpa using hb j g

/-- **Unique primitives** (`tensor:cubic-cohomology`): if `(V/J)^G = 0` and `H^1(G, V/J) = 0`, a map
`c : G → V` that is a cocycle modulo `J` has a primitive `b` modulo `J`, unique modulo `J`. -/
theorem unique_primitive {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k G V)
    (J : AddSubgroup V) (h0 : H0QuotZero ρ ⊤ J) (h1 : H1QuotZero ρ ⊤ J) (c : G → V)
    (hc : ∀ g h, c (g * h) - (c g + ρ g (c h)) ∈ J) :
    ∃ b, (∀ g, c g - (ρ g b - b) ∈ J) ∧ ∀ b', (∀ g, c g - (ρ g b' - b') ∈ J) → b' - b ∈ J := by
  obtain ⟨b, -, hb⟩ := h1 c (fun _ => AddSubgroup.mem_top _) hc
  refine ⟨b, hb, fun b' hb' => h0 _ (AddSubgroup.mem_top _) fun g => ?_⟩
  have e : ρ g (b' - b) - (b' - b) = (c g - (ρ g b - b)) - (c g - (ρ g b' - b')) := by
    rw [map_sub]; abel
  rw [e]
  exact J.sub_mem (hb g) (hb' g)

end Generic

end GroupIso.F1ClCoh

namespace GroupIso.Classical

open Matrix GroupIso.Deg2 GroupIso.F1ClCoh
open scoped TensorProduct

/-! ## Defining field, with multiplicities -/

section KField

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {t : ℕ}
  {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

/-- **`tensor:cubic-cohomology` with fixed multiplicities** (`tensor:cubic-cohomology`, `tensor:insertion-support`). For a
product `D = KProd K ns Fm` in the stable range and a finite direct sum `⊕_l T_l` of cubic products
`T_l = T_{l,1} ⊗ T_{l,2} ⊗ T_{l,3}` of natural, dual or twisted modules of the factors (repetitions
allowed), with `J = ⊕_l J(T_l)`: `(⊕_l T_l / J)^D = 0`, `H^1(D, ⊕_l T_l / J) = 0`, and a cocycle
modulo `J` has a primitive, unique modulo `J`. From `tensor_cubic_vanishing` componentwise. -/
theorem tensor_cubic_cohomology_sum (hF : KProd.InRange Fm 64 32) {m : ℕ}
    (S : Fin m → Slot t × Slot t × Slot t) :
    let ρT := sumRep fun l => cubeRep (sRep (Fm := Fm) p (S l).1) (sRep (Fm := Fm) p (S l).2.1)
      (sRep (Fm := Fm) p (S l).2.2)
    let J := AddSubgroup.pi Set.univ fun l => (pairingSub (sRep (Fm := Fm) p (S l).1)
      (sRep (Fm := Fm) p (S l).2.1) (sRep (Fm := Fm) p (S l).2.2)).toAddSubgroup
    H0QuotZero ρT ⊤ J ∧ H1QuotZero ρT ⊤ J ∧
    ∀ c : KProd K ns Fm → _, (∀ g h, c (g * h) - (c g + ρT g (c h)) ∈ J) →
      ∃ b, (∀ g, c g - (ρT g b - b) ∈ J) ∧
        ∀ b', (∀ g, c g - (ρT g b' - b') ∈ J) → b' - b ∈ J := by
  intro ρT J
  have h0 : H0QuotZero ρT ⊤ J :=
    h0QuotZero_sumRep _ _ fun l => (tensor_cubic_vanishing (p := p) hF (S l).1 (S l).2.1 (S l).2.2).1
  have h1 : H1QuotZero ρT ⊤ J :=
    h1QuotZero_sumRep _ _ fun l => (tensor_cubic_vanishing (p := p) hF (S l).1 (S l).2.1 (S l).2.2).2
  exact ⟨h0, h1, unique_primitive ρT J h0 h1⟩

end KField

/-! ## Prime-field descent and central-product images -/

section Fp

/-- **`tensor:cubic-cohomology` after prime-field descent, with fixed multiplicities, for a
central-product image given with its quotient map** (`tensor:cubic-cohomology`; proof of `tensor:cubic-cohomology`). Let
`cp` be a valid explicit central product of classical groups in the stable range over fields of
characteristic `p`, and `π : ∏ G_i → Q` a surjective homomorphism (for example the quotient map
`cp.piCov` onto the central product). Let `T_l = V_{l,1} ⊗_{F_p} V_{l,2} ⊗_{F_p} V_{l,3}`
(`l < m`) be prime-field cubic modules of `Q` such that each `V_{l,r}`, pulled back along `π`, is
through an additive isomorphism `e_{l,r}` the natural (`b = false`) or dual (`b = true`) module of
a factor `G_{j_{l,r}}`. With `J = ⊕_l J(T_l)` (prime-field pairing submodules):
`(⊕_l T_l / J)^Q = 0`, `H^1(Q, ⊕_l T_l / J) = 0`, and a cocycle `c : Q → ⊕_l T_l` modulo `J` has a
primitive `b` (`c(g) = (g - 1) b` modulo `J`), unique modulo `J`.

Proved: for the cover, `GroupIso.W12Cubic.fp_cubic_h0` and `GroupIso.W5Cubic.fp_cubic_h1` (the
prime-field descent of `tensor:cubic-cohomology` and the splitting of lonely positions); the image by
`h0QuotZero_of_comp_surj`, `h1QuotZero_of_comp_surj` (a primitive for the pullback works on the
image, `tensor:cubic-cohomology`) and `pairingSub_comp_surj`; the sum componentwise. -/
theorem tensor_cubic_cohomology_fp {p : ℕ} [Fact p.Prime] {cp : CentralProductPres}
    (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {Q : Type} [Group Q] (π : cp.Cover →* Q)
    (hπ : Function.Surjective π) {m : ℕ} {V₁ V₂ V₃ : Fin m → Type} [∀ l, AddCommGroup (V₁ l)]
    [∀ l, Module (ZMod p) (V₁ l)] [∀ l, AddCommGroup (V₂ l)] [∀ l, Module (ZMod p) (V₂ l)]
    [∀ l, AddCommGroup (V₃ l)] [∀ l, Module (ZMod p) (V₃ l)]
    (ρ₁ : ∀ l, Representation (ZMod p) Q (V₁ l)) (ρ₂ : ∀ l, Representation (ZMod p) Q (V₂ l))
    (ρ₃ : ∀ l, Representation (ZMod p) Q (V₃ l)) (j₁ j₂ j₃ : Fin m → cp.ι)
    (b₁ b₂ b₃ : Fin m → Bool)
    (e₁ : ∀ l, V₁ l ≃+ (Fin (cp.factors[j₁ l]).n → (cp.factors[j₁ l]).K))
    (e₂ : ∀ l, V₂ l ≃+ (Fin (cp.factors[j₂ l]).n → (cp.factors[j₂ l]).K))
    (e₃ : ∀ l, V₃ l ≃+ (Fin (cp.factors[j₃ l]).n → (cp.factors[j₃ l]).K))
    (he₁ : ∀ l x v, e₁ l (ρ₁ l (π x) v) = Alg.natActD cp (j₁ l) (b₁ l) x *ᵥ e₁ l v)
    (he₂ : ∀ l x v, e₂ l (ρ₂ l (π x) v) = Alg.natActD cp (j₂ l) (b₂ l) x *ᵥ e₂ l v)
    (he₃ : ∀ l x v, e₃ l (ρ₃ l (π x) v) = Alg.natActD cp (j₃ l) (b₃ l) x *ᵥ e₃ l v) :
    let ρT := sumRep fun l => cubeRep (ρ₁ l) (ρ₂ l) (ρ₃ l)
    let J := AddSubgroup.pi Set.univ fun l => (pairingSub (ρ₁ l) (ρ₂ l) (ρ₃ l)).toAddSubgroup
    H0QuotZero ρT ⊤ J ∧ H1QuotZero ρT ⊤ J ∧
    ∀ c : Q → _, (∀ g h, c (g * h) - (c g + ρT g (c h)) ∈ J) →
      ∃ b, (∀ g, c g - (ρT g b - b) ∈ J) ∧
        ∀ b', (∀ g, c g - (ρT g b' - b') ∈ J) → b' - b ∈ J := by
  intro ρT J
  have hJ : ∀ l, pairingSub ((ρ₁ l).comp π) ((ρ₂ l).comp π) ((ρ₃ l).comp π) =
      pairingSub (ρ₁ l) (ρ₂ l) (ρ₃ l) := fun l => pairingSub_comp_surj π hπ _ _ _
  have h0 : H0QuotZero ρT ⊤ J := h0QuotZero_sumRep _ _ fun l => by
    have := W12Cubic.fp_cubic_h0 hcp hst ((ρ₁ l).comp π) ((ρ₂ l).comp π) ((ρ₃ l).comp π)
      (j₁ l) (j₂ l) (j₃ l) (b₁ l) (b₂ l) (b₃ l) (e₁ l) (e₂ l) (e₃ l) (he₁ l) (he₂ l) (he₃ l)
    rw [hJ l] at this
    exact h0QuotZero_of_comp_surj (cubeRep (ρ₁ l) (ρ₂ l) (ρ₃ l)) π this
  have h1 : H1QuotZero ρT ⊤ J := h1QuotZero_sumRep _ _ fun l => by
    have := W5Cubic.fp_cubic_h1 hcp hst ((ρ₁ l).comp π) ((ρ₂ l).comp π) ((ρ₃ l).comp π)
      (j₁ l) (j₂ l) (j₃ l) (b₁ l) (b₂ l) (b₃ l) (e₁ l) (e₂ l) (e₃ l) (he₁ l) (he₂ l) (he₃ l)
    rw [hJ l] at this
    exact h1QuotZero_of_comp_surj (cubeRep (ρ₁ l) (ρ₂ l) (ρ₃ l)) π hπ this
  exact ⟨h0, h1, unique_primitive ρT J h0 h1⟩

end Fp

end GroupIso.Classical
