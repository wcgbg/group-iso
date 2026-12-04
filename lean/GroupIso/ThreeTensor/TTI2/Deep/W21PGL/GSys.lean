import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GMath
import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Conj
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Zero

/-!
# The mixed general-linear pattern: compatible field-value systems of projected operators

The compatible field-value maps of `tensor:projected-pairing-contractions` (statement of `tensor:projected-pairing-contractions`, proof of `tensor:projected-pairing-contractions`) for the marks `(x, φ)` of the mixed general-linear
pattern (`tensor:mixed-general-linear-pattern`: "the preceding construction and proofs apply with these smaller
bounds"), with the compatible embeddings of `tensor:compatible-field-quotients` (uniqueness `tensor:compatible-field-quotients`), in the abstract setting of `TTI2/Deep/W21PGL/GMath.lean` (the marks
`v = (ξ, u, ψ)` with their projections `P_v` and the projected tuple algebras
`B_{T,𝒱} = alg(𝕂, P_v, P_v M_T(ξ_v) P_v : v ∈ 𝒱)`). This is `TTI2/Deep/W20PNoFail/PSys.lean`
for these marks.

* `PSysG`: a compatible field-value system for the projected operators: for every triple of
  admissible marks a ring map `ψ : B_{T,𝒱} → K` into one field `K` extending `ε : 𝕂 → K`, with
  `ψ(P_v) = 1`, `ψ(P_v M_T(ξ_v) P_v) = λ(ξ_v)` and a kernel annihilating at least `need`
  dimensions;
* `admG_zero`: the zero mark is admissible;
* `psys_unique`: two such systems for the same tensor differ by one common Frobenius power
  (`tensor:compatible-field-quotients`, the argument of `W17FMaps.compSys_unique`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix Module
open GroupIso.W16Jz (commSub pairSp IrrOn mul_inv_hom inv_mul_hom range_top)
open GroupIso.W17Bal (Ten con act Setting InJ exists_kappa conj_mem_comm exists_scalar con_mem_pair
  con_act mark_surj rank_le_of_ann conjAH conjAH_apply)
open GroupIso.W18Paired (InJ2 Oth exists_op op_cancel Uof Wof Good2 defect IsProj isProj_U
  isProj_X)
open GroupIso.W17FMaps (conjHom finrank_annKer_comp conj_mul exists_frob_of_ker ker_eq_of_large
  exists_inv_image fixZ sub_mem_fixZ smul_eq_of_mem_fixZ exists_nat_of_addSubgroup frobK s1 s2)
open GroupIso.W14T23 (annKer)

theorem s1_sub_left' {K : Type*} [Zero K] {m a : ℕ} (u v : MG K m a) :
    ∀ k, ∃ k', s1 u k = s2 u v k' := by
  intro k; fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨2, rfl⟩

theorem s1_sub_right' {K : Type*} [Zero K] {m a : ℕ} (u v : MG K m a) :
    ∀ k, ∃ k', s1 v k = s2 u v k' := by
  intro k; fin_cases k
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨2, rfl⟩

theorem con_zero_mark {K : Type*} [Field K] {m a b : ℕ} (T : Ten K m a b) : con T 0 = 0 := by
  simp [con]

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {m a b L : ℕ}
  {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {B : G →* Matrix (Fin b) (Fin b) (ZMod p)} {Cm : G →* Matrix (Fin m) (Fin m) (ZMod p)}
  {Jl Jj : Set (Ten (ZMod p) m a b)} {N₀ : Matrix (Fin a) (Fin b) (ZMod p)} {o : Bool}

/-! ### The systems -/

/-- **A compatible field-value system for the projected operators** (`tensor:projected-pairing-contractions`): for
every triple `V` of admissible marks, a ring map `ψ` from the projected tuple algebra
`B_{T,V}` to the field `K ≤ Mat_L(F_p)` extending `ε : 𝕂 → K`, with `ψ(P_v) = 1`,
`ψ(P_v X P_v) = λ(ξ_v)` for `X N₀ = T(ξ_v)`, and a kernel annihilating at least `need`
prime-field dimensions. -/
def PSysG (o : Bool) (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) (ZMod p))
    (Jl Jj : Set (Ten (ZMod p) m a b)) (N₀ : Matrix (Fin a) (Fin b) (ZMod p)) (need : ℕ)
    (T : Ten (ZMod p) m a b) (K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p)))
    (ε : commSub D A →+* K) (lam : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)) : Prop :=
  ∀ V : Fin 3 → MG (ZMod p) m a, AdmVG o D A Jl Jj N₀ V →
    ∃ ψ : tAlgG D A Jl Jj N₀ T V →+* K,
      (∀ (x : tAlgG D A Jl Jj N₀ T V) (hx : (x : Matrix (Fin a) (Fin a) (ZMod p)) ∈ commSub D A),
        ψ x = ε ⟨x, hx⟩) ∧
      (∀ (x : tAlgG D A Jl Jj N₀ T V) (k : Fin 3),
        (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V k) → ψ x = 1) ∧
      (∀ (x : tAlgG D A Jl Jj N₀ T V) (k : Fin 3) (X : Matrix (Fin a) (Fin a) (ZMod p)),
        X * N₀ = con T (V k).1 →
        (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V k) * X * pvG D A Jl Jj N₀ (V k) →
        ((ψ x : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam (V k).1) ∧
      need ≤ finrank (ZMod p) (annKer (tAlgG D A Jl Jj N₀ T V) ψ)

/-! ### Generators of the projected algebras -/

section Gen

variable {T : Ten (ZMod p) m a b} {V : Fin 3 → MG (ZMod p) m a}

theorem comm_mem {c : Matrix (Fin a) (Fin a) (ZMod p)} (hc : c ∈ commSub D A) :
    c ∈ tAlgG D A Jl Jj N₀ T V := Algebra.subset_adjoin (Or.inl hc)

theorem pvG_mem (k : Fin 3) : pvG D A Jl Jj N₀ (V k) ∈ tAlgG D A Jl Jj N₀ T V :=
  Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))

theorem d_mem (k : Fin 3) {X : Matrix (Fin a) (Fin a) (ZMod p)} (hX : X * N₀ = con T (V k).1) :
    pvG D A Jl Jj N₀ (V k) * X * pvG D A Jl Jj N₀ (V k) ∈ tAlgG D A Jl Jj N₀ T V :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, X, hX, rfl⟩))

/-- **A ring map on the projected tuple algebra is determined by its values on the
generators.** -/
theorem tAlgG_ext {R : Type*} [Semiring R] (ψ₁ ψ₂ : tAlgG D A Jl Jj N₀ T V →+* R)
    (hF : ∀ x : tAlgG D A Jl Jj N₀ T V,
      (x : Matrix (Fin a) (Fin a) (ZMod p)) ∈ commSub D A → ψ₁ x = ψ₂ x)
    (hP : ∀ (x : tAlgG D A Jl Jj N₀ T V) (k : Fin 3),
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V k) → ψ₁ x = ψ₂ x)
    (hD : ∀ (x : tAlgG D A Jl Jj N₀ T V) (k : Fin 3) (X : Matrix (Fin a) (Fin a) (ZMod p)),
      X * N₀ = con T (V k).1 →
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V k) * X * pvG D A Jl Jj N₀ (V k) →
      ψ₁ x = ψ₂ x) : ψ₁ = ψ₂ := by
  refine RingHom.ext fun ⟨x, hx⟩ => ?_
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨k, rfl⟩ | ⟨k, X, hX, rfl⟩
    · exact hF _ hy
    · exact hP _ k rfl
    · exact hD _ k X hX rfl
  | algebraMap r => exact hF _ ((commSub D A).algebraMap_mem r)
  | add y z hy hz ihy ihz =>
    have e : (⟨y + z, Subalgebra.add_mem _ hy hz⟩ : tAlgG D A Jl Jj N₀ T V) = ⟨y, hy⟩ + ⟨z, hz⟩ :=
      rfl
    rw [e, map_add, map_add, ihy, ihz]
  | mul y z hy hz ihy ihz =>
    have e : (⟨y * z, Subalgebra.mul_mem _ hy hz⟩ : tAlgG D A Jl Jj N₀ T V) = ⟨y, hy⟩ * ⟨z, hz⟩ :=
      rfl
    rw [e, map_mul, map_mul, ihy, ihz]

/-- The algebra of a sub-triple lies in the algebra of the triple. -/
theorem tAlgG_mono {V' : Fin 3 → MG (ZMod p) m a} (h : ∀ k, ∃ k', V k = V' k') :
    tAlgG D A Jl Jj N₀ T V ≤ tAlgG D A Jl Jj N₀ T V' := by
  refine Algebra.adjoin_le ?_
  rintro M (hM | ⟨k, rfl⟩ | ⟨k, X, hX, rfl⟩)
  · exact comm_mem hM
  · obtain ⟨k', hk'⟩ := h k
    rw [hk']
    exact pvG_mem k'
  · obtain ⟨k', hk'⟩ := h k
    rw [hk'] at hX ⊢
    exact d_mem k' hX

end Gen

/-! ### The zero mark -/

section Zero

variable (hS : Setting D A B N₀)
include hS

omit [Group G] hS in
theorem uof_zero : Uof Jl (0 : Fin m → ZMod p) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨T, -, v, rfl⟩
  rw [con_zero_mark, Matrix.zero_mulVec]
  exact Submodule.zero_mem _

omit [Group G] hS in
theorem wof_zero : Wof Jj (0 : Fin m → ZMod p) = ⊤ := by
  refine eq_top_iff.2 fun v _ T _ => ?_
  rw [con_zero_mark, Matrix.zero_mulVec]

theorem range_N₀ : LinearMap.range N₀.mulVecLin = ⊤ := by
  have := range_top hS.irrA hS.mem hS.ne
  rwa [Matrix.toLin'_apply'] at this

omit hS in
theorem kSpan_zero : kSpan D A (0 : Fin a → ZMod p) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨k, -, rfl⟩
  rw [Matrix.mulVec_zero]
  exact Submodule.zero_mem _

omit hS in
theorem kerK_zero : kerK D A (0 : Fin a → ZMod p) = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ => zero_dotProduct _

omit [Group G] hS in
theorem shO_zero : ShO o (0 : MG (ZMod p) m a) := by
  cases o <;> simp [ShO]

/-- **The zero mark is admissible**: `U_0 = 0` and `X_0 = V_j`. -/
theorem admG_zero : AdmG o D A Jl Jj N₀ (0 : MG (ZMod p) m a) := by
  have hU : UvG D A Jl (0 : MG (ZMod p) m a) = ⊥ := by
    rw [UvG, Prod.fst_zero, Prod.snd_zero, Prod.fst_zero, uof_zero, kSpan_zero, bot_sup_eq]
  have hX : XvG D A Jj N₀ (0 : MG (ZMod p) m a) = ⊤ := by
    rw [XvG, Prod.fst_zero, Prod.snd_zero, Prod.snd_zero, wof_zero, kerK_zero, inf_top_eq,
      Submodule.map_top, range_N₀ hS]
  refine ⟨shO_zero, by rw [hU, bot_inf_eq], by rw [hU, hX, bot_sup_eq], fun k _ u hu => ?_,
    fun k _ x _ => by rw [hX]; trivial⟩
  rw [hU, Submodule.mem_bot] at hu ⊢
  rw [hu, Matrix.mulVec_zero]

theorem admVG_s1 {v : MG (ZMod p) m a} (hv : AdmG o D A Jl Jj N₀ v) : AdmVG o D A Jl Jj N₀ (s1 v) := by
  intro k
  fin_cases k
  · exact hv
  · exact admG_zero hS
  · exact admG_zero hS

theorem admVG_s2 {u v : MG (ZMod p) m a} (hu : AdmG o D A Jl Jj N₀ u) (hv : AdmG o D A Jl Jj N₀ v) :
    AdmVG o D A Jl Jj N₀ (s2 u v) := by
  intro k
  fin_cases k
  · exact hu
  · exact hv
  · exact admG_zero hS

/-- **The value at zero is zero.** -/
theorem psys_zero {need : ℕ} {T : Ten (ZMod p) m a b}
    {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))} {ε : commSub D A →+* K}
    {lam : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)}
    (h : PSysG o D A Jl Jj N₀ need T K ε lam) : lam 0 = 0 := by
  obtain ⟨ψ, -, -, hD, -⟩ := h (s1 0) (admVG_s1 hS (admG_zero hS))
  have hX : (0 : Matrix (Fin a) (Fin a) (ZMod p)) * N₀ = con T (s1 (0 : MG (ZMod p) m a) 0).1 := by
    rw [Matrix.zero_mul]
    show 0 = con T (0 : MG (ZMod p) m a).1
    rw [Prod.fst_zero, con_zero_mark]
  have := hD 0 0 0 hX (by simp)
  rw [map_zero, ZeroMemClass.coe_zero] at this
  exact this.symm

end Zero

/-! ### Uniqueness up to a Frobenius power -/

section Uniq

variable {need : ℕ} {T : Ten (ZMod p) m a b}
  {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))}

/-- In a system, the map of a larger triple restricts to the map of a smaller one. -/
theorem restrictP_eq {ε : commSub D A →+* K}
    {lam : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)}
    {V V' : Fin 3 → MG (ZMod p) m a} (hVV : ∀ k, ∃ k', V k = V' k')
    (ψ : tAlgG D A Jl Jj N₀ T V →+* K) (ψ' : tAlgG D A Jl Jj N₀ T V' →+* K)
    (hF : ∀ (x : tAlgG D A Jl Jj N₀ T V) (hx : (x : Matrix (Fin a) (Fin a) (ZMod p)) ∈ commSub D A),
      ψ x = ε ⟨x, hx⟩)
    (hP : ∀ (x : tAlgG D A Jl Jj N₀ T V) (k : Fin 3),
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V k) → ψ x = 1)
    (hD : ∀ (x : tAlgG D A Jl Jj N₀ T V) (k : Fin 3) (X : Matrix (Fin a) (Fin a) (ZMod p)),
      X * N₀ = con T (V k).1 →
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V k) * X * pvG D A Jl Jj N₀ (V k) →
      ((ψ x : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam (V k).1)
    (hF' : ∀ (x : tAlgG D A Jl Jj N₀ T V')
      (hx : (x : Matrix (Fin a) (Fin a) (ZMod p)) ∈ commSub D A),
      ψ' x = ε ⟨x, hx⟩)
    (hP' : ∀ (x : tAlgG D A Jl Jj N₀ T V') (k : Fin 3),
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V' k) → ψ' x = 1)
    (hD' : ∀ (x : tAlgG D A Jl Jj N₀ T V') (k : Fin 3) (X : Matrix (Fin a) (Fin a) (ZMod p)),
      X * N₀ = con T (V' k).1 →
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V' k) * X * pvG D A Jl Jj N₀ (V' k) →
      ((ψ' x : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam (V' k).1) :
    ψ'.comp (Subalgebra.inclusion (tAlgG_mono hVV)).toRingHom = ψ := by
  refine tAlgG_ext _ _ (fun x hx => ?_) (fun x k hx => ?_) fun x k X hX hx => ?_
  · rw [hF x hx, RingHom.comp_apply]
    exact hF' _ hx
  · obtain ⟨k', hk'⟩ := hVV k
    have hx' : ((Subalgebra.inclusion (tAlgG_mono hVV) x : tAlgG D A Jl Jj N₀ T V') :
        Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V' k') := by
      rw [Subalgebra.coe_inclusion, hx, hk']
    rw [hP x k hx, RingHom.comp_apply]
    exact hP' _ k' hx'
  · obtain ⟨k', hk'⟩ := hVV k
    have hX' : X * N₀ = con T (V' k').1 := by rw [← hk']; exact hX
    have hx' : ((Subalgebra.inclusion (tAlgG_mono hVV) x : tAlgG D A Jl Jj N₀ T V') :
        Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V' k') * X * pvG D A Jl Jj N₀ (V' k') := by
      rw [Subalgebra.coe_inclusion, hx, hk']
    have hl : lam (V k).1 = lam (V' k').1 := by rw [hk']
    apply Subtype.ext
    rw [RingHom.comp_apply, hD x k X hX hx, hl]
    exact hD' _ k' X hX' hx'

/-- **Two compatible field-value systems of the projected operators differ by one common
Frobenius power** (`tensor:compatible-field-quotients`): if `a < 2 need`, then for two systems `λ`, `λ'` of the
same tensor (with any embeddings of `𝕂`) there is `j < L²` with `λ'(ξ) = λ(ξ)^{p^j}` for every
mark `ξ` with an admissible mark `(ξ, η)`. The proof is that of `W17FMaps.compSys_unique`: for each
triple the two maps have the same kernel (the annihilators meet), so they differ by a Frobenius
power; restriction to the singleton algebras and the generalised Chinese remainder theorem give
one exponent. -/
theorem psys_unique (hS : Setting D A B N₀) (hc : a < 2 * need) (hK : IsField K)
    {ε ε' : commSub D A →+* K} {lam lam' : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)}
    (h : PSysG o D A Jl Jj N₀ need T K ε lam) (h' : PSysG o D A Jl Jj N₀ need T K ε' lam') :
    ∃ j < L * L, ∀ v : MG (ZMod p) m a, AdmG o D A Jl Jj N₀ v → lam' v.1 = lam v.1 ^ (p ^ j) := by
  classical
  let _ : Field K := hK.toField
  have : Finite K := Subtype.finite
  choose ψ hF hP hD hcd using h
  choose ψ' hF' hP' hD' hcd' using h'
  set τ := frobK (p := p) K with hτ
  have hexp : ∀ V (hV : AdmVG o D A Jl Jj N₀ V), ∃ e : ℕ, ∀ x, ψ' V hV x = (τ ^ e) (ψ V hV x) := by
    intro V hV
    exact exists_frob_of_ker (ψ V hV) (ψ' V hV)
      (ker_eq_of_large (ψ V hV) (ψ' V hV) hc (hcd V hV) (hcd' V hV))
  have hmod : ∀ X : Set K, ∃ n : ℕ, ∀ z, z ∈ fixZ τ X ↔ (n : ℤ) ∣ z := fun X =>
    exists_nat_of_addSubgroup _
  let X : MG (ZMod p) m a → Set K := fun v =>
    if hv : AdmG o D A Jl Jj N₀ v then Set.range (ψ (s1 v) (admVG_s1 hS hv)) else ∅
  choose n hn using fun v => hmod (X v)
  let a1 : MG (ZMod p) m a → ℕ := fun v =>
    if hv : AdmG o D A Jl Jj N₀ v then (hexp (s1 v) (admVG_s1 hS hv)).choose else 0
  have ha1 : ∀ v (hv : AdmG o D A Jl Jj N₀ v) x, ψ' (s1 v) (admVG_s1 hS hv) x =
      (τ ^ a1 v) (ψ (s1 v) (admVG_s1 hS hv) x) := by
    intro v hv x
    simp only [a1, hv, dite_true]
    exact (hexp (s1 v) (admVG_s1 hS hv)).choose_spec x
  have hpair : ∀ u (hu : AdmG o D A Jl Jj N₀ u) v (hv : AdmG o D A Jl Jj N₀ v) (e : ℕ),
      (∀ x, ψ' (s2 u v) (admVG_s2 hS hu hv) x = (τ ^ e) (ψ (s2 u v) (admVG_s2 hS hu hv) x)) →
      ((e : ℤ) - a1 u ∈ fixZ τ (X u)) ∧ ((e : ℤ) - a1 v ∈ fixZ τ (X v)) := by
    intro u hu v hv e he
    have hr := restrictP_eq (s1_sub_left' u v) _ _ (hF _ (admVG_s1 hS hu)) (hP _ (admVG_s1 hS hu))
      (hD _ (admVG_s1 hS hu)) (hF _ (admVG_s2 hS hu hv)) (hP _ (admVG_s2 hS hu hv))
      (hD _ (admVG_s2 hS hu hv))
    have hr' := restrictP_eq (s1_sub_left' u v) _ _ (hF' _ (admVG_s1 hS hu))
      (hP' _ (admVG_s1 hS hu)) (hD' _ (admVG_s1 hS hu)) (hF' _ (admVG_s2 hS hu hv))
      (hP' _ (admVG_s2 hS hu hv)) (hD' _ (admVG_s2 hS hu hv))
    have hrv := restrictP_eq (s1_sub_right' u v) _ _ (hF _ (admVG_s1 hS hv))
      (hP _ (admVG_s1 hS hv)) (hD _ (admVG_s1 hS hv)) (hF _ (admVG_s2 hS hu hv))
      (hP _ (admVG_s2 hS hu hv)) (hD _ (admVG_s2 hS hu hv))
    have hrv' := restrictP_eq (s1_sub_right' u v) _ _ (hF' _ (admVG_s1 hS hv))
      (hP' _ (admVG_s1 hS hv)) (hD' _ (admVG_s1 hS hv)) (hF' _ (admVG_s2 hS hu hv))
      (hP' _ (admVG_s2 hS hu hv)) (hD' _ (admVG_s2 hS hu hv))
    constructor
    · refine sub_mem_fixZ τ _ _ _ fun x hx => ?_
      simp only [X, hu, dite_true] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [zpow_natCast, zpow_natCast, AlgEquiv.smul_def, AlgEquiv.smul_def, ← ha1 u hu y,
        ← hr, ← hr', RingHom.comp_apply, RingHom.comp_apply, he]
    · refine sub_mem_fixZ τ _ _ _ fun x hx => ?_
      simp only [X, hv, dite_true] at hx
      obtain ⟨y, rfl⟩ := hx
      rw [zpow_natCast, zpow_natCast, AlgEquiv.smul_def, AlgEquiv.smul_def, ← ha1 v hv y,
        ← hrv, ← hrv', RingHom.comp_apply, RingHom.comp_apply, he]
  obtain ⟨c0, hc0⟩ := ThreeTensor.exists_int_crt
    (Finset.univ.filter fun v : MG (ZMod p) m a => AdmG o D A Jl Jj N₀ v) n
    (fun v => (a1 v : ℤ)) (by
      intro u hu v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      obtain ⟨e, he⟩ := hexp (s2 u v) (admVG_s2 hS hu hv)
      obtain ⟨h1, h2⟩ := hpair u hu v hv e he
      have d1 := (hn u _).1 h1
      have d2 := (hn v _).1 h2
      have := dvd_sub ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_right (n u) (n v))).trans d2)
        ((Int.natCast_dvd_natCast.2 (Nat.gcd_dvd_left (n u) (n v))).trans d1)
      have e' : (e : ℤ) - a1 v - (e - a1 u) = a1 u - a1 v := by ring
      rw [e'] at this
      simpa using this)
  set N := orderOf τ with hN
  have hNpos : 0 < N := by
    rw [hN, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]; exact Module.finrank_pos
  have hNle : N ≤ L * L := by
    rw [hN, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, ← Subalgebra.finrank_toSubmodule]
    exact (Submodule.finrank_le _).trans (by rw [Module.finrank_matrix]; simp)
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hNp : (0 : ℤ) < N := by exact_mod_cast hNpos
  refine ⟨(c0 % N).toNat, lt_of_lt_of_le ?_ hNle, fun v hv => ?_⟩
  · have h0 := Int.emod_nonneg c0 hN'
    have h1 := Int.emod_lt_of_pos c0 hNp
    omega
  have hτc : τ ^ c0 = τ ^ (c0 % N).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg c0 hN'), hN, zpow_mod_orderOf]
  have hvm : v ∈ Finset.univ.filter fun v : MG (ZMod p) m a => AdmG o D A Jl Jj N₀ v := by simp [hv]
  have hfix : c0 - a1 v ∈ fixZ τ (X v) := (hn v _).2 (hc0 v hvm)
  obtain ⟨Y, hY⟩ := exists_op hS (con T v.1)
  have hDm : pvG D A Jl Jj N₀ v * Y * pvG D A Jl Jj N₀ v ∈ tAlgG D A Jl Jj N₀ T (s1 v) :=
    d_mem (V := s1 v) 0 hY
  have hx : ψ (s1 v) (admVG_s1 hS hv) ⟨_, hDm⟩ ∈ X v := by
    simp only [X, hv, dite_true]
    exact ⟨_, rfl⟩
  have key := smul_eq_of_mem_fixZ τ _ _ _ hfix _ hx
  rw [zpow_natCast, AlgEquiv.smul_def, AlgEquiv.smul_def, ← ha1 v hv, hτc] at key
  have e1 : ((ψ' (s1 v) (admVG_s1 hS hv) ⟨_, hDm⟩ : K) : Matrix (Fin L) (Fin L) (ZMod p)) =
      lam' v.1 := hD' (s1 v) (admVG_s1 hS hv) ⟨_, hDm⟩ 0 Y hY rfl
  have e2 : ((ψ (s1 v) (admVG_s1 hS hv) ⟨_, hDm⟩ : K) : Matrix (Fin L) (Fin L) (ZMod p)) =
      lam v.1 := hD (s1 v) (admVG_s1 hS hv) ⟨_, hDm⟩ 0 Y hY rfl
  rw [← e1, ← key, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ZMod.card, Subalgebra.coe_pow, e2]

end Uniq

end GroupIso.W21PGL
