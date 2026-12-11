import GroupIso.ThreeTensor.TTI2.Deep.W18Paired.TupMath
import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Conj
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Zero

/-!
# The patterns with at least two pairs: compatible field-value systems of projected operators

The compatible field-value maps of `tensor:projected-pairing-contractions` (statement of `tensor:projected-pairing-contractions`, proof of `tensor:projected-pairing-contractions`) with the compatible embeddings of
`tensor:compatible-field-quotients` (uniqueness `tensor:compatible-field-quotients`), in the abstract
setting of `TTI2/Deep/W18Paired/TupMath.lean` (slices along one argument `i`, the pairing `N₀` of
the other two arguments, the insertions `Jl`, `Jj` of the other pairs, the admissible marks
`v = (ξ, η)` with their projections `P_v` and the projected tuple algebras
`B_{T,𝒱} = alg(𝕂, P_v, P_v M_T(ξ_v) P_v : v ∈ 𝒱)`):

* `PSys`: a compatible field-value system for the projected operators: for every triple of
  admissible marks a ring map `ψ : B_{T,𝒱} → K` into one field `K` extending `ε : 𝕂 → K`, with
  `ψ(P_v) = 1` (`tensor:projected-pairing-contractions`: "The image of `P_v` is an idempotent ... Hence it is one"),
  `ψ(P_v M_T(ξ_v) P_v) = λ(ξ_v)` and a kernel annihilating at least `need` dimensions;
* `psys_unique`: two such systems for the same tensor differ by one common Frobenius power
  (`tensor:compatible-field-quotients`, the argument of `W17FMaps.compSys_unique`);
* `psys_pull`: a system for `T` gives one for `h·T + j`, `j` in the pairing submodule, with the
  values `λ(Cm(h)ᵀ ξ) ε(β) + ε(s_ξ)` (`tensor:g7-projected-shift`, `tensor:scalar-pairing-extraction`: the conjugation by
  `A(h)` and the shift `D ↦ D + ℓ(x) P_v`);
* `psys_cov`: hence `λ_y(h ξ) = ε(β') λ_x(ξ)^{p^j} + ε(s_ξ)` for two systems of the source and of
  the target in the same field over the same `ε` (`tensor:g7-field-value-exits`);
* `rank_ge_of_ne`, `lam_of_good2`, `good2_of_lam`: a nonzero field value acts invertibly on the
  annihilator (`tensor:projected-pairing-contractions`), so the value `λ(ξ)` lies in `ε(𝕂)` exactly when the
  operator of `ξ` is a scalar of `𝕂` up to small defect (`W18Paired.Good2`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W20PNoFail

open Matrix Module
open GroupIso.W16Jz (commSub pairSp IrrOn mul_inv_hom inv_mul_hom range_top)
open GroupIso.W17Bal (Ten con act Setting InJ exists_kappa conj_mem_comm exists_scalar con_mem_pair
  con_act mark_surj rank_le_of_ann conjAH conjAH_apply)
open GroupIso.W18Paired (MP Uv Wv Xv Adm AdmV pv pSet tAlgP isProj_pv pv_comm pv_null actV pv_act
  adm_act tAlgP_act tAlgP_addJ InJ2 Oth exists_op op_cancel Uof Wof Good2 defect IsProj isProj_U
  isProj_X)
open GroupIso.W17FMaps (conjHom finrank_annKer_comp conj_mul exists_frob_of_ker ker_eq_of_large
  exists_inv_image fixZ sub_mem_fixZ smul_eq_of_mem_fixZ exists_nat_of_addSubgroup frobK s1 s2)
open GroupIso.W14T23 (annKer)

theorem s1_sub_left' {K : Type*} [Zero K] {m : ℕ} (u v : MP K m) :
    ∀ k, ∃ k', s1 u k = s2 u v k' := by
  intro k; fin_cases k
  · exact ⟨0, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨2, rfl⟩

theorem s1_sub_right' {K : Type*} [Zero K] {m : ℕ} (u v : MP K m) :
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
  {Jl Jj : Set (Ten (ZMod p) m a b)} {N₀ : Matrix (Fin a) (Fin b) (ZMod p)}

/-! ### The systems -/

/-- **A compatible field-value system for the projected operators** (`tensor:projected-pairing-contractions`): for
every triple `V` of admissible marks, a ring map `ψ` from the projected tuple algebra
`B_{T,V}` to the field `K ≤ Mat_L(F_p)` extending `ε : 𝕂 → K`, with `ψ(P_v) = 1`,
`ψ(P_v X P_v) = λ(ξ_v)` for `X N₀ = T(ξ_v)`, and a kernel annihilating at least `need`
prime-field dimensions. -/
def PSys (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) (ZMod p))
    (Jl Jj : Set (Ten (ZMod p) m a b)) (N₀ : Matrix (Fin a) (Fin b) (ZMod p)) (need : ℕ)
    (T : Ten (ZMod p) m a b) (K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p)))
    (ε : commSub D A →+* K) (lam : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)) : Prop :=
  ∀ V : Fin 3 → MP (ZMod p) m, AdmV D A Jl Jj N₀ V →
    ∃ ψ : tAlgP D A Jl Jj N₀ T V →+* K,
      (∀ (x : tAlgP D A Jl Jj N₀ T V) (hx : (x : Matrix (Fin a) (Fin a) (ZMod p)) ∈ commSub D A),
        ψ x = ε ⟨x, hx⟩) ∧
      (∀ (x : tAlgP D A Jl Jj N₀ T V) (k : Fin 3),
        (x : Matrix (Fin a) (Fin a) (ZMod p)) = pv Jl Jj N₀ (V k) → ψ x = 1) ∧
      (∀ (x : tAlgP D A Jl Jj N₀ T V) (k : Fin 3) (X : Matrix (Fin a) (Fin a) (ZMod p)),
        X * N₀ = con T (V k).1 →
        (x : Matrix (Fin a) (Fin a) (ZMod p)) = pv Jl Jj N₀ (V k) * X * pv Jl Jj N₀ (V k) →
        ((ψ x : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam (V k).1) ∧
      need ≤ finrank (ZMod p) (annKer (tAlgP D A Jl Jj N₀ T V) ψ)

/-! ### Generators of the projected algebras -/

section Gen

variable {T : Ten (ZMod p) m a b} {V : Fin 3 → MP (ZMod p) m}

theorem comm_mem {c : Matrix (Fin a) (Fin a) (ZMod p)} (hc : c ∈ commSub D A) :
    c ∈ tAlgP D A Jl Jj N₀ T V := Algebra.subset_adjoin (Or.inl hc)

theorem pv_mem (k : Fin 3) : pv Jl Jj N₀ (V k) ∈ tAlgP D A Jl Jj N₀ T V :=
  Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))

theorem d_mem (k : Fin 3) {X : Matrix (Fin a) (Fin a) (ZMod p)} (hX : X * N₀ = con T (V k).1) :
    pv Jl Jj N₀ (V k) * X * pv Jl Jj N₀ (V k) ∈ tAlgP D A Jl Jj N₀ T V :=
  Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, X, hX, rfl⟩))

/-- **A ring map on the projected tuple algebra is determined by its values on the
generators.** -/
theorem tAlgP_ext {R : Type*} [Semiring R] (ψ₁ ψ₂ : tAlgP D A Jl Jj N₀ T V →+* R)
    (hF : ∀ x : tAlgP D A Jl Jj N₀ T V,
      (x : Matrix (Fin a) (Fin a) (ZMod p)) ∈ commSub D A → ψ₁ x = ψ₂ x)
    (hP : ∀ (x : tAlgP D A Jl Jj N₀ T V) (k : Fin 3),
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pv Jl Jj N₀ (V k) → ψ₁ x = ψ₂ x)
    (hD : ∀ (x : tAlgP D A Jl Jj N₀ T V) (k : Fin 3) (X : Matrix (Fin a) (Fin a) (ZMod p)),
      X * N₀ = con T (V k).1 →
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pv Jl Jj N₀ (V k) * X * pv Jl Jj N₀ (V k) →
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
    have e : (⟨y + z, Subalgebra.add_mem _ hy hz⟩ : tAlgP D A Jl Jj N₀ T V) = ⟨y, hy⟩ + ⟨z, hz⟩ :=
      rfl
    rw [e, map_add, map_add, ihy, ihz]
  | mul y z hy hz ihy ihz =>
    have e : (⟨y * z, Subalgebra.mul_mem _ hy hz⟩ : tAlgP D A Jl Jj N₀ T V) = ⟨y, hy⟩ * ⟨z, hz⟩ :=
      rfl
    rw [e, map_mul, map_mul, ihy, ihz]

/-- The algebra of a sub-triple lies in the algebra of the triple. -/
theorem tAlgP_mono {V' : Fin 3 → MP (ZMod p) m} (h : ∀ k, ∃ k', V k = V' k') :
    tAlgP D A Jl Jj N₀ T V ≤ tAlgP D A Jl Jj N₀ T V' := by
  refine Algebra.adjoin_le ?_
  rintro M (hM | ⟨k, rfl⟩ | ⟨k, X, hX, rfl⟩)
  · exact comm_mem hM
  · obtain ⟨k', hk'⟩ := h k
    rw [hk']
    exact pv_mem k'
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

/-- **The zero mark is admissible**: `U_0 = 0` and `X_0 = V_j`. -/
theorem adm_zero : Adm D A Jl Jj N₀ (0 : MP (ZMod p) m) := by
  have hU : Uv Jl (0 : MP (ZMod p) m) = ⊥ := by
    rw [Uv, Prod.fst_zero, Prod.snd_zero, uof_zero, bot_sup_eq]
  have hX : Xv Jj N₀ (0 : MP (ZMod p) m) = ⊤ := by
    rw [Xv, GroupIso.W18Paired.Wv, Prod.fst_zero, Prod.snd_zero, wof_zero, inf_top_eq,
      Submodule.map_top, range_N₀ hS]
  refine ⟨by rw [hU, bot_inf_eq], by rw [hU, hX, bot_sup_eq], fun k _ u hu => ?_,
    fun k _ x _ => by rw [hX]; trivial⟩
  rw [hU, Submodule.mem_bot] at hu ⊢
  rw [hu, Matrix.mulVec_zero]

theorem admV_s1 {v : MP (ZMod p) m} (hv : Adm D A Jl Jj N₀ v) : AdmV D A Jl Jj N₀ (s1 v) := by
  intro k
  fin_cases k
  · exact hv
  · exact adm_zero hS
  · exact adm_zero hS

theorem admV_s2 {u v : MP (ZMod p) m} (hu : Adm D A Jl Jj N₀ u) (hv : Adm D A Jl Jj N₀ v) :
    AdmV D A Jl Jj N₀ (s2 u v) := by
  intro k
  fin_cases k
  · exact hu
  · exact hv
  · exact adm_zero hS

/-- **The value at zero is zero.** -/
theorem psys_zero {need : ℕ} {T : Ten (ZMod p) m a b}
    {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))} {ε : commSub D A →+* K}
    {lam : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)}
    (h : PSys D A Jl Jj N₀ need T K ε lam) : lam 0 = 0 := by
  obtain ⟨ψ, -, -, hD, -⟩ := h (s1 0) (admV_s1 hS (adm_zero hS))
  have hX : (0 : Matrix (Fin a) (Fin a) (ZMod p)) * N₀ = con T (s1 (0 : MP (ZMod p) m) 0).1 := by
    rw [Matrix.zero_mul]
    show 0 = con T (0 : MP (ZMod p) m).1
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
    {V V' : Fin 3 → MP (ZMod p) m} (hVV : ∀ k, ∃ k', V k = V' k')
    (ψ : tAlgP D A Jl Jj N₀ T V →+* K) (ψ' : tAlgP D A Jl Jj N₀ T V' →+* K)
    (hF : ∀ (x : tAlgP D A Jl Jj N₀ T V) (hx : (x : Matrix (Fin a) (Fin a) (ZMod p)) ∈ commSub D A),
      ψ x = ε ⟨x, hx⟩)
    (hP : ∀ (x : tAlgP D A Jl Jj N₀ T V) (k : Fin 3),
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pv Jl Jj N₀ (V k) → ψ x = 1)
    (hD : ∀ (x : tAlgP D A Jl Jj N₀ T V) (k : Fin 3) (X : Matrix (Fin a) (Fin a) (ZMod p)),
      X * N₀ = con T (V k).1 →
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pv Jl Jj N₀ (V k) * X * pv Jl Jj N₀ (V k) →
      ((ψ x : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam (V k).1)
    (hF' : ∀ (x : tAlgP D A Jl Jj N₀ T V')
      (hx : (x : Matrix (Fin a) (Fin a) (ZMod p)) ∈ commSub D A),
      ψ' x = ε ⟨x, hx⟩)
    (hP' : ∀ (x : tAlgP D A Jl Jj N₀ T V') (k : Fin 3),
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pv Jl Jj N₀ (V' k) → ψ' x = 1)
    (hD' : ∀ (x : tAlgP D A Jl Jj N₀ T V') (k : Fin 3) (X : Matrix (Fin a) (Fin a) (ZMod p)),
      X * N₀ = con T (V' k).1 →
      (x : Matrix (Fin a) (Fin a) (ZMod p)) = pv Jl Jj N₀ (V' k) * X * pv Jl Jj N₀ (V' k) →
      ((ψ' x : K) : Matrix (Fin L) (Fin L) (ZMod p)) = lam (V' k).1) :
    ψ'.comp (Subalgebra.inclusion (tAlgP_mono hVV)).toRingHom = ψ := by
  refine tAlgP_ext _ _ (fun x hx => ?_) (fun x k hx => ?_) fun x k X hX hx => ?_
  · rw [hF x hx, RingHom.comp_apply]
    exact hF' _ hx
  · obtain ⟨k', hk'⟩ := hVV k
    have hx' : ((Subalgebra.inclusion (tAlgP_mono hVV) x : tAlgP D A Jl Jj N₀ T V') :
        Matrix (Fin a) (Fin a) (ZMod p)) = pv Jl Jj N₀ (V' k') := by
      rw [Subalgebra.coe_inclusion, hx, hk']
    rw [hP x k hx, RingHom.comp_apply]
    exact hP' _ k' hx'
  · obtain ⟨k', hk'⟩ := hVV k
    have hX' : X * N₀ = con T (V' k').1 := by rw [← hk']; exact hX
    have hx' : ((Subalgebra.inclusion (tAlgP_mono hVV) x : tAlgP D A Jl Jj N₀ T V') :
        Matrix (Fin a) (Fin a) (ZMod p)) = pv Jl Jj N₀ (V' k') * X * pv Jl Jj N₀ (V' k') := by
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
    (h : PSys D A Jl Jj N₀ need T K ε lam) (h' : PSys D A Jl Jj N₀ need T K ε' lam') :
    ∃ j < L * L, ∀ v : MP (ZMod p) m, Adm D A Jl Jj N₀ v → lam' v.1 = lam v.1 ^ (p ^ j) := by
  classical
  let _ : Field K := hK.toField
  have : Finite K := Subtype.finite
  choose ψ hF hP hD hcd using h
  choose ψ' hF' hP' hD' hcd' using h'
  set τ := frobK (p := p) K with hτ
  have hexp : ∀ V (hV : AdmV D A Jl Jj N₀ V), ∃ e : ℕ, ∀ x, ψ' V hV x = (τ ^ e) (ψ V hV x) := by
    intro V hV
    exact exists_frob_of_ker (ψ V hV) (ψ' V hV)
      (ker_eq_of_large (ψ V hV) (ψ' V hV) hc (hcd V hV) (hcd' V hV))
  have hmod : ∀ X : Set K, ∃ n : ℕ, ∀ z, z ∈ fixZ τ X ↔ (n : ℤ) ∣ z := fun X =>
    exists_nat_of_addSubgroup _
  let X : MP (ZMod p) m → Set K := fun v =>
    if hv : Adm D A Jl Jj N₀ v then Set.range (ψ (s1 v) (admV_s1 hS hv)) else ∅
  choose n hn using fun v => hmod (X v)
  let a1 : MP (ZMod p) m → ℕ := fun v =>
    if hv : Adm D A Jl Jj N₀ v then (hexp (s1 v) (admV_s1 hS hv)).choose else 0
  have ha1 : ∀ v (hv : Adm D A Jl Jj N₀ v) x, ψ' (s1 v) (admV_s1 hS hv) x =
      (τ ^ a1 v) (ψ (s1 v) (admV_s1 hS hv) x) := by
    intro v hv x
    simp only [a1, hv, dite_true]
    exact (hexp (s1 v) (admV_s1 hS hv)).choose_spec x
  have hpair : ∀ u (hu : Adm D A Jl Jj N₀ u) v (hv : Adm D A Jl Jj N₀ v) (e : ℕ),
      (∀ x, ψ' (s2 u v) (admV_s2 hS hu hv) x = (τ ^ e) (ψ (s2 u v) (admV_s2 hS hu hv) x)) →
      ((e : ℤ) - a1 u ∈ fixZ τ (X u)) ∧ ((e : ℤ) - a1 v ∈ fixZ τ (X v)) := by
    intro u hu v hv e he
    have hr := restrictP_eq (s1_sub_left' u v) _ _ (hF _ (admV_s1 hS hu)) (hP _ (admV_s1 hS hu))
      (hD _ (admV_s1 hS hu)) (hF _ (admV_s2 hS hu hv)) (hP _ (admV_s2 hS hu hv))
      (hD _ (admV_s2 hS hu hv))
    have hr' := restrictP_eq (s1_sub_left' u v) _ _ (hF' _ (admV_s1 hS hu))
      (hP' _ (admV_s1 hS hu)) (hD' _ (admV_s1 hS hu)) (hF' _ (admV_s2 hS hu hv))
      (hP' _ (admV_s2 hS hu hv)) (hD' _ (admV_s2 hS hu hv))
    have hrv := restrictP_eq (s1_sub_right' u v) _ _ (hF _ (admV_s1 hS hv))
      (hP _ (admV_s1 hS hv)) (hD _ (admV_s1 hS hv)) (hF _ (admV_s2 hS hu hv))
      (hP _ (admV_s2 hS hu hv)) (hD _ (admV_s2 hS hu hv))
    have hrv' := restrictP_eq (s1_sub_right' u v) _ _ (hF' _ (admV_s1 hS hv))
      (hP' _ (admV_s1 hS hv)) (hD' _ (admV_s1 hS hv)) (hF' _ (admV_s2 hS hu hv))
      (hP' _ (admV_s2 hS hu hv)) (hD' _ (admV_s2 hS hu hv))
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
    (Finset.univ.filter fun v : MP (ZMod p) m => Adm D A Jl Jj N₀ v) n
    (fun v => (a1 v : ℤ)) (by
      intro u hu v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      obtain ⟨e, he⟩ := hexp (s2 u v) (admV_s2 hS hu hv)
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
  have hvm : v ∈ Finset.univ.filter fun v : MP (ZMod p) m => Adm D A Jl Jj N₀ v := by simp [hv]
  have hfix : c0 - a1 v ∈ fixZ τ (X v) := (hn v _).2 (hc0 v hvm)
  obtain ⟨Y, hY⟩ := exists_op hS (con T v.1)
  have hDm : pv Jl Jj N₀ v * Y * pv Jl Jj N₀ v ∈ tAlgP D A Jl Jj N₀ T (s1 v) :=
    d_mem (V := s1 v) 0 hY
  have hx : ψ (s1 v) (admV_s1 hS hv) ⟨_, hDm⟩ ∈ X v := by
    simp only [X, hv, dite_true]
    exact ⟨_, rfl⟩
  have key := smul_eq_of_mem_fixZ τ _ _ _ hfix _ hx
  rw [zpow_natCast, AlgEquiv.smul_def, AlgEquiv.smul_def, ← ha1 v hv, hτc] at key
  have e1 : ((ψ' (s1 v) (admV_s1 hS hv) ⟨_, hDm⟩ : K) : Matrix (Fin L) (Fin L) (ZMod p)) =
      lam' v.1 := hD' (s1 v) (admV_s1 hS hv) ⟨_, hDm⟩ 0 Y hY rfl
  have e2 : ((ψ (s1 v) (admV_s1 hS hv) ⟨_, hDm⟩ : K) : Matrix (Fin L) (Fin L) (ZMod p)) =
      lam v.1 := hD (s1 v) (admV_s1 hS hv) ⟨_, hDm⟩ 0 Y hY rfl
  rw [← e1, ← key, AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ZMod.card, Subalgebra.coe_pow, e2]

end Uniq

end GroupIso.W20PNoFail
