import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Zero

/-!
# The balanced one-pair pattern: the marks with a scalar quotient value

The kernel of the field-value map in the balanced one-pair pattern of `tensor:affine-reduction`
(`tensor:affine-reduction`, with `tensor:compatible-field-quotients`, proof of `tensor:compatible-field-quotients`, and the
first case of `tensor:g7-field-value-exits`, proof of `tensor:g7-field-value-exits`), in the abstract setting of
`TTI2/Deep/W17Bal/Math.lean` and `TTI2/Deep/W17Bal/Tup.lean`, for the operators `T(ξ) N₀^{-1}` of
`tensor:balanced-pairing-contractions`.

When every triple of marks passes the test (no failing triple), the quotient value of a mark `ξ`
lies in the image of `𝕂` exactly when `T(ξ) N₀^{-1}` is a scalar `c ∈ 𝕂` up to rank below `a/3`
(`W17Bal.Good`), since a nonzero field value acts injectively on the annihilator, of dimension
above `2a/3`. So the kernel of the field-value map modulo `𝕂` (`tensor:g7-field-value-exits`: "every
solution carries `ker λ_x` to `ker λ_y`") is the set `zSet` of marks with a scalar, defined without
any choice of quotient fields or embeddings.

* `phi_eq_zero_of_ker`: an element of a finite matrix algebra that kills a nonzero vector of the
  annihilator of the kernel of a ring map `φ` to a field has `φ`-image zero;
* `exists_inv`: `N₀` is invertible (`W16Jz.range_top`, `W16Jz.ker_bot`);
* `phi_eq_of_good`, `good_of_phi`: for a field quotient `φ` of a tuple algebra with annihilator of
  dimension at least `need`, `3 (a - need) < a`, and the operator `M` of a mark `ξ`, a scalar
  `c ∈ 𝕂` satisfies `Good` iff `φ(M) = φ(c)`;
* `zSet D A N₀ T`: the marks `ξ` with a scalar `c ∈ 𝕂`, `3 rank(T(ξ) - c N₀) < a`;
* `zSet_add`, `zSet_smul`, `zSet_zero`, `zSub`: when every triple passes, `zSet` is a subspace (the
  kernel of the additive field-value map: `tensor:compatible-field-quotients`, `F_p`-linearity of the values);
* `zSet_act`, `zSet_addJ`: `zSet` is carried by the action of `h` to the marks `Cm(h⁻¹)ᵀ ξ`, and is
  unchanged by the pairing submodule (`tensor:balanced-pairing-contractions`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix Module GroupIso.W16Jz GroupIso.W17Bal

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ}

/-! ### A nonzero field value acts injectively on the annihilator -/

/-- **An element killing a nonzero vector of the annihilator has field value zero**: for a ring
map `φ` from a finite matrix algebra `B` to a field, if `x ∈ B` kills a nonzero vector of the
annihilator of `ker φ`, then `φ(x) = 0` (a nonzero `φ(x)` has an inverse `φ(y)`, `y ∈ B`, since
the powers of `φ(x)` repeat, and then `y x - 1` kills the annihilator). -/
theorem phi_eq_zero_of_ker [Finite K] {B : Subalgebra K (Matrix (Fin a) (Fin a) K)} {L : Type*}
    [Field L] (φ : B →+* L) {x : B} {v : Fin a → K} (hv : v ∈ GroupIso.W14T23.annKer B φ)
    (hv0 : v ≠ 0) (hx : (x : Matrix (Fin a) (Fin a) K) *ᵥ v = 0) : φ x = 0 := by
  by_contra hne
  have : Finite (Matrix (Fin a) (Fin a) K) := inferInstanceAs (Finite (Fin a → Fin a → K))
  have key : ∀ i j : ℕ, i < j → x ^ i = x ^ j → False := by
    intro i j hlt he
    have h1 : φ x ^ i * φ x ^ (j - i) = φ x ^ i * 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, ← map_pow, ← map_pow, he]
    have h2 : φ x ^ (j - i) = 1 := mul_left_cancel₀ (pow_ne_zero _ hne) h1
    have hji : j - i - 1 + 1 = j - i := by omega
    have h3 : φ (x ^ (j - i - 1) * x - 1) = 0 := by
      rw [map_sub, map_one, ← pow_succ, hji, map_pow, h2, sub_self]
    have h4 := hv _ h3
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_one, Subalgebra.coe_pow,
      sub_mulVec, ← mulVec_mulVec, hx, mulVec_zero, one_mulVec, zero_sub, neg_eq_zero] at h4
    exact hv0 h4
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => x ^ k)
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h he
  · exact key j i h he.symm

/-! ### The operators -/

variable {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K} {B : G →* Matrix (Fin b) (Fin b) K}
  {N₀ : Matrix (Fin a) (Fin b) K} {Cm : G →* Matrix (Fin m) (Fin m) K}

/-- **`N₀` is invertible**: a nonzero invariant pairing of irreducible modules is bijective. -/
theorem exists_inv (hS : Setting D A B N₀) :
    ∃ N' : Matrix (Fin b) (Fin a) K, N₀ * N' = 1 ∧ N' * N₀ = 1 := by
  have hinj : Function.Injective (Matrix.toLin' N₀) := ker_bot hS.irrB hS.mem hS.ne
  have hsurj : Function.Surjective (Matrix.toLin' N₀) :=
    LinearMap.range_eq_top.1 (range_top hS.irrA hS.mem hS.ne)
  let e := LinearEquiv.ofBijective (Matrix.toLin' N₀) ⟨hinj, hsurj⟩
  refine ⟨LinearMap.toMatrix' (e.symm : (Fin a → K) →ₗ[K] (Fin b → K)), ?_, ?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext fun v => e.apply_symm_apply v
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_one]
    exact LinearMap.ext fun v => e.symm_apply_apply v

/-- The rank of an operator `M` with `M N₀ = X` is the rank of `X`. -/
theorem rank_eq_of_mul {M : Matrix (Fin a) (Fin a) K} {X : Matrix (Fin a) (Fin b) K}
    {N' : Matrix (Fin b) (Fin a) K} (hN' : N₀ * N' = 1) (hM : M * N₀ = X) : M.rank = X.rank := by
  apply le_antisymm
  · have e : M = X * N' := by rw [← hM, Matrix.mul_assoc, hN', Matrix.mul_one]
    rw [e]
    exact rank_mul_le_left _ _
  · rw [← hM]
    exact rank_mul_le_left _ _

/-- The tuple algebra contains `𝕂`. -/
theorem comm_mem_tAlg {T : Ten K m a b} {S : Fin 3 → Fin m → K} {c : Matrix (Fin a) (Fin a) K}
    (hc : c ∈ commSub D A) : c ∈ tAlg D A N₀ T S :=
  Algebra.subset_adjoin (Or.inl hc)

/-- The tuple algebra contains the operators of the marks of the triple. -/
theorem op_mem_tAlg {T : Ten K m a b} {S : Fin 3 → Fin m → K} {M : Matrix (Fin a) (Fin a) K}
    (k : Fin 3) (hM : M * N₀ = con T (S k)) : M ∈ tAlg D A N₀ T S :=
  Algebra.subset_adjoin (Or.inr ⟨k, hM⟩)

/-! ### Scalars and field values -/

section Quot

variable {need : ℕ} {T : Ten K m a b} {S : Fin 3 → Fin m → K} {L : Type*} [Field L]

/-- **A scalar up to small rank has the same field value** as the operator: for a field quotient
`φ` of a tuple algebra with annihilator of dimension at least `need`, `3 (a - need) < a`, the
operator `M` of the mark `ξ` and `c ∈ 𝕂` with `Good N₀ T ξ c`, `φ(M) = φ(c)` (the kernel of `M - c`,
of dimension above `2a/3`, meets the annihilator). -/
theorem phi_eq_of_good [Finite K] (hneed : 3 * (a - need) < a)
    {N' : Matrix (Fin b) (Fin a) K} (hN' : N₀ * N' = 1)
    (φ : tAlg D A N₀ T S →+* L) (hφ : need ≤ finrank K (GroupIso.W14T23.annKer (tAlg D A N₀ T S) φ))
    {M c : tAlg D A N₀ T S} {ξ : Fin m → K} (hM : (M : Matrix (Fin a) (Fin a) K) * N₀ = con T ξ)
    (hg : Good N₀ T ξ (c : Matrix (Fin a) (Fin a) K)) : φ M = φ c := by
  set x : tAlg D A N₀ T S := M - c
  have hxN : (x : Matrix (Fin a) (Fin a) K) * N₀ = con T ξ - (c : Matrix (Fin a) (Fin a) K) * N₀ := by
    simp only [x, Subalgebra.coe_sub, Matrix.sub_mul, hM]
  have hr : (x : Matrix (Fin a) (Fin a) K).rank =
      (con T ξ - (c : Matrix (Fin a) (Fin a) K) * N₀).rank := rank_eq_of_mul hN' hxN
  unfold Good at hg
  let U := LinearMap.ker (Matrix.toLin' (x : Matrix (Fin a) (Fin a) K))
  let W := GroupIso.W14T23.annKer (tAlg D A N₀ T S) φ
  have hU : finrank K U + (x : Matrix (Fin a) (Fin a) K).rank = a := by
    have h := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (x : Matrix (Fin a) (Fin a) K))
    rw [finrank_fin_fun] at h
    have hrk : (x : Matrix (Fin a) (Fin a) K).rank =
        finrank K (LinearMap.range (Matrix.toLin' (x : Matrix (Fin a) (Fin a) K))) := rfl
    have hUe : finrank K U =
        finrank K (LinearMap.ker (Matrix.toLin' (x : Matrix (Fin a) (Fin a) K))) := rfl
    omega
  have hφ' : need ≤ finrank K W := hφ
  have hW : finrank K W ≤ a := by
    have := Submodule.finrank_le W
    rwa [finrank_fin_fun] at this
  have hsup : finrank K ↥(U ⊔ W) ≤ a := by
    have := Submodule.finrank_le (U ⊔ W)
    rwa [finrank_fin_fun] at this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hpos : 0 < finrank K ↥(U ⊓ W) := by omega
  have hne : U ⊓ W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hx0 : φ x = 0 := phi_eq_zero_of_ker φ (Submodule.mem_inf.1 hv).2 hv0
    (by have := (Submodule.mem_inf.1 hv).1; simpa [U, Matrix.toLin'_apply] using this)
  simpa [x, map_sub, sub_eq_zero] using hx0

/-- **Equal field values give a scalar up to small rank**: if `φ(M) = φ(c)` for the operator `M`
of `ξ`, then `M - c` kills the annihilator and `3 rank(T(ξ) - c N₀) < a`. -/
theorem good_of_phi (hneed : 3 * (a - need) < a)
    (φ : tAlg D A N₀ T S →+* L) (hφ : need ≤ finrank K (GroupIso.W14T23.annKer (tAlg D A N₀ T S) φ))
    {M c : tAlg D A N₀ T S} {ξ : Fin m → K} (hM : (M : Matrix (Fin a) (Fin a) K) * N₀ = con T ξ)
    (he : φ M = φ c) : Good N₀ T ξ (c : Matrix (Fin a) (Fin a) K) := by
  have h0 : φ (M - c) = 0 := by rw [map_sub, he, sub_self]
  have hr : ((M - c : tAlg D A N₀ T S) : Matrix (Fin a) (Fin a) K).rank ≤ a - need :=
    rank_le_of_ann (W := GroupIso.W14T23.annKer (tAlg D A N₀ T S) φ) (fun w hw => hw (M - c) h0) hφ
  have hxN : ((M - c : tAlg D A N₀ T S) : Matrix (Fin a) (Fin a) K) * N₀ =
      con T ξ - (c : Matrix (Fin a) (Fin a) K) * N₀ := by
    simp only [Subalgebra.coe_sub, Matrix.sub_mul, hM]
  have h2 := rank_mul_le_left ((M - c : tAlg D A N₀ T S) : Matrix (Fin a) (Fin a) K) N₀
  rw [hxN] at h2
  unfold Good
  omega

end Quot

/-! ### The marks with a scalar -/

variable (D A N₀) in
/-- **The marks with a scalar quotient value**: `ξ` such that `3 rank(T(ξ) - c N₀) < a` for some
`c ∈ 𝕂` (the kernel of the field-value map modulo `𝕂` when every triple passes). -/
def zSet (T : Ten K m a b) : Set (Fin m → K) := {ξ | ∃ c ∈ commSub D A, Good N₀ T ξ c}

/-- **The marks with a scalar are closed under addition** when the triple `(ξ, η, ξ + η)` passes
(`tensor:compatible-field-quotients`: the compatible quotient values are additive). -/
theorem zSet_add [Finite K] (hS : Setting D A B N₀) {need : ℕ} (hneed : 3 * (a - need) < a)
    {T : Ten K m a b} {ξ η : Fin m → K} (hP : TPass D A N₀ need T ![ξ, η, ξ + η])
    (hξ : ξ ∈ zSet D A N₀ T) (hη : η ∈ zSet D A N₀ T) : ξ + η ∈ zSet D A N₀ T := by
  obtain ⟨c1, hc1, g1⟩ := hξ
  obtain ⟨c2, hc2, g2⟩ := hη
  obtain ⟨N', hN1, hN2⟩ := exists_inv hS
  set S : Fin 3 → Fin m → K := ![ξ, η, ξ + η] with hSdef
  obtain ⟨L, hL, φ, hφ⟩ := hP
  have hop : ∀ (k : Fin 3) (ζ : Fin m → K), S k = ζ → con T ζ * N' ∈ tAlg D A N₀ T S :=
    fun k ζ e => op_mem_tAlg k (by rw [Matrix.mul_assoc, hN2, Matrix.mul_one, e])
  let M1 : tAlg D A N₀ T S := ⟨con T ξ * N', hop 0 ξ rfl⟩
  let M2 : tAlg D A N₀ T S := ⟨con T η * N', hop 1 η rfl⟩
  let M3 : tAlg D A N₀ T S := ⟨con T (ξ + η) * N', hop 2 (ξ + η) rfl⟩
  let k1 : tAlg D A N₀ T S := ⟨c1, comm_mem_tAlg hc1⟩
  let k2 : tAlg D A N₀ T S := ⟨c2, comm_mem_tAlg hc2⟩
  have hmul : ∀ ζ : Fin m → K, con T ζ * N' * N₀ = con T ζ := fun ζ => by
    rw [Matrix.mul_assoc, hN2, Matrix.mul_one]
  have e1 : φ M1 = φ k1 := phi_eq_of_good hneed hN1 φ hφ (hmul ξ) g1
  have e2 : φ M2 = φ k2 := phi_eq_of_good hneed hN1 φ hφ (hmul η) g2
  have e3 : M3 = M1 + M2 := by
    apply Subtype.ext
    show con T (ξ + η) * N' = con T ξ * N' + con T η * N'
    rw [con_add_left, Matrix.add_mul]
  have e4 : φ M3 = φ (k1 + k2) := by rw [e3, map_add, map_add, e1, e2]
  have g3 : Good N₀ T (ξ + η) ((k1 + k2 : tAlg D A N₀ T S) : Matrix (Fin a) (Fin a) K) :=
    good_of_phi hneed φ hφ (M := M3) (hmul (ξ + η)) e4
  have e5 : ((k1 + k2 : tAlg D A N₀ T S) : Matrix (Fin a) (Fin a) K) = c1 + c2 := rfl
  rw [e5] at g3
  exact ⟨c1 + c2, (commSub D A).add_mem hc1 hc2, g3⟩

/-- The marks with a scalar are closed under scalar multiplication. -/
theorem zSet_smul {T : Ten K m a b} (r : K) {ξ : Fin m → K} (hξ : ξ ∈ zSet D A N₀ T) :
    r • ξ ∈ zSet D A N₀ T := by
  obtain ⟨c, hc, g⟩ := hξ
  refine ⟨r • c, (commSub D A).smul_mem hc r, ?_⟩
  unfold Good at g ⊢
  rw [con_smul_left, Matrix.smul_mul, ← smul_sub]
  by_cases hr : r = 0
  · subst hr; rw [zero_smul, Matrix.rank_zero]; omega
  · rw [rank_smul' hr]; exact g

/-- The zero mark has a scalar. -/
theorem zSet_zero (hS : Setting D A B N₀) (T : Ten K m a b) : (0 : Fin m → K) ∈ zSet D A N₀ T := by
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · exfalso
      subst h0
      exact hS.ne (Matrix.ext fun r _ => r.elim0)
    · exact h0
  refine ⟨0, (commSub D A).zero_mem, ?_⟩
  unfold Good
  have : con T 0 = 0 := by simp [con]
  rw [this, Matrix.zero_mul, sub_zero, Matrix.rank_zero]
  omega

variable (D A N₀) in
/-- **The kernel of the field-value map** when every triple passes: `zSet` as a subspace. -/
def zSub [Finite K] (hS : Setting D A B N₀) {need : ℕ} (hneed : 3 * (a - need) < a)
    (T : Ten K m a b) (hall : ∀ S, TPass D A N₀ need T S) : Submodule K (Fin m → K) where
  carrier := zSet D A N₀ T
  add_mem' hξ hη := zSet_add hS hneed (hall _) hξ hη
  zero_mem' := zSet_zero hS T
  smul_mem' r _ hξ := zSet_smul r hξ

/-- **When every triple passes, the span of the marks with a scalar is that set.** -/
theorem span_zSet [Finite K] (hS : Setting D A B N₀) {need : ℕ} (hneed : 3 * (a - need) < a)
    (T : Ten K m a b) (hall : ∀ S, TPass D A N₀ need T S) :
    Submodule.span K (zSet D A N₀ T) = zSub D A N₀ hS hneed T hall :=
  le_antisymm (Submodule.span_le.2 fun _ h => h) Submodule.subset_span

/-! ### Covariance -/

/-- `h⁻¹` undoes the action of `h`. -/
theorem act_inv_act (h : G) (T : Ten K m a b) :
    act Cm A B h⁻¹ (act Cm A B h T) = T := by
  refine ten_ext fun ξ => ?_
  conv_lhs => rw [← mark_surj Cm h⁻¹ ξ]
  rw [con_act, con_act]
  have hB : (B h)ᵀ * (B h⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, inv_mul_hom, Matrix.transpose_one]
  calc A h⁻¹ * (A h * con T ξ * (B h)ᵀ) * (B h⁻¹)ᵀ
      = (A h⁻¹ * A h) * con T ξ * ((B h)ᵀ * (B h⁻¹)ᵀ) := by simp only [Matrix.mul_assoc]
    _ = con T ξ := by rw [inv_mul_hom, hB, Matrix.one_mul, Matrix.mul_one]

/-- A mark with a scalar is carried to a mark with a scalar by the action. -/
theorem zSet_act_mem (hS : Setting D A B N₀) (h : G) {T : Ten K m a b} {ξ : Fin m → K}
    (hξ : ξ ∈ zSet D A N₀ T) : (Cm h⁻¹)ᵀ *ᵥ ξ ∈ zSet D A N₀ (act Cm A B h T) := by
  obtain ⟨c, hc, hg⟩ := hξ
  obtain ⟨κ, hκ, e⟩ := exists_kappa hS h
  exact ⟨A h * c * A h⁻¹ * κ, (commSub D A).mul_mem (conj_mem_comm hS h hc) hκ,
    conj_good (Cm := Cm) h e hg⟩

/-- **The marks with a scalar are covariant** (`tensor:balanced-pairing-contractions`): those of `h·T` are the
images `Cm(h⁻¹)ᵀ ξ` of those of `T`. -/
theorem zSet_act (hS : Setting D A B N₀) (h : G) (T : Ten K m a b) :
    zSet D A N₀ (act Cm A B h T) = (fun ξ => (Cm h⁻¹)ᵀ *ᵥ ξ) '' zSet D A N₀ T := by
  ext η
  constructor
  · intro hη
    refine ⟨(Cm h)ᵀ *ᵥ η, ?_, mark_surj Cm h η⟩
    have := zSet_act_mem (Cm := Cm) hS h⁻¹ hη
    rwa [inv_inv, act_inv_act] at this
  · rintro ⟨ξ, hξ, rfl⟩
    exact zSet_act_mem hS h hξ

/-- A mark with a scalar keeps one after adding an element of the pairing submodule. -/
theorem zSet_addJ_mem (hS : Setting D A B N₀) {T j : Ten K m a b} (hj : InJ A B D j)
    {ξ : Fin m → K} (hξ : ξ ∈ zSet D A N₀ T) : ξ ∈ zSet D A N₀ (T + j) := by
  obtain ⟨c, hc, hg⟩ := hξ
  obtain ⟨s, hs, e⟩ := exists_scalar hS (con_mem_pair hj ξ)
  exact ⟨c + s, (commSub D A).add_mem hc hs, good_add e hg⟩

/-- **The marks with a scalar are unchanged by the pairing submodule** (`tensor:balanced-pairing-contractions`). -/
theorem zSet_addJ (hS : Setting D A B N₀) {T j : Ten K m a b} (hj : InJ A B D j) :
    zSet D A N₀ (T + j) = zSet D A N₀ T := by
  ext ξ
  refine ⟨fun h => ?_, zSet_addJ_mem hS hj⟩
  have := zSet_addJ_mem hS (inJ_neg hj) h
  rwa [add_neg_cancel_right] at this

end GroupIso.W18Bal
