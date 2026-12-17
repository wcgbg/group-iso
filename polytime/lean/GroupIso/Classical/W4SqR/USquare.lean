import GroupIso.Classical.W4SqR.URoot

/-!
# Generation of `SL_n` and the special linear tensor square

Helpers (wave 4, key `SqR`) for `GroupIso.Classical.su_square_contains_sl` (`family:su-square`:
"These unipotents generate `SL_{2m}`", and `family:su-square`: "together with `SL_{2m}` on the scalar
extension of `E ⊕ F`, they generate `SL_{2m+1}`").

* `w_eq`, `diag2n_eq`, `comm_eq`: `diag(c, c⁻¹)` at `i, j` is a product of six transvections, and
  `[t_{xz}(c), t_{zy}(1)] = t_{xy}(c)` for distinct `x, y, z`.
* `sl_mem_of_transvections`: a monoid of matrices containing every elementary transvection
  contains `SL(ι, K)`.
* `UCoords.sl_mem`: in hyperbolic coordinates `V = E ⊕ E' ⊕ Z`, a monoid containing the upper and
  lower block unipotents `1 + Q_a B P_b`, `1 + Q_b B P_a` and the elementary matrices
  `1 + Q_z (c e_{s k₀}) P_b`, `1 + Q_a (c e_{k₀ s}) P_z` contains `SL_n(K)`: in the basis
  `(Q_a | Q_b | Q_z)` these are elementary transvections, and commutators give the others.

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix

section Gen

variable {K : Type} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem w_eq {i j : ι} (hij : i ≠ j) {a : K} (ha : a ≠ 0) :
    transvection i j a * transvection j i (-a⁻¹) * transvection i j a =
      1 - single i i 1 - single j j 1 + single i j a + single j i (-a⁻¹) := by
  have e2 : ∀ (p q : ι) (a b : K), single p j a * single i q b = 0 :=
    fun p q a b => single_mul_single_of_ne a p j i hij.symm b
  simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_same, e2, add_zero]
  have h1 : a * -a⁻¹ = -1 := by field_simp
  have h2 : -a⁻¹ * a = -1 := by field_simp
  rw [h1, h2, neg_one_mul]
  simp only [← single_neg]
  abel

theorem diag2n_eq {i j : ι} (hij : i ≠ j) {c : K} (hc : c ≠ 0) :
    ((Matrix.SpecialLinearGroup.diag2n hij c hc : Matrix.SpecialLinearGroup ι K) : Matrix ι ι K) =
      (transvection i j c * transvection j i (-c⁻¹) * transvection i j c) *
        (transvection i j (-1) * transvection j i (-(-1)⁻¹) * transvection i j (-1)) := by
  have e1 : ∀ (p q : ι) (a b : K), single p i a * single j q b = 0 :=
    fun p q a b => single_mul_single_of_ne a p i j hij b
  have e2 : ∀ (p q : ι) (a b : K), single p j a * single i q b = 0 :=
    fun p q a b => single_mul_single_of_ne a p j i hij.symm b
  rw [w_eq hij hc, w_eq hij (neg_ne_zero.2 one_ne_zero), Matrix.SpecialLinearGroup.diag2n_coe]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
    Matrix.mul_one, single_mul_single_same, e1, e2]
  ext k l
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single_apply,
    Matrix.diagonal_apply, Matrix.zero_apply]
  by_cases hki : k = i <;> by_cases hli : l = i <;> by_cases hkj : k = j <;>
    by_cases hlj : l = j <;>
    simp [hki, hli, hkj, hlj, hij, Ne.symm hij, @eq_comm _ i, @eq_comm _ j]

theorem comm_eq {x y z : ι} (hxy : x ≠ y) (hxz : x ≠ z) (hzy : z ≠ y) (c : K) :
    transvection x z c * transvection z y 1 * transvection x z (-c) * transvection z y (-1) =
      transvection x y c := by
  have a1 : ∀ (p q : ι) (a b : K), single p z a * single x q b = 0 :=
    fun p q a b => single_mul_single_of_ne a p z x hxz.symm b
  have a2 : ∀ (p q : ι) (a b : K), single p y a * single z q b = 0 :=
    fun p q a b => single_mul_single_of_ne a p y z hzy.symm b
  have a3 : ∀ (p q : ι) (a b : K), single p y a * single x q b = 0 :=
    fun p q a b => single_mul_single_of_ne a p y x hxy.symm b
  simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    single_mul_single_same, a1, a2, a3, add_zero]
  simp only [mul_neg, mul_one, neg_neg, ← single_neg]
  abel

/-- **Transvections generate `SL`** (as a monoid): a monoid of matrices containing every
elementary transvection contains `SL(ι, K)` (`diag(c, c⁻¹)` is a product of transvections). -/
theorem sl_mem_of_transvections [Nontrivial (ι)] (S : Submonoid (Matrix (ι) (ι) K))
    (hT : ∀ x y : ι, x ≠ y → ∀ c : K, transvection x y c ∈ S) (M : SpecialLinearGroup ι K) :
    (M : Matrix (ι) (ι) K) ∈ S := by
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun M => (M : Matrix (ι) (ι) K) ∈ S) M
    (fun i j hij c hc => ?_) (fun i j hij a => ?_) (fun A B hA hB => ?_)
  · show ((SpecialLinearGroup.diag2n hij c hc : SpecialLinearGroup ι K) : Matrix (ι) (ι) K) ∈ S
    rw [diag2n_eq hij hc]
    exact S.mul_mem (S.mul_mem (S.mul_mem (hT _ _ hij _) (hT _ _ hij.symm _)) (hT _ _ hij _))
      (S.mul_mem (S.mul_mem (hT _ _ hij _) (hT _ _ hij.symm _)) (hT _ _ hij _))
  · show ((SpecialLinearGroup.transvection hij a : SpecialLinearGroup ι K) : Matrix (ι) (ι) K) ∈ S
    rw [SpecialLinearGroup.transvection_coe]
    exact hT i j hij a
  · show ((A * B : SpecialLinearGroup ι K) : Matrix (ι) (ι) K) ∈ S
    rw [SpecialLinearGroup.coe_mul]
    exact S.mul_mem hA hB

omit [Fintype ι] [DecidableEq ι] in
theorem mul_single_mul_apply {κ α β : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Q : Matrix α ι K) (P : Matrix κ β K) (x : ι) (y : κ) (c : K) (a : α) (b : β) :
    (Q * single x y c * P) a b = Q a x * c * P y b := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_mul, ite_and]

end Gen

/-- The index type `E ⊕ E' ⊕ Z` of a hyperbolic basis. -/
abbrev UIdx (m r : ℕ) := (Fin m ⊕ Fin m) ⊕ Fin r

section Coords

variable {K : Type} [Field K] {n m r : ℕ} {σ : K ≃+* K} {H : Matrix (Fin n) (Fin n) K}
  (X : UCoords σ H m r)

/-- The basis matrix `(Q_a | Q_b | Q_z)`. -/
def UCoords.cM : Matrix (Fin n) ((Fin m ⊕ Fin m) ⊕ Fin r) K := fromCols (fromCols X.Qa X.Qb) X.Qz

/-- Its inverse `(P_a; P_b; P_z)`. -/
def UCoords.cM' : Matrix ((Fin m ⊕ Fin m) ⊕ Fin r) (Fin n) K := fromRows (fromRows X.Pa X.Pb) X.Pz

theorem UCoords.cM'_cM : X.cM' * X.cM = 1 := by
  rw [UCoords.cM', UCoords.cM, fromRows_mul_fromCols, fromRows_mul_fromCols, fromRows_mul,
    mul_fromCols, X.haa, X.hab, X.hba, X.hbb, X.haz, X.hbz, X.hza, X.hzb, X.hzz, fromBlocks_one,
    fromRows_zero, fromCols_zero, fromBlocks_one]

theorem UCoords.cM_cM' : X.cM * X.cM' = 1 := by
  simp only [UCoords.cM, UCoords.cM', fromCols_mul_fromRows, X.hsum]

/-- Conjugation `M ↦ (Q_a | Q_b | Q_z) M (P_a; P_b; P_z)`, a monoid homomorphism. -/
def UCoords.gam : Matrix ((Fin m ⊕ Fin m) ⊕ Fin r) ((Fin m ⊕ Fin m) ⊕ Fin r) K →*
    Matrix (Fin n) (Fin n) K where
  toFun M := X.cM * M * X.cM'
  map_one' := by rw [Matrix.mul_one, X.cM_cM']
  map_mul' M N := by
    rw [show X.cM * M * X.cM' * (X.cM * N * X.cM') = X.cM * M * (X.cM' * X.cM) * N * X.cM' by
      simp only [Matrix.mul_assoc], X.cM'_cM, Matrix.mul_one]
    simp only [Matrix.mul_assoc]

theorem UCoords.gam_transvection (x y : (Fin m ⊕ Fin m) ⊕ Fin r) (c : K) :
    X.gam (transvection x y c) = 1 + X.cM * single x y c * X.cM' := by
  show X.cM * (1 + single x y c) * X.cM' = _
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, X.cM_cM']

/-- **`SL_n(K)` from block unipotents and elementary matrices** (`family:su-square`). -/
theorem UCoords.sl_mem (hn : 2 * m + r = n) (S : Submonoid (Matrix (Fin n) (Fin n) K))
    (k₀ : Fin m) (hU : ∀ B, 1 + X.nm B 0 0 ∈ S) (hL : ∀ B, 1 + X.swap.nm B 0 0 ∈ S)
    (hZ1 : ∀ (s : Fin r) (c : K), 1 + X.nm 0 0 (c • single s k₀ (1 : K)) ∈ S)
    (hZ2 : ∀ (s : Fin r) (c : K), 1 + X.nm 0 (c • single k₀ s (1 : K)) 0 ∈ S)
    (g : Matrix (Fin n) (Fin n) K) (hg : g.det = 1) : g ∈ S := by
  set Sι : Submonoid (Matrix (UIdx m r) (UIdx m r) K) := S.comap X.gam
  have hmem : ∀ x y c, 1 + X.cM * single x y c * X.cM' ∈ S → transvection x y c ∈ Sι :=
    fun x y c h => by
      show X.gam (transvection x y c) ∈ S
      rwa [X.gam_transvection]
  have entry : ∀ {a b : ℕ} (Q : Matrix (Fin n) (Fin a) K) (P : Matrix (Fin b) (Fin n) K)
      (x y : UIdx m r) (k : Fin a) (l : Fin b) (c : K), (∀ i, X.cM i x = Q i k) →
      (∀ j, X.cM' y j = P l j) →
      X.cM * single x y c * X.cM' = Q * single k l c * P := by
    intro a b Q P x y k l c hx hy
    ext i j
    rw [mul_single_mul_apply, hx, hy, mul_single_mul_apply]
  -- the four base families
  have bEE' : ∀ k l c,
      transvection (Sum.inl (Sum.inl k) : UIdx m r) (Sum.inl (Sum.inr l)) c ∈ Sι := by
    intro k l c
    refine hmem _ _ _ ?_
    rw [entry X.Qa X.Pb _ _ k l c (fun i => rfl) (fun j => rfl)]
    simpa [UCoords.nm] using hU (single k l c)
  have bE'E : ∀ k l c,
      transvection (Sum.inl (Sum.inr k) : UIdx m r) (Sum.inl (Sum.inl l)) c ∈ Sι := by
    intro k l c
    refine hmem _ _ _ ?_
    rw [entry X.Qb X.Pa _ _ k l c (fun i => rfl) (fun j => rfl)]
    simpa [UCoords.nm, UCoords.swap] using hL (single k l c)
  have bEZ : ∀ s c, transvection (Sum.inl (Sum.inl k₀) : UIdx m r) (Sum.inr s) c ∈ Sι := by
    intro s c
    refine hmem _ _ _ ?_
    rw [entry X.Qa X.Pz _ _ k₀ s c (fun i => rfl) (fun j => rfl)]
    simpa [UCoords.nm, smul_single] using hZ2 s c
  have bZE' : ∀ s c, transvection (Sum.inr s : UIdx m r) (Sum.inl (Sum.inr k₀)) c ∈ Sι := by
    intro s c
    refine hmem _ _ _ ?_
    rw [entry X.Qz X.Pb _ _ s k₀ c (fun i => rfl) (fun j => rfl)]
    simpa [UCoords.nm, smul_single] using hZ1 s c
  -- commutators
  have comm : ∀ x z y : UIdx m r, x ≠ y → x ≠ z → z ≠ y → (∀ c, transvection x z c ∈ Sι) →
      (∀ c, transvection z y c ∈ Sι) → ∀ c, transvection x y c ∈ Sι := by
    intro x z y hxy hxz hzy h1 h2 c
    rw [← comm_eq hxy hxz hzy c]
    exact Sι.mul_mem (Sι.mul_mem (Sι.mul_mem (h1 c) (h2 1)) (h1 (-c))) (h2 (-1))
  set a : UIdx m r := Sum.inl (Sum.inl k₀)
  set a' : UIdx m r := Sum.inl (Sum.inr k₀)
  have gEE : ∀ k l : Fin m, k ≠ l → ∀ c,
      transvection (Sum.inl (Sum.inl k) : UIdx m r) (Sum.inl (Sum.inl l)) c ∈ Sι := fun k l hkl =>
    comm _ a' _ (by simpa using hkl) (by simp [a']) (by simp [a']) (bEE' k k₀) (bE'E k₀ l)
  have gE'E' : ∀ k l : Fin m, k ≠ l → ∀ c,
      transvection (Sum.inl (Sum.inr k) : UIdx m r) (Sum.inl (Sum.inr l)) c ∈ Sι := fun k l hkl =>
    comm _ a _ (by simpa using hkl) (by simp [a]) (by simp [a]) (bE'E k k₀) (bEE' k₀ l)
  have gZE : ∀ s l c, transvection (Sum.inr s : UIdx m r) (Sum.inl (Sum.inl l)) c ∈ Sι := fun s l =>
    comm _ a' _ (by simp) (by simp [a']) (by simp [a']) (bZE' s) (bE'E k₀ l)
  have hT : ∀ x y : UIdx m r, x ≠ y → ∀ c, transvection x y c ∈ Sι := by
    intro x y hxy
    rcases x with (k | k) | s <;> rcases y with (l | l) | t
    · exact gEE k l (by simpa using hxy)
    · exact bEE' k l
    · by_cases hk : k = k₀
      · subst hk; exact bEZ t
      · exact comm _ a _ (by simp) (by simpa [a] using hk) (by simp [a]) (gEE k k₀ hk) (bEZ t)
    · exact bE'E k l
    · exact gE'E' k l (by simpa using hxy)
    · exact comm _ a _ (by simp) (by simp [a]) (by simp [a]) (bE'E k k₀) (bEZ t)
    · exact gZE s l
    · by_cases hl : l = k₀
      · subst hl; exact bZE' s
      · exact comm _ a' _ (by simp) (by simp [a']) (by simpa [a'] using Ne.symm hl) (bZE' s)
          (gE'E' k₀ l (Ne.symm hl))
    · exact comm _ a _ (by simpa using hxy) (by simp [a]) (by simp [a]) (gZE s k₀) (bEZ t)
  -- `g = Γ(M)` with `M = (P_a; P_b; P_z) g (Q_a | Q_b | Q_z) ∈ SL(ι)`
  have : Nontrivial (UIdx m r) := ⟨⟨a, a', by simp [a, a']⟩⟩
  set M := X.cM' * g * X.cM with hM
  have hcard : Fintype.card (UIdx m r) = n := by simp [UIdx, Fintype.card_sum]; omega
  set e : UIdx m r ≃ Fin n := Fintype.equivFinOfCardEq hcard
  have hdetM : M.det = 1 := by
    set N : Matrix (Fin n) (Fin n) K := X.cM.submatrix id e.symm
    set N' : Matrix (Fin n) (Fin n) K := X.cM'.submatrix e.symm id
    have h1 : N' * N = 1 := by
      have : N' * N = (X.cM' * X.cM).submatrix e.symm e.symm := by ext; rfl
      rw [this, X.cM'_cM, submatrix_one_equiv]
    have h2 : M = (N' * g * N).submatrix e e := by
      ext i j
      simp [N, N', M, Matrix.mul_apply]
    rw [h2, det_submatrix_equiv_self, det_mul, det_mul, hg, mul_one, ← det_mul, h1, det_one]
  have hgM : X.gam M = g := by
    show X.cM * (X.cM' * g * X.cM) * X.cM' = g
    simp only [← Matrix.mul_assoc, X.cM_cM', Matrix.one_mul]
    rw [Matrix.mul_assoc, X.cM_cM', Matrix.mul_one]
  have := sl_mem_of_transvections Sι hT ⟨M, hdetM⟩
  rw [← hgM]
  exact this

end Coords

end GroupIso.W4SqR
