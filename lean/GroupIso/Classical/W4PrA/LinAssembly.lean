import GroupIso.Classical.W4PrA.LinBasic

/-!
# The special linear coordinate argument: twists and assembly

The coordinate argument for one special linear factor (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`: `same_linear_coord`. For `u ∈ P` the form `linF … u` is a `LinForm`
(`lin_van`), so on the standard basis its values are three evaluation pairing terms, each
between a natural and a dual position (`lin_coord`). Diagonal elements `diag(…, s, …, s⁻¹, …)`
of determinant one force equal Frobenius twists for every nonzero term (`twist_abs`), and then
the evaluation tensor `Σ_b e_b ⊗ e_b` is invariant (`pairT_lin_mem`). So `u` is the sum of three
insertions of invariant pairings (`sep_coord3`).
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

/-! ## Diagonal elements -/

section Diag

variable {K : Type} [Field K] {n : ℕ}

/-- The entries of `diag(…, s, …, s⁻¹, …)`, `s` at `j` and `s⁻¹` at `l`. -/
def dgF (j l : Fin n) (s : K) (x : Fin n) : K :=
  (if x = j then s else 1) * (if x = l then s⁻¹ else 1)

theorem dgF_ne_zero (j l : Fin n) {s : K} (hs : s ≠ 0) (x : Fin n) : dgF j l s x ≠ 0 := by
  unfold dgF
  refine mul_ne_zero ?_ ?_ <;> split_ifs <;> simp [hs]

theorem dgF_of_ne {j l x : Fin n} (s : K) (hxj : x ≠ j) (hxl : x ≠ l) : dgF j l s x = 1 := by
  simp [dgF, hxj, hxl]

theorem dgF_left {j l : Fin n} (s : K) (hjl : j ≠ l) : dgF j l s j = s := by
  simp [dgF, hjl]

/-- `diag(…, s, …, s⁻¹, …)` as an element of `GL_n(K)`. -/
noncomputable def dgGL (j l : Fin n) {s : K} (hs : s ≠ 0) : GL (Fin n) K :=
  ⟨diagonal (dgF j l s), diagonal fun x => (dgF j l s x)⁻¹,
    by rw [diagonal_mul_diagonal]; simp [mul_inv_cancel₀ (dgF_ne_zero j l hs _)],
    by rw [diagonal_mul_diagonal]; simp [inv_mul_cancel₀ (dgF_ne_zero j l hs _)]⟩

theorem det_dgGL {j l : Fin n} {s : K} (hs : s ≠ 0) :
    Matrix.GeneralLinearGroup.det (dgGL j l hs) = 1 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.val_det_apply]
  change (diagonal (dgF j l s)).det = 1
  rw [det_diagonal]
  simp only [dgF, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  exact mul_inv_cancel₀ hs

theorem act_dg [CharP K 2] (d : Bool) (j l : Fin n) {s : K} (hs : s ≠ 0) (x : Fin n) :
    act d (dgGL j l hs) (ee x) = (if d then (dgF j l s x)⁻¹ else dgF j l s x) • ee x := by
  cases d with
  | false =>
    simp only [act, Bool.false_eq_true, ↓reduceIte]
    change (diagonal (dgF j l s))ᵀ *ᵥ Pi.single x 1 = _
    rw [diagonal_transpose, diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul,
      mul_one]
  | true =>
    simp only [act, ↓reduceIte]
    change (diagonal fun y => (dgF j l s y)⁻¹) *ᵥ Pi.single x 1 = _
    rw [diagonal_mulVec_single, mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]

end Diag

/-! ## The eligible twists -/

section Twist

variable {K : Type} [Field K] [CharP K 2] {n : ℕ} {d₁ d₂ d₃ : Bool} {ψ₁ ψ₂ ψ₃ : K →+* K}

/-- **The twist relation, abstractly**: if `G'` is obtained from `G` by scalings `μ_k` of the
standard basis vectors and a pairing coefficient `G(e_a, e_j, e_j)` is nonzero, then the scalings
of the paired positions multiply to the same value at `j` and at `k`. -/
theorem twist_abs {G G' : (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hG : LinForm d₁ d₂ d₃ G) (hG' : LinForm d₁ d₂ d₃ G') (hn : 3 ≤ n) (μ₁ μ₂ μ₃ : Fin n → K)
    (hsc : ∀ x y z, G' (ee x) (ee y) (ee z) = μ₁ x * (μ₂ y * (μ₃ z * G (ee x) (ee y) (ee z))))
    {a j k : Fin n} (haj : a ≠ j) (hak : a ≠ k) (hμ : μ₁ a ≠ 0)
    (h0 : G (ee a) (ee j) (ee j) ≠ 0) : μ₂ j * μ₃ j = μ₂ k * μ₃ k := by
  have c : G (ee a) (ee j) (ee j) = G (ee a) (ee k) (ee k) := by
    have := lf_const hG.rot.rot hn (Ne.symm haj) (Ne.symm hak)
    simpa only [frot] using this
  have c' : G' (ee a) (ee j) (ee j) = G' (ee a) (ee k) (ee k) := by
    have := lf_const hG'.rot.rot hn (Ne.symm haj) (Ne.symm hak)
    simpa only [frot] using this
  rw [hsc, hsc, ← c] at c'
  have hne : μ₁ a * G (ee a) (ee j) (ee j) ≠ 0 := mul_ne_zero hμ h0
  apply mul_right_cancel₀ hne
  linear_combination c'

/-- **The eligible twists** (`tensor:binary-insertion-support`): if the scalings by the diagonal
elements `diag(…, s, …, s⁻¹, …)` act on `G` through the twists `ψ_k` and a pairing coefficient
`G(e_a, e_b, e_b)` (`a ≠ b`) is nonzero, then the paired positions have different types and the
same twist. -/
theorem twist_pair {G : (Fin n → K) → (Fin n → K) → (Fin n → K) → K}
    (hG : LinForm d₁ d₂ d₃ G) (hG' : ∀ (j l : Fin n) (s : K), j ≠ l → s ≠ 0 →
      ∃ G' : (Fin n → K) → (Fin n → K) → (Fin n → K) → K, LinForm d₁ d₂ d₃ G' ∧
        ∀ x y z, G' (ee x) (ee y) (ee z) =
          ψ₁ (if d₁ then (dgF j l s x)⁻¹ else dgF j l s x) *
            (ψ₂ (if d₂ then (dgF j l s y)⁻¹ else dgF j l s y) *
              (ψ₃ (if d₃ then (dgF j l s z)⁻¹ else dgF j l s z) * G (ee x) (ee y) (ee z))))
    (hn : 6 ≤ n) {a b : Fin n} (hab : a ≠ b) (h0 : G (ee a) (ee b) (ee b) ≠ 0) :
    d₂ ≠ d₃ ∧ ∀ s : K, ψ₂ s = ψ₃ s := by
  have hn3 : 3 ≤ n := by omega
  have h23 : d₂ ≠ d₃ := by
    intro h
    apply h0
    have := lf_rep hG.rot.rot hn3 h (Ne.symm hab)
    simpa only [frot] using this
  refine ⟨h23, fun s => ?_⟩
  by_cases hs : s = 0
  · simp [hs]
  obtain ⟨j, l, k, hja, -, -, hla, -, -, hlj, hka, -, -, hkj, hkl⟩ := exists_spare hn a a a
  obtain ⟨G', hG'F, hsc⟩ := hG' j l s (Ne.symm hlj) hs
  have hc : G (ee a) (ee j) (ee j) ≠ 0 := by
    have := lf_const hG.rot.rot hn3 (Ne.symm hab) hja
    simp only [frot] at this
    rwa [← this]
  have key := twist_abs hG hG'F hn3 _ _ _ hsc (Ne.symm hja) (Ne.symm hka)
    (by rw [dgF_of_ne s (Ne.symm hja) (Ne.symm hla)]; simp) hc
  rw [dgF_of_ne s hkj hkl, dgF_left s (Ne.symm hlj)] at key
  have hne : ∀ (ψ : K →+* K), ψ s ≠ 0 := fun ψ => (map_ne_zero ψ).2 hs
  cases d₂ <;> cases d₃
  · exact absurd rfl h23
  · simp only [Bool.false_eq_true, ↓reduceIte, inv_one, map_one, mul_one, map_inv₀] at key
    exact (mul_inv_eq_one₀ (hne ψ₃)).1 key
  · simp only [Bool.false_eq_true, ↓reduceIte, inv_one, map_one, mul_one, map_inv₀] at key
    exact ((inv_mul_eq_one₀ (hne ψ₂)).1 key)
  · exact absurd rfl h23

end Twist

/-! ## Invariance of the evaluation tensor -/

section Inv

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

omit [Fintype K] in
theorem coord_basisFun {n : ℕ} (r : ℕ) (a : Fin n) :
    (Pi.basisFun K (Fin n)).coord a = linL r (ee a) := by
  refine LinearMap.ext fun x => ?_
  rw [linL_ee, Module.Basis.coord_apply, Pi.basisFun_repr]

omit [Fintype K] in
theorem ev3_basisFun {n : ℕ} (r₁ r₂ r₃ : ℕ)
    (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) (a b c : Fin n) :
    ev3 ((Pi.basisFun K (Fin n)).coord a) ((Pi.basisFun K (Fin n)).coord b)
        ((Pi.basisFun K (Fin n)).coord c) u = linF r₁ r₂ r₃ u (ee a) (ee b) (ee c) := by
  unfold linF
  rw [← coord_basisFun r₁ a, ← coord_basisFun r₂ b, ← coord_basisFun r₃ c]

/-- The Kronecker symbol. -/
def kd {n : ℕ} (b c : Fin n) : K := if b = c then 1 else 0

omit [Fintype K] in
theorem ev2_linL_pairT {n : ℕ} (rA rB : ℕ)
    (hφ : ∀ s : K, iterateFrobenius K 2 rA s = iterateFrobenius K 2 rB s) (y z : Fin n → K) :
    ev2 (linL rA y) (linL rB z) (pairT (Pi.basisFun K (Fin n)) (Pi.basisFun K (Fin n)) kd) =
      iterateFrobenius K 2 rA (y ⬝ᵥ z) := by
  rw [ev2_pairT]
  simp only [Pi.basisFun_apply, kd, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [dotProduct, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [linL_apply, linL_apply, single_one_dotProduct, single_one_dotProduct, frobV, frobV,
    map_mul]
  simp only [hφ]

omit [Fintype K] [CharP K 2] in
theorem act_dot_act {n : ℕ} {dA dB : Bool} (h : dA ≠ dB) (g : GL (Fin n) K) (y z : Fin n → K) :
    act dA g y ⬝ᵥ act dB g z = y ⬝ᵥ z := by
  have e1 : ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ * (g : Matrix (Fin n) (Fin n) K)ᵀ
      = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  have e2 : (g : Matrix (Fin n) (Fin n) K) * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
      = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  cases dA <;> cases dB
  · exact absurd rfl h
  · simp only [act, Bool.false_eq_true, ↓reduceIte]
    rw [dot_mulVec_eq, Matrix.transpose_transpose, Matrix.mulVec_mulVec, e2, Matrix.one_mulVec]
  · simp only [act, Bool.false_eq_true, ↓reduceIte]
    rw [dot_mulVec_eq, Matrix.mulVec_mulVec, e1, Matrix.one_mulVec]
  · exact absurd rfl h

/-- **Invariance of the evaluation tensor** between a natural and a dual position with the same
Frobenius twist on `K`. -/
theorem pairT_lin_mem (i : Fin t) (rA : ℕ) (dA : Bool) (rB : ℕ) (dB : Bool) (hd : dA ≠ dB)
    (hφ : ∀ s : K, iterateFrobenius K 2 rA s = iterateFrobenius K 2 rB s) (x : KProd K ns Fm) :
    ((sRep (Fm := Fm) 2 (i, rA, dA)).tprod (sRep (Fm := Fm) 2 (i, rB, dB))) x
        (pairT (Pi.basisFun K (Fin (ns i))) (Pi.basisFun K (Fin (ns i))) kd) =
      pairT (Pi.basisFun K (Fin (ns i))) (Pi.basisFun K (Fin (ns i))) kd := by
  rw [← sub_eq_zero]
  apply sep_coord2 (Pi.basisFun K (Fin (ns i))) (Pi.basisFun K (Fin (ns i)))
  intro b c
  rw [map_sub, sub_eq_zero, Representation.tprod_apply, ev2_map, coord_basisFun rA,
    coord_basisFun rB]
  simp only [sRep, basicRep_apply_eq, linL_comp]
  rw [ev2_linL_pairT rA rB hφ, ev2_linL_pairT rA rB hφ, act_dot_act hd]

end Inv

/-! ## The special linear case -/

section SL

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- **The coordinate argument for one special linear factor** (`tensor:binary-insertion-support`): if every
admissible triple kills the invariant subspace `P`, then `P ≤ J(T)`. -/
theorem same_linear_coord (hF : KProd.InRange Fm 36 12) (i : Fin t) (r₁ : ℕ) (d₁ : Bool)
    (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (hL : Fm i = .linear)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hP : ∀ g, ∀ x ∈ P, cubeRep (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) g x ∈ P)
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) := by
  intro u hu
  have hn : 6 ≤ ns i := by have := (hF i).2.1; omega
  have hn3 : 3 ≤ ns i := by omega
  set ρ₁ := sRep (Fm := Fm) 2 (i, r₁, d₁)
  set ρ₂ := sRep (Fm := Fm) 2 (i, r₂, d₂)
  set ρ₃ := sRep (Fm := Fm) 2 (i, r₃, d₃)
  set β := Pi.basisFun K (Fin (ns i))
  have hLF : ∀ v ∈ P, LinForm d₁ d₂ d₃ (linF r₁ r₂ r₃ v) := fun v hv =>
    lin_van i hL hn r₁ d₁ r₂ d₂ r₃ d₃ P hW hv
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, z₁, z₂, z₃, hℓ⟩ := lin_coord (hLF u hu) hn3
  -- the diagonal elements
  have hsub : ∀ g : GL (Fin (ns i)) K, Matrix.GeneralLinearGroup.det g = 1 →
      g ∈ (Fm i).derived := fun g hg => by
    rw [hL]; exact (MonoidHom.mem_ker).2 hg
  have hscale : ∀ (j l : Fin (ns i)) (s : K), j ≠ l → s ≠ 0 →
      ∃ G' : (Fin (ns i) → K) → (Fin (ns i) → K) → (Fin (ns i) → K) → K,
        LinForm d₁ d₂ d₃ G' ∧ ∀ x y z, G' (ee x) (ee y) (ee z) =
          iterateFrobenius K 2 r₁ (if d₁ then (dgF j l s x)⁻¹ else dgF j l s x) *
            (iterateFrobenius K 2 r₂ (if d₂ then (dgF j l s y)⁻¹ else dgF j l s y) *
              (iterateFrobenius K 2 r₃ (if d₃ then (dgF j l s z)⁻¹ else dgF j l s z) *
                linF r₁ r₂ r₃ u (ee x) (ee y) (ee z))) := by
    intro j l s _ hs
    set g : KProd K ns Fm := Pi.mulSingle i ⟨dgGL j l hs, hsub _ (det_dgGL hs)⟩
    refine ⟨linF r₁ r₂ r₃ (cubeRep ρ₁ ρ₂ ρ₃ g u), hLF _ (hP g u hu), fun x y z => ?_⟩
    rw [linF_cube]
    simp only [g, Pi.mulSingle_eq_same]
    rw [act_dg, act_dg, act_dg, linF_smul]
  -- the eligible twists
  have hrot : ∀ (G : (Fin (ns i) → K) → (Fin (ns i) → K) → (Fin (ns i) → K) → K)
      (ψ₁ ψ₂ ψ₃ : K →+* K) (e₁ e₂ e₃ : Bool) (j l : Fin (ns i)) (s : K),
      (∃ G' : (Fin (ns i) → K) → (Fin (ns i) → K) → (Fin (ns i) → K) → K,
        LinForm e₁ e₂ e₃ G' ∧ ∀ x y z, G' (ee x) (ee y) (ee z) =
          ψ₁ (if e₁ then (dgF j l s x)⁻¹ else dgF j l s x) *
            (ψ₂ (if e₂ then (dgF j l s y)⁻¹ else dgF j l s y) *
              (ψ₃ (if e₃ then (dgF j l s z)⁻¹ else dgF j l s z) * G (ee x) (ee y) (ee z)))) →
      ∃ G' : (Fin (ns i) → K) → (Fin (ns i) → K) → (Fin (ns i) → K) → K,
        LinForm e₃ e₁ e₂ G' ∧ ∀ x y z, G' (ee x) (ee y) (ee z) =
          ψ₃ (if e₃ then (dgF j l s x)⁻¹ else dgF j l s x) *
            (ψ₁ (if e₁ then (dgF j l s y)⁻¹ else dgF j l s y) *
              (ψ₂ (if e₂ then (dgF j l s z)⁻¹ else dgF j l s z) *
                frot G (ee x) (ee y) (ee z))) := by
    rintro G ψ₁ ψ₂ ψ₃ e₁ e₂ e₃ j l s ⟨G', hG', h⟩
    refine ⟨frot G', hG'.rot, fun x y z => ?_⟩
    simp only [frot]
    rw [h]
    ring
  have tw₁ : ∀ a, ℓ₁ a ≠ 0 → d₂ ≠ d₃ ∧ ∀ s : K,
      iterateFrobenius K 2 r₂ s = iterateFrobenius K 2 r₃ s := by
    intro a ha
    obtain ⟨b, hba, -⟩ := hyp_third_plane hn3 a a
    refine twist_pair (hLF u hu) hscale hn (Ne.symm hba) ?_
    rw [hℓ]; simpa [hba, Ne.symm hba] using ha
  have tw₂ : ∀ b, ℓ₂ b ≠ 0 → d₁ ≠ d₃ ∧ ∀ s : K,
      iterateFrobenius K 2 r₁ s = iterateFrobenius K 2 r₃ s := by
    intro b hb
    obtain ⟨a, hab, -⟩ := hyp_third_plane hn3 b b
    have h := twist_pair (hLF u hu).rot.rot (fun j l s hjl hs => hrot _ _ _ _ _ _ _ j l s
      (hrot _ _ _ _ _ _ _ j l s (hscale j l s hjl hs))) hn (Ne.symm hab) (by
        simp only [frot]; rw [hℓ]; simpa [hab, Ne.symm hab] using hb)
    exact ⟨fun h' => h.1 h'.symm, fun s => (h.2 s).symm⟩
  have tw₃ : ∀ c, ℓ₃ c ≠ 0 → d₁ ≠ d₂ ∧ ∀ s : K,
      iterateFrobenius K 2 r₁ s = iterateFrobenius K 2 r₂ s := by
    intro c hc
    obtain ⟨a, hac, -⟩ := hyp_third_plane hn3 c c
    exact twist_pair (hLF u hu).rot (fun j l s hjl hs => hrot _ _ _ _ _ _ _ j l s
      (hscale j l s hjl hs)) hn (Ne.symm hac) (by
        simp only [frot]; rw [hℓ]; simpa [hac, Ne.symm hac] using hc)
  -- assembly
  have hu_eq : u =
      (∑ a, ℓ₁ a • β a) ⊗ₜ pairT β β kd + kappa₂ (pairT β β kd ⊗ₜ (∑ b, ℓ₂ b • β b)) +
        kappa₃ (pairT β β kd ⊗ₜ (∑ c, ℓ₃ c • β c)) := by
    rw [← sub_eq_zero]
    apply sep_coord3 β β β
    intro a b c
    rw [map_sub, sub_eq_zero, map_add, map_add, ev3_tmul_ev2, ev3_kappa₂, ev3_kappa₃, coord_sum,
      coord_sum, coord_sum, ev2_coord_pairT, ev2_coord_pairT, ev2_coord_pairT,
      ev3_basisFun r₁ r₂ r₃,
      hℓ]
    simp only [kd]
    ring
  rw [hu_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · by_cases h : ∃ a, ℓ₁ a ≠ 0
    · obtain ⟨a, ha⟩ := h
      obtain ⟨hd, hφ⟩ := tw₁ a ha
      have hmem : pairT β β kd ∈ pB₁ ρ₂ ρ₃ :=
        (Representation.mem_invariants _ _).2 fun x => pairT_lin_mem i r₂ d₂ r₃ d₃ hd hφ x
      refine ⟨((∑ a, ℓ₁ a • β a) ⊗ₜ ⟨_, hmem⟩, 0, 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.lTensor_tmul,
        Submodule.subtype_apply, LinearMap.map_zero, add_zero]
    · push Not at h
      have h0 : (∑ a, ℓ₁ a • β a) = 0 := by simp [h]
      rw [h0, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
  · by_cases h : ∃ b, ℓ₂ b ≠ 0
    · obtain ⟨b, hb⟩ := h
      obtain ⟨hd, hφ⟩ := tw₂ b hb
      have hmem : pairT β β kd ∈ pB₂ ρ₁ ρ₃ :=
        (Representation.mem_invariants _ _).2 fun x => pairT_lin_mem i r₁ d₁ r₃ d₃ hd hφ x
      refine ⟨(0, ⟨_, hmem⟩ ⊗ₜ (∑ b, ℓ₂ b • β b), 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add, add_zero]
    · push Not at h
      have h0 : (∑ b, ℓ₂ b • β b) = 0 := by simp [h]
      rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero]
      exact Submodule.zero_mem _
  · by_cases h : ∃ c, ℓ₃ c ≠ 0
    · obtain ⟨c, hc⟩ := h
      obtain ⟨hd, hφ⟩ := tw₃ c hc
      have hmem : pairT β β kd ∈ pB₃ ρ₁ ρ₂ :=
        (Representation.mem_invariants _ _).2 fun x => pairT_lin_mem i r₁ d₁ r₂ d₂ hd hφ x
      refine ⟨(0, 0, ⟨_, hmem⟩ ⊗ₜ (∑ c, ℓ₃ c • β c)), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add]
    · push Not at h
      have h0 : (∑ c, ℓ₃ c • β c) = 0 := by simp [h]
      rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero]
      exact Submodule.zero_mem _

end SL

end GroupIso.W4PrA
