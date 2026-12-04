import GroupIso.Classical.W6CubH1.OnsBlocks

/-!
# Lifting equivariant maps from rectangular radical parameters (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.omega_cubic_h1_stab_nonsplit` (`tensor:omega-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. The radical of the nonsplit orthogonal parabolic has the center `Λ²A`
(parametrized by `X ↦ X + Xᵀ`, `X ∈ Mat_m(K)`) and the quotient `Hom_K(Z, A)` (`X ∈ Mat_{m×2}(K)`);
a group `L` acts on `Mat_{m×k}(K)` by `X ↦ μ(g) X κ(g)ᵀ`. "A first nonzero weight is an
`L`-equivariant map `W_a → Q_d` ... The groups `Hom_L(W_a, J_d)` and `Ext^1_L(W_a, J_d)` vanish
... Hence it lifts uniquely to `T_d`" (`tensor:omega-cubic-cohomology`), and the center is killed "by the same
precomposition" (`tensor:omega-cubic-cohomology`, as in split type, `tensor:omega-cubic-cohomology`).

* `encR`, `coordR`, `coordMapR`: the encoding `Σ_{i,j} e_i ⊗ e_j ⊗ φ(E_{ij})` of a map from
  rectangular matrices and its coordinates;
* `lin_rect_lift`: a `K`-linear map `h : Mat_{m×k}(K) → W`, equivariant modulo `J` for
  `X ↦ μ(g)^{[a]} X (κ(g)^{[b]})ᵀ` and with values in the image of an equivariant projection `π`,
  agrees modulo `J` with the coordinates of a fixed tensor of `D ⊗ π(W)`,
  `D = A^{[a]*} ⊗ B^{[b]*}`, if `H^1(L, D ⊗ J) = 0` (`family:quotient-cocycles` (1));
* `add_rect_lift`: the same for additive maps, through their `2^a`-semilinear components
  (`P6Sym.exists_semilinear_decomp`, `family:parabolic-hom`); `add_rect_van`: they vanish modulo `J`
  if moreover `(D ⊗ W)^L = 0`.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

section Enc

variable {K : Type} [Field K] {m k : ℕ} {W : Type} [AddCommGroup W] [Module K W]

/-- The encoding `Σ_{i,j} e_i ⊗ e_j ⊗ φ(E_{ij})` of a map from `m × k` matrices. -/
noncomputable def encR (φ : Matrix (Fin m) (Fin k) K → W) :
    ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W :=
  ∑ i, ∑ j, ((ev i : Fin m → K) ⊗ₜ[K] (ev j : Fin k → K)) ⊗ₜ[K] φ (Matrix.single i j 1)

theorem sum_single_mulR (M : Matrix (Fin m) (Fin m) K) (N : Matrix (Fin k) (Fin k) K)
    (p : Fin m) (q : Fin k) :
    ∑ i, ∑ j, (M p i * N q j) • (Matrix.single i j (1 : K) : Matrix (Fin m) (Fin k) K) =
      Mᵀ * (Matrix.single p q (1 : K) : Matrix (Fin m) (Fin k) K) * N := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply]
  simp [ite_and, Finset.sum_ite_eq, Finset.sum_ite_eq', mul_comm]

/-- Change of basis in the encoding. -/
theorem map_encR (M : Matrix (Fin m) (Fin m) K) (N : Matrix (Fin k) (Fin k) K)
    (φ : Matrix (Fin m) (Fin k) K →ₗ[K] W) :
    TensorProduct.map (TensorProduct.map (Matrix.toLin' M) (Matrix.toLin' N)) LinearMap.id
        (encR (W := W) φ) = encR (fun X => φ (Mᵀ * X * N)) := by
  set F : Fin m → Fin k → Fin m → Fin k → ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W :=
    fun i j p q => (M p i * N q j) • (((ev p : Fin m → K) ⊗ₜ[K] (ev q : Fin k → K)) ⊗ₜ[K]
      φ (Matrix.single i j 1)) with hF
  have lhs : TensorProduct.map (TensorProduct.map (Matrix.toLin' M) (Matrix.toLin' N))
      LinearMap.id (encR (W := W) φ) = ∑ i, ∑ j, ∑ q, ∑ p, F i j p q := by
    simp only [encR, map_sum, TensorProduct.map_tmul, Matrix.toLin'_apply, LinearMap.id_apply,
      mulVec_ev, TensorProduct.sum_tmul, TensorProduct.tmul_sum, hF]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', smul_smul, mul_comm (N q j)]
  have rhs : encR (fun X => φ (Mᵀ * X * N)) = ∑ p, ∑ q, ∑ i, ∑ j, F i j p q := by
    simp only [encR, ← sum_single_mulR, map_sum, map_smul, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul, hF]
  rw [lhs, rhs]
  calc ∑ i, ∑ j, ∑ q, ∑ p, F i j p q = ∑ i, ∑ j, ∑ p, ∑ q, F i j p q := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact Finset.sum_comm
    _ = ∑ i, ∑ p, ∑ q, ∑ j, F i j p q := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ p, ∑ i, ∑ q, ∑ j, F i j p q := Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ i, ∑ j, F i j p q := by
        refine Finset.sum_congr rfl fun p _ => ?_
        exact Finset.sum_comm

theorem lTensor_encR {W' : Type} [AddCommGroup W'] [Module K W'] (f : W →ₗ[K] W')
    (φ : Matrix (Fin m) (Fin k) K → W) :
    LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin k → K)) f (encR φ) = encR (fun X => f (φ X)) := by
  simp [encR, map_sum]

theorem encR_sub (φ ψ : Matrix (Fin m) (Fin k) K → W) :
    encR φ - encR ψ = encR (fun X => φ X - ψ X) := by
  simp only [encR, TensorProduct.tmul_sub, Finset.sum_sub_distrib]

/-- `D ⊗ J` inside `D ⊗ W`, `D = K^m ⊗ K^k`. -/
noncomputable def tJR (m k : ℕ) (J : Submodule K W) :
    Submodule K (((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W) :=
  LinearMap.range (LinearMap.lTensor ((Fin m → K) ⊗[K] (Fin k → K)) J.subtype)

theorem encR_mem (J : Submodule K W) (φ : Matrix (Fin m) (Fin k) K → W) (hφ : ∀ X, φ X ∈ J) :
    encR φ ∈ tJR m k J := by
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
  exact ⟨((ev i : Fin m → K) ⊗ₜ[K] (ev j : Fin k → K)) ⊗ₜ[K] ⟨_, hφ _⟩, rfl⟩

theorem lTensor_mem_tJR (J : Submodule K W) (f : W →ₗ[K] W) (hf : ∀ x ∈ J, f x ∈ J)
    {z : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W} (hz : z ∈ tJR m k J) :
    LinearMap.lTensor _ f z ∈ tJR m k J := by
  obtain ⟨y, rfl⟩ := hz
  refine ⟨LinearMap.lTensor _ (f.restrict hf) y, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
    ← LinearMap.lTensor_comp]
  rfl

/-- The coordinate `(p, q)` of the first two tensor factors. -/
noncomputable def coordR (p : Fin m) (q : Fin k) :
    ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W →ₗ[K] W :=
  (TensorProduct.lid K W).toLinearMap ∘ₗ LinearMap.rTensor W
    (TensorProduct.lift ((LinearMap.mul K K).compl₁₂ (LinearMap.proj p) (LinearMap.proj q)))

theorem coordR_tmul (p : Fin m) (q : Fin k) (u : Fin m → K) (v : Fin k → K) (w : W) :
    coordR p q ((u ⊗ₜ[K] v) ⊗ₜ[K] w) = (u p * v q) • w := by
  simp [coordR]

theorem coordR_encR (p : Fin m) (q : Fin k) (φ : Matrix (Fin m) (Fin k) K → W) :
    coordR p q (encR φ) = φ (Matrix.single p q 1) := by
  simp only [encR, map_sum, coordR_tmul, ev, Pi.single_apply]
  simp [Finset.sum_ite_eq]

theorem coordR_mem (J : Submodule K W) (p : Fin m) (q : Fin k)
    {z : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W} (hz : z ∈ tJR m k J) : coordR p q z ∈ J := by
  obtain ⟨y, rfl⟩ := hz
  induction y using TensorProduct.inductionOn with
  | tmul d j =>
    induction d using TensorProduct.inductionOn with
    | tmul u v => simpa [coordR_tmul] using J.smul_mem _ j.2
    | add d₁ d₂ h₁ h₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add]
      exact J.add_mem h₁ h₂
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, map_add]
    exact J.add_mem h₁ h₂

/-- The linear map `X ↦ Σ_{p,q} X_{pq} · coordR p q y`. -/
noncomputable def coordMapR (y : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W) :
    Matrix (Fin m) (Fin k) K →ₗ[K] W where
  toFun X := ∑ p, ∑ q, X p q • coordR p q y
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem coordMapR_apply (y : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W)
    (X : Matrix (Fin m) (Fin k) K) : coordMapR y X = ∑ p, ∑ q, X p q • coordR p q y := rfl

theorem coordMapR_single (y : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W) (p : Fin m) (q : Fin k) :
    coordMapR y (Matrix.single p q 1) = coordR p q y := by
  rw [coordMapR_apply]
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]

/-- A linear map from matrices with values in `J` on the matrix units takes values in `J`. -/
theorem lin_mem_of_single (J : Submodule K W) (h : Matrix (Fin m) (Fin k) K →ₗ[K] W)
    (hE : ∀ p q, h (Matrix.single p q 1) ∈ J) (X : Matrix (Fin m) (Fin k) K) : h X ∈ J := by
  rw [Matrix.matrix_eq_sum_single X, map_sum]
  refine J.sum_mem fun i _ => ?_
  rw [map_sum]
  refine J.sum_mem fun j _ => ?_
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul]
  exact J.smul_mem _ (hE i j)

theorem coordMapR_zero (X : Matrix (Fin m) (Fin k) K) :
    coordMapR (0 : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W) X = 0 := by
  simp [coordMapR_apply]

end Enc

section Lift

variable {K : Type} [Field K] [CharP K 2] {m k : ℕ} {L : Type} [Group L] {W : Type}
  [AddCommGroup W] [Module K W]

/-- The action of the dual parameters on an encoding. -/
theorem tp_dual_encR (ρ : Representation K L W) (μ : L →* GL (Fin m) K) (κ : L →* GL (Fin k) K)
    (a b : ℕ) (g : L) (φ : Matrix (Fin m) (Fin k) K →ₗ[K] W) :
    tp (tp (basic 2 μ (a, true)) (basic 2 κ (b, true))) ρ g (encR φ) =
      encR (fun X => ρ g (φ ((((twistHom 2 m a (μ g))⁻¹ : GL (Fin m) K) :
        Matrix (Fin m) (Fin m) K) * X * (((twistHom 2 k b (κ g))⁻¹ : GL (Fin k) K) :
          Matrix (Fin k) (Fin k) K)ᵀ))) := by
  set P : Matrix (Fin m) (Fin m) K := (((twistHom 2 m a (μ g))⁻¹ : GL (Fin m) K) :
    Matrix (Fin m) (Fin m) K)
  set R : Matrix (Fin k) (Fin k) K := (((twistHom 2 k b (κ g))⁻¹ : GL (Fin k) K) :
    Matrix (Fin k) (Fin k) K)
  have hσ : tp (tp (basic 2 μ (a, true)) (basic 2 κ (b, true))) ρ g (encR φ) =
      LinearMap.lTensor _ (ρ g) (TensorProduct.map (TensorProduct.map
        (Matrix.toLin' Pᵀ) (Matrix.toLin' Rᵀ)) LinearMap.id (encR φ)) := by
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_map]
    simp only [tp_apply, LinearMap.comp_id]
    congr 2
  rw [hσ, map_encR, lTensor_encR]
  simp only [Matrix.transpose_transpose]

/-- **Lifting a linear map modulo `J`** (`tensor:omega-cubic-cohomology`): see the module docstring. -/
theorem lin_rect_lift (ρ : Representation K L W) (J : Submodule K W)
    (π : W →ₗ[K] W) (hπρ : ∀ g w, π (ρ g w) = ρ g (π w)) (hπJ : ∀ x ∈ J, π x ∈ J)
    (hππ : ∀ w, π (π w) = π w) (μ : L →* GL (Fin m) K) (κ : L →* GL (Fin k) K) (a b : ℕ)
    (h1 : H1QuotZero (tp (tp (basic 2 μ (a, true)) (basic 2 κ (b, true))) ρ)
      (tJR m k J).toAddSubgroup ⊥)
    (h : Matrix (Fin m) (Fin k) K →ₗ[K] W) (hπh : ∀ X, π (h X) = h X)
    (heq : ∀ g X, h (tw a (μ g) * X * (tw b (κ g))ᵀ) - ρ g (h X) ∈ J) :
    ∃ y, (∀ g, tp (tp (basic 2 μ (a, true)) (basic 2 κ (b, true))) ρ g y = y) ∧
      LinearMap.lTensor _ π y = y ∧ ∀ X, h X - coordMapR y X ∈ J := by
  set σ := tp (tp (basic 2 μ (a, true)) (basic 2 κ (b, true))) ρ
  set x := encR (W := W) h
  have hfix : ∀ g, σ g x - x ∈ (tJR m k J).toAddSubgroup := by
    intro g
    set P : Matrix (Fin m) (Fin m) K := (((twistHom 2 m a (μ g))⁻¹ : GL (Fin m) K) :
      Matrix (Fin m) (Fin m) K)
    set R : Matrix (Fin k) (Fin k) K := (((twistHom 2 k b (κ g))⁻¹ : GL (Fin k) K) :
      Matrix (Fin k) (Fin k) K)
    have hP : tw a (μ g) * P = 1 := by
      rw [tw, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hR : tw b (κ g) * R = 1 := by
      rw [tw, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Submodule.mem_toAddSubgroup, tp_dual_encR, encR_sub]
    refine encR_mem J _ fun X => ?_
    have := heq g (P * X * Rᵀ)
    rw [show tw a (μ g) * (P * X * Rᵀ) * (tw b (κ g))ᵀ = X by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.one_mul, Matrix.mul_assoc,
        ← Matrix.transpose_mul, hR, Matrix.transpose_one, Matrix.mul_one]] at this
    have := J.neg_mem this
    rwa [neg_sub] at this
  have hinj : H1MapInj σ (tJR m k J).toAddSubgroup ⊤ := by
    intro c hcJ hc _
    obtain ⟨b, hbJ, hb⟩ := h1 c hcJ fun g h => by
      rw [hc g h, AddSubgroup.mem_bot]; abel
    exact ⟨b, hbJ, fun g => by simpa [sub_eq_zero] using hb g⟩
  obtain ⟨x', -, hxx', hx'⟩ := (family_quotient_cocycles σ (tJR m k J).toAddSubgroup ⊤ le_top).1
    hinj x (AddSubgroup.mem_top _) hfix
  have hcomm : ∀ g z, σ g (LinearMap.lTensor _ π z) = LinearMap.lTensor _ π (σ g z) := by
    intro g z
    induction z using TensorProduct.inductionOn with
    | tmul u w => simp [σ, tp_apply, hπρ]
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have hπx : LinearMap.lTensor _ π x = x := by
    rw [lTensor_encR]
    exact congrArg encR (funext hπh)
  refine ⟨LinearMap.lTensor _ π x', fun g => by rw [hcomm, hx'], ?_, fun X => ?_⟩
  · rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      show π ∘ₗ π = π from LinearMap.ext hππ]
  · have hd : x - LinearMap.lTensor _ π x' ∈ tJR m k J := by
      rw [← hπx, ← map_sub]
      exact lTensor_mem_tJR J π hπJ hxx'
    refine lin_mem_of_single J (h - coordMapR (LinearMap.lTensor _ π x')) (fun p q => ?_) X
    have := coordR_mem J p q hd
    rwa [map_sub, coordR_encR, ← coordMapR_single] at this

end Lift

section Add

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m k : ℕ} {L : Type} [Group L] {W : Type}
  [AddCommGroup W] [Module K W]

/-- The entrywise twist `X^{[a]}` of a matrix. -/
noncomputable abbrev mtw (a : ℕ) (X : Matrix (Fin m) (Fin k) K) : Matrix (Fin m) (Fin k) K :=
  X.map (iterateFrobenius K 2 a)

theorem mtw_mtw_log (a : ℕ) (ha : a ≤ Nat.log 2 (Fintype.card K)) (X : Matrix (Fin m) (Fin k) K) :
    mtw (Nat.log 2 (Fintype.card K) - a) (mtw a X) = X := by
  ext i j
  simp only [mtw, Matrix.map_apply]
  rw [P6Sym.iterateFrobenius_comp_apply, Nat.add_sub_cancel' ha, P6Sym.iterateFrobenius_log]

/-- **Additive maps from the rectangular radical parameters** (`tensor:omega-cubic-cohomology`): an additive
map `f : Mat_{m×k}(K) → W` (modulo `J`), equivariant modulo `J` for `X ↦ μ(g) X (κ(g)^{[s]})ᵀ`,
with values in the image of an equivariant projection `π`, agrees modulo `J` with
`Σ_a h_a(X^{[a]})`, each `h_a` the coordinate map of a fixed tensor of `D_a ⊗ π(W)`,
`D_a = A^{[a]*} ⊗ B^{[a+s]*}`, provided `H^1(L, D_a ⊗ J) = 0` for every `a`. -/
theorem add_rect_lift (ρ : Representation K L W) (J : Submodule K W)
    (hJ : ∀ g, ∀ x ∈ J, ρ g x ∈ J) (π : W →ₗ[K] W) (hπρ : ∀ g w, π (ρ g w) = ρ g (π w))
    (hπJ : ∀ x ∈ J, π x ∈ J) (hππ : ∀ w, π (π w) = π w) (μ : L →* GL (Fin m) K)
    (κ : L →* GL (Fin k) K) (s : ℕ)
    (h1 : ∀ a, H1QuotZero (tp (tp (basic 2 μ (a, true)) (basic 2 κ (a + s, true))) ρ)
      (tJR m k J).toAddSubgroup ⊥)
    (f : Matrix (Fin m) (Fin k) K → W) (hπf : ∀ X, π (f X) = f X)
    (hadd : ∀ X Y, f (X + Y) - (f X + f Y) ∈ J)
    (heq : ∀ g X, f ((μ g : Matrix (Fin m) (Fin m) K) * X * (tw s (κ g))ᵀ) - ρ g (f X) ∈ J) :
    ∃ y : ℕ → ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W,
      (∀ a g, tp (tp (basic 2 μ (a, true)) (basic 2 κ (a + s, true))) ρ g (y a) = y a) ∧
      (∀ a, LinearMap.lTensor _ π (y a) = y a) ∧
      ∀ X, f X - ∑ a ∈ Finset.range (Nat.log 2 (Fintype.card K)),
        coordMapR (y a) (mtw a X) ∈ J := by
  classical
  set e := Nat.log 2 (Fintype.card K)
  have hJ' : ∀ g, J ≤ J.comap (ρ g) := fun g x hx => hJ g x hx
  set ρQ := ρ.quotient J hJ'
  have hρQ : ∀ g x, ρQ g (J.mkQ x) = J.mkQ (ρ g x) := fun _ _ => rfl
  let F : Matrix (Fin m) (Fin k) K →+ W ⧸ J := AddMonoidHom.mk' (fun X => J.mkQ (f X))
    fun X Y => by
      rw [← map_add, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hadd X Y
  have hF : ∀ X, F X = J.mkQ (f X) := fun _ => rfl
  obtain ⟨ψs, hsum, hsemi, hequiv⟩ := P6Sym.exists_semilinear_decomp (K := K) (p := 2) F
  obtain ⟨sec, hsec⟩ := J.mkQ.exists_rightInverse_of_surjective J.range_mkQ
  have hsec' : ∀ q, J.mkQ (sec q) = q := fun q => LinearMap.congr_fun hsec q
  set πQ : W ⧸ J →ₗ[K] W ⧸ J := J.mapQ J π hπJ
  have hπQ : ∀ w, πQ (J.mkQ w) = J.mkQ (π w) := fun _ => rfl
  have hπQρ : ∀ g q, ρQ g (πQ q) = πQ (ρQ g q) := by
    intro g q
    induction q using Submodule.Quotient.induction_on with
    | H w => rw [← Submodule.mkQ_apply, hπQ, hρQ, hρQ, hπQ, hπρ]
  have key : ∀ a, ∃ y : ((Fin m → K) ⊗[K] (Fin k → K)) ⊗[K] W,
      ((∀ g, tp (tp (basic 2 μ (a, true)) (basic 2 κ (a + s, true))) ρ g y = y) ∧
        LinearMap.lTensor _ π y = y) ∧
        (a < e → ∀ X, π (sec (ψs a X)) - coordMapR y (mtw a X) ∈ J) := by
    intro a
    by_cases ha : a < e
    swap
    · exact ⟨0, ⟨fun g => map_zero _, map_zero _⟩, fun h => absurd h ha⟩
    have hψeq : ∀ g X, ψs a ((μ g : Matrix (Fin m) (Fin m) K) * X * (tw s (κ g))ᵀ) =
        ρQ g (ψs a X) := by
      intro g X
      let T : Matrix (Fin m) (Fin k) K →ₗ[K] Matrix (Fin m) (Fin k) K :=
        { toFun := fun X => (μ g : Matrix (Fin m) (Fin m) K) * X * (tw s (κ g))ᵀ
          map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c X => by simp }
      refine hequiv T (ρQ g) (fun X => ?_) a X
      change F (T X) = ρQ g (F X)
      rw [hF, hF, hρQ, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact heq g X
    let hl : Matrix (Fin m) (Fin k) K →ₗ[K] W ⧸ J :=
      { toFun := fun X => ψs a (mtw (e - a) X)
        map_add' := fun X Y => by rw [mtw, Matrix.map_add _ (map_add _), map_add]
        map_smul' := fun c X => by
          rw [mtw, Matrix.map_smul' _ _ _ (map_mul _), hsemi, RingHom.id_apply]
          congr 1
          rw [iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel ha.le]
          exact P6Sym.pow_pow_log c }
    have hhl : ∀ X, hl X = ψs a (mtw (e - a) X) := fun _ => rfl
    have hleq : ∀ g X, hl (tw a (μ g) * X * (tw (a + s) (κ g))ᵀ) = ρQ g (hl X) := by
      intro g X
      rw [hhl, hhl]
      have e1 : mtw (e - a) (tw a (μ g) * X * (tw (a + s) (κ g))ᵀ) =
          (μ g : Matrix (Fin m) (Fin m) K) * mtw (e - a) X * (tw s (κ g))ᵀ := by
        simp only [mtw, Matrix.map_mul, Matrix.transpose_map, tw_map]
        rw [Nat.add_sub_cancel' ha.le, tw_log_zero,
          show a + s + (e - a) = s + e by omega, tw_log]
      rw [e1, hψeq]
    set h : Matrix (Fin m) (Fin k) K →ₗ[K] W := π ∘ₗ sec ∘ₗ hl
    have hmk : ∀ X, J.mkQ (h X) = πQ (hl X) := fun X => by
      simp only [h, LinearMap.comp_apply, ← hπQ, hsec']
    obtain ⟨y, hyfix, hyπ, hyc⟩ := lin_rect_lift ρ J π hπρ hπJ hππ μ κ a (a + s) (h1 a) h
      (fun X => hππ _) (fun g X => by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hmk, ← hρQ, hmk,
          hleq, hπQρ, sub_self])
    refine ⟨y, ⟨hyfix, hyπ⟩, fun _ X => ?_⟩
    have hc := hyc (mtw a X)
    have e1 : h (mtw a X) = π (sec (ψs a X)) := by
      simp only [h, LinearMap.comp_apply, hhl]
      exact congrArg (fun Z => π (sec (ψs a Z))) (mtw_mtw_log a ha.le X)
    rwa [e1] at hc
  choose y hy using key
  refine ⟨y, fun a g => (hy a).1.1 g, fun a => (hy a).1.2, fun X => ?_⟩
  have h1' : f X - ∑ a ∈ Finset.range e, π (sec (ψs a X)) ∈ J := by
    have hsum' : ∀ v, F v = ∑ s ∈ Finset.range e, ψs s v := hsum
    have hq : ∀ a, J.mkQ (π (sec (ψs a X))) = πQ (ψs a X) := fun a => by rw [← hπQ, hsec']
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
    simp only [hq]
    rw [← map_sum, ← hsum', hF, hπQ, hπf, sub_self]
  have h2 : ∑ a ∈ Finset.range e, (π (sec (ψs a X)) - coordMapR (y a) (mtw a X)) ∈ J :=
    J.sum_mem fun a ha => (hy a).2 (Finset.mem_range.1 ha) X
  have := J.add_mem h1' h2
  rw [Finset.sum_sub_distrib] at this
  convert this using 1
  abel

/-- **Additive maps from the rectangular radical parameters vanish modulo `J`** if moreover
`(D_a ⊗ W)^L = 0` for every `a` (`tensor:omega-cubic-cohomology`, "kill `c(C)` by the same
precomposition"). -/
theorem add_rect_van (ρ : Representation K L W) (J : Submodule K W)
    (hJ : ∀ g, ∀ x ∈ J, ρ g x ∈ J) (μ : L →* GL (Fin m) K) (κ : L →* GL (Fin k) K) (s : ℕ)
    (h0 : ∀ a, H0Zero (tp (tp (basic 2 μ (a, true)) (basic 2 κ (a + s, true))) ρ))
    (h1 : ∀ a, H1QuotZero (tp (tp (basic 2 μ (a, true)) (basic 2 κ (a + s, true))) ρ)
      (tJR m k J).toAddSubgroup ⊥)
    (f : Matrix (Fin m) (Fin k) K → W) (hadd : ∀ X Y, f (X + Y) - (f X + f Y) ∈ J)
    (heq : ∀ g X, f ((μ g : Matrix (Fin m) (Fin m) K) * X * (tw s (κ g))ᵀ) - ρ g (f X) ∈ J) :
    ∀ X, f X ∈ J := by
  obtain ⟨y, hyfix, -, hy⟩ := add_rect_lift ρ J hJ LinearMap.id (fun _ _ => rfl) (fun _ h => h)
    (fun _ => rfl) μ κ s h1 f (fun _ => rfl) hadd heq
  have hy0 : ∀ a, y a = 0 := fun a => by
    have := h0 a (y a) (AddSubgroup.mem_top _) fun g => by
      rw [hyfix, sub_self]; exact AddSubgroup.zero_mem _
    rwa [AddSubgroup.mem_bot] at this
  intro X
  have := hy X
  simp only [hy0, coordMapR_zero, Finset.sum_const_zero, sub_zero] at this
  exact this

end Add

end GroupIso.W6CubH1
