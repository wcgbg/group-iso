import GroupIso.Classical.W4SqR.SpLevi
import GroupIso.Classical.P6bC2Sq.SpEnv

/-!
# The defining-field enveloping algebra of `Sp(J)` on the tensor square

Helper (wave 4, key `SqR`) for `GroupIso.Classical.sp_square_commutant_le_of_cited` (`family:general-linear-symplectic-unitary-tensor-squares`). `sp_commutant_le` is that statement with `LeviSquareDisjoint K m 0 ⊤` unfolded.

Proof (the paper's): let `𝓔` be the `F`-span of the scalar extensions of
`Span_K{g ⊗ g : g ∈ Sp(J)}`, an algebra. In a symplectic basis `V = E ⊕ E^*` the three tensor-grade
projectors `Π₂, Π₀, Π₋₂` lie in the finite span (`sp_levi_proj_mem`), so for a symmetric `B` over
`K`, with `N = Q_a B P_b` and `u(B) = 1 + N ∈ Sp(J)`, the operators `L_B = Π₂ ρ(u) Π₀ + Π₀ ρ(u) Π₋₂`
(`X ↦ N X + X Nᵀ`) and `Q_B = Π₂ ρ(u) Π₋₂` (`X ↦ N X Nᵀ`) lie there too (`radical_parts`). Over `F`,
`ρ(1 + t N) = 1 + t L_B + t² Q_B ∈ 𝓔` for every `t ∈ F`; since symmetric matrices over `F` are sums
of `t B` and `u(S + S') = u(S) u(S')`, `𝓔` contains `ρ(u(S))` for every symmetric `S` over `F`, and
likewise for the opposite radical (swap `E` and `E^*`). These radicals generate `Sp(J_F)`
(`P6bC2Sq.radGen_eq_top`), so `𝓔 ⊇ Span_F ρ(Sp(J_F))`, which is the commutant of `x` and `y` over
`F` by Schur–Weyl duality (`hDDH`; in characteristic 2 the transpose is `1 + x` and the Brauer
contraction is `y`). An element of `End_C(T)` therefore has its scalar extension in `𝓔`, and lies in
the finite span by descent (`mem_of_bcE_mem_span`).

All proved.
-/

namespace GroupIso.W4SqR

open GroupIso.Classical Matrix

section Env

theorem biMap_add_left {K : Type*} [Field K] {a b c d : ℕ} (P P' : Matrix (Fin a) (Fin b) K)
    (R : Matrix (Fin c) (Fin d) K) : biMap (P + P') R = biMap P R + biMap P' R :=
  LinearMap.ext fun X => by simp [Matrix.add_mul]

theorem biMap_add_right {K : Type*} [Field K] {a b c d : ℕ} (P : Matrix (Fin a) (Fin b) K)
    (R R' : Matrix (Fin c) (Fin d) K) : biMap P (R + R') = biMap P R + biMap P R' :=
  LinearMap.ext fun X => by simp [Matrix.mul_add]

variable {k G W : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]

theorem envAlg_mul_mem (ρ : Representation k G W) {a b : Module.End k W} (ha : a ∈ envAlg ρ)
    (hb : b ∈ envAlg ρ) : a * b ∈ envAlg ρ := by
  unfold envAlg at ha hb ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g', rfl⟩ := hy
      exact Submodule.subset_span ⟨g * g', map_mul ρ g g'⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem one_mem_envAlg (ρ : Representation k G W) : (1 : Module.End k W) ∈ envAlg ρ :=
  Submodule.subset_span ⟨1, map_one ρ⟩

end Env

section Radical

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}
  {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K}

omit [Fintype K] in
theorem mat_add_self {a b : ℕ} (M : Matrix (Fin a) (Fin b) K) : M + M = 0 := by
  ext i j; simp [CharTwo.add_self_eq_zero]

/-- `1 + Q_a B P_b ∈ Sp(J)` for a symmetric `B` (it is its own inverse). -/
noncomputable def uRad (X : SpCoords J m) (B : Matrix (Fin m) (Fin m) K) (hB : Bᵀ = B) :
    spG J :=
  ⟨⟨1 + X.Qa * B * X.Pb, 1 + X.Qa * B * X.Pb, by
      have h0 : X.Qa * B * X.Pb * (X.Qa * B * X.Pb) = 0 := by
        rw [show X.Qa * B * X.Pb * (X.Qa * B * X.Pb) = X.Qa * B * (X.Pb * X.Qa) * B * X.Pb by
          simp only [Matrix.mul_assoc], X.hba]; simp
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h0, add_zero]
      rw [add_assoc, mat_add_self, add_zero], by
      have h0 : X.Qa * B * X.Pb * (X.Qa * B * X.Pb) = 0 := by
        rw [show X.Qa * B * X.Pb * (X.Qa * B * X.Pb) = X.Qa * B * (X.Pb * X.Qa) * B * X.Pb by
          simp only [Matrix.mul_assoc], X.hba]; simp
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, h0, add_zero]
      rw [add_assoc, mat_add_self, add_zero]⟩, by
    rw [P6Sym.mem_spG_iff]
    show (1 + X.Qa * B * X.Pb)ᵀ * J * (1 + X.Qa * B * X.Pb) = J
    have hJN : J * (X.Qa * B * X.Pb) = X.Pbᵀ * B * X.Pb := by
      have h : (X.Paᵀ * X.Pb + X.Pbᵀ * X.Pa) * (X.Qa * B * X.Pb) = X.Pbᵀ * B * X.Pb := by
        simp only [Matrix.add_mul, Matrix.mul_assoc, ← Matrix.mul_assoc X.Pb X.Qa,
          ← Matrix.mul_assoc X.Pa X.Qa, X.ha, X.hba, Matrix.zero_mul, Matrix.mul_zero,
          Matrix.one_mul, zero_add]
      rwa [← X.hJ] at h
    have hNJ : (X.Qa * B * X.Pb)ᵀ * J = X.Pbᵀ * B * X.Pb := by
      have h : (X.Qa * B * X.Pb)ᵀ * (X.Paᵀ * X.Pb + X.Pbᵀ * X.Pa) = X.Pbᵀ * B * X.Pb := by
        simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc X.Qaᵀ X.Paᵀ, ← Matrix.transpose_mul, X.ha,
          ← Matrix.mul_assoc X.Qaᵀ X.Pbᵀ, ← Matrix.transpose_mul, X.hba]
        simp [hB]
      rwa [← X.hJ] at h
    have hNJN : (X.Qa * B * X.Pb)ᵀ * J * (X.Qa * B * X.Pb) = 0 := by
      rw [Matrix.mul_assoc, hJN]
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc X.Qaᵀ X.Pbᵀ, ← Matrix.transpose_mul, X.hba]; simp
    calc (1 + X.Qa * B * X.Pb)ᵀ * J * (1 + X.Qa * B * X.Pb) =
        J + J * (X.Qa * B * X.Pb) + ((X.Qa * B * X.Pb)ᵀ * J +
          (X.Qa * B * X.Pb)ᵀ * J * (X.Qa * B * X.Pb)) := by
          simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add,
            Matrix.one_mul, Matrix.mul_one]
          abel
      _ = J := by rw [hNJN, hJN, hNJ, add_zero, add_assoc, mat_add_self, add_zero]⟩

omit [Fintype K] in
/-- **The radical parts**: for a symmetric `B` over `K` and `N = Q_a B P_b`, the operators
`X ↦ N X + X Nᵀ` and `X ↦ N X Nᵀ` lie in the finite span, given the Levi projectors there. -/
theorem radical_parts (X : SpCoords J m) (B : Matrix (Fin m) (Fin m) K) (hB : Bᵀ = B)
    (hP : biMap (X.Qa * X.Pa) (X.Qa * X.Pa) ∈ envAlg (sqRep (spG J)) ∧
      biMap (X.Qa * X.Pa) (X.Qb * X.Pb) + biMap (X.Qb * X.Pb) (X.Qa * X.Pa) ∈
        envAlg (sqRep (spG J)) ∧
      biMap (X.Qb * X.Pb) (X.Qb * X.Pb) ∈ envAlg (sqRep (spG J))) :
    biMap (X.Qa * B * X.Pb) 1 + biMap 1 (X.Qa * B * X.Pb) ∈ envAlg (sqRep (spG J)) ∧
      biMap (X.Qa * B * X.Pb) (X.Qa * B * X.Pb) ∈ envAlg (sqRep (spG J)) := by
  obtain ⟨h2, h0, hm2⟩ := hP
  set N := X.Qa * B * X.Pb with hN
  set A := X.Qa * X.Pa
  set Bp := X.Qb * X.Pb
  have hu : biMap (1 + N) (1 + N) ∈ envAlg (sqRep (spG J)) :=
    Submodule.subset_span ⟨uRad X B hB, LinearMap.ext fun Y => rfl⟩
  have hAN : A * N = N := by
    simp only [A, hN, ← Matrix.mul_assoc]; rw [Matrix.mul_assoc X.Qa X.Pa X.Qa, X.ha,
      Matrix.mul_one]
  have hNA : N * A = 0 := by
    simp only [A, hN, Matrix.mul_assoc]; rw [← Matrix.mul_assoc X.Pb X.Qa, X.hba]; simp
  have hBN : Bp * N = 0 := by
    simp only [Bp, hN, Matrix.mul_assoc]; rw [← Matrix.mul_assoc X.Pb X.Qa, X.hba]; simp
  have hNB : N * Bp = N := by
    simp only [Bp, hN, Matrix.mul_assoc]; rw [← Matrix.mul_assoc X.Pb X.Qb, X.hb, Matrix.one_mul]
  have hAB1 : A + Bp = 1 := X.hsum
  have hAA : A * A = A := by
    simp only [A, Matrix.mul_assoc]; rw [← Matrix.mul_assoc X.Pa X.Qa, X.ha, Matrix.one_mul]
  have hBB : Bp * Bp = Bp := by
    simp only [Bp, Matrix.mul_assoc]; rw [← Matrix.mul_assoc X.Pb X.Qb, X.hb, Matrix.one_mul]
  have hABz : A * Bp = 0 := by
    simp only [A, Bp, Matrix.mul_assoc]; rw [← Matrix.mul_assoc X.Pa X.Qb, X.hab]; simp
  have hBAz : Bp * A = 0 := by
    simp only [A, Bp, Matrix.mul_assoc]; rw [← Matrix.mul_assoc X.Pb X.Qa, X.hba]; simp
  have hA1 : A * (1 + N) = A + N := by rw [Matrix.mul_add, Matrix.mul_one, hAN]
  have hB1 : Bp * (1 + N) = Bp := by rw [Matrix.mul_add, Matrix.mul_one, hBN, add_zero]
  refine ⟨?_, ?_⟩
  · have hA1A : A * (1 + N) * A = A := by rw [hA1, Matrix.add_mul, hAA, hNA, add_zero]
    have hA1B : A * (1 + N) * Bp = N := by rw [hA1, Matrix.add_mul, hABz, hNB, zero_add]
    have hB1B : Bp * (1 + N) * Bp = Bp := by rw [hB1, hBB]
    have e : biMap N 1 + biMap 1 N = biMap A A * biMap (1 + N) (1 + N) *
        (biMap A Bp + biMap Bp A) + (biMap A Bp + biMap Bp A) * biMap (1 + N) (1 + N) *
          biMap Bp Bp := by
      simp only [Module.End.mul_eq_comp, LinearMap.comp_add, LinearMap.add_comp, biMap_mul]
      rw [hA1A, hA1B, hB1B, ← hAB1, biMap_add_left, biMap_add_right]
      abel
    rw [e]
    exact Submodule.add_mem _ (envAlg_mul_mem _ (envAlg_mul_mem _ h2 hu) h0)
      (envAlg_mul_mem _ (envAlg_mul_mem _ h0 hu) hm2)
  · have e : biMap N N = biMap A A * biMap (1 + N) (1 + N) * biMap Bp Bp := by
      refine LinearMap.ext fun Y => ?_
      simp only [mul_apply_eq_comp, biMap_apply]
      rw [show A * ((1 + N) * (Bp * Y * Bpᵀ) * (1 + N)ᵀ) * Aᵀ =
          (A * (1 + N) * Bp) * Y * (A * (1 + N) * Bp)ᵀ by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc], hA1, Matrix.add_mul, hABz, zero_add,
        hNB]
    rw [e]
    exact envAlg_mul_mem _ (envAlg_mul_mem _ h2 hu) hm2

end Radical

section Ext

theorem sum_sum_diag_upper {R : Type*} [AddCommMonoid R] {n : ℕ} (f : Fin n → Fin n → R) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  have key : ∀ i j, f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
      (if j < i then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.ne, not_lt.2 h.le]
    · simp
    · simp [h, h.ne', not_lt.2 h.le]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [add_assoc]
  congr 1
  rw [Finset.sum_comm (f := fun i j => if j < i then f i j else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split <;> simp

variable {K : Type} [Field K] [CharP K 2] {F : Type} [Field F] [Algebra K F] {m : ℕ}
  {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K}

variable (F) in
/-- The `F`-span `𝓔` of the scalar extensions of `Span_K{g ⊗ g : g ∈ Sp(J)}`. -/
noncomputable def spEnvF (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) :
    Submodule F (Module.End F (Matrix (Fin (2 * m)) (Fin (2 * m)) F)) :=
  Submodule.span F (bcE (F := F) '' (envAlg (sqRep (spG J)) :
    Set (Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))))

omit [CharP K 2] in
theorem bcE_mem_spEnvF {T : Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K)}
    (hT : T ∈ envAlg (sqRep (spG J))) : bcE (F := F) T ∈ spEnvF F J :=
  Submodule.subset_span ⟨T, hT, rfl⟩

omit [CharP K 2] in
theorem one_mem_spEnvF : (1 : Module.End F (Matrix (Fin (2 * m)) (Fin (2 * m)) F)) ∈ spEnvF F J := by
  rw [← bcE_one (K := K)]; exact bcE_mem_spEnvF (one_mem_envAlg _)

omit [CharP K 2] in
theorem spEnvF_mul_mem {a b : Module.End F (Matrix (Fin (2 * m)) (Fin (2 * m)) F)}
    (ha : a ∈ spEnvF F J) (hb : b ∈ spEnvF F J) : a * b ∈ spEnvF F J := by
  unfold spEnvF at ha hb ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨T, hT, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨T', hT', rfl⟩ := hy
      rw [← bcE_mul]
      exact Submodule.subset_span ⟨T * T', envAlg_mul_mem _ hT hT', rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem biMap_one_one {a : ℕ} :
    biMap (1 : Matrix (Fin a) (Fin a) F) (1 : Matrix (Fin a) (Fin a) F) = 1 :=
  LinearMap.ext fun X => by simp

theorem biMap_mul' {a : ℕ} (P R P' R' : Matrix (Fin a) (Fin a) F) :
    biMap (P * P') (R * R') = biMap P R * biMap P' R' := by
  rw [Module.End.mul_eq_comp, biMap_mul]

/-- **The upper radical over `F`** (`family:sp-square`): `ρ(1 + Q_a S P_b) ∈ 𝓔` for every
symmetric `S` over `F`. -/
theorem rad_mem (X : SpCoords J m)
    (hP : biMap (X.Qa * X.Pa) (X.Qa * X.Pa) ∈ envAlg (sqRep (spG J)) ∧
      biMap (X.Qa * X.Pa) (X.Qb * X.Pb) + biMap (X.Qb * X.Pb) (X.Qa * X.Pa) ∈
        envAlg (sqRep (spG J)) ∧
      biMap (X.Qb * X.Pb) (X.Qb * X.Pb) ∈ envAlg (sqRep (spG J)))
    (S : Matrix (Fin m) (Fin m) F) (hS : Sᵀ = S) :
    biMap (1 + X.Qa.map (algebraMap K F) * S * X.Pb.map (algebraMap K F))
      (1 + X.Qa.map (algebraMap K F) * S * X.Pb.map (algebraMap K F)) ∈ spEnvF F J := by
  set f := algebraMap K F
  set Qa' := X.Qa.map f
  set Pb' := X.Pb.map f
  have hPQ : Pb' * Qa' = 0 := by rw [← Matrix.map_mul, X.hba, Matrix.map_zero _ (map_zero f)]
  let Sg : AddSubmonoid (Matrix (Fin m) (Fin m) F) :=
    { carrier := {T | biMap (1 + Qa' * T * Pb') (1 + Qa' * T * Pb') ∈ spEnvF F J}
      zero_mem' := by
        show biMap (1 + Qa' * 0 * Pb') (1 + Qa' * 0 * Pb') ∈ spEnvF F J
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, biMap_one_one]
        exact one_mem_spEnvF
      add_mem' := by
        intro T T' hT hT'
        show biMap (1 + Qa' * (T + T') * Pb') (1 + Qa' * (T + T') * Pb') ∈ spEnvF F J
        have hz : Qa' * T * Pb' * (Qa' * T' * Pb') = 0 := by
          rw [show Qa' * T * Pb' * (Qa' * T' * Pb') = Qa' * T * (Pb' * Qa') * T' * Pb' by
            simp only [Matrix.mul_assoc], hPQ]
          simp
        have e : 1 + Qa' * (T + T') * Pb' = (1 + Qa' * T * Pb') * (1 + Qa' * T' * Pb') := by
          rw [show (1 + Qa' * T * Pb') * (1 + Qa' * T' * Pb') = 1 + Qa' * T * Pb' + Qa' * T' * Pb' +
            Qa' * T * Pb' * (Qa' * T' * Pb') by noncomm_ring, hz, add_zero, Matrix.mul_add,
            Matrix.add_mul, add_assoc]
        rw [e, biMap_mul']
        exact spEnvF_mul_mem hT hT' }
  -- the generators `t B`, `B` symmetric over `K`
  have hgen : ∀ (B : Matrix (Fin m) (Fin m) K), Bᵀ = B → ∀ t : F, t • B.map f ∈ Sg := by
    intro B hB t
    obtain ⟨hL, hQ⟩ := radical_parts X B hB hP
    show biMap (1 + Qa' * (t • B.map f) * Pb') (1 + Qa' * (t • B.map f) * Pb') ∈ spEnvF F J
    set Nf := (X.Qa * B * X.Pb).map f
    have hN : Qa' * (t • B.map f) * Pb' = t • Nf := by
      rw [Matrix.mul_smul, Matrix.smul_mul]
      simp only [Nf, Qa', Pb', Matrix.map_mul]
    have e : biMap (1 + t • Nf) (1 + t • Nf) =
        bcE (K := K) (F := F) 1 + t • bcE (biMap (X.Qa * B * X.Pb) 1 + biMap 1 (X.Qa * B * X.Pb)) +
          (t * t) • bcE (biMap (X.Qa * B * X.Pb) (X.Qa * B * X.Pb)) := by
      rw [bcE_one, bcE_add, bcE_biMap, bcE_biMap, bcE_biMap, Matrix.map_one _ (map_zero f)
        (map_one f)]
      refine LinearMap.ext fun Y => ?_
      simp only [biMap_apply, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
        Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
        smul_add, smul_smul]
      abel
    rw [hN, e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (bcE_mem_spEnvF (one_mem_envAlg _))
      (Submodule.smul_mem _ _ (bcE_mem_spEnvF hL))) (Submodule.smul_mem _ _ (bcE_mem_spEnvF hQ))
  -- decomposition of a symmetric matrix
  have hSs : ∀ a b, S b a = S a b := fun a b => by
    have := congrFun (congrFun hS a) b; simpa [Matrix.transpose_apply] using this
  show S ∈ Sg
  rw [Matrix.matrix_eq_sum_single S, sum_sum_diag_upper]
  refine Sg.add_mem (Sg.sum_mem fun i _ => ?_) (Sg.sum_mem fun i _ => Sg.sum_mem fun j _ => ?_)
  · rw [show Matrix.single i i (S i i) = S i i • (Matrix.single i i (1 : K)).map f by
      rw [Matrix.map_single, map_one, Matrix.smul_single, smul_eq_mul, mul_one]]
    exact hgen _ (Matrix.transpose_single _ _ _) _
  · split_ifs with h
    · rw [hSs i j, show Matrix.single i j (S i j) + Matrix.single j i (S i j) =
          S i j • (Matrix.single i j (1 : K) + Matrix.single j i 1).map f by
        rw [Matrix.map_add _ (map_add f), Matrix.map_single, Matrix.map_single, map_one,
          smul_add, Matrix.smul_single, Matrix.smul_single, smul_eq_mul, mul_one]]
      exact hgen _ (by rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single,
        add_comm]) _
    · exact Sg.zero_mem

end Ext

section Gen

variable {K : Type} [Field K] [CharP K 2] {F : Type} [Field F] [Algebra K F] {m : ℕ}
  {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K}

/-- **Generation** (`family:sp-square`: "These radicals generate the algebraic symplectic group"):
`𝓔` contains `ρ(g)` for every `g ∈ Sp(J_F)`, since `Sp(J_F)` is generated by the two opposite Siegel
radicals of the scalar-extended symplectic basis (`P6bC2Sq.radGen_eq_top`). -/
theorem gen_mem (X : SpCoords J m)
    (hP : biMap (X.Qa * X.Pa) (X.Qa * X.Pa) ∈ envAlg (sqRep (spG J)) ∧
      biMap (X.Qa * X.Pa) (X.Qb * X.Pb) + biMap (X.Qb * X.Pb) (X.Qa * X.Pa) ∈
        envAlg (sqRep (spG J)) ∧
      biMap (X.Qb * X.Pb) (X.Qb * X.Pb) ∈ envAlg (sqRep (spG J)))
    (hP' : biMap (X.Qb * X.Pb) (X.Qb * X.Pb) ∈ envAlg (sqRep (spG J)) ∧
      biMap (X.Qb * X.Pb) (X.Qa * X.Pa) + biMap (X.Qa * X.Pa) (X.Qb * X.Pb) ∈
        envAlg (sqRep (spG J)) ∧
      biMap (X.Qa * X.Pa) (X.Qa * X.Pa) ∈ envAlg (sqRep (spG J)))
    (g : spG (J.map (algebraMap K F))) :
    biMap ((g : GL (Fin (2 * m)) F) : Matrix (Fin (2 * m)) (Fin (2 * m)) F)
      ((g : GL (Fin (2 * m)) F) : Matrix (Fin (2 * m)) (Fin (2 * m)) F) ∈ spEnvF F J := by
  have : CharP F 2 := charP_of_injective_algebraMap (algebraMap K F).injective 2
  revert g
  set f := algebraMap K F
  set Qa' := X.Qa.map f
  set Pa' := X.Pa.map f
  set Qb' := X.Qb.map f
  set Pb' := X.Pb.map f
  have hm : ∀ {a b c : ℕ} (M : Matrix (Fin a) (Fin b) K) (N : Matrix (Fin b) (Fin c) K),
      M.map f * N.map f = (M * N).map f := fun M N => (Matrix.map_mul).symm
  have h1 : ∀ {a : ℕ}, (1 : Matrix (Fin a) (Fin a) K).map f = 1 :=
    Matrix.map_one _ (map_zero f) (map_one f)
  have h0 : ∀ {a b : ℕ}, (0 : Matrix (Fin a) (Fin b) K).map f = 0 := Matrix.map_zero _ (map_zero f)
  have ha' : Pa' * Qa' = 1 := by rw [hm, X.ha, h1]
  have hb' : Pb' * Qb' = 1 := by rw [hm, X.hb, h1]
  have hab' : Pa' * Qb' = 0 := by rw [hm, X.hab, h0]
  have hba' : Pb' * Qa' = 0 := by rw [hm, X.hba, h0]
  have hsum' : Qa' * Pa' + Qb' * Pb' = 1 := by
    rw [hm, hm, ← Matrix.map_add _ (map_add f), X.hsum, h1]
  have hJF : J.map f = Pa'ᵀ * Pb' + Pb'ᵀ * Pa' := by
    have := congrArg (fun M => M.map f) X.hJ
    simp only [Matrix.map_add _ (map_add f), ← hm, Matrix.transpose_map] at this
    exact this
  set Q : Matrix (Fin (2 * m)) (Fin m ⊕ Fin m) F := Matrix.fromCols Qa' Qb'
  set Q' : Matrix (Fin m ⊕ Fin m) (Fin (2 * m)) F := Matrix.fromRows Pa' Pb'
  have hQQ' : Q * Q' = 1 := by rw [Matrix.fromCols_mul_fromRows, hsum']
  have hQ'Q : Q' * Q = 1 := by
    rw [Matrix.fromRows_mul_fromCols, ha', hab', hba', hb', Matrix.fromBlocks_one]
  have hblk : ∀ {Y Z : Matrix (Fin (2 * m)) (Fin m) F},
      Yᵀ * J.map f * Z = (Pa' * Y)ᵀ * (Pb' * Z) + (Pb' * Y)ᵀ * (Pa' * Z) := by
    intro Y Z
    rw [hJF]
    simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hQJ : Qᵀ * J.map f * Q = P6Sym.J0 m := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul, Matrix.fromRows_mul_fromCols, hblk, hblk,
      hblk, hblk, ha', hab', hba', hb']
    have hneg : (-1 : Matrix (Fin m) (Fin m) F) = 1 := by
      rw [neg_eq_iff_add_eq_zero]; exact mat_add_self (K := F) 1
    simp only [P6Sym.J0, Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_one,
      Matrix.mul_zero, add_zero, zero_add, hneg]
  set spE := P6Sym.spEquiv (J.map f) Q Q' hQQ' hQ'Q hQJ
  set P : P6Sym.sp0 (K := F) m → Prop := fun h =>
    biMap (Q * ((h : GL (P6Sym.Ix m) F) : Matrix (P6Sym.Ix m) (P6Sym.Ix m) F) * Q')
      (Q * ((h : GL (P6Sym.Ix m) F) : Matrix (P6Sym.Ix m) (P6Sym.Ix m) F) * Q') ∈ spEnvF F J
  have hU : ∀ x, P (P6Sym.uHom m x) := by
    intro x
    show biMap (Q * P6Sym.uMat m (x.toAdd : Matrix (Fin m) (Fin m) F) * Q')
      (Q * P6Sym.uMat m (x.toAdd : Matrix (Fin m) (Fin m) F) * Q') ∈ spEnvF F J
    have e : Q * P6Sym.uMat m (x.toAdd : Matrix (Fin m) (Fin m) F) * Q' =
        1 + Qa' * (x.toAdd : Matrix (Fin m) (Fin m) F) * Pb' := by
      rw [P6Sym.uMat, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, ← hsum']
      simp only [Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.add_mul]
      abel
    rw [e]
    exact rad_mem X hP _ x.toAdd.2
  have hL : ∀ x, P (P6bC2Sq.uLHom m x) := by
    intro x
    show biMap (Q * P6bC2Sq.uLMat m (x.toAdd : Matrix (Fin m) (Fin m) F) * Q')
      (Q * P6bC2Sq.uLMat m (x.toAdd : Matrix (Fin m) (Fin m) F) * Q') ∈ spEnvF F J
    have e : Q * P6bC2Sq.uLMat m (x.toAdd : Matrix (Fin m) (Fin m) F) * Q' =
        1 + Qb' * (x.toAdd : Matrix (Fin m) (Fin m) F) * Pa' := by
      rw [P6bC2Sq.uLMat, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows, ← hsum']
      simp only [Matrix.mul_one, Matrix.mul_zero, zero_add, Matrix.add_mul]
      abel
    rw [e]
    exact rad_mem X.swap hP' _ x.toAdd.2
  have hall : ∀ h ∈ P6bC2Sq.radGen (K := F) m, P h := by
    intro h hh
    induction hh using Subgroup.closure_induction'' with
    | mem x hx =>
      rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · exact hU y
      · exact hL y
    | inv_mem x hx =>
      rcases hx with ⟨y, rfl⟩ | ⟨y, rfl⟩
      · rw [← map_inv]; exact hU _
      · rw [← map_inv]; exact hL _
    | one =>
      show biMap (Q * 1 * Q') (Q * 1 * Q') ∈ spEnvF F J
      rw [Matrix.mul_one, hQQ', biMap_one_one]
      exact one_mem_spEnvF
    | mul x y _ _ hx hy =>
      show biMap (Q * (((x * y : P6Sym.sp0 (K := F) m) : GL (P6Sym.Ix m) F) :
          Matrix (P6Sym.Ix m) (P6Sym.Ix m) F) * Q')
        (Q * (((x * y : P6Sym.sp0 (K := F) m) : GL (P6Sym.Ix m) F) :
          Matrix (P6Sym.Ix m) (P6Sym.Ix m) F) * Q') ∈ spEnvF F J
      have e : Q * (((x * y : P6Sym.sp0 (K := F) m) : GL (P6Sym.Ix m) F) :
          Matrix (P6Sym.Ix m) (P6Sym.Ix m) F) * Q' =
          (Q * ((x : GL (P6Sym.Ix m) F) : Matrix (P6Sym.Ix m) (P6Sym.Ix m) F) * Q') *
            (Q * ((y : GL (P6Sym.Ix m) F) : Matrix (P6Sym.Ix m) (P6Sym.Ix m) F) * Q') := by
        rw [Subgroup.coe_mul, Units.val_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Q' Q, hQ'Q, Matrix.one_mul]
      rw [e, biMap_mul']
      exact spEnvF_mul_mem hx hy
  intro g
  have hg : ((g : GL (Fin (2 * m)) F) : Matrix (Fin (2 * m)) (Fin (2 * m)) F) =
      Q * (((spE g : P6Sym.sp0 (K := F) m) : GL (P6Sym.Ix m) F) : Matrix (P6Sym.Ix m) (P6Sym.Ix m) F) *
        Q' := by
    have := congrArg (fun x : spG (J.map f) =>
      ((x : GL (Fin (2 * m)) F) : Matrix (Fin (2 * m)) (Fin (2 * m)) F)) (spE.symm_apply_apply g)
    rw [← this]
    rfl
  rw [hg]
  exact hall _ (by rw [P6bC2Sq.radGen_eq_top]; trivial)

end Gen

section Final

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {F : Type} [Field F] [Algebra K F]

omit [Fintype K] in
/-- In characteristic 2, `y` is the Brauer contraction `X ↦ tr(Jᵀ X) J⁻¹`. -/
theorem yOp_eq_brauer {m : ℕ} {J : Matrix (Fin (2 * m)) (Fin (2 * m)) K}
    (hJ : (ClForm.symplectic J).Valid) : yOp J = Cited.brauerContraction J := by
  refine LinearMap.ext fun Y => ?_
  rw [P6bC2Sq.yOp_apply, P6bC2Sq.ell_sqX_trace J (P6bC2Sq.J_symm hJ) hJ.2.1]
  show (Yᵀ * J).trace • omegaMat J = (Jᵀ * Y).trace • J⁻¹
  rw [omegaMat, ← Matrix.trace_transpose (Yᵀ * J), Matrix.transpose_mul, Matrix.transpose_transpose]

omit [Fintype K] [CharP K 2] in
theorem bcE_brauer {n : ℕ} {J : Matrix (Fin n) (Fin n) K} (hJ : IsUnit J.det) :
    bcE (F := F) (Cited.brauerContraction J) =
      Cited.brauerContraction (J.map (algebraMap K F)) := by
  have hinv : (J.map (algebraMap K F))⁻¹ = J⁻¹.map (algebraMap K F) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ hJ,
      Matrix.map_one _ (map_zero _) (map_one _)]
  refine endF_ext' fun i j => ?_
  rw [bcE_single]
  show ((Jᵀ * Matrix.single i j 1).trace • J⁻¹).map (algebraMap K F) =
    ((J.map (algebraMap K F))ᵀ * Matrix.single i j 1).trace • (J.map (algebraMap K F))⁻¹
  rw [hinv, show (Matrix.single i j (1 : F)) = (Matrix.single i j (1 : K)).map (algebraMap K F) by
    rw [Matrix.map_single, map_one], ← Matrix.transpose_map, ← Matrix.map_mul,
    ← AddMonoidHom.map_trace (algebraMap K F)]
  ext k l
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

/-- **`sp_square_commutant_le_of_cited`, unfolded** (`family:general-linear-symplectic-unitary-tensor-squares`). -/
theorem sp_commutant_le [IsAlgClosed F] (m : ℕ) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid)
    (hL : CompDisjoint (matRep (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (matRep ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          (⊤ : Subgroup (GL (Fin m) K)).subtype) ⊤
        (Cited.matPairRep ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)
          ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤ ∧
      CompDisjoint (Cited.matPairRep (⊤ : Subgroup (GL (Fin m) K)).subtype
          ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤
        (Cited.matPairRep ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)
          ((twistDualHom 2 m 0 true).comp (⊤ : Subgroup (GL (Fin m) K)).subtype)) ⊤)
    (hDDH : ∀ a : Module.End F (Matrix (Fin (2 * m)) (Fin (2 * m)) F),
      a ∈ envAlg (Cited.matPairRep (spG (J.map (algebraMap K F))).subtype
        (spG (J.map (algebraMap K F))).subtype) ↔
        a * Cited.transposeEnd = Cited.transposeEnd * a ∧
          a * Cited.brauerContraction (J.map (algebraMap K F)) =
            Cited.brauerContraction (J.map (algebraMap K F)) * a) :
    commutant ({sqX, yOp J} : Set (Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K))) ≤
      envAlg (sqRep (spG J)) := by
  intro a ha
  obtain ⟨X⟩ := exists_spCoords (m := m) hJ
  have hP := sp_levi_proj_mem X hL
  have hP' := sp_levi_proj_mem X.swap hL
  refine mem_of_bcE_mem_span (F := F) _ a ?_
  have hx : sqX = (1 : Module.End K (Matrix (Fin (2 * m)) (Fin (2 * m)) K)) + Cited.transposeEnd :=
    LinearMap.ext fun Y => rfl
  have hτ : a * Cited.transposeEnd = Cited.transposeEnd * a := by
    have := ha sqX (Or.inl rfl)
    rw [hx, mul_add, add_mul, mul_one, one_mul] at this
    exact add_left_cancel this
  have hy : a * yOp J = yOp J * a := ha (yOp J) (Or.inr rfl)
  rw [yOp_eq_brauer hJ] at hy
  have h1 : bcE (F := F) a ∈ envAlg (Cited.matPairRep (spG (J.map (algebraMap K F))).subtype
      (spG (J.map (algebraMap K F))).subtype) := by
    rw [hDDH]
    constructor
    · rw [← bcE_transpose (K := K), ← bcE_mul, hτ, bcE_mul]
    · rw [← bcE_brauer hJ.2.2, ← bcE_mul, hy, bcE_mul]
  have h2 : envAlg (Cited.matPairRep (spG (J.map (algebraMap K F))).subtype
      (spG (J.map (algebraMap K F))).subtype) ≤ spEnvF F J := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨g, rfl⟩
    have := gen_mem (F := F) X hP (by
      obtain ⟨p1, p2, p3⟩ := hP'
      exact ⟨p1, p2, p3⟩) g
    exact this
  exact h2 h1

end Final

end GroupIso.W4SqR
