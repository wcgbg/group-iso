import GroupIso.Classical.W4PrA.OrthTriple

/-!
# The orthogonal coordinate argument: assembly

The coordinate argument for one even orthogonal factor (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`: `same_orthogonal_coord`. In a symplectic basis of the polar form (also in the
nonsplit case, `tensor:binary-insertion-support`), the form `triF J … u` (`J` the polar Gram matrix) of `u ∈ P` is
additive and vanishes on plane triples (`orth_triple`), so the zero-one coordinate proof
(`P6bPrCubA.pt_coord`) gives three pairing terms. The eligible twists: for a nonzero pairing
coefficient `ℓ(a)` in a plane `j`, the vector `y = s e_j + f_j` gives
`F(e_a, y, y) = (ψ(s) + ψ'(s)) ℓ(a)` by semilinearity, while `F(e_a, y, y) = 0` because
`(e_a, y, y + w)` and `(e_a, y, w)` are orthogonal triples (`twist_rep`); so the two twists agree
on `K` (this replaces the hyperbolic scalings of `tensor:binary-insertion-support` by the same coefficientwise
comparison). Then the pairing tensors are invariant (`pairT_mem_orth`), and `u` is the sum of
three insertions of invariant pairings (`sep_coord3`).
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA
open scoped TensorProduct

section TwistRep

variable {K : Type} [Field K] [CharP K 2] {V : Type} [AddCommGroup V] [Module K V] {m : ℕ}
  {B : V →ₗ[K] V →ₗ[K] K} {e : Fin m × Bool → V}

omit [CharP K 2] in
/-- Three vectors with a dual triple are linearly independent. -/
theorem li3_of_dual (v w : Fin 3 → V) (h : ∀ j l, B (v j) (w l) = if j = l then 1 else 0) :
    LinearIndependent K v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc l
  have := congrArg (fun x => B x (w l)) hc
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_zero,
    LinearMap.zero_apply] at this
  exact this

/-- **The eligible twists from a repeated argument**: a nonzero pairing coefficient between the
second and third positions forces equal twists there. -/
theorem twist_rep (hgram : ∀ p q, B (e p) (e q) = hypGram p q) {F : V → V → V → K}
    (hF : PTForm B F) (ψ₂ ψ₃ : K →+* K) (hsm₂ : ∀ x y z (s : K), F x (s • y) z = ψ₂ s * F x y z)
    (hsm₃ : ∀ x y z (s : K), F x y (s • z) = ψ₃ s * F x y z)
    (hvan : ∀ x : Fin 3 → V, LinearIndependent K x → B (x 0) (x 1) = 0 → B (x 0) (x 2) = 0 →
      B (x 1) (x 2) = 0 → F (x 0) (x 1) (x 2) = 0)
    {a : Fin m × Bool} {j l : Fin m} (hja : j ≠ a.1) (hla : l ≠ a.1) (hlj : l ≠ j) {c : K}
    (hc : c ≠ 0) (h1 : F (e a) (e (j, false)) (e (j, false)) = 0)
    (h2 : F (e a) (e (j, true)) (e (j, true)) = 0) (h3 : F (e a) (e (j, false)) (e (j, true)) = c)
    (h4 : F (e a) (e (j, true)) (e (j, false)) = c) (s : K) : ψ₂ s = ψ₃ s := by
  have hB := hB_eq hgram
  set y := s • e (j, false) + e (j, true)
  set w := e (l, false)
  -- the expansion by semilinearity
  have E1 : F (e a) y y = (ψ₂ s + ψ₃ s) * c := by
    simp only [y, hF.add₂, hF.add₃, hsm₂, hsm₃, h1, h2, h3, h4]
    ring
  -- the vanishing on orthogonal triples
  have hyy : B y y = 0 := by
    simp only [y, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hB, smul_eq_mul]
    simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, and_self, ite_true,
      Bool.true_eq_false, and_false, ite_false, mul_one, mul_zero, add_zero, zero_add,
      not_true_eq_false]
    exact add_self_K s
  have hay : B (e a) y = 0 := by
    simp [y, hB, Ne.symm hja]
  have haw : B (e a) w = 0 := by simp [w, hB, Ne.symm hla]
  have hyw : B y w = 0 := by simp [y, w, hB, Ne.symm hlj]
  have hd1 : ∀ x : Fin 3 → V, x = ![e a, y, w] → LinearIndependent K x := by
    rintro x rfl
    refine li3_of_dual (B := B) _ ![e (hypPt a), e (j, false), e (l, true)] fun p q => ?_
    fin_cases p <;> fin_cases q <;>
      simp [y, w, hB, hypPt, hja, hla, hlj, Ne.symm hja, Ne.symm hla, Ne.symm hlj]
  have hd2 : ∀ x : Fin 3 → V, x = ![e a, y, y + w] → LinearIndependent K x := by
    rintro x rfl
    refine li3_of_dual (B := B) _ ![e (hypPt a), e (j, false) + e (l, true), e (l, true)]
      fun p q => ?_
    fin_cases p <;> fin_cases q <;>
      simp [y, w, hB, hypPt, hja, hla, hlj, Ne.symm hja, Ne.symm hla, Ne.symm hlj, add_self_K]
  have v1 := hvan ![e a, y, w] (hd1 _ rfl) hay haw hyw
  have v2 := hvan ![e a, y, y + w] (hd2 _ rfl) hay (by simp [hay, haw]) (by simp [hyy, hyw])
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at v1 v2
  rw [hF.add₃, v1, add_zero] at v2
  rw [v2] at E1
  have h0 : ψ₂ s + ψ₃ s = 0 := (mul_eq_zero.1 E1.symm).resolve_right hc
  exact eq_of_add_eq_zero' h0

end TwistRep

section Orth

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- **Invariance of the pairing tensors** for the eligible twists, for an orthogonal factor:
`Ω(Q) ≤ Sp(J)` for the polar Gram matrix `J`. -/
theorem pairT_mem_orth (i : Fin t) (Q : QuadraticForm K (Fin (ns i) → K))
    (hQ : Fm i = .orthogonal Q) (hJu : IsUnit (polarMat Q).det) {m : ℕ} (hm2 : 2 * m = ns i)
    (bs : Module.Basis (Fin m × Bool) K (Fin (ns i) → K))
    (hgram : ∀ p q, bJ (polarMat Q) (bs p) (bs q) = hypGram p q) (rA : ℕ) (dA : Bool) (rB : ℕ)
    (dB : Bool) (hφ : ∀ s : K, iterateFrobenius K 2 rA s = iterateFrobenius K 2 rB s)
    (x : KProd K ns Fm) :
    ((sRep (Fm := Fm) 2 (i, rA, dA)).tprod (sRep (Fm := Fm) 2 (i, rB, dB))) x
        (pairT (slotBasis (polarMat Q) hJu hm2 rA dA bs) (slotBasis (polarMat Q) hJu hm2 rB dB bs)
          hypGram) =
      pairT (slotBasis (polarMat Q) hJu hm2 rA dA bs) (slotBasis (polarMat Q) hJu hm2 rB dB bs)
        hypGram := by
  set J := polarMat Q
  set βA := slotBasis J hJu hm2 rA dA bs
  set βB := slotBasis J hJu hm2 rB dB bs
  have hx : (x i : GL (Fin (ns i)) K) ∈ spG J := by
    have hsub : ∀ g : GL (Fin (ns i)) K, g ∈ (Fm i).derived → g ∈ spG J := fun g hg => by
      rw [hQ] at hg; exact omega_le_spG Q hg
    exact hsub _ (x i).2
  have key : ∀ y z : Fin (ns i) → K,
      ev2 (slotL J rA dA y) (slotL J rB dB z) (pairT βA βB hypGram) =
        iterateFrobenius K 2 rA (bJ J y z) := by
    intro y z
    rw [ev2_pairT, bJ_expand J bs hgram y z, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [slotL_basis, slotL_basis, map_mul, map_mul, frob_hypGram, ← hφ]
  rw [← sub_eq_zero]
  apply sep_coord2 βA βB
  intro b c
  rw [map_sub, sub_eq_zero, Representation.tprod_apply, ev2_map]
  simp only [sRep, basicRep_apply_eq, βA, βB, slotBasis_coord, slotL_comp J _ _ hx]
  rw [key, key, bJ_sp ((spG J).inv_mem hx)]

omit [Fintype K] in
theorem triF_smul₂ {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (x y z : Fin n → K) (s : K) :
    triF J r₁ d₁ r₂ d₂ r₃ d₃ u x (s • y) z =
      iterateFrobenius K 2 r₂ s * triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y z := by
  simp only [triF, slotL_smul, ev3_smul_mid]

omit [Fintype K] in
theorem triF_smul₃ {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (x y z : Fin n → K) (s : K) :
    triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y (s • z) =
      iterateFrobenius K 2 r₃ s * triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y z := by
  simp only [triF, slotL_smul, ev3_smul_right]

omit [Fintype K] in
theorem triF_smul₁ {n : ℕ} (J : Matrix (Fin n) (Fin n) K) (r₁ : ℕ) (d₁ : Bool) (r₂ : ℕ)
    (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (u : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))
    (x y z : Fin n → K) (s : K) :
    triF J r₁ d₁ r₂ d₂ r₃ d₃ u (s • x) y z =
      iterateFrobenius K 2 r₁ s * triF J r₁ d₁ r₂ d₂ r₃ d₃ u x y z := by
  simp only [triF, slotL_smul, ev3_smul_left]

/-- **The coordinate argument for one even orthogonal factor** (`tensor:binary-insertion-support`): if every
admissible triple kills the invariant subspace `P`, then `P ≤ J(T)`. -/
theorem same_orthogonal_coord (hF : KProd.InRange Fm 36 12) (i : Fin t) (r₁ : ℕ) (d₁ : Bool)
    (r₂ : ℕ) (d₂ : Bool) (r₃ : ℕ) (d₃ : Bool) (Q : QuadraticForm K (Fin (ns i) → K))
    (hQ : Fm i = .orthogonal Q)
    (hWitt : ∀ (U : Submodule K (Fin (ns i) → K)) (φ : U →ₗ[K] (Fin (ns i) → K)),
      Function.Injective φ → (∀ y : U, Q (φ y) = Q y) →
        ∃ g ∈ oG Q, ∀ y : U, (g : Matrix (Fin (ns i)) (Fin (ns i)) K) *ᵥ (y : Fin (ns i) → K) =
          φ y)
    (P : Submodule K ((Fin (ns i) → K) ⊗[K] ((Fin (ns i) → K) ⊗[K] (Fin (ns i) → K))))
    (hW : TriKilled (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) P) :
    P ≤ pairingSub (sRep (Fm := Fm) 2 (i, r₁, d₁)) (sRep (Fm := Fm) 2 (i, r₂, d₂))
      (sRep (Fm := Fm) 2 (i, r₃, d₃)) := by
  intro u hu
  have hV : (ClForm.orthogonal Q : ClForm K (ns i)).Valid := by
    have h := (hF i).1
    rw [hQ] at h
    exact h
  have hWG : (ClForm.orthogonal Q : ClForm K (ns i)).WittGE 12 := by
    have h := (hF i).2.2
    rw [hQ] at h
    exact h
  set J := polarMat Q
  obtain ⟨hJt, hJd, hJu⟩ := polarMat_valid Q hV
  obtain ⟨m, bs, hm2, hgramM⟩ := exists_hyp_basis J hJt hJd hJu
  have hm : 4 ≤ m := by have := (hF i).2.1; omega
  have hm3 : 3 ≤ m := by omega
  have hgram : ∀ p q, bJ J (bs p) (bs q) = hypGram p q := fun p q => by
    rw [bJ_apply]; exact hgramM p q
  -- vanishing on orthogonal triples
  have hvan : ∀ v ∈ P, ∀ x : Fin 3 → Fin (ns i) → K, LinearIndependent K x →
      bJ J (x 0) (x 1) = 0 → bJ J (x 0) (x 2) = 0 → bJ J (x 1) (x 2) = 0 →
      triF J r₁ d₁ r₂ d₂ r₃ d₃ v (x 0) (x 1) (x 2) = 0 := by
    intro v hv x hli h01 h02 h12
    refine orth_triple i Q hQ hV hWG hWitt r₁ d₁ r₂ d₂ r₃ d₃ P hW x hli (fun j l hjl => ?_) hv
    have hsym : ∀ y z, bJ J y z = bJ J z y := fun y z => by
      rw [bJ_polarMat, bJ_polarMat, QuadraticMap.polar_comm]
    rw [← bJ_polarMat]
    fin_cases j <;> fin_cases l
    all_goals first | exact absurd rfl hjl | assumption | rwa [hsym]
  have hPT : ∀ v ∈ P, PTForm (bJ J) (triF J r₁ d₁ r₂ d₂ r₃ d₃ v) := fun v hv =>
    triF_ptForm J r₁ d₁ r₂ d₂ r₃ d₃ v fun x y z w₁ w₂ w₃ h => by
      have hli : LinearIndependent K ![x, y, z] := by
        obtain ⟨h1, h2, h3, -⟩ := id h
        refine li3_of_dual (B := bJ J) _ ![w₁, w₂, w₃] fun p q => ?_
        by_cases hpq : p = q
        · subst hpq
          simp only [ite_true]
          fin_cases p
          exacts [h1, h2, h3]
        · simp only [hpq, ite_false]
          exact (planeTriple_orth h p q hpq).2.1
      have o := planeTriple_orth h
      have := hvan v hv ![x, y, z] hli (by simpa using (o 0 1 (by decide)).1)
        (by simpa using (o 0 2 (by decide)).1) (by simpa using (o 1 2 (by decide)).1)
      simpa using this
  obtain ⟨ℓ₁, ℓ₂, ℓ₃, hℓ⟩ := pt_coord hm hgram (hPT u hu)
  have hvanR : ∀ x : Fin 3 → Fin (ns i) → K, LinearIndependent K x →
      bJ J (x 0) (x 1) = 0 → bJ J (x 0) (x 2) = 0 → bJ J (x 1) (x 2) = 0 →
      triF J r₁ d₁ r₂ d₂ r₃ d₃ u (x 0) (x 1) (x 2) = 0 := hvan u hu
  have hsym : ∀ y z, bJ J y z = bJ J z y := fun y z => by
    rw [bJ_polarMat, bJ_polarMat, QuadraticMap.polar_comm]
  have hG : ∀ b c : Fin m × Bool, (hypGram b c : K) = hypGram c b := fun b c => by
    rw [← hgram, ← hgram, hsym]
  -- the eligible twists
  have tw₁ : ∀ a, ℓ₁ a ≠ 0 → ∀ s : K, iterateFrobenius K 2 r₂ s = iterateFrobenius K 2 r₃ s := by
    intro a ha s
    obtain ⟨j, hj, -⟩ := hyp_third_plane hm3 a.1 a.1
    obtain ⟨l, hla, hlj⟩ := hyp_third_plane hm3 a.1 j
    refine twist_rep hgram (hPT u hu) _ _ (triF_smul₂ J r₁ d₁ r₂ d₂ r₃ d₃ u)
      (triF_smul₃ J r₁ d₁ r₂ d₂ r₃ d₃ u) hvanR hj hla hlj ha ?_ ?_ ?_ ?_ s <;>
      rw [hℓ] <;> simp [hypGram_two, Ne.symm hj]
  have tw₂ : ∀ b, ℓ₂ b ≠ 0 → ∀ s : K, iterateFrobenius K 2 r₁ s = iterateFrobenius K 2 r₃ s := by
    intro b hb s
    obtain ⟨j, hj, -⟩ := hyp_third_plane hm3 b.1 b.1
    obtain ⟨l, hla, hlj⟩ := hyp_third_plane hm3 b.1 j
    refine (twist_rep hgram (hPT u hu).rot.rot _ _
      (fun x y z s => triF_smul₃ J r₁ d₁ r₂ d₂ r₃ d₃ u z x y s)
      (fun x y z s => triF_smul₁ J r₁ d₁ r₂ d₂ r₃ d₃ u z x y s)
      (fun x hli h01 h02 h12 => by
        have hli' : LinearIndependent K ![x 2, x 0, x 1] := by
          have e : ![x 2, x 0, x 1] = x ∘ ![2, 0, 1] := by
            funext p; fin_cases p <;> rfl
          rw [e]
          exact hli.comp _ (by decide)
        have := hvanR ![x 2, x 0, x 1] hli' (by simpa [hsym (x 2)] using h02)
          (by simpa [hsym (x 2)] using h12) (by simpa using h01)
        simpa [frot] using this)
      hj hla hlj hb ?_ ?_ ?_ ?_ s).symm <;>
      simp only [frot] <;> rw [hℓ] <;> simp [hypGram_two, hj, Ne.symm hj]
  have tw₃ : ∀ c, ℓ₃ c ≠ 0 → ∀ s : K, iterateFrobenius K 2 r₁ s = iterateFrobenius K 2 r₂ s := by
    intro c hc0 s
    obtain ⟨j, hj, -⟩ := hyp_third_plane hm3 c.1 c.1
    obtain ⟨l, hla, hlj⟩ := hyp_third_plane hm3 c.1 j
    refine twist_rep hgram (hPT u hu).rot _ _
      (fun x y z s => triF_smul₁ J r₁ d₁ r₂ d₂ r₃ d₃ u y z x s)
      (fun x y z s => triF_smul₂ J r₁ d₁ r₂ d₂ r₃ d₃ u y z x s)
      (fun x hli h01 h02 h12 => by
        have hli' : LinearIndependent K ![x 1, x 2, x 0] := by
          have e : ![x 1, x 2, x 0] = x ∘ ![1, 2, 0] := by
            funext p; fin_cases p <;> rfl
          rw [e]
          exact hli.comp _ (by decide)
        have := hvanR ![x 1, x 2, x 0] hli' (by simpa using h12)
          (by simpa [hsym (x 1)] using h01) (by simpa [hsym (x 2)] using h02)
        simpa [frot] using this)
      hj hla hlj hc0 ?_ ?_ ?_ ?_ s <;>
      simp only [frot] <;> rw [hℓ] <;> simp [hypGram_two, hj]
  -- assembly
  set ρ₁ := sRep (Fm := Fm) 2 (i, r₁, d₁)
  set ρ₂ := sRep (Fm := Fm) 2 (i, r₂, d₂)
  set ρ₃ := sRep (Fm := Fm) 2 (i, r₃, d₃)
  have hu_eq : u =
      (∑ a, ℓ₁ a • slotBasis J hJu hm2 r₁ d₁ bs a) ⊗ₜ
          pairT (slotBasis J hJu hm2 r₂ d₂ bs) (slotBasis J hJu hm2 r₃ d₃ bs) hypGram +
        kappa₂ (pairT (slotBasis J hJu hm2 r₁ d₁ bs) (slotBasis J hJu hm2 r₃ d₃ bs) hypGram ⊗ₜ
          (∑ b, ℓ₂ b • slotBasis J hJu hm2 r₂ d₂ bs b)) +
        kappa₃ (pairT (slotBasis J hJu hm2 r₁ d₁ bs) (slotBasis J hJu hm2 r₂ d₂ bs) hypGram ⊗ₜ
          (∑ c, ℓ₃ c • slotBasis J hJu hm2 r₃ d₃ bs c)) := by
    rw [← sub_eq_zero]
    apply sep_coord3 (slotBasis J hJu hm2 r₁ d₁ bs) (slotBasis J hJu hm2 r₂ d₂ bs)
      (slotBasis J hJu hm2 r₃ d₃ bs)
    intro a b c
    rw [map_sub, sub_eq_zero, map_add, map_add, ev3_tmul_ev2, ev3_kappa₂, ev3_kappa₃, coord_sum,
      coord_sum, coord_sum, ev2_coord_pairT, ev2_coord_pairT, ev2_coord_pairT, ev3_slotBasis,
      hℓ]
    ring
  rw [hu_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · by_cases h : ∃ a, ℓ₁ a ≠ 0
    · obtain ⟨a, ha⟩ := h
      have hmem : pairT (slotBasis J hJu hm2 r₂ d₂ bs) (slotBasis J hJu hm2 r₃ d₃ bs) hypGram ∈
          pB₁ ρ₂ ρ₃ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairT_mem_orth i Q hQ hJu hm2 bs hgram r₂ d₂ r₃ d₃ (tw₁ a ha) x
      refine ⟨((∑ a, ℓ₁ a • slotBasis J hJu hm2 r₁ d₁ bs a) ⊗ₜ ⟨_, hmem⟩, 0, 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.lTensor_tmul,
        Submodule.subtype_apply, LinearMap.map_zero, add_zero]
    · push Not at h
      have h0 : (∑ a, ℓ₁ a • slotBasis J hJu hm2 r₁ d₁ bs a) = 0 := by simp [h]
      rw [h0, TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
  · by_cases h : ∃ b, ℓ₂ b ≠ 0
    · obtain ⟨b, hb⟩ := h
      have hmem : pairT (slotBasis J hJu hm2 r₁ d₁ bs) (slotBasis J hJu hm2 r₃ d₃ bs) hypGram ∈
          pB₂ ρ₁ ρ₃ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairT_mem_orth i Q hQ hJu hm2 bs hgram r₁ d₁ r₃ d₃ (tw₂ b hb) x
      refine ⟨(0, ⟨_, hmem⟩ ⊗ₜ (∑ b, ℓ₂ b • slotBasis J hJu hm2 r₂ d₂ bs b), 0), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add, add_zero]
    · push Not at h
      have h0 : (∑ b, ℓ₂ b • slotBasis J hJu hm2 r₂ d₂ bs b) = 0 := by simp [h]
      rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero]
      exact Submodule.zero_mem _
  · by_cases h : ∃ c, ℓ₃ c ≠ 0
    · obtain ⟨c, hc⟩ := h
      have hmem : pairT (slotBasis J hJu hm2 r₁ d₁ bs) (slotBasis J hJu hm2 r₂ d₂ bs) hypGram ∈
          pB₃ ρ₁ ρ₂ :=
        (Representation.mem_invariants _ _).2 fun x =>
          pairT_mem_orth i Q hQ hJu hm2 bs hgram r₁ d₁ r₂ d₂ (tw₃ c hc) x
      refine ⟨(0, 0, ⟨_, hmem⟩ ⊗ₜ (∑ c, ℓ₃ c • slotBasis J hJu hm2 r₃ d₃ bs c)), ?_⟩
      simp only [pairingMap, LinearMap.coprod_apply, LinearMap.comp_apply,
        LinearMap.rTensor_tmul, Submodule.subtype_apply, LinearMap.map_zero, zero_add]
    · push Not at h
      have h0 : (∑ c, ℓ₃ c • slotBasis J hJu hm2 r₃ d₃ bs c) = 0 := by simp [h]
      rw [h0, TensorProduct.tmul_zero, LinearMap.map_zero]
      exact Submodule.zero_mem _

end Orth

end GroupIso.W4PrA
