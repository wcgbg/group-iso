import GroupIso.Classical.W23DV.Sep

/-!
# Which blocks survive (wave 23, key DV)

Proof of display (tensor:sp-functor), `tensor:sp-cubic-cohomology`, second part (`tensor:sp-cubic-cohomology`):
in nine variables, the target `Y9 = (I_a ⊠ I_b ⊠ I_c) ∘ ⊕_slots` splits by the slot `τ(i)` chosen
in each variable `i`, and only the choices `τ` that are involutions survive: a variable sitting in
an off-diagonal block whose partner variable is not chosen gives zero (`coh_nonInv`). For an
involution, the class only depends on the part of the source in the chosen slots (`coh_inv`).

The tool is `coh_endo` for the scalar natural endomorphisms `scE w` (`w` a scalar per slot).
-/

namespace GroupIso.W23DV

open CategoryTheory

variable {K : Type} [Field K]

/-- The natural endomorphism of the identity of `Fin 3 → Fin 3 → FinV K` multiplying slot
`(i, s)` by the scalar `w i s`. -/
def scE (w : Fin 3 → Fin 3 → K) : NatEnd (Fin 3 → Fin 3 → FinV K) where
  e V i s := FinV.hom (w i s • (1 : Matrix (V i s).α (V i s).α K))
  nat f := by
    funext i s
    show (w i s • (1 : Matrix _ _ K)) * FinV.mat (f i s) = FinV.mat (f i s) * (w i s • 1)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

theorem bd_smul_one_apply {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type}
    [∀ s, Fintype (V s)] [∀ s, DecidableEq (V s)] (w : ι → K) (a b : Σ s, V s) :
    Matrix.blockDiagonal' (fun s => w s • (1 : Matrix (V s) (V s) K)) a b =
      if a = b then w a.1 else 0 := by
  obtain ⟨s, x⟩ := a
  obtain ⟨t, y⟩ := b
  by_cases h : s = t
  · subst h
    simp [Matrix.blockDiagonal'_apply_eq, Matrix.one_apply]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
    simp [h]

section Y

variable [CharP K 2]

theorem Y9_scE_apply (tw : Fin 3 → ℕ) (w : Fin 3 → Fin 3 → K) (V : Fin 3 → Fin 3 → FinV K)
    (g : (Y9 (K := K) tw).obj V) (y : ∀ p : Fin 3, (Σ s, (V p s).α)) :
    (Y9 tw).map ((scE w).e V) g y = (∏ p, w p (y p).1 ^ 2 ^ tw p) * g y := by
  show ∑ x, (∏ p, Matrix.blockDiagonal' (fun s => w p s • (1 : Matrix (V p s).α (V p s).α K))
    (y p) (x p) ^ 2 ^ tw p) * g x = _
  have key : ∀ x : ∀ p : Fin 3, (Σ s, (V p s).α),
      (∏ p, Matrix.blockDiagonal' (fun s => w p s • (1 : Matrix (V p s).α (V p s).α K))
        (y p) (x p) ^ 2 ^ tw p) = if y = x then ∏ p, w p (y p).1 ^ 2 ^ tw p else 0 := by
    intro x
    split_ifs with hx
    · subst hx; simp [bd_smul_one_apply]
    · obtain ⟨p, hp⟩ : ∃ p, y p ≠ x p := Function.ne_iff.1 hx
      refine Finset.prod_eq_zero (Finset.mem_univ p) ?_
      rw [bd_smul_one_apply, ite_eq_right_iff.2 (fun h => absurd h hp), zero_pow (by positivity)]
  simp only [key, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end Y

theorem S9_scE_fst (w : Fin 3 → Fin 3 → K) (V : Fin 3 → Fin 3 → FinV K) (M : (S9 K).obj V)
    (a : Fin 3) : (((S9 K).map ((scE w).e V) M).1 a).1 = (w a a * w a a) • (M.1 a).1 := by
  show (w a a • (1 : Matrix _ _ K)) * (M.1 a).1 * (w a a • (1 : Matrix _ _ K)).transpose = _
  simp [smul_smul]

theorem S9_scE_snd (w : Fin 3 → Fin 3 → K) (V : Fin 3 → Fin 3 → FinV K) (M : (S9 K).obj V)
    (e : Edge) : ((S9 K).map ((scE w).e V) M).2 e = (w e.1.1 e.1.2 * w e.1.2 e.1.1) • M.2 e := by
  show (w e.1.1 e.1.2 • (1 : Matrix _ _ K)) * M.2 e *
    (w e.1.2 e.1.1 • (1 : Matrix _ _ K)).transpose = _
  simp [smul_smul, mul_comm]

theorem S9_scE_congr {w w' : Fin 3 → Fin 3 → K} (h1 : ∀ a, w a a * w a a = w' a a * w' a a)
    (h2 : ∀ e : Edge, w e.1.1 e.1.2 * w e.1.2 e.1.1 = w' e.1.1 e.1.2 * w' e.1.2 e.1.1)
    (V : Fin 3 → Fin 3 → FinV K) : (S9 K).map ((scE w).e V) = (S9 K).map ((scE w').e V) := by
  funext M
  refine Prod.ext (funext fun a => Subtype.ext ?_) (funext fun e => ?_)
  · rw [S9_scE_fst, S9_scE_fst, h1]
  · rw [S9_scE_snd, S9_scE_snd, h2]

/-- Weights selecting slot `τ i` in variable `i`. -/
def projW (τ : Fin 3 → Fin 3) : Fin 3 → Fin 3 → K := fun i s => if s = τ i then 1 else 0

/-- Weights killing the slot `v`. -/
def killW (v : Fin 3 × Fin 3) : Fin 3 → Fin 3 → K := fun i s => if (i, s) = v then 0 else 1

variable (K) in
/-- The source in nine variables, `K[S9]`. -/
noncomputable abbrev X9 : KFun K (Fin 3 → Fin 3 → FinV K) := (S9 K).lin K

section Split

variable [CharP K 2] (tw : Fin 3 → ℕ)


omit [CharP K 2] in
theorem prod_projW (τ : Fin 3 → Fin 3) {V : Fin 3 → Fin 3 → FinV K}
    (y : ∀ p : Fin 3, (Σ s, (V p s).α)) :
    (∏ p, projW (K := K) τ p (y p).1 ^ 2 ^ tw p) = if ∀ p, (y p).1 = τ p then 1 else 0 := by
  split_ifs with h
  · simp [projW, h]
  · simp only [not_forall] at h
    obtain ⟨p, hp⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [projW, hp])

omit [CharP K 2] in
theorem cochain_sum_apply {D : Type*} [Category D] {X Y : KFun K D} {ι : Type*} (t : Finset ι)
    (F : ι → Cochain X Y) {d d' : D} (f : d ⟶ d') (x : X.obj d) :
    (∑ i ∈ t, F i) d d' f x = ∑ i ∈ t, F i d d' f x := by
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, LinearMap.sum_apply]

theorem Y9_sum_apply {ι : Type*} (t : Finset ι) {V : Fin 3 → Fin 3 → FinV K}
    (g : ι → (Y9 (K := K) tw).obj V) (y : ∀ p : Fin 3, (Σ s, (V p s).α)) :
    (∑ i ∈ t, g i) y = ∑ i ∈ t, g i y :=
  Finset.sum_apply (M := fun _ => K) y t g

/-- The target splits by the chosen slots: `Σ_τ Y9(proj_τ) = id`. -/
theorem sum_push_proj {c : Cochain (X9 K) (Y9 (K := K) tw)} :
    ∑ τ : Fin 3 → Fin 3, push (X9 K) ((Y9 tw).endo (scE (projW τ))) c = c := by
  funext d d' f
  refine LinearMap.ext fun x => ?_
  funext y
  rw [cochain_sum_apply, Y9_sum_apply]
  refine (Finset.sum_congr rfl fun τ _ => Y9_scE_apply tw (projW τ) d' (c d d' f x) y).trans ?_
  simp only [prod_projW, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (fun p => (y p).1)]
  · simp
  · intro τ _ hτ
    rw [ite_eq_right_iff]
    intro h
    exact absurd (funext fun p => (h p).symm) hτ
  · simp

/-- The weight of a basis vector of `Y9` under `scE w`. -/
def wt (w : Fin 3 → Fin 3 → K) {V : Fin 3 → Fin 3 → FinV K} (y : ∀ p : Fin 3, (Σ s, (V p s).α)) :
    K := ∏ p, w p (y p).1 ^ 2 ^ tw p

theorem push_scE_apply (w : Fin 3 → Fin 3 → K) (c : Cochain (X9 K) (Y9 (K := K) tw))
    {d d' : Fin 3 → Fin 3 → FinV K} (f : d ⟶ d') (x : (X9 K).obj d)
    (y : ∀ p : Fin 3, (Σ s, (d' p s).α)) :
    push (X9 K) ((Y9 tw).endo (scE w)) c d d' f x y = wt tw w y * c d d' f x y :=
  Y9_scE_apply tw w d' (c d d' f x) y

theorem push_push_scE {w w' w'' : Fin 3 → Fin 3 → K}
    (h : ∀ (V : Fin 3 → Fin 3 → FinV K) (y : ∀ p : Fin 3, (Σ s, (V p s).α)),
      wt tw w y * wt tw w' y = wt tw w'' y) (c : Cochain (X9 K) (Y9 (K := K) tw)) :
    push (X9 K) ((Y9 tw).endo (scE w)) (push (X9 K) ((Y9 tw).endo (scE w')) c) =
      push (X9 K) ((Y9 tw).endo (scE w'')) c := by
  funext d d' f
  refine LinearMap.ext fun x => ?_
  funext y
  rw [push_scE_apply, push_scE_apply, push_scE_apply, ← mul_assoc, h]

theorem push_push_scE_zero {w w' : Fin 3 → Fin 3 → K}
    (h : ∀ (V : Fin 3 → Fin 3 → FinV K) (y : ∀ p : Fin 3, (Σ s, (V p s).α)),
      wt tw w y * wt tw w' y = 0) (c : Cochain (X9 K) (Y9 (K := K) tw)) :
    push (X9 K) ((Y9 tw).endo (scE w)) (push (X9 K) ((Y9 tw).endo (scE w')) c) = 0 := by
  funext d d' f
  refine LinearMap.ext fun x => ?_
  funext y
  rw [push_scE_apply, push_scE_apply, ← mul_assoc, h, zero_mul]
  rfl

theorem pull_scE_congr {w w' : Fin 3 → Fin 3 → K} (h1 : ∀ a, w a a * w a a = w' a a * w' a a)
    (h2 : ∀ e : Edge, w e.1.1 e.1.2 * w e.1.2 e.1.1 = w' e.1.1 e.1.2 * w' e.1.2 e.1.1)
    (c : Cochain (X9 K) (Y9 (K := K) tw)) :
    pull ((X9 K).endo (scE w)) (Y9 tw) c = pull ((X9 K).endo (scE w')) (Y9 tw) c := by
  funext d d' f
  refine LinearMap.ext fun x => ?_
  show c d d' f (Finsupp.lmapDomain K K ((S9 K).map ((scE w).e d)) x) =
    c d d' f (Finsupp.lmapDomain K K ((S9 K).map ((scE w').e d)) x)
  rw [S9_scE_congr h1 h2]

omit [CharP K 2] in
theorem wt_projW (τ : Fin 3 → Fin 3) {V : Fin 3 → Fin 3 → FinV K}
    (y : ∀ p : Fin 3, (Σ s, (V p s).α)) :
    wt (K := K) tw (projW τ) y = if ∀ p, (y p).1 = τ p then 1 else 0 := prod_projW tw τ y

/-- **Non-involutions vanish** (`tensor:sp-cubic-cohomology`): if `τ (τ p) ≠ p`, the slot `(p, τ p)` sits
in an off-diagonal block whose partner slot `(τ p, p)` is not chosen. -/
theorem coh_nonInv (τ : Fin 3 → Fin 3) (p0 : Fin 3) (hp0 : τ (τ p0) ≠ p0)
    {c : Cochain (X9 K) (Y9 (K := K) tw)} (hc : c ∈ Der (X9 K) (Y9 tw)) :
    Coh (X9 K) (Y9 tw) (push (X9 K) ((Y9 tw).endo (scE (projW τ))) c) 0 := by
  set c1 := push (X9 K) ((Y9 tw).endo (scE (projW τ))) c
  have hc1 : c1 ∈ Der (X9 K) (Y9 tw) := push_der _ hc
  set v : Fin 3 × Fin 3 := (p0, τ p0)
  set w : Fin 3 × Fin 3 := (τ p0, p0)
  have ha : push (X9 K) ((Y9 tw).endo (scE (killW w))) c1 = c1 := by
    refine push_push_scE tw (fun V y => ?_) c
    rw [wt_projW]
    split_ifs with h
    · rw [mul_one]
      refine Finset.prod_eq_one fun p _ => ?_
      simp only [killW, h p]
      rw [ite_eq_right_iff.2 (fun e => absurd e ?_), one_pow]
      intro e
      simp only [w, Prod.mk.injEq] at e
      exact hp0 (by rw [← e.1, e.2])
    · rw [mul_zero]
  have hb : push (X9 K) ((Y9 tw).endo (scE (killW v))) c1 = 0 := by
    refine push_push_scE_zero tw (fun V y => ?_) c
    rw [wt_projW]
    split_ifs with h
    · rw [mul_one]
      refine Finset.prod_eq_zero (Finset.mem_univ p0) ?_
      simp only [killW, h p0, v, ite_true]
      exact zero_pow (by positivity)
    · rw [mul_zero]
  have hd : pull ((X9 K).endo (scE (killW w))) (Y9 tw) c1 =
      pull ((X9 K).endo (scE (killW v))) (Y9 tw) c1 := by
    refine pull_scE_congr tw (fun a => ?_) (fun e => ?_) c1
    · have h1 : (a, a) ≠ w := fun h => by
        simp only [w, Prod.mk.injEq] at h
        have e : τ p0 = p0 := h.1 ▸ h.2
        exact hp0 (by rw [e, e])
      have h2 : (a, a) ≠ v := fun h => by
        simp only [v, Prod.mk.injEq] at h
        have e : τ p0 = p0 := h.2 ▸ h.1
        exact hp0 (by rw [e, e])
      simp [killW, h1, h2]
    · obtain ⟨⟨a, b⟩, hab⟩ := e
      simp only [killW, v, w, Prod.mk.injEq]
      by_cases h1 : a = p0 ∧ b = τ p0
      · obtain ⟨rfl, rfl⟩ := h1
        simp
      by_cases h2 : a = τ p0 ∧ b = p0
      · obtain ⟨rfl, rfl⟩ := h2
        simp
      have h3 : ¬ (b = p0 ∧ a = τ p0) := fun h => h2 ⟨h.2, h.1⟩
      have h4 : ¬ (b = τ p0 ∧ a = p0) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h3, h4]
  have e1 := coh_endo (scE (killW w)) hc1
  have e2 := coh_endo (scE (killW v)) hc1
  rw [ha, hd] at e1
  rw [hb] at e2
  exact e1.trans e2.symm

/-- **Involutions**: the class only depends on the chosen slots of the source. -/
theorem coh_inv (τ : Fin 3 → Fin 3) {c : Cochain (X9 K) (Y9 (K := K) tw)}
    (hc : c ∈ Der (X9 K) (Y9 tw)) :
    Coh (X9 K) (Y9 tw) (push (X9 K) ((Y9 tw).endo (scE (projW τ))) c)
      (pull ((X9 K).endo (scE (projW τ))) (Y9 tw)
        (push (X9 K) ((Y9 tw).endo (scE (projW τ))) c)) := by
  set c1 := push (X9 K) ((Y9 tw).endo (scE (projW τ))) c
  have hc1 : c1 ∈ Der (X9 K) (Y9 tw) := push_der _ hc
  have ha : push (X9 K) ((Y9 tw).endo (scE (projW τ))) c1 = c1 := by
    refine push_push_scE tw (fun V y => ?_) c
    rw [wt_projW]
    split_ifs <;> simp
  have e1 := coh_endo (scE (projW τ)) hc1
  rwa [ha] at e1

end Split

end GroupIso.W23DV
