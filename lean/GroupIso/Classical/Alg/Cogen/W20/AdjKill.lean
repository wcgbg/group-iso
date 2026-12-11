import GroupIso.Classical.Alg.Cogen.W20.AdjCoord
import GroupIso.Classical.Alg.Cogen.W20.AdjElem
import GroupIso.Classical.Alg.Cogen.W20.SqKill

/-!
# One adjoint component: fixed vectors and the type images

A helper for `W17Cogen.envCoverK_fqOut_adjoint` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. For the adjoint component `V^δ ⊗ V^{!δ}` of a special linear factor `a`
(instance `adjJ`, field data `SqData`, `p = 2`), split into `gl_n(L)` (`j = 0`) and the twisted
products `L^n ⊗ (L^n)^{*[j]}`:

* `mem_fixM_iff`: the fixed vectors `M^D` are the scalars `L I ⊆ gl_n(L)` (`emb0A`);
* `adj_kill`: every additive map from the trivial line, from the natural module of a factor or
  from its dual to `M`, equivariant modulo `M^D`, has image in `M^D`: `M/M^D` has no type
  submodule, so the maps of `D(A_ρ)` to `M/M^D` kill the type images.

The arguments use only the elementary transvections `T = 1 + E_{ab}` (entries in the prime field,
so fixed by every twist, and `T⁻¹ = T` in characteristic two), acting on each component by
`Y ↦ T Y T`: a matrix fixed modulo the scalars by `T` is fixed (`conj_fix`), and a matrix fixed by
the transvections that fix `e_m` is scalar (`conjfix_scalar`). On a twisted component the scalars
are not fixed by `1 + λ E_{01}` with `λ^{2^j} ≠ λ` (`twisted_fix_zero`).

All proved; no citation.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen

/-! ### Transvections acting by conjugation -/

section Conj

variable {K : Type} [Field K] {n : ℕ}

theorem trv_conj_apply' (Y : Matrix (Fin n) (Fin n) K) (a b x y : Fin n) :
    (trv a b * Y * trv a b : Matrix (Fin n) (Fin n) K) x y =
      Y x y + (if x = a then Y b y else 0) + (if y = b then Y x a else 0) +
        (if x = a ∧ y = b then Y b a else 0) := by
  simp only [trv, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply]
  have e1 : (Matrix.single a b (1 : K) * Y) x y = if x = a then Y b y else 0 := by
    split_ifs with h
    · subst h; rw [single_mul_apply_same, one_mul]
    · exact single_mul_apply_of_ne _ _ _ _ _ h _
  have e2 : (Y * Matrix.single a b (1 : K)) x y = if y = b then Y x a else 0 := by
    split_ifs with h
    · subst h; rw [mul_single_apply_same, mul_one]
    · exact mul_single_apply_of_ne _ _ _ _ _ h _
  have e3 : (Matrix.single a b (1 : K) * Y * Matrix.single a b (1 : K)) x y =
      if x = a ∧ y = b then Y b a else 0 := by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [mul_single_apply_same, single_mul_apply_same, one_mul, mul_one]
    · rcases not_and_or.1 h with h | h
      · rw [Matrix.mul_assoc]; exact single_mul_apply_of_ne _ _ _ _ _ h _
      · exact mul_single_apply_of_ne _ _ _ _ _ h _
  rw [e1, e2, e3]
  ring

/-- **Fixed modulo scalars is fixed** (`n ≥ 3`): if `T Y T - Y` is scalar, it is `0`. -/
theorem conj_fix (hn : 4 ≤ n) {a b : Fin n} {Y : Matrix (Fin n) (Fin n) K} {c : K}
    (h : trv a b * Y * trv a b - Y = c • 1) : trv a b * Y * trv a b = Y := by
  obtain ⟨x, hxa, hxb, -⟩ := exists_ne3 hn a b b
  have hc : c = 0 := by
    have := congrFun (congrFun h x) x
    simp only [Matrix.sub_apply, trv_conj_apply', hxa, hxb, ite_false, false_and, add_zero,
      sub_self, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact this.symm
  rw [hc, zero_smul, sub_eq_zero] at h
  exact h

theorem fix_row (_h2 : (2 : K) = 0) {a b : Fin n} (_hab : a ≠ b) {Y : Matrix (Fin n) (Fin n) K}
    (h : trv a b * Y * trv a b = Y) {y : Fin n} (hy : y ≠ b) : Y b y = 0 := by
  have := congrFun (congrFun h a) y
  simp only [trv_conj_apply', hy, ite_true, ite_false, and_false, add_zero] at this
  exact (add_eq_left.1 this)

theorem fix_col (_h2 : (2 : K) = 0) {a b : Fin n} (_hab : a ≠ b) {Y : Matrix (Fin n) (Fin n) K}
    (h : trv a b * Y * trv a b = Y) {x : Fin n} (hx : x ≠ a) : Y x a = 0 := by
  have := congrFun (congrFun h x) b
  simp only [trv_conj_apply', hx, ite_true, ite_false, false_and, add_zero] at this
  exact (add_eq_left.1 this)

theorem fix_diag (h2 : (2 : K) = 0) {a b : Fin n} (hab : a ≠ b) {Y : Matrix (Fin n) (Fin n) K}
    (h : trv a b * Y * trv a b = Y) : Y a a = Y b b := by
  have hba := fix_row h2 hab h hab
  have := congrFun (congrFun h a) b
  simp only [trv_conj_apply', ite_true, and_self, hba, add_zero] at this
  have h' : Y b b + Y a a = 0 := by
    rw [add_assoc] at this
    exact add_eq_left.1 this
  have hneg : -Y b b = Y b b := by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  rw [eq_neg_of_add_eq_zero_right h', hneg]

/-- **Fixed by the transvections fixing `e_m` gives a scalar** (`n ≥ 4`): the pairs `(a, b)` with
`b ≠ m` (`σ = false`, natural) or `a ≠ m` (`σ = true`, dual). -/
theorem conjfix_scalar (hn : 4 ≤ n) (h2 : (2 : K) = 0) (m : Fin n) (σ : Bool)
    {Y : Matrix (Fin n) (Fin n) K}
    (h : ∀ a b : Fin n, a ≠ b → (if σ then a ≠ m else b ≠ m) →
      ∃ c : K, trv a b * Y * trv a b - Y = c • 1) :
    ∃ c : K, Y = c • 1 := by
  have hf : ∀ a b : Fin n, a ≠ b → (if σ then a ≠ m else b ≠ m) →
      trv a b * Y * trv a b = Y := by
    intro a b hab hm
    obtain ⟨c, hc⟩ := h a b hab hm
    exact conj_fix hn hc
  -- the off-diagonal entries vanish
  have hoff : ∀ x y : Fin n, x ≠ y → Y x y = 0 := by
    intro x y hxy
    cases σ
    · -- the column `y`: a pair `(y, b)` with `b ∉ {y, m, x}`
      obtain ⟨b, hby, hbm, hbx⟩ := exists_ne3 hn y m x
      exact fix_col h2 (Ne.symm hby) (hf y b (Ne.symm hby) (by simpa using hbm)) hxy
    · -- the row `x`: a pair `(a, x)` with `a ∉ {x, m, y}`
      obtain ⟨a, hax, ham, hay⟩ := exists_ne3 hn x m y
      exact fix_row h2 hax (hf a x hax (by simpa using ham)) (Ne.symm hxy)
  -- the diagonal entries agree
  have hdiag : ∀ x y : Fin n, Y x x = Y y y := by
    intro x y
    by_cases hxy : x = y
    · rw [hxy]
    cases σ
    · -- pairs `(x, b)`, `(y, b)` with `b ∉ {x, y, m}`
      obtain ⟨b, hbx, hby, hbm⟩ := exists_ne3 hn x y m
      rw [fix_diag h2 (Ne.symm hbx) (hf x b (Ne.symm hbx) (by simpa using hbm)),
        fix_diag h2 (Ne.symm hby) (hf y b (Ne.symm hby) (by simpa using hbm))]
    · -- pairs `(a, x)`, `(a, y)` with `a ∉ {x, y, m}`
      obtain ⟨a, hax, hay, ham⟩ := exists_ne3 hn x y m
      rw [← fix_diag h2 hax (hf a x hax (by simpa using ham)),
        ← fix_diag h2 hay (hf a y hay (by simpa using ham))]
  refine ⟨Y m m, ?_⟩
  ext x y
  by_cases hxy : x = y
  · subst hxy; simp [hdiag x m]
  · simp [hoff x y hxy, hxy]

/-- **Maps from the natural module or its dual to `gl_n` modulo scalars** (`n ≥ 4`): an additive
`φ : K^n → Mat(n, K)` with `φ(T' v) - T φ(v) T` scalar for every transvection `T = T_{ab}`, where
`T' = T_{ab}` (`σ = false`) or `T' = T_{ba}` (`σ = true`), has scalar values. -/
theorem hom_scalar (hn : 4 ≤ n) (h2 : (2 : K) = 0) (σ : Bool)
    (φ : (Fin n → K) →+ Matrix (Fin n) (Fin n) K)
    (h : ∀ a b : Fin n, a ≠ b → ∀ v, ∃ c : K,
      φ ((if σ then trv b a else trv a b) *ᵥ v) - trv a b * φ v * trv a b = c • 1) :
    ∀ v, ∃ c : K, φ v = c • 1 := by
  have hbasis : ∀ (m : Fin n) (c : K), ∃ c' : K, φ (Pi.single m c) = c' • 1 := by
    intro m c
    refine conjfix_scalar hn h2 m σ fun a b hab hm => ?_
    obtain ⟨c', hc'⟩ := h a b hab (Pi.single m c)
    refine ⟨-c', ?_⟩
    have hfix : (if σ then trv b a else trv a b) *ᵥ Pi.single m c = Pi.single m c := by
      cases σ
      · exact trv_mulVec_single_of_ne (by simpa using hm) c
      · exact trv_mulVec_single_of_ne (by simpa using hm) c
    rw [hfix] at hc'
    rw [neg_smul, ← hc', neg_sub]
  intro v
  have hv : v = ∑ k, Pi.single k (v k) := (Finset.univ_sum_single v).symm
  choose c hc using fun k => hbasis k (v k)
  refine ⟨∑ k, c k, ?_⟩
  rw [hv, map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun k _ => hc k

/-- **Maps from the natural module or its dual, exactly equivariant, vanish** (`n ≥ 4`). -/
theorem hom_zero' (hn : 4 ≤ n) (h2 : (2 : K) = 0) (σ : Bool)
    (φ : (Fin n → K) →+ Matrix (Fin n) (Fin n) K)
    (h : ∀ a b : Fin n, a ≠ b → ∀ v,
      φ ((if σ then trv b a else trv a b) *ᵥ v) = trv a b * φ v * trv a b) : φ = 0 := by
  have hs := hom_scalar hn h2 σ φ fun a b hab v => ⟨0, by rw [h a b hab v, sub_self, zero_smul]⟩
  have hbasis : ∀ (m : Fin n) (c : K), φ (Pi.single m c) = 0 := by
    intro m c
    obtain ⟨k, hkm, -, -⟩ := exists_ne3 hn m m m
    obtain ⟨μk, hμk⟩ := hs (Pi.single k c)
    obtain ⟨μm, hμm⟩ := hs (Pi.single m c)
    -- the transvection `T_{mk}` sends `c e_k` to `c e_k + c e_m`
    have key : ∀ a b : Fin n, a ≠ b → (if σ then trv b a else trv a b) = trv (K := K) m k →
        φ (Pi.single m c) = 0 := by
      intro a b hab hT
      have e := h a b hab (Pi.single k c)
      rw [hT, trv_mulVec_single_self (Ne.symm hkm), map_add, hμk, hμm, Matrix.mul_smul,
        Matrix.mul_one, Matrix.smul_mul, trv_mul_self h2 hab, add_eq_left] at e
      rw [hμm, e]
    cases σ
    · exact key m k (Ne.symm hkm) rfl
    · exact key k m hkm rfl
  refine AddMonoidHom.ext fun v => ?_
  have hv : v = ∑ k, Pi.single k (v k) := (Finset.univ_sum_single v).symm
  rw [hv, map_sum]
  simp [hbasis]

/-- The transvection `1 + λ E_{ab}`. -/
def trvL (a b : Fin n) (c : K) : Matrix (Fin n) (Fin n) K := 1 + Matrix.single a b c

theorem trvL_mul_self (h2 : (2 : K) = 0) {a b : Fin n} (hab : a ≠ b) (c : K) :
    trvL a b c * trvL a b c = 1 := by
  have hE : Matrix.single a b c * Matrix.single a b c = 0 :=
    single_mul_single_of_ne _ _ _ _ (Ne.symm hab) _
  have hEE : Matrix.single a b c + Matrix.single a b c = 0 := by
    rw [← two_smul K, h2, zero_smul]
  simp only [trvL, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, add_assoc]
  rw [hE, add_zero, hEE, add_zero]

/-- The transvection `1 + λ E_{ab}` in `SL_n`. -/
def trvLGL (h2 : (2 : K) = 0) {a b : Fin n} (hab : a ≠ b) (c : K) : GL (Fin n) K :=
  ⟨trvL a b c, trvL a b c, trvL_mul_self h2 hab c, trvL_mul_self h2 hab c⟩

theorem trvLGL_mem (h2 : (2 : K) = 0) {a b : Fin n} (hab : a ≠ b) (c : K) :
    trvLGL h2 hab c ∈ slG K n := by
  refine MonoidHom.mem_ker.2 (Units.ext ?_)
  change (trvL a b c).det = 1
  exact Matrix.det_transvection_of_ne a b hab c

end Conj

/-! ### The adjoint component -/

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (adjJ I a δ t₁ t₂).p]

local notation "𝒜" => adjJ I a δ t₁ t₂

variable (hp : I.p = 2) (S : SqData (adjJ I a δ t₁ t₂) a L)

include hp in
omit [Fact I.p.Prime] [Fintype L] in
theorem two_eq_zero_A : (2 : L) = 0 := by
  have := charP_two_of (L := L) hp
  exact CharTwo.two_eq_zero

omit hcI in
/-- An element acting by `B` on `V^δ` acts by `B⁻ᵀ` on `V^{!δ}`. -/
theorem rhoM_not_eq {g : (𝒜).grp} {B Binv : Matrix (Fin S.n) (Fin S.n) L}
    (hB : rhoM 𝒜 S.ρ δ g = B) (hBB : Binv * B = 1) : (rhoM 𝒜 S.ρ (!δ) g)ᵀ = Binv := by
  have e1 := rhoM_mul_not S.ρ δ g
  rw [hB] at e1
  calc (rhoM 𝒜 S.ρ (!δ) g)ᵀ = Binv * (B * (rhoM 𝒜 S.ρ (!δ) g)ᵀ) := by
        rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]
    _ = Binv := by rw [e1, Matrix.mul_one]

include hp in
omit hcI in
/-- **A transvection acts on every component by `Y ↦ T Y T`.** -/
theorem exists_trv_act {a' b' : Fin S.n} (hab : a' ≠ b') :
    ∃ g, rhoM 𝒜 S.ρ δ g = trv a' b' ∧ rhoM 𝒜 S.ρ (!δ) g = trv b' a' ∧
      ∀ (j : ℕ) (Y : Matrix (Fin S.n) (Fin S.n) L),
        actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) Y = trv a' b' * Y * trv a' b' := by
  have h2 := two_eq_zero_A hp (L := L)
  obtain ⟨g, hg⟩ := exists_rhoM_eq S δ (trvGL_mem h2 hab)
  have hgT : (rhoM 𝒜 S.ρ (!δ) g)ᵀ = trv a' b' := rhoM_not_eq S hg (trv_mul_self h2 hab)
  refine ⟨g, hg, ?_, fun j Y => ?_⟩
  · rw [← Matrix.transpose_transpose (rhoM 𝒜 S.ρ (!δ) g), hgT]
    simp [trv, Matrix.transpose_single]
  · rw [actP_of, hg, ← Matrix.transpose_map, hgT]
    congr 1
    exact trv_map_frob (p := (𝒜).p) a' b' j

include hp in
omit hcI in
/-- **No fixed vectors on a twisted component.** -/
theorem twisted_fix_zero {j : ℕ} (hj0 : 0 < j) (hjf : j < S.f) {Y : Matrix (Fin S.n) (Fin S.n) L}
    (hY : ∀ g, actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) Y = Y) : Y = 0 := by
  have h2 := two_eq_zero_A hp (L := L)
  have hn : 4 ≤ S.n := by have := S.hn; omega
  -- `Y` is scalar
  obtain ⟨c, rfl⟩ := conjfix_scalar hn h2 ⟨0, by omega⟩ false (Y := Y) fun a' b' hab _ => by
    obtain ⟨g, -, -, hact⟩ := exists_trv_act hp S hab
    exact ⟨0, by rw [← hact j, hY, sub_self, zero_smul]⟩
  -- some `λ` with `λ^{2^j} ≠ λ`
  obtain ⟨lam, hlam⟩ : ∃ lam : L, lam ^ (𝒜).p ^ j ≠ lam := by
    by_contra hcon
    push Not at hcon
    have := frob_inj (p := (𝒜).p) S.hf hjf (show 0 < S.f by omega) fun x => by
      rw [hcon x, pow_zero, pow_one]
    omega
  let z0 : Fin S.n := ⟨0, by have := S.hn; omega⟩
  let z1 : Fin S.n := ⟨1, by have := S.hn; omega⟩
  have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
  obtain ⟨g, hg⟩ := exists_rhoM_eq S δ (trvLGL_mem h2 h01 lam)
  have hgT : (rhoM 𝒜 S.ρ (!δ) g)ᵀ = trvL z0 z1 lam := rhoM_not_eq S hg (trvL_mul_self h2 h01 lam)
  have e := hY g
  rw [actP_of, hg, ← Matrix.transpose_map, hgT] at e
  have e' := congrFun (congrFun e z0) z1
  have hfr : (trvL (K := L) z0 z1 lam).map (fun z => z ^ (𝒜).p ^ j) =
      trvL z0 z1 (lam ^ (𝒜).p ^ j) := by
    change (trvL (K := L) _ _ lam).map (iterateFrobenius L (𝒜).p j) = _
    rw [trvL, Matrix.map_add (hf := map_add _), Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.map_single (f := iterateFrobenius L (𝒜).p j)]
    rfl
  change (trvL z0 z1 lam * (c • (1 : Matrix (Fin S.n) (Fin S.n) L)) *
    (trvL z0 z1 lam).map (fun z => z ^ (𝒜).p ^ j)) z0 z1 =
      (c • (1 : Matrix (Fin S.n) (Fin S.n) L)) z0 z1 at e'
  rw [hfr] at e'
  simp only [trvL, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.mul_one, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    h01, ite_false, single_mul_single_of_ne _ _ _ _ (Ne.symm h01), Matrix.zero_apply,
    Matrix.single_apply_same, smul_eq_mul] at e'
  have hne : lam + lam ^ (𝒜).p ^ j ≠ 0 := by
    intro h0
    apply hlam
    have : lam ^ (𝒜).p ^ j = -lam := eq_neg_of_add_eq_zero_right h0
    rw [this, neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  have hc : c * (lam + lam ^ (𝒜).p ^ j) = 0 := by
    simpa [mul_add] using e'
  rw [(mul_eq_zero.1 hc).resolve_right hne, zero_smul]

/-! ### Fixed vectors -/

omit hcI in
theorem psiMA_mem_fixM {v : Fin (𝒜).D → ZMod I.p} (hv : v ∈ fixM 𝒜) (g : (𝒜).grp) (j : Fin S.f) :
    actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) (psiMA S v j) = psiMA S v j := by
  rw [← psiMA_repM, hv g]

include hp in
omit hcI in
/-- **The coordinates of a fixed vector**: scalar on `gl_n(L)`, zero on the twisted products. -/
theorem psiMA_of_fixM {v : Fin (𝒜).D → ZMod I.p} (hv : v ∈ fixM 𝒜) :
    (∀ j : Fin S.f, (j : ℕ) ≠ 0 → psiMA S v j = 0) ∧
      ∃ c : L, psiMA S v ⟨0, S.hf1⟩ = c • 1 := by
  have h2 := two_eq_zero_A hp (L := L)
  have hn : 4 ≤ S.n := by have := S.hn; omega
  refine ⟨fun j hj => twisted_fix_zero hp S (Nat.pos_of_ne_zero hj) j.2 fun g =>
    psiMA_mem_fixM S hv g j, ?_⟩
  refine conjfix_scalar hn h2 ⟨0, by omega⟩ false fun a' b' hab _ => ?_
  obtain ⟨g, -, -, hact⟩ := exists_trv_act hp S hab
  have := psiMA_mem_fixM S hv g ⟨0, S.hf1⟩
  rw [hact] at this
  exact ⟨0, by rw [this, sub_self, zero_smul]⟩

omit hcI in
/-- A vector with scalar untwisted coordinate and zero twisted coordinates is `emb0A (c 1)`. -/
theorem eq_emb0A_of_psi {v : Fin (𝒜).D → ZMod I.p} {c : L}
    (h1 : ∀ j : Fin S.f, (j : ℕ) ≠ 0 → psiMA S v j = 0) (h0 : psiMA S v ⟨0, S.hf1⟩ = c • 1) :
    v = emb0A S (c • 1) := by
  apply psiMA_injective S
  rw [psiMA_emb0A]
  funext j
  by_cases hj : (j : ℕ) = 0
  · have : j = ⟨0, S.hf1⟩ := Fin.ext hj
    subst this
    rw [Pi.single_eq_same, h0]
  · rw [Pi.single_eq_of_ne (fun h => hj (by rw [h])), h1 j hj]

omit hcI in
/-- **The scalars are fixed.** -/
theorem emb0A_scalar_mem (c : L) : emb0A S (c • 1) ∈ fixM 𝒜 := by
  intro g
  rw [emb0A_repM, actP_smulY, actP_zero_one, augA_of, map_one, one_smul]

include hp in
omit hcI in
/-- **The fixed vectors are the scalars of `gl_n(L)`.** -/
theorem mem_fixM_iff {v : Fin (𝒜).D → ZMod I.p} : v ∈ fixM 𝒜 ↔ ∃ c : L, v = emb0A S (c • 1) := by
  constructor
  · intro hv
    obtain ⟨h1, c, h0⟩ := psiMA_of_fixM hp S hv
    exact ⟨c, eq_emb0A_of_psi S h1 h0⟩
  · rintro ⟨c, rfl⟩
    exact emb0A_scalar_mem S c

/-! ### The type images -/

omit hcI in
theorem psiMA_sub (v w : Fin (𝒜).D → ZMod I.p) : psiMA S (v - w) = psiMA S v - psiMA S w :=
  map_sub (psiMAE S) v w

include hp S in
omit hcI in
/-- **A vector fixed modulo `M^D` is fixed.** -/
theorem mem_fixM_of_modFix {v : Fin (𝒜).D → ZMod I.p}
    (hv : ∀ g, v - (𝒜).repM g v ∈ fixM 𝒜) : v ∈ fixM 𝒜 := by
  have h2 := two_eq_zero_A hp (L := L)
  have hn : 4 ≤ S.n := by have := S.hn; omega
  have hco : ∀ g (j : Fin S.f), psiMA S v j - actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g)
      (psiMA S v j) = psiMA S (v - (𝒜).repM g v) j := by
    intro g j
    rw [psiMA_sub, Pi.sub_apply, psiMA_repM]
  refine (mem_fixM_iff hp S).2 ?_
  obtain ⟨c, hc⟩ := conjfix_scalar hn h2 ⟨0, by omega⟩ false (Y := psiMA S v ⟨0, S.hf1⟩)
    fun a' b' hab _ => by
      obtain ⟨g, -, -, hact⟩ := exists_trv_act hp S hab
      obtain ⟨-, c, hc⟩ := psiMA_of_fixM hp S (hv g)
      refine ⟨-c, ?_⟩
      have := hco g ⟨0, S.hf1⟩
      rw [hc, hact] at this
      rw [neg_smul, ← this, neg_sub]
  refine ⟨c, eq_emb0A_of_psi S (fun j hj => ?_) hc⟩
  refine twisted_fix_zero hp S (Nat.pos_of_ne_zero hj) j.2 fun g => ?_
  have := hco g j
  rw [(psiMA_of_fixM hp S (hv g)).1 j hj, sub_eq_zero] at this
  exact this.symm

/-- The coordinate bijection `F_p^d ≅ L^n` of a basic module. -/
noncomputable def coE (e : Bool) : (Fin (I.d a) → ZMod I.p) ≃+ (Fin S.n → L) :=
  { Equiv.ofBijective (fun x : Fin (I.d a) → ZMod I.p => S.U e *ᵥ fun l => cL (x l)) (S.hU e)
    with
    map_add' := fun x y => by
      change S.U e *ᵥ (fun l => cL (p := I.p) (L := L) ((x + y) l)) =
        S.U e *ᵥ (fun l => cL (x l)) + S.U e *ᵥ (fun l => cL (y l))
      rw [← Matrix.mulVec_add]
      congr 1
      funext l
      simp }

omit hcI in
theorem coE_apply (e : Bool) (x : Fin (I.d a) → ZMod I.p) :
    coE S e x = S.U e *ᵥ fun l => cL (p := I.p) (L := L) (x l) := rfl

omit hcI in
theorem coE_natMat (e : Bool) (g : (𝒜).grp) (x : Fin (I.d a) → ZMod I.p) :
    coE S e (natMat 𝒜 a e g *ᵥ x) = rhoM 𝒜 S.ρ e g *ᵥ coE S e x := by
  have e1 : (fun l => cL (p := I.p) (L := L) ((natMat 𝒜 a e g *ᵥ x) l)) =
      (natMat 𝒜 a e g).map cL *ᵥ fun l => cL (x l) := by
    funext l
    simp [Matrix.mulVec, dotProduct, map_sum]
  rw [coE_apply, coE_apply, e1, Matrix.mulVec_mulVec, S.hint, ← Matrix.mulVec_mulVec]

include hp S in
omit hcI in
/-- **No type submodules modulo `M^D`**: every additive map from the trivial line, from the
natural module of a factor or from its dual to `M`, equivariant modulo `M^D`, has image in
`M^D`. -/
theorem adj_kill (hJ : (𝒜).Valid) (τ : Option (ℕ × Bool)) (hτ : ∀ u, τ = some u → u.1 < (𝒜).t)
    (ψ : (Fin ((𝒜).udim τ) → ZMod I.p) →+ (Fin (𝒜).D → ZMod I.p))
    (hψ : ∀ (g : (𝒜).grp) x, ψ ((((𝒜).kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) -
      (𝒜).repM g (ψ x) ∈ fixM 𝒜) : ∀ x, ψ x ∈ fixM 𝒜 := by
  have h2 := two_eq_zero_A hp (L := L)
  have hn : 4 ≤ S.n := by have := S.hn; omega
  have hsub : ∀ v w : Fin (𝒜).D → ZMod I.p, ∀ j, psiMA S (v - w) j = psiMA S v j - psiMA S w j := by
    intro v w j
    have := psiMA_add S (v - w) w
    rw [sub_add_cancel] at this
    rw [this, Pi.add_apply, add_sub_cancel_right]
  rcases τ with _ | ⟨b, e⟩
  · -- the trivial line
    intro x
    refine mem_fixM_of_modFix hp S fun g => ?_
    have := hψ g x
    have h1 : (((𝒜).kerTypeRep none g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x = x := by
      change ((1 : GL (Fin 1) (ZMod I.p)) : Matrix _ _ (ZMod I.p)) *ᵥ x = x
      simp
    rwa [h1] at this
  by_cases hb : b = a
  · -- the factor `a`
    have hb' := hb.symm
    subst hb'
    -- the coordinates `φ_j : L^n → Mat(n, L)`
    let φ : Fin S.f → ((Fin S.n → L) →+ Matrix (Fin S.n) (Fin S.n) L) := fun j =>
      { toFun := fun u => psiMA S (ψ ((coE S e).symm u)) j
        map_zero' := by simp [psiMA_zero]
        map_add' := fun u u' => by simp [psiMA_add] }
    have hφ : ∀ (j : Fin S.f) (g : (𝒜).grp) u, φ j (rhoM 𝒜 S.ρ e g *ᵥ u) -
        actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) (φ j u) =
        psiMA S (ψ ((((𝒜).kerTypeRep (some (a, e)) g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ
          (coE S e).symm u) - (𝒜).repM g (ψ ((coE S e).symm u))) j := by
      intro j g u
      obtain ⟨x, rfl⟩ := (coE S e).surjective u
      change psiMA S (ψ ((coE S e).symm (rhoM 𝒜 S.ρ e g *ᵥ coE S e x))) j -
        actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) (psiMA S (ψ ((coE S e).symm (coE S e x))) j) = _
      rw [← coE_natMat, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, psiMA_sub,
        Pi.sub_apply, psiMA_repM, kerTypeRep_eq_natMat]
    -- the transvections act on the source by `T_{a'b'}` or `T_{b'a'}`
    have hsrc : ∀ (a' b' : Fin S.n), a' ≠ b' → ∃ g, rhoM 𝒜 S.ρ e g =
        (if xor e δ then trv b' a' else trv a' b') ∧ ∀ (j : ℕ) Y,
          actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) Y = trv a' b' * Y * trv a' b' := by
      intro a' b' hab
      obtain ⟨g, hg1, hg2, hact⟩ := exists_trv_act hp S hab
      refine ⟨g, ?_, hact⟩
      cases e <;> cases δ <;> simpa using (by first | exact hg1 | exact hg2)
    have h0 : ∀ u, ∃ c : L, φ ⟨0, S.hf1⟩ u = c • 1 := by
      refine hom_scalar hn h2 (xor e δ) (φ ⟨0, S.hf1⟩) fun a' b' hab u => ?_
      obtain ⟨g, hg, hact⟩ := hsrc a' b' hab
      obtain ⟨-, c, hc⟩ := psiMA_of_fixM hp S (hψ g ((coE S e).symm u))
      refine ⟨c, ?_⟩
      have := hφ ⟨0, S.hf1⟩ g u
      rw [hc, hg, hact] at this
      exact this
    have hj : ∀ j : Fin S.f, (j : ℕ) ≠ 0 → φ j = 0 := by
      intro j hj
      refine hom_zero' hn h2 (xor e δ) (φ j) fun a' b' hab u => ?_
      obtain ⟨g, hg, hact⟩ := hsrc a' b' hab
      have := hφ j g u
      rw [(psiMA_of_fixM hp S (hψ g ((coE S e).symm u))).1 j hj, hg, hact, sub_eq_zero] at this
      exact this
    intro x
    obtain ⟨c, hc⟩ := h0 (coE S e x)
    refine (mem_fixM_iff hp S).2 ⟨c, eq_emb0A_of_psi S (fun j hjj => ?_) ?_⟩
    · have := congrArg (fun F => F (coE S e x)) (hj j hjj)
      simpa [φ] using this
    · simpa [φ] using hc
  · -- another factor: the elements acting only through `b` act trivially on `M`
    have hbt : b < (𝒜).t := hτ _ rfl
    have hrep1 : ∀ g' : (𝒜).grp, OnlyB b g' → ∀ v, (𝒜).repM g' v = v := by
      intro g' hg' v
      obtain ⟨X, rfl⟩ := (flatA I a δ t₁ t₂).surjective v
      have h1 : ∀ e', natMat 𝒜 a e' g' = 1 := by
        intro e'
        have := hg' a (Ne.symm hb)
        cases e' <;> simp [natMat, this]
      rw [adjJ_repM, h1, h1]
      simp
    -- the subgroup `{x | ψ x ∈ M^D}` is invariant
    let Kψ : AddSubgroup (Fin ((𝒜).udim (some (b, e))) → ZMod I.p) :=
      (fixM 𝒜).comap ψ
    have hKinv : ∀ (g : (𝒜).grp), ∀ x ∈ Kψ,
        (((𝒜).kerTypeRep (some (b, e)) g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x ∈ Kψ := by
      intro g x hx
      change ψ _ ∈ fixM 𝒜
      have := add_mem (hψ g x) (repM_mem_fixM 𝒜 g hx)
      rwa [sub_add_cancel] at this
    rcases W7Cogen.kerType_simple (𝒜) hJ (some (b, e)) hτ Kψ hKinv with h0 | h0
    · -- `Kψ = 0`: then `D` acts trivially on `V_b`, a contradiction
      obtain ⟨g, v, hv⟩ := kerType_nontrivial hJ hbt e
      obtain ⟨g', hg', hgg'⟩ := exists_onlyB hJ b g
      refine absurd ?_ hv
      rw [← kerTypeRep_congr e hgg']
      have hmem : (((𝒜).kerTypeRep (some (b, e)) g' : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v - v
          ∈ Kψ := by
        change ψ _ ∈ fixM 𝒜
        rw [map_sub]
        have := hψ g' v
        rwa [hrep1 g' hg'] at this
      rw [h0, AddSubgroup.mem_bot, sub_eq_zero] at hmem
      exact hmem
    · intro x
      have : x ∈ Kψ := by rw [h0]; trivial
      exact this

end GroupIso.W20CogenSL
