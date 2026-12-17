import GroupIso.F1Flags.FlagBlocks

/-!
# `struct:flag-translations`: the composition factors in the paper's form

`struct:flag-translations` (statement), `struct:flag-translations` (proof). The setting (`quadratic:flag-kernels`):
`G ≤ ∏_a GL(Y_a)` with invariant flags `0 = Y_{a,0} < ⋯ < Y_{a,ℓ_a} = Y_a`, grades
`X_{a,i} = Y_{a,i}/Y_{a,i-1}`, `λ_gr(h) = (h_{a,i})_{a,i}` and `R = ker λ_gr`; an affine action
`L_g w + c_g` on `W` with `L_r = 1` for `r ∈ R`, and `τ(r) = c_r`, `E = τ(R)`.

* `kerGr`: `R = ker λ_gr`, a normal subgroup (`kerGr_normal`); `mem_kerGr_iff`: `r ∈ R` exactly
  when `r` acts trivially on every grade `X_{a,i}` (`Xrep`).
* `struct_flag_translations_factors`: every composition factor of `E` occurs among those of
  `⊕_a ⊕_{1 ≤ i < j ≤ ℓ_a} Hom(X_{a,j}, X_{a,i})` with the action `f ↦ h_{a,i} f h_{a,j}⁻¹`:
  every simple subquotient of `E` is isomorphic to a simple subquotient of one block
  `Hom(X_{a,j}, X_{a,i})` with `i < j`. (By the Jordan–Hölder theorem the simple subquotients of a
  finite module are its composition factors, and those of a direct sum are those of the summands.)
  It holds for every normal subgroup `R ≤ ker λ_gr`; `struct_flag_translations_factors_kerGr` is the
  paper's case `R = ker λ_gr`.

The first clause (`E` is an `F_p[G/R]`-module) is `struct_flag_translations`
(`Prelim/PrelimRest.lean`). -/

namespace GroupIso.GroupIsoSec

open GroupIso.Classical GroupIso.W18KerR GroupIso.F1Flags

section FlagFactors

variable {p : ℕ} {G : Type*} [Group G] {ι : Type*} {Y : ι → Type*}
  [∀ a, AddCommGroup (Y a)] [∀ a, Module (ZMod p) (Y a)]
  {ρ : ∀ a, Representation (ZMod p) G (Y a)} {F : ∀ a, ℕ → Submodule (ZMod p) (Y a)}

variable (ρ F) in
/-- **`R = ker λ_gr`** (`quadratic:flag-kernels`): the elements acting trivially on every grade
`X_{a,i+1} = Y_{a,i+1}/Y_{a,i}`. -/
def kerGr (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) : Subgroup G where
  carrier := {g | ∀ a i, ∀ y ∈ F a (i + 1), ρ a g y - y ∈ F a i}
  one_mem' a i y _ := by simp
  mul_mem' {g h} hg hh a i y hy := by
    have e : ρ a (g * h) y - y = ρ a g (ρ a h y - y) + (ρ a g y - y) := by
      rw [map_mul, mul_apply_eq_comp, map_sub]; abel
    rw [e]
    exact Submodule.add_mem _ (hinv a i g _ (hh a i y hy)) (hg a i y hy)
  inv_mem' {g} hg a i y hy := by
    have hz := hg a i _ (hinv a (i + 1) g⁻¹ y hy)
    have e : ρ a g⁻¹ y - y = -(ρ a g (ρ a g⁻¹ y) - ρ a g⁻¹ y) := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      abel
    rw [e]
    exact Submodule.neg_mem _ hz

theorem kerGr_normal (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) : (kerGr ρ F hinv).Normal :=
  ⟨fun r hr g a i y hy => by
    have hy' : ρ a g (ρ a g⁻¹ y) = y := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have e : ρ a (g * r * g⁻¹) y - y = ρ a g (ρ a r (ρ a g⁻¹ y) - ρ a g⁻¹ y) := by
      rw [map_sub, hy', map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    rw [e]
    exact hinv a i g _ (hr a i _ (hinv a (i + 1) g⁻¹ y hy))⟩

/-- `r ∈ ker λ_gr` exactly when `r` acts trivially on every grade `X_{a,i}`, `i ≥ 1`. -/
theorem mem_kerGr_iff (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) (g : G) :
    g ∈ kerGr ρ F hinv ↔ ∀ a i, 1 ≤ i → Xrep ρ F hinv a i g = 1 := by
  constructor
  · intro hg a i hi
    refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, one_apply_eq_self]
    rw [Xrep_mk, Submodule.Quotient.eq]
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact hg a i' y y.2
  · intro hg a i y hy
    have := LinearMap.congr_fun (hg a (i + 1) (by omega)) (Submodule.Quotient.mk ⟨y, hy⟩)
    rw [Xrep_mk, one_apply_eq_self, Submodule.Quotient.eq] at this
    exact this

/-- **`struct:flag-translations`** (proof of `struct:flag-translations`), the composition factors:
"Every composition factor of `E` occurs among those of `⊕_a ⊕_{1 ≤ i < j ≤ ℓ_a}
Hom_{F_p}(X_{a,j}, X_{a,i})`", with `G/R` acting on `Hom(X_{a,j}, X_{a,i})` by
`f ↦ h_{a,i} f h_{a,j}⁻¹` (`homRep`).

Hypotheses: `G` acts faithfully on the spaces `Y_a` (`G ≤ ∏_a GL(Y_a)`), with invariant flags
`0 = F a 0 ≤ ⋯ ≤ F a (ℓ a) = Y_a`; `c` is a 1-cocycle for `L`; `R` is a normal subgroup contained
in `ker λ_gr` (`R = ker λ_gr` in the paper, `struct_flag_translations_factors_kerGr`) on which `L`
is trivial. Conclusion: every simple subquotient `N/P` of `E = Span τ(R)` is isomorphic to a
simple subquotient of a block `Hom(X_{a,j}, X_{a,i})` with `1 ≤ i < j ≤ ℓ_a`.

The proof is the paper's: `R_k = R ∩ (1 + I^k)` places the factors of `E` in the grades of the
nilpotent algebra `I` (`W18KerR.flag_translations`, in the located form
`F1Flags.flag_translations_loc`), and the grades `I^d / I^{d+1}` split into the blocks
`Hom(X_{a,i+d}, X_{a,i})` (`F1Flags.block_of_Ifilt`). -/
theorem struct_flag_translations_factors [Fact p.Prime] [Fintype ι] {ℓ : ι → ℕ}
    (hmono : ∀ a, Monotone (F a)) (hF0 : ∀ a, F a 0 = ⊥) (hFℓ : ∀ a, F a (ℓ a) = ⊤)
    (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) (hfaith : ∀ g, (∀ a, ρ a g = 1) → g = 1)
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W] {L : Representation (ZMod p) G W}
    {c : G → W} (hc : AffCocycle L c) {Rs : Subgroup G} (hRn : Rs.Normal)
    (hR : Rs ≤ kerGr ρ F hinv) (hlin : ∀ r ∈ Rs, L r = 1)
    {N P : Submodule (ZMod p) W} (hs : IsSimpleSubquot L N P)
    (hN : N ≤ Submodule.span (ZMod p) (c '' (Rs : Set G))) :
    ∃ a i j, 1 ≤ i ∧ i < j ∧ j ≤ ℓ a ∧
      ∃ N' P' : Submodule (ZMod p) (grQ F a j →ₗ[ZMod p] grQ F a i),
        IsSimpleSubquot (homRep ρ F hinv a i j) N' P' ∧
          SubquotIso L N P (homRep ρ F hinv a i j) N' P' := by
  -- the hypotheses of `flag_translations` for `σ = (ρ_a)_a` and `τ = c`
  have hadd : ∀ r ∈ Rs, ∀ r' ∈ Rs, c (r * r') = c r + c r' := fun r hr r' _ => by
    rw [hc r r', hlin r hr, one_apply_eq_self]
  have hconj : ∀ g, ∀ r ∈ Rs, c (g * r * g⁻¹) = L g (c r) := fun g r hr => by
    have h0 : c g + L g (c g⁻¹) = 0 := by rw [← hc, mul_inv_cancel, hc.map_one]
    rw [hc, hc g r, map_mul, mul_apply_eq_comp, hlin r hr, one_apply_eq_self]
    calc c g + L g (c r) + L g (c g⁻¹) = L g (c r) + (c g + L g (c g⁻¹)) := by abel
      _ = L g (c r) := by rw [h0, add_zero]
  have hker : ∀ r ∈ Rs, sigmaY ρ r = 1 → c r = 0 := fun r _ h1 => by
    have : r = 1 := hfaith r fun a => congrFun h1 a
    rw [this, hc.map_one]
  have hJ : jAlg p (sigmaY ρ) Rs ≤ Ifilt F 1 := by
    rw [jAlg, Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩ a i x hx
    change ρ a r x - x ∈ F a (i - 1)
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [hF0 a, Submodule.mem_bot] at hx
      simp [hx, hF0 a]
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simpa using hR hr a i' x hx
  have hJpow : ∀ n, 1 ≤ n → jAlg p (sigmaY ρ) Rs ^ n ≤ Ifilt F n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [pow_one]; exact hJ
    | succ n hn ih =>
      rw [pow_succ, Submodule.mul_le]
      intro x hx y hy a
      exact flagFilt_mul (ih hx a) (hJ hy a)
  have hnil : ∃ m, jAlg p (sigmaY ρ) Rs ^ m = ⊥ :=
    ⟨(Finset.univ : Finset ι).sup ℓ + 1, eq_bot_iff.2 ((hJpow _ (by omega)).trans
      (Ifilt_eq_bot hF0 hFℓ).le)⟩
  obtain ⟨N₁, P₁, hs₁, hiso₁, hN₁⟩ :=
    flag_translations_loc (σ := sigmaY ρ) hRn hadd hconj hker hnil hs hN
  obtain ⟨a, i, j, hi, hij, hj, N₂, P₂, hs₂, hiso₂⟩ :=
    block_of_Ifilt hmono hF0 hFℓ hinv hs₁ (hN₁.trans hJ)
  exact ⟨a, i, j, hi, hij, hj, N₂, P₂, hs₂, subquotIso_trans hs.invN hs₁.invN hiso₁ hiso₂⟩

/-- **`struct:flag-translations`**, the composition factors for the paper's
`R = ker λ_gr` (`kerGr`): every simple subquotient of `E = Span τ(R)` is isomorphic to a simple
subquotient of a block `Hom(X_{a,j}, X_{a,i})`, `1 ≤ i < j ≤ ℓ_a`, with the action
`f ↦ h_{a,i} f h_{a,j}⁻¹`. -/
theorem struct_flag_translations_factors_kerGr [Fact p.Prime] [Fintype ι] {ℓ : ι → ℕ}
    (hmono : ∀ a, Monotone (F a)) (hF0 : ∀ a, F a 0 = ⊥) (hFℓ : ∀ a, F a (ℓ a) = ⊤)
    (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) (hfaith : ∀ g, (∀ a, ρ a g = 1) → g = 1)
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W] {L : Representation (ZMod p) G W}
    {c : G → W} (hc : AffCocycle L c) (hlin : ∀ r ∈ kerGr ρ F hinv, L r = 1)
    {N P : Submodule (ZMod p) W} (hs : IsSimpleSubquot L N P)
    (hN : N ≤ Submodule.span (ZMod p) (c '' (kerGr ρ F hinv : Set G))) :
    ∃ a i j, 1 ≤ i ∧ i < j ∧ j ≤ ℓ a ∧
      ∃ N' P' : Submodule (ZMod p) (grQ F a j →ₗ[ZMod p] grQ F a i),
        IsSimpleSubquot (homRep ρ F hinv a i j) N' P' ∧
          SubquotIso L N P (homRep ρ F hinv a i j) N' P' :=
  struct_flag_translations_factors hmono hF0 hFℓ hinv hfaith hc (kerGr_normal hinv) le_rfl hlin
    hs hN

end FlagFactors

end GroupIso.GroupIsoSec
