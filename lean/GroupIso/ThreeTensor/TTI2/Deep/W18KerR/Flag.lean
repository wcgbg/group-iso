import GroupIso.ThreeTensor.TTI2.Deep.W18KerR.Corr
import Mathlib.Algebra.Field.ZMod

/-!
# The composition factors of the translations of a unipotent normal subgroup

The composition-factor part of `struct:flag-translations` (statement of `struct:flag-translations`;
proof in Appendix `app:preliminary-flag-translations`, `struct:flag-translations`), in a form without flags:
"Every composition factor of `E = τ(R)` occurs among those of
`⊕_a ⊕_{i<j} Hom_{F_p}(X_{a,j}, X_{a,i})`". The module part (`E` is an `F_p[G/R]`-module) is
`GroupIsoSec.struct_flag_translations`.

Setting: a group `G` acting on an `F_p`-algebra `A` through a monoid homomorphism `σ : G → A`
(for the paper, `A = ∏_a End_{F_p}(Y_a)` and `σ` the action on the spaces `Y_a`), a normal
subgroup `R`, a representation `λ` of `G` on `W`, and a map `τ : G → W` that is additive on `R`,
equivariant (`τ(g r g⁻¹) = λ_g τ(r)`) and zero on the elements of `R` acting trivially (`σ r = 1`).
The span `J = Span{σ(r) - 1 : r ∈ R}` is a subalgebra; assume it is nilpotent (`J^m = 0`; for the
paper, `J` lies in the nilpotent algebra `I` of maps lowering the flags, `struct:flag-translations`). Then every
composition factor of `Span τ(R)` is isomorphic to a composition factor of `A` under conjugation
(`conjRep p σ`): for `A = ∏_a End(Y_a)` the composition factors of the conjugation module are those
of the spaces `Hom(X_{a,j}, X_{a,i})`.

The proof is the paper's: the filtration `R_k = {r ∈ R : σ(r) - 1 ∈ J^k}` gives
`E_k = Span τ(R_k)` with `E_k / E_{k+1}` a quotient of a subquotient of `J^k / J^{k+1}`
(the correspondence `gam`: `(σ(r) - 1 + J^{k+1}, τ(r) + E_{k+1})`), and the filtration of `E`
terminates since `J^m = 0` (`eFil_eq_bot`).

* `conjRep p σ`: the conjugation representation `x ↦ σ(g) x σ(g)⁻¹` on `A`.
* `jAlg σ R`: `J`; `jAlg_mul_le`: `J J ≤ J`; `conj_mem_jPow`: `J^k` is invariant.
* `eFil σ R τ k`: `E_k`.
* `flag_translations`: the theorem.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18KerR

open GroupIso.Classical

section Flag

variable {p : ℕ} {G : Type*} [Group G] {A : Type*} [Ring A] [Algebra (ZMod p) A]
  (σ : G →* A)

/-- **The conjugation representation** `x ↦ σ(g) x σ(g⁻¹)` of `G` on `A`. -/
noncomputable def conjRep (p : ℕ) [Algebra (ZMod p) A] (σ : G →* A) :
    Representation (ZMod p) G A where
  toFun g := (LinearMap.mulLeft (ZMod p) (σ g)).comp (LinearMap.mulRight (ZMod p) (σ g⁻¹))
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp [mul_assoc]

theorem conjRep_apply (g : G) (x : A) : conjRep p σ g x = σ g * x * σ g⁻¹ := by
  simp [conjRep, mul_assoc]

theorem sigma_inv_mul (g : G) : σ g⁻¹ * σ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem sigma_mul_inv (g : G) : σ g * σ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem conjRep_mul (g : G) (x y : A) :
    conjRep p σ g (x * y) = conjRep p σ g x * conjRep p σ g y := by
  simp only [conjRep_apply]
  calc σ g * (x * y) * σ g⁻¹ = σ g * x * (σ g⁻¹ * σ g) * y * σ g⁻¹ := by
        rw [sigma_inv_mul, mul_one]; simp [mul_assoc]
    _ = σ g * x * σ g⁻¹ * (σ g * y * σ g⁻¹) := by simp [mul_assoc]

theorem conjRep_sub_one (g r : G) : conjRep p σ g (σ r - 1) = σ (g * r * g⁻¹) - 1 := by
  rw [conjRep_apply, mul_sub, sub_mul, mul_one, sigma_mul_inv, map_mul, map_mul]

/-- **The span `J = Span{σ(r) - 1 : r ∈ R}`** (inside the algebra `I` of `struct:flag-translations`). -/
noncomputable def jAlg (p : ℕ) [Algebra (ZMod p) A] (σ : G →* A) (Rs : Subgroup G) :
    Submodule (ZMod p) A :=
  Submodule.span (ZMod p) ((fun r => σ r - 1) '' (Rs : Set G))

variable {Rs : Subgroup G} {σ}

theorem sub_one_mem_jAlg {r : G} (hr : r ∈ Rs) : σ r - 1 ∈ jAlg p σ Rs :=
  Submodule.subset_span ⟨r, hr, rfl⟩

/-- `J J ≤ J`: `(σ r - 1)(σ r' - 1) = (σ(r r') - 1) - (σ r - 1) - (σ r' - 1)`. -/
theorem jAlg_mul_le : jAlg p σ Rs * jAlg p σ Rs ≤ jAlg p σ Rs := by
  rw [jAlg, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨r, hr, rfl⟩, _, ⟨r', hr', rfl⟩, rfl⟩
  have e : (σ r - 1) * (σ r' - 1) = (σ (r * r') - 1) - (σ r - 1) - (σ r' - 1) := by
    rw [map_mul]; noncomm_ring
  change (σ r - 1) * (σ r' - 1) ∈ _
  rw [e]
  exact Submodule.sub_mem _ (Submodule.sub_mem _ (sub_one_mem_jAlg (Rs.mul_mem hr hr'))
    (sub_one_mem_jAlg hr)) (sub_one_mem_jAlg hr')

theorem jPow_succ_le {n : ℕ} (hn : 1 ≤ n) : jAlg p σ Rs ^ (n + 1) ≤ jAlg p σ Rs ^ n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ, pow_succ, mul_assoc]
  exact mul_le_mul_right jAlg_mul_le _

theorem jPow_anti {n m : ℕ} (hn : 1 ≤ n) (h : n ≤ m) : jAlg p σ Rs ^ m ≤ jAlg p σ Rs ^ n := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (jPow_succ_le (le_trans hn hm)).trans ih

theorem mul_mem_jPow {k : ℕ} (hk : 1 ≤ k) {x y : A} (hx : x ∈ jAlg p σ Rs ^ k)
    (hy : y ∈ jAlg p σ Rs ^ k) : x * y ∈ jAlg p σ Rs ^ (k + 1) := by
  have h : x * y ∈ jAlg p σ Rs ^ (k + k) := by
    rw [pow_add]; exact Submodule.mul_mem_mul hx hy
  exact jPow_anti (by omega) (by omega) h

theorem conj_mem_jAlg (hRn : Rs.Normal) (g : G) {x : A} (hx : x ∈ jAlg p σ Rs) :
    conjRep p σ g x ∈ jAlg p σ Rs := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, hr, rfl⟩ := hy
    rw [conjRep_sub_one]
    exact sub_one_mem_jAlg (hRn.conj_mem r hr g)
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- **`J^k` is invariant under conjugation** (`R` is normal). -/
theorem conj_mem_jPow (hRn : Rs.Normal) (g : G) {k : ℕ} (hk : 1 ≤ k) {x : A}
    (hx : x ∈ jAlg p σ Rs ^ k) : conjRep p σ g x ∈ jAlg p σ Rs ^ k := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    rw [pow_one] at hx ⊢
    exact conj_mem_jAlg hRn g hx
  | succ k hk ih =>
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [conjRep_mul]
      exact Submodule.mul_mem_mul (ih ha) (conj_mem_jAlg hRn g hb)
    · intro a b ha hb
      rw [map_add]; exact Submodule.add_mem _ ha hb

variable {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

/-- **The filtration `E_k = Span τ(R_k)`**, `R_k = {r ∈ R : σ(r) - 1 ∈ J^k}` (`struct:flag-translations`). -/
noncomputable def eFil (p : ℕ) [Algebra (ZMod p) A] [Module (ZMod p) W] (σ : G →* A)
    (Rs : Subgroup G) (τ : G → W) (k : ℕ) : Submodule (ZMod p) W :=
  Submodule.span (ZMod p) (τ '' {r | r ∈ Rs ∧ σ r - 1 ∈ jAlg p σ Rs ^ k})

theorem gen_mem_eFil {τ : G → W} {k : ℕ} {r : G} (hr : r ∈ Rs) (hJ : σ r - 1 ∈ jAlg p σ Rs ^ k) :
    τ r ∈ eFil p σ Rs τ k :=
  Submodule.subset_span ⟨r, ⟨hr, hJ⟩, rfl⟩

theorem eFil_anti {τ : G → W} {k : ℕ} (hk : 1 ≤ k) : eFil p σ Rs τ (k + 1) ≤ eFil p σ Rs τ k := by
  rw [eFil, Submodule.span_le]
  rintro _ ⟨r, ⟨hr, hJ⟩, rfl⟩
  exact gen_mem_eFil hr (jPow_succ_le hk hJ)

/-- **The translation of the identity vanishes.** -/
theorem tau_one {τ : G → W} (hadd : ∀ r ∈ Rs, ∀ r' ∈ Rs, τ (r * r') = τ r + τ r') : τ 1 = 0 := by
  have e := hadd 1 Rs.one_mem 1 Rs.one_mem
  rw [mul_one] at e
  have : τ 1 + τ 1 - τ 1 = τ 1 - τ 1 := by rw [← e]
  simpa using this

theorem eFil_inv {lam : Representation (ZMod p) G W} {τ : G → W} (hRn : Rs.Normal)
    (hconj : ∀ g, ∀ r ∈ Rs, τ (g * r * g⁻¹) = lam g (τ r)) {k : ℕ} (hk : 1 ≤ k) (g : G) :
    ∀ y ∈ eFil p σ Rs τ k, lam g y ∈ eFil p σ Rs τ k := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, ⟨hr, hJ⟩, rfl⟩ := hy
    rw [← hconj g r hr]
    refine gen_mem_eFil (hRn.conj_mem r hr g) ?_
    rw [← conjRep_sub_one (p := p)]
    exact conj_mem_jPow hRn g hk hJ
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- **The translations of `R` composed: the composition factors of `Span τ(R)` occur in the
conjugation module `A`** (the composition-factor part of `struct:flag-translations`, proof of `struct:flag-translations`, without flags; see the module docstring). -/
theorem flag_translations [Fact p.Prime] {lam : Representation (ZMod p) G W} {τ : G → W}
    (hRn : Rs.Normal)
    (hadd : ∀ r ∈ Rs, ∀ r' ∈ Rs, τ (r * r') = τ r + τ r')
    (hconj : ∀ g, ∀ r ∈ Rs, τ (g * r * g⁻¹) = lam g (τ r))
    (hker : ∀ r ∈ Rs, σ r = 1 → τ r = 0) (hnil : ∃ m, jAlg p σ Rs ^ m = ⊥)
    {N P : Submodule (ZMod p) W} (hs : IsSimpleSubquot lam N P)
    (hN : N ≤ Submodule.span (ZMod p) (τ '' (Rs : Set G))) :
    ∃ N' P' : Submodule (ZMod p) A, IsSimpleSubquot (conjRep p σ) N' P' ∧
      SubquotIso (k := ZMod p) (W' := A) lam N P (conjRep p σ) N' P' := by
  obtain ⟨m, hm⟩ := hnil
  -- the filtration `E i = E_{i+1}` of `Span τ(R)`
  let E : ℕ → Submodule (ZMod p) W := fun i => eFil p σ Rs τ (i + 1)
  have hEinv : ∀ i g, ∀ x ∈ E i, lam g x ∈ E i := fun i g =>
    eFil_inv hRn hconj (by omega) g
  have hanti : ∀ i, E (i + 1) ≤ E i := fun i => eFil_anti (by omega)
  have hEm : E m = ⊥ := by
    change eFil p σ Rs τ (m + 1) = ⊥
    rw [eq_bot_iff, eFil, Submodule.span_le]
    rintro _ ⟨r, ⟨hr, hJ⟩, rfl⟩
    rw [pow_succ, hm, Submodule.bot_mul, Submodule.mem_bot, sub_eq_zero] at hJ
    rw [SetLike.mem_coe, Submodule.mem_bot]
    exact hker r hr hJ
  have hN0 : N ≤ E 0 := by
    refine hN.trans ?_
    change _ ≤ eFil p σ Rs τ (0 + 1)
    rw [Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    exact gen_mem_eFil hr (by rw [zero_add, pow_one]; exact sub_one_mem_jAlg hr)
  obtain ⟨i, N₁, P₁, hs₁, hiso₁, hP₁, hN₁⟩ := exists_layer E hEinv hanti hEm hs hN0
  -- the correspondence `(σ(r) - 1 + J^{k+1}, τ(r) + E_{k+1})` for `k = i + 1`
  set k := i + 1 with hkdef
  have hk : 1 ≤ k := by omega
  let C : Set (A × W) := {v | ∃ r ∈ Rs, σ r - 1 ∈ jAlg p σ Rs ^ k ∧
    v.1 - (σ r - 1) ∈ jAlg p σ Rs ^ (k + 1) ∧ v.2 - τ r ∈ eFil p σ Rs τ (k + 1)}
  have hC0 : (0 : A × W) ∈ C :=
    ⟨1, Rs.one_mem, by simp, by simp, by simp [tau_one hadd]⟩
  have hCadd : ∀ v w, v ∈ C → w ∈ C → v + w ∈ C := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨r, hr, hJ, hx, hy⟩ ⟨r', hr', hJ', hx', hy'⟩
    have hprod : (σ r - 1) * (σ r' - 1) ∈ jAlg p σ Rs ^ (k + 1) := mul_mem_jPow hk hJ hJ'
    have e : σ (r * r') - 1 = (σ r - 1) + (σ r' - 1) + (σ r - 1) * (σ r' - 1) := by
      rw [map_mul]; noncomm_ring
    refine ⟨r * r', Rs.mul_mem hr hr', ?_, ?_, ?_⟩
    · rw [e]
      exact Submodule.add_mem _ (Submodule.add_mem _ hJ hJ') (jPow_succ_le hk hprod)
    · have e2 : (x + x') - (σ (r * r') - 1) =
          (x - (σ r - 1)) + (x' - (σ r' - 1)) - (σ r - 1) * (σ r' - 1) := by
        rw [e]; abel
      simp only [Prod.fst_add]
      rw [e2]
      exact Submodule.sub_mem _ (Submodule.add_mem _ hx hx') hprod
    · have e2 : (y + y') - τ (r * r') = (y - τ r) + (y' - τ r') := by
        rw [hadd r hr r' hr']; abel
      simp only [Prod.snd_add]
      rw [e2]
      exact Submodule.add_mem _ hy hy'
  have hCnsmul : ∀ n : ℕ, ∀ v ∈ C, n • v ∈ C := by
    intro n v hv
    induction n with
    | zero => simpa using hC0
    | succ n ih => rw [succ_nsmul]; exact hCadd _ _ ih hv
  let Γ : Submodule (ZMod p) (A × W) :=
    { carrier := C
      add_mem' := fun {v w} hv hw => hCadd v w hv hw
      zero_mem' := hC0
      smul_mem' := fun c v hv => by
        have e : c • v = c.val • v := by
          conv_lhs => rw [← ZMod.natCast_zmod_val c]
          exact Nat.cast_smul_eq_nsmul (ZMod p) c.val v
        rw [e]
        exact hCnsmul _ v hv }
  have hΓ : ∀ g, ∀ v ∈ Γ, (conjRep p σ g v.1, lam g v.2) ∈ Γ := by
    rintro g ⟨x, y⟩ ⟨r, hr, hJ, hx, hy⟩
    refine ⟨g * r * g⁻¹, hRn.conj_mem r hr g, ?_, ?_, ?_⟩
    · rw [← conjRep_sub_one (p := p)]; exact conj_mem_jPow hRn g hk hJ
    · rw [← conjRep_sub_one (p := p), ← map_sub]; exact conj_mem_jPow hRn g (by omega) hx
    · rw [hconj g r hr, ← map_sub]; exact eFil_inv hRn hconj (by omega) g _ hy
  have hsurj : ∀ y ∈ eFil p σ Rs τ k, ∃ x, (x, y) ∈ Γ := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, ⟨hr, hJ⟩, rfl⟩ := hy
      exact ⟨σ r - 1, r, hr, hJ, by simp, by simp⟩
    | zero => exact ⟨0, hC0⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx⟩ := ha
      obtain ⟨x', hx'⟩ := hb
      exact ⟨x + x', Γ.add_mem hx hx'⟩
    | smul c a _ ha =>
      obtain ⟨x, hx⟩ := ha
      exact ⟨c • x, Γ.smul_mem c hx⟩
  have hker' : ∀ y, ((0 : A), y) ∈ Γ → y ∈ eFil p σ Rs τ (k + 1) := by
    rintro y ⟨r, hr, -, hx, hy⟩
    have hJ' : σ r - 1 ∈ jAlg p σ Rs ^ (k + 1) := by
      have := Submodule.neg_mem _ hx
      simpa using this
    have e : y = (y - τ r) + τ r := by abel
    rw [e]
    exact Submodule.add_mem _ hy (gen_mem_eFil hr hJ')
  obtain ⟨hs₂, hiso₂⟩ := simple_of_corr (ρ' := conjRep p σ) Γ hΓ hsurj hker' hs₁ hN₁ hP₁
  exact ⟨_, _, hs₂, subquotIso_trans hs.invN hs₁.invN hiso₁ hiso₂⟩

end Flag

end GroupIso.W18KerR
