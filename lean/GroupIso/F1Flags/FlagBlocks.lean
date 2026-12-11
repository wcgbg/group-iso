import GroupIso.ThreeTensor.TTI2.Deep.W18KerR.Flag
import GroupIso.Prelim.PrelimRest

/-!
# Composition factors of the flag algebra: the blocks `Hom(X_{a,j}, X_{a,i})`, `i < j`

Helpers for the composition-factor clause of `struct:flag-translations` (proof in Appendix A, `struct:flag-translations`), in the paper's form: every composition factor of `E = τ(R)`
occurs among those of `⊕_a ⊕_{1 ≤ i < j ≤ ℓ_a} Hom(X_{a,j}, X_{a,i})`, with `G/R` acting by
`f ↦ h_{a,i} f h_{a,j}^{-1}`.

`GroupIso.W18KerR.flag_translations` places each composition factor of `E` in the conjugation
module `A = ∏_a End(Y_a)`, through the filtration `R_k = R ∩ (1 + J^k)` of the paper. Here:

* `exists_layer_le`: `W18KerR.exists_layer` for a filtration ending inside the denominator.
* `flag_translations_loc`: `W18KerR.flag_translations` with the location of the factor recorded:
  it is a subquotient of `J = Span{σ(r) - 1 : r ∈ R}`.
* `grQ F a i = X_{a,i} = Y_{a,i}/Y_{a,i-1}`, with the induced representation `Xrep`, and
  `homRep a i j` on `Hom(X_{a,j}, X_{a,i})` (`Representation.linHom`, `f ↦ h_{a,i} f h_{a,j}⁻¹`).
* `Ifilt F n`: the maps lowering every flag by `n` steps (the `I^n` of the proof, `struct:flag-translations`, as `flagFilt`), and `block_of_Ifilt`: every simple subquotient of the conjugation
  module lying in `I = Ifilt F 1` is isomorphic to a simple subquotient of one block
  `Hom(X_{a,j}, X_{a,i})` with `1 ≤ i < j ≤ ℓ_a`. The proof filters `I` by the levels `I^d`
  (`struct:flag-translations`), then each level by components `a` and by the blocks `(i, i + d)`, whose
  grade maps `f ↦ (X_{a,i+d} → X_{a,i})` are equivariant.

Not numbered environments; all proved.
-/

namespace GroupIso.F1Flags

open GroupIso.Classical GroupIso.W18KerR GroupIso.GroupIsoSec

/-! ### Layers of a filtration ending inside the denominator -/

section Layer

variable {k G : Type*} [Field k] [Group G] {W : Type*} [AddCommGroup W] [Module k W]

/-- **A simple subquotient inside a finite filtration lies in one layer**, for a filtration
`E 0 ≥ E 1 ≥ ⋯` whose term `E m` meets `N` inside `P` (`W18KerR.exists_layer` has `E m = 0`). -/
theorem exists_layer_le {ρ : Representation k G W} (E : ℕ → Submodule k W)
    (hEinv : ∀ i g, ∀ x ∈ E i, ρ g x ∈ E i) (hanti : ∀ i, E (i + 1) ≤ E i) {m : ℕ}
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hN : N ≤ E 0) (hm : N ⊓ E m ≤ P) :
    ∃ i, ∃ N' P' : Submodule k W, IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N P ρ N' P' ∧
      E (i + 1) ≤ P' ∧ N' ≤ E i := by
  let S : ℕ → Submodule k W := fun i => (N ⊓ E i) ⊔ P
  have hSinv : ∀ i g, ∀ x ∈ S i, ρ g x ∈ S i := by
    intro i g x hx
    obtain ⟨u, hu, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup ⟨hs.invN g u hu.1, hEinv i g u hu.2⟩ (hs.invP g q hq)
  have hS : ∀ i, S i = P ∨ S i = N := fun i =>
    hs.simple (S i) le_sup_right (sup_le inf_le_left hs.le.le) (hSinv i)
  have hS0 : S 0 = N := by
    change (N ⊓ E 0) ⊔ P = N
    rw [inf_eq_left.2 hN]; exact sup_eq_left.2 hs.le.le
  have hSm : S m = P := by
    change (N ⊓ E m) ⊔ P = P
    exact sup_eq_right.2 hm
  have hNP : N ≠ P := ne_of_gt hs.le
  have hex : ∃ i, S (i + 1) ≠ N := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact absurd (hS0.symm.trans (h0 ▸ hSm)) hNP
    · exact ⟨m - 1, by rw [Nat.sub_add_cancel hpos, hSm]; exact hNP.symm⟩
  classical
  let i := Nat.find hex
  have hi1 : S (i + 1) = P := (hS (i + 1)).resolve_right (Nat.find_spec hex)
  have hi : S i = N := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; exact hS0
    · have := Nat.find_min hex (show i - 1 < i by omega)
      rw [Nat.sub_add_cancel hpos] at this
      exact not_not.1 this
  let Γ : Submodule k (W × W) :=
    (N ⊓ E i).map (LinearMap.prod LinearMap.id LinearMap.id) ⊔ (E (i + 1)).prod P
  have hmemΓ : ∀ v : W × W, v ∈ Γ ↔
      ∃ u ∈ N ⊓ E i, ∃ e ∈ E (i + 1), ∃ q ∈ P, v = (u + e, u + q) := by
    intro v
    constructor
    · intro hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨u, hu, rfl⟩ := ha
      exact ⟨u, hu, b.1, hb.1, b.2, hb.2, rfl⟩
    · rintro ⟨u, hu, e, he, q, hq, rfl⟩
      exact Submodule.mem_sup.2 ⟨(u, u), ⟨u, hu, rfl⟩, (e, q), ⟨he, hq⟩, rfl⟩
  have hΓ : ∀ g, ∀ v ∈ Γ, (ρ g v.1, ρ g v.2) ∈ Γ := by
    intro g v hv
    obtain ⟨u, hu, e, he, q, hq, rfl⟩ := (hmemΓ v).1 hv
    refine (hmemΓ _).2 ⟨ρ g u, ⟨hs.invN g u hu.1, hEinv i g u hu.2⟩, ρ g e,
      hEinv (i + 1) g e he, ρ g q, hs.invP g q hq, ?_⟩
    simp [map_add]
  have hsurj : ∀ y ∈ N, ∃ w, (w, y) ∈ Γ := by
    intro y hy
    rw [← hi] at hy
    obtain ⟨u, hu, q, hq, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨u, (hmemΓ _).2 ⟨u, hu, 0, (E (i + 1)).zero_mem, q, hq, by simp⟩⟩
  have hker : ∀ y, ((0 : W), y) ∈ Γ → y ∈ P := by
    intro y hy
    obtain ⟨u, hu, e, he, q, hq, h⟩ := (hmemΓ _).1 hy
    have h1 : u = -e := by
      have := congrArg Prod.fst h
      simp only at this
      rw [eq_neg_iff_add_eq_zero]; exact this.symm
    have huP : u ∈ P := by
      rw [← hi1]
      refine Submodule.mem_sup_left ⟨hu.1, ?_⟩
      rw [h1]; exact (E (i + 1)).neg_mem he
    have h2 : y = u + q := congrArg Prod.snd h
    rw [h2]; exact P.add_mem huP hq
  obtain ⟨hs', hiso⟩ := simple_of_corr (ρ' := ρ) Γ hΓ hsurj hker hs le_rfl le_rfl
  refine ⟨i, corrImg Γ N, corrImg Γ P, hs', hiso, fun e he => ?_, fun w hw => ?_⟩
  · exact mem_corrImg.2 ⟨0, P.zero_mem,
      (hmemΓ _).2 ⟨0, (N ⊓ E i).zero_mem, e, he, 0, P.zero_mem, by simp⟩⟩
  · obtain ⟨y, -, hΓ'⟩ := mem_corrImg.1 hw
    obtain ⟨u, hu, e, he, q, -, h⟩ := (hmemΓ _).1 hΓ'
    have := congrArg Prod.fst h
    simp only at this
    rw [this]
    exact (E i).add_mem hu.2 (hanti i he)

end Layer

/-! ### The located form of `W18KerR.flag_translations` -/

section Loc

variable {p : ℕ} {G : Type*} [Group G] {A : Type*} [Ring A] [Algebra (ZMod p) A]
  {σ : G →* A} {Rs : Subgroup G} {W : Type*} [AddCommGroup W] [Module (ZMod p) W]

/-- **`W18KerR.flag_translations` with the location of the factor**: every simple subquotient of
`Span τ(R)` is isomorphic to a simple subquotient `N'/P'` of the conjugation module with
`N' ≤ J = Span{σ(r) - 1 : r ∈ R}` (`struct:flag-translations`). The proof is that of
`W18KerR.flag_translations`; the correspondence there projects into `J^k ≤ J`. -/
theorem flag_translations_loc [Fact p.Prime] {lam : Representation (ZMod p) G W} {τ : G → W}
    (hRn : Rs.Normal)
    (hadd : ∀ r ∈ Rs, ∀ r' ∈ Rs, τ (r * r') = τ r + τ r')
    (hconj : ∀ g, ∀ r ∈ Rs, τ (g * r * g⁻¹) = lam g (τ r))
    (hker : ∀ r ∈ Rs, σ r = 1 → τ r = 0) (hnil : ∃ m, jAlg p σ Rs ^ m = ⊥)
    {N P : Submodule (ZMod p) W} (hs : IsSimpleSubquot lam N P)
    (hN : N ≤ Submodule.span (ZMod p) (τ '' (Rs : Set G))) :
    ∃ N' P' : Submodule (ZMod p) A, IsSimpleSubquot (conjRep p σ) N' P' ∧
      SubquotIso (k := ZMod p) (W' := A) lam N P (conjRep p σ) N' P' ∧ N' ≤ jAlg p σ Rs := by
  obtain ⟨m, hm⟩ := hnil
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
  refine ⟨_, _, hs₂, subquotIso_trans hs.invN hs₁.invN hiso₁ hiso₂, fun x hx => ?_⟩
  obtain ⟨y, -, r, hr, hJ, hx', -⟩ := mem_corrImg.1 hx
  have hxk : x ∈ jAlg p σ Rs ^ k := by
    have e : x = (x - (σ r - 1)) + (σ r - 1) := by abel
    rw [e]
    exact Submodule.add_mem _ (jPow_succ_le hk hx') hJ
  have := jPow_anti (σ := σ) (Rs := Rs) (p := p) le_rfl hk hxk
  rwa [pow_one] at this

end Loc

/-! ### The flag setting: grades, blocks and the filtration of the flag algebra -/

section Blocks

variable {p : ℕ} {G : Type*} [Group G] {ι : Type*} {Y : ι → Type*}
  [∀ a, AddCommGroup (Y a)] [∀ a, Module (ZMod p) (Y a)]
  (ρ : ∀ a, Representation (ZMod p) G (Y a)) (F : ∀ a, ℕ → Submodule (ZMod p) (Y a))

/-- The grade `X_{a,i} = Y_{a,i} / Y_{a,i-1}` of the flag on `Y_a`. -/
abbrev grQ (a : ι) (i : ℕ) : Type _ := F a i ⧸ (F a (i - 1)).comap (F a i).subtype

/-- The induced action `h ↦ h_{a,i}` of `G` on `X_{a,i}`, for invariant flags. -/
def Xrep (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) (a : ι) (i : ℕ) :
    Representation (ZMod p) G (grQ F a i) :=
  ((ρ a).subrepresentation (F a i) fun g y hy => hinv a i g y hy).quotient
    ((F a (i - 1)).comap (F a i).subtype) fun g y hy => hinv a (i - 1) g y hy

/-- The action `f ↦ h_{a,i} f h_{a,j}⁻¹` of `G` on `Hom(X_{a,j}, X_{a,i})` (`quadratic:flag-kernels`). -/
def homRep (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) (a : ι) (i j : ℕ) :
    Representation (ZMod p) G (grQ F a j →ₗ[ZMod p] grQ F a i) :=
  Representation.linHom (Xrep ρ F hinv a j) (Xrep ρ F hinv a i)

theorem Xrep_mk (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) (a : ι) (i : ℕ) (g : G)
    (y : F a i) :
    Xrep ρ F hinv a i g (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨ρ a g y, hinv a i g y y.2⟩ := rfl

/-- The joint action `σ(g) = (ρ_a(g))_a` on `A = ∏_a End(Y_a)`. -/
def sigmaY : G →* ((a : ι) → Module.End (ZMod p) (Y a)) := MonoidHom.pi fun a => ρ a

/-- `I_n`: the maps lowering every flag by `n` steps (`flagFilt`; `I_1 = I` of `struct:flag-translations`, `I^n ≤ I_n`). -/
def Ifilt (n : ℕ) : Submodule (ZMod p) ((a : ι) → Module.End (ZMod p) (Y a)) where
  carrier := {f | ∀ a, f a ∈ flagFilt (F a) n}
  add_mem' hf hg a := flagFilt_add (hf a) (hg a)
  zero_mem' a i x _ := by simp
  smul_mem' c f hf a i x hx := by
    simpa using Submodule.smul_mem _ c (hf a i x hx)

variable {ρ F}

theorem rep_mem_flagFilt0 (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) (a : ι) (g : G) :
    ρ a g ∈ flagFilt (F a) 0 := fun i x hx => by simpa using hinv a i g x hx

theorem conjRep_sigmaY_apply [Fact p.Prime] (g : G) (f : (a : ι) → Module.End (ZMod p) (Y a))
    (a : ι) (y : Y a) : conjRep p (sigmaY ρ) g f a y = ρ a g (f a (ρ a g⁻¹ y)) := by
  rw [conjRep_apply]
  rfl

theorem conj_mem_flagFilt [Fact p.Prime] (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) {n : ℕ}
    (g : G) {f : (a : ι) → Module.End (ZMod p) (Y a)} {a : ι} (hf : f a ∈ flagFilt (F a) n) :
    conjRep p (sigmaY ρ) g f a ∈ flagFilt (F a) n := by
  rw [conjRep_apply]
  exact flagFilt_conj (rep_mem_flagFilt0 hinv a g) (rep_mem_flagFilt0 hinv a g⁻¹) hf

theorem conj_mem_Ifilt [Fact p.Prime] (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i) {n : ℕ}
    (g : G) {f : (a : ι) → Module.End (ZMod p) (Y a)} (hf : f ∈ Ifilt F n) :
    conjRep p (sigmaY ρ) g f ∈ Ifilt F n := fun a => conj_mem_flagFilt hinv g (hf a)

/-- Monotone flags ending at `⊤` stay at `⊤`. -/
theorem flag_top {ℓ : ι → ℕ} (hmono : ∀ a, Monotone (F a)) (hFℓ : ∀ a, F a (ℓ a) = ⊤) {a : ι}
    {i : ℕ} (hi : ℓ a ≤ i) : F a i = ⊤ :=
  eq_top_iff.2 ((hFℓ a).symm.le.trans (hmono a hi))

/-- The grade map of the block `(a, i, j)`: a map `f` with `f(Y_{a,j}) ⊆ Y_{a,i}` and
`f(Y_{a,j-1}) ⊆ Y_{a,i-1}` induces `X_{a,j} → X_{a,i}`. -/
def grMap (a : ι) (i j : ℕ) (f : Module.End (ZMod p) (Y a)) (h1 : ∀ y ∈ F a j, f y ∈ F a i)
    (h2 : ∀ y ∈ F a (j - 1), f y ∈ F a (i - 1)) : grQ F a j →ₗ[ZMod p] grQ F a i :=
  Submodule.mapQ _ _ (f.restrict h1) fun y hy => h2 y hy

/-- The grade map on a subspace `S` of `A` on which it is defined, as a linear map. -/
def grLin (a : ι) (i j : ℕ) (S : Submodule (ZMod p) ((b : ι) → Module.End (ZMod p) (Y b)))
    (h1 : ∀ f ∈ S, ∀ y ∈ F a j, f a y ∈ F a i)
    (h2 : ∀ f ∈ S, ∀ y ∈ F a (j - 1), f a y ∈ F a (i - 1)) :
    S →ₗ[ZMod p] (grQ F a j →ₗ[ZMod p] grQ F a i) where
  toFun f := grMap a i j (f.1 a) (h1 f.1 f.2) (h2 f.1 f.2)
  map_add' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)
  map_smul' _ _ := Submodule.linearMap_qext _ (LinearMap.ext fun _ => rfl)

theorem grLin_mk (a : ι) (i j : ℕ) (S : Submodule (ZMod p) ((b : ι) → Module.End (ZMod p) (Y b)))
    (h1 : ∀ f ∈ S, ∀ y ∈ F a j, f a y ∈ F a i)
    (h2 : ∀ f ∈ S, ∀ y ∈ F a (j - 1), f a y ∈ F a (i - 1)) (f : S) (y : F a j) :
    grLin a i j S h1 h2 f (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨f.1 a y, h1 f.1 f.2 y y.2⟩ := rfl

/-! ### Stage 3: the blocks `(i, i + d)` of one component -/

section Stage3

variable [Fact p.Prime] {ℓ : ι → ℕ} (hmono : ∀ a, Monotone (F a)) (hF0 : ∀ a, F a 0 = ⊥)
  (hFℓ : ∀ a, F a (ℓ a) = ⊤) (hinv : ∀ a i g, ∀ y ∈ F a i, ρ a g y ∈ F a i)

/-- The subspaces of the last stage: `f ∈ Ebase` with `f(Y_{a,i'+1+d}) ⊆ Y_{a,i'}` for `i' < m`. -/
def eStage (a : ι) (d : ℕ) (Ebase : Submodule (ZMod p) ((b : ι) → Module.End (ZMod p) (Y b)))
    (m : ℕ) : Submodule (ZMod p) ((b : ι) → Module.End (ZMod p) (Y b)) where
  carrier := {f | f ∈ Ebase ∧ ∀ i' < m, ∀ y ∈ F a (i' + 1 + d), f a y ∈ F a i'}
  add_mem' hf hg := ⟨Ebase.add_mem hf.1 hg.1, fun i' hi y hy => by
    simpa using Submodule.add_mem _ (hf.2 i' hi y hy) (hg.2 i' hi y hy)⟩
  zero_mem' := ⟨Ebase.zero_mem, fun i' _ y _ => by simp⟩
  smul_mem' c f hf := ⟨Ebase.smul_mem c hf.1, fun i' hi y hy => by
    simpa using Submodule.smul_mem _ c (hf.2 i' hi y hy)⟩

include hmono hFℓ hinv in
/-- **Stage 3.** Let `Enext ≤ Ebase ≤ I_d` (`d ≥ 1`) be invariant, and let every `f ∈ Ebase` whose
component at `a` lies in `I_{d+1}` lie in `Enext`. A simple subquotient between `Enext` and
`Ebase` is isomorphic to a simple subquotient of a block `Hom(X_{a,j}, X_{a,i})`, `j = i + d`. -/
theorem stage3 (a : ι) {d : ℕ} (hd : 1 ≤ d)
    {Ebase Enext : Submodule (ZMod p) ((b : ι) → Module.End (ZMod p) (Y b))}
    (hbase : Ebase ≤ Ifilt F d) (hbinv : ∀ g, ∀ f ∈ Ebase, conjRep p (sigmaY ρ) g f ∈ Ebase)
    (hnext : ∀ f ∈ Ebase, f a ∈ flagFilt (F a) (d + 1) → f ∈ Enext)
    {N P : Submodule (ZMod p) ((b : ι) → Module.End (ZMod p) (Y b))}
    (hs : IsSimpleSubquot (conjRep p (sigmaY ρ)) N P) (hN : N ≤ Ebase) (hP : Enext ≤ P) :
    ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ ℓ a ∧ ∃ N' P' : Submodule (ZMod p) (grQ F a j →ₗ[ZMod p] grQ F a i),
      IsSimpleSubquot (homRep ρ F hinv a i j) N' P' ∧
        SubquotIso (conjRep p (sigmaY ρ)) N P (homRep ρ F hinv a i j) N' P' := by
  let E := eStage (F := F) a d Ebase
  have hEinv : ∀ m g, ∀ f ∈ E m, conjRep p (sigmaY ρ) g f ∈ E m := by
    rintro m g f ⟨hf, hc⟩
    refine ⟨hbinv g f hf, fun i' hi y hy => ?_⟩
    rw [conjRep_sigmaY_apply]
    exact hinv a i' g _ (hc i' hi _ (hinv a _ g⁻¹ y hy))
  have hanti : ∀ m, E (m + 1) ≤ E m := fun m f hf => ⟨hf.1, fun i' hi => hf.2 i' (by omega)⟩
  have hN0 : N ≤ E 0 := fun f hf => ⟨hN hf, fun i' hi => absurd hi (Nat.not_lt_zero _)⟩
  have hm : N ⊓ E (ℓ a) ≤ P := by
    rintro f ⟨-, hf, hc⟩
    refine hP (hnext f hf fun i x hx => ?_)
    rcases Nat.lt_or_ge i (d + 1) with hi | hi
    · have := hbase hf a i x hx
      rwa [show i - d = 0 by omega, ← show i - (d + 1) = 0 by omega] at this
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 + d := ⟨i - d - 1, by omega⟩
      rw [show i' + 1 + d - (d + 1) = i' by omega]
      rcases Nat.lt_or_ge i' (ℓ a) with hl | hl
      · exact hc i' hl x hx
      · rw [flag_top hmono hFℓ hl]; trivial
  obtain ⟨i', N₁, P₁, hs₁, hiso₁, hP₁, hN₁⟩ := exists_layer_le E hEinv hanti hs hN0 hm
  -- the layer is a genuine block
  have hj : i' + 1 + d ≤ ℓ a := by
    by_contra hcon
    have hle : E i' ≤ E (i' + 1) := by
      rintro f ⟨hf, hc⟩
      refine ⟨hf, fun i'' hi y hy => ?_⟩
      rcases Nat.lt_or_ge i'' i' with h | h
      · exact hc i'' h y hy
      · have hii : i'' = i' := by omega
        subst hii
        rw [flag_top hmono hFℓ (show ℓ a ≤ i'' + 1 + d by omega)] at hy
        rw [← hFℓ a] at hy
        exact hmono a (show ℓ a - d ≤ i'' by omega) (hbase hf a (ℓ a) y hy)
    exact absurd ((hN₁.trans hle).trans hP₁) (not_le_of_gt hs₁.le)
  -- the grade map of the block `(i' + 1, i' + 1 + d)` on `E i'`
  have h1 : ∀ f ∈ E i', ∀ y ∈ F a (i' + 1 + d), f a y ∈ F a (i' + 1) := fun f hf y hy => by
    have := hbase hf.1 a _ y hy
    rwa [show i' + 1 + d - d = i' + 1 by omega] at this
  have h2 : ∀ f ∈ E i', ∀ y ∈ F a (i' + 1 + d - 1), f a y ∈ F a (i' + 1 - 1) := fun f hf y hy => by
    have := hbase hf.1 a _ y hy
    rwa [show i' + 1 + d - 1 - d = i' + 1 - 1 by omega] at this
  let gr := grLin a (i' + 1) (i' + 1 + d) (E i') h1 h2
  let Γ : Submodule (ZMod p) ((grQ F a (i' + 1 + d) →ₗ[ZMod p] grQ F a (i' + 1)) ×
      ((b : ι) → Module.End (ZMod p) (Y b))) :=
    LinearMap.range (gr.prod (E i').subtype)
  have hgr : ∀ g (f : E i'), gr ⟨conjRep p (sigmaY ρ) g f.1, hEinv i' g f.1 f.2⟩ =
      homRep ρ F hinv a (i' + 1) (i' + 1 + d) g (gr f) := by
    intro g f
    refine Submodule.linearMap_qext _ (LinearMap.ext fun y => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [homRep, Representation.linHom_apply]
    simp only [LinearMap.comp_apply]
    rw [Xrep_mk, grLin_mk, grLin_mk, Xrep_mk]
    congr 1
  have hΓ : ∀ g, ∀ v ∈ Γ, (homRep ρ F hinv a (i' + 1) (i' + 1 + d) g v.1,
      conjRep p (sigmaY ρ) g v.2) ∈ Γ := by
    rintro g _ ⟨f, rfl⟩
    refine ⟨⟨_, hEinv i' g f.1 f.2⟩, ?_⟩
    simp only [LinearMap.prod_apply, Function.prod, Submodule.subtype_apply]
    rw [hgr]
  have hsurj : ∀ y ∈ E i', ∃ m, (m, y) ∈ Γ := fun y hy => ⟨gr ⟨y, hy⟩, ⟨y, hy⟩, rfl⟩
  have hker : ∀ y, ((0 : grQ F a (i' + 1 + d) →ₗ[ZMod p] grQ F a (i' + 1)), y) ∈ Γ →
      y ∈ E (i' + 1) := by
    rintro y ⟨f, hf⟩
    simp only [LinearMap.prod_apply, Function.prod, Submodule.subtype_apply, Prod.mk.injEq] at hf
    obtain ⟨hf0, rfl⟩ := hf
    refine ⟨f.2.1, fun i'' hi z hz => ?_⟩
    rcases Nat.lt_or_ge i'' i' with h | h
    · exact f.2.2 i'' h z hz
    · have hii : i'' = i' := by omega
      subst hii
      have := LinearMap.congr_fun hf0 (Submodule.Quotient.mk ⟨z, hz⟩)
      rw [grLin_mk, LinearMap.zero_apply, Submodule.Quotient.mk_eq_zero] at this
      simpa using this
  obtain ⟨hs₂, hiso₂⟩ := simple_of_corr (ρ' := homRep ρ F hinv a (i' + 1) (i' + 1 + d)) Γ hΓ
    hsurj hker hs₁ hN₁ hP₁
  exact ⟨i' + 1, i' + 1 + d, by omega, by omega, hj, _, _, hs₂,
    subquotIso_trans hs.invN hs₁.invN hiso₁ hiso₂⟩

/-- The subspaces of the second stage: `f ∈ I_d` whose components at the first `t` listed indices
lie in `I_{d+1}`. -/
def eComp (l : List ι) (d t : ℕ) : Submodule (ZMod p) ((b : ι) → Module.End (ZMod p) (Y b)) where
  carrier := {f | f ∈ Ifilt F d ∧ ∀ b ∈ l.take t, f b ∈ flagFilt (F b) (d + 1)}
  add_mem' hf hg :=
    ⟨(Ifilt F d).add_mem hf.1 hg.1, fun b hb => flagFilt_add (hf.2 b hb) (hg.2 b hb)⟩
  zero_mem' := ⟨(Ifilt F d).zero_mem, fun b _ i x _ => by simp⟩
  smul_mem' c f hf := ⟨(Ifilt F d).smul_mem c hf.1, fun b hb i x hx => by
    simpa using Submodule.smul_mem _ c (hf.2 b hb i x hx)⟩

include hmono hFℓ hinv in
/-- **Stage 2.** A simple subquotient between `I_{d+1}` and `I_d` (`d ≥ 1`) is isomorphic to a
simple subquotient of a block `Hom(X_{a,j}, X_{a,i})`, `1 ≤ i < j ≤ ℓ_a`. -/
theorem stage2 [Fintype ι] {d : ℕ} (hd : 1 ≤ d)
    {N P : Submodule (ZMod p) ((b : ι) → Module.End (ZMod p) (Y b))}
    (hs : IsSimpleSubquot (conjRep p (sigmaY ρ)) N P) (hN : N ≤ Ifilt F d)
    (hP : Ifilt F (d + 1) ≤ P) :
    ∃ a i j, 1 ≤ i ∧ i < j ∧ j ≤ ℓ a ∧
      ∃ N' P' : Submodule (ZMod p) (grQ F a j →ₗ[ZMod p] grQ F a i),
        IsSimpleSubquot (homRep ρ F hinv a i j) N' P' ∧
          SubquotIso (conjRep p (sigmaY ρ)) N P (homRep ρ F hinv a i j) N' P' := by
  let l := (Finset.univ : Finset ι).toList
  let E := eComp (F := F) l d
  have hEinv : ∀ t g, ∀ f ∈ E t, conjRep p (sigmaY ρ) g f ∈ E t := by
    rintro t g f ⟨hf, hc⟩
    exact ⟨conj_mem_Ifilt hinv g hf, fun b hb => conj_mem_flagFilt hinv g (hc b hb)⟩
  have hanti : ∀ t, E (t + 1) ≤ E t := fun t f hf =>
    ⟨hf.1, fun b hb => hf.2 b (List.take_subset_take_left l (by omega) hb)⟩
  have hN0 : N ≤ E 0 := fun f hf => ⟨hN hf, fun b hb => by simp at hb⟩
  have hm : N ⊓ E l.length ≤ P := by
    rintro f ⟨-, hf, hc⟩
    exact hP fun b => hc b (by rw [List.take_length]; simp [l])
  obtain ⟨t, N₁, P₁, hs₁, hiso₁, hP₁, hN₁⟩ := exists_layer_le E hEinv hanti hs hN0 hm
  have ht : t < l.length := by
    by_contra hcon
    have hle : E t ≤ E (t + 1) := fun f hf =>
      ⟨hf.1, fun b hb => hf.2 b (by rwa [List.take_of_length_le (by omega),
        ← List.take_of_length_le (show l.length ≤ t by omega)] at hb)⟩
    exact absurd ((hN₁.trans hle).trans hP₁) (not_le_of_gt hs₁.le)
  have hnext : ∀ f ∈ E t, f (l[t]) ∈ flagFilt (F (l[t])) (d + 1) → f ∈ E (t + 1) := by
    rintro f ⟨hf, hc⟩ ha
    refine ⟨hf, fun b hb => ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem ht] at hb
    rcases List.mem_append.1 hb with hb | hb
    · exact hc b hb
    · simp only [Option.toList_some, List.mem_singleton] at hb
      rw [hb]; exact ha
  obtain ⟨i, j, hi, hij, hj, N₂, P₂, hs₂, hiso₂⟩ := stage3 hmono hFℓ hinv (l[t]) hd
    (Ebase := E t) (fun f hf => hf.1) (hEinv t) hnext hs₁ hN₁ hP₁
  exact ⟨l[t], i, j, hi, hij, hj, N₂, P₂, hs₂, subquotIso_trans hs.invN hs₁.invN hiso₁ hiso₂⟩

omit [Fact p.Prime] in
include hF0 hFℓ in
/-- `I_m = 0` once `m > ℓ_a` for every `a` (the nilpotency of `I`, `struct:flag-translations`). -/
theorem Ifilt_eq_bot [Fintype ι] : Ifilt F ((Finset.univ : Finset ι).sup ℓ + 1) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  funext a
  refine LinearMap.ext fun y => ?_
  have hy : y ∈ F a (ℓ a) := by rw [hFℓ a]; trivial
  have hla : ℓ a ≤ (Finset.univ : Finset ι).sup ℓ := Finset.le_sup (Finset.mem_univ a)
  have := hf a (ℓ a) y hy
  rw [show ℓ a - ((Finset.univ : Finset ι).sup ℓ + 1) = 0 by omega, hF0 a,
    Submodule.mem_bot] at this
  simpa using this

include hmono hF0 hFℓ hinv in
/-- **Composition factors of the flag algebra** (`struct:flag-translations`). Every simple subquotient
`N/P` of the conjugation module `A = ∏_a End(Y_a)` with `N ≤ I` (the maps lowering every flag) is
isomorphic to a simple subquotient of one block `Hom(X_{a,j}, X_{a,i})`, `1 ≤ i < j ≤ ℓ_a`, with the
action `f ↦ h_{a,i} f h_{a,j}⁻¹`. -/
theorem block_of_Ifilt [Fintype ι]
    {N P : Submodule (ZMod p) ((b : ι) → Module.End (ZMod p) (Y b))}
    (hs : IsSimpleSubquot (conjRep p (sigmaY ρ)) N P) (hN : N ≤ Ifilt F 1) :
    ∃ a i j, 1 ≤ i ∧ i < j ∧ j ≤ ℓ a ∧
      ∃ N' P' : Submodule (ZMod p) (grQ F a j →ₗ[ZMod p] grQ F a i),
        IsSimpleSubquot (homRep ρ F hinv a i j) N' P' ∧
          SubquotIso (conjRep p (sigmaY ρ)) N P (homRep ρ F hinv a i j) N' P' := by
  let E : ℕ → Submodule (ZMod p) ((b : ι) → Module.End (ZMod p) (Y b)) := fun i => Ifilt F (i + 1)
  have hEinv : ∀ i g, ∀ f ∈ E i, conjRep p (sigmaY ρ) g f ∈ E i := fun i g f hf =>
    conj_mem_Ifilt hinv g hf
  have hanti : ∀ i, E (i + 1) ≤ E i := fun i f hf a =>
    flagFilt_anti (hmono a) (by omega) (hf a)
  have hEm : E ((Finset.univ : Finset ι).sup ℓ) = ⊥ := Ifilt_eq_bot hF0 hFℓ
  obtain ⟨i, N₁, P₁, hs₁, hiso₁, hP₁, hN₁⟩ := exists_layer E hEinv hanti hEm hs hN
  obtain ⟨a, i', j, hi, hij, hj, N₂, P₂, hs₂, hiso₂⟩ :=
    stage2 hmono hFℓ hinv (d := i + 1) (by omega) hs₁ hN₁ hP₁
  exact ⟨a, i', j, hi, hij, hj, N₂, P₂, hs₂, subquotIso_trans hs.invN hs₁.invN hiso₁ hiso₂⟩

end Stage3

end Blocks

end GroupIso.F1Flags
