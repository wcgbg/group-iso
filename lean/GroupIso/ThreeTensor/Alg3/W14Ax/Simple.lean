import GroupIso.ThreeTensor.Alg3.W14Ax.Gen4
import GroupIso.ThreeTensor.Alg3.W14Ax.Low
import GroupIso.ThreeTensor.Alg3.W14Ax.Proj

/-!
# A simplicity criterion for the contraction-kernel layers of the symplectic cube

Let `E` be a position idempotent of the symplectic cube `T = V^{⊗3}` (commuting with `Sp` and with
the derivations of its Lie algebra), `c : T → V` an equivariant contraction and `ι : V → T` an
equivariant insertion. Put `K_X = im E ∩ ker c` and `A_X = K_X ∩ im ι`. `layer_simple`: if

* on `im E` the kernel of `c` lies in the kernels of all three contractions (`Layer.cK`),
* `E` maps the insertions of `e_a` into `im ι` (`Layer.ins`), and
* any `Sp`-invariant subspace containing a nonzero vector of `im E` of weight `3ε_a`, a nonzero
  "lowest" vector of weight `2ε_a + ε_b`, or a nonzero multiple of an alternating tensor
  `alt a b c` contains `E e_κ` for every triple `κ` without partners (`Layer.hA`, `hB`, `hC`),

then `K_X / A_X` is simple: every `Sp`-invariant `Y` with `A_X ≤ Y ≤ K_X` is `A_X` or `K_X`.

Proof (`cubic:detection`, in the symplectic case): a vector of `Y` outside `A_X` has a weight
component outside `A_X`; raising root vectors carry it to one of the weights `3ε_a`, `2ε_a + ε_b`,
`ε_a + ε_b + ε_c` (`t4_reach`, `low_C`, `low_B`), so `Y` contains the generators (`reach`); and the
generators generate `K_X` (`gen`, with `gen4` for the weights of the natural module).
All proved.
-/

namespace GroupIso.W14Ax

open Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- The projection onto the weight space of weight `μ`, as a function. -/
def pj (μ : Fin m → ℤ) (f : I3 (Lt m) → K) : I3 (Lt m) → K := fun ι => if wt ι = μ then f ι else 0

theorem supp_pj (μ : Fin m → ℤ) (f : I3 (Lt m) → K) : Supp μ (pj μ f) := fun ι h => by
  simp [pj, h]

/-- The kernel layer `im E ∩ ker c`. -/
def KX (E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)) (c : (I3 (Lt m) → K) →ₗ[K] (Lt m → K)) :
    Submodule K (I3 (Lt m) → K) := LinearMap.range E ⊓ LinearMap.ker c

/-- The insertion part `K_X ∩ im ι` of the kernel layer. -/
def AX (E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)) (c : (I3 (Lt m) → K) →ₗ[K] (Lt m → K))
    (ι : (Lt m → K) →ₗ[K] (I3 (Lt m) → K)) : Submodule K (I3 (Lt m) → K) :=
  KX E c ⊓ LinearMap.range ι

/-- `Y` contains the images under `E` of all basis tensors without partners. -/
def GenAll (E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)) (Y : Submodule K (I3 (Lt m) → K)) :
    Prop := ∀ κ, NoPair κ → E (bv κ) ∈ Y

/-- The hypotheses of the simplicity criterion for a position summand. -/
structure Layer (E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)) (c : (I3 (Lt m) → K) →ₗ[K] (Lt m → K))
    (ι : (Lt m → K) →ₗ[K] (I3 (Lt m) → K)) : Prop where
  idem : ∀ f, E (E f) = E f
  comm_kr : ∀ g, IsSp g → ∀ f, E (kr g g g *ᵥ f) = kr g g g *ᵥ E f
  comm_dv : ∀ X f, E (dv X *ᵥ f) = dv X *ᵥ E f
  c_kr : ∀ g, IsSp g → ∀ f, c (kr g g g *ᵥ f) = g *ᵥ c f
  ι_kr : ∀ g, IsSp g → ∀ v, ι (g *ᵥ v) = kr g g g *ᵥ ι v
  cK : ∀ f, E f = f → c f = 0 → c12 f = 0 ∧ c13 f = 0 ∧ c23 f = 0
  ins : ∀ a : Lt m, E (ins23 (ev a)) ∈ LinearMap.range ι ∧ E (ins13 (ev a)) ∈ LinearMap.range ι ∧
    E (ins12 (ev a)) ∈ LinearMap.range ι
  hA : ∀ Y : Submodule K (I3 (Lt m) → K), SpInv Y → ∀ (a : Lt m) (w : I3 (Lt m) → K), w ∈ Y →
    E w = w → Supp (fun i => 3 * wz a i) w → w ≠ 0 → GenAll E Y
  hB : ∀ Y : Submodule K (I3 (Lt m) → K), SpInv Y → ∀ a b : Lt m, a.1 ≠ b.1 →
    ∀ w : I3 (Lt m) → K, w ∈ Y → E w = w → Supp (fun i => 2 * wz a i + wz b i) w →
      w (b, a, a) + w (a, b, a) + w (a, a, b) = 0 → w ≠ 0 → GenAll E Y
  hC : ∀ Y : Submodule K (I3 (Lt m) → K), SpInv Y → ∀ a b c : Lt m, a.1 ≠ b.1 → a.1 ≠ c.1 →
    b.1 ≠ c.1 → ∀ t : K, t ≠ 0 → t • alt a b c ∈ Y → E (t • alt a b c) = t • alt a b c →
      GenAll E Y

section Layer

variable {E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)} {c : (I3 (Lt m) → K) →ₗ[K] (Lt m → K)}
  {ι : (Lt m → K) →ₗ[K] (I3 (Lt m) → K)}

theorem Layer.eq_of_mem (L : Layer E c ι) {f : I3 (Lt m) → K} (hf : f ∈ LinearMap.range E) :
    E f = f := by
  obtain ⟨h, rfl⟩ := hf; exact L.idem h

theorem Layer.rangeE_inv (L : Layer E c ι) : SpInv (LinearMap.range E) := by
  intro g hg f hf
  obtain ⟨h, rfl⟩ := hf
  exact ⟨kr g g g *ᵥ h, L.comm_kr g hg h⟩

theorem Layer.KX_inv (L : Layer E c ι) : SpInv (KX E c) := by
  intro g hg f hf
  refine ⟨L.rangeE_inv g hg f hf.1, ?_⟩
  change c (kr g g g *ᵥ f) = 0
  rw [L.c_kr g hg, show c f = 0 from hf.2, Matrix.mulVec_zero]

theorem Layer.rangeι_inv (L : Layer E c ι) : SpInv (LinearMap.range ι) := by
  intro g hg f hf
  obtain ⟨v, rfl⟩ := hf
  exact ⟨g *ᵥ v, L.ι_kr g hg v⟩

theorem Layer.AX_inv (L : Layer E c ι) : SpInv (AX E c ι) := fun g hg f hf =>
  ⟨L.KX_inv g hg f hf.1, L.rangeι_inv g hg f hf.2⟩

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Generation**: the generators generate the kernel layer. -/
theorem Layer.gen (L : Layer E c ι) (hp5 : 5 ≤ p) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m)
    {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (hG : GenAll E Y) : KX E c ≤ Y := by
  intro f hf
  let U : Submodule K (I3 (Lt m) → K) := Y.comap E
  have hUrv : ∀ b c : Lt m, b.1 ≠ c.1 → Pres U (dv (rv b c)) := fun b c h z hz => by
    change E (dv (rv b c) *ᵥ z) ∈ Y
    rw [L.comm_dv]; exact pres_dv_rv hY h12 h _ hz
  have hUnp : ∀ κ, NoPair κ → bv κ ∈ U := hG
  rw [← sum_prj f]
  refine Y.sum_mem fun μ hμ => ?_
  obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hμ
  have hgK : pj (wt κ) f ∈ KX E c := prj_mem hp5 L.KX_inv h12 κ hf
  have hEg : E (pj (wt κ) f) = pj (wt κ) f := L.eq_of_mem hgK.1
  have hgU : pj (wt κ) f ∈ U := by
    rcases form4_or_noPair κ with ⟨a, ha⟩ | hn
    · have hs : Supp (wz a) (pj (wt κ) f) := by rw [← wt_of_form4 ha]; exact supp_pj _ _
      obtain ⟨h12', h13', h23'⟩ := L.cK _ hEg hgK.2
      exact gen4 hm hUrv hUnp hs h12' h13' h23'
    · have hdec : pj (wt κ) f = ∑ x, pj (wt κ) f x • (bv x : I3 (Lt m) → K) := by
        conv_lhs => rw [← Finset.univ_sum_single (pj (wt κ) f)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [hdec]
      refine U.sum_mem fun x _ => ?_
      by_cases hx : wt x = wt κ
      · refine U.smul_mem _ (hUnp x ?_)
        rcases form4_or_noPair x with ⟨b, hb⟩ | hn'
        · exact absurd (form4_of_wt (hx.symm.trans (wt_of_form4 hb))) (not_form4_of_noPair hn)
        · exact hn'
      · have : pj (wt κ) f x = 0 := by simp [pj, hx]
        rw [this, zero_smul]; exact U.zero_mem
  have : E (pj (wt κ) f) ∈ Y := hgU
  rwa [hEg] at this

theorem Layer.chain_T2 (L : Layer E c ι) (h12 : (12 : K) ≠ 0) {Y : Submodule K (I3 (Lt m) → K)}
    (hY : SpInv Y) {a b : Lt m} (hab : a.1 ≠ b.1) {w : I3 (Lt m) → K} (hwY : w ∈ Y)
    (hEw : E w = w) (hs : Supp (fun i => 2 * wz a i + wz b i) w) (hw0 : w ≠ 0) : GenAll E Y := by
  by_cases h : dv (rv a b) *ᵥ w = 0
  · exact L.hB Y hY a b hab w hwY hEw hs (low_B hab h) hw0
  · exact L.hA Y hY a _ (pres_dv_rv hY h12 hab w hwY) (by rw [L.comm_dv, hEw])
      (supp_T3_of_T2 hs) h

theorem Layer.chain_T1 (L : Layer E c ι) (h12 : (12 : K) ≠ 0) {Y : Submodule K (I3 (Lt m) → K)}
    (hY : SpInv Y) {a b d : Lt m} (hab : a.1 ≠ b.1) (had : a.1 ≠ d.1) (hbd : b.1 ≠ d.1)
    {w : I3 (Lt m) → K} (hwY : w ∈ Y) (hEw : E w = w)
    (hs : Supp (fun i => wz a i + wz b i + wz d i) w) (hw0 : w ≠ 0) : GenAll E Y := by
  by_cases h1 : dv (rv a b) *ᵥ w = 0
  · by_cases h2 : dv (rv b d) *ᵥ w = 0
    · have e := low_C hab had hbd hs h1 h2
      have ht : w (a, b, d) ≠ 0 := fun h0 => hw0 (by rw [e, h0, zero_smul])
      exact L.hC Y hY a b d hab had hbd _ ht (e ▸ hwY) (e ▸ hEw)
    · exact L.chain_T2 h12 hY (Ne.symm hab) (pres_dv_rv hY h12 hbd w hwY)
        (by rw [L.comm_dv, hEw]) (supp_T2_of_T1' hs) h2
  · exact L.chain_T2 h12 hY had (pres_dv_rv hY h12 hab w hwY) (by rw [L.comm_dv, hEw])
      (supp_T2_of_T1 hs) h1

/-- **Reaching the generators** from a vector outside the insertion part. -/
theorem Layer.reach (L : Layer E c ι) (hp5 : 5 ≤ p) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m)
    {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (hK : Y ≤ KX E c)
    (hne : ¬Y ≤ AX E c ι) : GenAll E Y := by
  obtain ⟨f, hfY, hfA⟩ := Set.not_subset.1 hne
  obtain ⟨μ, hμ, hprj⟩ : ∃ μ ∈ Finset.univ.image (wt (m := m)), pj μ f ∉ AX E c ι := by
    by_contra hc
    push Not at hc
    exact hfA (by rw [← sum_prj f]; exact (AX E c ι).sum_mem hc)
  obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hμ
  have hwY : pj (wt κ) f ∈ Y := prj_mem hp5 hY h12 κ hfY
  have hwK : pj (wt κ) f ∈ KX E c := hK hwY
  have hEw : E (pj (wt κ) f) = pj (wt κ) f := L.eq_of_mem hwK.1
  have hw0 : pj (wt κ) f ≠ 0 := fun h => hprj (by rw [h]; exact (AX E c ι).zero_mem)
  have hs := supp_pj (wt κ) f
  set w := pj (wt κ) f
  rcases form4_or_noPair κ with ⟨a, ha⟩ | hn
  · rw [wt_of_form4 ha] at hs
    by_cases h1 : ∀ b d : Lt m, b.1 ≠ a.1 → d.1 ≠ a.1 → b.1 ≠ d.1 → dv (rv b (pt d)) *ᵥ w = 0
    · by_cases h2 : ∀ b : Lt m, b.1 ≠ a.1 → dv (rv a (pt b)) *ᵥ w = 0
      · exfalso
        obtain ⟨k₁, k₂, k₃, e⟩ := t4_reach hm hs h1 h2
        apply hprj
        refine ⟨hwK, ?_⟩
        rw [← hEw, e, map_add, map_add, map_smul, map_smul, map_smul]
        obtain ⟨i1, i2, i3⟩ := L.ins a
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ i1)
          (Submodule.smul_mem _ _ i2)) (Submodule.smul_mem _ _ i3)
      · push Not at h2
        obtain ⟨b, hb, hX⟩ := h2
        exact L.chain_T2 h12 hY (Ne.symm hb)
          (pres_dv_rv (a := a) (b := pt b) hY h12 (Ne.symm hb) w hwY)
          (by rw [L.comm_dv, hEw]) (supp_T2_of_T4 hs) hX
    · push Not at h1
      obtain ⟨b, d, hb, hd, hbd, hX⟩ := h1
      exact L.chain_T1 h12 hY (Ne.symm hb) (Ne.symm hd) hbd
        (pres_dv_rv (a := b) (b := pt d) hY h12 hbd w hwY) (by rw [L.comm_dv, hEw])
        (supp_T1_of_T4 hs) hX
  · obtain ⟨x, y, z⟩ := κ
    rcases noPair_cases hn with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only at h1 h2
    · exact L.chain_T1 h12 hY h1 h2 h3 hwY hEw (by rw [← wt_T1]; exact hs) hw0
    · subst h1; exact L.chain_T2 h12 hY h2 hwY hEw (by rw [← wt_T2a]; exact hs) hw0
    · subst h1; exact L.chain_T2 h12 hY h2 hwY hEw (by rw [← wt_T2b]; exact hs) hw0
    · subst h1; exact L.chain_T2 h12 hY h2 hwY hEw (by rw [← wt_T2c]; exact hs) hw0
    · subst h1; subst h2
      exact L.hA Y hY _ w hwY hEw (by rw [← wt_T3]; exact hs) hw0

/-- **The kernel layer is simple modulo the insertion part.** -/
theorem Layer.simple (L : Layer E c ι) (hp5 : 5 ≤ p) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m)
    {Y : Submodule K (I3 (Lt m) → K)} (hY : SpInv Y) (hA : AX E c ι ≤ Y) (hK : Y ≤ KX E c) :
    Y = AX E c ι ∨ Y = KX E c := by
  by_cases hle : Y ≤ AX E c ι
  · exact Or.inl (le_antisymm hle hA)
  · exact Or.inr (le_antisymm hK (L.gen hp5 h12 hm hY (L.reach hp5 h12 hm hY hK hle)))

end Layer

end GroupIso.W14Ax
