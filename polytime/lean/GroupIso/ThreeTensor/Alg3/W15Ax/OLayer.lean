import GroupIso.ThreeTensor.Alg3.W15Ax.OReach

/-!
# A simplicity criterion for the contraction-kernel layers of the orthogonal cube

Let `E` be a position idempotent of the orthogonal cube `T = V^{⊗3}` (commuting with the group and
with the derivations of the Lie algebra), `c : T → V` an equivariant contraction and
`ι : V → T` an equivariant insertion. Put `K_X = im E ∩ ker c` and `A_X = K_X ∩ im ι`.
`LayerO.simple`: if

* on `im E` the kernel of `c` lies in the kernels of all three contractions (`LayerO.cK`),
* `E` maps the insertions of every `e_x` into `im ι` (`LayerO.ins`), and
* any `Ω`-invariant subspace containing a nonzero vector of `im E` of weight `3ε_a`, a nonzero
  "lowest" vector of weight `2ε_a + ε_b`, or a nonzero multiple of an alternating tensor contains
  `E e_κ` for every triple `κ` of hyperbolic letters without partners (`LayerO.hA`, `hB`, `hC`),

then `K_X / A_X` is simple: every `Ω`-invariant `Y` with `A_X ≤ Y ≤ K_X` is `A_X` or `K_X`.

Proof (`cubic:detection`, for the orthogonal groups): a vector of `Y` outside `A_X` has a
weight component outside `A_X`; raising root vectors carry it to one of the weights `3ε_a`,
`2ε_a + ε_b`, `ε_a + ε_b + ε_c` (`t4o_reach`, `t0o_reach` for the weights `ε_a` and `0` of the
insertions; the weights `ε_a + ε_b`, `2ε_a` of the triples with one anisotropic letter are moved by
a short root vector), so `Y` contains the generators (`reach`); and the generators generate `K_X`
(`gen`, from `gen_all`). All proved.
-/

namespace GroupIso.W15Ax

open Matrix GroupIso.W14Ax

variable {K : Type*} [Field K] {m k : ℕ} {d : Fin k → K}

/-- The kernel layer `im E ∩ ker c`. -/
def KXO (E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K))
    (c : (I3 (OL m k) → K) →ₗ[K] (OL m k → K)) : Submodule K (I3 (OL m k) → K) :=
  LinearMap.range E ⊓ LinearMap.ker c

/-- The insertion part `K_X ∩ im ι` of the kernel layer. -/
def AXO (E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K))
    (c : (I3 (OL m k) → K) →ₗ[K] (OL m k → K)) (ι : (OL m k → K) →ₗ[K] (I3 (OL m k) → K)) :
    Submodule K (I3 (OL m k) → K) :=
  KXO E c ⊓ LinearMap.range ι

/-- `Y` contains the images under `E` of all basis tensors of hyperbolic letters without
partners. -/
def GenAllO (E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)) (Y : Submodule K (I3 (OL m k) → K)) :
    Prop := ∀ κ, HNP κ → E (bv κ) ∈ Y

/-- The hypotheses of the simplicity criterion for a position summand of the orthogonal cube. -/
structure LayerO (d : Fin k → K) (E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K))
    (c : (I3 (OL m k) → K) →ₗ[K] (OL m k → K)) (ι : (OL m k → K) →ₗ[K] (I3 (OL m k) → K)) :
    Prop where
  idem : ∀ f, E (E f) = E f
  comm_kr : ∀ g : Matrix (OL m k) (OL m k) K, ∀ f, E (kr g g g *ᵥ f) = kr g g g *ᵥ E f
  comm_dv : ∀ X f, E (dv X *ᵥ f) = dv X *ᵥ E f
  c_kr : ∀ g, IsO d g → ∀ f, c (kr g g g *ᵥ f) = g *ᵥ c f
  ι_kr : ∀ g, IsO d g → ∀ v, ι (g *ᵥ v) = kr g g g *ᵥ ι v
  cK : ∀ f, E f = f → c f = 0 → c12 d f = 0 ∧ c13 d f = 0 ∧ c23 d f = 0
  ins : ∀ x : OL m k, E (ins23 d (ev x)) ∈ LinearMap.range ι ∧
    E (ins13 d (ev x)) ∈ LinearMap.range ι ∧ E (ins12 d (ev x)) ∈ LinearMap.range ι
  hA : ∀ Y : Submodule K (I3 (OL m k) → K), OmInv d Y → ∀ (a : Lt m) (w : I3 (OL m k) → K),
    w ∈ Y → E w = w → SuppO (fun i => 3 * wz a i) w → w ≠ 0 → GenAllO E Y
  hB : ∀ Y : Submodule K (I3 (OL m k) → K), OmInv d Y → ∀ a b : Lt m, a.1 ≠ b.1 →
    ∀ w : I3 (OL m k) → K, w ∈ Y → E w = w → SuppO (fun i => 2 * wz a i + wz b i) w →
      w (.inl b, .inl a, .inl a) + w (.inl a, .inl b, .inl a) + w (.inl a, .inl a, .inl b) = 0 →
      w ≠ 0 → GenAllO E Y
  hC : ∀ Y : Submodule K (I3 (OL m k) → K), OmInv d Y → ∀ a b c : Lt m, a.1 ≠ b.1 →
    a.1 ≠ c.1 → b.1 ≠ c.1 → ∀ t : K, t ≠ 0 → t • altO a b c ∈ Y →
      E (t • altO a b c) = t • altO a b c → GenAllO E Y

section Layer

variable {E : (I3 (OL m k) → K) →ₗ[K] (I3 (OL m k) → K)}
  {c : (I3 (OL m k) → K) →ₗ[K] (OL m k → K)} {ι : (OL m k → K) →ₗ[K] (I3 (OL m k) → K)}

theorem LayerO.eq_of_mem (L : LayerO d E c ι) {f : I3 (OL m k) → K}
    (hf : f ∈ LinearMap.range E) : E f = f := by
  obtain ⟨h, rfl⟩ := hf; exact L.idem h

theorem LayerO.KX_pres (L : LayerO d E c ι) {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g) :
    Pres (KXO E c) (kr g g g) := by
  intro f hf
  refine ⟨?_, ?_⟩
  · obtain ⟨h, rfl⟩ := hf.1
    exact ⟨kr g g g *ᵥ h, L.comm_kr g h⟩
  · change c (kr g g g *ᵥ f) = 0
    rw [L.c_kr g hg, show c f = 0 from hf.2, Matrix.mulVec_zero]

theorem LayerO.AX_pres (L : LayerO d E c ι) {g : Matrix (OL m k) (OL m k) K} (hg : IsO d g) :
    Pres (AXO E c ι) (kr g g g) := by
  intro f hf
  refine ⟨L.KX_pres hg f hf.1, ?_⟩
  obtain ⟨v, rfl⟩ := hf.2
  exact ⟨g *ᵥ v, L.ι_kr g hg v⟩

theorem LayerO.pres_R (L : LayerO d E c ι) (hd : ∀ z, d z ≠ 0) (h12 : (12 : K) ≠ 0)
    (hm : 2 ≤ m) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) {x y : OL m k}
    (hxy : clO x ≠ clO y) (hz : ¬(IsZ x ∧ IsZ y)) : Pres (Y.comap E) (dv (R d x y)) := by
  intro f hf
  change E (dv (R d x y) *ᵥ f) ∈ Y
  rw [L.comm_dv]; exact W15Ax.pres_R hd hY h12 hm hxy hz _ hf

/-- **Generation**: the generators generate the kernel layer. -/
theorem LayerO.gen (L : LayerO d E c ι) (hd : ∀ z, d z ≠ 0) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m)
    {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) (hG : GenAllO E Y) : KXO E c ≤ Y := by
  intro f hf
  have hEf : E f = f := L.eq_of_mem hf.1
  obtain ⟨h12', h13', h23'⟩ := L.cK f hEf hf.2
  have := gen_all hm (U := Y.comap E) (fun x y hxy hz => L.pres_R hd h12 (by omega) hY hxy hz)
    hG h12' h13' h23'
  change E f ∈ Y at this
  rwa [hEf] at this

theorem LayerO.pres_hh (hd : ∀ z, d z ≠ 0) (h12 : (12 : K) ≠ 0) {Y : Submodule K (I3 (OL m k) → K)}
    (hY : OmInv d Y) {a b : Lt m} (h : a.1 ≠ b.1) : Pres Y (dv (R d (.inl a) (.inl b))) :=
  pres_R_hh hd hY h12 h

theorem LayerO.chain_T2 (L : LayerO d E c ι) (hd : ∀ z, d z ≠ 0) (h12 : (12 : K) ≠ 0)
    {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) {a b : Lt m} (hab : a.1 ≠ b.1)
    {w : I3 (OL m k) → K} (hwY : w ∈ Y) (hEw : E w = w)
    (hs : SuppO (fun i => 2 * wz a i + wz b i) w) (hw0 : w ≠ 0) : GenAllO E Y := by
  by_cases h : dv (R d (.inl a) (.inl b)) *ᵥ w = 0
  · exact L.hB Y hY a b hab w hwY hEw hs (lowO_B hab h) hw0
  · exact L.hA Y hY a _ (LayerO.pres_hh hd h12 hY hab w hwY) (by rw [L.comm_dv, hEw])
      (suppO_T3_of_T2 hs) h

theorem LayerO.chain_T1 (L : LayerO d E c ι) (hd : ∀ z, d z ≠ 0) (h12 : (12 : K) ≠ 0)
    {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) {a b e : Lt m} (hab : a.1 ≠ b.1)
    (hae : a.1 ≠ e.1) (hbe : b.1 ≠ e.1) {w : I3 (OL m k) → K} (hwY : w ∈ Y) (hEw : E w = w)
    (hs : SuppO (fun i => wz a i + wz b i + wz e i) w) (hw0 : w ≠ 0) : GenAllO E Y := by
  by_cases h1 : dv (R d (.inl a) (.inl b)) *ᵥ w = 0
  · by_cases h2 : dv (R d (.inl b) (.inl e)) *ᵥ w = 0
    · have hl := lowO_C hab hae hbe hs h1 h2
      have ht : w (.inl a, .inl b, .inl e) ≠ 0 := fun h0 => hw0 (by rw [hl, h0, zero_smul])
      exact L.hC Y hY a b e hab hae hbe _ ht (hl ▸ hwY) (hl ▸ hEw)
    · exact L.chain_T2 hd h12 hY (Ne.symm hab) (LayerO.pres_hh hd h12 hY hbe w hwY)
        (by rw [L.comm_dv, hEw]) (suppO_T2_of_T1' hs) h2
  · exact L.chain_T2 hd h12 hY hae (LayerO.pres_hh hd h12 hY hab w hwY) (by rw [L.comm_dv, hEw])
      (suppO_T2_of_T1 hs) h1

theorem class_ne_of {a b : Lt m} (h1 : b ≠ pt a) (h2 : b ≠ a) : a.1 ≠ b.1 := fun e =>
  (eq_or_eq_pt e.symm).elim h2 h1

/-- **A triple with one anisotropic letter**: a short root vector moves it to the weights
`2ε_a + ε_c` or `ε_a + ε_b + ε_c`. -/
theorem LayerO.chain_B (L : LayerO d E c ι) (hd : ∀ z, d z ≠ 0) (h12 : (12 : K) ≠ 0)
    (hm : 4 ≤ m) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) {w : I3 (OL m k) → K}
    (hwY : w ∈ Y) (hEw : E w = w) {μ : Fin m → ℤ} (hs : SuppO μ w) {a b : Lt m} {z : Fin k}
    (hab : b ≠ pt a)
    (hw0 : w (.inl a, .inl b, .inr z) ≠ 0 ∨ w (.inl a, .inr z, .inl b) ≠ 0 ∨
      w (.inr z, .inl a, .inl b) ≠ 0) : GenAllO E Y := by
  obtain ⟨l, h1, h2, -⟩ := exists_class_ne (m := m) (k := k) hm (.inl a) (.inl b) (.inl b)
  set e : Lt m := (l, false)
  have hae : a.1 ≠ e.1 := fun h => h1 (by simp [e, h])
  have hbe : b.1 ≠ e.1 := fun h => h2 (by simp [e, h])
  have ea : (Sum.inl a : OL m k) ≠ .inl e := by simpa using ne_of_fst_ne hae
  have eb : (Sum.inl b : OL m k) ≠ .inl e := by simpa using ne_of_fst_ne hbe
  have pa : (Sum.inl a : OL m k) ≠ .inl (pt e) := by simpa using ne_pt_of_fst_ne hae
  have pb : (Sum.inl b : OL m k) ≠ .inl (pt e) := by simpa using ne_pt_of_fst_ne hbe
  set W := dv (R d (.inl e) (.inr z)) *ᵥ w with hW
  have hWY : W ∈ Y := W15Ax.pres_R hd hY h12 (by omega) (by simp) (by simp [IsZ]) w hwY
  have hEW : E W = W := by rw [hW, L.comm_dv, hEw]
  have hμ : ∀ {κ : I3 (OL m k)}, w κ ≠ 0 → μ = wtO κ := fun h => by
    by_contra hne; exact h (hs _ (Ne.symm hne))
  have hsW := suppO_T_of_B (d := d) (c := e) z hs
  -- the weight of the new vector
  have finish : μ = (fun i => wz a i + wz b i) → W ≠ 0 → GenAllO E Y := by
    intro hμe hW0
    rw [hμe] at hsW
    by_cases hba : b = a
    · subst hba
      exact L.chain_T2 hd h12 hY hae hWY hEW (suppO_congr hsW (by funext i; simp; ring)) hW0
    · exact L.chain_T1 hd h12 hY (class_ne_of hab hba) hae hbe hWY hEW
        (suppO_congr hsW (by funext i; simp)) hW0
  rcases hw0 with h | h | h
  · refine finish (by rw [hμ h]; funext i; simp [wtO]) fun h0 => h ?_
    have := congrFun h0 (.inl a, .inl b, .inl e)
    rw [hW, dvR_apply] at this
    simpa [ea, eb] using this
  · refine finish (by rw [hμ h]; funext i; simp [wtO]) fun h0 => h ?_
    have := congrFun h0 (.inl a, .inl e, .inl b)
    rw [hW, dvR_apply] at this
    simpa [ea, eb, Ne.symm eb] using this
  · refine finish (by rw [hμ h]; funext i; simp [wtO]) fun h0 => h ?_
    have := congrFun h0 (.inl e, .inl a, .inl b)
    rw [hW, dvR_apply] at this
    simpa [ea, eb, Ne.symm ea] using this

/-- `chain_B` from the six shapes of the triples of weight `ε_a + ε_b`. -/
theorem LayerO.chain_B' (L : LayerO d E c ι) (hd : ∀ z, d z ≠ 0) (h12 : (12 : K) ≠ 0)
    (hm : 4 ≤ m) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) {w : I3 (OL m k) → K}
    (hwY : w ∈ Y) (hEw : E w = w) {a b : Lt m} (hab : a.1 ≠ b.1)
    (hs : SuppO (fun i => wz a i + wz b i) w) {κ : I3 (OL m k)} (hκ : w κ ≠ 0) :
    GenAllO E Y := by
  have hκw : wtO κ = fun i => wz a i + wz b i := by
    by_contra hne; exact hκ (hs _ hne)
  have h1 : b ≠ pt a := ne_pt_of_fst_ne (Ne.symm hab)
  have h2 : a ≠ pt b := ne_pt_of_fst_ne hab
  obtain ⟨z, e | e | e | e | e | e⟩ := eqO_B hab hκw <;> subst e
  · exact L.chain_B hd h12 hm hY hwY hEw hs h1 (Or.inl hκ)
  · exact L.chain_B hd h12 hm hY hwY hEw hs h2 (Or.inl hκ)
  · exact L.chain_B hd h12 hm hY hwY hEw hs h1 (Or.inr (Or.inl hκ))
  · exact L.chain_B hd h12 hm hY hwY hEw hs h2 (Or.inr (Or.inl hκ))
  · exact L.chain_B hd h12 hm hY hwY hEw hs h1 (Or.inr (Or.inr hκ))
  · exact L.chain_B hd h12 hm hY hwY hEw hs h2 (Or.inr (Or.inr hκ))

theorem LayerO.ins_mem (L : LayerO d E c ι) {f : I3 (OL m k) → K} (hf : f ∈ KXO E c)
    (hspan : E f ∈ LinearMap.range ι) : f ∈ AXO E c ι := by
  refine ⟨hf, ?_⟩
  rwa [L.eq_of_mem hf.1] at hspan

/-- **Weight `ε_a`**: a vector outside the insertion part reaches the generators. -/
theorem LayerO.reachC (L : LayerO d E c ι) (hd : ∀ z, d z ≠ 0) (h12 : (12 : K) ≠ 0)
    (hm : 4 ≤ m) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) {a : Lt m}
    {w : I3 (OL m k) → K} (hwY : w ∈ Y) (hEw : E w = w) (hwK : w ∈ KXO E c)
    (hwA : w ∉ AXO E c ι) (hs : SuppO (wz a) w) : GenAllO E Y := by
  by_cases h1 : ∀ b e : Lt m, b.1 ≠ a.1 → e.1 ≠ a.1 → b.1 ≠ e.1 →
      dv (R d (.inl b) (.inl (pt e))) *ᵥ w = 0
  · by_cases h2 : ∀ b : Lt m, b.1 ≠ a.1 → dv (R d (.inl a) (.inl (pt b))) *ᵥ w = 0
    · by_cases h3 : ∀ (c' : Lt m) (z : Fin k), c'.1 ≠ a.1 → dv (R d (.inl c') (.inr z)) *ᵥ w = 0
      · exfalso
        obtain ⟨k₁, k₂, k₃, e⟩ := t4o_reach hm hs h1 h2 h3
        apply hwA
        refine L.ins_mem hwK ?_
        rw [e, map_add, map_add, map_smul, map_smul, map_smul]
        obtain ⟨i1, i2, i3⟩ := L.ins (.inl a)
        exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ i1)
          (Submodule.smul_mem _ _ i2)) (Submodule.smul_mem _ _ i3)
      · push Not at h3
        obtain ⟨c', z, hc, hX⟩ := h3
        obtain ⟨κ, hκ⟩ := Function.ne_iff.1 hX
        exact L.chain_B' hd h12 hm hY
          (W15Ax.pres_R hd hY h12 (by omega) (by simp) (by simp [IsZ]) w hwY)
          (by rw [L.comm_dv, hEw]) (Ne.symm hc) (suppO_B_of_C z hs) hκ
    · push Not at h2
      obtain ⟨b, hb, hX⟩ := h2
      exact L.chain_T2 hd h12 hY (Ne.symm hb)
        (W15Ax.pres_R hd hY h12 (by omega) (by simpa [pt] using Ne.symm hb) (by simp [IsZ]) w hwY)
        (by rw [L.comm_dv, hEw]) (suppO_T2_of_C hs) hX
  · push Not at h1
    obtain ⟨b, e, hb, he, hbe, hX⟩ := h1
    exact L.chain_T1 hd h12 hY (Ne.symm hb) (Ne.symm he) hbe
      (W15Ax.pres_R hd hY h12 (by omega) (by simpa [pt] using hbe) (by simp [IsZ]) w hwY)
      (by rw [L.comm_dv, hEw]) (suppO_T1_of_C hs) hX

theorem LayerO.insZ_mem (L : LayerO d E c ι) (α₁ α₂ α₃ : Fin k → K) :
    E (insZ (m := m) d α₁ α₂ α₃) ∈ LinearMap.range ι := by
  unfold insZ
  rw [map_sum]
  refine Submodule.sum_mem _ fun z _ => ?_
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  obtain ⟨i1, i2, i3⟩ := L.ins (.inr z)
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ i1)
    (Submodule.smul_mem _ _ i2)) (Submodule.smul_mem _ _ i3)

theorem dvR_ins_zero (hd : ∀ z, d z ≠ 0) {b e : Lt m} (hbe : b.1 ≠ e.1) (z₁ z₂ z : Fin k) :
    dv (R d (.inl e) (.inr z₂)) *ᵥ (dv (R d (.inl b) (.inr z₁)) *ᵥ
      ((ins23 d (ev (.inr z)) : I3 (OL m k) → K))) = 0 ∧
    dv (R d (.inl e) (.inr z₂)) *ᵥ (dv (R d (.inl b) (.inr z₁)) *ᵥ
      ((ins13 d (ev (.inr z)) : I3 (OL m k) → K))) = 0 ∧
    dv (R d (.inl e) (.inr z₂)) *ᵥ (dv (R d (.inl b) (.inr z₁)) *ᵥ
      ((ins12 d (ev (.inr z)) : I3 (OL m k) → K))) = 0 := by
  have hne : (Sum.inl b : OL m k) ≠ .inl (pt e) := by simpa using ne_pt_of_fst_ne hbe
  have hb : R d (.inl b) (.inr z₁) *ᵥ (ev (.inr z) : OL m k → K) =
      if z = z₁ then ev (.inl b) else 0 := by
    rw [R_ev]; by_cases hz : z = z₁ <;> simp [hz]
  have he : R d (.inl e) (.inr z₂) *ᵥ (ev (.inl b) : OL m k → K) = 0 := by
    rw [R_ev]; simp [hne]
  have hv : R d (.inl e) (.inr z₂) *ᵥ (R d (.inl b) (.inr z₁) *ᵥ (ev (.inr z) : OL m k → K)) = 0 := by
    rw [hb]; split_ifs
    · exact he
    · simp
  refine ⟨?_, ?_, ?_⟩
  · rw [ins23_dv hd (isLie_R hd _ _), ins23_dv hd (isLie_R hd _ _), hv, map_zero]
  · rw [ins13_dv hd (isLie_R hd _ _), ins13_dv hd (isLie_R hd _ _), hv, map_zero]
  · rw [ins12_dv hd (isLie_R hd _ _), ins12_dv hd (isLie_R hd _ _), hv, map_zero]

/-- **Weight `0`**: a vector outside the insertion part reaches the generators. -/
theorem LayerO.reachD (L : LayerO d E c ι) (hd : ∀ z, d z ≠ 0) (h12 : (12 : K) ≠ 0)
    (hm : 4 ≤ m) {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y)
    {w : I3 (OL m k) → K} (hwY : w ∈ Y) (hEw : E w = w) (hwK : w ∈ KXO E c)
    (hwA : w ∉ AXO E c ι) (hs : SuppO 0 w) : GenAllO E Y := by
  by_cases h1 : ∀ b e : Lt m, b.1 ≠ e.1 → dv (R d (.inl b) (.inl (pt e))) *ᵥ w = 0
  · obtain ⟨α₁, α₂, α₃, hα⟩ := t0o_reach hm hs h1
    set w' := w - insZ (m := m) d α₁ α₂ α₃ with hw'
    by_cases h0 : w' = 0
    · exfalso
      apply hwA
      refine L.ins_mem hwK ?_
      rw [show w = insZ (m := m) d α₁ α₂ α₃ from sub_eq_zero.1 h0]
      exact L.insZ_mem α₁ α₂ α₃
    · obtain ⟨κ, hκ⟩ := Function.ne_iff.1 h0
      have hall : IsZ κ.1 ∧ IsZ κ.2.1 ∧ IsZ κ.2.2 := by
        by_contra hc
        apply hκ
        simp only [hw', Pi.sub_apply, Pi.zero_apply, hα κ hc, sub_self]
      obtain ⟨x, y, u⟩ := κ
      rcases x with x | z₁
      · exact absurd hall.1 (by simp [IsZ])
      rcases y with y | z₂
      · exact absurd hall.2.1 (by simp [IsZ])
      rcases u with u | z₃
      · exact absurd hall.2.2 (by simp [IsZ])
      set b : Lt m := (⟨0, by omega⟩, false)
      set e : Lt m := (⟨1, by omega⟩, false)
      have hbe : b.1 ≠ e.1 := by simp [b, e]
      set W := dv (R d (.inl e) (.inr z₂)) *ᵥ (dv (R d (.inl b) (.inr z₁)) *ᵥ w) with hW
      have hWY : W ∈ Y := W15Ax.pres_R hd hY h12 (by omega) (by simp) (by simp [IsZ]) _
        (W15Ax.pres_R hd hY h12 (by omega) (by simp) (by simp [IsZ]) w hwY)
      have hEW : E W = W := by rw [hW, L.comm_dv, L.comm_dv, hEw]
      have hsW := suppO_B_of_DD (d := d) (b := b) (c := e) z₁ z₂ hs
      -- the coefficient at `(b, e, z₃)`
      have hzero : ∀ ι : I3 (OL m k), ¬(IsZ ι.1 ∧ IsZ ι.2.1 ∧ IsZ ι.2.2) → w' ι = 0 := by
        intro ι hι
        simp only [hw', Pi.sub_apply, hα ι hι, sub_self]
      have hWw' : W = dv (R d (.inl e) (.inr z₂)) *ᵥ (dv (R d (.inl b) (.inr z₁)) *ᵥ w') := by
        rw [hW, hw', Matrix.mulVec_sub, Matrix.mulVec_sub]
        have : dv (R d (.inl e) (.inr z₂)) *ᵥ (dv (R d (.inl b) (.inr z₁)) *ᵥ
            insZ (m := m) d α₁ α₂ α₃) = 0 := by
          unfold insZ
          simp only [Matrix.mulVec_sum, Matrix.mulVec_add, Matrix.mulVec_smul]
          refine Finset.sum_eq_zero fun z _ => ?_
          obtain ⟨e1, e2, e3⟩ := dvR_ins_zero (m := m) hd hbe z₁ z₂ z
          rw [e1, e2, e3]; simp
        rw [this, sub_zero]
      have hcoef : W (.inl b, .inl e, .inr z₃) = w' (.inr z₁, .inr z₂, .inr z₃) := by
        have hbe' : (Sum.inl b : OL m k) ≠ .inl e := by simpa using ne_of_fst_ne hbe
        have hbpe : (Sum.inl b : OL m k) ≠ .inl (pt e) := by simpa using ne_pt_of_fst_ne hbe
        have u1 : (dv (R d (.inl b) (.inr z₁)) *ᵥ w') (.inl b, .inr z₂, .inr z₃) =
            w' (.inr z₁, .inr z₂, .inr z₃) := by
          rw [dvR_apply]
          have z1 := hzero (.inl b, .inl (pt b), .inr z₃) (by simp [IsZ])
          have z2 := hzero (.inl b, .inr z₂, .inl (pt b)) (by simp [IsZ])
          simp [z1, z2]
        have u2 : (dv (R d (.inl b) (.inr z₁)) *ᵥ w') (.inl b, .inl e, .inl (pt e)) = 0 := by
          rw [dvR_apply]
          have z3 := hzero (.inr z₁, .inl e, .inl (pt e)) (by simp [IsZ])
          have hpeb : pt e ≠ b := fun h => hbpe (by rw [h])
          simp [z3, Ne.symm hbe', hpeb]
        rw [hWw', dvR_apply]
        simp [hbe', u1, u2]
      exact L.chain_B hd h12 hm hY hWY hEW hsW (ne_pt_of_fst_ne (Ne.symm hbe))
        (Or.inl (by rw [hcoef]; exact hκ))
  · push Not at h1
    obtain ⟨b, e, hbe, hX⟩ := h1
    obtain ⟨κ, hκ⟩ := Function.ne_iff.1 hX
    exact L.chain_B' hd h12 hm hY
      (W15Ax.pres_R hd hY h12 (by omega) (by simpa [pt] using hbe) (by simp [IsZ]) w hwY)
      (by rw [L.comm_dv, hEw]) hbe (suppO_B_of_D hs) hκ

/-- **The kinds of triples**: three hyperbolic letters without partners; one anisotropic letter
and two hyperbolic letters that are not partners; weight `ε_a`; weight `0`. -/
theorem triple_cases (ι : I3 (OL m k)) :
    (∃ x y z : Lt m, ι = (.inl x, .inl y, .inl z) ∧ HNP ι) ∨
    (∃ (a b : Lt m) (z : Fin k), b ≠ pt a ∧ (ι = (.inl a, .inl b, .inr z) ∨
      ι = (.inl a, .inr z, .inl b) ∨ ι = (.inr z, .inl a, .inl b))) ∨
    (∃ a : Lt m, wtO ι = wz a) ∨ wtO ι = 0 := by
  obtain ⟨x, y, u⟩ := ι
  have hw : ∀ v : OL m k, (∃ a : Lt m, wzO v = wz a) ∨ wzO v = 0 := fun v => by
    rcases v with a | z
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr rfl
  by_cases c1 : Cancel y u
  · have e : wtO (x, y, u) = wzO x := by
      rw [wtO_eq, add_assoc, wzO_add_of_cancel c1, add_zero]
    rcases hw x with ⟨a, ha⟩ | h0
    · exact Or.inr (Or.inr (Or.inl ⟨a, e.trans ha⟩))
    · exact Or.inr (Or.inr (Or.inr (e.trans h0)))
  by_cases c2 : Cancel x u
  · have e : wtO (x, y, u) = wzO y := by
      rw [wtO_eq]; have := wzO_add_of_cancel c2
      funext i; have := congrFun this i; simp only [Pi.add_apply, Pi.zero_apply] at this ⊢
      linarith
    rcases hw y with ⟨a, ha⟩ | h0
    · exact Or.inr (Or.inr (Or.inl ⟨a, e.trans ha⟩))
    · exact Or.inr (Or.inr (Or.inr (e.trans h0)))
  by_cases c3 : Cancel x y
  · have e : wtO (x, y, u) = wzO u := by
      rw [wtO_eq, wzO_add_of_cancel c3, zero_add]
    rcases hw u with ⟨a, ha⟩ | h0
    · exact Or.inr (Or.inr (Or.inl ⟨a, e.trans ha⟩))
    · exact Or.inr (Or.inr (Or.inr (e.trans h0)))
  have n1 : y ≠ ptO x := fun h => c3 (Or.inl h)
  have n2 : u ≠ ptO x := fun h => c2 (Or.inl h)
  have n3 : u ≠ ptO y := fun h => c1 (Or.inl h)
  rcases x with a | z <;> rcases y with b | z' <;> rcases u with e | z''
  · exact Or.inl ⟨a, b, e, rfl, ⟨n1, n2, n3⟩, by simp [IsZ], by simp [IsZ], by simp [IsZ]⟩
  · exact Or.inr (Or.inl ⟨a, b, z'', by simpa using n1, Or.inl rfl⟩)
  · exact Or.inr (Or.inl ⟨a, e, z', by simpa using n2, Or.inr (Or.inl rfl)⟩)
  · exact absurd (Or.inr ⟨trivial, trivial⟩) c1
  · exact Or.inr (Or.inl ⟨b, e, z, by simpa using n3, Or.inr (Or.inr rfl)⟩)
  · exact absurd (Or.inr ⟨trivial, trivial⟩) c2
  · exact absurd (Or.inr ⟨trivial, trivial⟩) c3
  · exact absurd (Or.inr ⟨trivial, trivial⟩) c1

/-- **Reaching the generators** from a vector outside the insertion part. -/
theorem LayerO.reach {p : ℕ} [Fact p.Prime] [CharP K p] (L : LayerO d E c ι)
    (hd : ∀ z, d z ≠ 0) (hp5 : 5 ≤ p) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m)
    {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) (hK : Y ≤ KXO E c)
    (hne : ¬Y ≤ AXO E c ι) : GenAllO E Y := by
  obtain ⟨f, hfY, hfA⟩ := Set.not_subset.1 hne
  obtain ⟨μ, hμ, hprj⟩ : ∃ μ ∈ Finset.univ.image (wtO (m := m) (k := k)),
      (fun ι => if wtO ι = μ then f ι else 0) ∉ AXO E c ι := by
    by_contra hc
    push Not at hc
    exact hfA (by rw [← sum_prjO f]; exact (AXO E c ι).sum_mem hc)
  obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hμ
  have hwY : (fun ι => if wtO ι = wtO κ then f ι else 0) ∈ Y :=
    prjO_mem (p := p) hd hp5 hY h12 (by omega) κ hfY
  set w := fun ι => if wtO ι = wtO κ then f ι else 0 with hwdef
  have hwK : w ∈ KXO E c := hK hwY
  have hEw : E w = w := L.eq_of_mem hwK.1
  have hw0 : w ≠ 0 := fun h => hprj (by rw [h]; exact (AXO E c ι).zero_mem)
  have hs : SuppO (wtO κ) w := fun ι h => by simp [hwdef, h]
  obtain ⟨ι₀, hι₀⟩ := Function.ne_iff.1 hw0
  have hμ0 : wtO ι₀ = wtO κ := by
    by_contra h; exact hι₀ (hs _ h)
  rcases triple_cases ι₀ with ⟨x, y, z, rfl, hH⟩ | ⟨a, b, z, hab, hsh⟩ | ⟨a, ha⟩ | h0
  · obtain ⟨⟨n1, n2, n3⟩, -, -, -⟩ := hH
    simp only [ptO_inl, ne_eq, Sum.inl.injEq] at n1 n2 n3
    rw [← hμ0] at hs
    have hι0 : w (.inl x, .inl y, .inl z) ≠ 0 := hι₀
    by_cases e1 : x.1 = y.1 <;> by_cases e2 : x.1 = z.1 <;> by_cases e3 : y.1 = z.1
    · -- all equal
      have hyx := eq_of_same_class e1.symm n1
      have hzx := eq_of_same_class e2.symm n2
      subst hyx hzx
      exact L.hA Y hY _ w hwY hEw (suppO_congr hs (by funext i; simp [wtO]; ring)) hw0
    · exact absurd (e1.symm.trans e2) e3
    · exact absurd (e1.trans e3) e2
    · have hyx := eq_of_same_class e1.symm n1
      subst hyx
      exact L.chain_T2 hd h12 hY e2 hwY hEw (suppO_congr hs (by funext i; simp [wtO]; ring)) hw0
    · exact absurd (e2.trans e3.symm) e1
    · have hzx := eq_of_same_class e2.symm n2
      subst hzx
      exact L.chain_T2 hd h12 hY e1 hwY hEw (suppO_congr hs (by funext i; simp [wtO]; ring)) hw0
    · have hzy := eq_of_same_class e3.symm n3
      subst hzy
      exact L.chain_T2 hd h12 hY (fun h => e1 h.symm) hwY hEw
        (suppO_congr hs (by funext i; simp [wtO]; ring)) hw0
    · exact L.chain_T1 hd h12 hY e1 e2 e3 hwY hEw (suppO_congr hs (by funext i; simp [wtO]))
        hw0
  · rcases hsh with rfl | rfl | rfl
    · exact L.chain_B hd h12 hm hY hwY hEw hs hab (Or.inl hι₀)
    · exact L.chain_B hd h12 hm hY hwY hEw hs hab (Or.inr (Or.inl hι₀))
    · exact L.chain_B hd h12 hm hY hwY hEw hs hab (Or.inr (Or.inr hι₀))
  · rw [← hμ0, ha] at hs
    exact L.reachC hd h12 hm hY hwY hEw hwK hprj hs
  · rw [← hμ0, h0] at hs
    exact L.reachD hd h12 hm hY hwY hEw hwK hprj hs

/-- **The kernel layer is simple modulo the insertion part.** -/
theorem LayerO.simple {p : ℕ} [Fact p.Prime] [CharP K p] (L : LayerO d E c ι)
    (hd : ∀ z, d z ≠ 0) (hp5 : 5 ≤ p) (h12 : (12 : K) ≠ 0) (hm : 4 ≤ m)
    {Y : Submodule K (I3 (OL m k) → K)} (hY : OmInv d Y) (hA : AXO E c ι ≤ Y)
    (hK : Y ≤ KXO E c) : Y = AXO E c ι ∨ Y = KXO E c := by
  by_cases hle : Y ≤ AXO E c ι
  · exact Or.inl (le_antisymm hle hA)
  · exact Or.inr (le_antisymm hK (L.gen hd h12 hm hY (L.reach hd hp5 h12 hm hY hK hle)))

end Layer

end GroupIso.W15Ax
