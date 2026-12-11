import GroupIso.Classical.P6bPrCubA.SpCoordC

/-!
# The special linear coordinate argument: zero-one coordinates

Helpers for `GroupIso.Classical.binary_same_linear_tri` (`tensor:binary-insertion-support`), in the namespace
`GroupIso.W4PrA`, characteristic 2.

The three positions of a cubic tensor module of one factor `SL_n(K)` carry natural or dual
modules (twisted or not). A tensor `u` is read as a function `F(y₁, y₂, y₃)` of three parameters:
a covector at a natural position and a vector at a dual position. Admissible triples conjugate to
transvection pairs on three disjoint coordinate pairs (`lin_van` in `LinBasic.lean`) make `F`
vanish on `(y₁, y₂, y₃)` whenever, for some pair of biorthogonal bases `(v, w)` (`Biorth`),
`y_k` is the `k`-th of three distinct members of `v` (dual position) or `w` (natural position).
This is the property `LinForm`.

`lin_coord`: on the standard basis such an additive `F` has the form
`F(e_a, e_b, e_c) = ℓ₁(a) δ_bc + ℓ₂(b) δ_ac + ℓ₃(c) δ_ab`, and a coefficient `ℓ_k` vanishes when
the two other positions have the same type ("only natural–dual evaluation pairings survive").
Every test configuration is a zero-one change of basis (`shV`/`shW`, `dshV`/`dshW`), so the proof
uses only additions and the coefficients zero and one, as in `tensor:binary-insertion-support`.
-/

namespace GroupIso.W4PrA

open Matrix GroupIso.Classical GroupIso.Classical.P6bPrCubA

section LinCoord

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

/-- The standard basis vector `e_i`. -/
abbrev ee (i : Fin n) : Fin n → K := Pi.single i 1

omit [CharP K 2] in
theorem ee_dot (i j : Fin n) : (ee i : Fin n → K) ⬝ᵥ ee j = if i = j then 1 else 0 := by
  rw [ee, single_one_dotProduct]
  by_cases h : i = j
  · simp [h]
  · simp [h]

/-- The parameter at a position: the vector `v` at a dual position (`d = true`), the covector `w`
at a natural one. -/
def sel (d : Bool) (v w : Fin n → K) : Fin n → K := if d then v else w

omit [Field K] [CharP K 2] in
theorem sel_self (d : Bool) (x : Fin n → K) : sel d x x = x := by cases d <;> rfl

/-- Biorthogonal families: `w_i · v_j = δ_ij`. -/
def Biorth (v w : Fin n → Fin n → K) : Prop := ∀ i j, w i ⬝ᵥ v j = if i = j then 1 else 0

omit [CharP K 2] in
theorem Biorth.symm {v w : Fin n → Fin n → K} (h : Biorth v w) : Biorth w v := fun i j => by
  rw [dotProduct_comm, h j i]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

omit [CharP K 2] in
theorem biorth_std : Biorth (fun i => (ee i : Fin n → K)) (fun i => ee i) := fun i j => ee_dot i j

/-- An additive function of three parameters vanishing on distinct members of biorthogonal
bases, with types `d₁ d₂ d₃` (`true`: dual position, `false`: natural position). -/
structure LinForm (d₁ d₂ d₃ : Bool) (F : (Fin n → K) → (Fin n → K) → (Fin n → K) → K) :
    Prop where
  add₁ : ∀ x x' y z, F (x + x') y z = F x y z + F x' y z
  add₂ : ∀ x y y' z, F x (y + y') z = F x y z + F x y' z
  add₃ : ∀ x y z z', F x y (z + z') = F x y z + F x y z'
  van : ∀ v w : Fin n → Fin n → K, Biorth v w → ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
    F (sel d₁ (v a) (w a)) (sel d₂ (v b) (w b)) (sel d₃ (v c) (w c)) = 0

variable {d₁ d₂ d₃ : Bool} {F : (Fin n → K) → (Fin n → K) → (Fin n → K) → K}

omit [CharP K 2] in
/-- Exchanging the roles of vectors and covectors. -/
theorem LinForm.flip (hF : LinForm d₁ d₂ d₃ F) : LinForm (!d₁) (!d₂) (!d₃) F where
  add₁ := hF.add₁
  add₂ := hF.add₂
  add₃ := hF.add₃
  van v w h a b c hab hac hbc := by
    have := hF.van w v h.symm a b c hab hac hbc
    cases d₁ <;> cases d₂ <;> cases d₃ <;> simpa [sel] using this

omit [CharP K 2] in
/-- Rotation of the arguments: `frot F x y z = F y z x`. -/
theorem LinForm.rot (hF : LinForm d₁ d₂ d₃ F) : LinForm d₃ d₁ d₂ (frot F) where
  add₁ x x' y z := hF.add₃ y z x x'
  add₂ x y y' z := hF.add₁ y y' z x
  add₃ x y z z' := hF.add₂ y z z' x
  van v w h a b c hab hac hbc := hF.van v w h b c a hbc (Ne.symm hab) (Ne.symm hac)

/-- The shear family: `v_y = e_x + e_y`, `w_x = e_x + e_y`, all other members standard. -/
def shV (x y : Fin n) (i : Fin n) : Fin n → K := if i = y then ee x + ee y else ee i

/-- The dual member of the shear family. -/
def shW (x y : Fin n) (i : Fin n) : Fin n → K := if i = x then ee x + ee y else ee i

theorem biorth_sh {x y : Fin n} (hxy : x ≠ y) : Biorth (shV (K := K) x y) (shW x y) := by
  intro i j
  have hyx := Ne.symm hxy
  unfold shV shW
  by_cases hi : i = x <;> by_cases hj : j = y <;> by_cases hij : i = j <;> by_cases hjx : j = x <;>
    by_cases hiy : i = y <;>
    simp_all [dotProduct_add, CharTwo.add_self_eq_zero]

/-- The double shear family: `v_j = e_a + e_j`, `v_k = e_a + e_k`, `w_a = e_a + e_j + e_k`. -/
def dshV (a j k : Fin n) (i : Fin n) : Fin n → K :=
  if i = j then ee a + ee j else if i = k then ee a + ee k else ee i

/-- The dual member of the double shear family. -/
def dshW (a j k : Fin n) (i : Fin n) : Fin n → K := if i = a then ee a + ee j + ee k else ee i

theorem biorth_dsh {a j k : Fin n} (haj : a ≠ j) (hak : a ≠ k) (hjk : j ≠ k) :
    Biorth (dshV (K := K) a j k) (dshW a j k) := by
  intro i l
  have hja := Ne.symm haj
  have hka := Ne.symm hak
  have hkj := Ne.symm hjk
  unfold dshV dshW
  by_cases hi : i = a <;> by_cases hlj : l = j <;> by_cases hlk : l = k <;> by_cases hil : i = l <;>
    by_cases hla : l = a <;>
    simp_all [dotProduct_add, CharTwo.add_self_eq_zero]

/-! ## The coordinate relations -/

omit [CharP K 2] in
theorem lf_dist (hF : LinForm d₁ d₂ d₃ F) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : F (ee a) (ee b) (ee c) = 0 := by
  have := hF.van _ _ biorth_std a b c hab hac hbc
  simpa only [sel_self] using this

theorem lf_rep_tt (hF : LinForm true true d₃ F) {a s c : Fin n} (has : a ≠ s) (hac : a ≠ c)
    (hsc : s ≠ c) : F (ee a) (ee a) (ee c) = 0 := by
  have h := hF.van _ _ (biorth_sh has) a s c has hac hsc
  have e1 : shV (K := K) a s a = ee a := by simp [shV, has]
  have e2 : shV (K := K) a s s = ee a + ee s := by simp [shV]
  have e3 : shV (K := K) a s c = ee c := by simp [shV, Ne.symm hsc]
  have e4 : shW (K := K) a s c = ee c := by simp [shW, Ne.symm hac]
  simp only [sel, ite_true] at h
  rw [e1, e2, e3, e4, ite_self, hF.add₂, lf_dist hF has hac hsc, add_zero] at h
  exact h

/-- Two positions of the same type with equal indices give zero. -/
theorem lf_rep (hF : LinForm d₁ d₂ d₃ F) (hn : 3 ≤ n) (h12 : d₁ = d₂) {a c : Fin n}
    (hac : a ≠ c) : F (ee a) (ee a) (ee c) = 0 := by
  obtain ⟨s, hsa, hsc⟩ := hyp_third_plane hn a c
  subst h12
  cases d₁
  · exact lf_rep_tt hF.flip (Ne.symm hsa) hac hsc
  · exact lf_rep_tt hF (Ne.symm hsa) hac hsc

theorem eq_of_add_eq_zero2 {x y : K} (h : x + y = 0) : x = y := by
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination h - y * h2

theorem lf_const_tf (hF : LinForm true false d₃ F) {a a' c : Fin n} (haa' : a ≠ a')
    (hac : a ≠ c) (ha'c : a' ≠ c) : F (ee a) (ee a) (ee c) = F (ee a') (ee a') (ee c) := by
  have h := hF.van _ _ (biorth_sh (Ne.symm haa')) a a' c haa' hac ha'c
  have e1 : shV (K := K) a' a a = ee a' + ee a := by simp [shV]
  have e2 : shW (K := K) a' a a' = ee a' + ee a := by simp [shW]
  have e3 : shV (K := K) a' a c = ee c := by simp [shV, Ne.symm hac]
  have e4 : shW (K := K) a' a c = ee c := by simp [shW, Ne.symm ha'c]
  simp only [sel, ite_true, Bool.false_eq_true, ite_false] at h
  rw [e1, e2, e3, e4, ite_self, hF.add₁, hF.add₂, hF.add₂, lf_dist hF (Ne.symm haa') ha'c hac,
    lf_dist hF haa' hac ha'c, add_zero, zero_add] at h
  exact (eq_of_add_eq_zero2 h).symm

/-- The coefficient with two equal indices does not depend on the repeated index. -/
theorem lf_const (hF : LinForm d₁ d₂ d₃ F) (hn : 3 ≤ n) {a a' c : Fin n} (hac : a ≠ c)
    (ha'c : a' ≠ c) : F (ee a) (ee a) (ee c) = F (ee a') (ee a') (ee c) := by
  by_cases haa' : a = a'
  · rw [haa']
  cases d₁ <;> cases d₂
  · rw [lf_rep hF hn rfl hac, lf_rep hF hn rfl ha'c]
  · exact lf_const_tf hF.flip haa' hac ha'c
  · exact lf_const_tf hF haa' hac ha'c
  · rw [lf_rep hF hn rfl hac, lf_rep hF hn rfl ha'c]

theorem lf_diag_ttt (hF : LinForm true true true F) (hn : 3 ≤ n) {a j k : Fin n} (haj : a ≠ j)
    (hak : a ≠ k) (hjk : j ≠ k) : F (ee a) (ee a) (ee a) = 0 := by
  have h := hF.van _ _ (biorth_dsh haj hak hjk) a j k haj hak hjk
  have e1 : dshV (K := K) a j k a = ee a := by simp [dshV, haj, hak]
  have e2 : dshV (K := K) a j k j = ee a + ee j := by simp [dshV]
  have e3 : dshV (K := K) a j k k = ee a + ee k := by simp [dshV, Ne.symm hjk]
  simp only [sel, ite_true] at h
  rw [e1, e2, e3, hF.add₂, hF.add₃, hF.add₃, lf_rep hF hn rfl hak, lf_dist hF haj hak hjk] at h
  have h2 : F (ee a) (ee j) (ee a) = 0 := by
    have := lf_rep hF.rot hn rfl haj
    simpa only [frot] using this
  rw [h2] at h
  simpa using h

theorem lf_diag_ttf (hF : LinForm true true false F) (hn : 3 ≤ n) {a j k : Fin n} (haj : a ≠ j)
    (hak : a ≠ k) (hjk : j ≠ k) :
    F (ee a) (ee a) (ee a) = F (ee a) (ee k) (ee k) + F (ee j) (ee a) (ee j) := by
  have h := hF.van _ _ (biorth_dsh haj hak hjk) j k a hjk (Ne.symm haj) (Ne.symm hak)
  have e1 : dshW (K := K) a j k a = ee a + ee j + ee k := by simp [dshW]
  have e2 : dshV (K := K) a j k j = ee a + ee j := by simp [dshV]
  have e3 : dshV (K := K) a j k k = ee a + ee k := by simp [dshV, Ne.symm hjk]
  simp only [sel, ite_true, Bool.false_eq_true, ite_false] at h
  rw [e1, e2, e3] at h
  simp only [hF.add₁, hF.add₂, hF.add₃] at h
  rw [lf_rep hF hn rfl haj, lf_rep hF hn rfl hak, lf_dist hF hak haj (Ne.symm hjk),
    lf_dist hF (Ne.symm haj) hjk hak, lf_dist hF hjk (Ne.symm haj) (Ne.symm hak)] at h
  -- `F(a, k, a) = F(j, k, j)` and `F(j, a, a) = F(j, k, k)`
  have c1 : F (ee a) (ee k) (ee a) = F (ee j) (ee k) (ee j) := by
    have := lf_const hF.rot hn hak hjk
    simpa only [frot] using this
  have c2 : F (ee j) (ee a) (ee a) = F (ee j) (ee k) (ee k) := by
    have := lf_const hF.rot.rot hn haj (Ne.symm hjk)
    simpa only [frot] using this
  rw [c1, c2] at h
  have h2 : (2 : K) = 0 := CharTwo.two_eq_zero
  linear_combination h - (F (ee a) (ee k) (ee k) + F (ee j) (ee a) (ee j) +
    F (ee j) (ee k) (ee j) + F (ee j) (ee k) (ee k)) * h2

/-- The diagonal coefficient, when the first two positions have the same type. -/
theorem lf_diag (hF : LinForm d₁ d₂ d₃ F) (hn : 3 ≤ n) (h12 : d₁ = d₂) {a j k : Fin n}
    (haj : a ≠ j) (hak : a ≠ k) (hjk : j ≠ k) :
    F (ee a) (ee a) (ee a) = F (ee a) (ee k) (ee k) + F (ee j) (ee a) (ee j) := by
  subst h12
  have z : ∀ {e₁ e₃ : Bool} {G : (Fin n → K) → (Fin n → K) → (Fin n → K) → K},
      LinForm e₁ e₁ e₃ G → e₁ = e₃ →
      G (ee a) (ee a) (ee a) = G (ee a) (ee k) (ee k) + G (ee j) (ee a) (ee j) := by
    intro e₁ e₃ G hG h13
    subst h13
    have z1 : G (ee a) (ee k) (ee k) = 0 := by
      have := lf_rep hG.rot.rot hn rfl (Ne.symm hak)
      simpa only [frot] using this
    have z2 : G (ee j) (ee a) (ee j) = 0 := by
      have := lf_rep hG.rot hn rfl (Ne.symm haj)
      simpa only [frot] using this
    rw [z1, z2, add_zero]
    cases e₁
    · exact lf_diag_ttt hG.flip hn haj hak hjk
    · exact lf_diag_ttt hG hn haj hak hjk
  cases d₁ <;> cases d₃
  · exact z hF rfl
  · exact lf_diag_ttf hF.flip hn haj hak hjk
  · exact lf_diag_ttf hF hn haj hak hjk
  · exact z hF rfl

/-- **The zero-one coordinate argument for `SL_n`** (`tensor:binary-insertion-support`): on the standard
basis, `F(e_a, e_b, e_c) = ℓ₁(a) δ_bc + ℓ₂(b) δ_ac + ℓ₃(c) δ_ab`, and a coefficient vanishes when
the two other positions have the same type. -/
theorem lin_coord (hF : LinForm d₁ d₂ d₃ F) (hn : 3 ≤ n) :
    ∃ ℓ₁ ℓ₂ ℓ₃ : Fin n → K, (d₂ = d₃ → ∀ a, ℓ₁ a = 0) ∧ (d₁ = d₃ → ∀ b, ℓ₂ b = 0) ∧
      (d₁ = d₂ → ∀ c, ℓ₃ c = 0) ∧ ∀ a b c : Fin n,
        F (ee a) (ee b) (ee c) = ℓ₁ a * (if b = c then 1 else 0) +
          ℓ₂ b * (if a = c then 1 else 0) + ℓ₃ c * (if a = b then 1 else 0) := by
  choose o ho using fun a : Fin n => (hyp_third_plane hn a a)
  refine ⟨fun a => F (ee a) (ee (o a)) (ee (o a)), fun b => F (ee (o b)) (ee b) (ee (o b)),
    fun c => F (ee (o c)) (ee (o c)) (ee c), ?_, ?_, ?_, ?_⟩
  · intro h a
    have := lf_rep hF.rot.rot hn h (ho a).1
    simpa only [frot] using this
  · intro h b
    have := lf_rep hF.rot hn h.symm (ho b).1
    simpa only [frot] using this
  · intro h c
    exact lf_rep hF hn h (ho c).1
  -- the constancy relations
  have C3 : ∀ a c : Fin n, a ≠ c → F (ee a) (ee a) (ee c) = F (ee (o c)) (ee (o c)) (ee c) :=
    fun a c hac => lf_const hF hn hac (ho c).1
  have C1 : ∀ a b : Fin n, b ≠ a → F (ee a) (ee b) (ee b) = F (ee a) (ee (o a)) (ee (o a)) := by
    intro a b hba
    have := lf_const hF.rot.rot hn hba (ho a).1
    simpa only [frot] using this
  have C2 : ∀ a b : Fin n, a ≠ b → F (ee a) (ee b) (ee a) = F (ee (o b)) (ee b) (ee (o b)) := by
    intro a b hab
    have := lf_const hF.rot hn hab (ho b).1
    simpa only [frot] using this
  have Z1 : d₂ = d₃ → ∀ a, F (ee a) (ee (o a)) (ee (o a)) = 0 := by
    intro h a
    have := lf_rep hF.rot.rot hn h (ho a).1
    simpa only [frot] using this
  have Z2 : d₁ = d₃ → ∀ b, F (ee (o b)) (ee b) (ee (o b)) = 0 := by
    intro h b
    have := lf_rep hF.rot hn h.symm (ho b).1
    simpa only [frot] using this
  have Z3 : d₁ = d₂ → ∀ c, F (ee (o c)) (ee (o c)) (ee c) = 0 := fun h c => lf_rep hF hn h (ho c).1
  -- the diagonal
  have D : ∀ a : Fin n, F (ee a) (ee a) (ee a) = F (ee a) (ee (o a)) (ee (o a)) +
      F (ee (o a)) (ee a) (ee (o a)) + F (ee (o a)) (ee (o a)) (ee a) := by
    intro a
    obtain ⟨j, hja, -⟩ := hyp_third_plane hn a a
    obtain ⟨k, hka, hkj⟩ := hyp_third_plane hn a j
    by_cases h12 : d₁ = d₂
    · rw [lf_diag hF hn h12 (Ne.symm hja) (Ne.symm hka) (Ne.symm hkj), C1 a k hka,
        C2 j a hja, Z3 h12 a, add_zero]
    · by_cases h23 : d₂ = d₃
      · have := lf_diag hF.rot.rot hn h23 (Ne.symm hja) (Ne.symm hka) (Ne.symm hkj)
        simp only [frot] at this
        rw [this, C2 k a hka, C3 j a hja, Z1 h23 a, zero_add]
      · have h13 : d₃ = d₁ := by
          cases d₁ <;> cases d₂ <;> cases d₃ <;> simp_all
        have := lf_diag hF.rot hn h13 (Ne.symm hja) (Ne.symm hka) (Ne.symm hkj)
        simp only [frot] at this
        rw [this, C3 k a hka, C1 a j hja, Z2 h13.symm a, add_zero]
        ring
  intro a b c
  by_cases hab : a = b <;> by_cases hbc : b = c <;> by_cases hac : a = c
  · subst hab hbc; simp only [ite_true, mul_one]; exact D a
  · exact absurd (hab.trans hbc) hac
  · exact absurd (hab.symm.trans hac) hbc
  · subst hab; simp [hbc, C3 a c hac]
  · exact absurd (hac.trans hbc.symm) hab
  · subst hbc; simp [hab, C1 a b (Ne.symm hab)]
  · subst hac; simp [hab, C2 a b hab, Ne.symm hab]
  · simp [hab, hbc, hac, lf_dist hF hab hac hbc]

end LinCoord

end GroupIso.W4PrA
