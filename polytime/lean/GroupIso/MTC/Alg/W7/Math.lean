import GroupIso.MTC.Lifting

/-!
# One radical layer of the lifting: the algebra

The facts about a radical layer `Λ = (F, *, J^i, J^{i+1})` (`Layer`, `MTC/Lifting.lean`) behind
the step of `thm:matrix-tuple-now`. Write `c(g) = (g⁻¹)^* g⁻¹ - 1`, the value at `0` of the affine
action `α_g(z) = (g⁻¹)^* z g⁻¹ + c(g)` (`lem:lifting-to-affine-transport`).

* `cR_mul`: `c(g k) = α_g(c(k))`, the cocycle identity.
* `cR_one_add`, `twist_one_add` (`thm:matrix-tuple-now`): for `y ∈ J^i`, `c(1 + y) ≡ y + y^*` and
  `(1 + y)` acts trivially on `J^i` modulo `J^{i+1}`; so `R_i = 1 + J^i` acts on `W_i` by the
  translations `E_i`, and trivially on `Q_i = W_i/E_i`.
* `cR_corr` (`thm:matrix-tuple-now`): if `c(a) - t = y + y^* + w` with `y ∈ J^i`, `w ∈ J^{i+1}`, then
  `c((1 + y) a) ≡ t (mod J^{i+1})`.
* `sol_of_cR` (`thm:matrix-tuple-now`): if `c(a) ≡ δ(x)`, then `a⁻¹ x` solves `x^* x ≡ h` modulo
  `J^{i+1}`.
* `cR_sub_mem_Im`: elements of `H_i` congruent modulo `J^i` have `c` congruent modulo `E_i`.
* `prod_one_add_sub` and `exists_close`: products of `1 + z_k` and the transfer of generation
  through corrections by `R_i`.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (Λ : Layer K A)

namespace Layer'

/-- `c(g) = (g⁻¹)^* g⁻¹ - 1`. -/
def cR (g : Aˣ) : A := Λ.σ ↑g⁻¹ * ↑g⁻¹ - 1

theorem neg_eq (Λ : Layer K A) (a : A) : -a = a := neg_eq_of_add_eq_zero_left (Λ.add_self a)

theorem sub_eq_add (Λ : Layer K A) (a b : A) : a - b = a + b := by rw [sub_eq_add_neg, neg_eq Λ]

/-- The cocycle identity `c(g k) = (g⁻¹)^* c(k) g⁻¹ + c(g)`. -/
theorem cR_mul (g k : Aˣ) : cR Λ (g * k) = Λ.twist g (cR Λ k) + cR Λ g := by
  simp only [cR, Layer.twist_apply, mul_inv_rev, Units.val_mul, Λ.σ.map_mul]
  noncomm_ring

variable {Λ}

/-- For `r = 1 + y`, `y ∈ J^i`: `r⁻¹ = 1 - y r⁻¹` with `y r⁻¹ ∈ J^i`. -/
theorem inv_eq {y : A} {r : Aˣ} (hr : (r : A) = 1 + y) : ((r⁻¹ : Aˣ) : A) = 1 - y * ↑r⁻¹ := by
  have h : (r : A) * ↑r⁻¹ = 1 := Units.mul_inv r
  rw [hr, add_mul, one_mul] at h
  rw [← h]; abel

theorem cR_one_add {y : A} (hy : y ∈ Λ.I) {r : Aˣ} (hr : (r : A) = 1 + y)
    (hr' : ((r⁻¹ : Aˣ) : A) ∈ Λ.F) : cR Λ r - (y + Λ.σ y) ∈ Λ.I' := by
  have hs0 := inv_eq hr
  unfold cR
  generalize ((r⁻¹ : Aˣ) : A) = s at hr' hs0 ⊢
  have hys : y * s ∈ Λ.I := Λ.I_mul_right s hr' y hy
  generalize hu : y * s = u at hys hs0
  have hu' : u = y - y * u := by
    rw [← hu]; conv_lhs => rw [hs0]
    rw [hu]; noncomm_ring
  have hyu : y * u ∈ Λ.I' := Λ.sq y hy _ hys
  have hsq : Λ.σ u * u ∈ Λ.I' := Λ.sq _ (Λ.I_star _ hys) _ hys
  have hσs : Λ.σ s = 1 - Λ.σ u := by rw [hs0, KInvolution.map_sub, KInvolution.map_one]
  have hσu : Λ.σ u = Λ.σ y - Λ.σ (y * u) := by
    conv_lhs => rw [hu']
    rw [KInvolution.map_sub]
  have e : Λ.σ s * s - 1 - (y + Λ.σ y) =
      Λ.σ (y * u) + y * u + Λ.σ u * u - ((y + Λ.σ y) + (y + Λ.σ y)) := by
    calc Λ.σ s * s - 1 - (y + Λ.σ y) = Λ.σ u * u - Λ.σ u - u - (y + Λ.σ y) := by
          rw [hσs, hs0]; noncomm_ring
      _ = Λ.σ u * u - (Λ.σ y - Λ.σ (y * u)) - (y - y * u) - (y + Λ.σ y) := by
          rw [← hσu, ← hu']
      _ = _ := by noncomm_ring
  rw [e, Λ.add_self, sub_zero]
  exact Λ.I'.add_mem (Λ.I'.add_mem (Λ.I'_star _ hyu) hyu) hsq

theorem twist_one_add {y : A} (hy : y ∈ Λ.I) {r : Aˣ} (hr : (r : A) = 1 + y)
    (hr' : ((r⁻¹ : Aˣ) : A) ∈ Λ.F) {z : A} (hz : z ∈ Λ.I) : Λ.twist r z - z ∈ Λ.I' := by
  have hs0 := inv_eq hr
  rw [Layer.twist_apply]
  generalize ((r⁻¹ : Aˣ) : A) = s at hr' hs0 ⊢
  have hys : y * s ∈ Λ.I := Λ.I_mul_right s hr' y hy
  generalize hu : y * s = u at hys hs0
  have hσs : Λ.σ s = 1 - Λ.σ u := by rw [hs0, KInvolution.map_sub, KInvolution.map_one]
  have e : Λ.σ s * z * s - z = Λ.σ u * z * u - Λ.σ u * z - z * u := by
    rw [hσs, hs0]; noncomm_ring
  rw [e]
  have h1 : Λ.σ u * z ∈ Λ.I' := Λ.sq _ (Λ.I_star _ hys) _ hz
  have h2 : z * u ∈ Λ.I' := Λ.sq _ hz _ hys
  refine Λ.I'.sub_mem (Λ.I'.sub_mem ?_ h1) h2
  exact Λ.I'_mul_right _ (Λ.I_le_F _ hys) _ h1

/-- **The correction** (`thm:matrix-tuple-now`): if `c(a) - t = y + y^* + w` with `y ∈ J^i`,
`w ∈ J^{i+1}` and `c(a) ∈ J^i`, then `c((1 + y) a) ≡ t (mod J^{i+1})`. -/
theorem cR_corr {a : Aˣ} (ha : cR Λ a ∈ Λ.I) {t y w : A} (hy : y ∈ Λ.I) (hw : w ∈ Λ.I')
    (he : cR Λ a - t = y + Λ.σ y + w) {r : Aˣ} (hr : (r : A) = 1 + y)
    (hr' : ((r⁻¹ : Aˣ) : A) ∈ Λ.F) : cR Λ (r * a) - t ∈ Λ.I' := by
  have h1 := twist_one_add hy hr hr' ha
  have h2 := cR_one_add hy hr hr'
  have e : cR Λ (r * a) - t = (Λ.twist r (cR Λ a) - cR Λ a) + (cR Λ r - (y + Λ.σ y)) +
      ((y + Λ.σ y) + (y + Λ.σ y)) + w := by
    rw [cR_mul]
    have : t = cR Λ a - (y + Λ.σ y + w) := by rw [← he]; abel
    rw [this]; abel
  rw [e, Λ.add_self, add_zero]
  exact Λ.I'.add_mem (Λ.I'.add_mem h1 h2) hw

/-- **The new solution** (`thm:matrix-tuple-now`): if `c(a) ≡ (x⁻¹)^* h x⁻¹ - 1 (mod J^{i+1})`, then
`x' = a⁻¹ x` satisfies `x'^* x' ≡ h (mod J^{i+1})`. -/
theorem sol_of_cR {a x : Aˣ} {h : A} (hx : (x : A) ∈ Λ.F)
    (ha : cR Λ a - (Λ.σ ↑x⁻¹ * h * ↑x⁻¹ - 1) ∈ Λ.I') :
    Λ.σ ↑(a⁻¹ * x) * ↑(a⁻¹ * x) - h ∈ Λ.I' := by
  have e : Λ.σ ↑(a⁻¹ * x) * ↑(a⁻¹ * x) - h =
      Λ.σ x * (cR Λ a - (Λ.σ ↑x⁻¹ * h * ↑x⁻¹ - 1)) * x := by
    have h1 := Λ.σ.star_mul_star_inv x
    have h2 : (↑x⁻¹ : A) * ↑x = 1 := Units.inv_mul x
    simp only [cR, Units.val_mul, Λ.σ.map_mul]
    calc Λ.σ ↑x * Λ.σ ↑a⁻¹ * (↑a⁻¹ * ↑x) - h
        = Λ.σ ↑x * Λ.σ ↑a⁻¹ * (↑a⁻¹ * ↑x) - (Λ.σ ↑x * Λ.σ ↑x⁻¹) * h * (↑x⁻¹ * ↑x) := by
          rw [h1, h2, one_mul, mul_one]
      _ = _ := by noncomm_ring
  rw [e]
  exact Λ.I'_mul₃ (Λ.F_star _ hx) hx ha

/-- `c(g) ∈ J^{i+1}` exactly when `g^* g ≡ 1 (mod J^{i+1})`, for `g, g⁻¹ ∈ F`. -/
theorem cR_mem_I'_iff {g : Aˣ} (hg : (g : A) ∈ Λ.F) (hg' : ((g⁻¹ : Aˣ) : A) ∈ Λ.F) :
    cR Λ g ∈ Λ.I' ↔ Λ.σ g * g - 1 ∈ Λ.I' := by
  have h1 := Λ.σ.star_mul_star_inv g
  have h2 := Λ.σ.star_inv_mul_star g
  have h3 : (g : A) * ↑g⁻¹ = 1 := Units.mul_inv g
  have h4 : (↑g⁻¹ : A) * ↑g = 1 := Units.inv_mul g
  constructor
  · intro h
    have e : Λ.σ g * g - 1 = -(Λ.σ g * cR Λ g * g) := by
      simp only [cR]
      calc Λ.σ ↑g * ↑g - 1 = Λ.σ ↑g * ↑g - (Λ.σ ↑g * Λ.σ ↑g⁻¹) * (↑g⁻¹ * ↑g) := by
            rw [h1, h4, one_mul]
        _ = _ := by noncomm_ring
    rw [e]
    exact Λ.I'.neg_mem (Λ.I'_mul₃ (Λ.F_star _ hg) hg h)
  · intro h
    have e : cR Λ g = -(Λ.σ ↑g⁻¹ * (Λ.σ g * g - 1) * ↑g⁻¹) := by
      simp only [cR]
      calc Λ.σ ↑g⁻¹ * ↑g⁻¹ - 1 = Λ.σ ↑g⁻¹ * ↑g⁻¹ - (Λ.σ ↑g⁻¹ * Λ.σ ↑g) * (↑g * ↑g⁻¹) := by
            rw [h2, h3, one_mul]
        _ = _ := by noncomm_ring
    rw [e]
    exact Λ.I'.neg_mem (Λ.I'_mul₃ (Λ.F_star _ hg') hg' h)

theorem cR_mem_Ker {g : Aˣ} (hg : g ∈ Λ.H) : cR Λ g ∈ Λ.Ker := Λ.cRaw_mem ⟨g, hg⟩

/-- Elements of `H_i` congruent modulo `J^i` have values of `c` congruent modulo `ImS`. -/
theorem cR_sub_mem_Im {g v : Aˣ} (hg : g ∈ Λ.H) (hv : v ∈ Λ.H) (hgv : (g : A) - v ∈ Λ.I) :
    cR Λ g - cR Λ v ∈ Λ.Im := by
  have hvF := ((Λ.mem_H).1 hv).2.1
  have hgF := ((Λ.mem_H).1 hg).1
  set y : A := ↑v⁻¹ * (↑g - ↑v)
  have hy : y ∈ Λ.I := Λ.I_mul_left _ hvF _ hgv
  have hr : ((v⁻¹ * g : Aˣ) : A) = 1 + y := by
    simp only [Units.val_mul, y, mul_sub, Units.inv_mul]; abel
  have hr' : (((v⁻¹ * g)⁻¹ : Aˣ) : A) ∈ Λ.F := by
    rw [mul_inv_rev, inv_inv, Units.val_mul]
    exact Λ.F.mul_mem ((Λ.mem_H).1 hg).2.1 ((Λ.mem_H).1 hv).1
  have h2 := cR_one_add hy hr hr'
  have hIm : cR Λ (v⁻¹ * g) ∈ Λ.Im := by
    refine (Λ.mem_Im).2 ⟨y, hy, cR Λ (v⁻¹ * g) - (y + Λ.σ y), h2, by abel⟩
  have e : cR Λ g - cR Λ v = Λ.twist v (cR Λ (v⁻¹ * g)) := by
    have := cR_mul Λ v (v⁻¹ * g)
    rw [mul_inv_cancel_left] at this
    rw [this]; abel
  rw [e]
  exact Λ.twist_mem_Im hv hIm

/-- `1 + z` for `z ∈ KerS` satisfies `(1 + z)^* (1 + z) ≡ 1 (mod J^{i+1})`. -/
theorem one_add_ker {z : A} (hz : z ∈ Λ.Ker) : Λ.σ (1 + z) * (1 + z) - 1 ∈ Λ.I' := by
  obtain ⟨hzI, hzI'⟩ := (Λ.mem_Ker).1 hz
  have e : Λ.σ (1 + z) * (1 + z) - 1 = (z + Λ.σ z) + Λ.σ z * z := by simp; noncomm_ring
  rw [e]
  exact Λ.I'.add_mem hzI' (Λ.sq _ (Λ.I_star _ hzI) _ hzI)

/-- Conversely, `1 + y` with `y ∈ J^i` and `(1 + y)^* (1 + y) ≡ 1 (mod J^{i+1})` has
`y ∈ KerS`. -/
theorem mem_Ker_of {y : A} (hy : y ∈ Λ.I) (h : Λ.σ (1 + y) * (1 + y) - 1 ∈ Λ.I') :
    y ∈ Λ.Ker := by
  refine (Λ.mem_Ker).2 ⟨hy, ?_⟩
  have e : y + Λ.σ y = (Λ.σ (1 + y) * (1 + y) - 1) - Λ.σ y * y := by simp; noncomm_ring
  rw [e]
  exact Λ.I'.sub_mem h (Λ.sq _ (Λ.I_star _ hy) _ hy)

/-- `∏ (1 + z_k) ≡ 1 + ∑ z_k (mod J^{i+1})` for `z_k ∈ J^i`. -/
theorem prod_one_add_sub (l : List A) (hl : ∀ z ∈ l, z ∈ Λ.I) :
    (l.map (fun z => 1 + z)).prod - (1 + l.sum) ∈ Λ.I' := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz := hl z List.mem_cons_self
    have ih' := ih fun w hw => hl w (List.mem_cons_of_mem _ hw)
    have hS : l.sum ∈ Λ.I := list_sum_mem fun w hw => hl w (List.mem_cons_of_mem _ hw)
    set P := (l.map (fun z => 1 + z)).prod
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have e : (1 + z) * P - (1 + (z + l.sum)) = (1 + z) * (P - (1 + l.sum)) + z * l.sum := by
      noncomm_ring
    rw [e]
    exact Λ.I'.add_mem (Λ.I'_mul_left _ (Λ.F.add_mem Λ.F.one_mem (Λ.I_le_F _ hz)) _ ih')
      (Λ.sq _ hz _ hS)

/-- **Transfer of generation** (`thm:matrix-tuple-now`): if every listed `g ∈ H_i` is congruent
modulo `J^i` to an element of a subgroup `Kg ≤ H_i`, then so is every element of `⟨gs⟩`. -/
theorem exists_close {gs : List Aˣ} (hgs : ∀ g ∈ gs, g ∈ Λ.H) {Kg : Subgroup Aˣ}
    (hK : Kg ≤ Λ.H) (hclose : ∀ g ∈ gs, ∃ k ∈ Kg, (k : A) - g ∈ Λ.I) :
    ∀ v ∈ Subgroup.closure {g | g ∈ gs}, ∃ v' ∈ Kg, (v' : A) - v ∈ Λ.I := by
  have hG : Subgroup.closure {g | g ∈ gs} ≤ Λ.H := (Subgroup.closure_le _).2 fun g hg => hgs g hg
  intro v hv
  induction hv using Subgroup.closure_induction with
  | mem g hg => exact hclose g hg
  | one => exact ⟨1, Kg.one_mem, by simp⟩
  | mul a b ha hb iha ihb =>
    obtain ⟨a', ha', ea⟩ := iha
    obtain ⟨b', hb', eb⟩ := ihb
    refine ⟨a' * b', Kg.mul_mem ha' hb', ?_⟩
    have e : ((a' * b' : Aˣ) : A) - ↑(a * b) = (↑a' - ↑a) * ↑b' + ↑a * (↑b' - ↑b) := by
      simp only [Units.val_mul]; noncomm_ring
    rw [e]
    exact Λ.I.add_mem (Λ.I_mul_right _ ((Λ.mem_H).1 (hK hb')).1 _ ea)
      (Λ.I_mul_left _ ((Λ.mem_H).1 (hG ha)).1 _ eb)
  | inv a ha iha =>
    obtain ⟨a', ha', ea⟩ := iha
    refine ⟨a'⁻¹, Kg.inv_mem ha', ?_⟩
    have e : ((a'⁻¹ : Aˣ) : A) - ↑a⁻¹ = -(↑a'⁻¹ * (↑a' - ↑a) * ↑a⁻¹) := by
      have h1 : (↑a'⁻¹ : A) * ↑a' = 1 := Units.inv_mul a'
      have h2 : (↑a : A) * ↑a⁻¹ = 1 := Units.mul_inv a
      calc ((a'⁻¹ : Aˣ) : A) - ↑a⁻¹ = ↑a'⁻¹ * (↑a * ↑a⁻¹) - (↑a'⁻¹ * ↑a') * ↑a⁻¹ := by
            rw [h1, h2, one_mul, mul_one]
        _ = _ := by noncomm_ring
    rw [e]
    exact Λ.I.neg_mem (Λ.I_mul₃ ((Λ.mem_H).1 (hK ha')).2.1 ((Λ.mem_H).1 (hG ha)).2.1 ea)

end Layer'

end GroupIso.W7MTC
