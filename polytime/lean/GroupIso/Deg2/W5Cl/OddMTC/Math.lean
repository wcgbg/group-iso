import GroupIso.MTC.Alg.W6.Nil

/-!
# Lifting through the radical in odd characteristic: the mathematics

`linear:represented-algebra-outputs`. Let `F ≤ E = M(n, K) × M(n, K)` be the `*`-algebra of eq. (4.2), `J = rad F`,
and let `c ∈ K` with `2 c = 1` (odd characteristic).

* **Newton step** (`newtonE`, `linear:represented-algebra-outputs`: `(eq:lift-correction)` with
  `y + J^{i+1} = δ(x)/2`). For a self-adjoint `h ∈ F^×` and `x ∈ F^×` with
  `e = x^* x - h ∈ J^k`, `k ≥ 1`, the element `x' = x - c x h⁻¹ e = x (1 - c h⁻¹ e)` lies in
  `F^×`, `x' - x ∈ J^k`, and `x'^* x' - h ∈ J^{k+1}` (`newtonE_spec`; in fact `∈ J^{2k}`).
  Iterating (`newtonE_iter_spec`) gives exact solutions, since `J` is nilpotent.
* **Generation of `U(F) ∩ (1 + J)`** (`linear:represented-algebra-outputs`). For `K_i = U(F) ∩ (1 + J^i)`, the map
  `1 + z ↦ z + J^{i+1}` has kernel `K_{i+1}` and its image is the skew-adjoint part of
  `J^i/J^{i+1}`; unitary lifts of `1 + skew(b)` for spanning sets `b` of the `J^i`, together with
  unitary lifts of generators of `U(F/J)`, generate `U(F)` (`unitary_mem_of_layers`,
  `unitary_mem_of_quot`). Here `skew z = c (z - z^*)`.
-/

namespace GroupIso.W7ClOdd

open GroupIso.MTC GroupIso.W6MTC

section Defs

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The Newton step `x ↦ x - c x h⁻¹ (x^* x - h)` (`linear:represented-algebra-outputs`). -/
def newtonE (c : K) (hinv h x : E n K) : E n K := x - c • (x * hinv * (estar n K x * x - h))

/-- The skew-adjoint part `skew z = c (z - z^*)`. -/
def skew (c : K) (z : E n K) : E n K := c • (z - estar n K z)

end Defs

variable {K : Type*} [Field K] {n : ℕ} {ι : Type*} {B : ι → Matrix (Fin n) (Fin n) K}

local notation "EE" => E n K
local notation "st" => estar n K
local notation "FF" => FAlg B
local notation "JJ" => radF B

/-! ### Powers of the radical -/

theorem mul_mem_pow {i j : ℕ} {a b : EE} (ha : a ∈ JJ ^ i) (hb : b ∈ JJ ^ j) :
    a * b ∈ JJ ^ (i + j) := by
  rw [pow_add]; exact Submodule.mul_mem_mul ha hb

theorem pow_two_le {k : ℕ} (hk : 1 ≤ k) : JJ ^ (k + k) ≤ JJ ^ (k + 1) := by
  have := radF_pow_le_pow (B := B) (k + 1) (by omega) (k - 1)
  rwa [show k + 1 + (k - 1) = k + k by omega] at this

theorem mem_pow_of_le {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) {z : EE} (hz : z ∈ JJ ^ j) :
    z ∈ JJ ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  exact radF_pow_le_pow i hi d hz

theorem pow_le_F {k : ℕ} (hk : 1 ≤ k) {z : EE} (hz : z ∈ JJ ^ k) : z ∈ FF :=
  (isFIdeal_radF_pow k hk).le z hz

theorem pow_mul_left {k : ℕ} (hk : 1 ≤ k) {a z : EE} (ha : a ∈ FF) (hz : z ∈ JJ ^ k) :
    a * z ∈ JJ ^ k := (isFIdeal_radF_pow k hk).mul_left a ha z hz

theorem pow_mul_right {k : ℕ} (hk : 1 ≤ k) {a z : EE} (ha : a ∈ FF) (hz : z ∈ JJ ^ k) :
    z * a ∈ JJ ^ k := (isFIdeal_radF_pow k hk).mul_right a ha z hz

theorem star_mem_pow {k : ℕ} (hk : 1 ≤ k) {z : EE} (hz : z ∈ JJ ^ k) : st z ∈ JJ ^ k :=
  estar_mem_radF_pow k hz hk

theorem estar_smul (a : K) (z : EE) : st (a • z) = a • st z := (estar n K).toLin.map_smul a z

/-! ### Units of `F` -/

/-- The inverse of a unit of `E` lying in `F` lies in `F` (`F` is finite-dimensional). -/
theorem inv_mem_FAlg [Finite ι] {u : (EE)ˣ} (hu : (u : EE) ∈ FF) : ((u⁻¹ : (EE)ˣ) : EE) ∈ FF := by
  let A := FF
  let φ : A →ₗ[K] A := LinearMap.mulLeft K ⟨u, hu⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have h := congrArg (fun c : A => ((u⁻¹ : (EE)ˣ) : EE) * (c : EE)) hab
    simp only [φ, LinearMap.mulLeft_apply, Subalgebra.coe_mul, ← mul_assoc, Units.inv_mul,
      one_mul] at h
    exact Subtype.ext h
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
  have h1 : (u : EE) * a = 1 := congrArg Subtype.val ha
  have : ((u⁻¹ : (EE)ˣ) : EE) = a := by
    calc ((u⁻¹ : (EE)ˣ) : EE) = ((u⁻¹ : (EE)ˣ) : EE) * (u * a) := by rw [h1, mul_one]
      _ = a := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact a.2

/-- An element `x (1 + y)` with `x ∈ F^×` and `y ∈ J` is a unit of `E`, with inverse in `F`. -/
theorem isUnit_mul_one_add {x y : EE} (hx : IsUnit x) (hy : y ∈ JJ) : IsUnit (x * (1 + y)) := by
  obtain ⟨u, hu, -⟩ := radF_unit hy
  exact hx.mul (hu ▸ u.isUnit)

/-! ### The Newton step -/

/-- The unitary group `U(F) = {u ∈ F^× : u^* u = 1}`. -/
def unitaryF (B : ι → Matrix (Fin n) (Fin n) K) : Subgroup (EE)ˣ where
  carrier := {u | (u : EE) ∈ FAlg B ∧ st u * u = 1}
  mul_mem' {a b} ha hb := by
    refine ⟨(FAlg B).mul_mem ha.1 hb.1, ?_⟩
    simp only [Units.val_mul, (estar n K).map_mul]
    rw [mul_assoc, ← mul_assoc (st (a : EE)), ha.2, one_mul, hb.2]
  one_mem' := ⟨(FAlg B).one_mem, by simp⟩
  inv_mem' {a} ha := by
    have hinv : ((a⁻¹ : (EE)ˣ) : EE) = st a := by
      calc ((a⁻¹ : (EE)ˣ) : EE) = st a * a * ((a⁻¹ : (EE)ˣ) : EE) := by rw [ha.2, one_mul]
        _ = st a := by rw [mul_assoc, a.mul_inv, mul_one]
    refine ⟨?_, ?_⟩
    · rw [hinv]; exact estar_mem_FAlg ha.1
    · rw [hinv, (estar n K).invol, ← hinv]; exact a.mul_inv

variable {c : K} (hc : 2 * c = 1)

include hc in
/-- **One Newton step** (`linear:represented-algebra-outputs`). -/
theorem newtonE_spec {hinv h x : EE} (hh : h ∈ FF) (hhs : st h = h) (hinvF : hinv ∈ FF)
    (hhi : hinv * h = 1) (hih : h * hinv = 1) (hxF : x ∈ FF) (hxu : IsUnit x) {k : ℕ}
    (hk : 1 ≤ k) (he : st x * x - h ∈ JJ ^ k) :
    newtonE c hinv h x ∈ FF ∧ IsUnit (newtonE c hinv h x) ∧ newtonE c hinv h x - x ∈ JJ ^ k ∧
      st (newtonE c hinv h x) * newtonE c hinv h x - h ∈ JJ ^ (k + 1) := by
  set e := st x * x - h with he_def
  set d := c • (hinv * e) with hd_def
  have heF : e ∈ FF := pow_le_F hk he
  have hes : st e = e := by
    rw [he_def, (estar n K).map_sub, (estar n K).map_mul, (estar n K).invol, hhs]
  have hinvs : st hinv = hinv := by
    have h1 : st hinv * h = 1 := by
      rw [← hhs, ← (estar n K).map_mul, hih, (estar n K).map_one]
    calc st hinv = st hinv * (h * hinv) := by rw [hih, mul_one]
      _ = hinv := by rw [← mul_assoc, h1, one_mul]
  have hdJ : d ∈ JJ ^ k := Submodule.smul_mem _ _ (pow_mul_left hk hinvF he)
  have hdsJ : st d ∈ JJ ^ k := star_mem_pow hk hdJ
  have hds : st d = c • (e * hinv) := by
    rw [hd_def, estar_smul, (estar n K).map_mul, hes, hinvs]
  have hx' : newtonE c hinv h x = x * (1 - d) := by
    show x - c • (x * hinv * e) = x * (1 - c • (hinv * e))
    rw [mul_sub x 1 (c • (hinv * e)), mul_one, mul_smul_comm, mul_assoc]
  have hdh : st d * h = c • e := by
    rw [hds, smul_mul_assoc, mul_assoc, hhi, mul_one]
  have hhd : h * d = c • e := by
    rw [hd_def, mul_smul_comm, ← mul_assoc, hih, one_mul]
  have hxx : st x * x = h + e := by rw [he_def]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx']
    exact (FAlg B).mul_mem hxF ((FAlg B).sub_mem (FAlg B).one_mem (pow_le_F hk hdJ))
  · rw [hx', sub_eq_add_neg]
    exact isUnit_mul_one_add hxu (Submodule.neg_mem _ (radF_pow_le_radF k hk hdJ))
  · rw [hx', mul_sub, mul_one, sub_sub_cancel_left]
    exact Submodule.neg_mem _ (pow_mul_left hk hxF hdJ)
  · have hcalc : st (x * (1 - d)) * (x * (1 - d)) - h =
        (e - st d * h - h * d) + (-(st d * e) - e * d + st d * (h * d) + st d * (e * d)) := by
      rw [(estar n K).map_mul, (estar n K).map_sub, (estar n K).map_one]
      calc (1 - st d) * st x * (x * (1 - d)) - h = (1 - st d) * (st x * x) * (1 - d) - h := by
            simp only [mul_assoc]
        _ = (1 - st d) * (h + e) * (1 - d) - h := by rw [hxx]
        _ = _ := by noncomm_ring
    have hzero : e - st d * h - h * d = 0 := by
      rw [hdh, hhd, sub_sub, ← add_smul, ← two_mul, hc, one_smul, sub_self]
    rw [hx', hcalc, hzero, zero_add]
    have h2 : ∀ a b : EE, a ∈ JJ ^ k → b ∈ JJ ^ k → a * b ∈ JJ ^ (k + 1) := fun a b ha hb =>
      pow_two_le hk (mul_mem_pow ha hb)
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.neg_mem _ (h2 _ _ hdsJ he)) (h2 _ _ he hdJ)) (h2 _ _ hdsJ
        (pow_mul_left hk hh hdJ))) (h2 _ _ hdsJ (pow_mul_right hk (pow_le_F hk hdJ) he))

include hc in
/-- **Iterated Newton steps**: after `m` steps from `x` with `x^* x - h ∈ J^k`, the error lies in
`J^{k+m}` and the change in `J^k`. -/
theorem newtonE_iter_spec {hinv h x : EE} (hh : h ∈ FF) (hhs : st h = h) (hinvF : hinv ∈ FF)
    (hhi : hinv * h = 1) (hih : h * hinv = 1) (hxF : x ∈ FF) (hxu : IsUnit x) {k : ℕ}
    (hk : 1 ≤ k) (he : st x * x - h ∈ JJ ^ k) (m : ℕ) :
    (newtonE c hinv h)^[m] x ∈ FF ∧ IsUnit ((newtonE c hinv h)^[m] x) ∧
      (newtonE c hinv h)^[m] x - x ∈ JJ ^ k ∧
      st ((newtonE c hinv h)^[m] x) * (newtonE c hinv h)^[m] x - h ∈ JJ ^ (k + m) := by
  induction m with
  | zero => simpa using ⟨hxF, hxu, he⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [Function.iterate_succ_apply']
    obtain ⟨g1, g2, g3, g4⟩ := newtonE_spec hc hh hhs hinvF hhi hih h1 h2 (by omega) h4
    refine ⟨g1, g2, ?_, by rwa [← Nat.add_assoc]⟩
    have := mem_pow_of_le hk (by omega) g3
    have hsum := Submodule.add_mem _ this h3
    rwa [sub_add_sub_cancel] at hsum

/-! ### Generation of the unitary group -/

omit hc in
theorem star_skew (z : EE) : st (skew c z) = -skew c z := by
  rw [skew, estar_smul, (estar n K).map_sub, (estar n K).invol, ← smul_neg, neg_sub]

theorem skew_mem_pow {k : ℕ} (hk : 1 ≤ k) {z : EE} (hz : z ∈ JJ ^ k) : skew c z ∈ JJ ^ k :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ hz (star_mem_pow hk hz))

include hc in
theorem sub_skew (z : EE) : z - skew c z = c • (st z + z) := by
  rw [skew]
  nth_rewrite 1 [show z = c • z + c • z by rw [← add_smul, ← two_mul, hc, one_smul]]
  rw [smul_sub, smul_add]; abel

/-- `skew` as a linear map. -/
def skewLin (c : K) : EE →ₗ[K] EE where
  toFun := skew c
  map_add' a b := by
    simp only [skew, (estar n K).map_add]; rw [← smul_add]; congr 1; abel
  map_smul' a z := by
    show c • (a • z - st (a • z)) = a • (c • (z - st z))
    rw [estar_smul, ← smul_sub, smul_comm]

/-- Products of elements congruent to `1 + s_j` modulo `J^{i+1}`, `s_j ∈ J^i`. -/
theorem mul_near {i : ℕ} (hi : 1 ≤ i) {a a' s s' : EE} (ha : a - 1 - s ∈ JJ ^ (i + 1))
    (hs : s ∈ JJ ^ i) (ha' : a' - 1 - s' ∈ JJ ^ (i + 1)) (hs' : s' ∈ JJ ^ i) :
    a * a' - 1 - (s + s') ∈ JJ ^ (i + 1) := by
  have hle : ∀ z, z ∈ JJ ^ (i + 1) → z ∈ JJ ^ i := fun z hz => radF_pow_succ_le i hi hz
  have h1 : a - 1 ∈ JJ ^ i := by
    have := Submodule.add_mem _ (hle _ ha) hs; rwa [sub_add_cancel] at this
  have h2 : a' - 1 ∈ JJ ^ i := by
    have := Submodule.add_mem _ (hle _ ha') hs'; rwa [sub_add_cancel] at this
  have e : a * a' - 1 - (s + s') = (a - 1) * (a' - 1) + (a - 1 - s) + (a' - 1 - s') := by
    noncomm_ring
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ (pow_two_le hi (mul_mem_pow h1 h2)) ha) ha'

theorem pow_near {i : ℕ} (hi : 1 ≤ i) {a s : EE} (ha : a - 1 - s ∈ JJ ^ (i + 1))
    (hs : s ∈ JJ ^ i) (m : ℕ) : a ^ m - 1 - m • s ∈ JJ ^ (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_near hi ih (Submodule.smul_of_tower_mem _ m hs) ha hs

theorem prod_near {i : ℕ} (hi : 1 ≤ i) (l : List ((EE)ˣ × EE))
    (hl : ∀ q ∈ l, (q.1 : EE) - 1 - q.2 ∈ JJ ^ (i + 1) ∧ q.2 ∈ JJ ^ i) :
    ((l.map Prod.fst).prod : EE) - 1 - (l.map Prod.snd).sum ∈ JJ ^ (i + 1) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Units.val_mul]
    have hq := hl q (by simp)
    have hl' : ∀ q ∈ l, (q.1 : EE) - 1 - q.2 ∈ JJ ^ (i + 1) ∧ q.2 ∈ JJ ^ i :=
      fun q' h => hl q' (by simp [h])
    have hsum : (l.map Prod.snd).sum ∈ JJ ^ i :=
      list_sum_mem fun z hz => by
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hz
        exact (hl' q' hq').2
    exact mul_near hi hq.1 hq.2 (ih hl') hsum

include hc in
/-- **The kernel `U(F) ∩ (1 + J)` is generated by the layer generators** (`linear:represented-algebra-outputs`).
Suppose `J^{T+1} = 0`, every element of `K` is a natural number, `Gp ≤ U(F)`, and for every layer
`1 ≤ i ≤ T` some family `b` spanning `J^i` has unitary lifts `γ_k ∈ Gp` of `1 + skew(b_k)`
modulo `J^{i+1}`. Then every `v ∈ U(F)` with `v - 1 ∈ J^i`, `i ≥ 1`, lies in `Gp`. -/
theorem unitary_mem_of_layers (Gp : Subgroup (E n K)ˣ) {T : ℕ} (hT : JJ ^ (T + 1) = ⊥) (hnat : ∀ a : K, ∃ m : ℕ, (m : K) = a)
    (hG : Gp ≤ unitaryF B)
    (hlay : ∀ i, 1 ≤ i → i ≤ T → ∃ (r : ℕ) (b : Fin r → EE) (γ : Fin r → (EE)ˣ),
      Submodule.span K (Set.range b) = JJ ^ i ∧ (∀ k, γ k ∈ Gp) ∧
        ∀ k, (γ k : EE) - 1 - skew c (b k) ∈ JJ ^ (i + 1))
    {i : ℕ} (hi : 1 ≤ i) {v : (EE)ˣ} (hv : v ∈ unitaryF B) (hv1 : (v : EE) - 1 ∈ JJ ^ i) : v ∈ Gp := by
  -- downward induction on `i`
  suffices H : ∀ d i, T + 1 - i ≤ d → 1 ≤ i → ∀ v : (EE)ˣ, v ∈ unitaryF B →
      (v : EE) - 1 ∈ JJ ^ i → v ∈ Gp from H _ i le_rfl hi v hv hv1
  intro d
  induction d with
  | zero =>
    intro i hd hi v _ hv1
    have hle := mem_pow_of_le (B := B) (by omega : 1 ≤ T + 1) (by omega : T + 1 ≤ i) hv1
    rw [hT, Submodule.mem_bot, sub_eq_zero] at hle
    have : v = 1 := Units.ext hle
    rw [this]; exact Gp.one_mem
  | succ d ih =>
    intro i hd hi v hv hv1
    by_cases hiT : T < i
    · exact ih i (by omega) hi v hv hv1
    obtain ⟨r, b, γ, hspan, hγG, hγ⟩ := hlay i hi (by omega)
    set z := (v : EE) - 1 with hz
    have hbJ : ∀ k, b k ∈ JJ ^ i := fun k => by
      rw [← hspan]; exact Submodule.subset_span ⟨k, rfl⟩
    -- the skew part of `z` is a combination of the `skew (b k)`
    have hskew : skew c z ∈ Submodule.span K (Set.range fun k => skew c (b k)) := by
      have hzs : z ∈ Submodule.span K (Set.range b) := by rw [hspan]; exact hv1
      have := Submodule.mem_map_of_mem (f := skewLin c) hzs
      rw [Submodule.map_span, ← Set.range_comp] at this
      exact this
    obtain ⟨cf, hcf⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hskew
    choose m hm using fun k => hnat (cf k)
    set l : List ((EE)ˣ × EE) := (List.finRange r).map fun k => (γ k ^ m k, m k • skew c (b k))
    set w : (EE)ˣ := (l.map Prod.fst).prod with hw
    have hwG : w ∈ Gp := by
      refine Gp.list_prod_mem fun g hg => ?_
      simp only [l, List.map_map, List.mem_map, Function.comp_apply] at hg
      obtain ⟨k, -, rfl⟩ := hg
      exact Gp.pow_mem (hγG k) _
    have hlsum : (l.map Prod.snd).sum = skew c z := by
      rw [← hcf, Fin.sum_univ_def]
      simp only [l, List.map_map, Function.comp_def]
      congr 1
      refine List.map_congr_left fun k _ => ?_
      rw [← hm k, Nat.cast_smul_eq_nsmul]
    have hwnear : (w : EE) - 1 - skew c z ∈ JJ ^ (i + 1) := by
      rw [← hlsum, hw]
      refine prod_near hi l fun q hq => ?_
      simp only [l, List.mem_map] at hq
      obtain ⟨k, -, rfl⟩ := hq
      refine ⟨?_, Submodule.smul_of_tower_mem _ _ (skew_mem_pow hi (hbJ k))⟩
      simp only [Units.val_pow_eq_pow_val]
      exact pow_near hi (hγ k) (skew_mem_pow hi (hbJ k)) (m k)
    -- `z ≡ skew z (mod J^{i+1})`
    have hvnear : (v : EE) - 1 - skew c z ∈ JJ ^ (i + 1) := by
      have hvs : st z + z = -(st z * z) := by
        have h1 := hv.2
        have hsv : st (v : EE) = st z + 1 := by
          rw [hz, (estar n K).map_sub, (estar n K).map_one, sub_add_cancel]
        have e2 : (v : EE) = z + 1 := by rw [hz, sub_add_cancel]
        rw [hsv, e2] at h1
        have key : st z * z + (st z + z) = 0 := by
          have e3 : (st z + 1) * (z + 1) = st z * z + (st z + z) + 1 := by noncomm_ring
          rw [e3] at h1
          exact add_eq_right.1 h1
        exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact key)
      have hzz : st z * z ∈ JJ ^ (i + 1) :=
        pow_two_le hi (mul_mem_pow (star_mem_pow hi hv1) hv1)
      have e : (v : EE) - 1 - skew c z = c • (st z + z) := by
        show z - skew c z = _
        exact sub_skew hc z
      rw [e, hvs]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hzz)
    have hdiff : (v : EE) - w ∈ JJ ^ (i + 1) := by
      have := Submodule.sub_mem _ hvnear hwnear
      rwa [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
    have hwU := hG hwG
    have hwi : ((w⁻¹ : (EE)ˣ) : EE) ∈ FF := (unitaryF B).inv_mem hwU |>.1
    have hnext : w⁻¹ * v ∈ Gp := by
      refine ih (i + 1) (by omega) (by omega) _ ((unitaryF B).mul_mem
        ((unitaryF B).inv_mem hwU) hv) ?_
      have e : ((w⁻¹ * v : (EE)ˣ) : EE) - 1 = ((w⁻¹ : (EE)ˣ) : EE) * ((v : EE) - w) := by
        rw [Units.val_mul, mul_sub, Units.inv_mul]
      rw [e]
      exact pow_mul_left (by omega) hwi hdiff
    have : v = w * (w⁻¹ * v) := by group
    rw [this]
    exact Gp.mul_mem hwG hnext

/-- **Unitary lifts of generators of `U(F/J)`** (`linear:represented-algebra-outputs`). If `Gp ≤ U(F)` contains
the elements of `U(F) ∩ (1 + J)` and, for every listed `g` (elements of `F^×`), an element of
`Gp` congruent to `g` modulo `J`, then every element of `F^×` in the group generated by the listed
elements is congruent modulo `J` to an element of `Gp`. -/
theorem near_of_mem_closure [Finite ι] (Gp : Subgroup (E n K)ˣ) {S : Set (EE)ˣ} (hS : ∀ g ∈ S, (g : EE) ∈ FF)
    (hlift : ∀ g ∈ S, ∃ g' ∈ Gp, (g : EE) - g' ∈ JJ) (hG : Gp ≤ unitaryF B) {w : (EE)ˣ}
    (hw : w ∈ Subgroup.closure S) : ∃ w' ∈ Gp, (w : EE) - w' ∈ JJ := by
  have hGF : ∀ g ∈ Gp, (g : EE) ∈ FF := fun g hg => (hG hg).1
  -- the predicate also records that `w` and `w⁻¹` lie in `F`
  suffices H : (w : EE) ∈ FF ∧ ((w⁻¹ : (EE)ˣ) : EE) ∈ FF ∧ ∃ w' ∈ Gp, (w : EE) - w' ∈ JJ from H.2.2
  induction hw using Subgroup.closure_induction with
  | mem g hg => exact ⟨hS g hg, inv_mem_FAlg (hS g hg), hlift g hg⟩
  | one => exact ⟨(FAlg B).one_mem, by simp [(FAlg B).one_mem], 1, Gp.one_mem, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨haF, haiF, a', ha'Gp, ha'⟩ := ha
    obtain ⟨hbF, hbiF, b', hb'Gp, hb'⟩ := hb
    refine ⟨(FAlg B).mul_mem haF hbF, by
      rw [mul_inv_rev, Units.val_mul]; exact (FAlg B).mul_mem hbiF haiF,
      a' * b', Gp.mul_mem ha'Gp hb'Gp, ?_⟩
    have e : ((a * b : (EE)ˣ) : EE) - (a' * b' : (EE)ˣ) =
        (a : EE) * ((b : EE) - b') + ((a : EE) - a') * b' := by
      simp only [Units.val_mul]; noncomm_ring
    rw [e]
    exact Submodule.add_mem _ (radF_mul_left haF hb') (radF_mul_right (hGF _ hb'Gp) ha')
  | inv a _ ha =>
    obtain ⟨haF, haiF, a', ha'Gp, ha'⟩ := ha
    refine ⟨haiF, by simpa using haF, a'⁻¹, Gp.inv_mem ha'Gp, ?_⟩
    have e : ((a⁻¹ : (EE)ˣ) : EE) - ((a'⁻¹ : (EE)ˣ) : EE) =
        ((a⁻¹ : (EE)ˣ) : EE) * ((a' : EE) - a) * ((a'⁻¹ : (EE)ˣ) : EE) := by
      rw [mul_sub, sub_mul, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one]
    rw [e]
    have := radF_mul_right ((Gp.inv_mem ha'Gp) |> hGF _) (radF_mul_left haiF
      (Submodule.neg_mem _ ha'))
    rwa [neg_sub] at this

end GroupIso.W7ClOdd
