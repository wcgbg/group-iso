import GroupIso.ThreeTensor.Alg3.W12Ax.MWitness

/-!
# Position operators on the tensor cube in characteristic three

Coordinates for the tensor cube `V ⊗ V ⊗ V` of `V = K^n` as functions on index triples
(`GroupIso.W11Ax.Idx`, with `h` acting by `GroupIso.W11Ax.act h = h ⊗ₖ h ⊗ₖ h`). The position
action of `S₃` commutes with every `act h` (`cubic:weight-multiplicities`: "The position action of `S_3`
commutes with the classical group"). This file defines the swap `sw` of the last two positions,
the rotation `rot`, the cyclic sum `cyc = 1 + rot + rot²` and `psi = rot - rot²`, and the
subspaces used for the pure cube in characteristic `3` (`cubic:detection`):

* `Tp3`, `Tm3`: symmetric and alternating in the last two positions (`T = Tp3 ⊕ Tm3`, `2 ≠ 0`);
* `Zp3 = Tp3 ∩ ker cyc`, `Zm3 = Tm3 ∩ ker cyc`;
* `Gam3`: the invariant tensors `Γ³V = (V^{⊗3})^{S₃}` (`cubic:ternary-pure-powers`);
* `Alt3`: the alternating tensors, `Lam3 = cyc(Tm3)` (the image of the alternating insertion
  `Λ³V → V^{⊗3}`, `cubic:ternary-pure-powers`; `Alt3 = Lam3`, `alt3_le_lam3`);
* `GamP3 = cyc(Tp3)`: the invariant tensors with zero diagonal (`symZero_le_gamP3`), the kernel of
  `Γ³V → V^{[1]}`.

In characteristic `3`: `cyc` maps `Tp3` onto `GamP3` with kernel `Zp3` and `Tm3` onto `Lam3` with
kernel `Zm3`; `psi` maps `Zp3` into `Lam3` with kernel `Gam3` and `Zm3` into `GamP3` with kernel
`Lam3`. These give the layers of the filtration used in `W16Ax/Classify.lean`.
-/

namespace GroupIso.W16Ax

open GroupIso.W11Ax Matrix

variable {K : Type} [Field K] {n : ℕ}

/-! ## The operators -/

/-- The swap of the last two positions: `(sw f)(i, j, k) = f(i, k, j)`. -/
def sw : (Idx n → K) →ₗ[K] (Idx n → K) where
  toFun f ι := f (ι.1, ι.2.2, ι.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rotation of the positions: `(rot f)(i, j, k) = f(k, i, j)`. -/
def rot : (Idx n → K) →ₗ[K] (Idx n → K) where
  toFun f ι := f (ι.2.2, ι.1, ι.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The cyclic sum `1 + rot + rot²`. -/
def cyc : (Idx n → K) →ₗ[K] (Idx n → K) := LinearMap.id + rot + rot ∘ₗ rot

/-- `psi = rot - rot²`. -/
def psi : (Idx n → K) →ₗ[K] (Idx n → K) := rot - rot ∘ₗ rot

/-- `1 - sw`, whose kernel is `Tp3`. -/
def pi3 : (Idx n → K) →ₗ[K] (Idx n → K) := LinearMap.id - sw

@[simp] theorem sw_apply (f : Idx n → K) (i j k : Fin n) : sw f (i, j, k) = f (i, k, j) := rfl

@[simp] theorem rot_apply (f : Idx n → K) (i j k : Fin n) : rot f (i, j, k) = f (k, i, j) := rfl

@[simp] theorem cyc_apply (f : Idx n → K) (i j k : Fin n) :
    cyc f (i, j, k) = f (i, j, k) + f (k, i, j) + f (j, k, i) := rfl

@[simp] theorem psi_apply (f : Idx n → K) (i j k : Fin n) :
    psi f (i, j, k) = f (k, i, j) - f (j, k, i) := rfl

@[simp] theorem pi3_apply (f : Idx n → K) (i j k : Fin n) :
    pi3 f (i, j, k) = f (i, j, k) - f (i, k, j) := rfl

theorem sw_act (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) : sw (act h f) = act h (sw f) :=
  W12Ax.act3_r23 h h h f

theorem rot_act (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) : rot (act h f) = act h (rot f) :=
  W12Ax.act3_r1 h h h f

theorem cyc_act (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) : cyc (act h f) = act h (cyc f) := by
  simp only [cyc, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, rot_act, map_add]

theorem psi_act (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) : psi (act h f) = act h (psi f) := by
  simp only [psi, LinearMap.sub_apply, LinearMap.comp_apply, rot_act, map_sub]

theorem pi3_act (h : Matrix (Fin n) (Fin n) K) (f : Idx n → K) : pi3 (act h f) = act h (pi3 f) := by
  simp only [pi3, LinearMap.sub_apply, LinearMap.id_apply, sw_act, map_sub]

/-! ## The subspaces -/

/-- Symmetric in the last two positions. -/
def Tp3 : Submodule K (Idx n → K) := LinearMap.ker (LinearMap.id - sw)

/-- Alternating in the last two positions. -/
def Tm3 : Submodule K (Idx n → K) := LinearMap.ker (LinearMap.id + sw)

/-- `Tp3 ∩ ker cyc`. -/
def Zp3 : Submodule K (Idx n → K) := Tp3 ⊓ LinearMap.ker cyc

/-- `Tm3 ∩ ker cyc`. -/
def Zm3 : Submodule K (Idx n → K) := Tm3 ⊓ LinearMap.ker cyc

/-- The invariant tensors `Γ³V = (V^{⊗3})^{S₃}`. -/
def Gam3 : Submodule K (Idx n → K) := Tp3 ⊓ LinearMap.ker (LinearMap.id - rot)

/-- The alternating tensors. -/
def Alt3 : Submodule K (Idx n → K) := Tm3 ⊓ LinearMap.ker (LinearMap.id - rot)

/-- `cyc(Tp3)`: the invariant tensors with zero diagonal. -/
def GamP3 : Submodule K (Idx n → K) := Tp3.map cyc

/-- `cyc(Tm3)`: the image of the alternating insertion `Λ³V → V^{⊗3}`. -/
def Lam3 : Submodule K (Idx n → K) := Tm3.map cyc

theorem mem_Tp3 {f : Idx n → K} : f ∈ Tp3 ↔ ∀ i j k, f (i, k, j) = f (i, j, k) := by
  simp only [Tp3, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h i j k
    exact (congrFun h (i, j, k)).symm
  · intro h
    funext ⟨i, j, k⟩
    exact (h i j k).symm

theorem mem_Tm3 {f : Idx n → K} : f ∈ Tm3 ↔ ∀ i j k, f (i, k, j) = -f (i, j, k) := by
  simp only [Tm3, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
  constructor
  · intro h i j k
    have := congrFun h (i, j, k)
    simp only [sw_apply, Pi.add_apply, Pi.zero_apply] at this
    linear_combination this
  · intro h
    funext ⟨i, j, k⟩
    simp only [sw_apply, Pi.add_apply, Pi.zero_apply]
    rw [h]
    ring

theorem mem_rotKer {f : Idx n → K} :
    f ∈ LinearMap.ker (LinearMap.id - rot) ↔ ∀ i j k, f (k, i, j) = f (i, j, k) := by
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h i j k
    exact (congrFun h (i, j, k)).symm
  · intro h
    funext ⟨i, j, k⟩
    exact (h i j k).symm

theorem mem_Gam3 {f : Idx n → K} :
    f ∈ Gam3 ↔ (∀ i j k, f (i, k, j) = f (i, j, k)) ∧ ∀ i j k, f (k, i, j) = f (i, j, k) := by
  simp only [Gam3, Submodule.mem_inf, mem_Tp3, mem_rotKer]

theorem mem_Alt3 {f : Idx n → K} :
    f ∈ Alt3 ↔ (∀ i j k, f (i, k, j) = -f (i, j, k)) ∧ ∀ i j k, f (k, i, j) = f (i, j, k) := by
  simp only [Alt3, Submodule.mem_inf, mem_Tm3, mem_rotKer]

theorem mem_ker_cyc {f : Idx n → K} :
    f ∈ LinearMap.ker cyc ↔ ∀ i j k, f (i, j, k) + f (k, i, j) + f (j, k, i) = 0 := by
  simp only [LinearMap.mem_ker]
  constructor
  · intro h i j k
    exact congrFun h (i, j, k)
  · intro h
    funext ⟨i, j, k⟩
    exact h i j k

/-! ## Invariance under every `act h` -/

/-- A subspace invariant under `act h` for every matrix `h`. -/
def AllInv (M : Submodule K (Idx n → K)) : Prop :=
  ∀ h : Matrix (Fin n) (Fin n) K, ∀ f ∈ M, act h f ∈ M

theorem allInv_ker {F : (Idx n → K) →ₗ[K] (Idx n → K)}
    (hF : ∀ h f, F (act h f) = act h (F f)) : AllInv (LinearMap.ker F) := by
  intro h f hf
  rw [LinearMap.mem_ker] at hf ⊢
  rw [hF, hf, map_zero]

theorem allInv_map {F : (Idx n → K) →ₗ[K] (Idx n → K)}
    (hF : ∀ h f, F (act h f) = act h (F f)) {M : Submodule K (Idx n → K)} (hM : AllInv M) :
    AllInv (M.map F) := by
  rintro h _ ⟨f, hf, rfl⟩
  exact ⟨act h f, hM h f hf, hF h f⟩

theorem AllInv.inf {M M' : Submodule K (Idx n → K)} (h₁ : AllInv M) (h₂ : AllInv M') :
    AllInv (M ⊓ M') := fun h f hf => ⟨h₁ h f hf.1, h₂ h f hf.2⟩

theorem allInv_Tp3 : AllInv (Tp3 : Submodule K (Idx n → K)) :=
  allInv_ker fun h f => by simp [sw_act]

theorem allInv_Tm3 : AllInv (Tm3 : Submodule K (Idx n → K)) :=
  allInv_ker fun h f => by simp [sw_act]

theorem allInv_rotKer : AllInv (LinearMap.ker (LinearMap.id - rot : (Idx n → K) →ₗ[K] _)) :=
  allInv_ker fun h f => by simp [rot_act]

theorem allInv_Zp3 : AllInv (Zp3 : Submodule K (Idx n → K)) :=
  allInv_Tp3.inf (allInv_ker cyc_act)

theorem allInv_Zm3 : AllInv (Zm3 : Submodule K (Idx n → K)) :=
  allInv_Tm3.inf (allInv_ker cyc_act)

theorem allInv_Gam3 : AllInv (Gam3 : Submodule K (Idx n → K)) := allInv_Tp3.inf allInv_rotKer

theorem allInv_GamP3 : AllInv (GamP3 : Submodule K (Idx n → K)) := allInv_map cyc_act allInv_Tp3

theorem allInv_Lam3 : AllInv (Lam3 : Submodule K (Idx n → K)) := allInv_map cyc_act allInv_Tm3

/-! ## The layers in characteristic three -/

section Three

variable (h3 : (3 : K) = 0)
include h3

omit h3 in
theorem two_ne_zero_of (h3 : (3 : K) = 0) : (2 : K) ≠ 0 := by
  intro h
  have : (1 : K) = 0 := by linear_combination h3 - h
  exact one_ne_zero this

omit h3 in
theorem cyc_mem_Gam3 {f : Idx n → K} (hf : f ∈ Tp3) : cyc f ∈ Gam3 := by
  rw [mem_Tp3] at hf
  rw [mem_Gam3]
  refine ⟨fun i j k => ?_, fun i j k => ?_⟩
  · simp only [cyc_apply]
    rw [hf i j k, hf j i k, hf k j i]
    ring
  · simp only [cyc_apply]
    ring

omit h3 in
theorem cyc_mem_Alt3 {f : Idx n → K} (hf : f ∈ Tm3) : cyc f ∈ Alt3 := by
  rw [mem_Tm3] at hf
  rw [mem_Alt3]
  refine ⟨fun i j k => ?_, fun i j k => ?_⟩
  · simp only [cyc_apply]
    rw [hf i j k, hf j i k, hf k j i]
    ring
  · simp only [cyc_apply]
    ring

theorem cyc_of_rot {f : Idx n → K} (hf : ∀ i j k, f (k, i, j) = f (i, j, k)) : cyc f = 0 := by
  funext ⟨i, j, k⟩
  simp only [cyc_apply, Pi.zero_apply]
  rw [hf i j k, show f (j, k, i) = f (i, j, k) from (hf j k i).symm]
  linear_combination f (i, j, k) * h3

theorem cyc_diag {f : Idx n → K} (i : Fin n) : cyc f (i, i, i) = 0 := by
  simp only [cyc_apply]
  linear_combination f (i, i, i) * h3

theorem gam3_le_zp3 : (Gam3 : Submodule K (Idx n → K)) ≤ Zp3 := fun _ hf =>
  ⟨hf.1, LinearMap.mem_ker.2 (cyc_of_rot h3 (mem_rotKer.1 hf.2))⟩

theorem alt3_le_zm3 : (Alt3 : Submodule K (Idx n → K)) ≤ Zm3 := fun _ hf =>
  ⟨hf.1, LinearMap.mem_ker.2 (cyc_of_rot h3 (mem_rotKer.1 hf.2))⟩

omit h3 in
theorem lam3_le_alt3 : (Lam3 : Submodule K (Idx n → K)) ≤ Alt3 := by
  rintro _ ⟨f, hf, rfl⟩
  exact cyc_mem_Alt3 hf

omit h3 in
theorem gamP3_le_gam3 : (GamP3 : Submodule K (Idx n → K)) ≤ Gam3 := by
  rintro _ ⟨f, hf, rfl⟩
  exact cyc_mem_Gam3 hf

theorem lam3_le_zm3 : (Lam3 : Submodule K (Idx n → K)) ≤ Zm3 :=
  lam3_le_alt3.trans (alt3_le_zm3 h3)

theorem gamP3_le_zp3 : (GamP3 : Submodule K (Idx n → K)) ≤ Zp3 :=
  gamP3_le_gam3.trans (gam3_le_zp3 h3)

omit h3 in
theorem rot_of_psi {f : Idx n → K} (hf : psi f = 0) : ∀ i j k, f (k, i, j) = f (i, j, k) := by
  intro i j k
  have h1 := congrFun hf (i, j, k)
  have h2 := congrFun hf (j, k, i)
  simp only [psi_apply, Pi.zero_apply] at h1 h2
  linear_combination -h2

theorem psi_mem_Alt3 {f : Idx n → K} (hf : f ∈ Zp3) : psi f ∈ Alt3 := by
  have hp := mem_Tp3.1 hf.1
  have hc := mem_ker_cyc.1 hf.2
  rw [mem_Alt3]
  refine ⟨fun i j k => ?_, fun i j k => ?_⟩
  · simp only [psi_apply]
    linear_combination hp j k i - hp k i j
  · simp only [psi_apply]
    linear_combination -(hc i j k) + f (j, k, i) * h3

theorem psi_mem_Gam3 {f : Idx n → K} (hf : f ∈ Zm3) : psi f ∈ Gam3 := by
  have hm := mem_Tm3.1 hf.1
  have hc := mem_ker_cyc.1 hf.2
  rw [mem_Gam3]
  refine ⟨fun i j k => ?_, fun i j k => ?_⟩
  · simp only [psi_apply]
    linear_combination hm j k i - hm k i j
  · simp only [psi_apply]
    linear_combination -(hc i j k) + f (j, k, i) * h3

omit h3 in
theorem psi_diag (f : Idx n → K) (i : Fin n) : psi f (i, i, i) = 0 := by
  simp

/-- Alternating tensors vanish on index triples with a repeated letter (`2 ≠ 0`). -/
theorem alt3_rep {f : Idx n → K} (hf : f ∈ Alt3) (i j : Fin n) :
    f (i, j, j) = 0 ∧ f (j, i, j) = 0 ∧ f (j, j, i) = 0 := by
  rw [mem_Alt3] at hf
  have h2 := two_ne_zero_of h3
  have e1 : f (i, j, j) = 0 := by
    have := hf.1 i j j
    have : (2 : K) * f (i, j, j) = 0 := by linear_combination this
    exact (mul_eq_zero.1 this).resolve_left h2
  refine ⟨e1, ?_, ?_⟩
  · rw [hf.2 i j j]; exact e1
  · rw [hf.2 j i j, hf.2 i j j]; exact e1

/-- **Alternating tensors lie in the image of the alternating insertion**: `Alt3 ≤ Lam3`, with the
preimage supported on index triples whose first letter is the smallest. -/
theorem alt3_le_lam3 : (Alt3 : Submodule K (Idx n → K)) ≤ Lam3 := by
  intro f hf
  have hrep := alt3_rep h3 hf
  have hf' := mem_Alt3.1 hf
  refine ⟨fun ι => if ι.1 < ι.2.1 ∧ ι.1 < ι.2.2 then f ι else 0, mem_Tm3.2 fun i j k => ?_, ?_⟩
  · simp only
    rw [hf'.1 i j k]
    simp only [and_comm (a := i < k)]
    split_ifs <;> simp
  · funext ⟨i, j, k⟩
    simp only [cyc_apply]
    have e2 : f (k, i, j) = f (i, j, k) := hf'.2 i j k
    have e3 : f (j, k, i) = f (i, j, k) := (hf'.2 j k i).symm
    rw [e2, e3]
    by_cases hij : i = j
    · subst hij; rw [(hrep k i).2.2]; simp
    by_cases hjk : j = k
    · subst hjk; rw [(hrep i j).1]; simp
    by_cases hik : i = k
    · subst hik; rw [(hrep j i).2.1]; simp
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    have hjk' : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
    have hik' : (i : ℕ) ≠ k := fun h => hik (Fin.ext h)
    simp only [Fin.lt_def]
    split_ifs <;> first | omega | ring1

/-- The weights of the preimage of an invariant tensor with zero diagonal under `cyc`. -/
def wP (ι : Idx n) : K :=
  if ι.2.1 = ι.2.2 then (if ι.1 = ι.2.1 then 0 else 1)
  else (if ι.1 < ι.2.1 ∧ ι.1 < ι.2.2 then 1 else 0)

omit h3 in
theorem wP_sw (i j k : Fin n) : (wP (i, k, j) : K) = wP (i, j, k) := by
  unfold wP
  simp only
  by_cases hjk : j = k
  · subst hjk; rfl
  · simp only [hjk, show ¬k = j from Ne.symm hjk, ↓reduceIte, and_comm]

omit h3 in
/-- **Invariant tensors with zero diagonal lie in `cyc(Tp3)`.** -/
theorem symZero_le_gamP3 {f : Idx n → K} (hf : f ∈ Gam3) (hd : ∀ i, f (i, i, i) = 0) :
    f ∈ GamP3 := by
  have hf' := mem_Gam3.1 hf
  refine ⟨fun ι => wP ι * f ι, mem_Tp3.2 fun i j k => ?_, ?_⟩
  · rw [hf'.1 i j k, wP_sw]
  · funext ⟨i, j, k⟩
    simp only [cyc_apply]
    have e2 : f (k, i, j) = f (i, j, k) := hf'.2 i j k
    have e3 : f (j, k, i) = f (i, j, k) := (hf'.2 j k i).symm
    rw [e2, e3]
    by_cases hall : i = j ∧ j = k
    · obtain ⟨rfl, rfl⟩ := hall
      rw [hd]; ring
    unfold wP
    simp only [Fin.lt_def]
    have hne : ¬((i : ℕ) = j ∧ (j : ℕ) = k) := fun h =>
      hall ⟨Fin.ext h.1, Fin.ext h.2⟩
    simp only [Fin.ext_iff]
    split_ifs <;> first | omega | ring1

end Three

end GroupIso.W16Ax
