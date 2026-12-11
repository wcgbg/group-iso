import GroupIso.Prelim.AffineCocycle
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Lifting solutions of `x^* x = h` through a radical layer

`subsec:lifting`: §4.4 "Finding all solutions that can be lifted", up to and including the proof
of `lem:lifting-to-affine-transport`.

The setting is a `K`-algebra `A` (the paper's `E = M(n,q) × M(n,q)`) with a `K`-linear involutive
anti-automorphism `*` (the paper's exchange-transpose `(U,V)^* = (Vᵗ, Uᵗ)`), a `*`-stable unital
subalgebra `F`, and two `*`-stable two-sided ideals `I' ≤ I` of `F` (the paper's `J^{i+1} ≤ J^i`,
with `J = rad F` and `i ≥ 1`). The facts about `J^i` that the paper's argument uses are recorded as
the fields of `Layer`:

* `I · I ⊆ I'` (the paper's `J^{2i} ⊆ J^{i+1}`, using `i ≥ 1`);
* `1 + y` is a unit of `F` for `y ∈ I` (`J` is nilpotent);
* the characteristic is `2`.

The proofs below use nothing else, so they apply to every radical layer of the paper's `F`.

## The obstruction space

The paper puts `M_i = J^i/J^{i+1}`, `s_i(y + J^{i+1}) = y^* + J^{i+1}` and
`Q_i = ker(1 + s_i)/im(1 + s_i)` (`eq:Qi_def`). We use the equivalent description

  `Q = Ker / Im`, `Ker = {z ∈ I : z + z^* ∈ I'}`, `Im = {y + y^* + w : y ∈ I, w ∈ I'}`,

which is canonically isomorphic to `Q_i` by the third isomorphism theorem
(`ker(1 + s_i) = Ker/I'`, `im(1 + s_i) = Im/I'`).

## Main results

* `Layer.H`: the group `H_i = {g ∈ F^× : g^* g ≡ 1 (mod I)}`.
* `Layer.L`, `Layer.c`: the affine action `α_g(u) = L_g(u) + c_g` of `H_i` on `Q`, with
  `L_g[z] = [(g⁻¹)^* z g⁻¹]` and `c_g = [(g⁻¹)^* g⁻¹ - 1]`.
* `Layer.obs`: the obstruction class `obs(x) = [(x⁻¹)^* h x⁻¹ - 1]` of a solution modulo `I`.
* `Layer.obs_eq_zero_iff`: `obs(x) = 0` exactly when `x` lifts to a solution modulo `I'`
  (`subsec:lifting`).
* `lem_lifting_to_affine_transport` (**`lem:lifting-to-affine-transport`**).
* `Layer.cand_iff_mem_coset`: the solutions modulo `J^i` form the coset `H_i x` (`subsec:lifting`).
-/

namespace GroupIso.MTC

/-- A `K`-linear involutive anti-automorphism `a ↦ a^*` of a `K`-algebra. -/
structure KInvolution (K A : Type*) [CommRing K] [Ring A] [Algebra K A] where
  /-- The underlying linear map. -/
  toLin : A →ₗ[K] A
  map_mul' : ∀ a b, toLin (a * b) = toLin b * toLin a
  invol' : ∀ a, toLin (toLin a) = a

namespace KInvolution

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (σ : KInvolution K A)

instance : CoeFun (KInvolution K A) (fun _ => A → A) := ⟨fun σ => σ.toLin⟩

theorem map_mul (a b : A) : σ (a * b) = σ b * σ a := σ.map_mul' a b

@[simp] theorem invol (a : A) : σ (σ a) = a := σ.invol' a

@[simp] theorem map_add (a b : A) : σ (a + b) = σ a + σ b := σ.toLin.map_add a b

@[simp] theorem map_sub (a b : A) : σ (a - b) = σ a - σ b := σ.toLin.map_sub a b

@[simp] theorem map_zero : σ 0 = 0 := σ.toLin.map_zero

@[simp] theorem map_one : σ 1 = 1 := by
  have h := σ.map_mul (σ 1) 1
  rw [mul_one, σ.invol, mul_one] at h
  exact h.symm

theorem map_mul₃ (a b c : A) : σ (a * b * c) = σ c * σ b * σ a := by
  rw [σ.map_mul, σ.map_mul, mul_assoc]

/-- `(g⁻¹)^* g^* = 1`. -/
theorem star_inv_mul_star (g : Aˣ) : σ ↑g⁻¹ * σ ↑g = 1 := by
  rw [← σ.map_mul, Units.mul_inv, σ.map_one]

/-- `g^* (g⁻¹)^* = 1`. -/
theorem star_mul_star_inv (g : Aˣ) : σ ↑g * σ ↑g⁻¹ = 1 := by
  rw [← σ.map_mul, Units.inv_mul, σ.map_one]

end KInvolution

/-- A radical layer: the data `(F, *, J^i, J^{i+1})` of one lifting step of `subsec:lifting`,
with the properties of `J^i` that the paper's argument uses (see the module docstring). -/
structure Layer (K A : Type*) [CommRing K] [Ring A] [Algebra K A] where
  /-- The involution `*`. -/
  σ : KInvolution K A
  /-- The `*`-algebra `F`. -/
  F : Subalgebra K A
  /-- `I = J^i`. -/
  I : Submodule K A
  /-- `I' = J^{i+1}`. -/
  I' : Submodule K A
  two : (2 : A) = 0
  F_star : ∀ a ∈ F, σ a ∈ F
  I_le_F : ∀ z ∈ I, z ∈ F
  I'_le_I : I' ≤ I
  I_star : ∀ z ∈ I, σ z ∈ I
  I'_star : ∀ z ∈ I', σ z ∈ I'
  I_mul_left : ∀ a ∈ F, ∀ z ∈ I, a * z ∈ I
  I_mul_right : ∀ a ∈ F, ∀ z ∈ I, z * a ∈ I
  I'_mul_left : ∀ a ∈ F, ∀ z ∈ I', a * z ∈ I'
  I'_mul_right : ∀ a ∈ F, ∀ z ∈ I', z * a ∈ I'
  /-- `J^i J^i ⊆ J^{i+1}`, as `i ≥ 1`. -/
  sq : ∀ y ∈ I, ∀ z ∈ I, y * z ∈ I'
  /-- `1 + y` is a unit of `F` for `y ∈ J^i`, as `J` is nilpotent. -/
  unit : ∀ y ∈ I, ∃ u : Aˣ, (u : A) = 1 + y ∧ ((u⁻¹ : Aˣ) : A) ∈ F

namespace Layer

variable {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (Λ : Layer K A)

theorem add_self (Λ : Layer K A) (a : A) : a + a = 0 := by
  rw [← two_mul, Λ.two, zero_mul]

theorem I_mul₃ {a b : A} (ha : a ∈ Λ.F) (hb : b ∈ Λ.F) {z : A} (hz : z ∈ Λ.I) :
    a * z * b ∈ Λ.I :=
  Λ.I_mul_right b hb _ (Λ.I_mul_left a ha z hz)

theorem I'_mul₃ {a b : A} (ha : a ∈ Λ.F) (hb : b ∈ Λ.F) {z : A} (hz : z ∈ Λ.I') :
    a * z * b ∈ Λ.I' :=
  Λ.I'_mul_right b hb _ (Λ.I'_mul_left a ha z hz)

/-! ### The obstruction space -/

/-- `Ker = {z ∈ I : z + z^* ∈ I'}`, the preimage of `ker(1 + s_i)` in `J^i`. -/
def Ker : Submodule K A := Λ.I ⊓ Λ.I'.comap (LinearMap.id + Λ.σ.toLin)

/-- `Im = {y + y^* + w : y ∈ I, w ∈ I'}`, the preimage of `im(1 + s_i)` in `J^i`. -/
def Im : Submodule K A := Λ.I.map (LinearMap.id + Λ.σ.toLin) ⊔ Λ.I'

theorem mem_Ker {z : A} : z ∈ Λ.Ker ↔ z ∈ Λ.I ∧ z + Λ.σ z ∈ Λ.I' := by
  simp [Ker]

theorem mem_Im {z : A} : z ∈ Λ.Im ↔ ∃ y ∈ Λ.I, ∃ w ∈ Λ.I', y + Λ.σ y + w = z := by
  simp only [Im, Submodule.mem_sup, Submodule.mem_map, LinearMap.add_apply, LinearMap.id_apply]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, w, hw, rfl⟩
    exact ⟨y, hy, w, hw, rfl⟩
  · rintro ⟨y, hy, w, hw, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, w, hw, rfl⟩

/-- `im(1 + s_i) ⊆ ker(1 + s_i)`, as `(1 + s_i)² = 0` in characteristic `2`. -/
theorem Im_le_Ker : Λ.Im ≤ Λ.Ker := by
  intro z hz
  obtain ⟨y, hy, w, hw, rfl⟩ := Λ.mem_Im.1 hz
  refine Λ.mem_Ker.2 ⟨Λ.I.add_mem (Λ.I.add_mem hy (Λ.I_star y hy)) (Λ.I'_le_I hw), ?_⟩
  have e : y + Λ.σ y + w + Λ.σ (y + Λ.σ y + w) = (y + Λ.σ y + (y + Λ.σ y)) + (w + Λ.σ w) := by
    simp only [KInvolution.map_add, KInvolution.invol]; abel
  rw [e, Λ.add_self, zero_add]
  exact Λ.I'.add_mem hw (Λ.I'_star w hw)

/-- The obstruction space `Q_i = ker(1 + s_i)/im(1 + s_i)`, as `Ker/Im`. -/
abbrev Q : Type _ := ↥Λ.Ker ⧸ Λ.Im.comap Λ.Ker.subtype

/-- The class `[z] ∈ Q` of `z ∈ Ker`. -/
def cls (z : Λ.Ker) : Λ.Q := Submodule.Quotient.mk z

theorem cls_eq_zero_iff (z : Λ.Ker) : Λ.cls z = 0 ↔ (z : A) ∈ Λ.Im := by
  simp [cls, Submodule.Quotient.mk_eq_zero]

/-! ### The group `H_i` -/

/-- `H_i = {g ∈ F^× : g^* g ≡ 1 (mod J^i)}`. -/
def H : Subgroup Aˣ where
  carrier := {g | (g : A) ∈ Λ.F ∧ ((g⁻¹ : Aˣ) : A) ∈ Λ.F ∧ Λ.σ g * g - 1 ∈ Λ.I}
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Units.val_one, inv_one, Λ.σ.map_one, mul_one, sub_self]
    exact ⟨Λ.F.one_mem, Λ.F.one_mem, Λ.I.zero_mem⟩
  mul_mem' := by
    rintro g k ⟨hg, hg', hgI⟩ ⟨hk, hk', hkI⟩
    refine ⟨Λ.F.mul_mem hg hk, ?_, ?_⟩
    · rw [mul_inv_rev, Units.val_mul]; exact Λ.F.mul_mem hk' hg'
    · have e : Λ.σ ↑(g * k) * ↑(g * k) - 1 =
          Λ.σ k * (Λ.σ g * g - 1) * k + (Λ.σ k * k - 1) := by
        simp only [Units.val_mul, Λ.σ.map_mul]; noncomm_ring
      rw [e]
      exact Λ.I.add_mem (Λ.I_mul₃ (Λ.F_star _ hk) hk hgI) hkI
  inv_mem' := by
    rintro g ⟨hg, hg', hgI⟩
    refine ⟨hg', by rw [inv_inv]; exact hg, ?_⟩
    have e : Λ.σ ↑g⁻¹ * ↑g⁻¹ - 1 = Λ.σ ↑g⁻¹ * (-(Λ.σ g * g - 1)) * ↑g⁻¹ := by
      have h1 := Λ.σ.star_inv_mul_star g
      calc Λ.σ ↑g⁻¹ * ↑g⁻¹ - 1 = Λ.σ ↑g⁻¹ * ↑g⁻¹ - (Λ.σ ↑g⁻¹ * Λ.σ ↑g) * (↑g * ↑g⁻¹) := by
            rw [h1, Units.mul_inv, one_mul]
        _ = _ := by noncomm_ring
    rw [e]
    exact Λ.I_mul₃ (Λ.F_star _ hg') hg' (Λ.I.neg_mem hgI)

theorem mem_H {g : Aˣ} :
    g ∈ Λ.H ↔ (g : A) ∈ Λ.F ∧ ((g⁻¹ : Aˣ) : A) ∈ Λ.F ∧ Λ.σ g * g - 1 ∈ Λ.I := Iff.rfl

/-! ### The affine action -/

/-- The linear map `z ↦ (g⁻¹)^* z g⁻¹`. -/
def twist (g : Aˣ) : A →ₗ[K] A :=
  LinearMap.mulRight K (↑g⁻¹ : A) ∘ₗ LinearMap.mulLeft K (Λ.σ ↑g⁻¹)

@[simp] theorem twist_apply (g : Aˣ) (z : A) : Λ.twist g z = Λ.σ ↑g⁻¹ * z * ↑g⁻¹ := rfl

theorem twist_mul (g k : Aˣ) (z : A) : Λ.twist (g * k) z = Λ.twist g (Λ.twist k z) := by
  simp only [twist_apply, mul_inv_rev, Units.val_mul, Λ.σ.map_mul, mul_assoc]

theorem twist_one (z : A) : Λ.twist 1 z = z := by simp

theorem twist_mem_Ker {g : Aˣ} (hg : g ∈ Λ.H) {z : A} (hz : z ∈ Λ.Ker) : Λ.twist g z ∈ Λ.Ker := by
  obtain ⟨-, hg', -⟩ := hg
  obtain ⟨hzI, hzI'⟩ := Λ.mem_Ker.1 hz
  refine Λ.mem_Ker.2 ⟨Λ.I_mul₃ (Λ.F_star _ hg') hg' hzI, ?_⟩
  have e : Λ.twist g z + Λ.σ (Λ.twist g z) = Λ.σ ↑g⁻¹ * (z + Λ.σ z) * ↑g⁻¹ := by
    simp only [twist_apply, Λ.σ.map_mul₃, KInvolution.invol]; noncomm_ring
  rw [e]
  exact Λ.I'_mul₃ (Λ.F_star _ hg') hg' hzI'

theorem twist_mem_Im {g : Aˣ} (hg : g ∈ Λ.H) {z : A} (hz : z ∈ Λ.Im) : Λ.twist g z ∈ Λ.Im := by
  obtain ⟨-, hg', -⟩ := hg
  obtain ⟨y, hy, w, hw, rfl⟩ := Λ.mem_Im.1 hz
  refine Λ.mem_Im.2 ⟨Λ.twist g y, Λ.I_mul₃ (Λ.F_star _ hg') hg' hy, Λ.twist g w,
    Λ.I'_mul₃ (Λ.F_star _ hg') hg' hw, ?_⟩
  simp only [twist_apply, Λ.σ.map_mul₃, KInvolution.invol]; noncomm_ring

/-- The linear map `L_g` on `Q` induced by `twist g`. -/
def Lmap (g : Λ.H) : Λ.Q →ₗ[K] Λ.Q :=
  Submodule.mapQ _ _ ((Λ.twist g).restrict fun _ hz => Λ.twist_mem_Ker g.2 hz)
    (fun z hz => by
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hz ⊢
      exact Λ.twist_mem_Im g.2 hz)

theorem Lmap_cls (g : Λ.H) (z : Λ.Ker) :
    Λ.Lmap g (Λ.cls z) = Λ.cls ⟨Λ.twist g z, Λ.twist_mem_Ker g.2 z.2⟩ := rfl

/-- The linear part `L` of the affine action of `H_i` on `Q_i`. -/
def L : Representation K Λ.H Λ.Q where
  toFun := Λ.Lmap
  map_one' := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    change Λ.Lmap 1 (Λ.cls z) = Λ.cls z
    rw [Lmap_cls]
    congr 1
    exact Subtype.ext (Λ.twist_one z)
  map_mul' g k := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
    change Λ.Lmap (g * k) (Λ.cls z) = Λ.Lmap g (Λ.Lmap k (Λ.cls z))
    rw [Lmap_cls, Lmap_cls, Lmap_cls]
    congr 1
    exact Subtype.ext (Λ.twist_mul g k z)

theorem L_cls (g : Λ.H) (z : Λ.Ker) :
    Λ.L g (Λ.cls z) = Λ.cls ⟨Λ.twist g z, Λ.twist_mem_Ker g.2 z.2⟩ := rfl

/-- `(g⁻¹)^* g⁻¹ - 1 ∈ Ker` for `g ∈ H_i`. -/
theorem cRaw_mem (g : Λ.H) : Λ.σ ↑(g : Aˣ)⁻¹ * ↑(g : Aˣ)⁻¹ - 1 ∈ Λ.Ker := by
  have hI := ((Λ.mem_H).1 (Λ.H.inv_mem g.2)).2.2
  refine Λ.mem_Ker.2 ⟨hI, ?_⟩
  have e : Λ.σ (Λ.σ ↑(g : Aˣ)⁻¹ * ↑(g : Aˣ)⁻¹ - 1) = Λ.σ ↑(g : Aˣ)⁻¹ * ↑(g : Aˣ)⁻¹ - 1 := by
    simp [Λ.σ.map_mul]
  rw [e, Λ.add_self]
  exact Λ.I'.zero_mem

/-- The translation part `c_g = [(g⁻¹)^* g⁻¹ - 1]` of the affine action. -/
def c (g : Λ.H) : Λ.Q := Λ.cls ⟨_, Λ.cRaw_mem g⟩

/-- `c` is a 1-cocycle for `L`: `c_{gk} = c_g + L_g(c_k)` (`lem:lifting-to-affine-transport`). -/
theorem c_cocycle : AffCocycle Λ.L Λ.c := by
  intro g k
  unfold c
  rw [L_cls]
  simp only [cls]
  rw [← Submodule.Quotient.mk_add]
  congr 1
  apply Subtype.ext
  simp only [Subgroup.coe_mul, mul_inv_rev, Units.val_mul, Submodule.coe_add,
    twist_apply, Λ.σ.map_mul]
  noncomm_ring

/-! ### Obstruction classes -/

variable (h : A)

/-- The normalized error `(x⁻¹)^* h x⁻¹ - 1` of a candidate `x`. -/
def δ (x : Aˣ) : A := Λ.σ ↑x⁻¹ * h * ↑x⁻¹ - 1

/-- A solution modulo `J^i`: `x ∈ F^×` with `x^* x ≡ h (mod J^i)`. -/
def Cand (x : Aˣ) : Prop := (x : A) ∈ Λ.F ∧ ((x⁻¹ : Aˣ) : A) ∈ Λ.F ∧ Λ.σ x * x - h ∈ Λ.I

/-- The obstruction class `obs_i(x) = [(x⁻¹)^* h x⁻¹ - 1] ∈ Q_i` (`subsec:lifting`). It is defined
as `0` when the error does not lie in `Ker`, which does not happen for candidates
(`δ_mem_Ker`). -/
noncomputable def obs (x : Aˣ) : Λ.Q := by
  classical
  exact if hδ : Λ.δ h x ∈ Λ.Ker then Λ.cls ⟨_, hδ⟩ else 0

variable {h}

/-- The rewriting `h = x^* ((x⁻¹)^* h x⁻¹) x`. -/
theorem h_eq (x : Aˣ) : h = Λ.σ x * (Λ.σ ↑x⁻¹ * h * ↑x⁻¹) * x := by
  have h1 := Λ.σ.star_mul_star_inv x
  calc h = (Λ.σ ↑x * Λ.σ ↑x⁻¹) * h * (↑x⁻¹ * ↑x) := by rw [h1, Units.inv_mul, one_mul, mul_one]
    _ = _ := by noncomm_ring

theorem δ_mem_Ker (_hhF : h ∈ Λ.F) (hh : Λ.σ h = h) {x : Aˣ} (hx : Λ.Cand h x) :
    Λ.δ h x ∈ Λ.Ker := by
  obtain ⟨hxF, hxF', hxI⟩ := hx
  have hδ : Λ.δ h x = Λ.σ ↑x⁻¹ * (-(Λ.σ x * x - h)) * ↑x⁻¹ := by
    have h1 := Λ.σ.star_inv_mul_star x
    calc Λ.δ h x = Λ.σ ↑x⁻¹ * h * ↑x⁻¹ - (Λ.σ ↑x⁻¹ * Λ.σ ↑x) * (↑x * ↑x⁻¹) := by
          rw [δ, h1, Units.mul_inv, one_mul]
      _ = _ := by noncomm_ring
  refine Λ.mem_Ker.2 ⟨hδ ▸ Λ.I_mul₃ (Λ.F_star _ hxF') hxF' (Λ.I.neg_mem hxI), ?_⟩
  have e : Λ.σ (Λ.δ h x) = Λ.δ h x := by simp [δ, Λ.σ.map_mul₃, hh]
  rw [e, Λ.add_self]
  exact Λ.I'.zero_mem

theorem obs_eq (hhF : h ∈ Λ.F) (hh : Λ.σ h = h) {x : Aˣ} (hx : Λ.Cand h x) :
    Λ.obs h x = Λ.cls ⟨_, Λ.δ_mem_Ker hhF hh hx⟩ := by
  simp [obs, Λ.δ_mem_Ker hhF hh hx]

/-- The candidates modulo `J^i` are closed under left multiplication by `H_i`. -/
theorem Cand.mul {x : Aˣ} (hx : Λ.Cand h x) {g : Aˣ} (hg : g ∈ Λ.H) : Λ.Cand h (g * x) := by
  obtain ⟨hxF, hxF', hxI⟩ := hx
  obtain ⟨hgF, hgF', hgI⟩ := hg
  refine ⟨Λ.F.mul_mem hgF hxF, by rw [mul_inv_rev, Units.val_mul]; exact Λ.F.mul_mem hxF' hgF', ?_⟩
  have e : Λ.σ ↑(g * x) * ↑(g * x) - h = Λ.σ x * (Λ.σ g * g - 1) * x + (Λ.σ x * x - h) := by
    simp only [Units.val_mul, Λ.σ.map_mul]; noncomm_ring
  rw [e]
  exact Λ.I.add_mem (Λ.I_mul₃ (Λ.F_star _ hxF) hxF hgI) hxI

/-- `obs_i(g x) = α_g(obs_i(x))` (`lem:lifting-to-affine-transport`). -/
theorem obs_mul (hhF : h ∈ Λ.F) (hh : Λ.σ h = h) {x : Aˣ} (hx : Λ.Cand h x) (g : Λ.H) :
    Λ.obs h (g * x) = affAct Λ.L Λ.c g (Λ.obs h x) := by
  rw [Λ.obs_eq hhF hh hx, Λ.obs_eq hhF hh (hx.mul Λ g.2), affAct, L_cls, c, cls, cls, cls,
    ← Submodule.Quotient.mk_add]
  congr 1
  apply Subtype.ext
  simp only [δ, mul_inv_rev, Units.val_mul, Submodule.coe_add, twist_apply, Λ.σ.map_mul]
  noncomm_ring

/-- **Zero obstruction** (`subsec:lifting`): for a solution `x` modulo `J^i`, `obs_i(x) = 0`
exactly when some `x' ∈ F^×` with `x' ≡ x (mod J^i)` satisfies `x'^* x' ≡ h (mod J^{i+1})`. -/
theorem obs_eq_zero_iff (hhF : h ∈ Λ.F) (hh : Λ.σ h = h) {x : Aˣ} (hx : Λ.Cand h x) :
    Λ.obs h x = 0 ↔ ∃ x' : Aˣ, (x' : A) ∈ Λ.F ∧ ((x'⁻¹ : Aˣ) : A) ∈ Λ.F ∧
      (x' : A) - x ∈ Λ.I ∧ Λ.σ x' * x' - h ∈ Λ.I' := by
  rw [Λ.obs_eq hhF hh hx, cls_eq_zero_iff, mem_Im]
  obtain ⟨hxF, hxF', hxI⟩ := hx
  have hxσ := Λ.F_star _ hxF
  have hxσ' := Λ.F_star _ hxF'
  constructor
  · rintro ⟨y, hy, w, hw, hδ⟩
    obtain ⟨u, hu, hu'⟩ := Λ.unit y hy
    refine ⟨u * x, ?_, ?_, ?_, ?_⟩
    · rw [Units.val_mul, hu]
      exact Λ.F.mul_mem (Λ.F.add_mem Λ.F.one_mem (Λ.I_le_F y hy)) hxF
    · rw [mul_inv_rev, Units.val_mul]; exact Λ.F.mul_mem hxF' hu'
    · have e : ((u * x : Aˣ) : A) - x = y * x := by rw [Units.val_mul, hu]; noncomm_ring
      rw [e]; exact Λ.I_mul_right x hxF y hy
    · -- `x'^* x' - h = x^* (y^* y - w) x`
      have hδ' : Λ.σ ↑x⁻¹ * h * ↑x⁻¹ = 1 + (y + Λ.σ y + w) := by
        have hδ0 : y + Λ.σ y + w = Λ.δ h x := hδ
        rw [hδ0]; unfold δ; abel
      have e : Λ.σ ↑(u * x) * ↑(u * x) - h = Λ.σ x * (Λ.σ y * y - w) * x := by
        conv_lhs => rw [Λ.h_eq (h := h) x, hδ']
        simp only [Units.val_mul, hu, Λ.σ.map_mul, Λ.σ.map_add, Λ.σ.map_one]
        noncomm_ring
      rw [e]
      exact Λ.I'_mul₃ hxσ hxF (Λ.I'.sub_mem (Λ.sq _ (Λ.I_star y hy) y hy) hw)
  · rintro ⟨x', hx'F, -, hx'I, hx'I'⟩
    set y : A := (x' : A) * ↑x⁻¹ - 1 with hy
    have hyI : y ∈ Λ.I := by
      have e : y = ((x' : A) - x) * ↑x⁻¹ := by
        rw [hy, sub_mul, Units.mul_inv]
      rw [e]; exact Λ.I_mul_right _ hxF' _ hx'I
    have hx' : (x' : A) = (1 + y) * x := by
      rw [hy]; simp only [add_sub_cancel, mul_assoc, Units.inv_mul, mul_one]
    refine ⟨y, hyI, Λ.σ y * y - Λ.σ ↑x⁻¹ * (Λ.σ x' * x' - h) * ↑x⁻¹,
      Λ.I'.sub_mem (Λ.sq _ (Λ.I_star y hyI) y hyI) (Λ.I'_mul₃ hxσ' hxF' hx'I'), ?_⟩
    have h1 := Λ.σ.star_inv_mul_star x
    have h2 : (↑x : A) * ↑x⁻¹ = 1 := Units.mul_inv x
    show _ = Λ.δ h x
    unfold δ
    rw [hx']
    simp only [Λ.σ.map_mul, Λ.σ.map_add, Λ.σ.map_one]
    have e : Λ.σ ↑x⁻¹ * ((Λ.σ ↑x * (1 + Λ.σ y)) * ((1 + y) * ↑x)) * ↑x⁻¹ =
        (Λ.σ ↑x⁻¹ * Λ.σ ↑x) * ((1 + Λ.σ y) * (1 + y)) * (↑x * ↑x⁻¹) := by noncomm_ring
    rw [show Λ.σ ↑x⁻¹ * (Λ.σ ↑x * (1 + Λ.σ y) * ((1 + y) * ↑x) - h) * ↑x⁻¹ =
        Λ.σ ↑x⁻¹ * ((Λ.σ ↑x * (1 + Λ.σ y)) * ((1 + y) * ↑x)) * ↑x⁻¹ - Λ.σ ↑x⁻¹ * h * ↑x⁻¹ by
      noncomm_ring, e, h1, h2]
    noncomm_ring

/-- The solutions modulo `J^i` form the coset `H_i x` (`subsec:lifting`). -/
theorem cand_iff_mem_coset {x : Aˣ} (hx : Λ.Cand h x) (x' : Aˣ) :
    Λ.Cand h x' ↔ x' * x⁻¹ ∈ Λ.H := by
  obtain ⟨hxF, hxF', hxI⟩ := hx
  constructor
  · rintro ⟨hx'F, hx'F', hx'I⟩
    refine ⟨by rw [Units.val_mul]; exact Λ.F.mul_mem hx'F hxF',
      by rw [mul_inv_rev, inv_inv, Units.val_mul]; exact Λ.F.mul_mem hxF hx'F', ?_⟩
    have h1 := Λ.σ.star_inv_mul_star x
    have h2 : (↑x : A) * ↑x⁻¹ = 1 := Units.mul_inv x
    have e : Λ.σ ↑(x' * x⁻¹) * ↑(x' * x⁻¹) - 1 =
        Λ.σ ↑x⁻¹ * ((Λ.σ x' * x' - h) - (Λ.σ x * x - h)) * ↑x⁻¹ := by
      rw [show Λ.σ ↑x⁻¹ * ((Λ.σ x' * x' - h) - (Λ.σ x * x - h)) * ↑x⁻¹ =
          Λ.σ ↑x⁻¹ * (Λ.σ x' * x') * ↑x⁻¹ - (Λ.σ ↑x⁻¹ * Λ.σ ↑x) * (↑x * ↑x⁻¹) by noncomm_ring,
        h1, h2]
      simp only [Units.val_mul, Λ.σ.map_mul]; noncomm_ring
    rw [e]
    exact Λ.I_mul₃ (Λ.F_star _ hxF') hxF' (Λ.I.sub_mem hx'I hxI)
  · intro hg
    have := Cand.mul Λ ⟨hxF, hxF', hxI⟩ hg
    simpa [mul_assoc] using this

end Layer

/-- **`lem:lifting-to-affine-transport`**, mathematical content.

Let `x ∈ F^×` satisfy `x^* x ≡ h (mod J^i)`, where `h ∈ F` and `h^* = h`. Then:

1. `c` is a 1-cocycle for the representation `L` of `H_i` on `Q_i`, so `α_g(u) = L_g(u) + c_g`
   is an affine group action of `H_i` on `Q_i`;
2. `obs_i(g x) = α_g(obs_i(x))` for `g ∈ H_i`;
3. `Trans_{H_i, α}(obs_i(x), 0)` consists exactly of the `g ∈ H_i` such that `g x` lifts to a
   solution modulo `J^{i+1}`: some `x' ∈ F^×` with `x' ≡ g x (mod J^i)` satisfies
   `x'^* x' ≡ h (mod J^{i+1})`.

The polynomial-time construction of `L_g` and `c_g` on generators is linear algebra over the
formulas above; it is a step of the algorithm of `thm:matrix-tuple-now`. -/
theorem lem_lifting_to_affine_transport {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (Λ : Layer K A) {h : A} (hhF : h ∈ Λ.F) (hh : Λ.σ h = h) {x : Aˣ}
    (hx : Λ.Cand h x) :
    AffCocycle Λ.L Λ.c ∧
    (∀ g : Λ.H, Λ.obs h (g * x) = affAct Λ.L Λ.c g (Λ.obs h x)) ∧
    ATrans Λ.L Λ.c (Λ.obs h x) 0 =
      {g : Λ.H | ∃ x' : Aˣ, (x' : A) ∈ Λ.F ∧ ((x'⁻¹ : Aˣ) : A) ∈ Λ.F ∧
        (x' : A) - ↑((g : Aˣ) * x) ∈ Λ.I ∧ Λ.σ x' * x' - h ∈ Λ.I'} := by
  refine ⟨Λ.c_cocycle, fun g => Λ.obs_mul hhF hh hx g, ?_⟩
  ext g
  simp only [ATrans, Set.mem_ofPred_eq]
  rw [← Λ.obs_mul hhF hh hx g, Λ.obs_eq_zero_iff hhF hh (Layer.Cand.mul Λ hx g.2)]

end GroupIso.MTC
