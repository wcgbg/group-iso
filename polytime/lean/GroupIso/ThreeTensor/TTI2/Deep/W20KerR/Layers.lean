import GroupIso.ThreeTensor.Alg3.W19KerR.EndT

/-!
# Simple subquotients of `End(U)` for a module with natural and trivial layers

The second half of the first step of "The restriction of `c` to `R`" in the proof of
`tensor:affine-normalization` (`tensor:restriction-c-r`): "Since
`Hom_{F_p}(X_{a,j}, X_{a,i}) ≅ X_{a,j}^* ⊗ X_{a,i}`, each of its composition factors occurs in a
tensor product of at most two such natural modules, including their duals and twists." Generic
linear algebra over a field `F`, for a group `G` acting on `U = F^n` through matrices `τ`.

* `sq_map_on`, `sq_chain`: Jordan–Hölder along an invariant chain `W_0 = 0 ≤ W_1 ≤ ⋯`: a nonzero
  simple subquotient is isomorphic to one between two consecutive terms, and maps isomorphically
  along an equivariant map whose kernel on `W_{i+1}` is `W_i`.
* `AllDeg2 M σ`: every simple subquotient of `σ` occurs in degree at most two (`Deg2M`) for the
  three matrix representations `M_k`; `allDeg2_of_chain`, `allDeg2_of_proj`: it passes from the
  layers of a chain, and from the factors of a jointly injective family of equivariant maps.
* `bRep A B`: the action `z ↦ A(g) z B(g)⁻¹` on rectangular matrices, so that `bRep τ τ` is the
  conjugation module `End(U)`.
* `allDeg2_img`, `allDeg2_kill`: a flag of `U` with layers given by matrix representations `S_i`
  replaces `A` (columns in the flag, `z ↦ Ψ_i z`) and `B` (rows killing the flag, `y ↦ y Φ_j`) by
  the layers; `allDeg2_base`: the four cases where both sides are trivial or slot modules
  (`W19KerR.slotM`), through the outer product (`vmv2`) for two slot modules.
* `allDeg2_conj`: **if `U` has an invariant flag each of whose layers is trivial or isomorphic to
  a slot module `M_k` or `M_k^*`, every simple subquotient of the conjugation module `End(U)`
  occurs in degree at most two.**

Not a numbered environment; all proved.
-/

namespace GroupIso.W20KerR

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W9Cubic GroupIso.W19KerR
open Matrix
open scoped TensorProduct

/-! ### Jordan–Hölder along a chain -/

section Chain

variable {F G V V' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V']

/-- **A simple subquotient along a map equivariant on it** whose kernel meets `N` inside `P`. -/
theorem sq_map_on {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} (π : V →ₗ[F] V')
    {N P : Submodule F V} (hs : SQ A N P) (hπ : ∀ g, ∀ x ∈ N, π (A g x) = B g (π x))
    (hk : ∀ x ∈ N, π x = 0 → x ∈ P) :
    SQ B (N.map π) (P.map π) ∧ SQIso A N P B (N.map π) (P.map π) := by
  have hiso : SQIso A N P B (N.map π) (P.map π) := by
    refine ⟨π, fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨fun h => ?_, fun h => ⟨x, h, rfl⟩⟩,
      fun y hy => ?_, fun g x hx => by rw [hπ g x hx, sub_self]; exact Submodule.zero_mem _⟩
    · obtain ⟨y, hy, hxy⟩ := h
      have hm : x - y ∈ P := hk _ (N.sub_mem hx (hs.le hy)) (by rw [map_sub, hxy, sub_self])
      have := P.add_mem hm hy
      rwa [sub_add_cancel] at this
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, by rw [sub_self]; exact Submodule.zero_mem _⟩
  have hinvN : Inv B (N.map π) := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨A g x, hs.invN g x hx, hπ g x hx⟩
  have hinvP : Inv B (P.map π) := by
    rintro g _ ⟨x, hx, rfl⟩
    exact ⟨A g x, hs.invP g x hx, hπ g x (hs.le hx)⟩
  exact ⟨hs.of_sqIso hiso (Submodule.map_mono hs.le) hinvN hinvP, hiso⟩

/-- **Jordan–Hölder along an invariant chain**: a nonzero simple subquotient below `W_j` is
isomorphic to a nonzero simple subquotient between `W_i` and `W_{i+1}` for some `i < j`. -/
theorem sq_chain {A : G → V →ₗ[F] V} (Wc : ℕ → Submodule F V) (hWc : ∀ i, Inv A (Wc i))
    (hmono : ∀ i, Wc i ≤ Wc (i + 1)) (h0 : Wc 0 = ⊥) :
    ∀ j, ∀ N P : Submodule F V, SQ A N P → N ≠ P → N ≤ Wc j →
      ∃ i < j, ∃ N' P' : Submodule F V, SQ A N' P' ∧ N' ≠ P' ∧ SQIso A N P A N' P' ∧
        Wc i ≤ P' ∧ N' ≤ Wc (i + 1) := by
  intro j
  induction j with
  | zero =>
    intro N P hs hne hN
    rw [h0] at hN
    exact absurd (le_antisymm (hN.trans bot_le) hs.le) hne
  | succ j ih =>
    intro N P hs hne hN
    set B := Wc j
    by_cases hNB : N ≤ B ⊔ P
    · obtain ⟨hs₁, hiso₁⟩ := sq_inf hs (hWc j) hNB
      obtain ⟨i, hi, N', P', h1, h2, h3, h4, h5⟩ :=
        ih _ _ hs₁ (ne_of_sqIso hs hne hiso₁) inf_le_right
      exact ⟨i, by omega, N', P', h1, h2, sqIso_trans (inf_le_inf_right _ hs.le) hiso₁ h3, h4,
        h5⟩
    · have hint : N ⊓ (B ⊔ P) ≤ P := by
        rcases hs.simple (N ⊓ (B ⊔ P)) (le_inf hs.le le_sup_right) inf_le_left
          (hs.invN.inf ((hWc j).sup hs.invP)) with h | h
        · exact h.le
        · exact absurd (h ▸ inf_le_right) hNB
      obtain ⟨hs₂, hiso₂⟩ := sq_sup hs (hWc j) hint
      exact ⟨j, by omega, _, _, hs₂, ne_of_sqIso hs hne hiso₂, hiso₂, le_sup_right,
        sup_le hN (hmono j)⟩

end Chain

/-! ### Occurrence in degree at most two for every simple subquotient -/

section All

variable {F G : Type} [Field F] [Group G] {d : Fin 3 → ℕ}

/-- **Every simple subquotient of `σ` occurs in degree at most two** for the `M_k`. -/
def AllDeg2 (M : (k : Fin 3) → G →* Matrix (Fin (d k)) (Fin (d k)) F) {W : Type}
    [AddCommGroup W] [Module F W] (σ : Representation F G W) : Prop :=
  ∀ N P : Submodule F W, IsSimpleSubquot σ N P → Deg2M M σ N P

variable {M : (k : Fin 3) → G →* Matrix (Fin (d k)) (Fin (d k)) F}

/-- `AllDeg2` passes back along an equivariant map, on a simple subquotient meeting its kernel
inside `P`. -/
theorem deg2M_of_map_on {W T : Type} [AddCommGroup W] [Module F W] [AddCommGroup T] [Module F T]
    {σ : Representation F G W} {τ : Representation F G T} (c : W →ₗ[F] T) (hτ : AllDeg2 M τ)
    {N P : Submodule F W} (hs : SQ (fun g => σ g) N P) (hne : N ≠ P)
    (hc : ∀ g, ∀ x ∈ N, c (σ g x) = τ g (c x)) (hk : ∀ x ∈ N, c x = 0 → x ∈ P) :
    Deg2M M σ N P := by
  obtain ⟨hs', hiso⟩ := sq_map_on (B := fun g => τ g) c hs hc hk
  have hd := hτ _ _ ((isq_iff _ _ _).2 ⟨hs', ne_of_sqIso hs hne hiso⟩)
  exact deg2M_of_sqIso hs hiso hs'.le hd

/-- **`AllDeg2` along an invariant chain** whose layers map, with the right kernels, to
representations with `AllDeg2`. -/
theorem allDeg2_of_chain {W : Type} [AddCommGroup W] [Module F W] (σ : Representation F G W)
    (Wc : ℕ → Submodule F W) (hWc : ∀ i, Inv (fun g => σ g) (Wc i))
    (hmono : ∀ i, Wc i ≤ Wc (i + 1)) (h0 : Wc 0 = ⊥) (len : ℕ) (htop : Wc len = ⊤)
    (hstep : ∀ i < len, ∃ (T : Type) (_ : AddCommGroup T) (_ : Module F T)
      (τ : Representation F G T) (c : W →ₗ[F] T),
      (∀ g, ∀ x ∈ Wc (i + 1), c (σ g x) = τ g (c x)) ∧
      (∀ x ∈ Wc (i + 1), c x = 0 → x ∈ Wc i) ∧ AllDeg2 M τ) :
    AllDeg2 M σ := by
  intro N P hsq
  obtain ⟨hs, hne⟩ := (isq_iff _ _ _).1 hsq
  obtain ⟨i, hi, N', P', hs', hne', hiso, hP', hN'⟩ :=
    sq_chain Wc hWc hmono h0 len N P hs hne (htop ▸ le_top)
  obtain ⟨T, _, _, τ, c, hc, hk, hτ⟩ := hstep i hi
  have hd := deg2M_of_map_on c hτ hs' hne' (fun g x hx => hc g x (hN' hx))
    (fun x hx h => hP' (hk x (hN' hx) h))
  exact deg2M_of_sqIso hs hiso hs'.le hd

/-- **`AllDeg2` from a jointly injective family of equivariant maps** to representations with
`AllDeg2`. -/
theorem allDeg2_of_proj {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [AddCommGroup W]
    [Module F W] (σ : Representation F G W) {T : ι → Type} [∀ i, AddCommGroup (T i)]
    [∀ i, Module F (T i)] (τ : ∀ i, Representation F G (T i)) (π : ∀ i, W →ₗ[F] T i)
    (hπ : ∀ i g x, π i (σ g x) = τ i g (π i x)) (hinj : ∀ x, (∀ i, π i x = 0) → x = 0)
    (hτ : ∀ i, AllDeg2 M (τ i)) : AllDeg2 M σ := by
  intro N P hsq
  obtain ⟨hs, hne⟩ := (isq_iff _ _ _).1 hsq
  obtain ⟨i, -, N', P', hs', hiso, hk⟩ :=
    sq_kernels (A := fun g => σ g) (B := fun i g => τ i g) π hπ hinj Finset.univ N P hs hne
      (fun x _ i hi => absurd (Finset.mem_univ i) hi)
  have hd := deg2M_of_map_on (π i) (hτ i) hs' (ne_of_sqIso hs hne hiso)
    (fun g x _ => hπ i g x) (fun x hx h => hk ⟨hx, h⟩)
  exact deg2M_of_sqIso hs hiso hs'.le hd

end All

/-! ### The action `z ↦ A z B⁻¹` on rectangular matrices -/

section BRep

variable {F G : Type} [Field F] [Group G]

/-- **The action `z ↦ A(g) z B(g)⁻¹`** on `m × m'` matrices. -/
def bRep {m m' : ℕ} (A : G →* Matrix (Fin m) (Fin m) F) (B : G →* Matrix (Fin m') (Fin m') F) :
    Representation F G (Matrix (Fin m) (Fin m') F) where
  toFun g :=
    { toFun := fun z => A g * z * B g⁻¹
      map_add' := fun z z' => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c z => by
        rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  map_one' := by
    refine LinearMap.ext fun z => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun z => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, mul_apply_eq_comp, map_mul, _root_.mul_inv_rev,
      Matrix.mul_assoc]

theorem bRep_apply {m m' : ℕ} (A : G →* Matrix (Fin m) (Fin m) F)
    (B : G →* Matrix (Fin m') (Fin m') F) (g : G) (z : Matrix (Fin m) (Fin m') F) :
    bRep A B g z = A g * z * B g⁻¹ := rfl

theorem mat_inv_mul {m : ℕ} (A : G →* Matrix (Fin m) (Fin m) F) (g : G) :
    A g⁻¹ * A g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem mat_mul_inv {m : ℕ} (A : G →* Matrix (Fin m) (Fin m) F) (g : G) :
    A g * A g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

/-- The matrices whose columns lie in `X`. -/
def colSub {n m' : ℕ} (X : Submodule F (Fin n → F)) : Submodule F (Matrix (Fin n) (Fin m') F) where
  carrier := {z | ∀ w, z *ᵥ w ∈ X}
  add_mem' := fun {a b} ha hb w => by rw [Matrix.add_mulVec]; exact X.add_mem (ha w) (hb w)
  zero_mem' := fun w => by rw [Matrix.zero_mulVec]; exact X.zero_mem
  smul_mem' := fun c a ha w => by rw [Matrix.smul_mulVec]; exact X.smul_mem c (ha w)

theorem mem_colSub {n m' : ℕ} {X : Submodule F (Fin n → F)} {z : Matrix (Fin n) (Fin m') F} :
    z ∈ colSub X ↔ ∀ w, z *ᵥ w ∈ X := Iff.rfl

/-- The matrices killing `X`. -/
def killSub {m n : ℕ} (X : Submodule F (Fin n → F)) : Submodule F (Matrix (Fin m) (Fin n) F) where
  carrier := {y | ∀ u ∈ X, y *ᵥ u = 0}
  add_mem' := fun {a b} ha hb u hu => by rw [Matrix.add_mulVec, ha u hu, hb u hu, add_zero]
  zero_mem' := fun u _ => Matrix.zero_mulVec u
  smul_mem' := fun c a ha u hu => by rw [Matrix.smul_mulVec, ha u hu, smul_zero]

theorem mem_killSub {m n : ℕ} {X : Submodule F (Fin n → F)} {y : Matrix (Fin m) (Fin n) F} :
    y ∈ killSub X ↔ ∀ u ∈ X, y *ᵥ u = 0 := Iff.rfl

/-- Left multiplication by a fixed matrix, as a linear map. -/
def mulLeftL {m n m' : ℕ} (Ψ : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin n) (Fin m') F →ₗ[F] Matrix (Fin m) (Fin m') F where
  toFun z := Ψ * z
  map_add' := Matrix.mul_add Ψ
  map_smul' c z := by rw [Matrix.mul_smul, RingHom.id_apply]

/-- Right multiplication by a fixed matrix, as a linear map. -/
def mulRightL {m n m' : ℕ} (Φ : Matrix (Fin n) (Fin m') F) :
    Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin m) (Fin m') F where
  toFun y := y * Φ
  map_add' y y' := Matrix.add_mul y y' Φ
  map_smul' c y := by rw [Matrix.smul_mul, RingHom.id_apply]

end BRep

/-! ### Replacing the two sides by the layers of a flag -/

section Steps

variable {F G : Type} [Field F] [Group G] {d : Fin 3 → ℕ}
  {M : (k : Fin 3) → G →* Matrix (Fin (d k)) (Fin (d k)) F}

theorem mono_of_succ {α : Type*} [AddCommGroup α] [Module F α] {Fl : ℕ → Submodule F α}
    (hmono : ∀ i, Fl i ≤ Fl (i + 1)) {a b : ℕ} (h : a ≤ b) : Fl a ≤ Fl b :=
  monotone_nat_of_le_succ hmono h

/-- **The column side**: a flag of `F^n`, invariant under `A`, whose layers map onto
representations `S_i` by `Ψ_i` (kernel `Fl i` on `Fl (i+1)`, equivariant there), reduces
`AllDeg2 (bRep A B)` to the `AllDeg2 (bRep S_i B)`. -/
theorem allDeg2_img {n m' : ℕ} (A : G →* Matrix (Fin n) (Fin n) F)
    (B : G →* Matrix (Fin m') (Fin m') F) (Fl : ℕ → Submodule F (Fin n → F))
    (hmono : ∀ i, Fl i ≤ Fl (i + 1)) (h0 : Fl 0 = ⊥) (len : ℕ) (htop : Fl len = ⊤)
    (hinv : ∀ i g, ∀ v ∈ Fl i, A g *ᵥ v ∈ Fl i)
    (hlay : ∀ i < len, ∃ (m : ℕ) (S : G →* Matrix (Fin m) (Fin m) F)
      (Ψ : Matrix (Fin m) (Fin n) F), (∀ u ∈ Fl (i + 1), Ψ *ᵥ u = 0 → u ∈ Fl i) ∧
      (∀ g, ∀ u ∈ Fl (i + 1), Ψ *ᵥ (A g *ᵥ u) = S g *ᵥ (Ψ *ᵥ u)) ∧ AllDeg2 M (bRep S B)) :
    AllDeg2 M (bRep A B) := by
  refine allDeg2_of_chain _ (fun i => colSub (Fl i)) (fun i g z hz w => ?_)
    (fun i z hz w => hmono i (hz w)) ?_ len ?_ (fun i hi => ?_)
  · show (A g * z * B g⁻¹) *ᵥ w ∈ Fl i
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact hinv i g _ (hz _)
  · refine eq_bot_iff.2 fun z hz => ?_
    rw [Submodule.mem_bot]
    refine Matrix.ext_iff_mulVec.2 fun w => ?_
    have := hz w
    rw [h0, Submodule.mem_bot] at this
    rw [this, Matrix.zero_mulVec]
  · refine eq_top_iff.2 fun z _ w => ?_
    rw [htop]; exact Submodule.mem_top
  · obtain ⟨m, S, Ψ, h1, h2, h3⟩ := hlay i hi
    refine ⟨Matrix (Fin m) (Fin m') F, inferInstance, inferInstance, bRep S B, mulLeftL Ψ,
      fun g z hz => ?_, fun z hz h => fun w => ?_, h3⟩
    · show Ψ * (A g * z * B g⁻¹) = S g * (Ψ * z) * B g⁻¹
      refine Matrix.ext_iff_mulVec.2 fun w => ?_
      simp only [← Matrix.mulVec_mulVec]
      exact h2 g _ (hz _)
    · refine h1 _ (hz w) ?_
      have h' : Ψ * z = 0 := h
      rw [Matrix.mulVec_mulVec, h', Matrix.zero_mulVec]

/-- **The row side**: a flag of `F^n`, invariant under `B`, whose layers are covered modulo
`Fl j` by `Φ_j` from representations `S'_j` (equivariantly modulo `Fl j`), reduces
`AllDeg2 (bRep S B)` to the `AllDeg2 (bRep S S'_j)`. -/
theorem allDeg2_kill {m n : ℕ} (S : G →* Matrix (Fin m) (Fin m) F)
    (B : G →* Matrix (Fin n) (Fin n) F) (Fl : ℕ → Submodule F (Fin n → F))
    (hmono : ∀ i, Fl i ≤ Fl (i + 1)) (h0 : Fl 0 = ⊥) (len : ℕ) (htop : Fl len = ⊤)
    (hinv : ∀ i g, ∀ v ∈ Fl i, B g *ᵥ v ∈ Fl i)
    (hlay : ∀ j < len, ∃ (m' : ℕ) (S' : G →* Matrix (Fin m') (Fin m') F)
      (Φ : Matrix (Fin n) (Fin m') F), (∀ u ∈ Fl (j + 1), ∃ v, u - Φ *ᵥ v ∈ Fl j) ∧
      (∀ g v, B g *ᵥ (Φ *ᵥ v) - Φ *ᵥ (S' g *ᵥ v) ∈ Fl j) ∧ AllDeg2 M (bRep S S')) :
    AllDeg2 M (bRep S B) := by
  refine allDeg2_of_chain _ (fun t => killSub (m := m) (Fl (len - t))) (fun t g y hy u hu => ?_)
    (fun t => ?_) ?_ len ?_ (fun t ht => ?_)
  · show (S g * y * B g⁻¹) *ᵥ u = 0
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy _ (hinv _ g⁻¹ u hu),
      Matrix.mulVec_zero]
  · intro y hy u hu
    exact hy u (mono_of_succ hmono (show len - (t + 1) ≤ len - t by omega) hu)
  · refine eq_bot_iff.2 fun y hy => ?_
    rw [Submodule.mem_bot]
    refine Matrix.ext_iff_mulVec.2 fun w => ?_
    rw [Matrix.zero_mulVec]
    exact hy w (by rw [Nat.sub_zero, htop]; exact Submodule.mem_top)
  · refine eq_top_iff.2 fun y _ u hu => ?_
    rw [Nat.sub_self, h0, Submodule.mem_bot] at hu
    rw [hu, Matrix.mulVec_zero]
  · have hj : len - (t + 1) < len := by omega
    obtain ⟨m', S', Φ, h1, h2, h3⟩ := hlay _ hj
    have e : len - t = len - (t + 1) + 1 := by omega
    refine ⟨Matrix (Fin m) (Fin m') F, inferInstance, inferInstance, bRep S S', mulRightL Φ,
      fun g y hy => ?_, fun y hy h => ?_, h3⟩
    · show (S g * y * B g⁻¹) * Φ = S g * (y * Φ) * S' g⁻¹
      refine Matrix.ext_iff_mulVec.2 fun w => ?_
      simp only [← Matrix.mulVec_mulVec]
      congr 1
      have hf := h2 g⁻¹ w
      have key : y *ᵥ (B g⁻¹ *ᵥ (Φ *ᵥ w) - Φ *ᵥ (S' g⁻¹ *ᵥ w)) = 0 := hy _ hf
      rw [Matrix.mulVec_sub, sub_eq_zero] at key
      exact key
    · rw [e]
      intro u hu
      obtain ⟨v, hv⟩ := h1 u hu
      have h' : y * Φ = 0 := h
      have e2 : u = (u - Φ *ᵥ v) + Φ *ᵥ v := by abel
      rw [e2, Matrix.mulVec_add, hy _ hv, Matrix.mulVec_mulVec, h', Matrix.zero_mulVec, add_zero]

end Steps

/-! ### The four cases of two trivial or slot layers -/

section Base

variable {F G : Type} [Field F] [Group G]

/-- The matrices of `slotM M b`: `M` or its contragredient. -/
def slotMat {n : ℕ} (M : G →* Matrix (Fin n) (Fin n) F) (b : Bool) :
    G →* Matrix (Fin n) (Fin n) F :=
  if b then dualMat M else M

theorem slotM_eq {n : ℕ} (M : G →* Matrix (Fin n) (Fin n) F) (b : Bool) :
    slotM M b = GroupIso.W5Cubic.mRep (slotMat M b) := rfl

theorem dualMat_dualMat {n : ℕ} (M : G →* Matrix (Fin n) (Fin n) F) : dualMat (dualMat M) = M :=
  MonoidHom.ext fun g => by simp [dualMat_apply]

theorem dualMat_slotMat {n : ℕ} (M : G →* Matrix (Fin n) (Fin n) F) (b : Bool) :
    dualMat (slotMat M b) = slotMat M (!b) := by
  cases b
  · rfl
  · exact dualMat_dualMat M

/-- **The outer product** `v ⊗ w ↦ v wᵀ` on rectangular matrices. -/
noncomputable def vmv2 (F : Type) [Field F] (p q : ℕ) :
    (Fin p → F) ⊗[F] (Fin q → F) →ₗ[F] Matrix (Fin p) (Fin q) F :=
  TensorProduct.lift (LinearMap.mk₂ F vecMulVec
    (fun v v' w => by ext i j; simp [vecMulVec_apply, add_mul])
    (fun c v w => by ext i j; simp [vecMulVec_apply, mul_assoc])
    (fun v w w' => by ext i j; simp [vecMulVec_apply, mul_add])
    (fun c v w => by ext i j; simp [vecMulVec_apply, mul_left_comm]))

theorem vmv2_tmul {p q : ℕ} (v : Fin p → F) (w : Fin q → F) :
    vmv2 F p q (v ⊗ₜ w) = vecMulVec v w := rfl

theorem vmv2_surjective {p q : ℕ} : Function.Surjective (vmv2 F p q) := by
  intro A
  refine ⟨∑ i, Pi.single i 1 ⊗ₜ A i, ?_⟩
  rw [map_sum]
  ext k l
  simp [vmv2_tmul, vecMulVec_apply, Matrix.sum_apply, Pi.single_apply]

theorem vmv2_bijective {p q : ℕ} : Function.Bijective (vmv2 F p q) := by
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 vmv2_surjective,
    vmv2_surjective⟩
  simp [Module.finrank_tensorProduct, Module.finrank_matrix]

/-- The outer product intertwines `A ⊗ D` with `z ↦ A z Dᵀ`. -/
theorem vmv2_equivariant {p q : ℕ} (A : G →* Matrix (Fin p) (Fin p) F)
    (D : G →* Matrix (Fin q) (Fin q) F) (g : G) (t : (Fin p → F) ⊗[F] (Fin q → F)) :
    vmv2 F p q (((GroupIso.W5Cubic.mRep A).tprod (GroupIso.W5Cubic.mRep D)) g t) =
      A g * vmv2 F p q t * (D g)ᵀ := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [Representation.tprod_apply, TensorProduct.map_tmul, vmv2_tmul, vmv2_tmul,
      GroupIso.W5Cubic.mRep_apply, GroupIso.W5Cubic.mRep_apply, mul_vecMulVec, vecMulVec_mul,
      vecMul_transpose]
  | add x y hx hy => simp only [map_add, hx, hy, Matrix.mul_add, Matrix.add_mul]

variable {d : Fin 3 → ℕ} {M : (k : Fin 3) → G →* Matrix (Fin (d k)) (Fin (d k)) F}

/-- A trivial action: every simple subquotient is trivial. -/
theorem allDeg2_triv {m m' : ℕ} :
    AllDeg2 M (bRep (1 : G →* Matrix (Fin m) (Fin m) F) (1 : G →* Matrix (Fin m') (Fin m') F)) :=
  fun N P _ => Or.inl fun g x _ => by
    rw [bRep_apply, MonoidHom.one_apply, MonoidHom.one_apply, Matrix.one_mul, Matrix.mul_one,
      sub_self]
    exact P.zero_mem

/-- A slot module: every simple subquotient is itself. -/
theorem allDeg2_slot (k : Fin 3) (b : Bool) : AllDeg2 M (slotM (M k) b) :=
  fun N P hs => Or.inr (Or.inl ⟨k, b, N, P, hs, GroupIso.W10Ax.sqIso_refl⟩)

/-- A tensor product of two slot modules: every simple subquotient is itself. -/
theorem allDeg2_tprod (k : Fin 3) (b : Bool) (k' : Fin 3) (b' : Bool) :
    AllDeg2 M ((slotM (M k) b).tprod (slotM (M k') b')) :=
  fun N P hs => Or.inr (Or.inr ⟨k, b, k', b', N, P, hs, GroupIso.W10Ax.sqIso_refl⟩)

/-- The contragredient of a slot module is a slot module. -/
theorem allDeg2_dualSlot (k : Fin 3) (b : Bool) :
    AllDeg2 M (GroupIso.W5Cubic.mRep (dualMat (slotMat (M k) b))) := by
  rw [dualMat_slotMat, ← slotM_eq]
  exact allDeg2_slot k (!b)

/-- The columns of a matrix, as linear maps. -/
def colL {m m' : ℕ} (c : Fin m') : Matrix (Fin m) (Fin m') F →ₗ[F] (Fin m → F) where
  toFun z := fun r => z r c
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The rows of a matrix, as linear maps. -/
def rowL {m m' : ℕ} (r : Fin m) : Matrix (Fin m) (Fin m') F →ₗ[F] (Fin m' → F) where
  toFun z := z r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A slot module on the left, trivial on the right: the columns. -/
theorem allDeg2_slot_triv {m' : ℕ} (k : Fin 3) (b : Bool) :
    AllDeg2 M (bRep (slotMat (M k) b) (1 : G →* Matrix (Fin m') (Fin m') F)) := by
  refine allDeg2_of_proj _ (fun _ : Fin m' => slotM (M k) b) colL (fun c g z => ?_)
    (fun z hz => ?_) (fun _ => allDeg2_slot k b)
  · rw [bRep_apply, MonoidHom.one_apply, Matrix.mul_one, slotM_eq, GroupIso.W5Cubic.mRep_apply]
    ext r
    show ((slotMat (M k) b) g * z) r c = ∑ i, (slotMat (M k) b) g r i * z i c
    rw [Matrix.mul_apply]
  · ext r c
    exact congrFun (hz c) r

/-- Trivial on the left, a slot module on the right: the rows. -/
theorem allDeg2_triv_slot {m : ℕ} (k : Fin 3) (b : Bool) :
    AllDeg2 M (bRep (1 : G →* Matrix (Fin m) (Fin m) F) (slotMat (M k) b)) := by
  refine allDeg2_of_proj _ (fun _ : Fin m => GroupIso.W5Cubic.mRep (dualMat (slotMat (M k) b)))
    rowL (fun r g z => ?_) (fun z hz => ?_) (fun _ => allDeg2_dualSlot k b)
  · rw [bRep_apply, MonoidHom.one_apply, Matrix.one_mul, GroupIso.W5Cubic.mRep_apply,
      dualMat_apply]
    ext c
    show (z * (slotMat (M k) b) g⁻¹) r c = ∑ i, (slotMat (M k) b) g⁻¹ i c * z r i
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · ext r c
    exact congrFun (hz r) c

/-- Two slot modules: the outer product. -/
theorem allDeg2_slot_slot (k : Fin 3) (b : Bool) (k' : Fin 3) (b' : Bool) :
    AllDeg2 M (bRep (slotMat (M k) b) (slotMat (M k') b')) := by
  set e := LinearEquiv.ofBijective (vmv2 F (d k) (d k')) vmv2_bijective
  have hτ : AllDeg2 M ((slotM (M k) b).tprod
      (GroupIso.W5Cubic.mRep (dualMat (slotMat (M k') b')))) := by
    rw [dualMat_slotMat, ← slotM_eq]
    exact allDeg2_tprod k b k' (!b')
  refine allDeg2_of_proj _ (fun _ : Unit => _) (fun _ => e.symm.toLinearMap) (fun _ g z => ?_)
    (fun z hz => e.symm.injective (by rw [map_zero]; exact hz ())) (fun _ => hτ)
  apply e.injective
  change e (e.symm _) = vmv2 F (d k) (d k') _
  rw [LinearEquiv.apply_symm_apply, slotM_eq, vmv2_equivariant, bRep_apply, dualMat_apply,
    Matrix.transpose_transpose]
  change _ = _ * e (e.symm z) * _
  rw [LinearEquiv.apply_symm_apply]

end Base

/-! ### The conjugation module of a module with trivial and natural layers -/

section Conj

variable {F G : Type} [Field F] [Group G] {d : Fin 3 → ℕ}
  {M : (k : Fin 3) → G →* Matrix (Fin (d k)) (Fin (d k)) F}

/-- A left inverse of `φ` vanishing on `X`, when `φ` is injective modulo `X`. -/
theorem exists_psi {n m : ℕ} (X : Submodule F (Fin n → F))
    (φ : (Fin m → F) →ₗ[F] (Fin n → F)) (hφ : ∀ v, φ v ∈ X → v = 0) :
    ∃ ψ : (Fin n → F) →ₗ[F] (Fin m → F), (∀ v, ψ (φ v) = v) ∧ ∀ u ∈ X, ψ u = 0 := by
  let Θ : X × (Fin m → F) →ₗ[F] (Fin n → F) := X.subtype.coprod φ
  have hΘ : ∀ x v, Θ (x, v) = (x : Fin n → F) + φ v := fun x v => rfl
  have hker : LinearMap.ker Θ = ⊥ := by
    refine eq_bot_iff.2 fun ⟨x, v⟩ h => ?_
    rw [LinearMap.mem_ker, hΘ] at h
    have hv : v = 0 := hφ v (by
      have : φ v = -(x : Fin n → F) := eq_neg_of_add_eq_zero_right h
      rw [this]; exact X.neg_mem x.2)
    subst hv
    rw [map_zero, add_zero] at h
    rw [Submodule.mem_bot, Prod.mk_eq_zero]
    exact ⟨Subtype.ext h, rfl⟩
  obtain ⟨L, hL⟩ := Θ.exists_leftInverse_of_injective hker
  have hL' : ∀ y, L (Θ y) = y := fun y => LinearMap.congr_fun hL y
  refine ⟨(LinearMap.snd F X (Fin m → F)).comp L, fun v => ?_, fun u hu => ?_⟩
  · have := hL' (0, v)
    rw [hΘ, Submodule.coe_zero, zero_add] at this
    simp [this]
  · have := hL' (⟨u, hu⟩, 0)
    rw [hΘ, map_zero, add_zero] at this
    simp [this]

/-- The row side for the layers of `allDeg2_conj`. -/
theorem allDeg2_rows {m n : ℕ} (S : G →* Matrix (Fin m) (Fin m) F)
    (τ : G →* Matrix (Fin n) (Fin n) F) (Fl : ℕ → Submodule F (Fin n → F))
    (hmono : ∀ i, Fl i ≤ Fl (i + 1)) (h0 : Fl 0 = ⊥) (len : ℕ) (htop : Fl len = ⊤)
    (hinv : ∀ i g, ∀ v ∈ Fl i, τ g *ᵥ v ∈ Fl i)
    (hlay : ∀ i < len, (∀ g, ∀ v ∈ Fl (i + 1), τ g *ᵥ v - v ∈ Fl i) ∨
      ∃ (k : Fin 3) (b : Bool) (φ : (Fin (d k) → F) →ₗ[F] (Fin n → F)),
        (∀ v, φ v ∈ Fl (i + 1)) ∧ (∀ v, φ v ∈ Fl i → v = 0) ∧
        (∀ u ∈ Fl (i + 1), ∃ v, u - φ v ∈ Fl i) ∧
        ∀ g v, τ g *ᵥ φ v - φ (slotMat (M k) b g *ᵥ v) ∈ Fl i)
    (h1 : AllDeg2 M (bRep S (1 : G →* Matrix (Fin n) (Fin n) F)))
    (h2 : ∀ k b, AllDeg2 M (bRep S (slotMat (M k) b))) :
    AllDeg2 M (bRep S τ) := by
  refine allDeg2_kill S τ Fl hmono h0 len htop hinv fun j hj => ?_
  rcases hlay j hj with htr | ⟨k, b, φ, -, -, hcov, heq⟩
  · obtain ⟨C, hC⟩ := (Fl (j + 1)).exists_isCompl
    refine ⟨n, 1, LinearMap.toMatrix' ((Fl (j + 1)).projection C hC), fun u hu => ⟨u, ?_⟩,
      fun g v => ?_, h1⟩
    · rw [LinearMap.toMatrix'_mulVec, Submodule.projection_apply_of_mem_left hC hu, sub_self]
      exact (Fl j).zero_mem
    · rw [MonoidHom.one_apply, Matrix.one_mulVec, LinearMap.toMatrix'_mulVec]
      exact htr g _ (Submodule.projection_apply_mem hC v)
  · refine ⟨d k, slotMat (M k) b, LinearMap.toMatrix' φ, fun u hu => ?_, fun g v => ?_, h2 k b⟩
    · obtain ⟨v, hv⟩ := hcov u hu
      exact ⟨v, by rw [LinearMap.toMatrix'_mulVec]; exact hv⟩
    · rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      exact heq g v

/-- **Simple subquotients of the conjugation module `End(U)` occur in degree at most two** when
`U = F^n` has an invariant flag `0 = Fl 0 ≤ ⋯ ≤ Fl len = U` each of whose layers is trivial or
isomorphic (through `φ`, modulo the lower term) to a slot module `M_k` or `M_k^*` (`tensor:restriction-c-r`: `Hom(X_{a,j}, X_{a,i}) ≅ X_{a,j}^* ⊗ X_{a,i}`). -/
theorem allDeg2_conj {n : ℕ} (τ : G →* Matrix (Fin n) (Fin n) F)
    (Fl : ℕ → Submodule F (Fin n → F)) (len : ℕ) (h0 : Fl 0 = ⊥) (htop : Fl len = ⊤)
    (hmono : ∀ i < len, Fl i ≤ Fl (i + 1)) (hinv : ∀ i ≤ len, ∀ g, ∀ v ∈ Fl i, τ g *ᵥ v ∈ Fl i)
    (hlay : ∀ i < len, (∀ g, ∀ v ∈ Fl (i + 1), τ g *ᵥ v - v ∈ Fl i) ∨
      ∃ (k : Fin 3) (b : Bool) (φ : (Fin (d k) → F) →ₗ[F] (Fin n → F)),
        (∀ v, φ v ∈ Fl (i + 1)) ∧ (∀ v, φ v ∈ Fl i → v = 0) ∧
        (∀ u ∈ Fl (i + 1), ∃ v, u - φ v ∈ Fl i) ∧
        ∀ g v, τ g *ᵥ φ v - φ (slotMat (M k) b g *ᵥ v) ∈ Fl i) :
    AllDeg2 M (bRep τ τ) := by
  -- the flag extended by `U` beyond `len`
  set Fl' : ℕ → Submodule F (Fin n → F) := fun i => Fl (min i len) with hFl'
  have hlo : ∀ i < len, Fl' i = Fl i ∧ Fl' (i + 1) = Fl (i + 1) := fun i hi =>
    ⟨by simp [hFl', Nat.min_eq_left hi.le], by simp [hFl', Nat.min_eq_left (Nat.succ_le_of_lt hi)]⟩
  have hmono' : ∀ i, Fl' i ≤ Fl' (i + 1) := by
    intro i
    by_cases hi : i < len
    · rw [(hlo i hi).1, (hlo i hi).2]; exact hmono i hi
    · simp only [hFl', Nat.min_eq_right (not_lt.1 hi),
        Nat.min_eq_right (le_trans (not_lt.1 hi) (Nat.le_succ i)), le_rfl]
  have h0' : Fl' 0 = ⊥ := by simp [hFl', h0]
  have htop' : Fl' len = ⊤ := by simp [hFl', htop]
  have hinv' : ∀ i g, ∀ v ∈ Fl' i, τ g *ᵥ v ∈ Fl' i := fun i => hinv _ (min_le_right _ _)
  have hlay' : ∀ i < len, (∀ g, ∀ v ∈ Fl' (i + 1), τ g *ᵥ v - v ∈ Fl' i) ∨
      ∃ (k : Fin 3) (b : Bool) (φ : (Fin (d k) → F) →ₗ[F] (Fin n → F)),
        (∀ v, φ v ∈ Fl' (i + 1)) ∧ (∀ v, φ v ∈ Fl' i → v = 0) ∧
        (∀ u ∈ Fl' (i + 1), ∃ v, u - φ v ∈ Fl' i) ∧
        ∀ g v, τ g *ᵥ φ v - φ (slotMat (M k) b g *ᵥ v) ∈ Fl' i := fun i hi => by
    rw [(hlo i hi).1, (hlo i hi).2]; exact hlay i hi
  refine allDeg2_img τ τ Fl' hmono' h0' len htop' hinv' fun i hi => ?_
  rcases hlay' i hi with htr | ⟨k, b, φ, hφB, hφA, hcov, heq⟩
  · obtain ⟨C, hC⟩ := (Fl' i).exists_isCompl
    have hker : LinearMap.ker (C.projection (Fl' i) hC.symm) = Fl' i :=
      Submodule.ker_projection hC.symm
    refine ⟨n, 1, LinearMap.toMatrix' (C.projection (Fl' i) hC.symm), fun u _ hu => ?_,
      fun g u hu => ?_, allDeg2_rows (M := M) (1 : G →* Matrix (Fin n) (Fin n) F) τ Fl' hmono' h0'
        len htop' hinv' hlay' allDeg2_triv
        fun k b => allDeg2_triv_slot k b⟩
    · rw [LinearMap.toMatrix'_mulVec] at hu
      rw [← hker]; exact hu
    · rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, MonoidHom.one_apply,
        Matrix.one_mulVec, ← sub_eq_zero, ← map_sub]
      rw [← LinearMap.mem_ker, hker]
      exact htr g u hu
  · obtain ⟨ψ, hψφ, hψ0⟩ := exists_psi (Fl' i) φ hφA
    refine ⟨d k, slotMat (M k) b, LinearMap.toMatrix' ψ, fun u hu h => ?_, fun g u hu => ?_,
      allDeg2_rows (M := M) (slotMat (M k) b) τ Fl' hmono' h0' len htop' hinv' hlay'
        (allDeg2_slot_triv k b) fun k' b' => allDeg2_slot_slot k b k' b'⟩
    · rw [LinearMap.toMatrix'_mulVec] at h
      obtain ⟨v, hv⟩ := hcov u hu
      have hv0 : v = 0 := by
        have e : ψ u = ψ (u - φ v) + ψ (φ v) := by rw [← map_add, sub_add_cancel]
        rw [h, hψ0 _ hv, hψφ, zero_add] at e
        exact e.symm
      rw [hv0, map_zero, sub_zero] at hv
      exact hv
    · rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
      obtain ⟨v, hv⟩ := hcov u hu
      have eu : u = (u - φ v) + φ v := by abel
      have e1 : ψ (τ g *ᵥ (u - φ v)) = 0 := hψ0 _ (hinv' i g _ hv)
      have e2 : ψ (τ g *ᵥ φ v) = slotMat (M k) b g *ᵥ v := by
        have e : τ g *ᵥ φ v = (τ g *ᵥ φ v - φ (slotMat (M k) b g *ᵥ v)) +
            φ (slotMat (M k) b g *ᵥ v) := by abel
        rw [e, map_add, hψ0 _ (heq g v), hψφ, zero_add]
      rw [eu, Matrix.mulVec_add, map_add, map_add, e1, e2, hψ0 _ hv, hψφ, zero_add, zero_add]

end Conj

/-! ### Passing to a subgroup covering the group modulo a kernel acting trivially -/

section Restrict

variable {F G G' : Type} [Field F] [Group G] [Group G'] (ι : G' →* G)

/-- **Restriction to a subgroup that covers modulo elements acting trivially on `N/P`** keeps
`N/P` simple. -/
theorem isSimple_restrict {W : Type} [AddCommGroup W] [Module F W] (σ : Representation F G W)
    {N P : Submodule F W} (hs : IsSimpleSubquot σ N P)
    (hcov : ∀ g, ∃ e : G', ∀ x ∈ N, σ ((ι e)⁻¹ * g) x - x ∈ P) :
    IsSimpleSubquot (σ.comp ι) N P := by
  refine ⟨hs.le, fun e x hx => hs.invN (ι e) x hx, fun e x hx => hs.invP (ι e) x hx,
    fun X hPX hXN hX => hs.simple X hPX hXN fun g x hx => ?_⟩
  obtain ⟨e, he⟩ := hcov g
  have hp := he x (hXN hx)
  have e1 : σ g x = σ (ι e) (σ ((ι e)⁻¹ * g) x - x) + σ (ι e) x := by
    rw [map_sub, sub_add_cancel, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel_left]
  rw [e1]
  exact X.add_mem (hX e _ (hPX hp)) (hX e x hx)

/-- An isomorphism of simple subquotients for the subgroup lifts to the group, when the covering
elements act trivially on the target and on `N/P`. -/
theorem iso_restrict_up {W T : Type} [AddCommGroup W] [Module F W] [AddCommGroup T] [Module F T]
    (σ : Representation F G W) (τ : Representation F G T) {N P : Submodule F W}
    {N' P' : Submodule F T} (hs : IsSimpleSubquot σ N P)
    (hcov : ∀ g, ∃ e : G', τ ((ι e)⁻¹ * g) = 1 ∧ ∀ x ∈ N, σ ((ι e)⁻¹ * g) x - x ∈ P)
    (hsq : IsSimpleSubquot (τ.comp ι) N' P') (hiso : SubquotIso (σ.comp ι) N P (τ.comp ι) N' P') :
    IsSimpleSubquot τ N' P' ∧ SubquotIso σ N P τ N' P' := by
  have hτ : ∀ g, ∃ e : G', τ g = τ (ι e) := fun g => by
    obtain ⟨e, he, -⟩ := hcov g
    refine ⟨e, ?_⟩
    have : g = ι e * ((ι e)⁻¹ * g) := by group
    rw [this, map_mul, he, mul_one]
  refine ⟨⟨hsq.le, fun g x hx => ?_, fun g x hx => ?_, fun X h1 h2 hX => hsq.simple X h1 h2
    fun e x hx => hX (ι e) x hx⟩, ?_⟩
  · obtain ⟨e, he⟩ := hτ g; rw [he]; exact hsq.invN e x hx
  · obtain ⟨e, he⟩ := hτ g; rw [he]; exact hsq.invP e x hx
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hiso
  refine ⟨f, hf1, hf2, hf3, fun g x hx => ?_⟩
  obtain ⟨e, he, hN⟩ := hcov g
  have hg : g = ι e * ((ι e)⁻¹ * g) := by group
  have hp := hN x hx
  have e1 : σ g x = σ (ι e) (σ ((ι e)⁻¹ * g) x - x) + σ (ι e) x := by
    rw [map_sub, sub_add_cancel, ← mul_apply_eq_comp, ← map_mul, ← hg]
  have hτg : τ g = τ (ι e) := by rw [hg, map_mul, he, mul_one]
  rw [e1, map_add, hτg]
  have h1 : f (σ (ι e) (σ ((ι e)⁻¹ * g) x - x)) ∈ P' :=
    (hf2 _ (hs.invN (ι e) _ (N.sub_mem (hs.invN _ x hx) hx))).2 (hs.invP (ι e) _ hp)
  have h2 := hf4 e x hx
  have e2 : f (σ (ι e) (σ ((ι e)⁻¹ * g) x - x)) + f (σ (ι e) x) - τ (ι e) (f x) =
      f (σ (ι e) (σ ((ι e)⁻¹ * g) x - x)) + (f ((σ.comp ι) e x) - (τ.comp ι) e (f x)) := by
    simp only [MonoidHom.coe_comp, Function.comp_apply]; abel
  rw [e2]
  exact P'.add_mem h1 h2

theorem slotM_comp {n : ℕ} (A : G →* Matrix (Fin n) (Fin n) F) (b : Bool) :
    slotM (A.comp ι) b = (slotM A b).comp ι := by
  refine MonoidHom.ext fun e => LinearMap.ext fun v => ?_
  cases b
  · rfl
  · simp [slotM_apply, dualMat_apply]

theorem slotM_eq_one {n : ℕ} (A : G →* Matrix (Fin n) (Fin n) F) (b : Bool) {h : G}
    (hh : A h = 1) : slotM A b h = 1 := by
  have hi : A h⁻¹ = 1 := by
    have := mat_inv_mul A h
    rwa [hh, Matrix.mul_one] at this
  refine LinearMap.ext fun v => ?_
  cases b
  · simp [slotM_apply, hh]
  · simp [slotM_apply, dualMat_apply, hi]

variable {d : Fin 3 → ℕ} {M : (k : Fin 3) → G →* Matrix (Fin (d k)) (Fin (d k)) F}

/-- **Occurrence in degree at most two passes from a subgroup covering the group modulo elements
acting trivially on the three spaces and on `N/P`.** -/
theorem deg2M_of_restrict {W : Type} [AddCommGroup W] [Module F W] (σ : Representation F G W)
    {N P : Submodule F W} (hs : IsSimpleSubquot σ N P)
    (hcov : ∀ g, ∃ e : G', (∀ k, M k ((ι e)⁻¹ * g) = 1) ∧
      ∀ x ∈ N, σ ((ι e)⁻¹ * g) x - x ∈ P)
    (hd : Deg2M (fun k => (M k).comp ι) (σ.comp ι) N P) : Deg2M M σ N P := by
  rcases hd with htriv | ⟨k, b, N', P', hsq, hiso⟩ | ⟨k, b, k', b', N', P', hsq, hiso⟩
  · refine Or.inl fun g x hx => ?_
    obtain ⟨e, -, hN⟩ := hcov g
    have hg : g = ι e * ((ι e)⁻¹ * g) := by group
    have e1 : σ g x - x = σ (ι e) (σ ((ι e)⁻¹ * g) x - x) + (σ (ι e) x - x) := by
      rw [map_sub, ← mul_apply_eq_comp, ← map_mul, ← hg]; abel
    rw [e1]
    exact P.add_mem (hs.invP (ι e) _ (hN x hx)) (htriv e x hx)
  · rw [slotM_comp] at hsq hiso
    obtain ⟨h1, h2⟩ := iso_restrict_up ι σ (slotM (M k) b) hs (fun g => by
      obtain ⟨e, he, hN⟩ := hcov g
      exact ⟨e, slotM_eq_one (M k) b (he k), hN⟩) hsq hiso
    exact Or.inr (Or.inl ⟨k, b, N', P', h1, h2⟩)
  · have hc : ((slotM ((M k).comp ι) b).tprod (slotM ((M k').comp ι) b')) =
        ((slotM (M k) b).tprod (slotM (M k') b')).comp ι := by
      rw [slotM_comp, slotM_comp]; rfl
    rw [hc] at hsq hiso
    obtain ⟨h1, h2⟩ := iso_restrict_up ι σ ((slotM (M k) b).tprod (slotM (M k') b')) hs
      (fun g => by
        obtain ⟨e, he, hN⟩ := hcov g
        refine ⟨e, ?_, hN⟩
        rw [Representation.tprod_apply, slotM_eq_one (M k) b (he k),
          slotM_eq_one (M k') b' (he k')]
        exact TensorProduct.map_id) hsq hiso
    exact Or.inr (Or.inr ⟨k, b, k', b', N', P', h1, h2⟩)

end Restrict

end GroupIso.W20KerR
