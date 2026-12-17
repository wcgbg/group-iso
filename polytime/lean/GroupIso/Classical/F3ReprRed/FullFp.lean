import GroupIso.Classical.Alg.Defs
import GroupIso.Deg2.W10Shifts.ShScal
import GroupIso.Classical.W4OddR.NatIrred

/-!
# The containing full classical groups in the input coordinates

Clause (iii) of `family:representation-reduction` and Definition
`family:binary-target-models` ask for "the actions of the containing full
classical groups under the corresponding natural, dual, and twisted tensor actions". The input of
the Lean statement (`ReprRedInst`) gives the natural module `V_i = F_p^{d_i}` of the factor `i` and
the generators of `D` on it, over `F_p`. This file defines the containing full classical group of
the factor `i` intrinsically in these coordinates and proves the representation-theoretic fact
that the proof of the paper uses (`family:representation-reduction`: the fixed denominators and the displayed
square denominators are preserved by the full classical groups):

* `F3ReprRed.facGrp I i`: the image `D_i ≤ GL(d_i, F_p)` of `D` on `V_i`.
* `F3ReprRed.FullFp I i`: the elements of `GL(d_i, F_p)` that commute with the commutant of
  `D_i` (that is, are `K_i`-linear) and preserve every `D_i`-invariant `F_p`-bilinear form on
  `V_i`: the containing full classical group `GL(n_i, K_i)`, `Sp`, `U` (`family:classical-characters`), and
  for an orthogonal factor the polar symplectic group `Sp(b_Q) ⊇ O(Q)` (`family:projected-equation-construction`),
  seen over `F_p`; it contains `D_i` (`facGrp_le_fullFp`).
* `F3ReprRed.tdF δ`: the natural (`δ = false`) or dual (`δ = true`, `g ↦ g^{-T}`) action.
* `F3ReprRed.hom_full` (**intertwiners of `D` are intertwiners of the full groups**): every
  `F_p`-linear map `V_k^{(ε)} → V_i^{(δ)}` between natural or dual modules that is
  `D`-equivariant is equivariant for every element of `∏_j FullFp I j`. For `i ≠ k` it vanishes;
  for `i = k` this is the definition of `FullFp` (commutant, invariant bilinear forms), with the
  remaining case `V_i^* → V_i` reduced to the bilinear case by irreducibility.
* `F3ReprRed.fixed_zero`: `V_i` and `V_i^*` have no nonzero `D`-fixed vectors.

The facts about `D` come from the classical promise (`ReprRedInst.ClassicalWitness`): `V_i` is
irreducible over `F_p` (`inv_sub_eq`, from `natural_scalar_span` and `clForm_irr_cent`), and
`d_i ≥ 2` (`two_le_d`).
-/

namespace GroupIso.F3ReprRed

open GroupIso.Classical Matrix

noncomputable section

/-! ### Natural and dual actions -/

/-- The natural (`δ = false`) or dual (`δ = true`, `g ↦ (g⁻¹)ᵀ`) action. -/
def tdF {R : Type*} [CommRing R] {n : ℕ} (δ : Bool) : GL (Fin n) R →* GL (Fin n) R :=
  if δ then dualHomR n else MonoidHom.id _

theorem tdF_false {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) : tdF false g = g := rfl

theorem tdF_true {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    ((tdF true g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
      ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ := rfl

/-- `tdF δ g` agrees with the action in `ReprRedInst.BasicOK`. -/
theorem tdF_eq_ite {R : Type*} [CommRing R] {n : ℕ} (δ : Bool) (g : GL (Fin n) R) :
    tdF δ g = if δ then dualHomR n g else g := by
  cases δ <;> rfl

/-- `(tdF δ g)ᵀ = tdF (!δ) g⁻¹`. -/
theorem tdF_transpose {R : Type*} [CommRing R] {n : ℕ} (δ : Bool) (g : GL (Fin n) R) :
    ((tdF δ g : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ =
      ((tdF (!δ) g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
  cases δ
  · show (g : Matrix (Fin n) (Fin n) R)ᵀ = ((g⁻¹⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀ
    rw [inv_inv]
  · show ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)ᵀᵀ = ((g⁻¹ : GL (Fin n) R) :
      Matrix (Fin n) (Fin n) R)
    rw [Matrix.transpose_transpose]

theorem tdF_true_inv {R : Type*} [CommRing R] {n : ℕ} (g : GL (Fin n) R) :
    ((tdF true g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = (g : Matrix (Fin n) (Fin n) R)ᵀ := by
  rw [tdF_true, inv_inv]

/-- Equality of rectangular matrices from equality of their actions. -/
theorem mat_ext_mulVec {R : Type*} [CommRing R] {m n : ℕ} {A B : Matrix (Fin m) (Fin n) R}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext r c
  have := congrFun (h (Pi.single c 1)) r
  simpa [mulVec_single] using this

variable (I : ReprRedInst) [Fact I.p.Prime]

/-! ### The full group in the input coordinates -/

/-- The image `D_i ≤ GL(d_i, F_p)` of `D` on its `i`-th natural module. -/
def facGrp (i : ℕ) : Subgroup (GL (Fin (I.d i)) (ZMod I.p)) := (I.natGL i).range

/-- **The containing full classical group of the factor `i`, in the input coordinates**
(`family:representation-reduction`, `family:binary-target-models`, `family:classical-characters`, `family:projected-equation-construction`): the invertible `F_p`-matrices `h` on `V_i`
that commute with every matrix commuting with `D_i` (the commutant is `K_i`, so `h` is
`K_i`-linear) and preserve every `D_i`-invariant `F_p`-bilinear form `B` (`hᵀ B h = B`). For the
factor types this is `GL(n_i, K_i)`, `Sp`, `U`, and for an orthogonal factor the polar symplectic
group `Sp(b_Q) ⊇ O(Q)` that the paper uses at this stage (`family:projected-equation-construction`, `family:representation-reduction`); it
contains the transported full (polar) classical group of every classical witness
(`F3ReprRed.fullPolar_le_fullFp`). -/
def FullFp (i : ℕ) : Subgroup (GL (Fin (I.d i)) (ZMod I.p)) where
  carrier := {h |
    (∀ C : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p),
      (∀ g ∈ facGrp I i, g.1 * C = C * g.1) → h.1 * C = C * h.1) ∧
    (∀ B : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p),
      (∀ g ∈ facGrp I i, g.1ᵀ * B * g.1 = B) → h.1ᵀ * B * h.1 = B)}
  one_mem' := ⟨fun C _ => by simp, fun B _ => by simp⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨fun C hC => ?_, fun B hB => ?_⟩
    · simp only [Units.val_mul]
      rw [Matrix.mul_assoc, hb.1 C hC, ← Matrix.mul_assoc, ha.1 C hC, Matrix.mul_assoc]
    · simp only [Units.val_mul, Matrix.transpose_mul]
      have := ha.2 B hB
      calc b.1ᵀ * a.1ᵀ * B * (a.1 * b.1) = b.1ᵀ * (a.1ᵀ * B * a.1) * b.1 := by
            simp only [Matrix.mul_assoc]
        _ = B := by rw [this, hb.2 B hB]
  inv_mem' := by
    intro a ha
    have e1 : a.1 * (a⁻¹).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have e2 : (a⁻¹).1 * a.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    refine ⟨fun C hC => ?_, fun B hB => ?_⟩
    · have h := ha.1 C hC
      calc (a⁻¹).1 * C = (a⁻¹).1 * C * (a.1 * (a⁻¹).1) := by rw [e1, Matrix.mul_one]
        _ = (a⁻¹).1 * (a.1 * C) * (a⁻¹).1 := by rw [h]; simp only [Matrix.mul_assoc]
        _ = C * (a⁻¹).1 := by rw [← Matrix.mul_assoc, e2, Matrix.one_mul]
    · have h := ha.2 B hB
      have e3 : (a⁻¹).1ᵀ * a.1ᵀ = 1 := by rw [← Matrix.transpose_mul, e1, Matrix.transpose_one]
      calc (a⁻¹).1ᵀ * B * (a⁻¹).1 = (a⁻¹).1ᵀ * (a.1ᵀ * B * a.1) * (a⁻¹).1 := by rw [h]
        _ = B := by
            simp only [← Matrix.mul_assoc]
            rw [e3, Matrix.one_mul, Matrix.mul_assoc, e1, Matrix.mul_one]

/-- `D_i` lies in its full group. -/
theorem facGrp_le_fullFp (i : ℕ) : facGrp I i ≤ FullFp I i := by
  intro g hg
  exact ⟨fun C hC => hC g hg, fun B hB => hB g hg⟩

/-! ### Facts from the classical promise -/

/-- The matrix of `natGL i` on an element of the image of the cover. -/
theorem natGL_Phi {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (ψ : ∀ i : Fin I.t, (Fin (Fs i).n → (Fs i).K) ≃+ (Fin (I.d i) → ZMod I.p))
    (hψ : ∀ g i v, ((((Φ g : I.Amb) i : GL _ _) : Matrix _ _ (ZMod I.p))).mulVec (ψ i v) =
        ψ i (((ClProd.nat Fs i g : GL _ _) : Matrix _ _ (Fs i).K).mulVec v))
    (i : Fin I.t) (x : ClProd Fs) (w : Fin (I.d i) → ZMod I.p) :
    ((I.natGL i (Φ x) : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ w =
      ψ i (((ClProd.nat Fs i x : GL _ _) : Matrix _ _ (Fs i).K) *ᵥ (ψ i).symm w) := by
  have h := hψ x i ((ψ i).symm w)
  rw [AddEquiv.apply_symm_apply] at h
  rw [← h]
  simp [ReprRedInst.natGL, i.2]

/-- `d_i ≥ 2` for every factor. -/
theorem two_le_d (hI : I.Valid) {i : ℕ} (hi : i < I.t) : 2 ≤ I.d i := by
  obtain ⟨Fs, Φ, hS, -, -, ψ, -⟩ := hI.classical
  set i' : Fin I.t := ⟨i, hi⟩
  have hc := Fintype.card_congr (ψ i').toEquiv
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  have hp := (Fact.out : I.p.Prime).two_le
  have hK : I.p ≤ Fintype.card (Fs i').K := by
    have := Fintype.card_le_of_injective _ (ZMod.castHom (dvd_refl I.p) (Fs i').K).injective
    simpa using this
  have hn : 64 ≤ (Fs i').n := (hS i').2.1
  have h1 : I.p ^ (Fs i').n ≤ I.p ^ I.d i := by
    rw [← hc]; exact Nat.pow_le_pow_left hK _
  have := (Nat.pow_le_pow_iff_right hp).1 h1
  omega

/-- **The natural modules are irreducible over `F_p`.** -/
theorem inv_sub_eq (hI : I.Valid) {i : ℕ} (hi : i < I.t)
    (W : Submodule (ZMod I.p) (Fin (I.d i) → ZMod I.p))
    (hW : ∀ g : I.grp, ∀ v ∈ W, ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  obtain ⟨Fs, Φ, hS, -, hsurj, ψ, hψ⟩ := hI.classical
  set i' : Fin I.t := ⟨i, hi⟩
  let F := (Fs i').form
  let U0 : AddSubgroup (Fin (Fs i').n → (Fs i').K) :=
    W.toAddSubgroup.comap (ψ i').toAddMonoidHom
  have hU0 : ∀ M ∈ Set.range fun g : F.derived =>
      ((g : GL (Fin (Fs i').n) (Fs i').K) : Matrix _ _ (Fs i').K), ∀ v ∈ U0, M *ᵥ v ∈ U0 := by
    rintro _ ⟨g, rfl⟩ v hv
    let x : ClProd Fs := Pi.mulSingle i' g
    have hx : ClProd.nat Fs i' x = g := by simp [x, ClProd.nat]
    have := hW (Φ x) (ψ i' v) hv
    rw [natGL_Phi I ψ hψ i' x, AddEquiv.symm_apply_apply, hx] at this
    exact this
  have hsc := GroupIso.W10Shifts.natural_scalar_span F (hS i').1 (hS i').2
  let U : Submodule (Fs i').K (Fin (Fs i').n → (Fs i').K) :=
    { U0 with smul_mem' := fun c v hv => GroupIso.W10Shifts.scalSpan_inv hsc U0 hU0 c hv }
  have hirr := (GroupIso.Classical.W4OddR.clForm_irr_cent F (hS i').1 (by have := (hS i').2.1; omega)
    (le_refl 4 |>.trans (by norm_num : 4 ≤ 32)) (hS i').2.2).1
  rcases hirr U (fun g v hv => hU0 _ ⟨g, rfl⟩ v hv) with h | h
  · left
    rw [eq_bot_iff]
    intro w hw
    have : (ψ i').symm w ∈ U := by
      show ψ i' ((ψ i').symm w) ∈ W
      rw [AddEquiv.apply_symm_apply]; exact hw
    rw [h, Submodule.mem_bot] at this
    rw [Submodule.mem_bot, ← AddEquiv.apply_symm_apply (ψ i') w, this, map_zero]
  · right
    rw [eq_top_iff]
    intro w _
    have : (ψ i').symm w ∈ U := by rw [h]; trivial
    have h2 : ψ i' ((ψ i').symm w) ∈ W := this
    rwa [AddEquiv.apply_symm_apply] at h2

/-- An injective `F_p`-linear functional on `F_p^d` forces `d ≤ 1`. -/
theorem le_one_of_inj {P d : ℕ} [Fact P.Prime] (f : (Fin d → ZMod P) →ₗ[ZMod P] ZMod P)
    (hf : Function.Injective f) : d ≤ 1 := by
  have := LinearMap.finrank_le_finrank_of_injective hf
  rwa [Module.finrank_fin_fun, Module.finrank_self] at this

/-- The functional `w ↦ v ⬝ w`. -/
def dotL {P d : ℕ} (v : Fin d → ZMod P) : (Fin d → ZMod P) →ₗ[ZMod P] ZMod P where
  toFun w := v ⬝ᵥ w
  map_add' := dotProduct_add v
  map_smul' c w := dotProduct_smul c v w

/-- **No nonzero fixed vectors** in `V_i` and in `V_i^*`. -/
theorem fixed_zero (hI : I.Valid) {i : ℕ} (hi : i < I.t) (δ : Bool)
    (v : Fin (I.d i) → ZMod I.p) (hv : ∀ g : I.grp, (tdF δ (I.natGL i g)).1 *ᵥ v = v) :
    v = 0 := by
  have h2 := two_le_d I hI hi
  cases δ with
  | false =>
    by_contra hv0
    rcases inv_sub_eq I hI hi (Submodule.span (ZMod I.p) {v}) (fun g w hw => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
        rw [Matrix.mulVec_smul]
        refine Submodule.smul_mem _ c ?_
        have := hv g
        rw [tdF_false] at this
        rw [this]; exact Submodule.mem_span_singleton_self v) with h | h
    · exact hv0 (Submodule.span_singleton_eq_bot.1 h)
    · have := finrank_span_singleton (K := ZMod I.p) hv0
      rw [h, finrank_top, Module.finrank_fin_fun] at this
      omega
  | true =>
    have hT : ∀ g : I.grp, (I.natGL i g).1ᵀ *ᵥ v = v := by
      intro g
      have e : (I.natGL i g).1ᵀ * (tdF true (I.natGL i g)).1 = 1 := by
        rw [tdF_true, ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.transpose_one]
      conv_lhs => rw [← hv g, Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
    rcases inv_sub_eq I hI hi (LinearMap.ker (dotL v)) (fun g w hw => by
        rw [LinearMap.mem_ker] at hw ⊢
        change v ⬝ᵥ _ = 0
        rw [dotProduct_mulVec, ← mulVec_transpose, hT g]
        exact hw) with h | h
    · exact absurd (le_one_of_inj (dotL v) (LinearMap.ker_eq_bot.1 h)) (by omega)
    · funext j
      have : Pi.single j (1 : ZMod I.p) ∈ LinearMap.ker (dotL v) := by rw [h]; trivial
      rw [LinearMap.mem_ker] at this
      change v ⬝ᵥ Pi.single j 1 = 0 at this
      simpa [dotProduct_single] using this

/-- Elements of `D` with a prescribed component on the factor `k` and trivial on the factor
`i ≠ k` (from the product structure of the cover). -/
theorem exists_single (hI : I.Valid) {i k : ℕ} (hi : i < I.t) (hk : k < I.t) (hik : i ≠ k)
    (g0 : I.grp) : ∃ g : I.grp, I.natGL i g = 1 ∧ I.natGL k g = I.natGL k g0 := by
  obtain ⟨Fs, Φ, -, -, hsurj, ψ, hψ⟩ := hI.classical
  obtain ⟨x0, rfl⟩ := hsurj g0
  set k' : Fin I.t := ⟨k, hk⟩
  set i' : Fin I.t := ⟨i, hi⟩
  let x : ClProd Fs := Pi.mulSingle k' (x0 k')
  refine ⟨Φ x, Units.ext (mat_ext_mulVec fun w => ?_), Units.ext (mat_ext_mulVec fun w => ?_)⟩
  · have hne : i' ≠ k' := fun h => hik (congrArg Fin.val h)
    have hx : ClProd.nat Fs i' x = 1 := by
      simp [x, ClProd.nat, Pi.mulSingle_eq_of_ne hne]
    have := natGL_Phi I ψ hψ i' x w
    rw [hx] at this
    simpa using this
  · have hx : ClProd.nat Fs k' x = ClProd.nat Fs k' x0 := by simp [x, ClProd.nat]
    have e1 := natGL_Phi I ψ hψ k' x w
    have e2 := natGL_Phi I ψ hψ k' x0 w
    rw [hx] at e1
    exact e1.trans e2.symm

/-- The case `V_i → V_i^*` (an invariant bilinear form) of `hom_full`. -/
theorem bilin_full {i : ℕ} (B : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (hB : ∀ g : I.grp, B * (I.natGL i g).1 = (tdF true (I.natGL i g)).1 * B)
    {h : GL (Fin (I.d i)) (ZMod I.p)} (hh : h ∈ FullFp I i) :
    B * h.1 = (tdF true h).1 * B := by
  have key : ∀ x : GL (Fin (I.d i)) (ZMod I.p), x.1ᵀ * (tdF true x).1 = 1 := fun x => by
    rw [tdF_true, ← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one]
  have key' : ∀ x : GL (Fin (I.d i)) (ZMod I.p), (tdF true x).1 * x.1ᵀ = 1 := fun x => by
    rw [tdF_true, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.transpose_one]
  have h1 := hh.2 B (by
    rintro _ ⟨g, rfl⟩
    rw [Matrix.mul_assoc, hB g, ← Matrix.mul_assoc, key, Matrix.one_mul])
  calc B * h.1 = (tdF true h).1 * (h.1ᵀ * B * h.1) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, key', Matrix.one_mul]
    _ = (tdF true h).1 * B := by rw [h1]

/-- **`D`-intertwiners between natural and dual modules are intertwiners of the full groups**
(`family:representation-reduction`). Let `A : V_k^{(ε)} → V_i^{(δ)}` be `F_p`-linear (`V^{(false)} = V`,
`V^{(true)} = V^*` with `g ↦ g^{-T}`) and `D`-equivariant. Then `A` is equivariant for every
`h ∈ ∏_j FullFp I j`. For `i ≠ k` it is zero (`D_k` has no fixed vectors on `V_k^{(ε)}`); for
`i = k` it is a commutant element, a transposed one, an invariant bilinear form, or (from the
irreducibility of `V_i`) zero or the inverse of an invariant bilinear form. -/
theorem hom_full (hI : I.Valid) {i k : ℕ} (hi : i < I.t) (hk : k < I.t) (δ ε : Bool)
    (A : Matrix (Fin (I.d i)) (Fin (I.d k)) (ZMod I.p))
    (hA : ∀ g : I.grp, A * (tdF ε (I.natGL k g)).1 = (tdF δ (I.natGL i g)).1 * A)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j) :
    A * (tdF ε (h k)).1 = (tdF δ (h i)).1 * A := by
  by_cases hik : i = k
  · subst hik
    have hcomm : ∀ C : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p),
        (∀ g : I.grp, (I.natGL i g).1 * C = C * (I.natGL i g).1) →
          ∀ x ∈ FullFp I i, x.1 * C = C * x.1 := by
      intro C hC x hx
      exact hx.1 C (by rintro _ ⟨g, rfl⟩; exact hC g)
    cases ε <;> cases δ
    · exact (hcomm A (fun g => (hA g).symm) _ (hh i)).symm
    · exact bilin_full I A (fun g => hA g) (hh i)
    · -- `V_i^* → V_i`: zero or the inverse of an invariant bilinear form
      rcases inv_sub_eq I hI hi (LinearMap.range (Matrix.toLin' A)) (by
          rintro g _ ⟨w, rfl⟩
          refine ⟨(tdF true (I.natGL i g)).1 *ᵥ w, ?_⟩
          simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec]
          have := hA g
          rw [tdF_false] at this
          rw [this]) with h0 | h0
      · have : A = 0 := by
          ext r c
          have hm : Matrix.toLin' A (Pi.single c 1) ∈ LinearMap.range (Matrix.toLin' A) :=
            ⟨_, rfl⟩
          rw [h0, Submodule.mem_bot, Matrix.toLin'_apply, mulVec_single] at hm
          simpa using congrFun hm r
        simp [this]
      · have hsurj : Function.Surjective A.mulVec := by
          intro w
          have : w ∈ LinearMap.range (Matrix.toLin' A) := by rw [h0]; trivial
          obtain ⟨y, hy⟩ := this
          exact ⟨y, hy⟩
        have hU : IsUnit A := (Matrix.mulVec_surjective_iff_isUnit).1 hsurj
        have hAi : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hU)
        have hiA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).1 hU)
        have hB := bilin_full I A⁻¹ (fun g => by
          have := hA g
          rw [tdF_false] at this
          calc A⁻¹ * (I.natGL i g).1 = A⁻¹ * ((I.natGL i g).1 * A) * A⁻¹ := by
                rw [Matrix.mul_assoc, Matrix.mul_assoc, hAi, Matrix.mul_one]
            _ = (tdF true (I.natGL i g)).1 * A⁻¹ := by
                rw [← this]; simp only [← Matrix.mul_assoc]; rw [hiA, Matrix.one_mul])
          (hh i)
        rw [tdF_false]
        calc A * (tdF true (h i)).1 = A * ((tdF true (h i)).1 * A⁻¹) * A := by
              rw [Matrix.mul_assoc, Matrix.mul_assoc, hiA, Matrix.mul_one]
          _ = (h i).1 * A := by
              rw [← hB]; simp only [← Matrix.mul_assoc]; rw [hAi, Matrix.one_mul]
    · -- `V_i^* → V_i^*`: the transpose is in the commutant
      have hC := hcomm Aᵀ (fun g => by
        have := hA g⁻¹
        rw [map_inv, tdF_true_inv] at this
        have := congrArg Matrix.transpose this
        rwa [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this)
        _ ((FullFp I i).inv_mem (hh i))
      have := congrArg Matrix.transpose hC
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose] at this
      rw [tdF_true]
      exact this
  · -- different factors: `A = 0`
    have hA0 : A = 0 := by
      ext r c
      let v : Fin (I.d k) → ZMod I.p := fun c => A r c
      have hv : ∀ g : I.grp, (tdF (!ε) (I.natGL k g)).1 *ᵥ v = v := by
        intro g0
        obtain ⟨g, hg1, hg2⟩ := exists_single I hI hi hk hik g0⁻¹
        have := hA g
        rw [hg1, hg2, map_one, Units.val_one, Matrix.one_mul] at this
        have hrow : (tdF ε (I.natGL k g0⁻¹)).1ᵀ *ᵥ v = v := by
          funext c'
          have e := congrFun (congrFun this r) c'
          rw [Matrix.mul_apply] at e
          show _ = A r c'
          rw [← e]
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        rwa [tdF_transpose, map_inv (I.natGL k), inv_inv] at hrow
      have := fixed_zero I hI hk (!ε) v hv
      exact congrFun this c
    simp [hA0]

end

end GroupIso.F3ReprRed
