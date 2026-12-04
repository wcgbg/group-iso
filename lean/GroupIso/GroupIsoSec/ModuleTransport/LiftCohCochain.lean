import GroupIso.GroupIsoSec.ModuleTransport.LiftCohCoords

/-!
# The cochains of the instance of `group:h1-transport` on `Hom(V, U)`

`group:problem-and-main-results` (the cochain conventions of `group:cohomology-problem`) and `group:lifting-the-triples`. The
instance `ModAlg4.liftInst` has `j = 1`, arguments `U = V_0 = F_p^s` and `V = V_1 = F_p^{a - s}`,
the shape `U ⊗ V^*`, `N_B = Z_B` and `P_B = 0`. Its coefficient vectors are indexed by
`Fin D`, `D = s (a - s)` only propositionally (`liftInst_D`), so they are read as `s × (a - s)`
matrices through `homIdx` (`toM`), and its 1-cochains as functions `Q → Mat_{s × (a - s)}`
(`toQ`). In these coordinates:

* `Q` acts by `T ↦ ρ₀(q) T ρ₁(q)⁻¹` and `Γ` by `T ↦ α₀(g) T α₁(g)⁻¹` (`toM_LQ`, `toM_LΓ`);
* the coboundaries of degrees zero and one are the usual ones (`toM_δ_zero`, `toM_δ_one`);
* the cocycles of the instance are the 1-cocycles (`isCocycle_iff`), the zero subspace `Trivial`
  is the space of 1-coboundaries (`mem_trivial_iff`), and it is the denominator `P`
  (`Psp_eq_trivial`);
* the action of `Γ` on cochains is `(g f)(q) = α₀(g) f(β_g⁻¹ q) α₁(g)⁻¹` (`toQ_act`);
* listed cochains are read entrywise (`toQ_decCochain`).
-/

namespace GroupIso.GroupIsoSec.ModAlg5

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 GroupIso.GroupIsoSec.ModAlg3
  GroupIso.GroupIsoSec.ModAlg4 GroupIso.CayleyTable Matrix

/-! ### Coordinates of `Hom(V, U)` -/

section Coords

variable {memb : PermGrp × List ℕ → Option SLP} {I : ModuleCompatInst} {d : SocleOut × SocleOut}
  {w : TripleL} {ks : List TripleL}

/-- The dimension of `Z_B = U ⊗ V^*` is `s (a - s)`. -/
theorem liftInst_D : (liftInst memb I d w ks).D = d.1.s * (I.a - d.1.s) :=
  (homShape_dim _).symm

/-- The coordinates of `Z_B`: the pair `(i, j)` at `i (a - s) + j`. -/
def eV (memb : PermGrp × List ℕ → Option SLP) (I : ModuleCompatInst) (d : SocleOut × SocleOut)
    (w : TripleL) (ks : List TripleL) :
    Fin d.1.s × Fin (I.a - d.1.s) ≃ Fin (liftInst memb I d w ks).D :=
  homIdx (liftInst memb I d w ks).d

theorem eV_val (x : Fin d.1.s × Fin (I.a - d.1.s)) :
    (eV memb I d w ks x : ℕ) = x.2 + (I.a - d.1.s) * x.1 := rfl

/-- A vector of `Z_B` as an `s × (a - s)` matrix. -/
def toM (v : (liftInst memb I d w ks).Vec) :
    Matrix (Fin d.1.s) (Fin (I.a - d.1.s)) (ZMod I.base.p) :=
  Matrix.of fun i j => v (eV memb I d w ks (i, j))

theorem toM_apply (v : (liftInst memb I d w ks).Vec) (i : Fin d.1.s) (j : Fin (I.a - d.1.s)) :
    toM v i j = v (eV memb I d w ks (i, j)) := rfl

theorem toM_injective :
    Function.Injective (toM (memb := memb) (I := I) (d := d) (w := w) (ks := ks)) := by
  intro v v' h
  funext c
  obtain ⟨x, rfl⟩ := (eV memb I d w ks).surjective c
  exact congrFun (congrFun h x.1) x.2

theorem toM_add (v v' : (liftInst memb I d w ks).Vec) : toM (v + v') = toM v + toM v' := rfl
theorem toM_sub (v v' : (liftInst memb I d w ks).Vec) : toM (v - v') = toM v - toM v' := rfl
theorem toM_zero : toM (0 : (liftInst memb I d w ks).Vec) = 0 := rfl
theorem toM_smul (c : ZMod I.base.p) (v : (liftInst memb I d w ks).Vec) :
    toM (c • v) = c • toM v := rfl

/-- A matrix as a vector of `Z_B`. -/
def ofM (T : Matrix (Fin d.1.s) (Fin (I.a - d.1.s)) (ZMod I.base.p)) :
    (liftInst memb I d w ks).Vec :=
  fun c => T ((eV memb I d w ks).symm c).1 ((eV memb I d w ks).symm c).2

theorem toM_ofM (T : Matrix (Fin d.1.s) (Fin (I.a - d.1.s)) (ZMod I.base.p)) :
    toM (ofM (memb := memb) (w := w) (ks := ks) T) = T := by
  ext i j
  simp [toM, ofM]

variable {hQ : IsGroupTable I.base.Q}

/-- **The action of `q ∈ Q` on `Hom(V, U)`**: `T ↦ ρ₀(q) T ρ₁(q)⁻¹`. -/
theorem toM_LQ (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin ((liftInst memb I d w ks).d k)) (Fin ((liftInst memb I d w ks).d k))
        (ZMod I.base.p)))
    (q : TableGroup I.base.Q) (v : (liftInst memb I d w ks).Vec)
    {A : Matrix (Fin d.1.s) (Fin d.1.s) (ZMod I.base.p)}
    {B : Matrix (Fin (I.a - d.1.s)) (Fin (I.a - d.1.s)) (ZMod I.base.p)} (hA : ρ 0 q = A)
    (hB : ρ 1 q = B) :
    toM ((liftInst memb I d w ks).LQ hQ ρ q *ᵥ v) = A * toM v * B⁻¹ := by
  subst hA hB
  ext i j
  exact shapeMat_homIdx_mulVec _ _ (fun k => ρ k q) v i j

/-- **The action of `g ∈ Γ` on `Hom(V, U)`**: `T ↦ α₀(g) T α₁(g)⁻¹`. -/
theorem toM_LΓ (α : (k : ℕ) → (liftInst memb I d w ks).base.Γ →*
      Matrix (Fin ((liftInst memb I d w ks).d k)) (Fin ((liftInst memb I d w ks).d k))
        (ZMod I.base.p))
    (g : (liftInst memb I d w ks).base.Γ) (v : (liftInst memb I d w ks).Vec)
    {A : Matrix (Fin d.1.s) (Fin d.1.s) (ZMod I.base.p)}
    {B : Matrix (Fin (I.a - d.1.s)) (Fin (I.a - d.1.s)) (ZMod I.base.p)} (hA : α 0 g = A)
    (hB : α 1 g = B) :
    toM ((liftInst memb I d w ks).LΓ α g *ᵥ v) = A * toM v * B⁻¹ := by
  subst hA hB
  ext i j
  exact shapeMat_homIdx_mulVec _ _ (fun k => α k g) v i j

end Coords

/-! ### 1-cocycles and 1-coboundaries of matrix-valued functions -/

section Model

variable {G : Type*} [Group G] {K : Type*} [Field K] {s t : ℕ}

/-- The 1-cocycles `A(q) F(r) B(q) - F(qr) + F(q) = 0` (with `B(q)` standing for the inverse of
the action on `V`), as a submodule. -/
def z1Sub (A : G → Matrix (Fin s) (Fin s) K) (B : G → Matrix (Fin t) (Fin t) K) :
    Submodule K (G → Matrix (Fin s) (Fin t) K) where
  carrier := {F | ∀ q r, A q * F r * B q - F (q * r) + F q = 0}
  add_mem' {F F'} hF hF' q r := by
    have h1 := hF q r
    have h2 := hF' q r
    simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul]
    rw [← add_zero (0 : Matrix (Fin s) (Fin t) K)]
    nth_rewrite 1 [← h1]; rw [← h2]; abel
  zero_mem' q r := by simp
  smul_mem' c F hF q r := by
    have h := hF q r
    simp only [Pi.smul_apply, Matrix.mul_smul, Matrix.smul_mul]
    rw [← smul_sub, ← smul_add, h, smul_zero]

theorem mem_z1Sub {A : G → Matrix (Fin s) (Fin s) K} {B : G → Matrix (Fin t) (Fin t) K}
    {F : G → Matrix (Fin s) (Fin t) K} :
    F ∈ z1Sub A B ↔ ∀ q r, A q * F r * B q - F (q * r) + F q = 0 := Iff.rfl

/-- The 1-coboundaries `F(q) = A(q) T B(q) - T`, as a submodule. -/
def b1Sub (A : G → Matrix (Fin s) (Fin s) K) (B : G → Matrix (Fin t) (Fin t) K) :
    Submodule K (G → Matrix (Fin s) (Fin t) K) where
  carrier := {F | ∃ T : Matrix (Fin s) (Fin t) K, ∀ q, F q = A q * T * B q - T}
  add_mem' {F F'} := by
    rintro ⟨T, hT⟩ ⟨T', hT'⟩
    refine ⟨T + T', fun q => ?_⟩
    simp only [Pi.add_apply, hT, hT', Matrix.mul_add, Matrix.add_mul]
    abel
  zero_mem' := ⟨0, fun q => by simp⟩
  smul_mem' c F := by
    rintro ⟨T, hT⟩
    refine ⟨c • T, fun q => ?_⟩
    simp only [Pi.smul_apply, hT, Matrix.mul_smul, Matrix.smul_mul, smul_sub]

omit [Group G] in
theorem mem_b1Sub {A : G → Matrix (Fin s) (Fin s) K} {B : G → Matrix (Fin t) (Fin t) K}
    {F : G → Matrix (Fin s) (Fin t) K} :
    F ∈ b1Sub A B ↔ ∃ T : Matrix (Fin s) (Fin t) K, ∀ q, F q = A q * T * B q - T :=
  Iff.rfl

/-- Coboundaries are cocycles, for representations `A` and `q ↦ B(q)⁻¹`. -/
theorem b1Sub_le_z1Sub (A : G →* Matrix (Fin s) (Fin s) K) (B : G →* Matrix (Fin t) (Fin t) K) :
    b1Sub A (fun q => B q⁻¹) ≤ z1Sub A (fun q => B q⁻¹) := by
  rintro F ⟨T, hT⟩ q r
  simp only [hT, map_mul, _root_.mul_inv_rev, Matrix.mul_sub, Matrix.sub_mul]
  simp only [Matrix.mul_assoc]
  abel

end Model

/-! ### Cochains -/

section Cochains

variable {memb : PermGrp × List ℕ → Option SLP} {I : ModuleCompatInst} {d : SocleOut × SocleOut}
  {w : TripleL} {ks : List TripleL} {hQ : IsGroupTable I.base.Q}

theorem ofM_toM (v : (liftInst memb I d w ks).Vec) : ofM (toM v) = v := by
  funext c
  simp [toM, ofM]

/-- A 1-cochain of the instance as a function `Q → Mat_{s × (a - s)}`. -/
def toQ (f : (liftInst memb I d w ks).Cochain hQ) (q : TableGroup I.base.Q) :
    Matrix (Fin d.1.s) (Fin (I.a - d.1.s)) (ZMod I.base.p) :=
  toM (f ![q])

/-- The 1-cochains of the instance are the functions `Q → Mat_{s × (a - s)}`. -/
def qEquiv : (liftInst memb I d w ks).Cochain hQ ≃ₗ[ZMod I.base.p]
    (TableGroup I.base.Q → Matrix (Fin d.1.s) (Fin (I.a - d.1.s)) (ZMod I.base.p)) where
  toFun := toQ
  invFun F g := ofM (F (g 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    funext g
    simp only [toQ, ofM_toM]
    exact congrArg f (fin_one_eta g).symm
  right_inv F := by
    funext q
    exact toM_ofM _

theorem qEquiv_apply (f : (liftInst memb I d w ks).Cochain hQ) : qEquiv f = toQ f := rfl

theorem toQ_injective : Function.Injective (toQ (memb := memb) (I := I) (d := d) (w := w)
    (ks := ks) (hQ := hQ)) :=
  qEquiv.injective

variable (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin ((liftInst memb I d w ks).d k)) (Fin ((liftInst memb I d w ks).d k))
        (ZMod I.base.p)))

/-- The coboundary of a 1-cochain. -/
theorem toM_δ_one (f : (liftInst memb I d w ks).Cochain hQ) (q r : TableGroup I.base.Q)
    {A : Matrix (Fin d.1.s) (Fin d.1.s) (ZMod I.base.p)}
    {B : Matrix (Fin (I.a - d.1.s)) (Fin (I.a - d.1.s)) (ZMod I.base.p)} (hA : ρ 0 q = A)
    (hB : ρ 1 q = B) :
    letI := hQ.group
    toM ((liftInst memb I d w ks).δ hQ ρ f ![q, r]) =
      A * toQ f r * B⁻¹ - toQ f (q * r) + toQ f q := by
  let _ := hQ.group
  have h := cobdry_one_apply
    (fun q => (Matrix.toLin' ((liftInst memb I d w ks).LQ hQ ρ q)).toAddMonoidHom)
    f ![q, r]
  show toM (cobdry _ f ![q, r]) = _
  rw [h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LinearMap.toAddMonoidHom_coe,
    Matrix.toLin'_apply]
  rw [toM_add, toM_sub, toM_LQ ρ q _ hA hB]
  rfl

/-- The coboundary of a 0-cochain `T`: `q ↦ q · T - T`. -/
theorem toM_δ_zero (u : (Fin 0 → TableGroup I.base.Q) → (liftInst memb I d w ks).Vec)
    (q : TableGroup I.base.Q)
    {A : Matrix (Fin d.1.s) (Fin d.1.s) (ZMod I.base.p)}
    {B : Matrix (Fin (I.a - d.1.s)) (Fin (I.a - d.1.s)) (ZMod I.base.p)} (hA : ρ 0 q = A)
    (hB : ρ 1 q = B) :
    letI := hQ.group
    toM ((liftInst memb I d w ks).δ hQ ρ u ![q]) = A * toM (u ![]) * B⁻¹ - toM (u ![]) := by
  let _ := hQ.group
  have h := cobdry_zero_apply
    (fun q => (Matrix.toLin' ((liftInst memb I d w ks).LQ hQ ρ q)).toAddMonoidHom)
    u ![q]
  show toM (cobdry _ u ![q]) = _
  rw [h]
  simp only [Matrix.cons_val_zero, LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply]
  rw [toM_sub, toM_LQ ρ q _ hA hB]

/-- `P_B = 0`. -/
theorem PBsp_eq_bot : (liftInst memb I d w ks).PBsp = ⊥ := by
  show spanVecs _ _ [] = ⊥
  simp [spanVecs]

/-- `N_B = Z_B`. -/
theorem NBsp_eq_top [Fact I.base.p.Prime] : (liftInst memb I d w ks).NBsp = ⊤ := by
  have key : ∀ n, n = d.1.s * (I.a - d.1.s) →
      spanVecs (decFp I.base.p) n (units (d.1.s * (I.a - d.1.s))) = ⊤ := by
    rintro n rfl
    exact spanVecs_units _
  exact key _ liftInst_D

variable {A : TableGroup I.base.Q → Matrix (Fin d.1.s) (Fin d.1.s) (ZMod I.base.p)}
  {B : TableGroup I.base.Q → Matrix (Fin (I.a - d.1.s)) (Fin (I.a - d.1.s)) (ZMod I.base.p)}

/-- **The cocycles of the instance** are the 1-cocycles for `q · T = ρ₀(q) T ρ₁(q)⁻¹`. -/
theorem isCocycle_iff [Fact I.base.p.Prime] (hA : ∀ q, ρ 0 q = A q) (hB : ∀ q, ρ 1 q = B q)
    (f : (liftInst memb I d w ks).Cochain hQ) :
    letI := hQ.group
    (liftInst memb I d w ks).IsCocycle hQ ρ f ↔ toQ f ∈ z1Sub A (fun q => (B q)⁻¹) := by
  let _ := hQ.group
  rw [CohomTransInst.IsCocycle, NBsp_eq_top, PBsp_eq_bot]
  simp only [Submodule.mem_top, implies_true, true_and, Submodule.mem_bot]
  constructor
  · intro h q r
    rw [← toM_δ_one ρ f q r (hA q) (hB q), h ![q, r]]
    rfl
  · intro h g
    rw [fin_two_eta g]
    apply toM_injective
    rw [toM_δ_one ρ f _ _ (hA _) (hB _), h]
    rfl

/-- **The zero subspace of the instance** is the space of 1-coboundaries. -/
theorem mem_trivial_iff [Fact I.base.p.Prime] (hA : ∀ q, ρ 0 q = A q) (hB : ∀ q, ρ 1 q = B q)
    (f : (liftInst memb I d w ks).Cochain hQ) :
    f ∈ (liftInst memb I d w ks).Trivial hQ ρ ↔ toQ f ∈ b1Sub A (fun q => (B q)⁻¹) := by
  let _ := hQ.group
  constructor
  · intro hf
    have hle : (liftInst memb I d w ks).Trivial hQ ρ ≤
        (b1Sub A (fun q => (B q)⁻¹)).comap (qEquiv (hQ := hQ)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro f (⟨i, e, u, -, hu⟩ | hf0)
      · have e' : i + 1 = 1 := e
        obtain rfl : i = 0 := by omega
        refine ⟨toM (u ![]), fun q => ?_⟩
        show toM (f ![q]) = _
        rw [← toM_δ_zero ρ u q (hA q) (hB q), hu ![q]]
        rfl
      · have h0 : f = 0 := by
          funext q
          have := hf0 q
          rw [PBsp_eq_bot, Submodule.mem_bot] at this
          exact this
        subst h0
        exact (b1Sub _ _).zero_mem
    exact hle hf
  · rintro ⟨T, hT⟩
    refine Submodule.subset_span (Or.inl ⟨0, rfl, fun _ => ofM T,
      fun _ => by rw [NBsp_eq_top]; trivial, fun g => ?_⟩)
    rw [fin_one_eta g]
    apply toM_injective
    have e : (fun t => (![g 0] : Fin 1 → TableGroup I.base.Q) (Fin.cast rfl t)) = ![g 0] := rfl
    rw [e, toM_δ_zero ρ _ (g 0) (hA _) (hB _), toM_ofM]
    exact hT (g 0)

/-- **The denominator of the instance** is the zero subspace (`P = 0`). -/
theorem Psp_eq_trivial :
    (liftInst memb I d w ks).Psp hQ ρ = (liftInst memb I d w ks).Trivial hQ ρ := by
  have h : {f | ∃ g ∈ (liftInst memb I d w ks).P,
      (liftInst memb I d w ks).decCochain hQ g = f} = ∅ := by
    ext f
    simp
  rw [CohomTransInst.Psp, h, Submodule.span_empty, bot_sup_eq]

/-- **The action of `Γ`** on 1-cochains: `(g f)(q) = α₀(g) f(β_g⁻¹ q) α₁(g)⁻¹`. -/
theorem toQ_act (α : (k : ℕ) → (liftInst memb I d w ks).base.Γ →*
      Matrix (Fin ((liftInst memb I d w ks).d k)) (Fin ((liftInst memb I d w ks).d k))
        (ZMod I.base.p))
    (β : (liftInst memb I d w ks).base.Γ →* TableAut hQ) (g : (liftInst memb I d w ks).base.Γ)
    (f : (liftInst memb I d w ks).Cochain hQ) (q : TableGroup I.base.Q)
    {A' : Matrix (Fin d.1.s) (Fin d.1.s) (ZMod I.base.p)}
    {B' : Matrix (Fin (I.a - d.1.s)) (Fin (I.a - d.1.s)) (ZMod I.base.p)} (hA : α 0 g = A')
    (hB : α 1 g = B') :
    toQ ((liftInst memb I d w ks).act hQ α β g f) q = A' * toQ f ((β g)⁻¹ q) * B'⁻¹ := by
  have e : (fun t => (β g)⁻¹ ((![q] : Fin 1 → TableGroup I.base.Q) t)) = ![(β g)⁻¹ q] := by
    funext t; fin_cases t; rfl
  show toM ((liftInst memb I d w ks).LΓ α g *ᵥ f (fun t => (β g)⁻¹ ((![q] : Fin 1 → _) t))) = _
  rw [e, toM_LΓ α g _ hA hB]
  rfl

/-- **Listed cochains**: the value at `q` is the vector listed at `q`, read as a matrix. -/
theorem toQ_decCochain (l : List FVec) (q : TableGroup I.base.Q) (i : Fin d.1.s)
    (j : Fin (I.a - d.1.s)) :
    toQ ((liftInst memb I d w ks).decCochain hQ l) q i j =
      decFp I.base.p ((l.getD q.1 []).getD (eV memb I d w ks (i, j)) []) := by
  simp [toQ, toM, CohomTransInst.decCochain, decVec, cochainIndex]

end Cochains

end GroupIso.GroupIsoSec.ModAlg5
