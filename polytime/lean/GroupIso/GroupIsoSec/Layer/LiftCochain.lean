import GroupIso.GroupIsoSec.Layer.LiftCoh

/-!
# The lifting step: the cochains of the instance of `group:h2-transport`

`group:problem-and-main-results` (the cochain conventions of `group:cohomology-problem`), `group:extension` and
`group:main`. The instance `cohInst` of `group:h2-transport` has `j = 2`, the single argument space
`V_0 = A = F_p^a`, `P_B = 0` and `N_B = A`. Its cochains `(Fin 2 → Q) → F_p^D` are the functions
`Q → Q → F_p^a` (`qqEquiv`; `D = a` only propositionally, `cohInst_D_eq`, so the coordinates are
reindexed by `eD`), and in these coordinates:

* the coboundaries of degrees one and two are the usual ones (`toQQ_δ`, `toQQ_δ_one`);
* the cocycles of the instance are the 2-cocycles `IsZ2` of `θ = ρ_0` (`isCocycle_iff`);
* the zero subspace `Trivial` is the space of 2-coboundaries `IsB2` (`mem_trivial_iff`), and it is
  the denominator `P` of the instance (`Psp_eq_trivial`).

## Main definitions

* `IsZ2 θ f`, `IsB2 θ f`: 2-cocycles and 2-coboundaries of `Q → Q → R^a` for matrices `θ(q)`;
  `z2Sub`, `b2Sub` the submodules.
* `toQQ`, `ofQQ`, `qqEquiv`: the 2-cochains of the instance as functions `Q → Q → F_p^a`.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Matrix

theorem spanVecs_kernel_zero {p : ℕ} [Fact p.Prime] {D a : ℕ} (hD : D = a) :
    spanVecs (decFp p) D (FpLA.kernel p 0 a []) = ⊤ := by
  subst hD
  rw [FpLA.kernel_span]
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
  funext i
  exact i.elim0

/-! ### The coboundary in degrees one and two -/

section Cobdry

variable {G V : Type*} [Group G] [AddCommGroup V] (L : G → V →+ V)

theorem cobdry_two_apply (f : (Fin 2 → G) → V) (g : Fin 3 → G) :
    cobdry L f g = L (g 0) (f ![g 1, g 2]) - f ![g 0 * g 1, g 2] + f ![g 0, g 1 * g 2] -
      f ![g 0, g 1] := by
  have e1 : (fun i : Fin 2 => g i.succ) = ![g 1, g 2] := by
    funext i; fin_cases i <;> rfl
  have e2 : Fin.contractNth (Fin.castSucc (0 : Fin 2)) (· * ·) g = ![g 0 * g 1, g 2] := by
    funext i; fin_cases i <;> rfl
  have e3 : Fin.contractNth (Fin.castSucc (1 : Fin 2)) (· * ·) g = ![g 0, g 1 * g 2] := by
    funext i; fin_cases i <;> rfl
  have e4 : (fun i : Fin 2 => g i.castSucc) = ![g 0, g 1] := by
    funext i; fin_cases i <;> rfl
  simp only [cobdry, Fin.sum_univ_two, e1, e2, e3, e4]
  simp
  abel

theorem cobdry_one_apply (u : (Fin 1 → G) → V) (g : Fin 2 → G) :
    cobdry L u g = L (g 0) (u ![g 1]) - u ![g 0 * g 1] + u ![g 0] := by
  have e1 : (fun i : Fin 1 => g i.succ) = ![g 1] := by
    funext i; fin_cases i; rfl
  have e2 : Fin.contractNth (Fin.castSucc (0 : Fin 1)) (· * ·) g = ![g 0 * g 1] := by
    funext i; fin_cases i; rfl
  have e4 : (fun i : Fin 1 => g i.castSucc) = ![g 0] := by
    funext i; fin_cases i; rfl
  simp only [cobdry, Fin.sum_univ_one, e1, e2, e4]
  simp
  abel

end Cobdry

theorem blockSum_apply_castAdd {K : Type*} [CommRing K] {a b : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (B : Matrix (Fin b) (Fin b) K) (i j : Fin a) :
    blockSum A B (Fin.castAdd b i) (Fin.castAdd b j) = A i j := by
  simp [blockSum, finSumFinEquiv_symm_apply_castAdd]

theorem kron_one_apply {K : Type*} [CommRing K] {a : ℕ} (A : Matrix (Fin a) (Fin a) K)
    (i j : Fin (a * 1)) :
    kron A (1 : Matrix (Fin 1) (Fin 1) K) i j =
      A (finCongr (Nat.mul_one a) i) (finCongr (Nat.mul_one a) j) := by
  simp only [kron, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    finProdFinEquiv_symm_apply]
  rw [Subsingleton.elim i.modNat j.modNat, Matrix.one_apply_eq, mul_one]
  congr 1 <;> ext <;> simp

theorem shapeMat_single {K : Type*} [CommRing K] (p : ℕ) (d : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K)
    (h : shapeDim d [[⟨0, false, 0⟩]] = d 0) (i j : Fin (shapeDim d [[⟨0, false, 0⟩]])) :
    shapeMat p d M [[⟨0, false, 0⟩]] i j = M 0 (finCongr h i) (finCongr h j) := by
  obtain ⟨i', rfl⟩ : ∃ i' : Fin (d 0 * 1), i = Fin.castAdd 0 i' := ⟨⟨i, by omega⟩, rfl⟩
  obtain ⟨j', rfl⟩ : ∃ j' : Fin (d 0 * 1), j = Fin.castAdd 0 j' := ⟨⟨j, by omega⟩, rfl⟩
  show blockSum (kron (factorMat p d M ⟨0, false, 0⟩) 1) 1 (Fin.castAdd 0 i')
    (Fin.castAdd 0 j') = _
  rw [blockSum_apply_castAdd, kron_one_apply]
  simp only [factorMat, pow_zero, pow_one, Bool.false_eq_true, ite_false, Matrix.map_apply]
  rfl

/-! ### Cocycles and coboundaries of degree two -/

section Model

variable {G : Type*} [Group G] {R : Type*} [CommRing R] {a : ℕ}

/-- The 2-cocycle condition `θ(q) f(r, s) - f(qr, s) + f(q, rs) - f(q, r) = 0`. -/
def IsZ2 (θm : G → Matrix (Fin a) (Fin a) R) (f : G → G → Fin a → R) : Prop :=
  ∀ q r s, θm q *ᵥ f r s - f (q * r) s + f q (r * s) - f q r = 0

/-- The 2-coboundaries `f(q, r) = θ(q) u(r) - u(qr) + u(q)`. -/
def IsB2 (θm : G → Matrix (Fin a) (Fin a) R) (f : G → G → Fin a → R) : Prop :=
  ∃ u : G → Fin a → R, ∀ q r, f q r = θm q *ᵥ u r - u (q * r) + u q

/-- The 2-cocycles, as a submodule. -/
def z2Sub (θm : G → Matrix (Fin a) (Fin a) R) : Submodule R (G → G → Fin a → R) where
  carrier := {f | IsZ2 θm f}
  add_mem' {f g} hf hg q r s := by
    have h1 := hf q r s
    have h2 := hg q r s
    simp only [Pi.add_apply, Matrix.mulVec_add]
    rw [← add_zero (0 : Fin a → R)]
    nth_rewrite 1 [← h1]; rw [← h2]; abel
  zero_mem' q r s := by simp
  smul_mem' c f hf q r s := by
    have h1 := hf q r s
    simp only [Pi.smul_apply, Matrix.mulVec_smul]
    rw [← smul_sub, ← smul_add, ← smul_sub, h1, smul_zero]

/-- The 2-coboundaries, as a submodule. -/
def b2Sub (θm : G → Matrix (Fin a) (Fin a) R) : Submodule R (G → G → Fin a → R) where
  carrier := {f | IsB2 θm f}
  add_mem' {f g} := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, fun q r => ?_⟩
    simp only [Pi.add_apply, hu, hv, Matrix.mulVec_add]
    abel
  zero_mem' := ⟨0, fun q r => by simp⟩
  smul_mem' c f := by
    rintro ⟨u, hu⟩
    refine ⟨c • u, fun q r => ?_⟩
    simp only [Pi.smul_apply, hu, Matrix.mulVec_smul]
    rw [smul_add, smul_sub]

theorem mem_z2Sub {θm : G → Matrix (Fin a) (Fin a) R} {f : G → G → Fin a → R} :
    f ∈ z2Sub θm ↔ IsZ2 θm f := Iff.rfl

theorem mem_b2Sub {θm : G → Matrix (Fin a) (Fin a) R} {f : G → G → Fin a → R} :
    f ∈ b2Sub θm ↔ IsB2 θm f := Iff.rfl

/-- Coboundaries are cocycles. -/
theorem b2Sub_le_z2Sub (θm : G →* Matrix (Fin a) (Fin a) R) : b2Sub θm ≤ z2Sub θm := by
  rintro f ⟨u, hu⟩ q r s
  simp only [hu, map_mul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, mul_assoc]
  abel

/-- A compatible pair `(A, h⁻¹)` (`A θ(h q) = θ(q) A`) preserves the cocycles. -/
theorem isZ2_act {θm : G → Matrix (Fin a) (Fin a) R} {A : Matrix (Fin a) (Fin a) R}
    {h : G ≃* G} (hc : ∀ q, A * θm (h q) = θm q * A) {f : G → G → Fin a → R}
    (hf : IsZ2 θm f) : IsZ2 θm (fun q r => A *ᵥ f (h q) (h r)) := by
  intro q r s
  have h1 := hf (h q) (h r) (h s)
  have e : θm q *ᵥ (A *ᵥ f (h r) (h s)) = A *ᵥ (θm (h q) *ᵥ f (h r) (h s)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hc]
  simp only [map_mul, e]
  rw [← Matrix.mulVec_sub, ← Matrix.mulVec_add, ← Matrix.mulVec_sub, h1, Matrix.mulVec_zero]

/-- A compatible pair preserves the coboundaries. -/
theorem isB2_act {θm : G → Matrix (Fin a) (Fin a) R} {A : Matrix (Fin a) (Fin a) R}
    {h : G ≃* G} (hc : ∀ q, A * θm (h q) = θm q * A) {f : G → G → Fin a → R}
    (hf : IsB2 θm f) : IsB2 θm (fun q r => A *ᵥ f (h q) (h r)) := by
  obtain ⟨u, hu⟩ := hf
  refine ⟨fun q => A *ᵥ u (h q), fun q r => ?_⟩
  simp only [hu, map_mul, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hc]

end Model

/-! ### The cochains of the instance of `group:h2-transport` -/

section Inst

variable {T S : CayleyTable} {ψL : List ℕ} {k₀ : FMat × List ℕ} {Kgens : List (FMat × List ℕ)}


theorem cohInst_D_eq : (cohInst T S ψL k₀ Kgens).D = (basisL T).length := by
  simp [cohInst, CohomTransInst.equivTuple, CohomTransInst.D, shapeDim, compDim,
    CohomTransInst.d]

theorem cohInst_D_eq_d : (cohInst T S ψL k₀ Kgens).D = (cohInst T S ψL k₀ Kgens).d 0 :=
  cohInst_D_eq

/-- The coordinates of `Z_B = A` of the instance, indexed by `Fin a` (`D = a`). -/
def eD : Fin (cohInst T S ψL k₀ Kgens).D ≃ Fin ((cohInst T S ψL k₀ Kgens).d 0) := finCongr cohInst_D_eq_d

@[simp] theorem eD_val (i : Fin (cohInst T S ψL k₀ Kgens).D) : ((eD i : Fin _) : ℕ) = i := rfl

@[simp] theorem eD_symm_val (i : Fin ((cohInst T S ψL k₀ Kgens).d 0)) :
    (((eD (S := S) (ψL := ψL) (k₀ := k₀) (Kgens := Kgens)).symm i : Fin _) : ℕ) = i := rfl

variable {hQ : IsGroupTable (cohInst T S ψL k₀ Kgens).base.Q}

/-- A 2-cochain of the instance, as a function `Q → Q → F_p^a`. -/
def toQQ (f : (cohInst T S ψL k₀ Kgens).Cochain hQ) :
    TableGroup (cohInst T S ψL k₀ Kgens).base.Q → TableGroup (cohInst T S ψL k₀ Kgens).base.Q → Fin ((cohInst T S ψL k₀ Kgens).d 0) → ZMod (cohInst T S ψL k₀ Kgens).base.p :=
  fun q r i => f ![q, r] (eD.symm i)

/-- A function `Q → Q → F_p^a`, as a 2-cochain of the instance. -/
def ofQQ (F : TableGroup (cohInst T S ψL k₀ Kgens).base.Q → TableGroup (cohInst T S ψL k₀ Kgens).base.Q → Fin ((cohInst T S ψL k₀ Kgens).d 0) →
    ZMod (cohInst T S ψL k₀ Kgens).base.p) : (cohInst T S ψL k₀ Kgens).Cochain hQ :=
  fun (q : Fin 2 → TableGroup (cohInst T S ψL k₀ Kgens).base.Q) i => F (q 0) (q 1) (eD i)

theorem fin_two_eta {α : Type*} (q : Fin 2 → α) : q = ![q 0, q 1] := by
  funext i; fin_cases i <;> rfl

theorem fin_three_eta {α : Type*} (q : Fin 3 → α) : q = ![q 0, q 1, q 2] := by
  funext i; fin_cases i <;> rfl

/-- The 2-cochains of the instance are the functions `Q → Q → F_p^a`. -/
def qqEquiv : (cohInst T S ψL k₀ Kgens).Cochain hQ ≃ₗ[ZMod (cohInst T S ψL k₀ Kgens).base.p]
    (TableGroup (cohInst T S ψL k₀ Kgens).base.Q → TableGroup (cohInst T S ψL k₀ Kgens).base.Q → Fin ((cohInst T S ψL k₀ Kgens).d 0) →
      ZMod (cohInst T S ψL k₀ Kgens).base.p) where
  toFun := toQQ
  invFun := ofQQ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    funext q i
    simp only [toQQ, ofQQ, Equiv.symm_apply_apply]
    exact congrArg (fun q' => f q' i) (fin_two_eta (q : Fin 2 → TableGroup (cohInst T S ψL k₀ Kgens).base.Q)).symm
  right_inv F := by
    funext q r i
    simp [toQQ, ofQQ]

theorem qqEquiv_apply (f : (cohInst T S ψL k₀ Kgens).Cochain hQ) : qqEquiv f = toQQ f := rfl

theorem toQQ_injective : Function.Injective (toQQ (hQ := hQ)) := qqEquiv.injective

theorem LQ_eq_submatrix (ρ : (k : ℕ) → (letI := hQ.group; TableGroup (cohInst T S ψL k₀ Kgens).base.Q →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d k)) (Fin ((cohInst T S ψL k₀ Kgens).d k)) (ZMod (cohInst T S ψL k₀ Kgens).base.p)))
    (q : TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :
    (cohInst T S ψL k₀ Kgens).LQ hQ ρ q = (ρ 0 q).submatrix eD eD := by
  ext i j
  exact shapeMat_single _ _ _ _ i j

theorem LQ_mulVec (ρ : (k : ℕ) → (letI := hQ.group; TableGroup (cohInst T S ψL k₀ Kgens).base.Q →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d k)) (Fin ((cohInst T S ψL k₀ Kgens).d k))
        (ZMod (cohInst T S ψL k₀ Kgens).base.p)))
    (q : TableGroup (cohInst T S ψL k₀ Kgens).base.Q) (v : (cohInst T S ψL k₀ Kgens).Vec) :
    (fun i => ((cohInst T S ψL k₀ Kgens).LQ hQ ρ q *ᵥ v) (eD.symm i)) =
      ρ 0 q *ᵥ fun j => v (eD.symm j) := by
  rw [LQ_eq_submatrix, Matrix.submatrix_mulVec_equiv]
  funext i
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rfl

theorem LΓ_mulVec (α : (k : ℕ) → (cohInst T S ψL k₀ Kgens).base.Γ →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d k)) (Fin ((cohInst T S ψL k₀ Kgens).d k))
        (ZMod (cohInst T S ψL k₀ Kgens).base.p))
    (g : (cohInst T S ψL k₀ Kgens).base.Γ) (v : (cohInst T S ψL k₀ Kgens).Vec) :
    (fun i => ((cohInst T S ψL k₀ Kgens).LΓ α g *ᵥ v) (eD.symm i)) =
      α 0 g *ᵥ fun j => v (eD.symm j) := by
  have hM : (cohInst T S ψL k₀ Kgens).LΓ α g = (α 0 g).submatrix eD eD := by
    ext i j
    exact shapeMat_single _ _ _ _ i j
  rw [hM, Matrix.submatrix_mulVec_equiv]
  funext i
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rfl

variable (ρ : (k : ℕ) → (letI := hQ.group; TableGroup (cohInst T S ψL k₀ Kgens).base.Q →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d k)) (Fin ((cohInst T S ψL k₀ Kgens).d k))
        (ZMod (cohInst T S ψL k₀ Kgens).base.p)))

/-- The coboundary of a 2-cochain of the instance. -/
theorem toQQ_δ (f : (cohInst T S ψL k₀ Kgens).Cochain hQ)
    (q r s : TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :
    letI := hQ.group
    (fun i => (cohInst T S ψL k₀ Kgens).δ hQ ρ f ![q, r, s] (eD.symm i)) =
      ρ 0 q *ᵥ toQQ f r s - toQQ f (q * r) s + toQQ f q (r * s) - toQQ f q r := by
  let _ := hQ.group
  have h := cobdry_two_apply (fun q => (Matrix.toLin' ((cohInst T S ψL k₀ Kgens).LQ hQ ρ q)).toAddMonoidHom) f ![q, r, s]
  have hL := LQ_mulVec ρ q (f ![r, s])
  funext i
  refine (congrFun h (eD.symm i)).trans ?_
  have hLi := congrFun hL i
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.sub_apply, Pi.add_apply, LinearMap.toAddMonoidHom_coe,
    Matrix.toLin'_apply] at hLi ⊢
  rw [hLi]
  rfl

/-- The coboundary of a 1-cochain of the instance. -/
theorem toQQ_δ_one (u : (Fin 1 → TableGroup (cohInst T S ψL k₀ Kgens).base.Q) →
      (cohInst T S ψL k₀ Kgens).Vec)
    (q r : TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :
    letI := hQ.group
    (fun i => (cohInst T S ψL k₀ Kgens).δ hQ ρ u ![q, r] (eD.symm i)) =
      ρ 0 q *ᵥ (fun j => u ![r] (eD.symm j)) - (fun j => u ![q * r] (eD.symm j)) +
        fun j => u ![q] (eD.symm j) := by
  let _ := hQ.group
  have h := cobdry_one_apply (fun q => (Matrix.toLin' ((cohInst T S ψL k₀ Kgens).LQ hQ ρ q)).toAddMonoidHom) u ![q, r]
  have hL := LQ_mulVec ρ q (u ![r])
  funext i
  refine (congrFun h (eD.symm i)).trans ?_
  have hLi := congrFun hL i
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.sub_apply, Pi.add_apply,
    LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply] at hLi ⊢
  rw [hLi]

/-- `N_B = A`. -/
theorem NBsp_eq_top (hp : (cohInst T S ψL k₀ Kgens).base.p.Prime) :
    (cohInst T S ψL k₀ Kgens).NBsp = ⊤ := by
  have := Fact.mk hp
  exact spanVecs_kernel_zero cohInst_D_eq

/-- `P_B = 0`. -/
theorem PBsp_eq_bot : (cohInst T S ψL k₀ Kgens).PBsp = ⊥ := by
  show spanVecs _ _ [] = ⊥
  simp [spanVecs]

theorem vec_eq_zero_iff (v : (cohInst T S ψL k₀ Kgens).Vec) :
    v = 0 ↔ (fun i => v (eD.symm i)) = 0 := by
  constructor
  · rintro rfl; rfl
  · intro h
    funext i
    have := congrFun h (eD i)
    simpa using this

/-- **The cocycles of the instance** are the 2-cocycles of `θ = ρ_0`. -/
theorem isCocycle_iff (hp : (cohInst T S ψL k₀ Kgens).base.p.Prime)
    (f : (cohInst T S ψL k₀ Kgens).Cochain hQ) :
    letI := hQ.group
    (cohInst T S ψL k₀ Kgens).IsCocycle hQ ρ f ↔ IsZ2 (fun q => ρ 0 q) (toQQ f) := by
  let _ := hQ.group
  rw [CohomTransInst.IsCocycle, NBsp_eq_top hp, PBsp_eq_bot]
  simp only [Submodule.mem_top, implies_true, true_and, Submodule.mem_bot]
  constructor
  · intro h q r s
    rw [← toQQ_δ]
    exact (vec_eq_zero_iff _).1 (h ![q, r, s])
  · intro h
    have key : ∀ g : Fin 3 → TableGroup (cohInst T S ψL k₀ Kgens).base.Q,
        (cohInst T S ψL k₀ Kgens).δ hQ ρ f g = 0 := by
      intro g
      rw [fin_three_eta g, vec_eq_zero_iff]
      exact (toQQ_δ ρ f (g 0) (g 1) (g 2)).trans (h _ _ _)
    exact key

/-- **The zero subspace of the instance** is the space of 2-coboundaries of `θ = ρ_0`. -/
theorem mem_trivial_iff (hp : (cohInst T S ψL k₀ Kgens).base.p.Prime)
    (f : (cohInst T S ψL k₀ Kgens).Cochain hQ) :
    letI := hQ.group
    f ∈ (cohInst T S ψL k₀ Kgens).Trivial hQ ρ ↔ IsB2 (fun q => ρ 0 q) (toQQ f) := by
  let _ := hQ.group
  constructor
  · intro hf
    have hle : (cohInst T S ψL k₀ Kgens).Trivial hQ ρ ≤
        (b2Sub (fun q => ρ 0 q)).comap (qqEquiv (hQ := hQ)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro f (⟨i, e, u, -, hu⟩ | hf0)
      · have e' : i + 1 = 2 := e
        obtain rfl : i = 1 := by omega
        refine ⟨fun q j => u ![q] (eD.symm j), fun q r => ?_⟩
        rw [← toQQ_δ_one ρ u q r]
        funext j
        exact congrFun (hu ![q, r]) (eD.symm j)
      · have h0 : f = 0 := by
          funext q
          have := hf0 q
          rw [PBsp_eq_bot, Submodule.mem_bot] at this
          exact this
        subst h0
        exact (b2Sub (fun q => ρ 0 q)).zero_mem
    exact hle hf
  · rintro ⟨u, hu⟩
    refine Submodule.subset_span (Or.inl ⟨1, rfl, fun t j => u (t 0) (eD j),
      fun _ => by rw [NBsp_eq_top hp]; trivial, ?_⟩)
    have key : ∀ g : Fin 2 → TableGroup (cohInst T S ψL k₀ Kgens).base.Q,
        f g = (cohInst T S ψL k₀ Kgens).δ hQ ρ (fun t j => u (t 0) (eD j)) g := by
      intro g
      rw [fin_two_eta g]
      funext j
      obtain ⟨j, rfl⟩ := eD.symm.surjective j
      have h1 := congrFun (toQQ_δ_one ρ (fun t j => u (t 0) (eD j)) (g 0) (g 1)) j
      have h2 := congrFun (hu (g 0) (g 1)) j
      refine h2.trans (Eq.trans ?_ h1.symm)
      simp
    exact key

/-- **The denominator of the instance** is the zero subspace (`P = 0`). -/
theorem Psp_eq_trivial : (cohInst T S ψL k₀ Kgens).Psp hQ ρ =
    (cohInst T S ψL k₀ Kgens).Trivial hQ ρ := by
  have h : {f | ∃ g ∈ (cohInst T S ψL k₀ Kgens).P,
      (cohInst T S ψL k₀ Kgens).decCochain hQ g = f} = ∅ := by
    ext f
    simp [show (cohInst T S ψL k₀ Kgens).P = [] from rfl]
  rw [CohomTransInst.Psp, h, Submodule.span_empty, bot_sup_eq]

/-- **The action of `Γ`** on 2-cochains: `(g f)(q, r) = α_g f(β_g⁻¹ q, β_g⁻¹ r)`. -/
theorem toQQ_act (α : (k : ℕ) → (cohInst T S ψL k₀ Kgens).base.Γ →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d k)) (Fin ((cohInst T S ψL k₀ Kgens).d k))
        (ZMod (cohInst T S ψL k₀ Kgens).base.p))
    (β : (cohInst T S ψL k₀ Kgens).base.Γ →* TableAut hQ) (g : (cohInst T S ψL k₀ Kgens).base.Γ)
    (f : (cohInst T S ψL k₀ Kgens).Cochain hQ) (q r : TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :
    toQQ ((cohInst T S ψL k₀ Kgens).act hQ α β g f) q r =
      α 0 g *ᵥ toQQ f ((β g)⁻¹ q) ((β g)⁻¹ r) := by
  have e : (fun t => (β g)⁻¹ ((![q, r] : Fin 2 → TableGroup (cohInst T S ψL k₀ Kgens).base.Q) t)) =
      ![(β g)⁻¹ q, (β g)⁻¹ r] := by
    funext t; fin_cases t <;> rfl
  have h := LΓ_mulVec α g (f ![(β g)⁻¹ q, (β g)⁻¹ r])
  refine Eq.trans ?_ h
  funext i
  exact congrArg (fun x : Fin 2 → TableGroup (cohInst T S ψL k₀ Kgens).base.Q =>
    ((cohInst T S ψL k₀ Kgens).LΓ α g *ᵥ f x) (eD.symm i)) e

theorem cochainIndex_two (n : ℕ) (q r : Fin n) : cochainIndex n ![q, r] = q.1 * n + r.1 := by
  simp [cochainIndex, List.ofFn_succ]

/-- **Listed cochains**: the value at `(q, r)` is the vector listed at `q n + r`. -/
theorem toQQ_decCochain (l : List FVec) (q r : TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :
    toQQ ((cohInst T S ψL k₀ Kgens).decCochain hQ l) q r =
      decVec (decFp (cohInst T S ψL k₀ Kgens).base.p) ((cohInst T S ψL k₀ Kgens).d 0)
        (l.getD (q.1 * (cohInst T S ψL k₀ Kgens).base.Q.length + r.1) []) := by
  funext i
  have hidx : cochainIndex (cohInst T S ψL k₀ Kgens).base.Q.length
      (![q, r] : Fin (cohInst T S ψL k₀ Kgens).j → TableGroup (cohInst T S ψL k₀ Kgens).base.Q) =
      q.1 * (cohInst T S ψL k₀ Kgens).base.Q.length + r.1 := by
    show (0 * _ + q.1) * _ + r.1 = _
    rw [zero_mul, zero_add]
  exact (congrArg (fun k => decVec (decFp (cohInst T S ψL k₀ Kgens).base.p)
    (cohInst T S ψL k₀ Kgens).D (l.getD k []) (eD.symm i)) hidx).trans rfl

end Inst

/-! ### Index arithmetic -/

theorem idx2_lt {n a q r j : ℕ} (hq : q < n) (hr : r < n) (hj : j < a) :
    (q * n + r) * a + j < n * n * a := by
  have h1 : q * n + r + 1 ≤ n * n := by nlinarith
  calc (q * n + r) * a + j < (q * n + r) * a + a := by omega
    _ = (q * n + r + 1) * a := by ring
    _ ≤ n * n * a := Nat.mul_le_mul_right _ h1

theorem idx3_lt {n a q₁ q₂ q₃ i : ℕ} (h₁ : q₁ < n) (h₂ : q₂ < n) (h₃ : q₃ < n) (hi : i < a) :
    ((q₁ * n + q₂) * n + q₃) * a + i < n * n * n * a := by
  have h1 : (q₁ * n + q₂) * n + q₃ + 1 ≤ n * n * n := by
    have : q₁ * n + q₂ + 1 ≤ n * n := by nlinarith
    nlinarith
  calc ((q₁ * n + q₂) * n + q₃) * a + i < ((q₁ * n + q₂) * n + q₃) * a + a := by omega
    _ = ((q₁ * n + q₂) * n + q₃ + 1) * a := by ring
    _ ≤ n * n * n * a := Nat.mul_le_mul_right _ h1

theorem div_mod_mul_add {a x i : ℕ} (hi : i < a) : (x * a + i) / a = x ∧ (x * a + i) % a = i := by
  have ha : 0 < a := by omega
  constructor
  · rw [mul_comm, Nat.mul_add_div ha, Nat.div_eq_of_lt hi, add_zero]
  · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

theorem decode2 {n a q r j : ℕ} (hr : r < n) (hj : j < a) :
    ((q * n + r) * a + j) / a / n = q ∧ ((q * n + r) * a + j) / a % n = r ∧
      ((q * n + r) * a + j) % a = j := by
  obtain ⟨h1, h2⟩ := div_mod_mul_add (x := q * n + r) hj
  obtain ⟨h3, h4⟩ := div_mod_mul_add (x := q) hr
  rw [h1, h3, h4]
  exact ⟨rfl, rfl, h2⟩

theorem decode3 {n a q₁ q₂ q₃ i : ℕ} (h₂ : q₂ < n) (h₃ : q₃ < n) (hi : i < a) :
    (((q₁ * n + q₂) * n + q₃) * a + i) / a / (n * n) = q₁ ∧
      (((q₁ * n + q₂) * n + q₃) * a + i) / a / n % n = q₂ ∧
      (((q₁ * n + q₂) * n + q₃) * a + i) / a % n = q₃ ∧
      (((q₁ * n + q₂) * n + q₃) * a + i) % a = i := by
  obtain ⟨h1, h2⟩ := div_mod_mul_add (x := (q₁ * n + q₂) * n + q₃) hi
  obtain ⟨h3, h4⟩ := div_mod_mul_add (x := q₁ * n + q₂) h₃
  obtain ⟨h5, h6⟩ := div_mod_mul_add (x := q₁) h₂
  rw [h1, ← Nat.div_div_eq_div_mul, h3, h5, h6, h4]
  exact ⟨rfl, rfl, rfl, h2⟩

theorem encode2 {n a c : ℕ} (hc : c < n * n * a) :
    c / a / n < n ∧ c / a % n < n ∧ c % a < a ∧ (c / a / n * n + c / a % n) * a + c % a = c := by
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hc
    · exact h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hc
    · exact h
  have hca : c / a < n * n := (Nat.div_lt_iff_lt_mul ha).2 hc
  refine ⟨(Nat.div_lt_iff_lt_mul hn).2 hca, Nat.mod_lt _ hn, Nat.mod_lt _ ha, ?_⟩
  rw [Nat.div_add_mod' (c / a) n, Nat.div_add_mod' c a]

theorem encode3 {n a r : ℕ} (hr : r < n * n * n * a) :
    r / a / (n * n) < n ∧ r / a / n % n < n ∧ r / a % n < n ∧ r % a < a ∧
      ((r / a / (n * n) * n + r / a / n % n) * n + r / a % n) * a + r % a = r := by
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at hr
    · exact h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hr
    · exact h
  have hra : r / a < n * n * n := (Nat.div_lt_iff_lt_mul ha).2 hr
  have hra' : r / a / (n * n) < n := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hn hn)).2 (by
    rw [show n * (n * n) = n * n * n by ring]; exact hra)
  refine ⟨hra', Nat.mod_lt _ hn, Nat.mod_lt _ hn, Nat.mod_lt _ ha, ?_⟩
  have e1 : r / a / (n * n) * n + r / a / n % n = r / a / n := by
    rw [← Nat.div_div_eq_div_mul, Nat.div_add_mod' (r / a / n) n]
  rw [e1, Nat.div_add_mod' (r / a) n, Nat.div_add_mod' r a]

/-! ### Sums with indicators -/

section Sums

variable {R : Type*} [CommRing R]

theorem sum_add4_mul {N : ℕ} (f g h k W : Fin N → R) :
    ∑ c, (f c + g c + h c + k c) * W c =
      ∑ c, f c * W c + ∑ c, g c * W c + ∑ c, h c * W c + ∑ c, k c * W c := by
  simp only [add_mul, Finset.sum_add_distrib]

theorem sum_add3_mul {N : ℕ} (f g h W : Fin N → R) :
    ∑ c, (f c + g c + h c) * W c = ∑ c, f c * W c + ∑ c, g c * W c + ∑ c, h c * W c := by
  simp only [add_mul, Finset.sum_add_distrib]

theorem sum_ite_val_eq {N : ℕ} (idx : ℕ) (hidx : idx < N) (k : R) (W : Fin N → R) :
    ∑ c : Fin N, (if (c : ℕ) = idx then k else 0) * W c = k * W ⟨idx, hidx⟩ := by
  rw [Finset.sum_eq_single ⟨idx, hidx⟩]
  · simp
  · intro c _ hc
    rw [ite_eq_right (fun h => hc (Fin.ext h)), zero_mul]
  · simp

theorem sum_blk_eq {M a s : ℕ} (hs : s < M) (g : ℕ → R) (W : Fin (M * a) → R) :
    ∑ c : Fin (M * a), (if (c : ℕ) / a = s then g ((c : ℕ) % a) else 0) * W c =
      ∑ j : Fin a, g j * W ⟨s * a + j, by
        calc s * a + j < s * a + a := by omega
          _ = (s + 1) * a := by ring
          _ ≤ M * a := Nat.mul_le_mul_right _ hs⟩ := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single ⟨s, hs⟩]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : ((finProdFinEquiv (⟨s, hs⟩, j) : Fin (M * a)) : ℕ) = s * a + j := by
      rw [finProdFinEquiv_apply_val]; ring
    have h1 : (s * a + (j : ℕ)) / a = s := by
      rw [mul_comm, Nat.mul_add_div (by have := j.2; omega), Nat.div_eq_of_lt j.2, add_zero]
    have h2 : (s * a + (j : ℕ)) % a = j := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
    rw [hj, h1, ite_eq_left rfl, h2]
    congr 2
    exact Fin.ext hj
  · intro t _ ht
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : ((finProdFinEquiv (t, j) : Fin (M * a)) : ℕ) = t * a + j := by
      rw [finProdFinEquiv_apply_val]; ring
    have h1 : ((t : ℕ) * a + (j : ℕ)) / a = t := by
      rw [mul_comm, Nat.mul_add_div (by have := j.2; omega), Nat.div_eq_of_lt j.2, add_zero]
    rw [hj, h1, ite_eq_right (fun h => ht (Fin.ext h)), zero_mul]
  · simp

end Sums

/-! ### The matrix of `δ : C²(Q, A) → C³(Q, A)` -/

section Z2Mat

variable {p : ℕ} [Fact p.Prime]

theorem natCast_indE (c idx v : ℕ) :
    ((indE c idx v : ℕ) : ZMod p) = if c = idx then (v : ZMod p) else 0 := by
  unfold indE
  by_cases h : c = idx
  · simp [h]
  · simp [h]

theorem natCast_pred_self : ((p - 1 : ℕ) : ZMod p) = -1 := by
  have hp := (Fact.out : p.Prime).one_lt
  rw [Nat.cast_sub hp.le, ZMod.natCast_self, Nat.cast_one, zero_sub]

theorem natCast_thBlk (T : CayleyTable) (a c s q i : ℕ) :
    ((thBlk T a c s q i : ℕ) : ZMod p) = if c / a = s then (thE T q i (c % a) : ZMod p) else 0 := by
  unfold thBlk
  by_cases h : c / a = s
  · simp [h]
  · simp [h]

/-- The blocks of a vector of length `n² a`: the value at `(q, r)` is the block `q n + r`. -/
def blkF {R : Type*} {n a : ℕ} (W : Fin (n * n * a) → R) (q r : Fin n) (j : Fin a) : R :=
  W ⟨(q.1 * n + r.1) * a + j.1, idx2_lt q.2 r.2 j.2⟩

theorem decMat_thetaL (T : CayleyTable) (q : ℕ) (i j : Fin (basisL T).length) :
    decMat (decFp p) (basisL T).length (basisL T).length (thetaL T q) i j = (thE T q i j : ZMod p) := by
  have hrow : (thetaL T q).getD i [] =
      (List.range (basisL T).length).map fun j => [thE T q i j] := by
    rw [thetaL, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp only [decMat, hrow]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  rfl

/-- **The matrix of `δ`** (`z2Mat`): the row `((q₁ n + q₂) n + q₃) a + i` of `z2Mat T` applied to
the coordinates `W` of a 2-cochain `f` (`f(q, r)_j` at `(q n + r) a + j`) is coordinate `i` of
`θ(q₁) f(q₂, q₃) - f(q₁ q₂, q₃) + f(q₁, q₂ q₃) - f(q₁, q₂)`. -/
theorem z2Mat_mulVec {T Q : CayleyTable} {a : ℕ} (hQe : desc T = Q) (hp : primeL T = p)
    (ha : (basisL T).length = a) [Group (TableGroup Q)]
    (hmul : ∀ x y : TableGroup Q, (x * y).1 = Q.mulD x.1 y.1)
    (W : Fin (Q.length * Q.length * a) → ZMod p) (q₁ q₂ q₃ : TableGroup Q) (i : Fin a) :
    (decMat (decFp p) (Q.length * Q.length * Q.length * a) (Q.length * Q.length * a) (z2Mat T) *ᵥ
        W) ⟨((q₁.1 * Q.length + q₂.1) * Q.length + q₃.1) * a + i.1, idx3_lt q₁.2 q₂.2 q₃.2 i.2⟩ =
      (decMat (decFp p) a a (thetaL T q₁.1) *ᵥ blkF W q₂ q₃ - blkF W (q₁ * q₂) q₃ +
        blkF W q₁ (q₂ * q₃) - blkF W q₁ q₂) i := by
  subst hQe hp ha
  obtain ⟨d1, d2, d3, d4⟩ := decode3 (n := (desc T).length) (q₁ := q₁.1) q₂.2 q₃.2 i.2
  have hent : ∀ c : Fin ((desc T).length * (desc T).length * (basisL T).length),
      decMat (decFp (primeL T)) ((desc T).length * (desc T).length * (desc T).length *
          (basisL T).length) ((desc T).length * (desc T).length * (basisL T).length) (z2Mat T)
        ⟨((q₁.1 * (desc T).length + q₂.1) * (desc T).length + q₃.1) * (basisL T).length + i.1,
          idx3_lt q₁.2 q₂.2 q₃.2 i.2⟩ c =
      (if (c : ℕ) / (basisL T).length = q₂.1 * (desc T).length + q₃.1 then
          (thE T q₁.1 i ((c : ℕ) % (basisL T).length) : ZMod (primeL T)) else 0) +
        (if (c : ℕ) = ((q₁ * q₂).1 * (desc T).length + q₃.1) * (basisL T).length + i.1 then -1
          else 0) +
        (if (c : ℕ) = (q₁.1 * (desc T).length + (q₂ * q₃).1) * (basisL T).length + i.1 then 1
          else 0) +
        (if (c : ℕ) = (q₁.1 * (desc T).length + q₂.1) * (basisL T).length + i.1 then -1
          else 0) := by
    intro c
    have hrow : (z2Mat T).getD (((q₁.1 * (desc T).length + q₂.1) * (desc T).length + q₃.1) *
        (basisL T).length + i.1) [] =
        (List.range ((desc T).length * (desc T).length * (basisL T).length)).map fun c =>
          [z2Entry T (((q₁.1 * (desc T).length + q₂.1) * (desc T).length + q₃.1) *
            (basisL T).length + i.1) c] := by
      rw [z2Mat, List.getD_eq_getElem _ _ (by simpa using idx3_lt q₁.2 q₂.2 q₃.2 i.2),
        List.getElem_map, List.getElem_range]
    simp only [decMat, hrow]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
      decFp_singleton, z2Entry, d1, d2, d3, d4, z2Core, ZMod.natCast_mod]
    push_cast [natCast_indE, natCast_thBlk, natCast_pred_self, hmul]
    simp
  have s1 := sum_blk_eq (M := (desc T).length * (desc T).length)
    (s := q₂.1 * (desc T).length + q₃.1) (by nlinarith [q₂.2, q₃.2])
    (fun j => (thE T q₁.1 i j : ZMod (primeL T))) W
  have s2 := sum_ite_val_eq _ (idx2_lt (q₁ * q₂).2 q₃.2 i.2) (-1 : ZMod (primeL T)) W
  have s3 := sum_ite_val_eq _ (idx2_lt q₁.2 (q₂ * q₃).2 i.2) (1 : ZMod (primeL T)) W
  have s4 := sum_ite_val_eq _ (idx2_lt q₁.2 q₂.2 i.2) (-1 : ZMod (primeL T)) W
  rw [Matrix.mulVec, dotProduct]
  simp only [hent]
  rw [sum_add4_mul, s1, s2, s3, s4]
  simp only [Pi.sub_apply, Pi.add_apply, blkF, Matrix.mulVec, dotProduct, decMat_thetaL]
  ring

/-- **The kernel of `z2Mat`** consists of the coordinates of the 2-cocycles of `θ_G`. -/
theorem mem_ker_z2Mat_iff {T Q : CayleyTable} {a : ℕ} (hQe : desc T = Q) (hp : primeL T = p)
    (ha : (basisL T).length = a) [Group (TableGroup Q)]
    (hmul : ∀ x y : TableGroup Q, (x * y).1 = Q.mulD x.1 y.1)
    (W : Fin (Q.length * Q.length * a) → ZMod p) :
    W ∈ LinearMap.ker (decMat (decFp p) (Q.length * Q.length * Q.length * a)
        (Q.length * Q.length * a) (z2Mat T)).mulVecLin ↔
      IsZ2 (fun q : TableGroup Q => decMat (decFp p) a a (thetaL T q.1)) (blkF W) := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hW q r s
    funext i
    have := z2Mat_mulVec hQe hp ha hmul W q r s i
    rw [hW] at this
    exact this.symm
  · intro h
    funext rr
    obtain ⟨h1, h2, h3, h4, he⟩ := encode3 rr.2
    have := z2Mat_mulVec hQe hp ha hmul W ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩ ⟨_, h4⟩
    have hz := h ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
    beta_reduce at hz
    rw [hz] at this
    refine Eq.trans ?_ this
    congr 1
    exact Fin.ext he.symm

/-- The blocks of a vector of length `n² a`, as functions `Q → Q → R^a`. -/
def blkEquiv {R : Type*} [CommRing R] (Q : CayleyTable) (a : ℕ) :
    (Fin (Q.length * Q.length * a) → R) ≃ₗ[R] (TableGroup Q → TableGroup Q → Fin a → R) where
  toFun W := blkF W
  invFun F c := F ⟨_, (encode2 c.2).1⟩ ⟨_, (encode2 c.2).2.1⟩ ⟨_, (encode2 c.2).2.2.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv W := by
    funext c
    exact congrArg W (Fin.ext (encode2 c.2).2.2.2)
  right_inv F := by
    funext q r j
    obtain ⟨d1, d2, d3⟩ := decode2 (q := q.1) r.2 j.2
    simp only [blkF]
    congr 1 <;> exact Fin.ext (by assumption)

theorem blkEquiv_apply {R : Type*} [CommRing R] {Q : CayleyTable} {a : ℕ}
    (W : Fin (Q.length * Q.length * a) → R) : blkEquiv Q a W = blkF W := rfl

end Z2Mat

/-! ### The numerator `N = Z²(Q, A)` -/

section Nsp

variable {T S : CayleyTable} {ψL : List ℕ} {k₀ : FMat × List ℕ} {Kgens : List (FMat × List ℕ)}
  {hQ : IsGroupTable (cohInst T S ψL k₀ Kgens).base.Q}

theorem decVec_chunkV {p a N : ℕ} (v : FVec) (t : ℕ) (j : Fin a) (h : t * a + j < N) :
    decVec (decFp p) a (chunkV p a v t) j = decVec (decFp p) N v ⟨t * a + j, h⟩ := by
  simp only [decVec, chunkV, FpLA.toFVec, List.map_map]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp [decFp, ModAlg.velt, ZMod.natCast_mod]

/-- The listed basis vectors of `Z²(Q, A)` decode to their blocks. -/
theorem toQQ_decCochain_chunk (v : FVec) :
    toQQ ((cohInst T S ψL k₀ Kgens).decCochain hQ
        ((List.range ((desc T).length * (desc T).length)).map
          (chunkV (primeL T) (basisL T).length v))) =
      blkF (n := (cohInst T S ψL k₀ Kgens).base.Q.length) (a := (cohInst T S ψL k₀ Kgens).d 0)
        (decVec (decFp (cohInst T S ψL k₀ Kgens).base.p) _ v) := by
  funext q r j
  rw [toQQ_decCochain]
  have hq : q.1 < (desc T).length := q.2
  have hr : r.1 < (desc T).length := r.2
  have hqr : q.1 * (cohInst T S ψL k₀ Kgens).base.Q.length + r.1 <
      (desc T).length * (desc T).length := by
    show q.1 * (desc T).length + r.1 < _
    nlinarith
  rw [List.getD_eq_getElem _ _ (by simpa using hqr), List.getElem_map, List.getElem_range]
  exact decVec_chunkV v _ j (idx2_lt q.2 r.2 j.2)

variable (ρ : (k : ℕ) → (letI := hQ.group; TableGroup (cohInst T S ψL k₀ Kgens).base.Q →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d k)) (Fin ((cohInst T S ψL k₀ Kgens).d k))
        (ZMod (cohInst T S ψL k₀ Kgens).base.p)))

/-- **The numerator of the instance** is `Z²(Q, A)`: the span of the listed basis of the kernel
of `z2Mat`, together with the coboundaries. -/
theorem mem_Nsp_iff (hp : (cohInst T S ψL k₀ Kgens).base.p.Prime)
    (hρ : ∀ q, ρ 0 q = decMat (decFp (cohInst T S ψL k₀ Kgens).base.p)
      ((cohInst T S ψL k₀ Kgens).d 0) ((cohInst T S ψL k₀ Kgens).d 0) (thetaL T q.1))
    (f : (cohInst T S ψL k₀ Kgens).Cochain hQ) :
    letI := hQ.group
    f ∈ (cohInst T S ψL k₀ Kgens).Nsp hQ ρ ↔ IsZ2 (fun q => ρ 0 q) (toQQ f) := by
  let _ := hQ.group
  have := Fact.mk hp
  have hθ : (fun q => ρ 0 q) = fun q : TableGroup (cohInst T S ψL k₀ Kgens).base.Q =>
      decMat (decFp (cohInst T S ψL k₀ Kgens).base.p) ((cohInst T S ψL k₀ Kgens).d 0)
        ((cohInst T S ψL k₀ Kgens).d 0) (thetaL T q.1) := funext hρ
  have hker := mem_ker_z2Mat_iff (p := (cohInst T S ψL k₀ Kgens).base.p)
    (T := T) (Q := (cohInst T S ψL k₀ Kgens).base.Q) (a := (cohInst T S ψL k₀ Kgens).d 0) rfl rfl
    rfl (fun _ _ => rfl)
  have hspan := FpLA.spanVecs_kernel_eq_ker (p := (cohInst T S ψL k₀ Kgens).base.p)
    ((cohInst T S ψL k₀ Kgens).base.Q.length * (cohInst T S ψL k₀ Kgens).base.Q.length *
      (cohInst T S ψL k₀ Kgens).base.Q.length * (cohInst T S ψL k₀ Kgens).d 0)
    ((cohInst T S ψL k₀ Kgens).base.Q.length * (cohInst T S ψL k₀ Kgens).base.Q.length *
      (cohInst T S ψL k₀ Kgens).d 0) (z2Mat T)
  constructor
  · intro hf
    have hle : (cohInst T S ψL k₀ Kgens).Nsp hQ ρ ≤
        (z2Sub (fun q => ρ 0 q)).comap (qqEquiv (hQ := hQ)).toLinearMap := by
      refine sup_le (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨g, hg, rfl⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (show g ∈ z2Basis T from hg)
        rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, qqEquiv_apply, mem_z2Sub,
          toQQ_decCochain_chunk, hθ]
        refine (hker _).1 ?_
        rw [← hspan]
        exact Submodule.subset_span ⟨v, hv, rfl⟩
      · intro f hf
        exact b2Sub_le_z2Sub (ρ 0) ((mem_trivial_iff ρ hp f).1 hf)
    exact hle hf
  · intro hf
    refine Submodule.mem_sup_left ?_
    set W := (blkEquiv (R := ZMod (cohInst T S ψL k₀ Kgens).base.p)
      (cohInst T S ψL k₀ Kgens).base.Q ((cohInst T S ψL k₀ Kgens).d 0)).symm (toQQ f)
    have hW : blkF W = toQQ f := (blkEquiv _ _).apply_symm_apply _
    have hWk : W ∈ spanVecs (decFp (cohInst T S ψL k₀ Kgens).base.p) _
        (FpLA.kernel (cohInst T S ψL k₀ Kgens).base.p
          ((cohInst T S ψL k₀ Kgens).base.Q.length * (cohInst T S ψL k₀ Kgens).base.Q.length *
            (cohInst T S ψL k₀ Kgens).base.Q.length * (cohInst T S ψL k₀ Kgens).d 0)
          ((cohInst T S ψL k₀ Kgens).base.Q.length * (cohInst T S ψL k₀ Kgens).base.Q.length *
            (cohInst T S ψL k₀ Kgens).d 0) (z2Mat T)) := by
      rw [hspan, hker, hW, ← hθ]
      exact hf
    let L := (qqEquiv (hQ := hQ)).symm.toLinearMap ∘ₗ (blkEquiv (R := ZMod (cohInst T S ψL k₀ Kgens).base.p)
      (cohInst T S ψL k₀ Kgens).base.Q ((cohInst T S ψL k₀ Kgens).d 0)).toLinearMap
    have hLW : L W = f := by
      show qqEquiv.symm (blkF W) = f
      rw [hW, ← qqEquiv_apply, LinearEquiv.symm_apply_apply]
    rw [← hLW]
    have hmap := Submodule.mem_map_of_mem (f := L) hWk
    rw [spanVecs, Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨_, List.mem_map.2 ⟨v, hv, rfl⟩, ?_⟩
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, blkEquiv_apply]
    rw [← toQQ_decCochain_chunk, ← qqEquiv_apply, LinearEquiv.symm_apply_apply]

end Nsp

end GroupIso.Layer
