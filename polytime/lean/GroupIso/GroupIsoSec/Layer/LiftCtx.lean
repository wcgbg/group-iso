import GroupIso.GroupIsoSec.Layer.LiftCochain

/-!
# The lifting step: helpers for the semantics of the instance of `group:h2-transport`

`group:extension`, `group:main`.

* `isZ2_of_extData`: the cocycle of extension data is a 2-cocycle (`group:extension`).
* `homOnGens_unique`, `betaOK_unique`: homomorphisms on a group given by generators are determined
  by their values on the generators.
* `transOutSpec_congr`: a transporter answer depends only on the part of the target set in `Γ`.
* `glEquiv A`: an invertible matrix as an additive automorphism of `R^a`.
* `decCochain_zeroCoch`, `toQQ_decCochain_xL`, `toQQ_decCochain_yL`: the listed cochains of the
  instance in the coordinates `Q → Q → F_p^a`.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Matrix

/-! ### Cocycles of extension data -/

/-- **The cocycle of extension data is a 2-cocycle** (`group:extension`). -/
theorem isZ2_of_extData {G : Type*} [Group G] {R : Type*} [CommRing R] {a : ℕ}
    (E : ExtData (Fin a → R) G) (θm : G → Matrix (Fin a) (Fin a) R)
    (hθ : ∀ q v, θm q *ᵥ v = E.θ q v) : IsZ2 θm (fun q r => E.f q r) := by
  intro q r s
  rw [hθ]
  have h := E.cocycle q r s
  calc E.θ q (E.f r s) - E.f (q * r) s + E.f q (r * s) - E.f q r
      = (E.θ q (E.f r s) + E.f q (r * s)) - (E.f q r + E.f (q * r) s) := by abel
    _ = 0 := by rw [h, sub_self]

/-! ### Homomorphisms on groups given by generators -/

/-- Two homomorphisms with the same values on the listed generators are equal. -/
theorem homOnGens_unique {m : ℕ} {M : Type*} [Monoid M] {gens : List (List ℕ)} {vals : List M}
    {φ ψ : genGroup m gens →* M} (hφ : HomOnGens gens vals φ) (hψ : HomOnGens gens vals ψ) :
    φ = ψ := by
  refine MonoidHom.eq_of_eqOn_dense (s := ((↑) : genGroup m gens → Equiv.Perm (Fin m)) ⁻¹'
    {σ | ∃ l ∈ gens, PermRep m l σ}) (Subgroup.closure_closure_coe_preimage) ?_
  rintro ⟨σ, hσ⟩ ⟨l, hl, hrep⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
  exact (hφ j hj σ hrep).trans (hψ j hj σ hrep).symm

/-- Two actions `β` with the listed values on the generators are equal. -/
theorem betaOK_unique {A : ActedTable} {hQ : IsGroupTable A.Q} {β β' : A.Γ →* TableAut hQ}
    (h : A.BetaOK hQ β) (h' : A.BetaOK hQ β') : β = β' := by
  let _ := hQ.group
  refine MonoidHom.eq_of_eqOn_dense (s := ((↑) : A.Γ → Equiv.Perm (Fin A.m)) ⁻¹'
    {σ | ∃ l ∈ A.Γgens, PermRep A.m l σ}) (Subgroup.closure_closure_coe_preimage) ?_
  rintro ⟨σ, hσ⟩ ⟨l, hl, hrep⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
  have h1 := h j hj σ hrep
  have h2 := h' j hj σ hrep
  refine MulEquiv.ext fun x => Fin.ext ?_
  exact (h1.2 x).symm.trans (h2.2 x)

theorem getD_map_map_singleton {α β γ : Type*} (f : α → β) (g : List β → γ) (l : List α) (j : ℕ)
    (hj : j < l.length) (d : γ) : ((l.map fun k => [f k]).map g).getD j d = g [f l[j]] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

/-! ### Transporter answers -/

/-- A transporter answer depends only on the part of the target set in `Γ`. -/
theorem transOutSpec_congr {m : ℕ} {H : Subgroup (Equiv.Perm (Fin m))}
    {X Y : Set (Equiv.Perm (Fin m))} (h : ∀ σ ∈ H, σ ∈ X ↔ σ ∈ Y) {out : TransOut}
    (hs : TransOutSpec H X out) : TransOutSpec H Y out := by
  match out, hs with
  | none, hs => exact fun g hg hY => hs g hg ((h g hg).2 hY)
  | some (w, gs), ⟨w', hw, hwH, hwX, gs', hgs, hgsH, hcl⟩ =>
    refine ⟨w', hw, hwH, (h w' hwH).1 hwX, gs', hgs, hgsH, fun g => ?_⟩
    rw [hcl g]
    constructor
    · rintro ⟨hg, hwg⟩
      exact ⟨hg, (h _ (H.mul_mem hwH hg)).1 hwg⟩
    · rintro ⟨hg, hwg⟩
      exact ⟨hg, (h _ (H.mul_mem hwH hg)).2 hwg⟩

theorem transOutSpec_of_eq {m : ℕ} {H H' : Subgroup (Equiv.Perm (Fin m))} (h : H = H')
    {X : Set (Equiv.Perm (Fin m))} {out : TransOut} (hs : TransOutSpec H X out) :
    TransOutSpec H' X out :=
  h ▸ hs

/-! ### Invertible matrices -/

section InvMat

variable {R : Type*} [CommRing R] {a : ℕ}

/-- An invertible matrix as an additive automorphism of `R^a`. -/
def glEquiv (A : GL (Fin a) R) : (Fin a → R) ≃+ (Fin a → R) where
  toFun v := (A : Matrix (Fin a) (Fin a) R) *ᵥ v
  invFun v := ((A⁻¹ : GL (Fin a) R) : Matrix (Fin a) (Fin a) R) *ᵥ v
  left_inv v := by
    simp only [Matrix.mulVec_mulVec]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  right_inv v := by
    simp only [Matrix.mulVec_mulVec]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  map_add' v w := Matrix.mulVec_add _ v w

theorem glEquiv_apply (A : GL (Fin a) R) (v : Fin a → R) :
    glEquiv A v = (A : Matrix (Fin a) (Fin a) R) *ᵥ v := rfl

theorem glEquiv_mul (A B : GL (Fin a) R) (v : Fin a → R) :
    glEquiv (A * B) v = glEquiv A (glEquiv B v) := by
  simp only [glEquiv_apply, Units.val_mul, Matrix.mulVec_mulVec]

theorem glEquiv_fst_mul {P : Type*} [Monoid P] (x y : GL (Fin a) R × P) (v : Fin a → R) :
    glEquiv (x * y).1 v = glEquiv x.1 (glEquiv y.1 v) := by
  simp only [glEquiv_apply, Prod.fst_mul, Units.val_mul, Matrix.mulVec_mulVec]

theorem thMat_glEquiv {p : ℕ} (A : GL (Fin a) (ZMod p)) :
    thMat ((glEquiv A).toAddMonoidHom : AddMonoid.End (Fin a → ZMod p)) = A :=
  (matrix_eq_thMat fun _ => rfl).symm

/-- Matrices are equal when they agree on all vectors. -/
theorem matrix_eq_of_mulVec {M N : Matrix (Fin a) (Fin a) R} (h : ∀ v, M *ᵥ v = N *ᵥ v) :
    M = N :=
  Matrix.mulVec_injective (funext h)

/-- A compatibility of matrices `A B = C A`, on vectors. -/
theorem mulVec_compat {A B C : Matrix (Fin a) (Fin a) R} (h : A * B = C * A)
    {f g : (Fin a → R) → (Fin a → R)} (hf : ∀ u, B *ᵥ u = f u) (hg : ∀ v, C *ᵥ v = g v)
    (u : Fin a → R) : A *ᵥ f u = g (A *ᵥ u) := by
  rw [← hf, ← hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]

/-- A compatibility of matrices `A B = C A`, from vectors. -/
theorem mat_compat {A B C : Matrix (Fin a) (Fin a) R} {f g : (Fin a → R) → (Fin a → R)}
    (h : ∀ u, A *ᵥ f u = g (A *ᵥ u)) (hf : ∀ u, B *ᵥ u = f u) (hg : ∀ v, C *ᵥ v = g v) :
    A * B = C * A :=
  matrix_eq_of_mulVec fun u => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf, hg, h]

/-- The product of compatible matrices is compatible. -/
theorem compat_mul {Q : Type*} {θ θ' : Q → Matrix (Fin a) (Fin a) R}
    {W X : Matrix (Fin a) (Fin a) R} {β β₀ β₁ : Q → Q} (hW : ∀ q, W * θ q = θ' (β₀ q) * W)
    (hX : ∀ q, X * θ q = θ (β q) * X) (hβ : ∀ q, β₁ q = β₀ (β q)) (q : Q) :
    W * X * θ q = θ' (β₁ q) * (W * X) := by
  rw [Matrix.mul_assoc, hX, ← Matrix.mul_assoc, hW, Matrix.mul_assoc, hβ]

end InvMat

/-- Solving `A x = w` for an invertible `A = α`: the solution is `α⁻¹ w`. -/
theorem decVec_solve {p a : ℕ} [Fact p.Prime] {A : FMat}
    {α : (Fin a → ZMod p) ≃+ (Fin a → ZMod p)}
    (hA : decMat (decFp p) a a A = thMat (α.toAddMonoidHom : AddMonoid.End (Fin a → ZMod p)))
    (w : FVec) :
    decVec (decFp p) a ((FpLA.solve p a a A w).getD []) = α.symm (decVec (decFp p) a w) := by
  cases hs : FpLA.solve p a a A w with
  | none =>
    exfalso
    refine (FpLA.solve_eq_none_iff a a A w).1 hs ⟨α.symm (decVec (decFp p) a w), ?_⟩
    rw [hA]
    exact (thMat_mulVec (α.toAddMonoidHom : AddMonoid.End (Fin a → ZMod p)) _).trans
      (α.apply_symm_apply _)
  | some x =>
    have h := (FpLA.solve_some hs).1
    rw [hA] at h
    have h' : α (decVec (decFp p) a x) = decVec (decFp p) a w :=
      (thMat_mulVec (α.toAddMonoidHom : AddMonoid.End (Fin a → ZMod p)) _).symm.trans h
    simp only [Option.getD_some]
    rw [← h']
    exact (α.symm_apply_apply _).symm

/-! ### The listed cochains of the instance -/

section Listed

variable {T S : CayleyTable} {ψL : List ℕ} {k₀ : FMat × List ℕ} {Kgens : List (FMat × List ℕ)}
  {hQ : IsGroupTable (cohInst T S ψL k₀ Kgens).base.Q}

theorem getD_replicate_eq {α : Type*} (n i : ℕ) (x d : α) :
    (List.replicate n x).getD i d = if i < n then x else d := by
  by_cases h : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_replicate, ite_eq_left h]
  · rw [List.getD_eq_default _ _ (by simpa using h), ite_eq_right h]

theorem decVec_getD_replicate {p D N a : ℕ} (k : ℕ) :
    decVec (decFp p) D ((List.replicate N (List.replicate a [0])).getD k []) = 0 := by
  funext i
  show decFp p (((List.replicate N (List.replicate a [0])).getD k []).getD i []) = 0
  rw [getD_replicate_eq]
  split_ifs
  · rw [getD_replicate_eq]
    split_ifs <;> simp [decFp]
  · simp [decFp]

/-- The zero translations decode to zero. -/
theorem decCochain_zeroCoch : (cohInst T S ψL k₀ Kgens).decCochain hQ (zeroCoch T) = 0 := by
  funext q
  exact decVec_getD_replicate _

theorem decVec_fixV {p a : ℕ} (v : FVec) : decVec (decFp p) a (fixV p a v) = decVec (decFp p) a v := by
  funext i
  simp only [decVec, fixV, FpLA.toFVec, FpLA.vecN, List.map_map]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp [decFp, ZMod.natCast_mod]

/-- The cochain `x = f_G`, listed by `xL`. -/
theorem toQQ_decCochain_xL (q r : TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :
    toQQ ((cohInst T S ψL k₀ Kgens).decCochain hQ (xL T)) q r =
      decVec (decFp (cohInst T S ψL k₀ Kgens).base.p) ((cohInst T S ψL k₀ Kgens).d 0)
        (fV T q.1 r.1) := by
  rw [toQQ_decCochain]
  have hq : q.1 < (desc T).length := q.2
  have hr : r.1 < (desc T).length := r.2
  have hqr : q.1 * (cohInst T S ψL k₀ Kgens).base.Q.length + r.1 <
      (desc T).length * (desc T).length := by
    show q.1 * (desc T).length + r.1 < _
    nlinarith
  obtain ⟨d1, d2⟩ : (q.1 * (desc T).length + r.1) / (desc T).length = q.1 ∧
      (q.1 * (desc T).length + r.1) % (desc T).length = r.1 := div_mod_mul_add hr
  rw [xL, List.getD_eq_getElem _ _ (by simpa using hqr), List.getElem_map, List.getElem_range]
  show decVec _ _ (fV T ((q.1 * (desc T).length + r.1) / (desc T).length)
    ((q.1 * (desc T).length + r.1) % (desc T).length)) = _
  rw [d1, d2]

/-- The cochain `y = T_{k₀}⁻¹ f_H`, listed by `yL`. -/
theorem toQQ_decCochain_yL (q r : TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :
    toQQ ((cohInst T S ψL k₀ Kgens).decCochain hQ (yL T S ψL k₀)) q r =
      decVec (decFp (cohInst T S ψL k₀ Kgens).base.p) ((cohInst T S ψL k₀ Kgens).d 0)
        ((FpLA.solve (primeL T) (basisL T).length (basisL T).length k₀.1
          (fV S (ψL.getD (k₀.2.getD q.1 0) 0) (ψL.getD (k₀.2.getD r.1 0) 0))).getD []) := by
  rw [toQQ_decCochain]
  have hq : q.1 < (desc T).length := q.2
  have hr : r.1 < (desc T).length := r.2
  have hqr : q.1 * (cohInst T S ψL k₀ Kgens).base.Q.length + r.1 <
      (desc T).length * (desc T).length := by
    show q.1 * (desc T).length + r.1 < _
    nlinarith
  obtain ⟨d1, d2⟩ : (q.1 * (cohInst T S ψL k₀ Kgens).base.Q.length + r.1) / (desc T).length =
      q.1 ∧ (q.1 * (cohInst T S ψL k₀ Kgens).base.Q.length + r.1) % (desc T).length = r.1 :=
    div_mod_mul_add hr
  rw [yL, List.getD_eq_getElem _ _ (by simpa using hqr), List.getElem_map, List.getElem_range,
    d1, d2]
  exact decVec_fixV (p := primeL T) (a := (basisL T).length) _

theorem cohInst_c_getD (r : ℕ) (hr : r < (cohInst T S ψL k₀ Kgens).base.Γgens.length) :
    (cohInst T S ψL k₀ Kgens).c.getD r [] = zeroCoch T := by
  have hr' : r < Kgens.length := by simpa [cohInst, CohomTransInst.equivTuple] using hr
  show (Kgens.map fun _ => zeroCoch T).getD r [] = zeroCoch T
  rw [List.getD_eq_getElem _ _ (by simpa using hr'), List.getElem_map]

/-- **The zero translation** is a cocycle of the affine action of the instance (`c = 0`). -/
theorem cohInst_cocycleOK_zero
    (ρ : (k : ℕ) → (letI := hQ.group; TableGroup (cohInst T S ψL k₀ Kgens).base.Q →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d k)) (Fin ((cohInst T S ψL k₀ Kgens).d k))
        (ZMod (cohInst T S ψL k₀ Kgens).base.p)))
    (α : (k : ℕ) → (cohInst T S ψL k₀ Kgens).base.Γ →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d k)) (Fin ((cohInst T S ψL k₀ Kgens).d k))
        (ZMod (cohInst T S ψL k₀ Kgens).base.p))
    (β : (cohInst T S ψL k₀ Kgens).base.Γ →* TableAut hQ) :
    (cohInst T S ψL k₀ Kgens).CocycleOK hQ ρ α β 0 := by
  refine ⟨fun _ => zero_mem _, fun g k => ?_, fun r hr σ hσ => ?_⟩
  · have h0 : (cohInst T S ψL k₀ Kgens).act hQ α β g 0 = 0 := by
      funext q
      simp [CohomTransInst.act]
    show (0 : (cohInst T S ψL k₀ Kgens).Cochain hQ) -
      (0 + (cohInst T S ψL k₀ Kgens).act hQ α β g 0) ∈ (cohInst T S ψL k₀ Kgens).Psp hQ ρ
    rw [h0, add_zero, sub_zero]
    exact zero_mem _
  · show (0 : (cohInst T S ψL k₀ Kgens).Cochain hQ) -
      (cohInst T S ψL k₀ Kgens).decCochain hQ ((cohInst T S ψL k₀ Kgens).c.getD r []) ∈
        (cohInst T S ψL k₀ Kgens).Psp hQ ρ
    have h0 : (cohInst T S ψL k₀ Kgens).decCochain hQ (zeroCoch T) = 0 := decCochain_zeroCoch
    rw [cohInst_c_getD r hr, h0, sub_zero]
    exact zero_mem _

end Listed

/-! ### Coboundaries and the lift equation -/

/-- **The lift equation is solvable** exactly when `A f(β⁻¹ ·, β⁻¹ ·) - f'` is a coboundary
(`GroupIsoSec.lift_solvable_iff`, `group:extension`). -/
theorem isB2_iff_lift {G : Type*} [Group G] {R : Type*} [CommRing R] {a : ℕ}
    (E E' : ExtData (Fin a → R) G) (θm : G → Matrix (Fin a) (Fin a) R)
    (hθ : ∀ q v, θm q *ᵥ v = E'.θ q v) (A : Matrix (Fin a) (Fin a) R) (β : G ≃* G) :
    IsB2 θm (fun q r => A *ᵥ E.f (β.symm q) (β.symm r) - E'.f q r) ↔
      ∃ b : G → Fin a → R, ∀ q r,
        b q + E'.θ (β q) (b r) - b (q * r) = A *ᵥ E.f q r - E'.f (β q) (β r) := by
  have h := lift_solvable_iff (E := E) (E' := E') (Matrix.mulVecLin A).toAddMonoidHom β
  simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply] at h
  rw [h]
  simp only [IsB2, hθ]


/-! ### The actions of the instance -/

section Actions

variable {T S : CayleyTable} {ψL : List ℕ} {k₀ : FMat × List ℕ} {Kgens : List (FMat × List ℕ)}
  {hQ : IsGroupTable (cohInst T S ψL k₀ Kgens).base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup (cohInst T S ψL k₀ Kgens).base.Q →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d k)) (Fin ((cohInst T S ψL k₀ Kgens).d k))
        (ZMod (cohInst T S ψL k₀ Kgens).base.p))}
  {α : (k : ℕ) → (cohInst T S ψL k₀ Kgens).base.Γ →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d k)) (Fin ((cohInst T S ψL k₀ Kgens).d k))
        (ZMod (cohInst T S ψL k₀ Kgens).base.p)}
  {β : (cohInst T S ψL k₀ Kgens).base.Γ →* TableAut hQ}

/-- `ρ_0 = θ_G`: all of `Q` is listed, with the matrices `thetaL`. -/
theorem cohInst_rho (hA : (cohInst T S ψL k₀ Kgens).ActionsOK hQ ρ α β)
    (q : TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :
    ρ 0 q = decMat (decFp (cohInst T S ψL k₀ Kgens).base.p) ((cohInst T S ψL k₀ Kgens).d 0)
      ((cohInst T S ψL k₀ Kgens).d 0) (thetaL T q.1) := by
  have hq : q.1 < (desc T).length := q.2
  have h0 : (0 : ℕ) < (cohInst T S ψL k₀ Kgens).dims.length := by
    simp [cohInst, CohomTransInst.equivTuple]
  have hr : q.1 < (cohInst T S ψL k₀ Kgens).base.qgens.length := by
    simpa [cohInst, CohomTransInst.equivTuple] using hq
  have hlt : (cohInst T S ψL k₀ Kgens).base.qgens[q.1] < (cohInst T S ψL k₀ Kgens).base.Q.length := by
    simpa [cohInst, CohomTransInst.equivTuple] using hq
  have h := hA.1 0 h0 q.1 hr hlt
  have e : (⟨(cohInst T S ψL k₀ Kgens).base.qgens[q.1], hlt⟩ :
      TableGroup (cohInst T S ψL k₀ Kgens).base.Q) = q :=
    Fin.ext (List.getElem_range _)
  rw [e] at h
  rw [h, List.getD_eq_getElem _ _ (by simpa [cohInst, CohomTransInst.equivTuple] using hq)]
  simp [cohInst, CohomTransInst.equivTuple]

variable {K : Subgroup (GL (Fin (basisL T).length) (ZMod (primeL T)) ×
    Equiv.Perm (Fin (desc T).length))}
  {ι : GL (Fin (basisL T).length) (ZMod (primeL T)) × Equiv.Perm (Fin (desc T).length) →*
    Equiv.Perm (Fin (T.length + (desc T).length))}
  (hι : Function.Injective ι) (hΓ : (cohInst T S ψL k₀ Kgens).base.Γ = K.map ι)
  (hgen : ∀ (j : ℕ) (hj : j < Kgens.length), ∃ x ∈ K,
    PermRep (T.length + (desc T).length) (iotaL T Kgens[j]) (ι x) ∧
    decMat (decFp (primeL T)) (basisL T).length (basisL T).length Kgens[j].1 = x.1 ∧
    PermRep (desc T).length Kgens[j].2 x.2)
include hι hgen

/-- The pair of an element of `Γ' = ι(K)`. -/
noncomputable def kOfΓ : (cohInst T S ψL k₀ Kgens).base.Γ →*
    GL (Fin (basisL T).length) (ZMod (primeL T)) × Equiv.Perm (Fin (desc T).length) :=
  (kOf hι (K := K)).comp (MulEquiv.subgroupCongr hΓ).toMonoidHom

omit hgen in
theorem kOfΓ_mem (g : (cohInst T S ψL k₀ Kgens).base.Γ) : kOfΓ hι hΓ g ∈ K := kOf_mem hι _

omit hgen in
theorem iota_kOfΓ (g : (cohInst T S ψL k₀ Kgens).base.Γ) : ι (kOfΓ hι hΓ g) = g.1 :=
  iota_kOf hι _

omit hgen in
theorem kOfΓ_iota {x} (hx : ι x ∈ (cohInst T S ψL k₀ Kgens).base.Γ) :
    kOfΓ hι hΓ ⟨ι x, hx⟩ = x :=
  hι (iota_kOfΓ hι hΓ _)

theorem kOfΓ_gen (j : ℕ) (hj : j < Kgens.length) (σ : Equiv.Perm (Fin (T.length + (desc T).length)))
    (hσ : PermRep (T.length + (desc T).length) (iotaL T Kgens[j]) σ)
    (hmem : σ ∈ (cohInst T S ψL k₀ Kgens).base.Γ) :
    decMat (decFp (primeL T)) (basisL T).length (basisL T).length Kgens[j].1 =
        (kOfΓ hι hΓ ⟨σ, hmem⟩).1 ∧
      PermRep (desc T).length Kgens[j].2 (kOfΓ hι hΓ ⟨σ, hmem⟩).2 := by
  obtain ⟨x, -, hx, h1, h2⟩ := hgen j hj
  obtain rfl : σ = ι x := hσ.unique hx
  rw [kOfΓ_iota hι hΓ]
  exact ⟨h1, h2⟩

/-- **`α_0` is the matrix of the pair**: on `ι(x)`, `α_0 = x.1`. -/
theorem cohInst_alpha (hA : (cohInst T S ψL k₀ Kgens).ActionsOK hQ ρ α β)
    (g : (cohInst T S ψL k₀ Kgens).base.Γ) :
    α 0 g = ((kOfΓ hι hΓ g).1 : Matrix (Fin (basisL T).length) (Fin (basisL T).length)
      (ZMod (primeL T))) := by
  let α' : (cohInst T S ψL k₀ Kgens).base.Γ →*
      Matrix (Fin ((cohInst T S ψL k₀ Kgens).d 0)) (Fin ((cohInst T S ψL k₀ Kgens).d 0))
        (ZMod (cohInst T S ψL k₀ Kgens).base.p) :=
    (Units.coeHom _).comp ((MonoidHom.fst _ _).comp (kOfΓ hι hΓ))
  have h0 : (0 : ℕ) < (cohInst T S ψL k₀ Kgens).dims.length := by
    simp [cohInst, CohomTransInst.equivTuple]
  have hα' : HomOnGens (cohInst T S ψL k₀ Kgens).base.Γgens
      ((cohInst T S ψL k₀ Kgens).alphaΓ.map fun r =>
        decMat (decFp (cohInst T S ψL k₀ Kgens).base.p) ((cohInst T S ψL k₀ Kgens).d 0)
          ((cohInst T S ψL k₀ Kgens).d 0) (r.getD 0 [])) α' := by
    intro j hj σ hσ
    have hj0 : j < Kgens.length := by simpa [cohInst, CohomTransInst.equivTuple] using hj
    have hσ' : PermRep (T.length + (desc T).length) (iotaL T Kgens[j]) σ := by
      simpa [cohInst, CohomTransInst.equivTuple] using hσ
    have key : ((cohInst T S ψL k₀ Kgens).alphaΓ.map fun r =>
        decMat (decFp (cohInst T S ψL k₀ Kgens).base.p) ((cohInst T S ψL k₀ Kgens).d 0)
          ((cohInst T S ψL k₀ Kgens).d 0) (r.getD 0 [])).getD j 1 =
        decMat (decFp (primeL T)) (basisL T).length (basisL T).length Kgens[j].1 := by
      rw [show (cohInst T S ψL k₀ Kgens).alphaΓ = Kgens.map (fun k => [k.1]) from rfl,
        getD_map_map_singleton (fun k => k.1) _ Kgens j hj0]
      rfl
    rw [key, (kOfΓ_gen hι hΓ hgen j hj0 σ hσ' _).1]
    rfl
  rw [homOnGens_unique (hA.2.1 0 h0) hα']
  rfl

/-- **`β` is the automorphism of the pair**: on `ι(x)`, `β = x.2`. -/
theorem cohInst_beta (hA : (cohInst T S ψL k₀ Kgens).ActionsOK hQ ρ α β)
    (g : (cohInst T S ψL k₀ Kgens).base.Γ) (q : TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :
    β g q = (kOfΓ hι hΓ g).2 q := by
  let _ := hQ.group
  have hg : g ∈ Subgroup.closure (((↑) : (cohInst T S ψL k₀ Kgens).base.Γ →
      Equiv.Perm (Fin (cohInst T S ψL k₀ Kgens).base.m)) ⁻¹'
      {σ | ∃ l ∈ (cohInst T S ψL k₀ Kgens).base.Γgens,
        PermRep (cohInst T S ψL k₀ Kgens).base.m l σ}) := by
    have h := Subgroup.closure_closure_coe_preimage (G := Equiv.Perm (Fin (cohInst T S ψL k₀ Kgens).base.m))
      (k := {σ | ∃ l ∈ (cohInst T S ψL k₀ Kgens).base.Γgens,
        PermRep (cohInst T S ψL k₀ Kgens).base.m l σ})
    exact (Subgroup.eq_top_iff' _).1 h g
  revert q
  refine Subgroup.closure_induction (p := fun g _ => ∀ q, β g q = (kOfΓ hι hΓ g).2 q)
    ?_ ?_ ?_ ?_ hg
  · rintro ⟨σ, hσΓ⟩ ⟨l, hl, hrep⟩ q
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    have hj0 : j < Kgens.length := by simpa [cohInst, CohomTransInst.equivTuple] using hj
    have hσ' : PermRep (T.length + (desc T).length) (iotaL T Kgens[j]) σ := by
      simpa [cohInst, CohomTransInst.equivTuple] using hrep
    obtain ⟨-, h2⟩ := kOfΓ_gen hι hΓ hgen j hj0 σ hσ' hσΓ
    have hβ := (hA.2.2.1 j hj σ hrep).2 q
    have hβg : (cohInst T S ψL k₀ Kgens).base.βgens.getD j [] = Kgens[j].2 := by
      simp only [cohInst, CohomTransInst.equivTuple, Equiv.coe_fn_symm_mk]
      rw [List.getD_eq_getElem _ _ (by simpa using hj0), List.getElem_map]
    rw [hβg, h2.2 q] at hβ
    exact Fin.ext hβ.symm
  · intro q
    rw [map_one, map_one]
    rfl
  · intro g h _ _ hg hh q
    rw [map_mul, map_mul, MulAut.mul_apply, hh]
    exact hg _
  · intro g _ hg q
    rw [map_inv, map_inv]
    have := hg ((β g)⁻¹ q)
    rw [MulAut.apply_inv_self] at this
    exact Equiv.Perm.eq_inv_iff_eq.2 this.symm

end Actions

end GroupIso.Layer
