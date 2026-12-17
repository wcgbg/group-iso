import GroupIso.ThreeTensor.TTI2.Deep.G2.Defs

/-!
# Step G2: matrices of equal size under a change of index

Not a section of the paper: tools for `TTI2/Deep/G2/`. The presentation of Step G2 for a bounded
argument lists the same modules as the call with the factor `k` of `Z` moved to a new index, so
its matrices and vectors are those of the call, indexed by `Fin n'` with `n' = n` but not
definitionally. `MEq A B` says that `B` is `A` up to this cast; it is preserved by the
constructions of tensor modules (`shapeMat_meq`) and turns into the cast of vectors (`castE`) for
products with vectors (`MEq.mulVec`).
-/

namespace GroupIso.W10DeepG2

open Matrix

variable {R : Type*}

/-- `B` is `A` up to a cast of the indices. -/
def MEq {n n' : ℕ} (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n') (Fin n') R) : Prop :=
  ∃ h : n = n', ∀ a b, B a b = A (Fin.cast h.symm a) (Fin.cast h.symm b)

theorem MEq.refl {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : MEq A A := ⟨rfl, fun _ _ => rfl⟩

theorem MEq.dim {n n' : ℕ} {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n') (Fin n') R}
    (h : MEq A B) : n = n' := h.1

theorem MEq.trans {n n' n'' : ℕ} {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n') (Fin n') R}
    {C : Matrix (Fin n'') (Fin n'') R} (h₁ : MEq A B) (h₂ : MEq B C) : MEq A C := by
  obtain ⟨rfl, e₁⟩ := h₁
  obtain ⟨rfl, e₂⟩ := h₂
  exact ⟨rfl, fun a b => (e₂ a b).trans (e₁ a b)⟩

theorem MEq.eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) R} (h : MEq A B) : B = A := by
  obtain ⟨_, e⟩ := h
  ext a b
  exact e a b

/-- Matrices of the same size up to a cast are equal. -/
theorem MEq.of_eq {n n' : ℕ} (h : n = n') {A : Matrix (Fin n) (Fin n) R}
    {B : Matrix (Fin n') (Fin n') R}
    (e : ∀ a b, B a b = A (Fin.cast h.symm a) (Fin.cast h.symm b)) :
    MEq A B := ⟨h, e⟩

/-- Values of a family of matrices at equal indices. -/
theorem meq_of_idx {d : ℕ → ℕ} (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) R) {i j : ℕ}
    (h : i = j) : MEq (M i) (M j) := by
  subst h
  exact MEq.refl _

theorem MEq.kron [CommRing R] {a a' b b' : ℕ} {A : Matrix (Fin a) (Fin a) R}
    {A' : Matrix (Fin a') (Fin a') R}
    {B : Matrix (Fin b) (Fin b) R} {B' : Matrix (Fin b') (Fin b') R} (hA : MEq A A')
    (hB : MEq B B') : MEq (kron A B) (kron A' B') := by
  obtain ⟨rfl, eA⟩ := hA
  obtain ⟨rfl, eB⟩ := hB
  have h1 : A' = A := by ext x y; exact eA x y
  have h2 : B' = B := by ext x y; exact eB x y
  subst h1 h2
  exact MEq.refl _

theorem MEq.blockSum [CommRing R] {a a' b b' : ℕ} {A : Matrix (Fin a) (Fin a) R}
    {A' : Matrix (Fin a') (Fin a') R} {B : Matrix (Fin b) (Fin b) R}
    {B' : Matrix (Fin b') (Fin b') R} (hA : MEq A A') (hB : MEq B B') :
    MEq (blockSum A B) (blockSum A' B') := by
  obtain ⟨rfl, eA⟩ := hA
  obtain ⟨rfl, eB⟩ := hB
  have h1 : A' = A := by ext x y; exact eA x y
  have h2 : B' = B := by ext x y; exact eB x y
  subst h1 h2
  exact MEq.refl _

/-- The matrix of a factor from the matrix of its module. -/
noncomputable def fm [CommRing R] (p : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (dual : Bool)
    (twist : ℕ) :
    Matrix (Fin n) (Fin n) R :=
  let T := A.map (· ^ (p ^ twist))
  if dual then (T⁻¹)ᵀ else T

theorem factorMat_eq_fm [CommRing R] (p : ℕ) (d : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) R)
    (f : Factor) : factorMat p d M f = fm p (M f.idx) f.dual f.twist := rfl

theorem MEq.fm [CommRing R] (p : ℕ) {n n' : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {B : Matrix (Fin n') (Fin n') R}
    (h : MEq A B) (dual : Bool) (twist : ℕ) : MEq (fm p A dual twist) (fm p B dual twist) := by
  obtain ⟨rfl, e⟩ := h
  have : B = A := by ext x y; exact e x y
  subst this
  exact MEq.refl _

/-- Corresponding factors: the same duality and twist, and matrices equal up to a cast. -/
def FacRel {d d' : ℕ → ℕ} (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) R)
    (M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) R) (f g : Factor) : Prop :=
  f.dual = g.dual ∧ f.twist = g.twist ∧ MEq (M f.idx) (M' g.idx)

theorem compMat_meq [CommRing R] (p : ℕ) {d d' : ℕ → ℕ}
    {M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) R}
    {M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) R} {c c' : Component}
    (h : List.Forall₂ (FacRel M M') c c') : MEq (compMat p d M c) (compMat p d' M' c') := by
  induction h with
  | nil => exact MEq.refl _
  | @cons f g c c' hfg _ ih =>
    obtain ⟨h1, h2, h3⟩ := hfg
    show MEq (kron (factorMat p d M f) (compMat p d M c))
      (kron (factorMat p d' M' g) (compMat p d' M' c'))
    rw [factorMat_eq_fm, factorMat_eq_fm, h1, h2]
    exact (h3.fm p _ _).kron ih

theorem shapeMat_meq [CommRing R] (p : ℕ) {d d' : ℕ → ℕ}
    {M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) R}
    {M' : (i : ℕ) → Matrix (Fin (d' i)) (Fin (d' i)) R} {Z Z' : TensorShape}
    (h : List.Forall₂ (List.Forall₂ (FacRel M M')) Z Z') :
    MEq (shapeMat p d M Z) (shapeMat p d' M' Z') := by
  induction h with
  | nil => exact MEq.refl _
  | cons hc _ ih => exact (compMat_meq p hc).blockSum ih

theorem shapeMat_meq_of_eq [CommRing R] (p : ℕ) (d : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) R)
    {Z Z' : TensorShape} (h : Z = Z') : MEq (shapeMat p d M Z) (shapeMat p d M Z') := by
  subst h
  exact MEq.refl _

/-! ### Casts of vectors and of representations -/

/-- The cast of coordinates, as a linear equivalence. -/
noncomputable def castE [CommRing R] {n n' : ℕ} (h : n = n') : (Fin n → R) ≃ₗ[R] (Fin n' → R) :=
  LinearEquiv.funCongrLeft R R (finCongr h).symm

theorem MEq.mulVec [CommRing R] {n n' : ℕ} {A : Matrix (Fin n) (Fin n) R}
    {B : Matrix (Fin n') (Fin n') R}
    (h : MEq A B) (v : Fin n → R) : B *ᵥ castE h.dim v = castE h.dim (A *ᵥ v) := by
  obtain ⟨rfl, e⟩ := h
  have : B = A := by ext x y; exact e x y
  subst this
  rfl

theorem decVec_cast {K : Type*} [CommRing K] (dec : FElt → K) {n n' : ℕ} (h : n = n')
    (v : FVec) : decVec dec n' v = castE (R := K) h (decVec dec n v) := by
  funext a
  rfl

theorem spanVecs_cast {K : Type*} [CommRing K] (dec : FElt → K) {n n' : ℕ} (h : n = n')
    (vs : List FVec) :
    spanVecs dec n' vs =
      (spanVecs dec n vs).map (castE (R := K) h : (Fin n → K) →ₗ[K] (Fin n' → K)) := by
  unfold spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (decVec_cast dec h v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, (decVec_cast dec h v)⟩

/-- A homomorphism into matrices, cast to an equal size. -/
noncomputable def castHom [CommRing R] {G : Type*} [Group G] {n n' : ℕ} (h : n = n')
    (φ : G →* Matrix (Fin n) (Fin n) R) : G →* Matrix (Fin n') (Fin n') R :=
  (Matrix.reindexAlgEquiv R R (finCongr h)).toAlgHom.toRingHom.toMonoidHom.comp φ

theorem castHom_apply [CommRing R] {G : Type*} [Group G] {n n' : ℕ} (h : n = n')
    (φ : G →* Matrix (Fin n) (Fin n) R) (g : G) (a b : Fin n') :
    castHom h φ g a b = φ g (Fin.cast h.symm a) (Fin.cast h.symm b) := rfl

theorem meq_castHom [CommRing R] {G : Type*} [Group G] {n n' : ℕ} (h : n = n')
    (φ : G →* Matrix (Fin n) (Fin n) R) (g : G) : MEq (φ g) (castHom h φ g) :=
  ⟨h, fun _ _ => rfl⟩

end GroupIso.W10DeepG2
