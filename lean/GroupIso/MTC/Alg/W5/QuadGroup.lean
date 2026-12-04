import GroupIso.MTC.Alg.W5.QuadMath
import GroupIso.Repr.PermGroup

/-!
# The affine action on diagonal forms, and matrix groups as permutation groups

Semantic side of the quadratic step of `cor:form-tuples-char2`, over a
commutative ring `K` of characteristic two.

* `blkE : Fin n × Fin r ≃ Fin (r n)`, `(l, j) ↦ l + n j`: the coordinates of `𝒟^{⊕r}`, the `j`-th
  copy of the diagonal forms in `x_1, …, x_n` occupying the coordinates `j n, …, j n + n - 1`.
* `lam U`: the linear part `U^{(2)} ⊕ ⋯ ⊕ U^{(2)}` of `β_U` (`cor:form-tuples-char2`), and `lamHom`,
  the same map as a ring homomorphism (squaring is additive in characteristic two).
* `cvec G U`: the translation part `β_U(0) = (g_j ∘ Uᵗ - g_j)_j` in diagonal coordinates,
  `(U G_j Uᵗ)_{ll} - (G_j)_{ll}`, and `cvec_mul`: it is a 1-cocycle on the matrices preserving the
  polar matrices `G_j + G_jᵗ`.
* `piHom θ`: for a numbering `θ : Fin M ≃ K^n`, the permutation representation of `GL(n, K)` on
  the numbered vectors (`prelim:matrix-to-permutation`), injective (`piHom_injective`).
* `genGroup_eq_map`, `preHom`: a group given by listed permutations that list the images of
  elements of `X` under an injective homomorphism is the image of the subgroup they generate, and
  its inverse homomorphism.
-/

namespace GroupIso.W5MTC

open Matrix

section Lam

variable {K : Type*} [CommRing K] {n r : ℕ}

/-- The coordinates of `𝒟^{⊕r}`: `(l, j) ↦ l + n j`. -/
def blkE : Fin n × Fin r ≃ Fin (r * n) := (Equiv.prodComm _ _).trans finProdFinEquiv

theorem blkE_symm_apply (s : Fin (r * n)) : blkE.symm s = (s.modNat, s.divNat) := by
  simp [blkE, finProdFinEquiv_symm_apply]

/-- The matrix `U^{(2)}` of squared entries. -/
def sqMat (U : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K := U.map (· ^ 2)

/-- The linear part `U^{(2)} ⊕ ⋯ ⊕ U^{(2)}` on `𝒟^{⊕r}`. -/
def lam (r : ℕ) (U : Matrix (Fin n) (Fin n) K) : Matrix (Fin (r * n)) (Fin (r * n)) K :=
  Matrix.reindex blkE blkE (blockDiagonal fun _ : Fin r => sqMat U)

theorem lam_apply (U : Matrix (Fin n) (Fin n) K) (i s : Fin (r * n)) :
    lam r U i s = if i.divNat = s.divNat then U i.modNat s.modNat ^ 2 else 0 := by
  simp [lam, reindex_apply, blkE_symm_apply, blockDiagonal_apply, sqMat]

theorem lam_blkE (U : Matrix (Fin n) (Fin n) K) (l l' : Fin n) (j j' : Fin r) :
    lam r U (blkE (l, j)) (blkE (l', j')) = if j = j' then U l l' ^ 2 else 0 := by
  simp [lam, reindex_apply, blockDiagonal_apply, sqMat]

theorem lam_mulVec_blkE (U : Matrix (Fin n) (Fin n) K) (v : Fin (r * n) → K) (l : Fin n)
    (j : Fin r) : (lam r U *ᵥ v) (blkE (l, j)) = ∑ l', U l l' ^ 2 * v (blkE (l', j)) := by
  simp only [mulVec, dotProduct]
  rw [← (blkE (n := n) (r := r)).sum_comp (fun s => lam r U (blkE (l, j)) s * v s),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun (l' : Fin n) _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [lam_blkE, ite_eq_left rfl]
  · intro j' _ hj'
    rw [lam_blkE, ite_eq_right (Ne.symm hj'), zero_mul]
  · simp

variable [CharP K 2]

/-- `lam` as a ring homomorphism, in characteristic two. -/
noncomputable def lamHom (r : ℕ) :
    Matrix (Fin n) (Fin n) K →+* Matrix (Fin (r * n)) (Fin (r * n)) K :=
  haveI : ExpChar K 2 := ExpChar.prime Nat.prime_two
  (Matrix.reindexAlgEquiv K K blkE).toRingEquiv.toRingHom.comp
    ((blockDiagonalRingHom (Fin n) (Fin r) K).comp
      ((Pi.constRingHom (Fin r) (Matrix (Fin n) (Fin n) K)).comp (frobenius K 2).mapMatrix))

theorem lamHom_apply (U : Matrix (Fin n) (Fin n) K) : lamHom r U = lam r U := by
  have : ExpChar K 2 := ExpChar.prime Nat.prime_two
  show Matrix.reindexAlgEquiv K K blkE (blockDiagonal fun _ => (frobenius K 2).mapMatrix U) = _
  rw [lam, Matrix.coe_reindexAlgEquiv]
  congr 2

end Lam

section Cocycle

variable {K : Type*} [CommRing K] {n r : ℕ}

/-- The translation part `β_U(0) = (g_j ∘ Uᵗ - g_j)_j` in diagonal coordinates:
`(U G_j Uᵗ)_{ll} - (G_j)_{ll}` at `blkE (l, j)`. -/
def cvec (G : Fin r → Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin n) K) :
    Fin (r * n) → K := fun s =>
  (U * G (blkE.symm s).2 * Uᵀ) (blkE.symm s).1 (blkE.symm s).1 - G (blkE.symm s).2 (blkE.symm s).1
    (blkE.symm s).1

theorem cvec_blkE (G : Fin r → Matrix (Fin n) (Fin n) K) (U : Matrix (Fin n) (Fin n) K)
    (l : Fin n) (j : Fin r) : cvec G U (blkE (l, j)) = (U * G j * Uᵀ) l l - G j l l := by
  simp [cvec]

/-- **The cocycle identity** `β_{UV}(0) = β_U(0) + U^{(2)} β_V(0)`, when `V` preserves the polar
matrices. -/
theorem cvec_mul (G : Fin r → Matrix (Fin n) (Fin n) K) (U V : Matrix (Fin n) (Fin n) K)
    (hV : ∀ j, V * (G j + (G j)ᵀ) * Vᵀ = G j + (G j)ᵀ) :
    cvec G (U * V) = cvec G U + lam r U *ᵥ cvec G V := by
  funext s
  obtain ⟨⟨l, j⟩, rfl⟩ := blkE.surjective s
  rw [Pi.add_apply, lam_mulVec_blkE, cvec_blkE, cvec_blkE]
  simp only [cvec_blkE]
  have hP : V * G j * Vᵀ + (V * G j * Vᵀ)ᵀ = G j + (G j)ᵀ := by rw [polar_conj, hV]
  have h := diag_conj_sub hP U l
  rw [show U * V * G j * (U * V)ᵀ = U * (V * G j * Vᵀ) * Uᵀ by
    rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]]
  rw [show ∑ l', U l l' ^ 2 * ((V * G j * Vᵀ) l' l' - G j l' l') =
    (U * (V * G j * Vᵀ) * Uᵀ) l l - (U * G j * Uᵀ) l l from h.symm]
  ring

end Cocycle

section Perm

variable {K : Type*} [CommRing K] {n M : ℕ}

/-- `v ↦ U v` as a permutation of `K^n`. -/
def mulVecPerm (U : GL (Fin n) K) : Equiv.Perm (Fin n → K) where
  toFun v := (U : Matrix (Fin n) (Fin n) K) *ᵥ v
  invFun v := (↑U⁻¹ : Matrix (Fin n) (Fin n) K) *ᵥ v
  left_inv v := by simp [mulVec_mulVec]
  right_inv v := by simp [mulVec_mulVec]

/-- The permutation representation of `GL(n, K)` on the vectors numbered by `θ`. -/
def piHom (θ : Fin M ≃ (Fin n → K)) : GL (Fin n) K →* Equiv.Perm (Fin M) where
  toFun U := θ.trans ((mulVecPerm U).trans θ.symm)
  map_one' := by ext i; simp [mulVecPerm]
  map_mul' U V := by ext i; simp [mulVecPerm, mulVec_mulVec]

theorem piHom_apply (θ : Fin M ≃ (Fin n → K)) (U : GL (Fin n) K) (i : Fin M) :
    piHom θ U i = θ.symm ((U : Matrix (Fin n) (Fin n) K) *ᵥ θ i) := rfl

theorem piHom_injective (θ : Fin M ≃ (Fin n → K)) : Function.Injective (piHom θ) := by
  intro U V h
  ext i j
  have := congrArg (fun σ => θ (σ (θ.symm (Pi.single j 1)))) h
  simp only [piHom_apply, Equiv.apply_symm_apply, mulVec_single_one] at this
  exact congrFun this i

end Perm

section Gen

variable {m : ℕ} {X : Type*} [Group X]

theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- A group given by listed permutations of elements `xs` under `ι` is the image of the subgroup
the elements generate. -/
theorem genGroup_eq_map {ι : X →* Equiv.Perm (Fin m)} {ls : List (List ℕ)} {xs : List X}
    (h : List.Forall₂ (fun l x => PermRep m l (ι x)) ls xs) :
    genGroup m ls = (Subgroup.closure {x | x ∈ xs}).map ι := by
  rw [MonoidHom.map_closure, genGroup]
  congr 1
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨l, hl, hσ⟩
    obtain ⟨x, hx, hlx⟩ := forall₂_mem_left h hl
    exact ⟨x, hx, hlx.unique hσ⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨l, hl, hlx⟩ := forall₂_mem_right h hx
    exact ⟨l, hl, hlx⟩

variable {Y : Type*} [Group Y]

/-- The inverse of an injective homomorphism on a subgroup `L = ι(S)`. -/
noncomputable def preHom {ι : X →* Y} (hι : Function.Injective ι) (S : Subgroup X)
    {L : Subgroup Y} (hL : L = S.map ι) : L →* S :=
  (S.equivMapOfInjective ι hι).symm.toMonoidHom.comp (Subgroup.inclusion hL.le)

theorem preHom_spec {ι : X →* Y} (hι : Function.Injective ι) (S : Subgroup X) {L : Subgroup Y}
    (hL : L = S.map ι) (y : L) : ι (preHom hι S hL y) = y := by
  have := (S.equivMapOfInjective ι hι).apply_symm_apply (Subgroup.inclusion hL.le y)
  exact congrArg Subtype.val this

theorem preHom_apply {ι : X →* Y} (hι : Function.Injective ι) (S : Subgroup X) {L : Subgroup Y}
    (hL : L = S.map ι) {x : X} (h : ι x ∈ L) : (preHom hι S hL ⟨ι x, h⟩ : X) = x :=
  hι (preHom_spec hι S hL ⟨ι x, h⟩)

end Gen

end GroupIso.W5MTC
