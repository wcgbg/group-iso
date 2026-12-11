import GroupIso.Classical.W23DV.Cat

/-!
# Separating the blocks of `Λ²(U₁ ⊕ U₂ ⊕ U₃)` (wave 23, key DV)

Proof of display (tensor:sp-functor), `tensor:sp-cubic-cohomology`, first part: the reduction of
`Ext¹(K[Λ²], I_a ⊗ I_b ⊗ I_c)` to functors in nine variables, one for each block position.

* `twTm var tw`: `⊗_p I_{tw p}` in several variables (the factor in position `p` uses the variable
  `var p`).
* `S9`: the set-valued functor in nine variables `V = (V_{i s})` (variable `i`, slot `s`) given by
  the blocks of an alternating matrix: a diagonal block `Λ²V_{a a}` for each `a` and an
  off-diagonal block `V_{a b} ⊗ V_{b a}` for each `a < b`. With every slot of variable `i` equal to
  `U_i`, this is `Λ²(U₁ ⊕ U₂ ⊕ U₃)` (`altSumBij`).
* `ext_nine`: `Ext¹_𝓕(K[Λ²], I_a ⊗ I_b ⊗ I_c) ≅ Ext¹(K[S9], (I_a ⊠ I_b ⊠ I_c) ∘ ⊕_slots)`, by the
  sum–diagonal adjunction twice (`tensor:sp-cubic-cohomology`) and the block decomposition.
-/

namespace GroupIso.W23DV

open CategoryTheory

variable {K : Type} [Field K]

section TwM

variable [CharP K 2]

/-- Twisted Kronecker product of a family of matrices. -/
def twEntM {ι : Type} [Fintype ι] (tw : ι → ℕ) {α β : ι → Type} (f : ∀ p, Matrix (β p) (α p) K) :
    Matrix (∀ p, β p) (∀ p, α p) K :=
  Matrix.of fun y x => ∏ p, f p (y p) (x p) ^ 2 ^ tw p

omit [CharP K 2] in
theorem twEntM_one {ι : Type} [Fintype ι] (tw : ι → ℕ) {α : ι → Type} [∀ p, DecidableEq (α p)] :
    twEntM tw (fun p => (1 : Matrix (α p) (α p) K)) = 1 := by
  ext y x
  simp only [twEntM, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · simp only [h, ite_false]
    obtain ⟨p, hp⟩ : ∃ p, y p ≠ x p := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])

theorem twEntM_mul {ι : Type} [Fintype ι] [DecidableEq ι] (tw : ι → ℕ) {α β γ : ι → Type}
    [∀ p, Fintype (β p)] (g : ∀ p, Matrix (γ p) (β p) K) (f : ∀ p, Matrix (β p) (α p) K) :
    twEntM tw (fun p => g p * f p) = twEntM tw g * twEntM tw f := by
  ext y x
  simp only [twEntM, Matrix.of_apply, Matrix.mul_apply]
  have h1 : ∀ p, (∑ z, g p (y p) z * f p z (x p)) ^ 2 ^ tw p =
      ∑ z, g p (y p) z ^ 2 ^ tw p * f p z (x p) ^ 2 ^ tw p := by
    intro p
    have := map_sum (iterateFrobenius K 2 (tw p)) (fun z => g p (y p) z * f p z (x p)) Finset.univ
    simp only [map_mul, iterateFrobenius_def] at this
    exact this
  simp only [h1]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

/-- `⊗_p I_{tw p}` in several variables: position `p` uses the variable `var p`. -/
noncomputable def twTm {I : Type} {r : ℕ} (var : Fin r → I) (tw : Fin r → ℕ) :
    KFun K (I → FinV K) where
  obj V := (∀ p : Fin r, (V (var p)).α) → K
  map f := Matrix.mulVecLin (twEntM tw fun p => FinV.mat (f (var p)))
  map_id V := by
    show Matrix.mulVecLin (twEntM tw fun p => (1 : Matrix (V (var p)).α (V (var p)).α K)) = _
    rw [twEntM_one]
    exact Matrix.mulVecLin_one
  map_comp f g := by
    show Matrix.mulVecLin (twEntM tw fun p => FinV.mat (g (var p)) * FinV.mat (f (var p))) = _
    rw [twEntM_mul, Matrix.mulVecLin_mul]

end TwM

section S9

@[simp] theorem pi2_comp_apply {I J : Type} {X Y Z : I → J → FinV K} (f : X ⟶ Y) (g : Y ⟶ Z)
    (i : I) (j : J) : (f ≫ g) i j = f i j ≫ g i j := rfl

@[simp] theorem pi2_id_apply {I J : Type} (X : I → J → FinV K) (i : I) (j : J) :
    (𝟙 X : X ⟶ X) i j = 𝟙 (X i j) := rfl

/-- Off-diagonal block positions `a < b`. -/
abbrev Edge : Type := {e : Fin 3 × Fin 3 // e.1 < e.2}

/-- Values of `S9`: a diagonal alternating block for each `a` and an off-diagonal block for each
`a < b`. -/
abbrev S9obj (V : Fin 3 → Fin 3 → FinV K) : Type :=
  (∀ a : Fin 3, {M : Matrix (V a a).α (V a a).α K // IsAltMat K M}) ×
    (∀ e : Edge, Matrix (V e.1.1 e.1.2).α (V e.1.2 e.1.1).α K)

variable (K) in
/-- The blocks of an alternating matrix as a set-valued functor in nine variables. -/
def S9 : SFun (Fin 3 → Fin 3 → FinV K) where
  obj := S9obj
  map f M := (fun a => ⟨FinV.mat (f a a) * (M.1 a).1 * (FinV.mat (f a a)).transpose,
      isAltMat_conj (M.1 a).2 _⟩,
    fun e => FinV.mat (f e.1.1 e.1.2) * M.2 e * (FinV.mat (f e.1.2 e.1.1)).transpose)
  map_id V M := by
    ext a i j
    · simp [pi2_id_apply, FinV.id_mat]
    · simp [pi2_id_apply, FinV.id_mat]
  map_comp f g M := by
    ext a i j
    · simp only [pi2_comp_apply, FinV.comp_mat, Matrix.transpose_mul, Matrix.mul_assoc]
    · simp only [pi2_comp_apply, FinV.comp_mat, Matrix.transpose_mul, Matrix.mul_assoc]

theorem S9_map_fst {V W : Fin 3 → Fin 3 → FinV K} (f : V ⟶ W) (M : (S9 K).obj V) (a : Fin 3) :
    (((S9 K).map f M).1 a).1 = FinV.mat (f a a) * (M.1 a).1 * (FinV.mat (f a a)).transpose := rfl

theorem S9_map_snd {V W : Fin 3 → Fin 3 → FinV K} (f : V ⟶ W) (M : (S9 K).obj V) (e : Edge) :
    ((S9 K).map f M).2 e =
      FinV.mat (f e.1.1 e.1.2) * M.2 e * (FinV.mat (f e.1.2 e.1.1)).transpose := rfl

end S9

section Lin

variable {D : Type*} [Category D]

/-- Precomposition of a set-valued functor with a functor. -/
@[reducible] def SFun.comp {D' : Type*} [Category D'] (S : SFun D) (F : D' ⥤ D) : SFun D' where
  obj d := S.obj (F.obj d)
  map f := S.map (F.map f)
  map_id d x := by rw [F.map_id, S.map_id]
  map_comp f g x := by rw [F.map_comp, S.map_comp]

/-- A natural bijection of set-valued functors. -/
structure SBij (S S' : SFun D) where
  /-- Components. -/
  e : ∀ d, S.obj d ≃ S'.obj d
  nat : ∀ {d d' : D} (f : d ⟶ d') (x : S.obj d), S'.map f (e d x) = e d' (S.map f x)

/-- A natural bijection gives a natural isomorphism of linearizations. -/
noncomputable def SBij.linIso {S S' : SFun D} (b : SBij S S') : NatIso (S.lin K) (S'.lin K) where
  hom := ⟨fun d => Finsupp.lmapDomain K K (b.e d), fun {d d'} f => by
    show Finsupp.lmapDomain K K (S'.map f) ∘ₗ Finsupp.lmapDomain K K (b.e d) =
      Finsupp.lmapDomain K K (b.e d') ∘ₗ Finsupp.lmapDomain K K (S.map f)
    rw [← Finsupp.lmapDomain_comp, ← Finsupp.lmapDomain_comp]
    congr 1
    funext x
    exact b.nat f x⟩
  inv := ⟨fun d => Finsupp.lmapDomain K K (b.e d).symm, fun {d d'} f => by
    show Finsupp.lmapDomain K K (S.map f) ∘ₗ Finsupp.lmapDomain K K (b.e d).symm =
      Finsupp.lmapDomain K K (b.e d').symm ∘ₗ Finsupp.lmapDomain K K (S'.map f)
    rw [← Finsupp.lmapDomain_comp, ← Finsupp.lmapDomain_comp]
    congr 1
    funext x
    apply (b.e d').injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [← b.nat f, Equiv.apply_symm_apply]⟩
  hom_inv d x := by
    show Finsupp.mapDomain (b.e d).symm (Finsupp.mapDomain (b.e d) x) = x
    rw [← Finsupp.mapDomain_comp]
    simp
  inv_hom d x := by
    show Finsupp.mapDomain (b.e d) (Finsupp.mapDomain (b.e d).symm x) = x
    rw [← Finsupp.mapDomain_comp]
    simp

end Lin

section Blocks

variable {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {U : ι → Type} [∀ a, Fintype (U a)]
  [∀ a, DecidableEq (U a)]

/-- The block `(a, b)` of a matrix indexed by a `Σ`-type. -/
def blk (N : Matrix (Σ a, U a) (Σ a, U a) K) (a b : ι) : Matrix (U a) (U b) K :=
  Matrix.of fun x y => N ⟨a, x⟩ ⟨b, y⟩

/-- An alternating matrix from its diagonal blocks and its blocks above the diagonal. -/
def bld (D : ∀ a, Matrix (U a) (U a) K)
    (E : ∀ e : {e : ι × ι // e.1 < e.2}, Matrix (U e.1.1) (U e.1.2) K) :
    Matrix (Σ a, U a) (Σ a, U a) K :=
  Matrix.blockDiagonal' D + Matrix.of fun p q =>
    if h : p.1 < q.1 then E ⟨(p.1, q.1), h⟩ p.2 q.2
    else if h' : q.1 < p.1 then -E ⟨(q.1, p.1), h'⟩ q.2 p.2 else 0

omit [Fintype ι] [(a : ι) → Fintype (U a)] [(a : ι) → DecidableEq (U a)] in
theorem blk_bld_diag (D : ∀ a, Matrix (U a) (U a) K) (E) (a : ι) : blk (bld D E) a a = D a := by
  ext x y
  simp [blk, bld, Matrix.blockDiagonal'_apply_eq]

omit [Fintype ι] [(a : ι) → Fintype (U a)] [(a : ι) → DecidableEq (U a)] in
theorem blk_bld_lt (D : ∀ a, Matrix (U a) (U a) K) (E) (e : {e : ι × ι // e.1 < e.2}) :
    blk (bld D E) e.1.1 e.1.2 = E e := by
  ext x y
  simp [blk, bld, Matrix.blockDiagonal'_apply, e.2, ne_of_lt e.2]

omit [Fintype ι] [(a : ι) → Fintype (U a)] [(a : ι) → DecidableEq (U a)] in
theorem isAlt_bld {D : ∀ a, Matrix (U a) (U a) K} (hD : ∀ a, IsAltMat K (D a)) (E) :
    IsAltMat K (bld D E) := by
  refine ⟨fun ⟨a, x⟩ ⟨b, y⟩ => ?_, fun ⟨a, x⟩ => ?_⟩
  · simp only [bld, Matrix.add_apply, Matrix.of_apply]
    rcases lt_trichotomy a b with h | rfl | h
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_lt h).symm,
        Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_lt h)]
      simp [h, not_lt.2 h.le]
    · simp [Matrix.blockDiagonal'_apply_eq, (hD a).1 x y]
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_lt h),
        Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_lt h).symm]
      simp [h, not_lt.2 h.le]
  · simp [bld, Matrix.blockDiagonal'_apply_eq, (hD a).2 x]

omit [Fintype ι] [(a : ι) → Fintype (U a)] [(a : ι) → DecidableEq (U a)] in
theorem bld_blk {N : Matrix (Σ a, U a) (Σ a, U a) K} (hN : IsAltMat K N) :
    bld (fun a => blk N a a) (fun e => blk N e.1.1 e.1.2) = N := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [bld, Matrix.add_apply, Matrix.of_apply, blk]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_lt h)]
    simp [h]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ (ne_of_lt h).symm]
    simp [h, not_lt.2 h.le, ← hN.1]

omit [LinearOrder ι] [(a : ι) → DecidableEq (U a)] in
theorem bd_mul_apply {V : ι → Type} [∀ a, Fintype (V a)] {β : Type} (f : ∀ a, Matrix (V a) (U a) K)
    (M : Matrix (Σ a, U a) β K) (a : ι) (x : V a) (q : β) :
    (Matrix.blockDiagonal' f * M) ⟨a, x⟩ q = ∑ z, f a x z * M ⟨a, z⟩ q := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single a]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro c _ hc
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hc), zero_mul]
  · simp

omit [LinearOrder ι] [(a : ι) → DecidableEq (U a)] in
theorem mul_bdT_apply {V : ι → Type} [∀ a, Fintype (V a)] {β : Type}
    (f : ∀ a, Matrix (V a) (U a) K) (M : Matrix β (Σ a, U a) K) (p : β) (b : ι) (y : V b) :
    (M * (Matrix.blockDiagonal' f).transpose) p ⟨b, y⟩ = ∑ w, M p ⟨b, w⟩ * f b y w := by
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single b]
  · simp [Matrix.blockDiagonal'_apply_eq]
  · intro c _ hc
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [Matrix.transpose_apply, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hc), mul_zero]
  · simp

omit [LinearOrder ι] [∀ a, DecidableEq (U a)] in
theorem blk_conj {V : ι → Type} [∀ a, Fintype (V a)] (f : ∀ a, Matrix (V a) (U a) K)
    (N : Matrix (Σ a, U a) (Σ a, U a) K) (a b : ι) :
    blk (Matrix.blockDiagonal' f * N * (Matrix.blockDiagonal' f).transpose) a b =
      f a * blk N a b * (f b).transpose := by
  ext x y
  simp only [blk, Matrix.of_apply]
  rw [Matrix.mul_assoc, bd_mul_apply]
  simp_rw [mul_bdT_apply]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] [∀ a, Fintype (U a)] [∀ a, DecidableEq (U a)] in
theorem isAlt_blk {N : Matrix (Σ a, U a) (Σ a, U a) K} (hN : IsAltMat K N) (a : ι) :
    IsAltMat K (blk N a a) := ⟨fun _ _ => hN.1 _ _, fun _ => hN.2 _⟩

end Blocks

section Nine

/-- `Λ²(U₁ ⊕ U₂ ⊕ U₃)` is the block functor `S9` with every slot of variable `i` equal to `U_i`. -/
noncomputable def altSumBij :
    SBij ((altS K).comp (sumF (Fin 3))) ((S9 K).comp (ptF (Fin 3) (diagF (Fin 3)))) where
  e U :=
    { toFun := fun N => (fun a => ⟨blk N.1 a a, isAlt_blk N.2 a⟩, fun e => blk N.1 e.1.1 e.1.2)
      invFun := fun M => ⟨bld (fun a => (M.1 a).1) M.2, isAlt_bld (fun a => (M.1 a).2) M.2⟩
      left_inv := fun N => Subtype.ext (bld_blk N.2)
      right_inv := fun M => by
        refine Prod.ext (funext fun a => Subtype.ext ?_) (funext fun e => ?_)
        · exact blk_bld_diag (fun a => (M.1 a).1) M.2 a
        · exact blk_bld_lt (fun a => (M.1 a).1) M.2 e }
  nat {U U'} f N := by
    refine Prod.ext (funext fun a => Subtype.ext ?_) (funext fun a => ?_)
    · ext x y
      exact (congrFun (congrFun (blk_conj (fun a => FinV.mat (f a)) N.1 a a) x) y).symm
    · ext x y
      exact (congrFun (congrFun (blk_conj (fun a => FinV.mat (f a)) N.1 a.1.1 a.1.2) x) y).symm

variable [CharP K 2]

/-- The target in nine variables: `(I_a ⊠ I_b ⊠ I_c) ∘ ⊕_slots`. -/
noncomputable abbrev Y9 (tw : Fin 3 → ℕ) : KFun K (Fin 3 → Fin 3 → FinV K) :=
  (twTm (id : Fin 3 → Fin 3) tw).comp (ptF (Fin 3) (sumF (Fin 3)))

/-- **Reduction to nine variables** (`tensor:sp-cubic-cohomology`). -/
noncomputable def extNine (tw : Fin 3 → ℕ) :
    Ext1 (altA K) (twT K tw) ≃ₗ[K] Ext1 ((S9 K).lin K) (Y9 tw) :=
  (extAdj (diagSumAdj (Fin 3)) (altA K) (twTm (id : Fin 3 → Fin 3) tw)).symm ≪≫ₗ
    extSrc (altSumBij.linIso (K := K)) _ ≪≫ₗ
    extAdj (ptAdj (Fin 3) (sumDiagAdj (Fin 3))) ((S9 K).lin K) (twTm (id : Fin 3 → Fin 3) tw)

end Nine

end GroupIso.W23DV
