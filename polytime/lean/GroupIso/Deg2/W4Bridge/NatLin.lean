import GroupIso.Deg2.W4Bridge.NatAlg
import GroupIso.MatrixGroup.Alg.HomogLists

/-!
# The natural modules of a classical core: linear algebra of the decomposition

Facts used by the correctness of `nmAlg` (`Deg2/W4Bridge/NatSpec.lean`; `thm:deg3`, `group:finding-the-socle`). Not a numbered environment; all proved.

* `colM a b`: the `a × |b|` matrix with the listed columns `b`; `exists_leftInv`: a left inverse
  when the columns are independent.
* `restrictHom`: the action of a group on an invariant span with independent columns, in the
  basis of the columns (`colM_mul_restrictHom`); `matOn_eq_restrictHom`: `matOn` computes it on
  the generators.
* `ginv_iff_invariant_gen`: invariance under the generator matrices is invariance under the
  generated permutation group.
* `wf_matOn`: `matOn` returns well-formed matrices.
* `blkOf_*`: the summands of a decomposition (`GroupIsoSec.ModAlg.decomp`) have independent
  columns, span simple submodules, span everything together, and have dimensions adding up to
  the dimension of the space.
-/

namespace GroupIso.W4Bridge

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg Matrix Module

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### Columns -/

/-- The matrix with the listed columns. -/
noncomputable abbrev colM (p a : ℕ) (b : List FVec) : Matrix (Fin a) (Fin b.length) (ZMod p) :=
  decMat (decFp p) a b.length (colsMatR a b)

theorem colM_mulVec (a : ℕ) (b : List FVec) (y : Fin b.length → ZMod p) :
    colM p a b *ᵥ y = ∑ t, y t • V[a] b[t] :=
  decMat_colsMatR a b y

theorem range_colM (a : ℕ) (b : List FVec) :
    LinearMap.range (Matrix.mulVecLin (colM p a b)) = spanVecs (decFp p) a b := by
  rw [spanVecs_eq_span_range]
  ext v
  rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (colM_mulVec a b y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, colM_mulVec a b y⟩

theorem colM_injective {a : ℕ} {b : List FVec}
    (hb : LinearIndependent (ZMod p) fun t : Fin b.length => V[a] b[t]) :
    Function.Injective (Matrix.mulVecLin (colM p a b)) := by
  intro y y' h
  have := (Fintype.linearIndependent_iff.1 hb) (y - y') (by
    simp only [Matrix.mulVecLin_apply, colM_mulVec] at h
    simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  funext i
  exact sub_eq_zero.1 (this i)

/-- A left inverse of a matrix with independent columns. -/
theorem exists_leftInv {a : ℕ} {b : List FVec}
    (hb : LinearIndependent (ZMod p) fun t : Fin b.length => V[a] b[t]) :
    ∃ L : Matrix (Fin b.length) (Fin a) (ZMod p), L * colM p a b = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.mulVecLin (colM p a b))
    (LinearMap.ker_eq_bot.2 (colM_injective hb))
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  rw [← LinearMap.toMatrix'_toLin' (colM p a b), ← LinearMap.toMatrix'_comp]
  rw [show g.comp (Matrix.toLin' (colM p a b)) = LinearMap.id from hg]
  exact LinearMap.toMatrix'_id

/-! ### Restriction to an invariant span -/

section Restrict

variable {G : Type*} [Monoid G] {a n : ℕ}

/-- The matrices of `θ g` on the span of the columns of `C`, through a left inverse `L`. -/
def restrictHom (θ : G →* Matrix (Fin a) (Fin a) (ZMod p)) (C : Matrix (Fin a) (Fin n) (ZMod p))
    (L : Matrix (Fin n) (Fin a) (ZMod p)) (hLC : L * C = 1)
    (hinv : ∀ g, ∃ N, θ g * C = C * N) : G →* Matrix (Fin n) (Fin n) (ZMod p) where
  toFun g := L * θ g * C
  map_one' := by simp [hLC]
  map_mul' g h := by
    obtain ⟨N, hN⟩ := hinv h
    show L * θ (g * h) * C = (L * θ g * C) * (L * θ h * C)
    rw [map_mul]
    have e1 : L * (θ g * θ h) * C = L * θ g * (C * N) := by
      rw [← hN]; simp only [Matrix.mul_assoc]
    have e2 : L * θ h * C = N := by
      rw [Matrix.mul_assoc, hN, ← Matrix.mul_assoc, hLC, Matrix.one_mul]
    rw [e1, e2]
    simp only [Matrix.mul_assoc]

theorem colM_mul_restrictHom (θ : G →* Matrix (Fin a) (Fin a) (ZMod p))
    (C : Matrix (Fin a) (Fin n) (ZMod p)) (L : Matrix (Fin n) (Fin a) (ZMod p)) (hLC : L * C = 1)
    (hinv : ∀ g, ∃ N, θ g * C = C * N) (g : G) :
    C * restrictHom θ C L hLC hinv g = θ g * C := by
  obtain ⟨N, hN⟩ := hinv g
  show C * (L * θ g * C) = θ g * C
  have e2 : L * θ g * C = N := by
    rw [Matrix.mul_assoc, hN, ← Matrix.mul_assoc, hLC, Matrix.one_mul]
  rw [e2, hN]

/-- The restriction is determined by the intertwining relation. -/
theorem restrictHom_eq_of {θ : G →* Matrix (Fin a) (Fin a) (ZMod p)}
    {C : Matrix (Fin a) (Fin n) (ZMod p)} {L : Matrix (Fin n) (Fin a) (ZMod p)} {hLC : L * C = 1}
    {hinv : ∀ g, ∃ N, θ g * C = C * N} {g : G} {N : Matrix (Fin n) (Fin n) (ZMod p)}
    (h : C * N = θ g * C) : restrictHom θ C L hLC hinv g = N := by
  show L * θ g * C = N
  rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hLC, Matrix.one_mul]

/-- Invariance of the span of the columns gives the intertwining matrices. -/
theorem exists_intertwine {A : Matrix (Fin a) (Fin a) (ZMod p)} {b : List FVec}
    (h : ∀ x ∈ spanVecs (decFp p) a b, A *ᵥ x ∈ spanVecs (decFp p) a b) :
    ∃ N, A * colM p a b = colM p a b * N := by
  have hcol : ∀ j : Fin b.length, ∃ y, colM p a b *ᵥ y = A *ᵥ (colM p a b *ᵥ Pi.single j 1) := by
    intro j
    have hm : A *ᵥ (colM p a b *ᵥ Pi.single j 1) ∈ spanVecs (decFp p) a b :=
      h _ (by rw [← range_colM]; exact ⟨_, rfl⟩)
    rw [← range_colM] at hm
    obtain ⟨y, hy⟩ := hm
    exact ⟨y, hy⟩
  choose Y hY using hcol
  refine ⟨Matrix.of fun i j => Y j i, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hY j]
  congr 1
  funext i
  simp [Matrix.mulVec_single]

/-- **`matOn` computes the restriction** on a generator. -/
theorem matOn_eq_restrictHom {θ : G →* Matrix (Fin a) (Fin a) (ZMod p)} {b : List FVec}
    {L : Matrix (Fin b.length) (Fin a) (ZMod p)} {hLC : L * colM p a b = 1}
    {hinv : ∀ g, ∃ N, θ g * colM p a b = colM p a b * N} {g : G} {s : FMat}
    (hs : decMat (decFp p) a a s = θ g)
    (hspan : ∀ x ∈ spanVecs (decFp p) a b, θ g *ᵥ x ∈ spanVecs (decFp p) a b) :
    decMat (decFp p) b.length b.length (matOn p a b s) = restrictHom θ _ L hLC hinv g := by
  symm
  refine restrictHom_eq_of ?_
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← basisMap_eq, ← basisMap_eq]
  rw [matOn_spec (d := a) s (by rw [hs]; exact hspan), hs]

end Restrict

/-! ### Invariance under generators -/

/-- **Invariance under the generator matrices** is invariance under the generated permutation
group (a subset of a finite group closed under products is closed under inverses). -/
theorem ginv_iff_invariant_gen {m a : ℕ} {gs : List (List ℕ)}
    (θ : genGroup m gs →* Matrix (Fin a) (Fin a) (ZMod p)) {mats : List FMat}
    (hlen : mats.length = gs.length)
    (hθ : ∀ (j : ℕ) (hj : j < gs.length) (σ : Equiv.Perm (Fin m)) (hσ : PermRep m gs[j] σ),
      decMat (decFp p) a a (mats.getD j []) =
        θ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩)
    (hgs : PermsOK m gs) (W : Submodule (ZMod p) (Fin a → ZMod p)) :
    GInv (p := p) a mats W ↔ Invariant θ W := by
  constructor
  · intro hW q
    obtain ⟨σ, hσ⟩ := q
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨l, hl, hxl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
      intro w hw
      have h := hθ j hj x hxl
      have hj' : j < mats.length := hlen ▸ hj
      rw [List.getD_eq_getElem _ _ hj'] at h
      rw [← h]
      exact hW _ (List.getElem_mem hj') w hw
    | one =>
      intro w hw
      have e : (⟨1, Subgroup.one_mem _⟩ : genGroup m gs) = 1 := rfl
      rw [e, map_one, Matrix.one_mulVec]; exact hw
    | mul x y hx hy ihx ihy =>
      intro w hw
      have e := map_mul θ ⟨x, hx⟩ ⟨y, hy⟩
      have e' : (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : genGroup m gs) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [e', e, ← Matrix.mulVec_mulVec]
      exact ihx _ (ihy w hw)
    | inv x hx ih =>
      have e' : (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : genGroup m gs) = (⟨x, hx⟩ : genGroup m gs)⁻¹ := rfl
      rw [e']
      exact stab_inv θ W ⟨x, hx⟩ ih
  · intro hW M hM w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hM
    have hj' : j < gs.length := hlen ▸ hj
    obtain ⟨σ, hσ⟩ := hgs _ (List.getElem_mem hj')
    have h := hθ j hj' σ hσ
    rw [List.getD_eq_getElem _ _ hj] at h
    rw [h]
    exact hW _ w hw

/-! ### Well-formedness of `matOn` -/

omit [Fact p.Prime] in
theorem wf_colsToMat {n : ℕ} {cols : List FVec}
    (h : ∀ j < n, ∀ i < n, velt (cols.getD j []) i < p) :
    WellFormedMat p 1 n n (colsToMat n cols) := by
  refine ⟨by simp [colsToMat], fun r hr => ?_⟩
  simp only [colsToMat, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  refine ⟨rfl, fun x hx => ?_⟩
  rw [List.mem_singleton] at hx
  subst hx
  exact h j hj i hi

/-- **`matOn` returns well-formed matrices.** -/
theorem wf_matOn (hp : 0 < p) (d : ℕ) (b : List FVec) (s : FMat) :
    WellFormedMat p 1 b.length b.length (matOn p d b s) := by
  unfold matOn
  refine wf_colsToMat fun j hj i hi => ?_
  rw [getD_map_range _ _ _ hj]
  cases hs : FpLA.solve p d b.length (colsMatR d b) (mulVecF p d s (b.getD j [])) with
  | none => simp [velt, hp]
  | some x =>
    simp only [Option.getD_some]
    exact velt_lt_of_wf (FpLA.solve_some hs).2 hi

/-! ### The summands of a decomposition -/

section Blocks

omit [Fact p.Prime] in
theorem sum_range_ite_eq (x : ℕ) : ∀ n, ((List.range n).map fun j => if x = j then 1 else 0).sum =
    if x < n then 1 else 0
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_ite_eq x n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    split_ifs <;> omega

omit [Fact p.Prime] in
theorem sum_length_filter (f : ℕ → ℕ) (n : ℕ) :
    ∀ l : List ℕ, (∀ t ∈ l, f t < n) →
      ((List.range n).map fun j => (l.filter fun t => f t == j).length).sum = l.length
  | [], _ => by simp
  | t :: l, h => by
    have ih := sum_length_filter f n l fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
    have e : (fun j => ((t :: l).filter fun t => f t == j).length) =
        fun j => (if f t = j then 1 else 0) + (l.filter fun t => f t == j).length := by
      funext j
      by_cases hj : f t = j
      · simp [hj]; omega
      · simp [hj]
    have ht := h t (List.mem_cons_self ..)
    rw [e, List.sum_map_add, ih, sum_range_ite_eq, List.length_cons]
    simp [ht]
    omega

/-- The indices of the summand `j`. -/
def blkIdx (st : DState) (j : ℕ) : List ℕ :=
  (List.range st.1.length).filter fun t => st.2.1.getD t 0 == j

omit [Fact p.Prime] in
theorem blkOf_eq (st : DState) (j : ℕ) : blkOf st j = (blkIdx st j).map fun t => st.1.getD t [] :=
  rfl

omit [Fact p.Prime] in
theorem lt_of_mem_blkIdx {st : DState} {j t : ℕ} (h : t ∈ blkIdx st j) : t < st.1.length := by
  simp only [blkIdx, List.mem_filter, List.mem_range] at h
  exact h.1

omit [Fact p.Prime] in
theorem lab_of_mem_blkIdx {st : DState} {j t : ℕ} (h : t ∈ blkIdx st j) :
    st.2.1.getD t 0 = j := by
  simp only [blkIdx, List.mem_filter, List.mem_range, beq_iff_eq] at h
  exact h.2

omit [Fact p.Prime] in
theorem length_blkOf (st : DState) (j : ℕ) : (blkOf st j).length = (blkIdx st j).length := by
  simp [blkOf_eq]

omit [Fact p.Prime] in
theorem getElem_blkOf (st : DState) (j t : ℕ) (ht : t < (blkOf st j).length) :
    (blkOf st j)[t] = st.1[(blkIdx st j)[t]'(length_blkOf st j ▸ ht)]'(lt_of_mem_blkIdx
      (List.getElem_mem _)) := by
  simp only [blkOf_eq, List.getElem_map]
  rw [List.getD_eq_getElem]

variable {G : Type*} [Monoid G] {a : ℕ} {θ : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {consumed : List FVec} {st : DState}

/-- **The summands have independent columns.** -/
theorem blkOf_li (hD : DInv a θ consumed st) (j : ℕ) :
    LinearIndependent (ZMod p) fun t : Fin (blkOf st j).length => V[a] (blkOf st j)[t] := by
  have hlen := length_blkOf st j
  let φ : Fin (blkOf st j).length → Fin st.1.length := fun t =>
    ⟨(blkIdx st j)[t.1]'(hlen ▸ t.2), lt_of_mem_blkIdx (List.getElem_mem _)⟩
  have hφ : Function.Injective φ := by
    intro t t' h
    have h' : (blkIdx st j)[t.1]'(hlen ▸ t.2) = (blkIdx st j)[t'.1]'(hlen ▸ t'.2) :=
      congrArg Fin.val h
    have hnd : (blkIdx st j).Nodup := (List.nodup_range).filter _
    exact Fin.ext ((hnd.getElem_inj_iff).1 h')
  have e : (fun t : Fin (blkOf st j).length => V[a] (blkOf st j)[t]) =
      (fun s : Fin st.1.length => V[a] st.1[s]) ∘ φ := by
    funext t
    show (V[a] (blkOf st j)[t.1]) = (V[a] st.1[(φ t).1])
    rw [getElem_blkOf]
  rw [e]
  exact hD.li.comp φ hφ

/-- The span of a summand is the span of the basis vectors with its label. -/
theorem spanVecs_blkOf (j : ℕ) : spanVecs (decFp p) a (blkOf st j) = blockSpan p a st.1 st.2.1 j := by
  rw [spanVecs_eq_span_range, blockSpan]
  congr 1
  ext w
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    have ht : (blkIdx st j)[t.1]'(length_blkOf st j ▸ t.2) ∈ blkIdx st j :=
      List.getElem_mem _
    refine ⟨⟨_, lt_of_mem_blkIdx ht⟩, lab_of_mem_blkIdx ht, ?_⟩
    show (V[a] (blkOf st j)[t.1]) = _
    rw [getElem_blkOf]
    rfl
  · rintro ⟨s, hs, rfl⟩
    have hmem : (s : ℕ) ∈ blkIdx st j := by
      simp only [blkIdx, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨s.2, hs⟩
    obtain ⟨t, ht, hts⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨⟨t, length_blkOf st j ▸ ht⟩, ?_⟩
    show (V[a] (blkOf st j)[t]'(length_blkOf st j ▸ ht)) = _
    rw [getElem_blkOf]
    simp only [hts]
    rfl

/-- **The summands span simple submodules.** -/
theorem blkOf_simple (hD : DInv a θ consumed st) {j : ℕ} (hj : j < st.2.2) :
    IsSimpleSub θ (spanVecs (decFp p) a (blkOf st j)) := by
  rw [spanVecs_blkOf]
  exact hD.simple j hj

/-- **The dimensions of the summands add up** to the number of basis vectors. -/
theorem sum_length_blkOf (hD : DInv a θ consumed st) :
    ((List.range st.2.2).map fun j => (blkOf st j).length).sum = st.1.length := by
  have e : (fun j => (blkOf st j).length) = fun j =>
      ((List.range st.1.length).filter fun t => st.2.1.getD t 0 == j).length := by
    funext j; simp [blkOf_eq, blkIdx]
  rw [e, sum_length_filter (fun t => st.2.1.getD t 0) st.2.2 _ fun t ht => ?_]
  · simp
  · have ht' : t < st.2.1.length := by rw [hD.len]; simpa using ht
    rw [List.getD_eq_getElem _ _ ht']
    exact hD.lab _ (List.getElem_mem _)

/-- **The summands span everything** when the basis does. -/
theorem iSup_blkOf (hD : DInv a θ consumed st) (htop : spanVecs (decFp p) a st.1 = ⊤) :
    ⨆ j ∈ List.range st.2.2, spanVecs (decFp p) a (blkOf st j) = ⊤ := by
  rw [eq_top_iff, ← htop, spanVecs_eq_span_range, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  have hs : (s : ℕ) < st.2.1.length := by rw [hD.len]; exact s.2
  have hlab : st.2.1.getD s 0 < st.2.2 := by
    rw [List.getD_eq_getElem _ _ hs]; exact hD.lab _ (List.getElem_mem _)
  refine Submodule.mem_iSup_of_mem (st.2.1.getD s 0) (Submodule.mem_iSup_of_mem
    (List.mem_range.2 hlab) ?_)
  rw [spanVecs_blkOf]
  exact Submodule.subset_span ⟨s, rfl, rfl⟩

end Blocks

end GroupIso.W4Bridge
