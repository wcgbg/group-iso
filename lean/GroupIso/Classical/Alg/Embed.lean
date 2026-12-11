import GroupIso.Classical.Alg.ReprRed
import GroupIso.GroupIsoSec.CohomTransport.Restrict.Tensor
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The embedding of `family:cogenerator` by linear algebra

Step 2 of `family:representation-reduction` (`reprRed_embed_alg`; `family:cogenerator`: "If `f_1, …, f_s` is a basis of `Hom_A(Q, C)`, then `ι = (f_1, …, f_s)` is injective. It
… can be computed by linear algebra").

A linear map `F : F_p^D → F_p^c` is unknown through its `c D` entries `F_{ab}`, `u = a D + b`. The
conditions

* `F n ∈ span A` for the spanning vectors `n` of `N` (numerator `A` of `C`),
* `F n ∈ span B` for the spanning vectors `n` of `P` (denominator `B` of `C`),
* `F (G_j n) - Act_j (F n) ∈ span B` for the generators `j` and the spanning vectors `n` of `N`,

are linear: `w ∈ span S` iff `z ⬝ w = 0` for a basis `z` of the vectors orthogonal to `S`
(`annL`, `mem_spanVecs_iff_annL`). So the admissible `F` are the solutions of one linear system
(`homRowsL`), whose kernel basis (`homSolsL`) spans them (`mem_homSols_iff`). The map `ι` stacks the
solutions (`iotaL`).
-/

namespace GroupIso.Classical.Alg

open Matrix GroupIso.GroupIsoSec.CohomAlg2

/-! ### Definitions -/

/-- A basis of the vectors of `F_p^c` orthogonal to all of `S`: the kernel of the matrix with
rows `S`. -/
def annL (p c : ℕ) (S : List FVec) : List FVec := FpLA.kernel p S.length c S

/-- The coefficients of `y ↦ z ⬝ (F n)` in the unknowns `F_{ab}`, `u = a D + b`. -/
def coefRow (p c D : ℕ) (z n : FVec) : FVec :=
  (List.range (c * D)).map fun u => [md p (vel z (u / D) * vel n (u % D))]

/-- The coefficients of `y ↦ z ⬝ (F gn) - zA ⬝ (F n)`. -/
def eqRow (p c D : ℕ) (z zA gn n : FVec) : FVec :=
  (List.range (c * D)).map fun u =>
    [md p (vel z (u / D) * vel gn (u % D) + (p - md p (vel zA (u / D) * vel n (u % D))))]

/-- The row vector `zᵀ A` for a `c × c` matrix `A`. -/
def vecMatP (p c : ℕ) (z : FVec) (A : FMat) : FVec :=
  (List.range c).map fun e => [dotP p c z (colL c e A)]

/-- The linear system of the admissible maps `F : F_p^D → F_p^c`. -/
def homRowsL (p c D : ℕ) (G acts : List FMat) (N P A B : List FVec) : FMat :=
  N.flatMap (fun n => (annL p c A).map fun z => coefRow p c D z n) ++
  P.flatMap (fun n => (annL p c B).map fun z => coefRow p c D z n) ++
  (List.range G.length).flatMap fun j => N.flatMap fun n => (annL p c B).map fun z =>
    eqRow p c D z (vecMatP p c z (acts.getD j [])) (matVecP p D (G.getD j []) n) n

/-- A basis of the admissible maps, as vectors of length `c D`. -/
def homSolsL (p c D : ℕ) (G acts : List FMat) (N P A B : List FVec) : List FVec :=
  FpLA.kernel p (homRowsL p c D G acts N P A B).length (c * D) (homRowsL p c D G acts N P A B)

/-- The map `ι = (F_1, …, F_s)`: the row `i c + a` is the row `a` of the `i`-th solution. -/
def iotaL (c D : ℕ) (sols : List FVec) : FMat :=
  sols.flatMap fun y => (List.range c).map fun a => (List.range D).map fun b => y.getD (a * D + b) []

/-- The dimension of `M`, read from the listed vectors of `P` and `N` (`0` if there are none). -/
def dimML (P N : List FVec) : ℕ := ((P ++ N).headD []).length

/-- The inverses of the components of a generator. -/
def invsL (p : ℕ) (dims : List ℕ) (g : List FMat) : List FMat :=
  (List.range dims.length).map fun k => matInvP p (dims.getD k 0) (g.getD k [])

/-- A shape in tuple form with every twist `0` (over `F_p` a Frobenius twist acts trivially). -/
def untwistT (sh : List (List (ℕ × Bool × ℕ))) : List (List (ℕ × Bool × ℕ)) :=
  sh.map (List.map fun f => (f.1, f.2.1, 0))

/-- The matrices of the listed generators on `M`. -/
def genMatsL (p D : ℕ) (dims : List ℕ) (gens : List (List FMat))
    (sh : List (List (ℕ × Bool × ℕ))) : List FMat :=
  gens.map fun g => tensorMatP p D dims g (invsL p dims g) (untwistT sh)

/-- The admissible maps for an instance and a module `C` (the module `I` of `o`). -/
def embSols (I : ReprRedInst) (o : ReprRedOut) : List FVec :=
  homSolsL I.p o.modI.dim (dimML I.P I.N)
    (genMatsL I.p (dimML I.P I.N) I.dims I.gens (shapeT I.shape)) o.modI.act I.N I.P o.modI.A
    o.modI.B

/-- **The embedding algorithm**: `I = C^s` for the `s` admissible maps, `ι` their stack. -/
def embAlg (x : ReprRedInst × ReprRedOut) : ReprRedOut :=
  { powOut (embSols x.1 x.2).length x.2 with
    iota := iotaL x.2.modI.dim (dimML x.1.P x.1.N) (embSols x.1 x.2) }

/-! ### Orthogonality -/

section Orth

variable {K : Type*} [Field K] {c : ℕ}

/-- **Double orthogonality.** A vector lies in a subspace of `K^c` iff it is orthogonal to every
vector orthogonal to the subspace. -/
theorem mem_iff_forall_orth (W : Submodule K (Fin c → K)) (w : Fin c → K) :
    w ∈ W ↔ ∀ z : Fin c → K, (∀ a ∈ W, a ⬝ᵥ z = 0) → w ⬝ᵥ z = 0 := by
  classical
  constructor
  · intro hw z hz; exact hz w hw
  · intro h
    by_contra hw
    obtain ⟨f, hfx, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
    set z : Fin c → K := fun i => f (Pi.single i 1)
    have hf : ∀ v, f v = v ⬝ᵥ z := by
      intro v
      have hv : v = ∑ i, v i • (Pi.single i (1 : K) : Fin c → K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, dotProduct, z]
    apply hfx
    rw [hf]
    refine h z fun a ha => ?_
    rw [← hf]
    have : f a ∈ W.map f := Submodule.mem_map_of_mem ha
    rw [hfW] at this
    exact (Submodule.mem_bot K).1 this

end Orth

/-! ### Decoding -/

section Decode

variable {p : ℕ} [hp : Fact p.Prime]

/-- The matrix `F` with entries `y_{a D + b}`. -/
def unvecF {c D : ℕ} (y : Fin (c * D) → ZMod p) : Matrix (Fin c) (Fin D) (ZMod p) :=
  fun a b => y (finProdFinEquiv (a, b))

theorem finProdFinEquiv_val {c D : ℕ} (a : Fin c) (b : Fin D) :
    ((finProdFinEquiv (a, b) : Fin (c * D)) : ℕ) = a * D + b := by
  simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

theorem sum_finProd {c D : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin (c * D) → M) :
    ∑ u, g u = ∑ a : Fin c, ∑ b : Fin D, g (finProdFinEquiv (a, b)) := by
  rw [← Fintype.sum_prod_type', Fintype.sum_equiv finProdFinEquiv.symm g
    (fun x => g (finProdFinEquiv x)) (fun u => by simp only [Equiv.apply_symm_apply])]

theorem div_finProd {c D : ℕ} (a : Fin c) (b : Fin D) :
    ((finProdFinEquiv (a, b) : Fin (c * D)) : ℕ) / D = a := by
  rw [finProdFinEquiv_val]
  have hb := b.2
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb, zero_add]

theorem mod_finProd {c D : ℕ} (a : Fin c) (b : Fin D) :
    ((finProdFinEquiv (a, b) : Fin (c * D)) : ℕ) % D = b := by
  rw [finProdFinEquiv_val, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.2]

theorem decVec_coefRow (c D : ℕ) (z n : FVec) (y : Fin (c * D) → ZMod p) :
    decVec (decFp p) (c * D) (coefRow p c D z n) ⬝ᵥ y =
      decVec (decFp p) c z ⬝ᵥ (unvecF y *ᵥ decVec (decFp p) D n) := by
  rw [dotProduct, sum_finProd]
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [decVec, coefRow]
  rw [getD_map_range _ _ (finProdFinEquiv (a, b)).2, decFp_singleton, cast_md, div_finProd,
    mod_finProd, unvecF]
  push_cast
  simp only [decFp_eq_vel]
  ring

theorem decVec_eqRow (c D : ℕ) (z zA gn n : FVec) (y : Fin (c * D) → ZMod p) :
    decVec (decFp p) (c * D) (eqRow p c D z zA gn n) ⬝ᵥ y =
      decVec (decFp p) c z ⬝ᵥ (unvecF y *ᵥ decVec (decFp p) D gn) -
        decVec (decFp p) c zA ⬝ᵥ (unvecF y *ᵥ decVec (decFp p) D n) := by
  rw [dotProduct, sum_finProd]
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [decVec, eqRow]
  rw [getD_map_range _ _ (finProdFinEquiv (a, b)).2, decFp_singleton, cast_md, div_finProd,
    mod_finProd, unvecF]
  rw [Nat.cast_add, Nat.cast_sub (md_le p _), cast_md, ZMod.natCast_self]
  simp only [decFp_eq_vel]
  push_cast
  ring

theorem decVec_vecMatP (c : ℕ) (z : FVec) (A : FMat) :
    decVec (decFp p) c (vecMatP p c z A) = decVec (decFp p) c z ᵥ* decMat (decFp p) c c A := by
  funext e
  simp only [decVec, vecMatP]
  rw [getD_map_range _ _ e.2, decFp_singleton, cast_dotP]
  simp only [vecMul, dotProduct, decFp_eq_vel, decMat, colL, vel]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [getD_map_range _ _ a.2]
  rfl

/-- The rows of a listed matrix vanish on `y` iff `y` is in its kernel. -/
theorem mulVec_eq_zero_iff_rows (m : ℕ) (R : FMat) (y : Fin m → ZMod p) :
    decMat (decFp p) R.length m R *ᵥ y = 0 ↔ ∀ r ∈ R, decVec (decFp p) m r ⬝ᵥ y = 0 := by
  have hrow : ∀ i (hi : i < R.length),
      (decMat (decFp p) R.length m R *ᵥ y) ⟨i, hi⟩ = decVec (decFp p) m R[i] ⬝ᵥ y := by
    intro i hi
    show (fun j : Fin m => decFp p ((R.getD i []).getD j [])) ⬝ᵥ y = _
    rw [List.getD_eq_getElem _ _ hi]
    rfl
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    rw [← hrow i hi, h]
    rfl
  · intro h
    funext i
    rw [show i = ⟨i, i.2⟩ from rfl, hrow i i.2, h _ (List.getElem_mem i.2), Pi.zero_apply]

/-- **Membership by orthogonality.** -/
theorem mem_spanVecs_iff_annL (c : ℕ) (S : List FVec) (w : Fin c → ZMod p) :
    w ∈ spanVecs (decFp p) c S ↔ ∀ z ∈ annL p c S, decVec (decFp p) c z ⬝ᵥ w = 0 := by
  have hker := FpLA.kernel_span (p := p) S.length c S
  have hrow : ∀ z : Fin c → ZMod p, decMat (decFp p) S.length c S *ᵥ z = 0 ↔
      ∀ a ∈ spanVecs (decFp p) c S, a ⬝ᵥ z = 0 := by
    intro z
    rw [mulVec_eq_zero_iff_rows]
    constructor
    · intro h a ha
      refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x y _ _ hx hy => ?_)
        (fun t x _ hx => ?_) ha
      · obtain ⟨r, hr, rfl⟩ := hx; exact h r hr
      · rw [add_dotProduct, hx, hy, add_zero]
      · rw [smul_dotProduct, hx, smul_zero]
    · intro h r hr
      exact h _ (Submodule.subset_span ⟨r, hr, rfl⟩)
  rw [mem_iff_forall_orth]
  constructor
  · intro h z hz
    rw [dotProduct_comm]
    refine h _ fun a ha => ?_
    have hz' : decVec (decFp p) c z ∈ spanVecs (decFp p) c (annL p c S) :=
      Submodule.subset_span ⟨z, hz, rfl⟩
    rw [annL, hker, LinearMap.mem_ker, mulVecLin_apply] at hz'
    exact (hrow _).1 hz' a ha
  · intro h z hz
    have hz' : z ∈ spanVecs (decFp p) c (annL p c S) := by
      rw [annL, hker, LinearMap.mem_ker, mulVecLin_apply]
      exact (hrow z).2 hz
    rw [dotProduct_comm]
    refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x y _ _ hx hy => ?_)
      (fun t x _ hx => ?_) hz'
    · obtain ⟨r, hr, rfl⟩ := hx; exact h r hr
    · rw [add_dotProduct, hx, hy, add_zero]
    · rw [smul_dotProduct, hx, smul_zero]

/-- The admissible maps `F : F_p^D → F_p^c`: `N` into the numerator `span A`, `P` into the
denominator `span B`, and commuting with the listed generators modulo `span B` on `N`. -/
def HomAdm (c D : ℕ) (G acts : List FMat) (N P A B : List FVec)
    (F : Matrix (Fin c) (Fin D) (ZMod p)) : Prop :=
  (∀ n ∈ N, F *ᵥ decVec (decFp p) D n ∈ spanVecs (decFp p) c A) ∧
    (∀ n ∈ P, F *ᵥ decVec (decFp p) D n ∈ spanVecs (decFp p) c B) ∧
    ∀ j < G.length, ∀ n ∈ N, F *ᵥ (decMat (decFp p) D D (G.getD j []) *ᵥ decVec (decFp p) D n) -
      decMat (decFp p) c c (acts.getD j []) *ᵥ (F *ᵥ decVec (decFp p) D n) ∈
        spanVecs (decFp p) c B

/-- **The solutions span the admissible maps.** -/
theorem mem_homSols_iff (c D : ℕ) (G acts : List FMat) (N P A B : List FVec)
    (y : Fin (c * D) → ZMod p) :
    y ∈ spanVecs (decFp p) (c * D) (homSolsL p c D G acts N P A B) ↔
      HomAdm c D G acts N P A B (unvecF y) := by
  rw [homSolsL, FpLA.kernel_span, LinearMap.mem_ker, mulVecLin_apply, mulVec_eq_zero_iff_rows,
    homRowsL, List.forall_mem_append, List.forall_mem_append]
  simp only [List.forall_mem_flatMap, List.forall_mem_map, decVec_coefRow, decVec_eqRow,
    decVec_vecMatP, decVec_matVecP, ← dotProduct_mulVec, ← dotProduct_sub, List.mem_range]
  simp only [← mem_spanVecs_iff_annL]
  rw [HomAdm, and_assoc]

/-! ### Blocks -/

/-- The block `i` of a vector of `K^{s c}`: the coordinates `i c + a`. -/
def blk {K : Type*} {s c : ℕ} (i : Fin s) (v : Fin (s * c) → K) : Fin c → K :=
  fun a => v (finProdFinEquiv (i, a))

/-- The vector of `K^{s c}` with block `i` equal to `w` and the other blocks zero. -/
def inBlk {K : Type*} [Zero K] {s c : ℕ} (i : Fin s) (w : Fin c → K) : Fin (s * c) → K :=
  fun k => if k.divNat = i then w k.modNat else 0

omit hp in
theorem blk_inBlk {K : Type*} [Zero K] {s c : ℕ} (i i' : Fin s) (w : Fin c → K) :
    blk i' (inBlk i w) = if i' = i then w else 0 := by
  funext a
  simp only [blk, inBlk, GroupIso.FqLA.divNat_finProdFinEquiv,
    GroupIso.FqLA.modNat_finProdFinEquiv]
  split_ifs <;> simp_all

omit hp in
theorem eq_sum_inBlk {K : Type*} [AddCommMonoid K] {s c : ℕ} (v : Fin (s * c) → K) :
    v = ∑ i : Fin s, inBlk i (blk i v) := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k.divNat (fun i _ hi => by simp [inBlk, Ne.symm hi])
    (by simp)]
  simp only [inBlk, blk, ite_true]
  rw [← finProdFinEquiv_symm_apply, Equiv.apply_symm_apply]

omit hp in
theorem blk_add {K : Type*} [Add K] {s c : ℕ} (i : Fin s) (v w : Fin (s * c) → K) :
    blk i (v + w) = blk i v + blk i w := rfl

omit hp in
theorem blk_sub {K : Type*} [Sub K] {s c : ℕ} (i : Fin s) (v w : Fin (s * c) → K) :
    blk i (v - w) = blk i v - blk i w := rfl

omit hp in
theorem blk_smul {K : Type*} [Mul K] {s c : ℕ} (i : Fin s) (t : K) (v : Fin (s * c) → K) :
    blk i (t • v) = t • blk i v := rfl

theorem decVec_blockVecL (s c : ℕ) (i : Fin s) (v : FVec) :
    decVec (decFp p) (s * c) (Alg.blockVecL s c i v) = inBlk i (decVec (decFp p) c v) := by
  funext k
  simp only [decVec, Alg.blockVecL, inBlk]
  rw [getD_map_range _ _ k.2]
  by_cases h : k.divNat = i
  · rw [ite_eq_left (by rw [← h]; rfl), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h (Fin.ext (by rw [Fin.coe_divNat]; exact h'))), ite_eq_right h]
    simp [decFp]

/-- **Membership in a power of a span**: blockwise. -/
theorem mem_spanVecs_pow (s c : ℕ) (S : List FVec) (v : Fin (s * c) → ZMod p) :
    v ∈ spanVecs (decFp p) (s * c) ((List.range s).flatMap fun i => S.map (Alg.blockVecL s c i)) ↔
      ∀ i : Fin s, blk i v ∈ spanVecs (decFp p) c S := by
  constructor
  · intro hv i
    refine Submodule.span_induction (fun x hx => ?_) (by exact Submodule.zero_mem _)
      (fun x y _ _ hx hy => by rw [blk_add]; exact Submodule.add_mem _ hx hy)
      (fun t x _ hx => by rw [blk_smul]; exact Submodule.smul_mem _ t hx) hv
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨i', hi', hw'⟩ := List.mem_flatMap.1 hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw'
    rw [decVec_blockVecL s c ⟨i', List.mem_range.1 hi'⟩, blk_inBlk]
    split_ifs
    · exact Submodule.subset_span ⟨a, ha, rfl⟩
    · exact Submodule.zero_mem _
  · intro h
    rw [eq_sum_inBlk v]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hmap : ∀ w ∈ spanVecs (decFp p) c S, inBlk i w ∈ spanVecs (decFp p) (s * c)
        ((List.range s).flatMap fun i => S.map (Alg.blockVecL s c i)) := by
      intro w hw
      refine Submodule.span_induction (fun x hx => ?_) (by
          have : inBlk i (0 : Fin c → ZMod p) = 0 := by funext k; simp [inBlk]
          rw [this]; exact Submodule.zero_mem _)
        (fun x y _ _ hx hy => ?_) (fun t x _ hx => ?_) hw
      · obtain ⟨a, ha, rfl⟩ := hx
        rw [← decVec_blockVecL]
        exact Submodule.subset_span ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 i.2,
          List.mem_map.2 ⟨a, ha, rfl⟩⟩, rfl⟩
      · have : inBlk i (x + y) = inBlk i x + inBlk i y := by
          funext k; simp only [inBlk, Pi.add_apply]; split_ifs <;> simp
        rw [this]; exact Submodule.add_mem _ hx hy
      · have : inBlk i (t • x) = t • inBlk i x := by
          funext k; simp only [inBlk, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
        rw [this]; exact Submodule.smul_mem _ t hx
    exact hmap _ (h i)

/-- The block-diagonal matrix acts blockwise. -/
theorem blk_blockDiagL (s r c : ℕ) (A : FMat) (v : Fin (s * c) → ZMod p) (i : Fin s) :
    blk i (decMat (decFp p) (s * r) (s * c) (Alg.blockDiagL s r c A) *ᵥ v) =
      decMat (decFp p) r c A *ᵥ blk i v := by
  funext a
  simp only [blk, mulVec, dotProduct]
  rw [sum_finProd]
  rw [Finset.sum_eq_single i (fun i' _ hi' => Finset.sum_eq_zero fun b _ => ?_) (by simp)]
  · refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    simp only [decMat, Alg.blockDiagL]
    rw [getD_map_range _ _ (finProdFinEquiv (i, a)).2, getD_map_range _ _ (finProdFinEquiv (i, b)).2,
      div_finProd, div_finProd, mod_finProd, mod_finProd, ite_eq_left rfl]
  · simp only [decMat, Alg.blockDiagL]
    rw [getD_map_range _ _ (finProdFinEquiv (i, a)).2, getD_map_range _ _ (finProdFinEquiv (i', b)).2,
      div_finProd, div_finProd, ite_eq_right (fun h => hi' (Fin.ext h.symm))]
    simp [decFp]

omit hp in
theorem getD_flatMap_uniform {α β : Type*} (f : α → List β) (c : ℕ) (d : β) :
    ∀ (L : List α), (∀ y ∈ L, (f y).length = c) → ∀ i (hi : i < L.length) a, a < c →
      (L.flatMap f).getD (i * c + a) d = (f L[i]).getD a d := by
  intro L
  induction L with
  | nil => intro _ i hi; simp at hi
  | cons y L ih =>
    intro hf i hi a ha
    rw [List.flatMap_cons]
    rcases i with _ | i
    · rw [zero_mul, zero_add, List.getD_append _ _ _ _ (by rw [hf y List.mem_cons_self]; exact ha)]
      rfl
    · rw [List.getD_append_right _ _ _ _ (by rw [hf y List.mem_cons_self]; nlinarith),
        hf y List.mem_cons_self, show (i + 1) * c + a - c = i * c + a by
          rw [Nat.add_mul, one_mul]; omega,
        ih (fun z hz => hf z (List.mem_cons_of_mem _ hz)) i (by simpa using hi) a ha]
      rfl

omit hp in
/-- The rows of `iotaL`: block `i` of `ι x` is `F_i x`. -/
theorem blk_iotaL (c D : ℕ) (sols : List FVec) (x : Fin D → ZMod p) (i : Fin sols.length) :
    blk (c := c) i (decMat (decFp p) (sols.length * c) D (iotaL c D sols) *ᵥ x) =
      unvecF (decVec (decFp p) (c * D) sols[i]) *ᵥ x := by
  funext a
  simp only [blk, mulVec, dotProduct, unvecF]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  simp only [decMat, decVec, iotaL]
  rw [finProdFinEquiv_val, getD_flatMap_uniform _ c [] sols (fun y _ => by simp) i i.2 a a.2,
    getD_map_range _ _ a.2, getD_map_range _ _ b.2, finProdFinEquiv_val]
  rfl

/-- A linear condition on the solutions holds on their span. -/
theorem mulVec_mem_of_span {c D : ℕ} (sols : List FVec) (x : Fin D → ZMod p)
    (S : Submodule (ZMod p) (Fin c → ZMod p))
    (h : ∀ i : Fin sols.length, unvecF (decVec (decFp p) (c * D) sols[i]) *ᵥ x ∈ S) :
    ∀ y ∈ spanVecs (decFp p) (c * D) sols, unvecF y *ᵥ x ∈ S := by
  intro y hy
  unfold spanVecs at hy
  induction hy using Submodule.span_induction with
  | mem y hy' =>
    obtain ⟨v, hv, rfl⟩ := hy'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact h ⟨i, hi⟩
  | zero =>
    rw [show unvecF (0 : Fin (c * D) → ZMod p) = 0 from rfl, Matrix.zero_mulVec]
    exact S.zero_mem
  | add y z _ _ hy hz =>
    rw [show unvecF (y + z) = unvecF y + unvecF z from rfl, Matrix.add_mulVec]
    exact S.add_mem hy hz
  | smul t y _ hy =>
    rw [show unvecF (t • y) = t • unvecF y from rfl, Matrix.smul_mulVec]
    exact S.smul_mem t hy

/-! ### The generators on `M` -/

/-- A factor with twist `0`. -/
def untw (f : Factor) : Factor := ⟨f.idx, f.dual, 0⟩

/-- The shape with every twist `0`. -/
def untwistZ (Z : TensorShape) : TensorShape := Z.map (List.map untw)

omit hp in
theorem untwistT_shapeT (Z : TensorShape) : untwistT (shapeT Z) = shapeT (untwistZ Z) := by
  simp [untwistT, shapeT, untwistZ, List.map_map, Function.comp_def, toT, untw]

omit hp in
theorem compDim_untw (d : ℕ → ℕ) (c : Component) : compDim d (c.map untw) = compDim d c := by
  simp [compDim, List.map_map, Function.comp_def, untw]

omit hp in
theorem shapeDim_untwistZ (d : ℕ → ℕ) (Z : TensorShape) :
    shapeDim d (untwistZ Z) = shapeDim d Z := by
  simp only [shapeDim, untwistZ, List.map_map, Function.comp_def, compDim_untw]

theorem factorMat_untw (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (f : Factor) : factorMat p d M (untw f) = factorMat p d M f := by
  have h : ∀ r, (M f.idx).map (fun x : ZMod p => x ^ p ^ r) = M f.idx := fun r => by
    ext a b; simp [ZMod.pow_card_pow]
  unfold factorMat
  simp only [untw, h]
  rfl

theorem mv_compMat_untw (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (c : Component) (i j : ℕ) :
    GroupIsoSec.CohomAlg.mv (compMat p d M (c.map untw)) i j =
      GroupIsoSec.CohomAlg.mv (compMat p d M c) i j := by
  induction c generalizing i j with
  | nil => rfl
  | cons f c ih =>
    show GroupIsoSec.CohomAlg.mv (kron (factorMat p d M (untw f)) (compMat p d M (c.map untw))) i j =
      GroupIsoSec.CohomAlg.mv (kron (factorMat p d M f) (compMat p d M c)) i j
    rw [GroupIsoSec.CohomAlg.mv_kron, GroupIsoSec.CohomAlg.mv_kron, ih, factorMat_untw,
      compDim_untw]
    rfl

theorem mv_shapeMat_untwistZ (d : ℕ → ℕ) (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p))
    (Z : TensorShape) (i j : ℕ) :
    GroupIsoSec.CohomAlg.mv (shapeMat p d M (untwistZ Z)) i j =
      GroupIsoSec.CohomAlg.mv (shapeMat p d M Z) i j := by
  induction Z generalizing i j with
  | nil => rfl
  | cons c Z ih =>
    show GroupIsoSec.CohomAlg.mv (blockSum (compMat p d M (c.map untw))
        (shapeMat p d M (untwistZ Z))) i j =
      GroupIsoSec.CohomAlg.mv (blockSum (compMat p d M c) (shapeMat p d M Z)) i j
    rw [GroupIsoSec.CohomAlg.mv_blockSum, GroupIsoSec.CohomAlg.mv_blockSum, mv_compMat_untw, ih,
      compDim_untw]

/-- `tensorMatP` on the untwisted shape decodes to the matrix of the (twisted) tensor module. -/
theorem decMat_tensorMatP_untw {dims : List ℕ} {as ais : List FMat}
    {M : (k : ℕ) → Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)}
    (hM : FacOK p dims as ais M) (Z : TensorShape) :
    decMat (decFp p) (shapeDim (fun k => dims.getD k 0) Z) (shapeDim (fun k => dims.getD k 0) Z)
        (tensorMatP p (shapeDim (fun k => dims.getD k 0) Z) dims as ais (untwistT (shapeT Z))) =
      shapeMat p (fun k => dims.getD k 0) M Z := by
  have h := decMat_tensorMatP hM (untwistZ Z) (by
    intro c hc f hf
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨f', -, rfl⟩ := List.mem_map.1 hf
    rfl)
  ext a b
  have h1 := congrArg (fun A => GroupIsoSec.CohomAlg.mv A a b) h
  rw [mv_shapeMat_untwistZ, shapeDim_untwistZ] at h1
  rw [untwistT_shapeT]
  exact (GroupIsoSec.CohomAlg.mv_fin _ a b).symm.trans (h1.trans (GroupIsoSec.CohomAlg.mv_fin _ a b))

end Decode

section Gens

variable (I : ReprRedInst) [hp : Fact I.p.Prime]

theorem facOK_gen (hI : I.Valid) {j : ℕ} (hj : j < I.gens.length) :
    FacOK I.p I.dims (I.gens.getD j []) (invsL I.p I.dims (I.gens.getD j []))
      (fun k => decMat (decFp I.p) (I.dims.getD k 0) (I.dims.getD k 0)
        ((I.gens.getD j []).getD k [])) := by
  intro k
  refine ⟨rfl, ?_⟩
  by_cases hk : k < I.dims.length
  · rw [invsL, getD_map_range _ _ hk]
    have hu := ((hI.gens_wf _ (List.getElem_mem hj)).2 k hk).2
    rw [← List.getD_eq_getElem _ [] hj] at hu
    exact decMat_matInvP _ _ (Matrix.mul_nonsing_inv _ hu)
  · have h0 : I.dims.getD k 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
    ext a
    exact absurd a.2 (by omega)

theorem decMat_genMatsL (hI : I.Valid) {j : ℕ} (hj : j < I.gens.length) :
    decMat (decFp I.p) I.D I.D ((genMatsL I.p I.D I.dims I.gens (shapeT I.shape)).getD j []) =
      I.genMat j := by
  rw [genMatsL, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    ← List.getD_eq_getElem _ [] hj]
  exact decMat_tensorMatP_untw (facOK_gen I hI hj) I.shape

/-- On a listed generator, `repM` is `genMat`. -/
theorem repM_gen {g : I.grp} {j : ℕ} (hg : ∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
      Matrix _ _ (ZMod I.p)) = decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i []))
    (x : Fin I.D → ZMod I.p) : I.repM g x = I.genMat j *ᵥ x := by
  change (tensorRep (p := I.p) (d := I.d) (fun i => (Units.coeHom _).comp (I.natGL i)) I.shape
    g) *ᵥ x = _
  congr 1
  simp only [tensorRep, MonoidHom.coe_mk, OneHom.coe_mk, ReprRedInst.genMat]
  congr 1
  funext i
  by_cases hi : i < I.t
  · simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, ReprRedInst.natGL,
      hi, ↓reduceDIte, Subgroup.coe_subtype, Pi.evalMonoidHom_apply]
    exact hg ⟨i, hi⟩
  · have h0 : I.d i = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
    ext a
    exact absurd a.2 (by omega)

/-- **Equivariance from the generators.** If `f` commutes with every listed generator modulo an
invariant `V` on `N`, it commutes with all of `D` modulo `V` on `N`. -/
theorem equivariant_of_gens (hI : I.Valid) {m : ℕ} (ρ : I.grp →* GL (Fin m) (ZMod I.p))
    (V : AddSubgroup (Fin m → ZMod I.p)) (hV : IsInv (matRepZ ρ) V)
    (f : (Fin I.D → ZMod I.p) →+ (Fin m → ZMod I.p))
    (hgen : ∀ g : I.grp, (g : I.Amb) ∈ I.genSet → ∀ x ∈ I.Nsp, f (I.repM g x) - matRepZ ρ g (f x) ∈ V) :
    ∀ g : I.grp, ∀ x ∈ I.Nsp, f (I.repM g x) - matRepZ ρ g (f x) ∈ V := by
  have hN := (hI.inv).1
  rintro ⟨g, hg⟩
  induction hg using Subgroup.closure_induction with
  | mem g hg => exact hgen ⟨g, Subgroup.subset_closure hg⟩ hg
  | one =>
    change ∀ x ∈ I.Nsp, f (I.repM 1 x) - matRepZ ρ 1 (f x) ∈ V
    intro x _
    simp
  | mul a b ha hb iha ihb =>
    intro x hx
    have hbx := hN ⟨b, hb⟩ x hx
    have h1 := iha _ hbx
    have h2 := hV ⟨a, ha⟩ _ (ihb x hx)
    have e : (⟨a * b, Subgroup.mul_mem _ ha hb⟩ : I.grp) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
    have := V.add_mem h1 h2
    rw [map_sub] at this
    convert this using 1
    abel
  | inv a ha iha =>
    intro x hx
    have e : (⟨a⁻¹, Subgroup.inv_mem _ ha⟩ : I.grp) = (⟨a, ha⟩ : I.grp)⁻¹ := rfl
    set y := I.repM (⟨a, ha⟩ : I.grp)⁻¹ x
    have hy := hN (⟨a, ha⟩ : I.grp)⁻¹ x hx
    have h1 := hV (⟨a, ha⟩ : I.grp)⁻¹ _ (iha y hy)
    have hxy : I.repM ⟨a, ha⟩ y = x := by
      simp only [y, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
        one_apply_eq_self]
    rw [hxy, map_sub, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self] at h1
    rw [e]
    have := V.neg_mem h1
    convert this using 1
    abel

omit hp in
theorem dimML_eq (hI : I.Valid) (h : I.P ++ I.N ≠ []) : dimML I.P I.N = I.D := by
  obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil h
  rw [dimML, hv, List.headD_cons]
  exact (hI.vecs_wf v (by rw [hv]; exact List.mem_cons_self)).1

omit hp in
theorem Nsp_eq_bot (h : I.P ++ I.N = []) : I.Nsp = ⊥ := by
  have hN : I.N = [] := (List.append_eq_nil_iff.1 h).2
  ext x
  simp [ReprRedInst.Nsp, hN, spanVecs]

/-- A linear condition on the listed vectors holds on their span. -/
theorem forall_spanVecs {m n : ℕ} (L : List FVec) (T : (Fin n → ZMod I.p) →ₗ[ZMod I.p] (Fin m → ZMod I.p))
    (S : Submodule (ZMod I.p) (Fin m → ZMod I.p))
    (h : ∀ v ∈ L, T (decVec (decFp I.p) n v) ∈ S) :
    ∀ y ∈ spanVecs (decFp I.p) n L, T y ∈ S := by
  intro y hy
  refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x y _ _ hx hy => ?_)
    (fun t x _ hx => ?_) hy
  · obtain ⟨v, hv, rfl⟩ := hx; exact h v hv
  · rw [map_add]; exact S.add_mem hx hy
  · rw [map_smul]; exact S.smul_mem t hx

omit hp in
theorem mem_Nsp_of_mem {n : FVec} (hn : n ∈ I.N) : decVec (decFp I.p) I.D n ∈ I.Nsp :=
  Submodule.subset_span ⟨n, hn, rfl⟩

omit hp in
theorem mem_Psp_of_mem {n : FVec} (hn : n ∈ I.P) : decVec (decFp I.p) I.D n ∈ I.Psp :=
  Submodule.subset_span ⟨n, hn, rfl⟩

omit hp in
theorem decMat_powQ_act (s : ℕ) (Q : QuotPres) (j : ℕ) :
    decMat (decFp I.p) (s * Q.dim) (s * Q.dim) ((powQ s Q).act.getD j []) =
      decMat (decFp I.p) (s * Q.dim) (s * Q.dim) (blockDiagL s Q.dim Q.dim (Q.act.getD j [])) := by
  by_cases hj : j < Q.act.length
  · simp only [powQ]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
  · simp only [powQ]
    rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_lt hj),
      List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    ext a b
    simp only [decMat, blockDiagL]
    rw [getD_map_range _ _ a.2, getD_map_range _ _ b.2]
    split_ifs <;> simp [decFp]

/-- A map from the cogeneration hypothesis is admissible. -/
theorem homAdm_of_cogen (hI : I.Valid) (o : ReprRedOut) (F : Matrix (Fin o.modI.dim) (Fin I.D) (ZMod I.p))
    (hFN : ∀ y ∈ I.Nsp, F *ᵥ y ∈ I.numOf o.modI) (hFP : ∀ y ∈ I.Psp, F *ᵥ y ∈ I.denOf o.modI)
    (hFG : ∀ j < I.gens.length, ∀ y ∈ I.Nsp, F *ᵥ (I.genMat j *ᵥ y) -
      decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ (F *ᵥ y) ∈
        I.denOf o.modI) :
    HomAdm o.modI.dim I.D (genMatsL I.p I.D I.dims I.gens (shapeT I.shape)) o.modI.act I.N I.P
      o.modI.A o.modI.B F := by
  refine ⟨fun n hn => hFN _ (mem_Nsp_of_mem I hn), fun n hn => hFP _ (mem_Psp_of_mem I hn),
    fun j hj n hn => ?_⟩
  have hj' : j < I.gens.length := by simpa [genMatsL] using hj
  rw [decMat_genMatsL I hI hj']
  exact hFG j hj' _ (mem_Nsp_of_mem I hn)

/-- **Correctness of the embedding.** -/
theorem embAlg_spec (hI : I.Valid) (o : ReprRedOut) (hcore : ∀ s, I.SpecCore (powOut s o))
    (hcog : I.Cogenerates o) : I.Spec (embAlg (I, o)) := by
  obtain ⟨ρI, ρE, hC⟩ := hcore (embSols I o).length
  rw [ReprRedInst.spec_iff]
  refine ⟨ρI, ρE, (ReprRedInst.coreClauses_iota I _ _ ρI ρE).2 hC, ?_⟩
  have hPN := hI.P_le_N
  by_cases h0 : I.P ++ I.N = []
  · have hN0 := Nsp_eq_bot I h0
    have hP0 : I.Psp = ⊥ := le_bot_iff.1 (hN0 ▸ hPN)
    refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun g x hx => ?_⟩, fun x hx _ => ?_⟩
    · rw [hN0, AddSubgroup.mem_bot] at hx; subst hx; rw [map_zero]; exact AddSubgroup.zero_mem _
    · rw [hP0, AddSubgroup.mem_bot] at hx; subst hx; rw [map_zero]; exact AddSubgroup.zero_mem _
    · rw [hN0, AddSubgroup.mem_bot] at hx; subst hx; simp
    · rw [hN0, AddSubgroup.mem_bot] at hx; subst hx; exact AddSubgroup.zero_mem _
  have hD := dimML_eq I hI h0
  have hsols : embSols I o = homSolsL I.p o.modI.dim I.D
      (genMatsL I.p I.D I.dims I.gens (shapeT I.shape)) o.modI.act I.N I.P o.modI.A o.modI.B := by
    unfold embSols; rw [hD]
  have hFi : ∀ i : Fin (embSols I o).length,
      HomAdm o.modI.dim I.D (genMatsL I.p I.D I.dims I.gens (shapeT I.shape)) o.modI.act I.N I.P
        o.modI.A o.modI.B (unvecF (decVec (decFp I.p) (o.modI.dim * I.D) (embSols I o)[i])) := by
    intro i
    rw [← mem_homSols_iff, ← hsols]
    exact Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩
  change MapsAdd I.repM I.Nsp I.Psp (matRepZ ρI) (I.numOf (powQ (embSols I o).length o.modI))
      (I.denOf (powQ (embSols I o).length o.modI))
      (I.matMap ((embSols I o).length * o.modI.dim) I.D
        (iotaL o.modI.dim (dimML I.P I.N) (embSols I o))) ∧
    ∀ x ∈ I.Nsp, I.matMap ((embSols I o).length * o.modI.dim) I.D
        (iotaL o.modI.dim (dimML I.P I.N) (embSols I o)) x ∈
      I.denOf (powQ (embSols I o).length o.modI) → x ∈ I.Psp
  rw [hD]
  have hblk : ∀ x i, blk (c := o.modI.dim) i (I.matMap ((embSols I o).length * o.modI.dim) I.D
      (iotaL o.modI.dim I.D (embSols I o)) x) =
      unvecF (decVec (decFp I.p) (o.modI.dim * I.D) (embSols I o)[i]) *ᵥ x :=
    fun x i => blk_iotaL o.modI.dim I.D (embSols I o) x i
  have hnum : ∀ v : Fin ((embSols I o).length * o.modI.dim) → ZMod I.p,
      v ∈ I.numOf (powQ (embSols I o).length o.modI) ↔
      ∀ i : Fin (embSols I o).length, blk (c := o.modI.dim) i v ∈
        spanVecs (decFp I.p) o.modI.dim o.modI.A :=
    fun v => mem_spanVecs_pow (embSols I o).length o.modI.dim o.modI.A v
  have hden : ∀ v : Fin ((embSols I o).length * o.modI.dim) → ZMod I.p,
      v ∈ I.denOf (powQ (embSols I o).length o.modI) ↔
      ∀ i : Fin (embSols I o).length, blk (c := o.modI.dim) i v ∈
        spanVecs (decFp I.p) o.modI.dim o.modI.B :=
    fun v => mem_spanVecs_pow (embSols I o).length o.modI.dim o.modI.B v
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, ?_⟩, fun x hx hιx => ?_⟩
  · refine (hnum _).2 fun i => ?_
    exact (hblk x i).symm ▸ forall_spanVecs I I.N (Matrix.mulVecLin _) _ (hFi i).1 x hx
  · refine (hden _).2 fun i => ?_
    exact (hblk x i).symm ▸ forall_spanVecs I I.P (Matrix.mulVecLin _) _ (hFi i).2.1 x hx
  · refine equivariant_of_gens I hI ρI _ hC.2.2.2.1 _ fun g hg x hx => ?_
    obtain ⟨j, hj, hgj⟩ := hg
    have hρ' : (↑(ρI g) : Matrix (Fin (powOut (embSols I o).length o).modI.dim)
        (Fin (powOut (embSols I o).length o).modI.dim) (ZMod I.p)) =
        decMat (decFp I.p) ((embSols I o).length * o.modI.dim) ((embSols I o).length * o.modI.dim)
          (blockDiagL (embSols I o).length o.modI.dim o.modI.dim (o.modI.act.getD j [])) :=
      (hC.1 j g hgj hj).trans (decMat_powQ_act I _ o.modI j)
    have hrep : I.repM g x = decMat (decFp I.p) I.D I.D
        ((genMatsL I.p I.D I.dims I.gens (shapeT I.shape)).getD j []) *ᵥ x := by
      rw [repM_gen I hgj, decMat_genMatsL I hI hj]
    have e1 : matRepZ ρI g (I.matMap ((embSols I o).length * o.modI.dim) I.D
        (iotaL o.modI.dim I.D (embSols I o)) x) =
        decMat (decFp I.p) ((embSols I o).length * o.modI.dim) ((embSols I o).length * o.modI.dim)
          (blockDiagL (embSols I o).length o.modI.dim o.modI.dim (o.modI.act.getD j [])) *ᵥ
        I.matMap ((embSols I o).length * o.modI.dim) I.D (iotaL o.modI.dim I.D (embSols I o)) x := by
      change (↑(ρI g) : Matrix (Fin (powOut (embSols I o).length o).modI.dim)
        (Fin (powOut (embSols I o).length o).modI.dim) (ZMod I.p)) *ᵥ _ = _
      rw [hρ']
      rfl
    refine (hden _).2 fun i => ?_
    have key : blk (c := o.modI.dim) i (I.matMap ((embSols I o).length * o.modI.dim) I.D
        (iotaL o.modI.dim I.D (embSols I o)) (decMat (decFp I.p) I.D I.D
          ((genMatsL I.p I.D I.dims I.gens (shapeT I.shape)).getD j []) *ᵥ x) -
        decMat (decFp I.p) ((embSols I o).length * o.modI.dim) ((embSols I o).length * o.modI.dim)
          (blockDiagL (embSols I o).length o.modI.dim o.modI.dim (o.modI.act.getD j [])) *ᵥ
        I.matMap ((embSols I o).length * o.modI.dim) I.D (iotaL o.modI.dim I.D (embSols I o)) x) ∈
          spanVecs (decFp I.p) o.modI.dim o.modI.B := by
      rw [blk_sub, blk_blockDiagL, hblk, hblk]
      have := forall_spanVecs I I.N
        ((Matrix.mulVecLin (unvecF (decVec (decFp I.p) (o.modI.dim * I.D) (embSols I o)[i]))).comp
            (Matrix.mulVecLin (decMat (decFp I.p) I.D I.D
              ((genMatsL I.p I.D I.dims I.gens (shapeT I.shape)).getD j []))) -
          (Matrix.mulVecLin (decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []))).comp
            (Matrix.mulVecLin (unvecF (decVec (decFp I.p) (o.modI.dim * I.D) (embSols I o)[i])))) _
        (fun n hn => (hFi i).2.2 j (by simpa [genMatsL] using hj) n hn) x hx
      simpa using this
    rw [← e1, ← hrep] at key
    exact key
  · -- injectivity, by cogeneration
    by_contra hxP
    obtain ⟨F, hFN, hFP, hFG, hFx⟩ := hcog x hx hxP
    have hy : unvecF (fun u : Fin (o.modI.dim * I.D) => F u.divNat u.modNat) = F := by
      ext a b
      simp [unvecF, GroupIso.FqLA.divNat_finProdFinEquiv, GroupIso.FqLA.modNat_finProdFinEquiv]
    have hadm : HomAdm o.modI.dim I.D (genMatsL I.p I.D I.dims I.gens (shapeT I.shape))
        o.modI.act I.N I.P o.modI.A o.modI.B
        (unvecF (fun u : Fin (o.modI.dim * I.D) => F u.divNat u.modNat)) := by
      rw [hy]
      exact homAdm_of_cogen I hI o F hFN hFP hFG
    rw [← mem_homSols_iff, ← hsols] at hadm
    apply hFx
    rw [← hy]
    have hιx := (hden _).1 hιx
    refine mulVec_mem_of_span (embSols I o) x _ (fun i => ?_) _ hadm
    have := hιx i
    rw [hblk] at this
    exact this

end Gens

end GroupIso.Classical.Alg
