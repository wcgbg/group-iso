import GroupIso.Classical.Alg.Cogen.W11.SumPoly
import GroupIso.Classical.Alg.Cogen.W10.LinOut

/-!
# Repeated direct sums of answers in polynomial time

A helper for `W13Cogen.blockEnvCover_alg` (`family:representation-reduction`: "These maps assemble to
`π_rem : I_rem → E` [...] The target is a direct sum of the listed matrix and tensor-square quotient
modules"), namespace `GroupIso.W14Cogen`. The answers for the blocks of the factors are assembled by
a repeated direct sum `sumFold L = L.foldl sumOut emptyOut`. One `sumOut` is polynomial
(`W11Cogen.sumOut_polyTime`), but its block-diagonal matrices are quadratic in the dimensions, so a
fold of `sumOut` needs a bound on the encoding length of the accumulator: the dimensions and the
numbers of listed vectors and matrices add up (`cnt_sumOut`), the entries are copied
(`OutB.sumOut`), and the encoding length of a direct sum is polynomial in these numbers and in the
size of the entries (`len_sumOut_le`). Hence `sumFold` runs in polynomial time
(`sumFold_polyTime`).

* `VecB`, `MatB`, `OutB`: the entries of vectors, matrices and answers have bounded encoding length.
* `cnt`: the dimension and the numbers of listed objects of an answer.
* `dim_le_summ`: the dimension of a presented model is cubic in the encoding length of its summands.
* `len_sumOut_le`, `sumFold_polyTime`.
-/

namespace GroupIso.W14Cogen

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Classical.Alg
  GroupIso.W11Cogen

/-! ### Entries of bounded size -/

/-- Every entry of the vector `v` has encoded length at most `e`. -/
def VecB (e : ℕ) (v : FVec) : Prop := ∀ x ∈ v, (QTMTInst.encElt x).length ≤ e

/-- Every entry of the matrix `A` has encoded length at most `e`. -/
def MatB (e : ℕ) (A : FMat) : Prop := ∀ r ∈ A, VecB e r

theorem VecB.mono {e e' : ℕ} {v : FVec} (h : VecB e v) (he : e ≤ e') : VecB e' v :=
  fun x hx => (h x hx).trans he

theorem MatB.mono {e e' : ℕ} {A : FMat} (h : MatB e A) (he : e ≤ e') : MatB e' A :=
  fun r hr => (h r hr).mono he

theorem VecB.getD {e : ℕ} {v : FVec} (h : VecB e v) (k : ℕ) :
    (QTMTInst.encElt (v.getD k [])).length ≤ e := by
  rw [List.getD_eq_getElem?_getD]
  rcases hk : v[k]? with _ | x
  · simp
  · exact h x (List.mem_of_getElem? hk)

theorem MatB.getD {e : ℕ} {A : FMat} (h : MatB e A) (k : ℕ) : VecB e (A.getD k []) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hk : A[k]? with _ | r
  · intro x hx
    simp at hx
  · exact h r (List.mem_of_getElem? hk)

theorem len_vec_le {e L : ℕ} {v : FVec} (hv : VecB e v) (hL : v.length ≤ L) :
    (QTMTInst.encFVec v).length ≤ L * (2 * e + 1) :=
  (length_encList_le _ v hv).trans (Nat.mul_le_mul_right _ hL)

theorem len_mat_le {X R : ℕ} {A : FMat} (h : ∀ r ∈ A, (QTMTInst.encFVec r).length ≤ X)
    (hR : A.length ≤ R) : (QTMTInst.encFMat A).length ≤ R * (2 * X + 1) :=
  (length_encList_le _ A h).trans (Nat.mul_le_mul_right _ hR)

/-! ### Block copies and block-diagonal matrices -/

theorem length_inlL (m n : ℕ) (v : FVec) : (inlL m n v).length = m + n := by simp [inlL]

theorem length_inrL (m n : ℕ) (v : FVec) : (inrL m n v).length = m + n := by simp [inrL]

theorem vecB_inlL {e : ℕ} (m n : ℕ) {v : FVec} (h : VecB e v) : VecB e (inlL m n v) := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact h.getD k
  · simp

theorem vecB_inrL {e : ℕ} (m n : ℕ) {v : FVec} (h : VecB e v) : VecB e (inrL m n v) := by
  intro x hx
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · simp
  · exact h.getD _

theorem length_diagL (r₁ c₁ r₂ c₂ : ℕ) (A B : FMat) :
    (diagL r₁ c₁ r₂ c₂ A B).length = r₁ + r₂ := by simp [diagL]

theorem row_diagL {r₁ c₁ r₂ c₂ : ℕ} {A B : FMat} {r : FVec} (hr : r ∈ diagL r₁ c₁ r₂ c₂ A B) :
    r.length = c₁ + c₂ := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  simp

theorem matB_diagL {e : ℕ} (r₁ c₁ r₂ c₂ : ℕ) {A B : FMat} (hA : MatB e A) (hB : MatB e B) :
    MatB e (diagL r₁ c₁ r₂ c₂ A B) := by
  intro r hr x hx
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  split_ifs
  · exact (hA.getD i).getD j
  · simp
  · simp
  · exact (hB.getD _).getD _

theorem len_diagL_le {e r₁ c₁ r₂ c₂ : ℕ} {A B : FMat} (hA : MatB e A) (hB : MatB e B) :
    (QTMTInst.encFMat (diagL r₁ c₁ r₂ c₂ A B)).length ≤
      (r₁ + r₂) * (2 * ((c₁ + c₂) * (2 * e + 1)) + 1) :=
  len_mat_le (fun r hr => len_vec_le (matB_diagL r₁ c₁ r₂ c₂ hA hB r hr) (row_diagL hr).le)
    (length_diagL _ _ _ _ _ _).le

/-! ### Answers -/

/-- **The entries of an answer have encoded length at most `e`**: those of the action matrices,
numerator and denominator vectors of `E`, of `π`, of the relations of the model and of `toModel`,
the parts that `sumOut` copies. -/
structure OutB (e : ℕ) (o : ReprRedOut) : Prop where
  act : ∀ A ∈ o.modE.act, MatB e A
  numA : ∀ v ∈ o.modE.A, VecB e v
  denB : ∀ v ∈ o.modE.B, VecB e v
  pi : MatB e o.pi
  rel : ∀ v ∈ o.model.rel, VecB e v
  toModel : MatB e o.toModel

theorem OutB.mono {e e' : ℕ} {o : ReprRedOut} (h : OutB e o) (he : e ≤ e') : OutB e' o :=
  ⟨fun A hA => (h.act A hA).mono he, fun v hv => (h.numA v hv).mono he,
    fun v hv => (h.denB v hv).mono he, h.pi.mono he, fun v hv => (h.rel v hv).mono he,
    h.toModel.mono he⟩

theorem outB_emptyOut (e : ℕ) : OutB e W10Cogen.emptyOut :=
  ⟨fun _ h => by simp [W10Cogen.emptyOut] at h, fun _ h => by simp [W10Cogen.emptyOut] at h,
    fun _ h => by simp [W10Cogen.emptyOut] at h, fun _ h => by simp [W10Cogen.emptyOut] at h,
    fun _ h => by simp [W10Cogen.emptyOut] at h, fun _ h => by simp [W10Cogen.emptyOut] at h⟩

theorem vecsB_append {e : ℕ} {m n : ℕ} {A₁ A₂ : List FVec} (h₁ : ∀ v ∈ A₁, VecB e v)
    (h₂ : ∀ v ∈ A₂, VecB e v) : ∀ v ∈ A₁.map (inlL m n) ++ A₂.map (inrL m n), VecB e v := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact vecB_inlL m n (h₁ w hw)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hv
    exact vecB_inrL m n (h₂ w hw)

theorem matB_getD_list {e : ℕ} {As : List FMat} (h : ∀ A ∈ As, MatB e A) (j : ℕ) :
    MatB e (As.getD j []) := by
  rw [List.getD_eq_getElem?_getD]
  rcases hk : As[j]? with _ | B
  · intro r hr
    simp at hr
  · exact h B (List.mem_of_getElem? hk)

theorem OutB.sumOut {e : ℕ} {o₁ o₂ : ReprRedOut} (h₁ : OutB e o₁) (h₂ : OutB e o₂) :
    OutB e (sumOut o₁ o₂) := by
  refine ⟨fun A hA => ?_, vecsB_append h₁.numA h₂.numA, vecsB_append h₁.denB h₂.denB,
    matB_diagL _ _ _ _ h₁.pi h₂.pi, vecsB_append h₁.rel h₂.rel,
    matB_diagL _ _ _ _ h₁.toModel h₂.toModel⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA
  exact matB_diagL _ _ _ _ (matB_getD_list h₁.act j) (matB_getD_list h₂.act j)

/-- The encoding length of the summands of the model of an answer. -/
noncomputable def summ (o : ReprRedOut) : ℕ := (encList SumPres.enc o.model.summands).length

/-- **The size parameters of an answer**: the dimension of `E`, the numbers of action matrices,
numerator, denominator and relation vectors, and the encoding length of the summands. -/
noncomputable def cnt (o : ReprRedOut) : ℕ :=
  o.modE.dim + o.modE.act.length + o.modE.A.length + o.modE.B.length + o.model.rel.length + summ o

theorem cnt_emptyOut : cnt W10Cogen.emptyOut = 0 := rfl

theorem cnt_sumOut (o₁ o₂ : ReprRedOut) : cnt (sumOut o₁ o₂) ≤ cnt o₁ + cnt o₂ := by
  have h : summ (sumOut o₁ o₂) = summ o₁ + summ o₂ := by
    simp only [summ, sumOut, sumModel, encList_append, List.length_append]
  simp only [cnt, h]
  simp only [sumOut, sumQ, sumModel, List.length_map, List.length_range, List.length_append]
  have := max_le_add_of_nonneg (Nat.zero_le o₁.modE.act.length) (Nat.zero_le o₂.modE.act.length)
  omega

/-! ### The dimension of a model -/

theorem size_le (S : SumPres) : S.size ≤ 2 * (SumPres.enc S).length ^ 3 := by
  have hl : (SumPres.enc S).length = (SumPres.encTup (SumPres.equivTuple S)).length := by
    rw [SumPres.enc, encOfEquiv_apply]
  simp only [SumPres.encTup, SumPres.equivTuple, Equiv.coe_fn_mk, length_encPair, encUnary_apply,
    List.length_replicate] at hl
  set x := (SumPres.enc S).length
  have hpl := SizedListEncoding.length_le (encA := encUnary) (encL := encList encUnary) S.field.poly
  have h1 : S.a ≤ x := by omega
  have h2 : S.b ≤ x := by omega
  have h3 : S.field.deg ≤ x := by
    have : S.field.deg ≤ S.field.poly.length := Nat.sub_le _ _
    omega
  have : S.a * S.b * S.field.deg ≤ x * x * x := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
  rw [SumPres.size]
  nlinarith

theorem sum_cube_le (l : List ℕ) : (l.map fun x => 2 * x ^ 3).sum ≤ 2 * l.sum ^ 3 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have : a ^ 3 + l.sum ^ 3 ≤ (a + l.sum) ^ 3 := by
      nlinarith [Nat.zero_le a, Nat.zero_le l.sum, Nat.zero_le (a * l.sum)]
    nlinarith

theorem sum_len_le {α : Type} (enc : α ↪ List Bool) (l : List α) :
    (l.map fun x => (enc x).length).sum ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
    omega

theorem dim_le_summ (M : ModelPres) :
    M.dim ≤ 2 * (encList SumPres.enc M.summands).length ^ 3 := by
  rw [ModelPres.dim]
  calc (M.summands.map SumPres.size).sum
      ≤ (M.summands.map fun S => 2 * (SumPres.enc S).length ^ 3).sum :=
        List.sum_le_sum fun S _ => size_le S
    _ = ((M.summands.map fun S => (SumPres.enc S).length).map fun x => 2 * x ^ 3).sum := by
        rw [List.map_map]
        rfl
    _ ≤ 2 * (M.summands.map fun S => (SumPres.enc S).length).sum ^ 3 := sum_cube_le _
    _ ≤ 2 * (encList SumPres.enc M.summands).length ^ 3 := by
        have := sum_len_le SumPres.enc M.summands
        have := Nat.pow_le_pow_left this 3
        omega

/-! ### The encoding length of a direct sum -/

theorem len_list_le {α : Type} (enc : α ↪ List Bool) {X R : ℕ} {l : List α}
    (h : ∀ a ∈ l, (enc a).length ≤ X) (hR : l.length ≤ R) :
    (encList enc l).length ≤ R * (2 * X + 1) :=
  (length_encList_le enc l h).trans (Nat.mul_le_mul_right _ hR)

/-- The bound on a vector of length at most `N` with entries of size `e`. -/
def v0 (N e : ℕ) : ℕ := (N + 1) * (2 * e + 1)

/-- The bound on a matrix with at most `N` rows and columns (or a list of at most `N` vectors). -/
def m0 (N e : ℕ) : ℕ := (N + 1) * (2 * v0 N e + 1)

/-- The bound on a list of at most `N` matrices with at most `N` rows and columns. -/
def bnd (N e : ℕ) : ℕ := (N + 1) * (2 * m0 N e + 1)

theorem bnd_mono {N N' e e' : ℕ} (hN : N ≤ N') (he : e ≤ e') : bnd N e ≤ bnd N' e' := by
  unfold bnd m0 v0
  gcongr

theorem le_mul_succ (N x : ℕ) : x ≤ (N + 1) * (2 * x + 1) := by nlinarith

theorem v0_le_m0 (N e : ℕ) : v0 N e ≤ m0 N e := le_mul_succ N _

theorem m0_le_bnd (N e : ℕ) : m0 N e ≤ bnd N e := le_mul_succ N _

theorem le_v0 (N e : ℕ) : N + 1 ≤ v0 N e := by
  unfold v0
  nlinarith

theorem diag_le_m0 {r c N e : ℕ} (hr : r ≤ N) (hc : c ≤ N) :
    r * (2 * (c * (2 * e + 1)) + 1) ≤ m0 N e := by
  unfold m0 v0
  gcongr <;> omega

theorem len_vecsL_le {e d N : ℕ} {A : List FVec} (hA : ∀ v ∈ A, VecB e v)
    (hlen : ∀ v ∈ A, v.length = d) (hd : d ≤ N) (hR : A.length ≤ N) :
    (encList QTMTInst.encFVec A).length ≤ m0 N e :=
  len_list_le _ (X := v0 N e) (fun v hv => len_vec_le (hA v hv) ((hlen v hv).le.trans (by omega)))
    (by omega)

theorem length_sumL {m n : ℕ} {A₁ A₂ : List FVec} :
    ∀ v ∈ A₁.map (inlL m n) ++ A₂.map (inrL m n), v.length = m + n := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv <;> obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
  · exact length_inlL _ _ _
  · exact length_inrL _ _ _

theorem dim_sumModel (M₁ M₂ : ModelPres) : (sumModel M₁ M₂).dim = M₁.dim + M₂.dim := by
  simp only [sumModel, ModelPres.dim, List.map_append, List.sum_append]

/-- **The encoding length of a direct sum** is bounded by `bnd` of its size parameter (including
the dimension of its model) and of the size of the entries, up to a constant factor. -/
theorem len_sumOut_le {e : ℕ} {o₁ o₂ : ReprRedOut} (h₁ : OutB e o₁) (h₂ : OutB e o₂) :
    (ReprRedOut.enc (sumOut o₁ o₂)).length ≤
      100 * bnd (cnt (sumOut o₁ o₂) + (sumOut o₁ o₂).model.dim) e := by
  set s := sumOut o₁ o₂ with hs
  set N := cnt s + s.model.dim
  have hB : OutB e s := OutB.sumOut h₁ h₂
  have hd : o₁.modE.dim + o₂.modE.dim ≤ N := by
    change s.modE.dim ≤ N
    simp only [N, cnt]
    omega
  have hm : o₁.model.dim + o₂.model.dim ≤ N := by
    rw [← dim_sumModel]
    change s.model.dim ≤ N
    omega
  have hact : s.modE.act.length ≤ N := by simp only [N, cnt]; omega
  have hA : s.modE.A.length ≤ N := by simp only [N, cnt]; omega
  have hBl : s.modE.B.length ≤ N := by simp only [N, cnt]; omega
  have hrel : s.model.rel.length ≤ N := by simp only [N, cnt]; omega
  have hsm : summ s ≤ N := by simp only [N, cnt]; omega
  have hv := le_v0 N e
  have hvm := v0_le_m0 N e
  have hmb := m0_le_bnd N e
  have h1 : (encList QTMTInst.encFMat s.modE.act).length ≤ bnd N e := by
    refine len_list_le _ (X := m0 N e) (fun A hA' => ?_) (by omega)
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hA'
    exact (len_diagL_le (matB_getD_list h₁.act j) (matB_getD_list h₂.act j)).trans
      (diag_le_m0 hd hd)
  have h2 : (encList QTMTInst.encFVec s.modE.A).length ≤ m0 N e :=
    len_vecsL_le hB.numA length_sumL hd hA
  have h3 : (encList QTMTInst.encFVec s.modE.B).length ≤ m0 N e :=
    len_vecsL_le hB.denB length_sumL hd hBl
  have hpi : (QTMTInst.encFMat s.pi).length ≤ m0 N e :=
    (len_diagL_le h₁.pi h₂.pi).trans (diag_le_m0 hd hd)
  have hrel' : (encList QTMTInst.encFVec s.model.rel).length ≤ m0 N e :=
    len_vecsL_le hB.rel length_sumL hm hrel
  have htm : (QTMTInst.encFMat s.toModel).length ≤ m0 N e :=
    (len_diagL_le h₁.toModel h₂.toModel).trans (diag_le_m0 hm hd)
  have hmod : (ModelPres.enc s.model).length = 2 * summ s + 1 +
      (encList QTMTInst.encFVec s.model.rel).length := by
    rw [ModelPres.enc, encOfEquiv_apply]
    simp only [Equiv.coe_fn_mk, length_encPair]
    rfl
  have hio : (QTMTInst.encFMat s.iota).length = 0 := rfl
  have hker : (encList (encPair (encOption (encPair encUnary encBool))
      (encPair encUnary QTMTInst.encFMat)) s.ker).length = 0 := rfl
  have hdI : s.modI.dim ≤ N := hd
  have hdE : s.modE.dim ≤ N := hd
  have h1' : (encList QTMTInst.encFMat s.modI.act).length ≤ bnd N e := h1
  have h2' : (encList QTMTInst.encFVec s.modI.A).length ≤ m0 N e := h2
  have h3' : (encList QTMTInst.encFVec s.modI.B).length ≤ m0 N e := h3
  rw [ReprRedOut.enc, encOfEquiv_apply]
  simp only [ReprRedOut.equivTuple, Equiv.coe_fn_mk, length_encPair, encUnary_apply,
    List.length_replicate]
  rw [hio, hker, hmod]
  omega

/-! ### The repeated direct sum -/

/-- **The repeated direct sum** of a list of answers. -/
noncomputable def sumFold (L : List ReprRedOut) : ReprRedOut := L.foldl sumOut W10Cogen.emptyOut

theorem cnt_le_len (o : ReprRedOut) : cnt o ≤ 6 * (ReprRedOut.enc o).length := by
  have h1 := SizedListEncoding.length_le (encA := QTMTInst.encFMat)
    (encL := encList QTMTInst.encFMat) o.modE.act
  have h2 := SizedListEncoding.length_le (encA := QTMTInst.encFVec)
    (encL := encList QTMTInst.encFVec) o.modE.A
  have h3 := SizedListEncoding.length_le (encA := QTMTInst.encFVec)
    (encL := encList QTMTInst.encFVec) o.modE.B
  have h4 := SizedListEncoding.length_le (encA := QTMTInst.encFVec)
    (encL := encList QTMTInst.encFVec) o.model.rel
  have hm : (ModelPres.enc o.model).length =
      2 * summ o + 1 + (encList QTMTInst.encFVec o.model.rel).length := by
    rw [ModelPres.enc, encOfEquiv_apply]
    simp only [Equiv.coe_fn_mk, length_encPair]
    rfl
  obtain ⟨n, hn⟩ : ∃ n, (ReprRedOut.enc o).length = n := ⟨_, rfl⟩
  rw [hn]
  rw [ReprRedOut.enc, encOfEquiv_apply] at hn
  simp only [ReprRedOut.equivTuple, Equiv.coe_fn_mk, length_encPair, encUnary_apply,
    List.length_replicate] at hn
  simp only [cnt]
  omega

/-- The entries of an answer are bounded by its encoding length. -/
theorem outB_len (o : ReprRedOut) : OutB (ReprRedOut.enc o).length o := by
  have hm : (ModelPres.enc o.model).length =
      2 * summ o + 1 + (encList QTMTInst.encFVec o.model.rel).length := by
    rw [ModelPres.enc, encOfEquiv_apply]
    simp only [Equiv.coe_fn_mk, length_encPair]
    rfl
  obtain ⟨n, hl⟩ : ∃ n, (ReprRedOut.enc o).length = n := ⟨_, rfl⟩
  rw [hl]
  rw [ReprRedOut.enc, encOfEquiv_apply] at hl
  simp only [ReprRedOut.equivTuple, Equiv.coe_fn_mk, length_encPair, encUnary_apply,
    List.length_replicate] at hl
  have elt : ∀ {v : FVec} {X : ℕ}, (QTMTInst.encFVec v).length ≤ X → VecB X v :=
    fun {v X} h x hx => (SizedListEncoding.length_elem_le (encA := QTMTInst.encElt)
      (encL := encList QTMTInst.encElt) v x hx).trans h
  have mat : ∀ {A : FMat} {X : ℕ}, (QTMTInst.encFMat A).length ≤ X → MatB X A :=
    fun {A X} h r hr => elt ((SizedListEncoding.length_elem_le (encA := QTMTInst.encFVec)
      (encL := encList QTMTInst.encFVec) A r hr).trans h)
  refine ⟨fun A hA => mat ?_, fun v hv => elt ?_, fun v hv => elt ?_, mat ?_, fun v hv => elt ?_,
    mat ?_⟩
  · have := SizedListEncoding.length_elem_le (encA := QTMTInst.encFMat)
      (encL := encList QTMTInst.encFMat) _ A hA
    omega
  · have := SizedListEncoding.length_elem_le (encA := QTMTInst.encFVec)
      (encL := encList QTMTInst.encFVec) _ v hv
    omega
  · have := SizedListEncoding.length_elem_le (encA := QTMTInst.encFVec)
      (encL := encList QTMTInst.encFVec) _ v hv
    omega
  · omega
  · have := SizedListEncoding.length_elem_le (encA := QTMTInst.encFVec)
      (encL := encList QTMTInst.encFVec) _ v hv
    omega
  · omega

theorem sum_len_prefix {C L : List ReprRedOut} (h : C <+: L) :
    (C.map fun o => (ReprRedOut.enc o).length).sum ≤ (encList ReprRedOut.enc L).length :=
  (sum_len_le _ C).trans (length_encList_sublist _ h.sublist)

/-- The invariant of the repeated direct sum after consuming `C`: the accumulator is empty or a
direct sum, its entries are bounded by the encoding length of the whole list, and its size
parameter is at most the sum of those of the consumed answers. -/
def FoldInv (L C : List ReprRedOut) (s : ReprRedOut) : Prop :=
  (s = W10Cogen.emptyOut ∨ ∃ o₁ o₂, s = sumOut o₁ o₂ ∧ OutB (encList ReprRedOut.enc L).length o₁ ∧
      OutB (encList ReprRedOut.enc L).length o₂) ∧
    OutB (encList ReprRedOut.enc L).length s ∧ cnt s ≤ (C.map cnt).sum

/-- The size bound of the repeated direct sum. -/
noncomputable def foldSize (L : List ReprRedOut) : ℕ :=
  (ReprRedOut.enc W10Cogen.emptyOut).length +
    100 * bnd (6 * (encList ReprRedOut.enc L).length +
      2 * (6 * (encList ReprRedOut.enc L).length) ^ 3) (encList ReprRedOut.enc L).length

/-- **The repeated direct sum runs in polynomial time.** -/
theorem sumFold_polyTime :
    ComputableInPolyTime sumFold (encList ReprRedOut.enc) ReprRedOut.enc := by
  refine (ComputableInPolyTime.foldl_spec (encA := ReprRedOut.enc) (encL := encList ReprRedOut.enc)
    (list := fun L => L) (init := fun _ => W10Cogen.emptyOut) (step := sumOut)
    ComputableInPolyTime.id' (ComputableInPolyTime.const _) sumOut_polyTime FoldInv
    (fun L => ⟨Or.inl rfl, outB_emptyOut _, by simp [cnt_emptyOut]⟩) ?_
    (size := foldSize) ?_ ?_).1
  · rintro L C s v hpre ⟨-, hB, hc⟩
    have hv : v ∈ L := hpre.subset (List.mem_append_right _ (List.mem_singleton_self v))
    have hvB : OutB (encList ReprRedOut.enc L).length v :=
      (outB_len v).mono (SizedListEncoding.length_elem_le (encA := ReprRedOut.enc) L v hv)
    refine ⟨Or.inr ⟨s, v, rfl, hB, hvB⟩, hB.sumOut hvB, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    exact (cnt_sumOut s v).trans (by omega)
  · unfold foldSize bnd
    refine PolyBounded.add (PolyBounded.const _) (PolyBounded.mul (PolyBounded.const _) ?_)
    have hn : PolyBounded (fun L : List ReprRedOut => (encList ReprRedOut.enc L).length)
        fun L => (encList ReprRedOut.enc L).length := PolyBounded.self
    have hN : PolyBounded (fun L : List ReprRedOut => (encList ReprRedOut.enc L).length)
        fun L => 6 * (encList ReprRedOut.enc L).length +
          2 * (6 * (encList ReprRedOut.enc L).length) ^ 3 + 1 :=
      ((PolyBounded.const 6).mul hn).add (((PolyBounded.const 2).mul
        (((PolyBounded.const 6).mul hn).pow 3))) |>.add (PolyBounded.const 1)
    exact hN.mul (((PolyBounded.const 2).mul (hN.mul (((PolyBounded.const 2).mul
      (hN.mul (((PolyBounded.const 2).mul hn).add (PolyBounded.const 1)))).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1))
  · rintro L C s hpre ⟨hs, hB, hc⟩
    rcases hs with rfl | ⟨o₁, o₂, rfl, hB₁, hB₂⟩
    · unfold foldSize
      omega
    · -- the size parameter of the accumulator
      have hc' : cnt (sumOut o₁ o₂) ≤ 6 * (encList ReprRedOut.enc L).length := by
        refine hc.trans ?_
        have : (C.map cnt).sum ≤ (C.map fun o => 6 * (ReprRedOut.enc o).length).sum :=
          List.sum_le_sum fun o _ => cnt_le_len o
        rw [List.sum_map_mul_left] at this
        have := sum_len_prefix hpre
        omega
      have hm : (sumOut o₁ o₂).model.dim ≤ 2 * (6 * (encList ReprRedOut.enc L).length) ^ 3 := by
        refine (dim_le_summ _).trans ?_
        have : summ (sumOut o₁ o₂) ≤ cnt (sumOut o₁ o₂) := by simp only [cnt]; omega
        have := Nat.pow_le_pow_left (this.trans hc') 3
        change 2 * summ (sumOut o₁ o₂) ^ 3 ≤ _
        omega
      have := len_sumOut_le hB₁ hB₂
      have := bnd_mono (N := cnt (sumOut o₁ o₂) + (sumOut o₁ o₂).model.dim)
        (e := (encList ReprRedOut.enc L).length) (add_le_add hc' hm) le_rfl
      unfold foldSize
      omega

end GroupIso.W14Cogen
