import GroupIso.GroupIsoSec.CohomTransport.Restrict.Cochain
import GroupIso.GroupIsoSec.CohomTransport.Restrict.Tensor
import GroupIso.GroupIsoSec.CohomTransport.Restrict.SLPEval
import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.Defs

/-!
# The action data of elements of `Γ`

For an instance of `group:cohomology-problem` (`CohomTransInst`, `group:problem-and-main-results`), an element
`g ∈ Γ` acts through its permutation of `Ω`, the automorphism `β_g` of `Q`, the matrices `α_k(g)`
of the arguments, and the translation `ĉ_g` of the affine action. These are given on the
generators of `Γ` only. This file computes them for products and inverses (`group:cost`,
"shared straight-line programs for evaluating their actions"), so that straight-line programs
(`slpEval`) evaluate them on any element given by a program in the generators.

* `EData`: the listed data `(σ, b, as, ais, c)` of an element: its image list, the images of
  `β_g`, the matrices `α_k(g)` and `α_k(g⁻¹)`, and a cochain representing `ĉ_g`.
* `actC`: the action `(g f)(q) = α_g f(β_g⁻¹ q)` on listed cochains, through the matrix of the
  tensor module (`tensorMatP`); `decCochain_actC` identifies it with `CohomTransInst.act`.
* `edOne`, `edMul`, `edInv`: the data of `1`, of products (`ĉ_{gh} = ĉ_g + g ĉ_h`) and of inverses
  (`ĉ_{g⁻¹} = -g⁻¹ ĉ_g`), in normal form.
* `edGen`, `genData`: the data of the generators; the inverse matrices are computed with
  `matInvP`.
* `ERel`: the data represent `g`, for the action data `ρ, α, β` and a lift `ĉ` of the
  translations; `eRel_one`, `eRel_mul`, `eRel_inv`, `genData_rel`: the operations are correct.

The parameters `(p, m, n, j, dims, shape, D, L)` (`EPar`) are read from the instance; the
dimension `D` of `Z_B` and the number `L = |Q|^j` of cochain values are read from the listed
point `x` (`parOf`), so that no product of dimensions is formed on invalid instances.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open GroupIso.GroupIsoSec.CohomAlg GroupIso.CayleyTable Matrix

/-! ### Definitions -/

/-- The permutation of `Fin |T|` underlying an automorphism of a table group. -/
def tperm {T : CayleyTable} {hT : IsGroupTable T} (e : TableAut hT) : Equiv.Perm (Fin T.length) :=
  letI := hT.group; e.toEquiv

/-- The position of the value of `g f` at the tuple with position `t`: the position of
`β_g⁻¹` applied to the tuple, for cochains of degree `j ∈ {1, 2}` on a group of order `n`, where
`binv` lists the images of `β_g⁻¹`. -/
def reidx (n j : ℕ) (binv : List ℕ) (t : ℕ) : ℕ :=
  if j == 1 then binv.getD t 0 else binv.getD (t / n) 0 * n + binv.getD (t % n) 0

/-- The action `(g f)(q) = α_g f(β_g⁻¹ q)` on a listed cochain `f` with `L` values in `F_p^D`,
where `b` lists the images of `β_g`, and `as`, `ais` list the matrices `α_k(g)` and their
inverses. -/
def actC (p n j D L : ℕ) (dims : List ℕ) (sh : List (List (ℕ × Bool × ℕ))) (b : List ℕ)
    (as ais : List FMat) (f : List FVec) : List FVec :=
  (List.range L).map fun t =>
    matVecP p D (tensorMatP p D dims as ais sh) (f.getD (reidx n j (permInv n b) t) [])

/-- The listed action data of an element `g ∈ Γ`: its image list, the images of `β_g`, the
matrices `α_k(g)`, the matrices `α_k(g⁻¹)`, and a cochain representing `ĉ_g`. -/
abbrev EData : Type := List ℕ × List ℕ × List FMat × List FMat × List FVec

/-- The parameters `(p, m, n, j, dims, shape, D, L)`: the characteristic, the degree of `Ω`, the
order of `Q`, the cohomological degree, the argument dimensions, the shape of `Z_B` in tuple form,
the dimension of `Z_B`, and the number of values of a cochain. -/
abbrev EPar : Type := ℕ × ℕ × ℕ × ℕ × List ℕ × List (List (ℕ × Bool × ℕ)) × ℕ × ℕ

/-- The data of the identity. -/
def edOne (par : EPar) : EData :=
  (List.range par.2.1, List.range par.2.2.1,
    (List.range par.2.2.2.2.1.length).map (fun k => idMatP par.1 (par.2.2.2.2.1.getD k 0)),
    (List.range par.2.2.2.2.1.length).map (fun k => idMatP par.1 (par.2.2.2.2.1.getD k 0)),
    cochZeroP par.1 par.2.2.2.2.2.2.1 par.2.2.2.2.2.2.2)

/-- The data of a product `g h`: `ĉ_{gh} = ĉ_g + g ĉ_h`. -/
def edMul (par : EPar) (a b : EData) : EData :=
  (pmul par.2.1 a.1 b.1, pmul par.2.2.1 a.2.1 b.2.1,
    (List.range par.2.2.2.2.1.length).map (fun k => matMulP par.1 (par.2.2.2.2.1.getD k 0)
      (a.2.2.1.getD k []) (b.2.2.1.getD k [])),
    (List.range par.2.2.2.2.1.length).map (fun k => matMulP par.1 (par.2.2.2.2.1.getD k 0)
      (b.2.2.2.1.getD k []) (a.2.2.2.1.getD k [])),
    cochAddP par.1 par.2.2.2.2.2.2.1 par.2.2.2.2.2.2.2 a.2.2.2.2
      (actC par.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2.2.2.1 par.2.2.2.2.2.2.2 par.2.2.2.2.1
        par.2.2.2.2.2.1 a.2.1 a.2.2.1 a.2.2.2.1 b.2.2.2.2))

/-- The data of an inverse `g⁻¹`: `ĉ_{g⁻¹} = -g⁻¹ ĉ_g`. -/
def edInv (par : EPar) (a : EData) : EData :=
  (permInv par.2.1 a.1, permInv par.2.2.1 a.2.1,
    (List.range par.2.2.2.2.1.length).map (fun k => normMatP par.1 (par.2.2.2.2.1.getD k 0)
      (a.2.2.2.1.getD k [])),
    (List.range par.2.2.2.2.1.length).map (fun k => normMatP par.1 (par.2.2.2.2.1.getD k 0)
      (a.2.2.1.getD k [])),
    cochNegP par.1 par.2.2.2.2.2.2.1 par.2.2.2.2.2.2.2
      (actC par.1 par.2.2.1 par.2.2.2.1 par.2.2.2.2.2.2.1 par.2.2.2.2.2.2.2 par.2.2.2.2.1
        par.2.2.2.2.2.1 (permInv par.2.2.1 a.2.1) a.2.2.2.1 a.2.2.1 a.2.2.2.2))

/-- The matrix `α_k` of the generator with index `r`, in normal form (the identity when `alphaΓ`
lists no row for `r`, as in `HomOnGens`). -/
def genMat (p : ℕ) (dims : List ℕ) (alphaΓ : List (List FMat)) (r k : ℕ) : FMat :=
  if r < alphaΓ.length then normMatP p (dims.getD k 0) (matAt alphaΓ r k)
  else idMatP p (dims.getD k 0)

/-- The data of the generator with index `r`, listed by `σ` with `β` listed by `b` and
translation `c`. -/
def edGen (par : EPar) (alphaΓ : List (List FMat)) (r : ℕ) (σ b : List ℕ) (c : List FVec) :
    EData :=
  (pnorm par.2.1 σ, pnorm par.2.2.1 b,
    (List.range par.2.2.2.2.1.length).map (fun k => genMat par.1 par.2.2.2.2.1 alphaΓ r k),
    (List.range par.2.2.2.2.1.length).map (fun k => matInvP par.1 (par.2.2.2.2.1.getD k 0)
      (genMat par.1 par.2.2.2.2.1 alphaΓ r k)),
    normCochP par.1 par.2.2.2.2.2.2.1 par.2.2.2.2.2.2.2 c)

/-- The parameters of an instance; `D` and `L` are read from the listed point `x`. -/
def parOf (I : CohomTransInst) : EPar :=
  (I.base.p, I.base.m, I.base.Q.length, I.j, I.dims, shapeT I.shape, H1Triv.dimZ I.x, I.x.length)

/-- The data of the generators of `Γ`. -/
def genData (I : CohomTransInst) : List EData :=
  (List.range I.base.Γgens.length).map fun r =>
    edGen (parOf I) I.alphaΓ r (I.base.Γgens.getD r []) (I.base.βgens.getD r []) (I.c.getD r [])

/-- The data of the elements computed by a straight-line program in the generators of `Γ`. -/
def evalData (I : CohomTransInst) (P : SLP) : List EData :=
  slpEval edOne edMul edInv (parOf I) (genData I) P

/-! ### The relation -/

section Rel

variable (I : CohomTransInst) (hQ : IsGroupTable I.base.Q)
  (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)))
  (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))
  (β : I.base.Γ →* TableAut hQ) (ch : I.base.Γ → I.Cochain hQ)

/-- The listed data `a` are those of `g ∈ Γ`: `a.1` lists `g`, `a.2.1` lists `β_g`, the matrices
decode to `α_k(g)` and their inverses, and the cochain is a well-formed cocycle modulo `P_B`
representing `ĉ_g` modulo `P`. -/
def ERel (a : EData) (g : I.base.Γ) : Prop :=
  PermRep I.base.m a.1 g.1 ∧ PermRep I.base.Q.length a.2.1 (tperm (β g)) ∧
    FacOK I.base.p I.dims a.2.2.1 a.2.2.2.1 (fun k => α k g) ∧
    (a.2.2.2.2.length = I.base.Q.length ^ I.j ∧
      ∀ v ∈ a.2.2.2.2, WellFormedVec I.base.p 1 I.D v) ∧
    I.IsCocycle hQ ρ (I.decCochain hQ a.2.2.2.2) ∧
    I.decCochain hQ a.2.2.2.2 - ch g ∈ I.Psp hQ ρ

end Rel

/-! ### Lemmas on lists -/

section Lists

variable {p : ℕ} [hp : Fact p.Prime]

theorem tperm_mul {T : CayleyTable} {hT : IsGroupTable T} (e e' : TableAut hT) :
    tperm (e * e') = tperm e * tperm e' := rfl

theorem tperm_inv {T : CayleyTable} {hT : IsGroupTable T} (e : TableAut hT) :
    tperm e⁻¹ = (tperm e)⁻¹ := rfl

/-- `reidx` reads the tuple `σ ∘ q`, for `binv` listing `σ`. -/
theorem reidx_cochainIndex {n j : ℕ} (hj : j = 1 ∨ j = 2) {σ : Equiv.Perm (Fin n)}
    {binv : List ℕ} (hb : PermRep n binv σ) (q : Fin j → Fin n) :
    reidx n j binv (cochainIndex n q) = cochainIndex n (fun t => σ (q t)) := by
  rcases hj with rfl | rfl
  · simp only [reidx, cochainIndex, List.ofFn_succ, List.ofFn_zero, List.foldl_cons,
      List.foldl_nil, zero_mul, zero_add, beq_self_eq_true, ite_true]
    exact hb.2 (q 0)
  · have hq1 := (q 1).2
    have e1 : (↑(q 0) * n + ↑(q 1)) / n = q 0 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hq1, zero_add]
    have e2 : (↑(q 0) * n + ↑(q 1)) % n = q 1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq1]
    simp only [reidx, cochainIndex, List.ofFn_succ, List.ofFn_zero, List.foldl_cons,
      List.foldl_nil, zero_mul, zero_add, Fin.succ_zero_eq_one, Nat.reduceBEq, Bool.false_eq_true,
      ite_false]
    simp only [e1, e2]
    rw [hb.2 (q 0), hb.2 (q 1)]

theorem cochainIndex_lt {n j : ℕ} (hj : j = 1 ∨ j = 2) (q : Fin j → Fin n) :
    cochainIndex n q < n ^ j := by
  rcases hj with rfl | rfl
  · simp [cochainIndex]
  · have h0 := (q 0).2
    have h1 := (q 1).2
    simp only [cochainIndex, List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil,
      zero_mul, zero_add]
    simp only [Fin.succ_zero_eq_one]
    nlinarith

/-- The decoding of a listed cochain of the form `(range L).map F`, `L = n^j`. -/
theorem decCochain_map_range (I : CohomTransInst) (hj : I.j = 1 ∨ I.j = 2)
    (hQ : IsGroupTable I.base.Q) {L : ℕ} (hL : L = I.base.Q.length ^ I.j) (F : ℕ → FVec) :
    I.decCochain hQ ((List.range L).map F) =
      fun q => decVec (decFp I.base.p) I.D (F (cochainIndex I.base.Q.length q)) := by
  funext q
  rw [CohomTransInst.decCochain, getD_map_range _ _ (hL ▸ cochainIndex_lt hj q)]

omit hp in
theorem facOK_map {dims : List ℕ} {M : (k : ℕ) → Matrix (Fin (dims.getD k 0))
    (Fin (dims.getD k 0)) (ZMod p)} {F G : ℕ → FMat}
    (hF : ∀ k < dims.length, decMat (decFp p) (dims.getD k 0) (dims.getD k 0) (F k) = M k)
    (hG : ∀ k < dims.length, decMat (decFp p) (dims.getD k 0) (dims.getD k 0) (G k) = (M k)⁻¹) :
    FacOK p dims ((List.range dims.length).map F) ((List.range dims.length).map G) M := by
  intro k
  by_cases hk : k < dims.length
  · rw [getD_map_range _ _ hk, getD_map_range _ _ hk]
    exact ⟨hF k hk, hG k hk⟩
  · have h0 : dims.getD k 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
    exact ⟨matrix_subsingleton h0 _ _, matrix_subsingleton h0 _ _⟩

omit hp in
theorem wf_map_range {D L : ℕ} (F : ℕ → FVec) (hF : ∀ t, WellFormedVec p 1 D (F t)) :
    ∀ v ∈ (List.range L).map F, WellFormedVec p 1 D v := by
  intro v hv
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hv
  exact hF t

/-- Matrix inverses from a right inverse. -/
theorem inv_of_mul_eq_one {a : ℕ} {A B : Matrix (Fin a) (Fin a) (ZMod p)} (h : A * B = 1) :
    A⁻¹ = B :=
  Matrix.inv_eq_right_inv h

end Lists

/-! ### Correctness -/

section Spec

variable {I : CohomTransInst} (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} {ch : I.base.Γ → I.Cochain hQ}

include hI

theorem dimZ_eq' : H1Triv.dimZ I.x = I.D := by
  have h := hI.cochains_wf I.x (by simp)
  have hn : 0 < I.base.Q.length := by
    obtain ⟨e, he, -⟩ := hI.base.table.identity_inverse
    omega
  have hlen : 0 < I.x.length := by rw [h.1]; exact Nat.pow_pos hn
  rw [H1Triv.dimZ, List.getD_eq_getElem _ _ hlen]
  exact (h.2 _ (List.getElem_mem hlen)).1

theorem xlen_eq : I.x.length = I.base.Q.length ^ I.j := (hI.cochains_wf I.x (by simp)).1

theorem parOf_eq : parOf I = (I.base.p, I.base.m, I.base.Q.length, I.j, I.dims, shapeT I.shape,
    I.D, I.base.Q.length ^ I.j) := by
  rw [parOf, dimZ_eq' hI, xlen_eq hI]

omit hI in
theorem twist_zero (hI : I.Valid) : ∀ c ∈ I.shape, ∀ f ∈ c, f.twist = 0 :=
  fun c hc f hf => (hI.factors c hc f hf).2

/-- The listed tensor matrix decodes to `L_g`. -/
theorem decMat_tensorMat {g : I.base.Γ} {as ais : List FMat}
    (hfac : FacOK I.base.p I.dims as ais (fun k => α k g)) :
    decMat (decFp I.base.p) I.D I.D (tensorMatP I.base.p I.D I.dims as ais (shapeT I.shape)) =
      I.LΓ α g := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  exact decMat_tensorMatP hfac I.shape (twist_zero hI)

/-- **The action on listed cochains** decodes to `CohomTransInst.act`. -/
theorem decCochain_actC {g : I.base.Γ} {b : List ℕ} {as ais : List FMat}
    (hb : PermRep I.base.Q.length b (tperm (β g)))
    (hfac : FacOK I.base.p I.dims as ais (fun k => α k g)) (f : List FVec) :
    I.decCochain hQ (actC I.base.p I.base.Q.length I.j I.D (I.base.Q.length ^ I.j) I.dims
      (shapeT I.shape) b as ais f) = I.act hQ α β g (I.decCochain hQ f) := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [actC, decCochain_map_range I hI.degree_mem hQ rfl]
  funext q
  simp only [CohomTransInst.act, CohomTransInst.decCochain]
  rw [decVec_matVecP, decMat_tensorMat hI hfac,
    reidx_cochainIndex hI.degree_mem (permRep_permInv hb) q]
  rfl

theorem decCochain_cochAddP (f g : List FVec) :
    I.decCochain hQ (cochAddP I.base.p I.D (I.base.Q.length ^ I.j) f g) =
      I.decCochain hQ f + I.decCochain hQ g := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [cochAddP, decCochain_map_range I hI.degree_mem hQ rfl]
  funext q
  rw [decVec_vecAddP]
  rfl

theorem decCochain_cochNegP (f : List FVec) :
    I.decCochain hQ (cochNegP I.base.p I.D (I.base.Q.length ^ I.j) f) = -I.decCochain hQ f := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [cochNegP, decCochain_map_range I hI.degree_mem hQ rfl]
  funext q
  rw [decVec_vecNegP]
  rfl

theorem decCochain_cochZeroP :
    I.decCochain hQ (cochZeroP I.base.p I.D (I.base.Q.length ^ I.j)) = 0 := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [cochZeroP, decCochain_map_range I hI.degree_mem hQ rfl]
  funext q
  rw [decVec_normVecP, decVec_nil]
  rfl

theorem decCochain_normCochP (f : List FVec) :
    I.decCochain hQ (normCochP I.base.p I.D (I.base.Q.length ^ I.j) f) = I.decCochain hQ f := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [normCochP, decCochain_map_range I hI.degree_mem hQ rfl]
  funext q
  rw [decVec_normVecP]
  rfl

theorem wf_cochAddP (f g : List FVec) :
    (cochAddP I.base.p I.D (I.base.Q.length ^ I.j) f g).length = I.base.Q.length ^ I.j ∧
      ∀ v ∈ cochAddP I.base.p I.D (I.base.Q.length ^ I.j) f g, WellFormedVec I.base.p 1 I.D v := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  exact ⟨by simp [cochAddP], wf_map_range _ fun t => wellFormed_vecAddP _ _ _⟩

theorem wf_cochNegP (f : List FVec) :
    (cochNegP I.base.p I.D (I.base.Q.length ^ I.j) f).length = I.base.Q.length ^ I.j ∧
      ∀ v ∈ cochNegP I.base.p I.D (I.base.Q.length ^ I.j) f, WellFormedVec I.base.p 1 I.D v := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  exact ⟨by simp [cochNegP], wf_map_range _ fun t => wellFormed_vecNegP _ _⟩

theorem wf_normCochP (f : List FVec) :
    (normCochP I.base.p I.D (I.base.Q.length ^ I.j) f).length = I.base.Q.length ^ I.j ∧
      ∀ v ∈ normCochP I.base.p I.D (I.base.Q.length ^ I.j) f, WellFormedVec I.base.p 1 I.D v := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  exact ⟨by simp [normCochP], wf_map_range _ fun t => wellFormed_normVecP _ _⟩

theorem wf_cochZeroP :
    (cochZeroP I.base.p I.D (I.base.Q.length ^ I.j)).length = I.base.Q.length ^ I.j ∧
      ∀ v ∈ cochZeroP I.base.p I.D (I.base.Q.length ^ I.j), WellFormedVec I.base.p 1 I.D v := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  exact ⟨by simp [cochZeroP], wf_map_range _ fun t => wellFormed_normVecP _ _⟩

variable (hA : I.ActionsOK hQ ρ α β) (hch : I.CocycleOK hQ ρ α β ch)
include hA hch

omit hA in
theorem eRel_one : ERel I hQ ρ α β ch (edOne (parOf I)) 1 := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [parOf_eq hI]
  refine ⟨permRep_range, ?_, ?_, wf_cochZeroP hI, ?_, ?_⟩
  · rw [map_one]; exact permRep_range
  · refine facOK_map (fun k _ => by rw [decMat_idMatP]; exact (map_one (α k)).symm)
      (fun k _ => by
        rw [decMat_idMatP]
        exact (by rw [map_one, inv_one] : (α k 1)⁻¹ = 1).symm)
  · show I.IsCocycle hQ ρ (I.decCochain hQ (cochZeroP I.base.p I.D (I.base.Q.length ^ I.j)))
    rw [decCochain_cochZeroP hI]
    exact isCocycle_zero
  · show I.decCochain hQ (cochZeroP I.base.p I.D (I.base.Q.length ^ I.j)) - ch 1 ∈ _
    rw [decCochain_cochZeroP hI, zero_sub]
    exact neg_mem (ch_one_mem hI hch)

theorem eRel_mul {a b : EData} {g h : I.base.Γ} (ha : ERel I hQ ρ α β ch a g)
    (hb : ERel I hQ ρ α β ch b h) : ERel I hQ ρ α β ch (edMul (parOf I) a b) (g * h) := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  obtain ⟨ha1, ha2, ha3, -, ha5, ha6⟩ := ha
  obtain ⟨hb1, hb2, hb3, -, hb5, hb6⟩ := hb
  rw [parOf_eq hI]
  refine ⟨permRep_pmul ha1 hb1, ?_, ?_, wf_cochAddP hI _ _, ?_, ?_⟩
  · rw [map_mul, tperm_mul]; exact permRep_pmul ha2 hb2
  · refine facOK_map (fun k _ => ?_) (fun k _ => ?_)
    · rw [decMat_matMulP, (ha3 k).1, (hb3 k).1]
      exact (map_mul (α k) g h).symm
    · rw [decMat_matMulP, (ha3 k).2, (hb3 k).2]
      exact (by rw [map_mul, Matrix.mul_inv_rev] :
        (α k (g * h))⁻¹ = (α k h)⁻¹ * (α k g)⁻¹).symm
  · show I.IsCocycle hQ ρ (I.decCochain hQ (cochAddP I.base.p I.D (I.base.Q.length ^ I.j) a.2.2.2.2
      (actC I.base.p I.base.Q.length I.j I.D (I.base.Q.length ^ I.j) I.dims (shapeT I.shape)
        a.2.1 a.2.2.1 a.2.2.2.1 b.2.2.2.2)))
    rw [decCochain_cochAddP hI, decCochain_actC hI ha2 ha3]
    exact isCocycle_add ha5 (isCocycle_act hI hA g hb5)
  · show I.decCochain hQ (cochAddP I.base.p I.D (I.base.Q.length ^ I.j) a.2.2.2.2
      (actC I.base.p I.base.Q.length I.j I.D (I.base.Q.length ^ I.j) I.dims (shapeT I.shape)
        a.2.1 a.2.2.1 a.2.2.2.1 b.2.2.2.2)) - ch (g * h) ∈ _
    rw [decCochain_cochAddP hI, decCochain_actC hI ha2 ha3]
    have h1 := hch.2.1 g h
    have h2 := act_mem_Psp hI hA g hb6
    rw [act_sub] at h2
    have e : I.decCochain hQ a.2.2.2.2 + I.act hQ α β g (I.decCochain hQ b.2.2.2.2) - ch (g * h) =
        (I.decCochain hQ a.2.2.2.2 - ch g) +
          (I.act hQ α β g (I.decCochain hQ b.2.2.2.2) - I.act hQ α β g (ch h)) -
          (ch (g * h) - (ch g + I.act hQ α β g (ch h))) := by abel
    rw [e]
    exact sub_mem (add_mem ha6 h2) h1

theorem eRel_inv {a : EData} {g : I.base.Γ} (ha : ERel I hQ ρ α β ch a g) :
    ERel I hQ ρ α β ch (edInv (parOf I) a) g⁻¹ := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  obtain ⟨ha1, ha2, ha3, -, ha5, ha6⟩ := ha
  have hinv : ∀ k, α k g⁻¹ = (α k g)⁻¹ := fun k =>
    (inv_of_mul_eq_one (by rw [← map_mul, mul_inv_cancel, map_one])).symm
  have hunit : ∀ k, IsUnit (α k g).det := fun k =>
    Matrix.isUnit_det_of_right_inverse (B := α k g⁻¹) (by rw [← map_mul, mul_inv_cancel, map_one])
  have hfac' : FacOK I.base.p I.dims a.2.2.2.1 a.2.2.1 (fun k => α k g⁻¹) := by
    intro k
    refine ⟨by rw [(ha3 k).2]; exact (hinv k).symm, ?_⟩
    rw [(ha3 k).1]
    exact (by rw [hinv, Matrix.nonsing_inv_nonsing_inv _ (hunit k)] :
      (α k g⁻¹)⁻¹ = α k g).symm
  have hb' : PermRep I.base.Q.length (permInv I.base.Q.length a.2.1) (tperm (β g⁻¹)) := by
    rw [map_inv, tperm_inv]; exact permRep_permInv ha2
  rw [parOf_eq hI]
  refine ⟨?_, hb', ?_, wf_cochNegP hI _, ?_, ?_⟩
  · exact permRep_permInv ha1
  · refine facOK_map (fun k _ => ?_) (fun k _ => ?_)
    · rw [decMat_normMatP]; exact (hfac' k).1
    · rw [decMat_normMatP]; exact (hfac' k).2
  · show I.IsCocycle hQ ρ (I.decCochain hQ (cochNegP I.base.p I.D (I.base.Q.length ^ I.j)
      (actC I.base.p I.base.Q.length I.j I.D (I.base.Q.length ^ I.j) I.dims (shapeT I.shape)
        (permInv I.base.Q.length a.2.1) a.2.2.2.1 a.2.2.1 a.2.2.2.2)))
    rw [decCochain_cochNegP hI, decCochain_actC hI hb' hfac']
    exact isCocycle_neg (isCocycle_act hI hA g⁻¹ ha5)
  · show I.decCochain hQ (cochNegP I.base.p I.D (I.base.Q.length ^ I.j)
      (actC I.base.p I.base.Q.length I.j I.D (I.base.Q.length ^ I.j) I.dims (shapeT I.shape)
        (permInv I.base.Q.length a.2.1) a.2.2.2.1 a.2.2.1 a.2.2.2.2)) - ch g⁻¹ ∈ _
    rw [decCochain_cochNegP hI, decCochain_actC hI hb' hfac']
    have h1 := ch_inv_mem hI hch g
    have h2 := act_mem_Psp hI hA g⁻¹ ha6
    rw [act_sub] at h2
    have e : -I.act hQ α β g⁻¹ (I.decCochain hQ a.2.2.2.2) - ch g⁻¹ =
        -(I.act hQ α β g⁻¹ (I.decCochain hQ a.2.2.2.2) - I.act hQ α β g⁻¹ (ch g)) -
          (ch g⁻¹ + I.act hQ α β g⁻¹ (ch g)) := by abel
    rw [e]
    exact sub_mem (neg_mem h2) h1

omit hI hA hch in
theorem forall₂_map_pmap {α' β' γ' : Type*} (l : List α') (F : α' → β') {P : α' → Prop}
    (G : ∀ a, P a → γ') (H : ∀ a ∈ l, P a) (R : β' → γ' → Prop)
    (h : ∀ a (ha : a ∈ l), R (F a) (G a (H a ha))) : List.Forall₂ R (l.map F) (l.pmap G H) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih =>
    exact List.Forall₂.cons (h a (List.mem_cons_self ..))
      (ih (fun a ha => H a (List.mem_cons_of_mem _ ha)) fun a ha => h a (List.mem_cons_of_mem _ ha))

omit hI hA hch in
theorem genData_get (r : ℕ) : edGen (parOf I) I.alphaΓ r (I.base.Γgens.getD r [])
    (I.base.βgens.getD r []) (I.c.getD r []) = edGen (parOf I) I.alphaΓ r (I.base.Γgens.getD r [])
    (I.base.βgens.getD r []) (I.c.getD r []) := rfl

/-- The data of the generators represent the generators. -/
theorem genData_rel : ∃ gs : List I.base.Γ, gs.map Subtype.val = I.base.Γgens.map (decPerm I.base.m) ∧
    List.Forall₂ (ERel I hQ ρ α β ch) (genData I) gs := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  have hmem : ∀ r (hr : r < I.base.Γgens.length), decPerm I.base.m I.base.Γgens[r] ∈ I.base.Γ := by
    intro r hr
    obtain ⟨σ, hσ⟩ := hI.base.perms _ (List.getElem_mem hr)
    rw [decPerm_eq hσ]
    exact mem_genGroup_of_permRep (List.getElem_mem hr) hσ
  refine ⟨(List.range I.base.Γgens.length).pmap
    (fun r hr => (⟨decPerm I.base.m I.base.Γgens[r], hmem r hr⟩ : I.base.Γ))
    (fun r hr => List.mem_range.1 hr), ?_, ?_⟩
  · refine List.ext_getElem (by simp) fun r h1 h2 => ?_
    simp
  · refine forall₂_map_pmap _ _ _ _ _ fun r hr => ?_
    have hr' := List.mem_range.1 hr
    obtain ⟨σ, hσ⟩ := hI.base.perms _ (List.getElem_mem hr')
    have hσΓ : σ ∈ I.base.Γ := mem_genGroup_of_permRep (List.getElem_mem hr') hσ
    have hgσ : (⟨decPerm I.base.m I.base.Γgens[r], hmem r hr'⟩ : I.base.Γ) = ⟨σ, hσΓ⟩ :=
      Subtype.ext (decPerm_eq hσ)
    rw [hgσ, genData_get, parOf_eq hI]
    have hgetΓ : I.base.Γgens.getD r [] = I.base.Γgens[r] := List.getD_eq_getElem _ _ hr'
    have hrβ : r < I.base.βgens.length := by rw [hI.base.beta_len]; exact hr'
    refine ⟨?_, ?_, ?_, wf_normCochP hI _, ?_, ?_⟩
    · rw [hgetΓ]; exact permRep_pnorm hσ
    · exact permRep_pnorm (hA.2.2.1 r hr' σ hσ)
    · have hα : ∀ k < I.dims.length, decMat (decFp I.base.p) (I.d k) (I.d k)
          (genMat I.base.p I.dims I.alphaΓ r k) = α k ⟨σ, hσΓ⟩ := by
        intro k hk
        refine Eq.trans ?_ (hA.2.1 k hk r hr' σ hσ).symm
        rw [genMat]
        split_ifs with hra
        · change decMat (decFp I.base.p) (I.d k) (I.d k)
            (normMatP I.base.p (I.d k) (matAt I.alphaΓ r k)) = _
          rw [decMat_normMatP, List.getD_eq_getElem _ _ (by simpa using hra), List.getElem_map,
            matAt, List.getD_eq_getElem _ _ hra]
        · change decMat (decFp I.base.p) (I.d k) (I.d k) (idMatP I.base.p (I.d k)) = _
          rw [decMat_idMatP, List.getD_eq_default _ _ (by simpa using hra)]
      refine facOK_map (fun k hk => hα k hk) (fun k hk => ?_)
      change decMat (decFp I.base.p) (I.d k) (I.d k)
        (matInvP I.base.p (I.d k) (genMat I.base.p I.dims I.alphaΓ r k)) = _
      rw [decMat_matInvP (B := α k (⟨σ, hσΓ⟩ : I.base.Γ)⁻¹)
        _ _ (by rw [hα k hk, ← map_mul, mul_inv_cancel, map_one]), hα k hk]
      rfl
    · show I.IsCocycle hQ ρ (I.decCochain hQ (normCochP I.base.p I.D (I.base.Q.length ^ I.j)
        (I.c.getD r [])))
      rw [decCochain_normCochP hI]
      by_cases hrc : r < I.c.length
      · rw [List.getD_eq_getElem _ _ hrc]
        exact (hI.subquotient ρ α β hA).1 _ (by simp [List.getElem_mem hrc])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hrc)]
        have h0 : I.decCochain hQ [] = 0 := by
          funext q
          simp only [CohomTransInst.decCochain, List.getD_nil]
          exact decVec_nil I.D
        rw [h0]
        exact isCocycle_zero
    · show I.decCochain hQ (normCochP I.base.p I.D (I.base.Q.length ^ I.j) (I.c.getD r [])) -
        ch _ ∈ _
      rw [decCochain_normCochP hI]
      have := neg_mem (hch.2.2 r hr' σ hσ)
      rwa [neg_sub] at this

/-- **Evaluation of the action data along a straight-line program.** -/
theorem evalData_rel (P : SLP) : ∃ gs : List I.base.Γ,
    gs.map Subtype.val = I.base.Γgens.map (decPerm I.base.m) ∧
      List.Forall₂ (ERel I hQ ρ α β ch) (evalData I P) (P.eval gs) := by
  obtain ⟨gs, hgs, hrel⟩ := genData_rel hI hA hch
  exact ⟨gs, hgs, slpEval_spec (R := ERel I hQ ρ α β ch) (eRel_one hI hch)
    (fun _ _ _ _ ha hb => eRel_mul hI hA hch ha hb) (fun _ _ ha => eRel_inv hI hA hch ha) hrel P⟩

/-- The data of an element given by a straight-line program in the generators of `Γ`. -/
theorem evalData_single {P : SLP} {l : List ℕ} (hP : PermSLP I.base.m I.base.Γgens P [l]) :
    ∃ g : I.base.Γ, PermRep I.base.m l g.1 ∧
      List.Forall₂ (ERel I hQ ρ α β ch) (evalData I P) [g] := by
  obtain ⟨gs, hgs, hrel⟩ := evalData_rel hI hA hch P
  obtain ⟨-, hs, hrep, heval⟩ := hP
  have hmap : (P.eval gs).map Subtype.val = hs := by
    rw [← heval, ← hgs]
    have := SLP.eval_map I.base.Γ.subtype gs P
    simpa using this.symm
  obtain ⟨σ, hσ, rfl⟩ : ∃ σ, PermRep I.base.m l σ ∧ hs = [σ] := by
    cases hrep with
    | cons h hnil => cases hnil; exact ⟨_, h, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : I.base.Γ, P.eval gs = [g] := by
    rcases h : P.eval gs with _ | ⟨g, _ | ⟨g', rest⟩⟩
    · rw [h] at hmap; simp at hmap
    · exact ⟨g, rfl⟩
    · rw [h] at hmap; simp at hmap
  rw [hg] at hmap hrel
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
  exact ⟨g, hmap ▸ hσ, hrel⟩

end Spec

end GroupIso.GroupIsoSec.CohomAlg2
