import GroupIso.ThreeTensor.Alg.Local
import GroupIso.GroupIsoSec.CohomTransport.Restrict.SLPEval
import GroupIso.GroupIsoSec.CohomTransport.Restrict.ArithPolyTime
import GroupIso.ThreeTensor.Alg2.Untwist
import GroupIso.Cited.Algorithmic.Sims71

/-!
# The action data of elements of `H` for a quotient tensor module instance

`prelim:permutation-model` ("the same instructions evaluate any additional action"), as used in the proof
of `thm:deg3`: an instance `I : QTMTInst` over `F_p` gives the matrices
`ρ_i(s)` and the translations `c_s` of its generators `s` only. The fibre of `transport:fiber`
(`transport:fiber`) and the translations of the action kernel (`tensor:removing-translations-action-kernel`) need the
matrices `ρ_i(g)` and a translation lift `ĉ_g` for further elements `g ∈ H`. They are computed
along the straight-line program of `g` returned by constructive membership
(`GroupIso.Cited.sims71_membership`).

* `AData`: the listed data `((ρ_i(g))_i, (ρ_i(g)⁻¹)_i, ĉ_g)` of an element.
* `adOne`, `adMul`, `adInv`, `adGen`: the data of `1`, of products (`ĉ_{gh} = ĉ_g + L_g ĉ_h`), of
  inverses (`ĉ_{g⁻¹} = -L_{g⁻¹} ĉ_g`) and of the generators, in normal form. The matrix `L_g`
  of the tensor module is `tensorMatP` on the shape with its twists removed (a Frobenius twist is
  trivial over `F_p`, `decMat_tensorMatP_untw`).
* `adataOf memb I l`: the data of the element listed by `l`.
* `ARel`: the data represent `g ∈ H`, for representations `ρ` and a translation lift `ĉ` that is a
  cocycle modulo `P`; `adataOf_rel`: the computed data are correct.
* `adataOf_polyTime`: polynomial time.

The dimension `D` of `Z` is read from the listed point `x` (`aparOf`), so that no product of
dimensions is formed on invalid instances.

This file uses the shared list arithmetic over `F_p` in `Algo/FpArith/`. The data of matrices only (`RData`, `rdOne`, `rdMul`, `rdInv`) and the size
bounds are copies of the corresponding parts of `CohomTransport/Grade/RhoAll.lean` and
`CohomTransport/Restrict/Size.lean`, which lie downstream of `thm:deg3`.
-/

namespace GroupIso.ThreeTensor.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2 Matrix

/-! ### Definitions -/

/-- The listed matrices `ρ_i(g)` and `ρ_i(g)⁻¹` of an element, for all arguments `i`. -/
abbrev RData : Type := List FMat × List FMat

/-- The listed data of an element: its matrices and a translation lift `ĉ_g`. -/
abbrev AData : Type := RData × FVec

/-- The parameters `(p, dims, D, shape)`: the characteristic, the argument dimensions, the
dimension of `Z` and its shape in tuple form, without twists. -/
abbrev APar : Type := ℕ × List ℕ × ℕ × List (List (ℕ × Bool × ℕ))

/-- The matrices of the identity. -/
def rdOne (p : ℕ) (dims : List ℕ) : RData :=
  ((List.range dims.length).map fun k => idMatP p (dims.getD k 0),
    (List.range dims.length).map fun k => idMatP p (dims.getD k 0))

/-- The matrices of a product. -/
def rdMul (p : ℕ) (dims : List ℕ) (a b : RData) : RData :=
  ((List.range dims.length).map fun k => matMulP p (dims.getD k 0) (a.1.getD k []) (b.1.getD k []),
    (List.range dims.length).map fun k => matMulP p (dims.getD k 0) (b.2.getD k []) (a.2.getD k []))

/-- The matrices of an inverse. -/
def rdInv (p : ℕ) (dims : List ℕ) (a : RData) : RData :=
  ((List.range dims.length).map fun k => normMatP p (dims.getD k 0) (a.2.getD k []),
    (List.range dims.length).map fun k => normMatP p (dims.getD k 0) (a.1.getD k []))

/-- The listed matrix `k` of the generator with index `r`. -/
def matAtQ (reps : List (List FMat)) (r k : ℕ) : FMat := (reps.getD r []).getD k []

/-- The matrix `ρ_k` of the generator with index `r`, in normal form. -/
def genMatQ (p : ℕ) (dims : List ℕ) (reps : List (List FMat)) (r k : ℕ) : FMat :=
  normMatP p (dims.getD k 0) (matAtQ reps r k)

/-- The matrices of the generator with index `r`. -/
def rdGen (p : ℕ) (dims : List ℕ) (reps : List (List FMat)) (r : ℕ) : RData :=
  ((List.range dims.length).map fun k => genMatQ p dims reps r k,
    (List.range dims.length).map fun k => matInvP p (dims.getD k 0) (genMatQ p dims reps r k))

/-- The matrix `L_g` of the tensor module, from the matrices `ρ_i(g)` and their inverses. -/
def lMat (par : APar) (a : RData) : FMat := tensorMatP par.1 par.2.2.1 par.2.1 a.1 a.2 par.2.2.2

/-- The data of the identity. -/
def adOne (par : APar) : AData := (rdOne par.1 par.2.1, normVecP par.1 par.2.2.1 [])

/-- The data of a product: `ĉ_{gh} = ĉ_g + L_g ĉ_h`. -/
def adMul (par : APar) (a b : AData) : AData :=
  (rdMul par.1 par.2.1 a.1 b.1,
    vecAddP par.1 par.2.2.1 a.2 (matVecP par.1 par.2.2.1 (lMat par a.1) b.2))

/-- The data of an inverse: `ĉ_{g⁻¹} = -L_{g⁻¹} ĉ_g`. -/
def adInv (par : APar) (a : AData) : AData :=
  (rdInv par.1 par.2.1 a.1,
    vecNegP par.1 par.2.2.1 (matVecP par.1 par.2.2.1 (lMat par (a.1.2, a.1.1)) a.2))

/-- The data of the generator with index `r`, with translation `c_r`. -/
def adGen (par : APar) (reps : List (List FMat)) (cs : List FVec) (r : ℕ) : AData :=
  (rdGen par.1 par.2.1 reps r, normVecP par.1 par.2.2.1 (cs.getD r []))

/-- The parameters of an instance; `D` is read from the point `x`. -/
def aparOf (I : QTMTInst) : APar :=
  (I.field.p, I.dims, I.x.length, untwistT (shapeT I.shape))

/-- The data of the generators of `H`. -/
def genAData (I : QTMTInst) : List AData :=
  (List.range I.gens.length).map (adGen (aparOf I) I.reps I.c)

/-- The group `H` of an instance, as a permutation group. -/
def hGrp (I : QTMTInst) : PermGrp := ⟨I.m, I.gens⟩

/-- The data of the element listed by `l`, along the program computed by `memb`. -/
def adataOf (memb : PermGrp × List ℕ → Option SLP) (I : QTMTInst) (l : List ℕ) : AData :=
  (slpEval adOne adMul adInv (aparOf I) (genAData I) ((memb (hGrp I, l)).getD ⟨[], []⟩)).headD
    (adOne (aparOf I))

/-- The membership algorithm is correct (`GroupIso.Cited.sims71_membership`). -/
def MembOK (memb : PermGrp × List ℕ → Option SLP) : Prop :=
  ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) → G.MembSpec σ (memb (G, σ))

/-! ### Generalities -/

theorem matrix_subsingleton' {R : Type*} {a : ℕ} (ha : a = 0) (A B : Matrix (Fin a) (Fin a) R) :
    A = B := by
  subst ha
  ext i
  exact i.elim0

/-- Two monoid homomorphisms from a group that agree on a generating set are equal. -/
theorem monoidHom_eq_of_closure' {H M : Type*} [Group H] [Monoid M] {S : Set H}
    (hS : Subgroup.closure S = ⊤) {f f' : H →* M} (h : ∀ s ∈ S, f s = f' s) : f = f' := by
  ext x
  have hx : x ∈ Subgroup.closure S := hS ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem s hs => exact h s hs
  | one => rw [map_one, map_one]
  | mul a b _ _ ha hb => rw [map_mul, map_mul, ha, hb]
  | inv a _ ha =>
    calc f a⁻¹ = f a⁻¹ * (f' a * f' a⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = f (a⁻¹ * a) * f' a⁻¹ := by rw [← ha, ← mul_assoc, ← map_mul]
      _ = f' a⁻¹ := by rw [inv_mul_cancel, map_one, one_mul]

/-- Homomorphisms on `genGroup m gens` are determined by their values on the generators. -/
theorem homOnGens_unique' {m : ℕ} {M : Type*} [Monoid M] {gens : List (List ℕ)} {vals : List M}
    {f f' : genGroup m gens →* M} (hf : HomOnGens gens vals f) (hf' : HomOnGens gens vals f') :
    f = f' := by
  refine monoidHom_eq_of_closure' (Subgroup.closure_closure_coe_preimage
    (k := {σ | ∃ l ∈ gens, PermRep m l σ})) ?_
  rintro ⟨σ, hσ⟩ ⟨l, hl, hrep⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
  exact (hf j hj σ hrep).trans (hf' j hj σ hrep).symm

/-- The decoded generator `s_k` lies in `⟨gens⟩` (it is `1` past the end of the list). -/
theorem decPerm_getD_mem {m : ℕ} {gens : List (List ℕ)} (hP : PermsOK m gens) (k : ℕ) :
    decPerm m (gens.getD k []) ∈ genGroup m gens := by
  by_cases hk : k < gens.length
  · rw [List.getD_eq_getElem _ _ hk]
    obtain ⟨σ, hσ⟩ := hP _ (List.getElem_mem hk)
    rw [decPerm_eq hσ]
    exact mem_genGroup_of_permRep (List.getElem_mem hk) hσ
  · rw [List.getD_eq_default _ _ (not_lt.1 hk)]
    unfold decPerm
    split
    · next h =>
      have hm : m = 0 := by simpa using h.choose_spec.1.symm
      have : h.choose = 1 := Equiv.ext fun i => absurd i.isLt (by omega)
      rw [this]
      exact Subgroup.one_mem _
    · exact Subgroup.one_mem _

/-- The generators of `⟨gens⟩` as its elements. -/
noncomputable def gensIn {m : ℕ} (gens : List (List ℕ)) (hP : PermsOK m gens) :
    List (genGroup m gens) :=
  (List.range gens.length).map fun k => ⟨decPerm m (gens.getD k []), decPerm_getD_mem hP k⟩

theorem gensIn_val {m : ℕ} {gens : List (List ℕ)} (hP : PermsOK m gens) :
    (gensIn gens hP).map (genGroup m gens).subtype = gens.map (decPerm m) := by
  rw [gensIn, List.map_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Subgroup.subtype_apply]
  rw [List.getD_eq_getElem _ _ (by simpa using h2)]

theorem length_gensIn {m : ℕ} {gens : List (List ℕ)} (hP : PermsOK m gens) :
    (gensIn gens hP).length = gens.length := by simp [gensIn]

theorem getElem_gensIn {m : ℕ} {gens : List (List ℕ)} (hP : PermsOK m gens) (r : ℕ)
    (hr : r < (gensIn gens hP).length) :
    ((gensIn gens hP)[r]).1 = decPerm m (gens.getD r []) := by
  simp [gensIn]

/-- A straight-line program for `σ ∈ ⟨gens⟩` in the decoded generators evaluates to `σ` in the
subgroup. -/
theorem eval_gensIn {m : ℕ} {gens : List (List ℕ)} (hP : PermsOK m gens) {P : SLP}
    {σ : Equiv.Perm (Fin m)} (hσ : σ ∈ genGroup m gens)
    (h : P.eval (gens.map (decPerm m)) = [σ]) : P.eval (gensIn gens hP) = [⟨σ, hσ⟩] := by
  rw [← gensIn_val hP, SLP.eval_map] at h
  refine List.map_injective_iff.2 Subtype.val_injective ?_
  exact h.trans (by simp)

/-- A correct membership algorithm returns a program for every listed element of the group. -/
theorem memb_eval {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {m : ℕ}
    {gens : List (List ℕ)} (hP : PermsOK m gens) {l : List ℕ} {σ : Equiv.Perm (Fin m)}
    (hl : PermRep m l σ) (hσ : σ ∈ genGroup m gens) :
    ((memb (⟨m, gens⟩, l)).getD ⟨[], []⟩).eval (gensIn gens hP) = [⟨σ, hσ⟩] := by
  have hspec := hmemb ⟨m, gens⟩ l hP ⟨σ, hl⟩
  rcases hm : memb (⟨m, gens⟩, l) with _ | P
  · rw [hm] at hspec
    exact absurd (show decPerm m l ∈ genGroup m gens by rw [decPerm_eq hl]; exact hσ) hspec
  · rw [hm] at hspec
    obtain ⟨-, hs, hrep, heval⟩ := hspec
    obtain ⟨τ, rest, hτ, hrest, rfl⟩ := List.forall₂_cons_left_iff.1 hrep
    rw [List.forall₂_nil_left_iff] at hrest
    subst hrest
    have e : τ = σ := hτ.unique hl
    subst e
    rw [Option.getD_some]
    exact eval_gensIn hP hσ heval

/-! ### Correctness of the operations -/

section Spec

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem facOK_zero' {dims : List ℕ} {as ais : List FMat} {k : ℕ} (hk : ¬k < dims.length)
    (M : Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)) :
    decMat (decFp p) (dims.getD k 0) (dims.getD k 0) (as.getD k []) = M ∧
      decMat (decFp p) (dims.getD k 0) (dims.getD k 0) (ais.getD k []) = M⁻¹ := by
  have h0 : dims.getD k 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
  exact ⟨matrix_subsingleton' h0 _ _, matrix_subsingleton' h0 _ _⟩

variable {G : Type*} [Group G] {dims : List ℕ}
  {ρ : (k : ℕ) → G →* Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)}

theorem inv_rho' (k : ℕ) (g : G) : (ρ k g)⁻¹ = ρ k g⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])

theorem facOK_rdOne : FacOK p dims (rdOne p dims).1 (rdOne p dims).2 fun k => ρ k 1 := by
  intro k
  by_cases hk : k < dims.length
  · simp only [rdOne]
    rw [getD_map_range _ _ hk, decMat_idMatP, map_one, inv_one]
    exact ⟨rfl, rfl⟩
  · exact facOK_zero' hk _

theorem facOK_rdMul {a b : RData} {g h : G} (ha : FacOK p dims a.1 a.2 fun k => ρ k g)
    (hb : FacOK p dims b.1 b.2 fun k => ρ k h) :
    FacOK p dims (rdMul p dims a b).1 (rdMul p dims a b).2 fun k => ρ k (g * h) := by
  intro k
  by_cases hk : k < dims.length
  · simp only [rdMul]
    rw [getD_map_range _ _ hk, getD_map_range _ _ hk, decMat_matMulP, decMat_matMulP,
      (ha k).1, (hb k).1, (ha k).2, (hb k).2, map_mul, Matrix.mul_inv_rev]
    exact ⟨rfl, rfl⟩
  · exact facOK_zero' hk _

theorem facOK_rdInv {a : RData} {g : G} (ha : FacOK p dims a.1 a.2 fun k => ρ k g) :
    FacOK p dims (rdInv p dims a).1 (rdInv p dims a).2 fun k => ρ k g⁻¹ := by
  intro k
  by_cases hk : k < dims.length
  · simp only [rdInv]
    rw [getD_map_range _ _ hk, getD_map_range _ _ hk, decMat_normMatP, decMat_normMatP,
      (ha k).1, (ha k).2, inv_rho', inv_rho', inv_inv]
    exact ⟨rfl, rfl⟩
  · exact facOK_zero' hk _

theorem facOK_swap {a : RData} {g : G} (ha : FacOK p dims a.1 a.2 fun k => ρ k g) :
    FacOK p dims a.2 a.1 fun k => ρ k g⁻¹ := by
  intro k
  rw [(ha k).1, (ha k).2, inv_rho', inv_rho', inv_inv]
  exact ⟨rfl, rfl⟩

end Spec

section Inst

variable (I : QTMTInst)

/-- The listed data `a` are those of `g ∈ H`: the matrices decode to `ρ_i(g)` and their inverses,
and the vector is a translation lift of `g` modulo `P`. -/
def ARel (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (ch : I.H → Fin I.D → ZMod I.field.p) (a : AData) (g : I.H) : Prop :=
  FacOK I.field.p I.dims a.1.1 a.1.2 (fun k => ρ k g) ∧
    decVec (decFp I.field.p) I.D a.2 - ch g ∈ I.Psp (decFp I.field.p)

variable {I} {k : ℕ} (hI : I.ValidFp k)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
  (hρ : I.RepOK (decFp I.field.p) ρ) {ch : I.H → Fin I.D → ZMod I.field.p}
  (hch : I.CocycleOK (decFp I.field.p) ρ ch)

include hI in
/-- On a valid instance the listed dimension is that of `Z`. -/
theorem aparOf_D : I.x.length = I.D :=
  (hI.2.2.vecs_wf I.x (by simp)).1

include hI in
theorem aparOf_eq : aparOf I =
    (I.field.p, I.dims, I.D, untwistT (shapeT I.shape)) := by
  rw [aparOf, aparOf_D hI]

include hI in
/-- The tensor matrix of the data decodes to `L_g`. -/
theorem decMat_lMat {a : RData} {g : I.H} (ha : FacOK I.field.p I.dims a.1 a.2 fun k => ρ k g) :
    decMat (decFp I.field.p) I.D I.D (lMat (aparOf I) a) = I.L ρ g := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  rw [aparOf_eq hI]
  exact decMat_tensorMatP_untw ha I.shape

include hI in
theorem L_one : I.L ρ 1 = 1 := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  simp only [QTMTInst.L, map_one]; exact shapeMat_one _

include hI in
theorem L_mul (g h : I.H) : I.L ρ (g * h) = I.L ρ g * I.L ρ h :=
  Alg.L_mul_of_prime I hI.1 ρ g h

include hI hρ in
theorem Psp_mulVec_mem (g : I.H) {v : Fin I.D → ZMod I.field.p}
    (hv : v ∈ I.Psp (decFp I.field.p)) : (I.L ρ g).mulVec v ∈ I.Psp (decFp I.field.p) :=
  (hI.2.2.invariant ρ hρ g).2 ⟨v, hv, rfl⟩

include hI hρ in
theorem Nsp_mulVec_mem (g : I.H) {v : Fin I.D → ZMod I.field.p}
    (hv : v ∈ I.Nsp (decFp I.field.p)) : (I.L ρ g).mulVec v ∈ I.Nsp (decFp I.field.p) :=
  (hI.2.2.invariant ρ hρ g).1 ⟨v, hv, rfl⟩

include hI hch in
theorem ch_one_mem : ch 1 ∈ I.Psp (decFp I.field.p) := by
  have h := hch.2.1 1 1
  rw [mul_one, L_one hI, one_mulVec, sub_add_cancel_left] at h
  simpa using neg_mem h

include hI hch in
/-- `ĉ_{g⁻¹} + L_{g⁻¹} ĉ_g ∈ P`. -/
theorem ch_inv_mem (g : I.H) :
    ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g) ∈ I.Psp (decFp I.field.p) := by
  have h := hch.2.1 g⁻¹ g
  rw [inv_mul_cancel] at h
  have e : ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g) = ch 1 - (ch 1 - (ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g))) := by
    abel
  rw [e]
  exact sub_mem (ch_one_mem hI hch) h

include hI hch in
theorem aRel_one : ARel I ρ ch (adOne (aparOf I)) 1 := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  refine ⟨facOK_rdOne, ?_⟩
  have hD := aparOf_D hI
  simp only [adOne, aparOf]
  rw [hD, decVec_normVecP, decVec_nil, zero_sub]
  exact neg_mem (ch_one_mem hI hch)

include hI hρ hch in
theorem aRel_mul {a b : AData} {g h : I.H} (ha : ARel I ρ ch a g) (hb : ARel I ρ ch b h) :
    ARel I ρ ch (adMul (aparOf I) a b) (g * h) := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  refine ⟨facOK_rdMul ha.1 hb.1, ?_⟩
  have hL := decMat_lMat hI ha.1
  have hD := aparOf_D hI
  simp only [adMul, aparOf] at hL ⊢
  rw [hD] at hL ⊢
  rw [decVec_vecAddP, decVec_matVecP, hL]
  have e : decVec (decFp I.field.p) I.D a.2 + (I.L ρ g).mulVec (decVec (decFp I.field.p) I.D b.2) -
      ch (g * h) = (decVec (decFp I.field.p) I.D a.2 - ch g) +
        (I.L ρ g).mulVec (decVec (decFp I.field.p) I.D b.2 - ch h) -
        (ch (g * h) - (ch g + (I.L ρ g).mulVec (ch h))) := by
    rw [mulVec_sub]; abel
  rw [e]
  exact sub_mem (add_mem ha.2 (Psp_mulVec_mem hI hρ g hb.2)) (hch.2.1 g h)

include hI hρ hch in
theorem aRel_inv {a : AData} {g : I.H} (ha : ARel I ρ ch a g) :
    ARel I ρ ch (adInv (aparOf I) a) g⁻¹ := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  refine ⟨facOK_rdInv ha.1, ?_⟩
  have hL := decMat_lMat hI (a := (a.1.2, a.1.1)) (facOK_swap ha.1)
  have hD := aparOf_D hI
  simp only [adInv, aparOf] at hL ⊢
  rw [hD] at hL ⊢
  rw [decVec_vecNegP, decVec_matVecP, hL]
  have e : -(I.L ρ g⁻¹).mulVec (decVec (decFp I.field.p) I.D a.2) - ch g⁻¹ =
      -((I.L ρ g⁻¹).mulVec (decVec (decFp I.field.p) I.D a.2 - ch g)) -
        (ch g⁻¹ + (I.L ρ g⁻¹).mulVec (ch g)) := by
    rw [mulVec_sub]; abel
  rw [e]
  exact sub_mem (neg_mem (Psp_mulVec_mem hI hρ _ ha.2)) (ch_inv_mem hI hch g)

include hI hρ hch in
/-- The data of the generators are correct. -/
theorem genAData_rel : List.Forall₂ (ARel I ρ ch) (genAData I) (gensIn I.gens hI.2.2.perms) := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  refine List.forall₂_iff_get.2 ⟨by
    rw [genAData, List.length_map, List.length_range]; exact (length_gensIn _).symm,
    fun r hr hr' => ?_⟩
  have hr0 : r < I.gens.length := by simpa [genAData] using hr
  have hval := getElem_gensIn hI.2.2.perms r hr'
  set x : I.H := (gensIn I.gens hI.2.2.perms).get ⟨r, hr'⟩ with hx
  obtain ⟨σ, hσ⟩ := hI.2.2.perms _ (List.getElem_mem hr0)
  have hxσ : x = ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr0) hσ⟩ := by
    apply Subtype.ext
    show ((gensIn I.gens hI.2.2.perms)[r]).1 = σ
    rw [hval, List.getD_eq_getElem _ _ hr0, decPerm_eq hσ]
  have hgen : (genAData I).get ⟨r, hr⟩ = adGen (aparOf I) I.reps I.c r := by
    simp only [List.get_eq_getElem, genAData, List.getElem_map, List.getElem_range]
  show ARel I ρ ch ((genAData I).get ⟨r, hr⟩) x
  rw [hgen]
  have hrr : r < I.reps.length := hI.2.2.reps_len ▸ hr0
  have hmat : ∀ k < I.dims.length, decMat (decFp I.field.p) (I.dims.getD k 0) (I.dims.getD k 0)
      (genMatQ I.field.p I.dims I.reps r k) = ρ k x := by
    intro k hk
    have h1 : ρ k x = (I.reps.map fun r => decMat (decFp I.field.p) (I.d k) (I.d k)
        (r.getD k [])).getD r 1 := by
      rw [hxσ]; exact hρ k hk r hr0 σ hσ
    rw [h1]
    change decMat (decFp I.field.p) (I.d k) (I.d k)
      (normMatP I.field.p (I.d k) ((I.reps.getD r []).getD k [])) = _
    rw [decMat_normMatP, List.getD_eq_getElem (I.reps.map _) 1 (by simpa using hrr),
      List.getElem_map, List.getD_eq_getElem I.reps [] hrr]
  refine ⟨fun k => ?_, ?_⟩
  · by_cases hk : k < I.dims.length
    · have e1 : ((adGen (aparOf I) I.reps I.c r).1.1).getD k [] =
          genMatQ I.field.p I.dims I.reps r k := by
        simp only [adGen, rdGen, aparOf]; exact getD_map_range _ _ hk
      have e2 : ((adGen (aparOf I) I.reps I.c r).1.2).getD k [] =
          matInvP I.field.p (I.dims.getD k 0) (genMatQ I.field.p I.dims I.reps r k) := by
        simp only [adGen, rdGen, aparOf]; exact getD_map_range _ _ hk
      rw [e1, e2]
      refine ⟨hmat k hk, ?_⟩
      rw [decMat_matInvP (I.dims.getD k 0) (genMatQ I.field.p I.dims I.reps r k) (B := ρ k x⁻¹)
        (by rw [hmat k hk]; exact (map_mul (ρ k) x x⁻¹).symm.trans (by rw [mul_inv_cancel, map_one]; rfl)),
        hmat k hk]
    · exact facOK_zero' hk _
  · have hD := aparOf_D hI
    simp only [adGen, aparOf]
    rw [hD, decVec_normVecP]
    have h3 : ch x - decVec (decFp I.field.p) I.D (I.c.getD r []) ∈ I.Psp (decFp I.field.p) := by
      rw [hxσ]; exact hch.2.2 r hr0 σ hσ
    have h4 := neg_mem h3
    rwa [neg_sub] at h4

include hI hρ hch in
/-- **The data of a listed element are correct**, for a correct membership algorithm. -/
theorem adataOf_rel {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {l : List ℕ}
    {σ : Equiv.Perm (Fin I.m)} (hl : PermRep I.m l σ) (hσ : σ ∈ I.H) :
    ARel I ρ ch (adataOf memb I l) ⟨σ, hσ⟩ := by
  have heval : SLP.eval (G := I.H) (gensIn I.gens hI.2.2.perms)
      ((memb (hGrp I, l)).getD ⟨[], []⟩) = [⟨σ, hσ⟩] :=
    memb_eval hmemb hI.2.2.perms hl hσ
  have hrel := slpEval_spec (one := adOne) (mul := adMul) (inv := adInv)
    (R := ARel I ρ ch) (par := aparOf I) (aRel_one hI hch)
    (fun _ _ _ _ ha hb => aRel_mul hI hρ hch ha hb) (fun _ _ ha => aRel_inv hI hρ hch ha)
    (genAData_rel hI hρ hch) ((memb (hGrp I, l)).getD ⟨[], []⟩)
  rw [heval] at hrel
  obtain ⟨e, rest, he, hrest, heq⟩ := List.forall₂_cons_right_iff.1 hrel
  rw [List.forall₂_nil_right_iff] at hrest
  subst hrest
  rw [adataOf, heq, List.headD_cons]
  exact he

end Inst

end GroupIso.ThreeTensor.Alg2
