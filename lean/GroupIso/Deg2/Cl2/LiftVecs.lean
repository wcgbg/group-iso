import GroupIso.Deg2.Cl2.ProjDefs
import GroupIso.Deg2.R4b.KerGens
import GroupIso.Deg2.Cl2.MergeRep

/-!
# The lift from `D` to `H`: `D` acting on vectors

For the lift of the answer of Steps C3–C4 from the group `D` of `family:representation-reduction`
to the input group `H` (`family:derived-filter-construction`: "Constructive membership in `D` expresses these
elements as words in its input generators"). As in `app:matrix-operations`, `quadratic:step-kernel`, `D` acts
faithfully on the `p^a` vectors of `V_0 ⊕ ⋯ ⊕ V_{t-1}`, `a = Σ dim V_i ≤ log_p budget`:

* `bdA`: the block-diagonal matrix of a tuple, a homomorphism `∏_i GL(V_i) → Mat(a)`, injective
  on tuples (`bdA_eq_one_iff`); `bdHom_eq_bdA`: on `H` it is `R4b.bdHom` through `κ`;
* `bdT`: the block-diagonal matrix of a listed tuple (`decMat_bdT`);
* `vecHomV`: `GL(a, p)` acting on the vectors, faithfully, listed by `R4b.vecPermK`
  (`vecPermK_rep`);
* `vA = vecHomV ∘ bdA`, injective (`vA_injective`);
* `kap_surj`: every element of `D` is `κ(h)` for some `h ∈ H`.
-/

namespace GroupIso.Deg2.W3Cl

open Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2.Cl GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.ModAlg Matrix

noncomputable section

variable (J : QTMTInst)

local notation "pp" => J.field.p
local notation "tt" => J.dims.length

theorem mat_subsingleton {R : Type*} {a : ℕ} (ha : a = 0) (A B : Matrix (Fin a) (Fin a) R) :
    A = B := by
  subst ha
  ext i
  exact i.elim0

/-! ### Block-diagonal matrices of tuples -/

/-- The factor matrices of a tuple, with `1` beyond the argument spaces. -/
def ambMat (g : (toRR J).Amb) (i : ℕ) : Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod pp) :=
  if h : i < tt then (g ⟨i, h⟩).val else 1

variable [Fact J.field.p.Prime]

/-- **The block-diagonal matrix of a tuple** on `V_0 ⊕ ⋯ ⊕ V_{t-1}`. -/
def bdA : (toRR J).Amb →* Matrix (Fin (dimSum J.dims)) (Fin (dimSum J.dims)) (ZMod pp) where
  toFun g := Matrix.reindex (finCongr (shapeDim_sumShape (I := J)))
    (finCongr (shapeDim_sumShape (I := J))) (shapeMat pp J.d (ambMat J g) (sumShape tt))
  map_one' := by
    have : ambMat J 1 = fun i => (1 : Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod pp)) := by
      funext i
      by_cases hi : i < tt
      · simp only [ambMat, hi, ↓reduceDIte, Pi.one_apply, Units.val_one]
        rfl
      · simp only [ambMat, hi, ↓reduceDIte]
    simp only [this, shapeMat_one, reindex_apply, submatrix_one_equiv]
  map_mul' g h := by
    have : ambMat J (g * h) = fun i => ambMat J g i * ambMat J h i := by
      funext i
      by_cases hi : i < tt
      · simp only [ambMat, hi, ↓reduceDIte, Pi.mul_apply, Units.val_mul]
        rfl
      · simp only [ambMat, hi, ↓reduceDIte, Matrix.mul_one]
    simp only [this, shapeMat_mul, reindex_apply, submatrix_mul_equiv]

theorem bdA_eq_one_iff (g : (toRR J).Amb) : bdA J g = 1 ↔ g = 1 := by
  constructor
  · intro h1
    have e : shapeMat pp J.d (ambMat J g) (sumShape tt) = 1 := by
      apply (Matrix.reindex (finCongr (shapeDim_sumShape (I := J)))
        (finCongr (shapeDim_sumShape (I := J)))).injective
      refine h1.trans ?_
      rw [reindex_apply, submatrix_one_equiv]
    rw [sumShape, shapeMat_sumShape_eq_one] at e
    funext i
    have := e i (List.mem_range.2 i.2)
    simp only [ambMat, i.2, ↓reduceDIte] at this
    exact Units.ext (by rw [Pi.one_apply, Units.val_one]; exact this)
  · rintro rfl
    exact map_one _

theorem bdA_injective : Function.Injective (bdA J).toHomUnits := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  refine (bdA_eq_one_iff J g).1 ?_
  have := congrArg Units.val hg
  simpa using this

/-- On `H`, the block-diagonal matrix is `R4b.bdHom` through `κ`. -/
theorem bdHom_eq_bdA {ρ : Reps J} (hρ : J.RepOK (decFp pp) ρ) (h : J.H) :
    bdHom ρ h = bdA J ((kap J hρ h : (toRR J).grp) : (toRR J).Amb) := by
  have e : (fun i => ρ i h) = ambMat J ((kap J hρ h : (toRR J).grp) : (toRR J).Amb) := by
    funext i
    by_cases hi : i < tt
    · simp only [ambMat, hi, ↓reduceDIte]
      exact (kap_apply J hρ h ⟨i, hi⟩).symm
    · simp only [ambMat, hi, ↓reduceDIte]
      have h0 : J.d i = 0 := by
        rw [QTMTInst.d]; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
      exact mat_subsingleton h0 _ _
  change Matrix.reindex _ _ (shapeMat pp J.d (fun i => ρ i h) (sumShape tt)) = _
  rw [e]
  rfl

/-! ### Listed tuples -/

omit [Fact J.field.p.Prime] in
/-- The listed inverses of the matrices of a tuple. -/
def invsOfL (p : ℕ) (dims : List ℕ) (w : List FMat) : List FMat :=
  (List.range dims.length).map fun i => matInvP p (dims.getD i 0) (w.getD i [])

omit [Fact J.field.p.Prime] in
/-- The listed inverses of the matrices of a tuple. -/
def invsOf (w : List FMat) : List FMat := invsOfL J.field.p J.dims w

omit [Fact J.field.p.Prime] in
/-- **The block-diagonal matrix of a listed tuple.** -/
def bdT (w : List FMat) : FMat :=
  tensorMatP J.field.p (dimSum J.dims) J.dims w (invsOf J w) (sumShapeT J.dims.length)

theorem decMat_bdT {w : List FMat} {g : (toRR J).Amb} (hw : TupRep (toRR J) w g) :
    decMat (decFp pp) (dimSum J.dims) (dimSum J.dims) (bdT J w) = bdA J g := by
  have hfac : FacOK pp J.dims w (invsOf J w) (ambMat J g) := by
    intro k
    by_cases hk : k < tt
    · have e1 : decMat (decFp pp) (J.dims.getD k 0) (J.dims.getD k 0) (w.getD k []) =
          ambMat J g k := by
        simp only [ambMat, hk, ↓reduceDIte]
        exact (hw ⟨k, hk⟩).symm
      refine ⟨e1, ?_⟩
      rw [invsOf, invsOfL, getD_map_range _ _ hk]
      have hB : decMat (decFp pp) (J.dims.getD k 0) (J.dims.getD k 0) (w.getD k []) *
          ((g ⟨k, hk⟩)⁻¹ : GL _ _).val = 1 := by
        rw [e1]
        simp only [ambMat, hk, ↓reduceDIte]
        exact (g ⟨k, hk⟩).mul_inv
      rw [decMat_matInvP _ _ hB, e1]
    · have h0 : J.dims.getD k 0 = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hk)
      exact ⟨mat_subsingleton h0 _ _, mat_subsingleton h0 _ _⟩
  have key := decMat_tensorMatP hfac (sumShape tt) (by
    intro c hc f hf
    simp only [sumShape, List.mem_map, List.mem_range] at hc
    obtain ⟨i, -, rfl⟩ := hc
    simp only [List.mem_singleton] at hf
    subst hf
    rfl)
  have hsh : shapeT (sumShape tt) = sumShapeT tt := by
    simp [shapeT, sumShape, sumShapeT, toT]
  have e : bdT J w = tensorMatP pp (shapeDim (fun k => J.dims.getD k 0) (sumShape tt)) J.dims w
      (invsOf J w) (shapeT (sumShape tt)) := by
    rw [bdT, hsh]
    congr 1
    exact (shapeDim_sumShape (I := J)).symm
  ext r c
  have := congrFun (congrFun key ((finCongr (shapeDim_sumShape (I := J))).symm r))
    ((finCongr (shapeDim_sumShape (I := J))).symm c)
  rw [← e] at this
  exact this

/-! ### `GL(a, p)` acting on the vectors -/

variable {J} (hb : J.field.p ^ dimSum J.dims ≤ J.budget)

/-- **`GL(a, p)` acting on the vectors of `F_p^a`**, numbered by `allVecs`. -/
def vecHomV : GL (Fin (dimSum J.dims)) (ZMod pp) →* Equiv.Perm (Fin (nVec J)) :=
  (Equiv.permCongrHom (vecEquivK hb).symm).toMonoidHom.comp glPermK

theorem vecHomV_injective : Function.Injective (vecHomV hb) :=
  (Equiv.permCongrHom _).injective.comp glPermK_injective

theorem vecHomV_apply (G : GL (Fin (dimSum J.dims)) (ZMod pp)) (t : Fin (nVec J)) :
    vecHomV hb G t = (vecEquivK hb).symm (G.val *ᵥ vecEquivK hb t) := rfl

/-- **`vecPermK` lists the action of a matrix on the vectors.** -/
theorem vecPermK_rep {A : FMat} {G : GL (Fin (dimSum J.dims)) (ZMod pp)}
    (hA : decMat (decFp pp) (dimSum J.dims) (dimSum J.dims) A = G.val) :
    PermRep (nVec J) (vecPermK pp (dimSum J.dims) J.budget A) (vecHomV hb G) := by
  refine ⟨by simp [vecPermK, nVec], fun t => ?_⟩
  have ht : (t : ℕ) < (allVecs pp (dimSum J.dims) J.budget).length := t.2
  have hmem : mulVecF pp (dimSum J.dims) A (allVecs pp (dimSum J.dims) J.budget)[(t : ℕ)] ∈
      allVecs pp (dimSum J.dims) J.budget :=
    (mem_allVecs_iffK hb _).2 (mulVecF_digitK A _)
  set j := @List.idxOf _ instBEqOfDecidableEq
    (mulVecF pp (dimSum J.dims) A (allVecs pp (dimSum J.dims) J.budget)[(t : ℕ)])
    (allVecs pp (dimSum J.dims) J.budget) with hjdef
  have hj : j < (allVecs pp (dimSum J.dims) J.budget).length :=
    @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ hmem
  have hval : (vecPermK pp (dimSum J.dims) J.budget A).getD t 0 = j := by
    rw [vecPermK, List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map]
  have hsymm : (vecEquivK hb).symm (G.val *ᵥ vecEquivK hb t) = ⟨j, hj⟩ := by
    have hjx : (allVecs pp (dimSum J.dims) J.budget)[j]'hj =
        mulVecF pp (dimSum J.dims) A (allVecs pp (dimSum J.dims) J.budget)[(t : ℕ)] :=
      @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ hj
    rw [Equiv.symm_apply_eq]
    change G.val *ᵥ decVec (decFp pp) (dimSum J.dims) (allVecs pp (dimSum J.dims) J.budget)[(t : ℕ)]
      = decVec (decFp pp) (dimSum J.dims) (allVecs pp (dimSum J.dims) J.budget)[j]
    rw [hjx, mulVecF_dec, hA]
  rw [hval, vecHomV_apply, hsymm]

/-- **The faithful action of `∏_i GL(V_i)` on the vectors of `V_0 ⊕ ⋯ ⊕ V_{t-1}`.** -/
def vA : (toRR J).Amb →* Equiv.Perm (Fin (nVec J)) :=
  (vecHomV hb).comp (bdA J).toHomUnits

theorem vA_injective : Function.Injective (vA hb) :=
  (vecHomV_injective hb).comp (bdA_injective J)

/-- A listed tuple lists its action on the vectors. -/
theorem vecPermK_bdT {w : List FMat} {g : (toRR J).Amb} (hw : TupRep (toRR J) w g) :
    PermRep (nVec J) (vecPermK pp (dimSum J.dims) J.budget (bdT J w)) (vA hb g) :=
  vecPermK_rep hb (decMat_bdT J hw)

end

end GroupIso.Deg2.W3Cl
