import GroupIso.ThreeTensor.TTI2.Deep.G1.Fib
import GroupIso.ThreeTensor.TTI2.Basic
import GroupIso.Deg2.Alg2.FibCall
import GroupIso.Cited.Algorithmic.Sims71

/-!
# Step G1: the algorithm and the invariant of its children

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`, `tensor:flag-comparison`,
`tensor:flag-layer-inputs`, `tensor:G1-proof`), splitting one reducible argument at a time along an
invariant subspace (see `TTI2.G1Shape`).

* `g1A f`: if an argument `V_k` is reducible (`findK`), the plan with one coset `r = 1` whose
  quotient call `qCall f k` is the comparison on the top layer `V_k/L` (`childInst` with the
  adapted basis `bK`, `biK`); `none` if all arguments are irreducible.
* `fib1A memb x`: after the answer `a ⟨gs⟩` of the quotient call, the comparison on the bottom
  layer `L`: the fibre instance of `transport:fiber` (`Deg2.Alg2.fibInst`, with the data of the
  new generators by membership programs, `GroupIso.Cited.sims71_membership`, as in §7) on the
  bottom layer of `N` (`fibF`), presented on the coordinates of `L`.
* `findK_none_iff`: Step G1 passes exactly when all arguments are irreducible.
* `tinv_childCall`, `carries_childCall`: the layer comparisons satisfy the invariant `TInv` and
  carry the original spaces.
-/

namespace GroupIso.W4Deep

open Matrix Module GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM)
open GroupIso.Deg2.Alg2 (fibInst MembOK')
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan FibIn rootShape rootBook)
open GroupIso.ThreeTensor.TTI2

/-! ### The algorithm -/

/-- A membership algorithm (`GroupIso.Cited.sims71_membership`). -/
noncomputable def membA : PermGrp × List ℕ → Option SLP :=
  Classical.choose GroupIso.Cited.sims71_membership

/-- The quotient call of Step G1 on the argument `k`: the comparison on the top layer `V_k/L`. -/
def qCall (f : CallSt) (k : ℕ) : CallSt :=
  (childInst f.1 k (subK f.1 k).length (f.1.d k - (subK f.1 k).length) (bK f.1 k) (biK f.1 k),
    f.2)

/-- **Step G1** (`tensor:G1`): split the first reducible argument along an invariant
subspace; `none` if all arguments are irreducible. -/
def g1A (f : CallSt) : Option TLoc := (findK f.1).elim none fun k => some (oneLoc f (qCall f k))

/-- The fibre call of Step G1 on the argument `k` after the answer `x.2.2 = (a, gs)` of the
quotient call: the comparison on the bottom layer `L`. -/
def fCall (memb : PermGrp × List ℕ → Option SLP) (x : FibIn) (k : ℕ) : CallSt :=
  (childInst (fibInst memb x.1.1 (fibF x.1.1 k (biK x.1.1 k)) x.2.2.1 x.2.2.2) k 0
    (subK x.1.1 k).length (bK x.1.1 k) (biK x.1.1 k), x.1.2)

/-- **The fibre builder of Step G1.** -/
def fib1A (memb : PermGrp × List ℕ → Option SLP) (x : FibIn) : CallSt :=
  (findK x.1.1).elim (trivFib x) (fCall memb x)

/-! ### Irreducibility -/

variable {R : TRoot}

theorem dims_pos' {f : CallSt} (hf : TInv R f) (hz : ¬ ZeroN f) (i : ℕ) (hi : i < 3) :
    0 < f.1.d i := by
  by_contra h0
  have h0 : f.1.d i = 0 := by omega
  have hD : f.1.D = 0 := by
    simp only [QTMTInst.D, hf.shape, rootShape, shapeDim, compDim, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil]
    interval_cases i <;> simp [h0]
  apply hz
  unfold ZeroN
  have : Subsingleton (Fin f.1.D → ZMod (pOf f)) := by
    rw [hD]; infer_instance
  exact Submodule.eq_bot_of_subsingleton

theorem pd_le_budget {f : CallSt} (hf : TInv R f) {i : ℕ} (hi : i < 3) :
    pOf f ^ f.1.d i ≤ f.1.budget := by
  have hv := hf.ok.1
  have hb := hv.2.2.budget
  have hdeg : f.1.field.deg = 1 := by rw [hv.2.1]; rfl
  rw [hdeg, one_mul] at hb
  refine le_trans (Nat.pow_le_pow_right hv.1.pos ?_) hb
  have := sum3_le_sum f.1.dims
  interval_cases i <;> simp only [QTMTInst.d] <;> omega

theorem parOK_of_tinv {f : CallSt} (hf : TInv R f) : ParOK f.1 (pOf f) where
  field := hf.ok.1.2.1
  valid := hf.ok.1.2.2
  shape := hf.shape
  P_nil := hf.P_nil
  mods := by rcases hf.mods with h | h <;> [exact Or.inl h.1; exact Or.inr h.1]

/-- **Step G1 passes exactly when every argument is irreducible.** -/
theorem findK_none_iff {f : CallSt} (hf : TInv R f) (hz : ¬ ZeroN f) :
    findK f.1 = none ↔ ∀ k < 3, IrredArg f k := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  have key : ∀ k < 3, IrredArg f k ↔ splitB f.1 k = false := by
    intro k hk
    have h := irred_iff (I := f.1) (p := pOf f) rfl (dims_pos' hf hz k hk) (pd_le_budget hf hk) hρ
      hv.reps_len hv.perms (by rcases (parOK_of_tinv hf).mods with h | h <;> omega)
    unfold IrredArg
    rw [h]
    simp [splitB]
  rw [(findK_spec f.1).1]
  exact ⟨fun h k hk => (key k hk).2 (h k hk), fun h k hk => (key k hk).1 (h k hk)⟩

/-! ### The invariant of the layer comparisons -/

theorem length_spanBasis_le {p : ℕ} [Fact p.Prime] (n : ℕ) (vs : List FVec) :
    (FpLA.spanBasis p n vs).length ≤ n := by
  have h := FpLA.spanBasis_linearIndependent (p := p) n vs
  have := h.fintype_card_le_finrank
  simpa using this

/-- **The layer comparisons satisfy the invariant** (`tensor:state`, `tensor:group-local-bounds`): a valid
layer comparison of an instance with the dimensions, budget and field of `f`, at most `L²`
generators and translations, and the bookkeeping of `f`. -/
theorem tinv_childCall {f : CallSt} (hf : TInv R f) (hi : Initialized f) {J : QTMTInst}
    {k off mk : ℕ} {B Bi : FMat}
    (hv : (childInst J k off mk B Bi).ValidOver (decFp (pOf f)) 3)
    (hfield : J.field = f.1.field) (hm : J.m = R.m) (hdims : J.dims = f.1.dims)
    (hbud : J.budget = f.1.budget) (hgens : J.gens.length ≤ R.L * R.L)
    (hc : J.c.length ≤ R.L * R.L) (hmk : mk ≤ J.d k) :
    TInv R (childInst J k off mk B Bi, f.2) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hd : ∀ i, J.d i = f.1.d i := fun i => by simp [QTMTInst.d, hdims]
  have hbk := bookOK_of_init hf hi
  refine ⟨⟨⟨?_, ?_, ?_⟩, hm⟩, Or.inr ⟨childInst_dims_length _ _ _ _ _ _, ?_⟩, rfl, rfl, hf.m_le,
    by simpa [pOf, hfield] using hf.p_le, by simpa using hgens, by simpa [childInst] using hc,
    ?_, Or.inr ⟨hbk.len, hbk.rest, fun i hi3 => ?_, hbk.ref_le, by simpa [pOf, hfield, origDim] using hbk.pd_le⟩⟩
  · show J.field.p.Prime
    rw [hfield]; exact hf.ok.1.1
  · show J.field = FieldPres.prime J.field.p
    rw [hfield]; exact hf.ok.1.2.1
  · show (childInst J k off mk B Bi).ValidOver (decFp J.field.p) 3
    rw [hfield]; exact hv
  · show (if J.dims.length = 6 then J.budget else J.budget * J.budget) ≤ R.L * R.L
    rw [hdims, hbud]
    rcases hf.mods with ⟨h3, hb⟩ | ⟨h6, hb⟩
    · rw [ite_eq_right (by omega)]; exact Nat.mul_le_mul hb hb
    · rw [ite_eq_left h6]; exact hb
  · show (FpLA.spanBasis J.field.p _ _).length ≤ (childInst J k off mk B Bi).D + R.L
    rw [childInst_D, show J.field.p = pOf f by simp [pOf, hfield]]
    exact le_trans (length_spanBasis_le (p := pOf f) _ _) (Nat.le_add_right _ _)
  · show (childInst J k off mk B Bi).d i ≤ refDim (childInst J k off mk B Bi, f.2) i
    rw [childInst_d _ _ _ _ _ _ hi3]
    refine le_trans ?_ (hbk.dim_le i hi3)
    rw [← hd i]
    exact cdim_le J hmk i

theorem oi_eq {f : CallSt} {J : QTMTInst} (hdims : J.dims = f.1.dims) (i : ℕ) :
    oi J i = origIdx f i := by
  simp [oi, origIdx, hdims]

/-- **The layer comparisons carry the original spaces** (`tensor:state`, `tensor:G1-proof`), when
the listed matrices of `J` on the original spaces are those of the original action of `f`. -/
theorem carries_childCall {f : CallSt} {J : QTMTInst} {k off mk : ℕ} {B Bi : FMat}
    (hfield : J.field = f.1.field) (hdims : J.dims = f.1.dims)
    (hlen : J.reps.length = J.gens.length) (hle : genGroup R.m J.gens ≤ grp f R.m)
    (hmat : ∀ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ → ∀ i < 3, ∀ j < J.gens.length, ∀ σ,
      PermRep R.m (J.gens.getD j []) σ → ∀ hσ : σ ∈ grp f R.m,
      decMat (decFp (pOf f)) (f.1.d (origIdx f i)) (f.1.d (origIdx f i))
        ((J.reps.getD j []).getD (origIdx f i) []) = ρ (origIdx f i) ⟨σ, hσ⟩) :
    CarriesOrig R f (childInst J k off mk B Bi, f.2) := by
  have hd : ∀ i, J.d i = f.1.d i := fun i => by simp [QTMTInst.d, hdims]
  refine ⟨childInst_dims_length _ _ _ _ _ _, hfield, fun i hi => ?_, hle,
    fun ρ hρ i hi j hj σ hσ hσf => ?_⟩
  · show (childInst J k off mk B Bi).d (3 + i) = _
    rw [childInst_d_orig _ _ _ _ _ _ hi, hd, oi_eq hdims]
  · have hj' : j < J.gens.length := hj
    show decMat _ _ _ (((J.reps.map (crep J k off mk B Bi)).getD j []).getD (3 + i) []) = _
    rw [getD_map_lt _ _ (by omega) _ [], crep,
      GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ (by omega : 3 + i < 6)]
    unfold cmat
    rw [ite_eq_right (by omega : ¬ 3 + i < 3), show 3 + i - 3 = i by omega, oi_eq hdims]
    exact hmat ρ hρ i hi j hj' σ hσ hσf

end GroupIso.W4Deep
