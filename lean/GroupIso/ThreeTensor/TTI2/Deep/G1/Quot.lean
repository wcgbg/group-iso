import GroupIso.ThreeTensor.TTI2.Deep.G1.Call

/-!
# Step G1: the quotient call

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`, `tensor:G1-proof`): the quotient call
`qCall f k`, the comparison on the top layer `V_k/L` of a reducible argument `V_k`, satisfies the
invariant, carries the original spaces, is a layer of the split of `V_k`, and its transporter
contains that of `f` (`q_props`); it is `{h ∈ H : Phi(α_h(x) - y) = 0}` (`tr_qCall`).
-/

namespace GroupIso.W4Deep

open Matrix Module GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM)
open GroupIso.MatrixGroup (vecSpan)
open GroupIso.MatrixGroup.Alg (selB)
open GroupIso.GroupIsoSec.ModAlg (units)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan FibIn rootShape rootBook)
open GroupIso.ThreeTensor.TTI2

variable {R : TRoot}

theorem Psp_eq_bot {I : QTMTInst} (h : I.P = []) (p : ℕ) : I.Psp (decFp p) = ⊥ := by
  show spanVecs _ _ I.P = ⊥
  rw [h]; exact spanVecs_nil' _

/-- The data of a split argument. -/
structure SplitData (R : TRoot) (f : CallSt) (k : ℕ) : Prop where
  tinv : TInv R f
  init : Initialized f
  nz : ¬ ZeroN f
  k_lt : k < 3
  split : (subK f.1 k).length < f.1.d k

theorem SplitData.of_findK {f : CallSt} (hf : TInv R f) (hi : Initialized f) (hz : ¬ ZeroN f)
    {k : ℕ} (hk : findK f.1 = some k) : SplitData R f k := by
  obtain ⟨hk3, hs⟩ := (findK_spec f.1).2 k hk
  exact ⟨hf, hi, hz, hk3, by simpa [splitB] using hs⟩

section

theorem SplitData.fact {f : CallSt} {k : ℕ} (hs : SplitData R f k) : Fact (pOf f).Prime :=
  ⟨hs.tinv.ok.1.1⟩

theorem SplitData.par {f : CallSt} {k : ℕ} (hs : SplitData R f k) : ParOK f.1 (pOf f) :=
  parOK_of_tinv hs.tinv

theorem SplitData.hd {f : CallSt} {k : ℕ} (hs : SplitData R f k) : 0 < f.1.d k :=
  dims_pos' hs.tinv hs.nz k hs.k_lt

theorem SplitData.hb {f : CallSt} {k : ℕ} (hs : SplitData R f k) : pOf f ^ f.1.d k ≤ f.1.budget :=
  pd_le_budget hs.tinv hs.k_lt

theorem SplitData.hl {f : CallSt} {k : ℕ} (hs : SplitData R f k) : (subK f.1 k).length ≤ f.1.d k :=
  le_of_lt hs.split

theorem qCall_d {f : CallSt} {k i : ℕ} (hi : i < 3) :
    (qCall f k).1.d i = cdim f.1 k (f.1.d k - (subK f.1 k).length) i :=
  childInst_d _ _ _ _ _ _ hi

variable {f : CallSt} {k : ℕ} (hs : SplitData R f k) [Fact (pOf f).Prime]
include hs

theorem SplitData.l_pos : 0 < (subK f.1 k).length := by
  obtain ⟨hB, -, hlt, -⟩ := subK_spec (p := pOf f) rfl hs.hd hs.hb
  by_contra h0
  have : subK f.1 k = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [this, GroupIso.MatrixGroup.Alg.vecSpan_nil] at hlt
  exact lt_irrefl _ hlt

theorem SplitData.hinv :
    (decMat (decFp (pOf f)) (f.1.d k) (f.1.d k) (bK f.1 k)) *
      (decMat (decFp (pOf f)) (f.1.d k) (f.1.d k) (biK f.1 k)) = 1 := by
  exact bK_mul_biK rfl hs.hd hs.hb

/-- In the adapted basis the representations are block triangular. -/
theorem SplitData.tri {G : Type*} [Group G]
    (ρ : (i : ℕ) → G →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)))
    (hinvar : ∀ g, ∀ u ∈ vecSpan (pOf f) (f.1.d k) (subK f.1 k),
      ρ k g *ᵥ u ∈ vecSpan (pOf f) (f.1.d k) (subK f.1 k)) :
    TriK f.1 k (bK f.1 k) (biK f.1 k) hs.hinv ρ (subK f.1 k).length := by
  have hlen := (colsK_spec (I := f.1) (k := k) (p := pOf f) rfl hs.hd hs.hb).2
  exact triK_of (J := f.1) (subK f.1 k)
    (selB f.1.field.p (f.1.d k) (subK f.1 k) (units (f.1.d k))) hlen hs.hinv ρ hinvar

/-- The invariance of `L` under a representation of `f`. -/
theorem SplitData.invar {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) :
    ∀ g, ∀ u ∈ vecSpan (pOf f) (f.1.d k) (subK f.1 k),
      ρ k g *ᵥ u ∈ vecSpan (pOf f) (f.1.d k) (subK f.1 k) := by
  have hv := hs.tinv.ok.1.2.2
  obtain ⟨-, hG, -, -⟩ := subK_spec (p := pOf f) rfl hs.hd hs.hb
  have h := (inv_of_gens hρ hv.reps_len hv.perms
    (by rcases hs.par.mods with h | h <;> have := hs.k_lt <;> omega) _).2 hG
  intro g u hu
  exact h g ⟨u, hu, rfl⟩

theorem SplitData.htri :
    ∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → TriK f.1 k (bK f.1 k) (biK f.1 k) hs.hinv ρ
      (subK f.1 k).length :=
  fun ρ hρ => hs.tri ρ (hs.invar hρ)

/-- The validity of the quotient call and its transporter. -/
theorem SplitData.top :
    (qCall f k).1.ValidOver (decFp (pOf f)) 3 ∧
    ∀ ρ ch, f.1.RepOK (decFp (pOf f)) ρ → f.1.CocycleOK (decFp (pOf f)) ρ ch →
      ∀ ρ' ch', (qCall f k).1.RepOK (decFp (pOf f)) ρ' →
        (qCall f k).1.CocycleOK (decFp (pOf f)) ρ' ch' →
        ∀ σ, σ ∈ (qCall f k).1.Trans (decFp (pOf f)) ρ' ch' ↔
          ∃ h : f.1.H, h.1 = σ ∧ Phi (off := (subK f.1 k).length)
            (mk := f.1.d k - (subK f.1 k).length) (bK f.1 k) (biK f.1 k) hs.par.shape hs.k_lt
              (Nat.sub_add_cancel hs.hl).le
            (f.1.L ρ h *ᵥ decVec (decFp (pOf f)) f.1.D f.1.x + ch h -
              decVec (decFp (pOf f)) f.1.D f.1.y) = 0 := by
  exact child_top hs.par hs.k_lt hs.hl hs.hinv hs.htri

/-- **The quotient call of Step G1**: it satisfies the invariant, carries the original spaces, is
the top layer of the split of the argument `k`, and its transporter contains that of `f`. -/
theorem SplitData.q_props :
    TInv R (qCall f k) ∧ CarriesOrig R f (qCall f k) ∧ QLayer f (qCall f k) k ∧
      (qCall f k).1.d k = f.1.d k - (subK f.1 k).length ∧ tr f R.m ⊆ tr (qCall f k) R.m := by
  have hm : f.1.m = R.m := hs.tinv.ok.2
  have hv := hs.tinv.ok.1.2.2
  obtain ⟨hval, htr⟩ := hs.top
  refine ⟨tinv_childCall hs.tinv hs.init hval rfl hm rfl rfl hs.tinv.gens_le hs.tinv.c_le
    (Nat.sub_le _ _), ?_, ⟨rfl, hs.k_lt, fun i hi hik => ?_, ?_⟩, ?_, ?_⟩
  · refine carries_childCall rfl rfl hv.reps_len le_rfl fun ρ hρ i hi j hj σ hσ hσf => ?_
    have hj' : j < (instM f R.m).gens.length := hj
    have hσ' : PermRep (instM f R.m).m (instM f R.m).gens[j] σ := by
      rw [← List.getD_eq_getElem _ []]; exact hσ
    have hoi : origIdx f i < f.1.dims.length := by
      unfold origIdx; split_ifs <;> rcases hs.par.mods with h | h <;> omega
    exact (repOK_apply (J := instM f R.m) (i := origIdx f i) hρ hv.reps_len hoi hj' hσ' _ rfl).symm
  · rw [qCall_d hi]; unfold cdim; rw [ite_eq_right hik]
  · rw [qCall_d hs.k_lt]; unfold cdim; rw [ite_eq_left rfl]; have := hs.l_pos; have := hs.hd; omega
  · rw [qCall_d hs.k_lt]; unfold cdim; rw [ite_eq_left rfl]
  · obtain ⟨Rm, RL⟩ := R
    dsimp only at hm
    subst hm
    intro σ hσ ρ' ch' hρ' hch'
    obtain ⟨ρ, hρ⟩ := hv.rep
    obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    refine (htr ρ ch hρ hch ρ' ch' hρ' hch' σ).2 ?_
    obtain ⟨h, rfl, h0⟩ := hσ ρ ch hρ hch
    refine ⟨h, rfl, ?_⟩
    have h0' : f.1.L ρ h *ᵥ decVec (decFp (pOf f)) f.1.D f.1.x + ch h -
        decVec (decFp (pOf f)) f.1.D f.1.y ∈ f.1.Psp (decFp (pOf f)) := h0
    rw [Psp_eq_bot hs.par.P_nil, Submodule.mem_bot] at h0'
    rw [h0', map_zero]

end

end GroupIso.W4Deep
