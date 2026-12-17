import GroupIso.ThreeTensor.TTI2.Deep.G1.Fibre

/-!
# A split along a listed invariant subspace

Step G4 of Algorithm `tensor:algorithm` (`tensor:G5`: "In each coset `uK`, use
`(tensor:restricted-call)` and insert `π_k^{-1}(L)` into the recorded argument flag. Apply Step
G1"), with `tensor:flag-comparison`, `tensor:flag-layer-inputs` (`tensor:G1-proof`) and
`transport:fiber`.

The layer comparisons of Step G1 (`TTI2/Deep/G1/`), for a subspace `L` of `V_k` given by a listed
basis `Ls` and invariant under the group of the call, instead of the subspace `W4Deep.subK` found
by Step G1. The statements and proofs are those of `TTI2/Deep/G1/Quot.lean` and
`TTI2/Deep/G1/Fibre.lean`, with `Ls` in place of `subK`.

* `colsG`, `bG`, `biG`: the basis of `V_k` extending `Ls` by unit vectors, its matrix and the
  inverse; `qCallG r k Ls`: the comparison on the top layer `V_k/L`; `fibFG`, `fCallG`: after the
  answer `a ⟨gs⟩` of the quotient call, the comparison on the bottom layer `L`.
* `GSplit`: the hypotheses (the invariant, `0 < dim L < dim V_k`, `L` invariant).
* `GSplit.q_props`, `GSplit.fib_props`: the layer comparisons satisfy the invariant, carry the
  original spaces, are the layers of the split, and have the transporters of `transport:fiber`.
-/

namespace GroupIso.W5Deep

open Matrix Module GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM rep_unique trans_unique
  permsOK_of_forall₂ closure_eq_genGroup genGroup_le)
open GroupIso.Deg2.Alg2 (fibInst MembOK' FibIn resRep resCh resRep_ok resCh_ok fibInst_valid
  fibInst_trans fibInst_H_le inclHom mem_of_forall₂ fix_mod)
open GroupIso.MatrixGroup (vecSpan)
open GroupIso.MatrixGroup.Alg (selB selB_spec IsBasisL)
open GroupIso.GroupIsoSec.ModAlg (units velt combo colsMatR invL invL_dec)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan rootShape rootBook)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep

/-! ### Definitions -/

/-- The basis of `V_k` adapted to `L = span(Ls)`: `Ls`, then unit vectors. -/
def colsG (p d : ℕ) (Ls : List FVec) : List FVec := Ls ++ selB p d Ls (units d)

/-- The matrix of the adapted basis (its columns). -/
def bG (p d : ℕ) (Ls : List FVec) : FMat := colsMatR d (colsG p d Ls)

/-- The inverse of the matrix of the adapted basis. -/
def biG (p d : ℕ) (Ls : List FVec) : FMat := invL p d (bG p d Ls)

/-- **The comparison on the top layer `V_k/L`** of the split of the argument `k` of `r` along
`L = span(Ls)`. -/
def qCallG (r : CallSt) (k : ℕ) (Ls : List FVec) : CallSt :=
  (childInst r.1 k Ls.length (r.1.d k - Ls.length) (bG r.1.field.p (r.1.d k) Ls)
    (biG r.1.field.p (r.1.d k) Ls), r.2)

/-- The vectors of `N` whose top layer vanishes, for the split point `l`. -/
def fibFG (I : QTMTInst) (k l : ℕ) (Bi : FMat) : List FVec :=
  (FpLA.kernel I.field.p
      (cdim I k (I.d k - l) 0 * cdim I k (I.d k - l) 1 * cdim I k (I.d k - l) 2) I.N.length
      (colsMatR (cdim I k (I.d k - l) 0 * cdim I k (I.d k - l) 1 * cdim I k (I.d k - l) 2)
        (I.N.map (cvec I k l (I.d k - l) Bi)))).map
    fun c => combo I.field.p (I.d 0 * I.d 1 * I.d 2) c I.N

/-- **The comparison on the bottom layer `L`** after the answer `x.2.2 = (a, gs)` of the quotient
call: the fibre instance of `transport:fiber` on the bottom layer of `N`, presented on the
coordinates of `L`. -/
def fCallG (memb : PermGrp × List ℕ → Option SLP) (x : GroupIso.ThreeTensor.TTI.FibIn) (k : ℕ)
    (Ls : List FVec) : CallSt :=
  (childInst (fibInst memb x.1.1 (fibFG x.1.1 k Ls.length (biG x.1.1.field.p (x.1.1.d k) Ls))
      x.2.2.1 x.2.2.2) k 0 Ls.length (bG x.1.1.field.p (x.1.1.d k) Ls)
    (biG x.1.1.field.p (x.1.1.d k) Ls), x.1.2)

/-! ### The adapted basis and the bottom layer of `N` -/

section Basis

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "Mt[" n "] " A => decMat (decFp p) n n A

theorem colsG_spec {d : ℕ} {Ls : List FVec} (hL : IsBasisL (p := p) d Ls) :
    (LinearIndependent (ZMod p) fun i : Fin (colsG p d Ls).length => V[d] (colsG p d Ls)[i]) ∧
      (colsG p d Ls).length = d := by
  obtain ⟨-, hind, hsp⟩ := selB_spec (p := p) (d := d) Ls (units d)
  exact cols_aux _ _ _ rfl hL hind hsp

theorem bG_isUnit {d : ℕ} {Ls : List FVec} (hL : IsBasisL (p := p) d Ls) :
    IsUnit (Mt[d] bG p d Ls) := by
  obtain ⟨hli, hlen⟩ := colsG_spec hL
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro y z hyz
  have key : ∀ w : Fin d → ZMod p, (Mt[d] bG p d Ls) *ᵥ w =
      ∑ t : Fin (colsG p d Ls).length, w (Fin.cast hlen t) • V[d] (colsG p d Ls)[t] := by
    intro w
    have := GroupIso.MatrixGroup.Alg.decMat_colsMatR (p := p) d (colsG p d Ls)
      (fun t => w (Fin.cast hlen t))
    rw [← this]
    unfold bG
    ext i
    simp only [Matrix.mulVec, dotProduct, decMat]
    rw [← (finCongr hlen).sum_comp]
    rfl
  rw [key, key] at hyz
  have := (Fintype.linearIndependent_iff.1 hli) (fun t => y (Fin.cast hlen t) - z (Fin.cast hlen t))
    (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [hyz, sub_self])
  funext i
  have := this (Fin.cast hlen.symm i)
  simpa [sub_eq_zero] using this

theorem bG_mul_biG {d : ℕ} {Ls : List FVec} (hL : IsBasisL (p := p) d Ls) :
    (Mt[d] bG p d Ls) * (Mt[d] biG p d Ls) = 1 := by
  have hu := bG_isUnit hL
  unfold biG
  rw [(invL_dec (p := p) _ _ hu).1]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)

/-- **The bottom layer of `N`**: `fibFG` spans the vectors of `N` whose top layer vanishes. -/
theorem span_fibFG {I : QTMTInst} (hI : ParOK I p) {k l : ℕ} (hk : k < 3) (hl : l ≤ I.d k)
    (B Bi : FMat) :
    spanVecs (decFp p) I.D (fibFG I k l Bi) =
      I.Nsp (decFp p) ⊓ LinearMap.ker (Phi (off := l) (mk := I.d k - l) B Bi hI.shape hk
        (by omega)) := by
  have hp : I.field.p = p := by rw [hI.field]; rfl
  have hD : I.d 0 * I.d 1 * I.d 2 = I.D := by rw [D_root hI.shape, shapeDim_root]
  set Φ := Phi (p := p) (off := l) (mk := I.d k - l) B Bi hI.shape hk (by omega)
  set Ψ := (decMat (decFp p) I.D I.N.length (colsMatR I.D I.N)).mulVecLin
  have hDt : cdim I k (I.d k - l) 0 * cdim I k (I.d k - l) 1 * cdim I k (I.d k - l) 2 =
      (childInst I k l (I.d k - l) B Bi).D :=
    (childInst_D _ _ _ _ _ _).symm
  have hA : ∀ c : Fin I.N.length → ZMod p,
      decMat (decFp p) (childInst I k l (I.d k - l) B Bi).D I.N.length
        (colsMatR (childInst I k l (I.d k - l) B Bi).D (I.N.map (cvec I k l (I.d k - l) Bi))) *ᵥ
          c = Φ (Ψ c) := by
    intro c
    rw [decMat_colsMatR' _ _ _ (List.length_map _)]
    simp only [Ψ, Matrix.mulVecLin_apply]
    rw [GroupIso.MatrixGroup.Alg.decMat_colsMatR, map_sum]
    rw [← (finCongr (List.length_map _).symm).sum_comp]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_smul]
    simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    congr 1
    simp only [Fin.getElem_fin, Fin.val_cast, List.getElem_map]
    exact decVec_cvec hp hI.shape hk (by omega) _
  have hN : I.Nsp (decFp p) = LinearMap.range Ψ := by
    unfold QTMTInst.Nsp
    rw [GroupIso.GroupIsoSec.ModAlg.spanVecs_eq_span_range]
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨t, rfl⟩
      refine ⟨Pi.single t 1, ?_⟩
      simp only [Ψ, Matrix.mulVecLin_apply, GroupIso.MatrixGroup.Alg.decMat_colsMatR]
      rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
      simp
    · rintro _ ⟨c, rfl⟩
      simp only [Ψ, Matrix.mulVecLin_apply, GroupIso.MatrixGroup.Alg.decMat_colsMatR]
      exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  have hF : spanVecs (decFp p) I.D (fibFG I k l Bi) = (LinearMap.ker (Φ ∘ₗ Ψ)).map Ψ := by
    unfold fibFG
    rw [hp, hD, hDt]
    rw [spanVecs_map_lin Ψ _ (fun c => by rw [combo_eq_mulVec]; rfl)]
    congr 1
    rw [FpLA.spanVecs_kernel_eq_ker]
    ext c
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.comp_apply]
    rw [← hA]
  rw [hF, hN, LinearMap.ker_comp, Submodule.map_comap_eq]

end Basis

/-! ### The split -/

variable {R : TRoot}

/-- **The hypotheses of a split** of the argument `k` of the call `r` along `L = span(Ls)`: the
invariant, initialized bookkeeping, `Ls` a basis with `0 < dim L < dim V_k`, and `L` invariant
under the group of `r`. -/
structure GSplit (R : TRoot) (r : CallSt) (k : ℕ) (Ls : List FVec) : Prop where
  tinv : TInv R r
  init : Initialized r
  k_lt : k < 3
  indep : LinearIndependent (ZMod (pOf r)) fun i : Fin Ls.length => decVec (decFp (pOf r)) (r.1.d k) Ls[i]
  wf : ∀ v ∈ Ls, WellFormedVec (pOf r) 1 (r.1.d k) v
  l_pos : 0 < Ls.length
  l_lt : Ls.length < r.1.d k
  invar : ∀ ρ, r.1.RepOK (decFp (pOf r)) ρ → ∀ g, ∀ u ∈ vecSpan (pOf r) (r.1.d k) Ls,
    ρ k g *ᵥ u ∈ vecSpan (pOf r) (r.1.d k) Ls

section

variable {r : CallSt} {k : ℕ} {Ls : List FVec} (hs : GSplit R r k Ls)
include hs

theorem GSplit.fact : Fact (pOf r).Prime := ⟨hs.tinv.ok.1.1⟩

theorem GSplit.par : ParOK r.1 (pOf r) := parOK_of_tinv hs.tinv

theorem GSplit.hl : Ls.length ≤ r.1.d k := le_of_lt hs.l_lt

omit hs in
theorem qCallG_d {i : ℕ} (hi : i < 3) :
    (qCallG r k Ls).1.d i = cdim r.1 k (r.1.d k - Ls.length) i :=
  childInst_d _ _ _ _ _ _ hi

variable [Fact (pOf r).Prime]

theorem GSplit.basis : IsBasisL (p := pOf r) (r.1.d k) Ls := ⟨hs.indep, hs.wf⟩

theorem GSplit.hinv :
    (decMat (decFp (pOf r)) (r.1.d k) (r.1.d k) (bG r.1.field.p (r.1.d k) Ls)) *
      (decMat (decFp (pOf r)) (r.1.d k) (r.1.d k) (biG r.1.field.p (r.1.d k) Ls)) = 1 :=
  bG_mul_biG hs.basis

theorem GSplit.tri {G : Type*} [Group G]
    (ρ : (i : ℕ) → G →* Matrix (Fin (r.1.d i)) (Fin (r.1.d i)) (ZMod (pOf r)))
    (hinvar : ∀ g, ∀ u ∈ vecSpan (pOf r) (r.1.d k) Ls,
      ρ k g *ᵥ u ∈ vecSpan (pOf r) (r.1.d k) Ls) :
    TriK r.1 k (bG r.1.field.p (r.1.d k) Ls) (biG r.1.field.p (r.1.d k) Ls) hs.hinv ρ
      Ls.length := by
  have hlen := (colsG_spec (p := pOf r) hs.basis).2
  exact triK_of (J := r.1) Ls (selB r.1.field.p (r.1.d k) Ls (units (r.1.d k))) hlen hs.hinv ρ
    hinvar

theorem GSplit.htri :
    ∀ ρ, r.1.RepOK (decFp (pOf r)) ρ → TriK r.1 k (bG r.1.field.p (r.1.d k) Ls)
      (biG r.1.field.p (r.1.d k) Ls) hs.hinv ρ Ls.length :=
  fun ρ hρ => hs.tri ρ (hs.invar ρ hρ)

/-- The validity of the quotient call and its transporter. -/
theorem GSplit.top :
    (qCallG r k Ls).1.ValidOver (decFp (pOf r)) 3 ∧
    ∀ ρ ch, r.1.RepOK (decFp (pOf r)) ρ → r.1.CocycleOK (decFp (pOf r)) ρ ch →
      ∀ ρ' ch', (qCallG r k Ls).1.RepOK (decFp (pOf r)) ρ' →
        (qCallG r k Ls).1.CocycleOK (decFp (pOf r)) ρ' ch' →
        ∀ σ, σ ∈ (qCallG r k Ls).1.Trans (decFp (pOf r)) ρ' ch' ↔
          ∃ h : r.1.H, h.1 = σ ∧ Phi (off := Ls.length) (mk := r.1.d k - Ls.length)
            (bG r.1.field.p (r.1.d k) Ls) (biG r.1.field.p (r.1.d k) Ls) hs.par.shape hs.k_lt
              (Nat.sub_add_cancel hs.hl).le
            (r.1.L ρ h *ᵥ decVec (decFp (pOf r)) r.1.D r.1.x + ch h -
              decVec (decFp (pOf r)) r.1.D r.1.y) = 0 :=
  child_top hs.par hs.k_lt hs.hl hs.hinv hs.htri

/-- **The quotient call**: it satisfies the invariant, carries the original spaces of `r`, is the
top layer of the split of the argument `k`, and its transporter contains that of `r`. -/
theorem GSplit.q_props :
    TInv R (qCallG r k Ls) ∧ CarriesOrig R r (qCallG r k Ls) ∧ QLayer r (qCallG r k Ls) k ∧
      (qCallG r k Ls).1.d k = r.1.d k - Ls.length ∧ tr r R.m ⊆ tr (qCallG r k Ls) R.m := by
  have hm : r.1.m = R.m := hs.tinv.ok.2
  have hv := hs.tinv.ok.1.2.2
  obtain ⟨hval, htr⟩ := hs.top
  refine ⟨tinv_childCall hs.tinv hs.init hval rfl hm rfl rfl hs.tinv.gens_le hs.tinv.c_le
    (Nat.sub_le _ _), ?_, ⟨rfl, hs.k_lt, fun i hi hik => ?_, ?_⟩, ?_, ?_⟩
  · refine carries_childCall rfl rfl hv.reps_len le_rfl fun ρ hρ i hi j hj σ hσ hσf => ?_
    have hj' : j < (instM r R.m).gens.length := hj
    have hσ' : PermRep (instM r R.m).m (instM r R.m).gens[j] σ := by
      rw [← List.getD_eq_getElem _ []]; exact hσ
    have hoi : origIdx r i < r.1.dims.length := by
      unfold origIdx; split_ifs <;> rcases hs.par.mods with h | h <;> omega
    exact (repOK_apply (J := instM r R.m) (i := origIdx r i) hρ hv.reps_len hoi hj' hσ' _ rfl).symm
  · rw [qCallG_d hi]; unfold cdim; rw [ite_eq_right hik]
  · rw [qCallG_d hs.k_lt]; unfold cdim; rw [ite_eq_left rfl]
    have := hs.l_pos; have := hs.l_lt; omega
  · rw [qCallG_d hs.k_lt]; unfold cdim; rw [ite_eq_left rfl]
  · obtain ⟨Rm, RL⟩ := R
    dsimp only at hm
    subst hm
    intro σ hσ ρ' ch' hρ' hch'
    obtain ⟨ρ, hρ⟩ := hv.rep
    obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    refine (htr ρ ch hρ hch ρ' ch' hρ' hch' σ).2 ?_
    obtain ⟨h, rfl, h0⟩ := hσ ρ ch hρ hch
    refine ⟨h, rfl, ?_⟩
    have h0' : r.1.L ρ h *ᵥ decVec (decFp (pOf r)) r.1.D r.1.x + ch h -
        decVec (decFp (pOf r)) r.1.D r.1.y ∈ r.1.Psp (decFp (pOf r)) := h0
    rw [Psp_eq_bot hs.par.P_nil, Submodule.mem_bot] at h0'
    rw [h0', map_zero]

/-- The vectors moved by the quotient transporter into the bottom layer of `N`. -/
theorem GSplit.memT {ρ : (i : ℕ) → r.1.H →* Matrix (Fin (r.1.d i)) (Fin (r.1.d i)) (ZMod (pOf r))}
    (hρ : r.1.RepOK (decFp (pOf r)) ρ) {ch : r.1.H → Fin r.1.D → ZMod (pOf r)}
    (hch : r.1.CocycleOK (decFp (pOf r)) ρ ch) (g : r.1.H)
    (hg : ∀ ρq chq, (instM (qCallG r k Ls) r.1.m).RepOK (decFp (pOf r)) ρq →
      (instM (qCallG r k Ls) r.1.m).CocycleOK (decFp (pOf r)) ρq chq →
      g.1 ∈ (instM (qCallG r k Ls) r.1.m).Trans (decFp (pOf r)) ρq chq) :
    r.1.L ρ g *ᵥ decVec (decFp (pOf r)) r.1.D r.1.x + ch g - decVec (decFp (pOf r)) r.1.D r.1.y ∈
      spanVecs (decFp (pOf r)) r.1.D (fibFG r.1 k Ls.length (biG r.1.field.p (r.1.d k) Ls)) := by
  have hv := hs.tinv.ok.1.2.2
  obtain ⟨hval, htr⟩ := hs.top
  obtain ⟨ρq, hρq⟩ := hval.rep
  obtain ⟨chq, hchq⟩ := hval.cocycle ρq hρq
  obtain ⟨h', hh', h0⟩ := (htr ρ ch hρ hch ρq chq hρq hchq g.1).1 (hg ρq chq hρq hchq)
  obtain rfl : h' = g := Subtype.ext hh'
  rw [span_fibFG hs.par hs.k_lt hs.hl (bG r.1.field.p (r.1.d k) Ls)]
  refine ⟨?_, h0⟩
  exact (r.1.Nsp (decFp (pOf r))).sub_mem ((r.1.Nsp (decFp (pOf r))).add_mem
    ((hv.invariant ρ hρ h').1 ⟨_, hv.x_mem, rfl⟩) (hch.1 h')) hv.y_mem

/-- **The hypotheses of the fibre instance** (`transport:fiber`) after a complete answer
`a ⟨gs⟩` of the quotient call. -/
theorem GSplit.fibIn {a : List ℕ} {gs : List (List ℕ)}
    (hpost : TransOutSpec (genGroup r.1.m r.1.gens) (tr (qCallG r k Ls) r.1.m) (some (a, gs))) :
    FibIn r.1 (pOf r) (fibFG r.1 k Ls.length (biG r.1.field.p (r.1.d k) Ls)) a gs := by
  have hv := hs.tinv.ok.1.2.2
  have hp0 : 0 < pOf r := (Fact.out : (pOf r).Prime).pos
  obtain ⟨a', ha', ha'H, ha'T, gs', hgs, hgsH, hcl⟩ := hpost
  have hspan := span_fibFG hs.par hs.k_lt hs.hl (bG r.1.field.p (r.1.d k) Ls)
    (biG r.1.field.p (r.1.d k) Ls)
  have hP := Psp_eq_bot hs.par.P_nil (pOf r)
  have hinvT : ∀ ρ, r.1.RepOK (decFp (pOf r)) ρ → ∀ h,
      (spanVecs (decFp (pOf r)) r.1.D (fibFG r.1 k Ls.length (biG r.1.field.p (r.1.d k) Ls))).map
        (Matrix.toLin' (r.1.L ρ h)) ≤
        spanVecs (decFp (pOf r)) r.1.D (fibFG r.1 k Ls.length (biG r.1.field.p (r.1.d k) Ls)) := by
    intro ρ hρ h
    rw [hspan]
    rintro _ ⟨u, ⟨huN, huK⟩, rfl⟩
    refine ⟨(hv.invariant ρ hρ h).1 ⟨u, huN, rfl⟩, ?_⟩
    simp only [Matrix.toLin'_apply]
    rw [SetLike.mem_coe, LinearMap.mem_ker] at huK ⊢
    rw [Phi_L_top (hs.par.field ▸ rfl) hs.par.shape hs.k_lt _ (Nat.add_sub_cancel' hs.hl)
      hs.hinv (hs.htri ρ hρ) h u, huK, Matrix.mulVec_zero]
  refine ⟨fun v hv' => ?_, by rw [hP]; exact bot_le, by rw [hspan]; exact inf_le_left, hinvT,
    ⟨a', ha', ha'H⟩, permsOK_of_forall₂ hgs, fun l hl σ hσ => hgsH σ (mem_of_forall₂ hgs hl hσ),
    fun ρ ch hρ hch h hh => ?_, fun ρ ch hρ hch h hh => ?_⟩
  · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hv'
    rw [show r.1.D = r.1.d 0 * r.1.d 1 * r.1.d 2 by rw [D_root hs.par.shape, shapeDim_root]]
    exact wf_combo hp0 _ _ _
  · obtain rfl : h = ⟨a', ha'H⟩ := Subtype.ext (hh.unique ha')
    exact hs.memT hρ hch _ ha'T
  · have hcl' := (hcl h.1).1 (by rwa [closure_eq_genGroup hgs])
    have hu := hs.memT hρ hch ⟨a', ha'H⟩ ha'T
    have huv := hs.memT hρ hch ((⟨a', ha'H⟩ : r.1.H) * h)
      (fun ρq chq h1 h2 => hcl'.2 ρq chq h1 h2)
    exact fix_mod rfl hch (by rw [hP]; exact bot_le) (hinvT ρ hρ) hu huv

/-- **The fibre call** after a complete answer `a ⟨gs⟩` of the quotient call: it satisfies the
invariant, carries the original spaces of `r`, is the bottom layer of the split, has group `⟨gs⟩`
and transporter `{h ∈ ⟨gs⟩ : a h ∈ Trans(r)}`. -/
theorem GSplit.fib_props {a : List ℕ} {gs : List (List ℕ)}
    (hpost : PostT R (qCallG r k Ls) (some (a, gs))) :
    TInv R (fCallG membA (r, 0, (a, gs)) k Ls) ∧ CarriesOrig R r (fCallG membA (r, 0, (a, gs)) k Ls) ∧
      FLayer r (qCallG r k Ls) (fCallG membA (r, 0, (a, gs)) k Ls) k ∧
      grp (fCallG membA (r, 0, (a, gs)) k Ls) R.m = genGroup R.m gs ∧
      ∀ a', PermRep R.m a a' → tr (fCallG membA (r, 0, (a, gs)) k Ls) R.m =
        {x | x ∈ genGroup R.m gs ∧ a' * x ∈ tr r R.m} := by
  have hm : r.1.m = R.m := hs.tinv.ok.2
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  dsimp only
  obtain ⟨hpost1, hlen⟩ := hpost
  have hF := hs.fibIn hpost1
  have hv := hs.tinv.ok.1.2.2
  have hfield : r.1.field = FieldPres.prime (pOf r) := hs.par.field
  set F := fibFG r.1 k Ls.length (biG r.1.field.p (r.1.d k) Ls)
  have hvJ : (fibInst membA r.1 F a gs).ValidOver (decFp (pOf r)) 3 :=
    fibInst_valid hv hfield membA_spec hF
  have hJ : ParOK (fibInst membA r.1 F a gs) (pOf r) :=
    ⟨hfield, hvJ, hs.par.shape, hs.par.P_nil, hs.par.mods⟩
  have hlenB := (colsG_spec (p := pOf r) hs.basis).2
  have htriJ : ∀ ρJ, (fibInst membA r.1 F a gs).RepOK (decFp (pOf r)) ρJ →
      TriK (fibInst membA r.1 F a gs) k (bG r.1.field.p (r.1.d k) Ls)
        (biG r.1.field.p (r.1.d k) Ls) hs.hinv ρJ Ls.length := by
    intro ρJ hρJ
    obtain ⟨ρ, hρ⟩ := hv.rep
    obtain rfl := rep_unique hρJ (resRep_ok hv hfield membA_spec hF hρ)
    exact triK_of (J := fibInst membA r.1 F a gs) Ls
      (selB r.1.field.p (r.1.d k) Ls (units (r.1.d k))) hlenB hs.hinv _
      (fun g u hu => hs.invar ρ hρ _ u hu)
  have hl0 : Ls.length + 0 ≤ r.1.d k := by have := hs.hl; omega
  have hN : ∀ u ∈ (fibInst membA r.1 F a gs).Nsp (decFp (pOf r)),
      Supp (childBox (J := fibInst membA r.1 F a gs) (B := bG r.1.field.p (r.1.d k) Ls)
        (Bi := biG r.1.field.p (r.1.d k) Ls) (off := 0) (mk := Ls.length) hs.k_lt hl0)
        (Tm (fibInst membA r.1 F a gs) k (biG r.1.field.p (r.1.d k) Ls) *ᵥ
          castL (D_root hJ.shape) u) := by
    intro u hu
    have hu' : u ∈ spanVecs (decFp (pOf r)) r.1.D F := hu
    rw [span_fibFG hs.par hs.k_lt hs.hl (bG r.1.field.p (r.1.d k) Ls)] at hu'
    exact supp_of_top (J := fibInst membA r.1 F a gs) hJ.shape hs.k_lt hs.hl u
      (LinearMap.mem_ker.1 hu'.2)
  obtain ⟨hvalC, htrC⟩ := child_bot hJ hs.k_lt hl0 hs.hinv htriJ hN
  have hlt := hs.l_lt
  refine ⟨tinv_childCall hs.tinv hs.init hvalC rfl rfl rfl rfl
    (by show gs.length ≤ _; exact hlen a gs rfl)
    (by show (gs.map _).length ≤ _; simpa using hlen a gs rfl)
    (by show Ls.length ≤ r.1.d k; exact hs.hl), ?_,
    ⟨⟨rfl, hs.k_lt, fun i hi hik => ?_, ?_⟩, ?_⟩, rfl, fun a' ha' => ?_⟩
  · refine carries_childCall rfl rfl (by simp [fibInst]) (genGroup_le hF.gs_mem)
      fun ρ hρ i hi j hj σ hσ hσf => ?_
    have hρJ := resRep_ok hv hfield membA_spec hF hρ
    have hoi : origIdx r i < r.1.dims.length := by
      unfold origIdx; split_ifs <;> rcases hs.par.mods with h | h <;> omega
    have hσ' : PermRep (fibInst membA r.1 F a gs).m (fibInst membA r.1 F a gs).gens[j] σ := by
      rw [← List.getD_eq_getElem _ []]; exact hσ
    exact (repOK_apply (J := fibInst membA r.1 F a gs) (i := origIdx r i)
      hρJ (by simp [fibInst]) hoi hj hσ' ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ'⟩
      rfl).symm
  · show (childInst _ k 0 Ls.length _ _).d i = r.1.d i
    rw [childInst_d _ _ _ _ _ _ hi]; unfold cdim; rw [ite_eq_right hik]; rfl
  · show (childInst _ k 0 Ls.length _ _).d k < r.1.d k
    rw [childInst_d _ _ _ _ _ _ hs.k_lt]; unfold cdim; rw [ite_eq_left rfl]; exact hlt
  · show (qCallG r k Ls).1.d k + (childInst _ k 0 Ls.length _ _).d k = r.1.d k
    rw [childInst_d _ _ _ _ _ _ hs.k_lt, qCallG_d hs.k_lt]; unfold cdim
    rw [ite_eq_left rfl, ite_eq_left rfl]; have := hs.hl; omega
  · obtain ⟨ρ, hρ⟩ := hv.rep
    obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    have hρJ := resRep_ok hv hfield membA_spec hF hρ
    have hchJ := resCh_ok hv hfield membA_spec hF hρ hch
    obtain ⟨ρφ, hρφ⟩ := hvalC.rep
    obtain ⟨chφ, hchφ⟩ := hvalC.cocycle ρφ hρφ
    ext σ
    constructor
    · intro hσ
      have h1 := hσ ρφ chφ hρφ hchφ
      have h2 := (Set.ext_iff.1 (htrC _ _ hρJ hchJ _ _ hρφ hchφ) σ).1 h1
      have h3 := (fibInst_trans hv hfield membA_spec hF hρJ hchJ hρ hch ha' σ).1 h2
      refine ⟨h3.1, fun ρ' ch' hρ' hch' => ?_⟩
      have e := trans_unique hv rfl hρ hρ' hch hch'
      exact e ▸ h3.2
    · rintro ⟨hσK, hσT⟩ ρφ' chφ' hρφ' hchφ'
      have h3 := (fibInst_trans hv hfield membA_spec hF hρJ hchJ hρ hch ha' σ).2
        ⟨hσK, hσT ρ ch hρ hch⟩
      exact (Set.ext_iff.1 (htrC _ _ hρJ hchJ ρφ' chφ' hρφ' hchφ') σ).2 h3

end

end GroupIso.W5Deep
