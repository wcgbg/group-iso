import GroupIso.ThreeTensor.TTI2.Deep.W19Nu.Block
import GroupIso.ThreeTensor.TTI2.Deep.W19Nu.Types
import GroupIso.ThreeTensor.TTI2.Deep.G1.Fibre
import GroupIso.ThreeTensor.TTI2.Deep.T.Plan
import GroupIso.ThreeTensor.TTI2.Deep.W12Glue.G7

/-!
# The children of the steps along a segment are restrictions

For the path argument of `tensor:g7-image-budget` ("the calls along the
path are restrictions of the call to subgroups and to subquotients of its arguments"): the children
of the steps that can occur between two calls with lists in one segment are restrictions of their
parents (`W19Nu.Restr`):

* `child_pres`: the layer comparisons `W4Deep.childInst` (the top or the bottom layer of a split of
  an argument along an invariant subspace, `tensor:G1`) present each argument as a
  subquotient of the same argument of the parent instance;
* `restr_qCall`, `restr_fCall`: the quotient and the fibre calls of Step G1;
* `restr_qT`: the restricted comparisons `W11DeepT.qT g gs u` of the candidate cosets of Steps G7
  and T0–T4 (`(tensor:restricted-call)`, `tensor:the-tensor-reductions`);
* `restr_sameFrame`: a call with the group, the arguments and the bookkeeping of another
  (`W12Glue.SameFrame`: the comparison after the origin update of Step G6, the ordinary comparison
  of Step G7).

Not a numbered environment.
-/

namespace GroupIso.W19Nu

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf genGroup_le rep_unique)
open GroupIso.ThreeTensor.TTI (TRoot PostT)
open GroupIso.ThreeTensor.TTI2
open GroupIso.GroupIsoSec.CohomAlg (mv mv_fin)
open GroupIso.Deg2.Alg3 (compF mv_compF)
open GroupIso.W4Deep (childInst rhoC rho1 TriK Mode cdim coff)

variable {R : TRoot}

/-- **The layer comparison presents each argument as a subquotient** of the same argument of the
parent instance `J` (for the top or the bottom layer of the split of the argument `k`). -/
theorem child_pres {p : ℕ} [Fact p.Prime] {J : QTMTInst} {k off mk l : ℕ} {B Bi : FMat}
    (hp : J.field.p = p) (hlen : J.reps.length = J.gens.length)
    (hmods : J.dims.length = 3 ∨ J.dims.length = 6) (hk : k < 3) (hbox : mk + off ≤ J.d k)
    (hmode : Mode J k off mk l)
    (hinv : (decMat (decFp p) (J.d k) (J.d k) B) * (decMat (decFp p) (J.d k) (J.d k) Bi) = 1)
    {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)}
    (htri : TriK J k B Bi hinv ρ l) (hρ : J.RepOK (decFp p) ρ)
    {ρc : (i : ℕ) → (childInst J k off mk B Bi).H →*
      Matrix (Fin ((childInst J k off mk B Bi).d i)) (Fin ((childInst J k off mk B Bi).d i))
        (ZMod p)}
    (hρc : (childInst J k off mk B Bi).RepOK (decFp p) ρc) :
    ∀ k' < 3, ∃ (U : Submodule (ZMod p) (Fin (J.d k') → ZMod p))
      (π : (Fin (J.d k') → ZMod p) →ₗ[ZMod p]
        (Fin ((childInst J k off mk B Bi).d k') → ZMod p)),
      SubPres (fun σ : J.H => toLin' (ρ k' σ))
        (fun σ : J.H => toLin' (ρc k' σ)) U π := by
  have e := rep_unique hρc (GroupIso.W4Deep.repOK_rhoC hp hlen hmods hk hbox hmode hinv htri hρ)
  subst e
  intro k' hk'
  have hd : (childInst J k off mk B Bi).d k' = cdim J k mk k' :=
    GroupIso.W4Deep.childInst_d _ _ _ _ _ _ hk'
  by_cases hkk : k' = k
  · subst hkk
    have hdk : (childInst J k' off mk B Bi).d k' = mk := by rw [hd]; simp [cdim]
    have hρk : ∀ σ : J.H,
        rhoC hk hbox hmode hinv ρ htri k' σ =
          compF (decMat (decFp p) (J.d k') (J.d k') Bi * ρ k' σ *
            decMat (decFp p) (J.d k') (J.d k') B) ((childInst J k' off mk B Bi).d k') (· + off) := by
      intro σ
      rw [GroupIso.W4Deep.rhoC_lt _ _ _ _ _ _ hk, GroupIso.W4Deep.rho1_k]
      simp [coff]
    have htri' : ∀ σ : J.H, ∀ a b, b < l → l ≤ a →
        mv (decMat (decFp p) (J.d k') (J.d k') Bi * ρ k' σ *
          decMat (decFp p) (J.d k') (J.d k') B) a b = 0 := by
      intro σ a b hb ha
      have := htri σ a b hb ha
      rwa [GroupIso.W4Deep.rho1_k] at this
    rcases hmode with ⟨hol, hsum⟩ | ⟨ho0, hml⟩
    · subst hol
      refine ⟨⊤, topMap (l := off) (m := (childInst J k' off mk B Bi).d k') (by rw [hdk]; omega)
        (decMat (decFp p) (J.d k') (J.d k') Bi), ?_⟩
      have := pres_top (ι := J.H) (M := fun σ => ρ k' σ) hinv htri'
        (m := (childInst J k' off mk B Bi).d k') (by rw [hdk]; omega)
      exact (congrArg (fun F => SubPres _ F _ _) (funext fun σ => congrArg toLin' (hρk σ))).mpr this
    · subst ho0
      subst hml
      refine ⟨botSub mk (decMat (decFp p) (J.d k') (J.d k') Bi),
        botMap (m := (childInst J k' 0 mk B Bi).d k') (by rw [hdk]; omega)
          (decMat (decFp p) (J.d k') (J.d k') Bi), ?_⟩
      have := pres_bot (ι := J.H) (M := fun σ => ρ k' σ) hinv htri'
        (m := (childInst J k' 0 mk B Bi).d k') (by rw [hdk]; omega) hdk
      exact (congrArg (fun F => SubPres _ F _ _) (funext fun σ => congrArg toLin' (hρk σ))).mpr this
  · have hdk : (childInst J k off mk B Bi).d k' = J.d k' := by rw [hd]; simp [cdim, hkk]
    have hρk : ∀ σ : J.H, rhoC hk hbox hmode hinv ρ htri k' σ =
        compF ((1 : Matrix (Fin (J.d k')) (Fin (J.d k')) (ZMod p)) * ρ k' σ * 1)
          ((childInst J k off mk B Bi).d k') (· + 0) := by
      intro σ
      rw [GroupIso.W4Deep.rhoC_lt _ _ _ _ _ _ hk', GroupIso.W4Deep.rho1_ne _ _ hkk]
      simp [coff, hkk]
    refine ⟨⊤, topMap (l := 0) (m := (childInst J k off mk B Bi).d k') (by omega)
      (1 : Matrix (Fin (J.d k')) (Fin (J.d k')) (ZMod p)), ?_⟩
    have := pres_top (ι := J.H) (M := fun σ => ρ k' σ)
      (B := (1 : Matrix (Fin (J.d k')) (Fin (J.d k')) (ZMod p))) (Bi := 1) (one_mul 1)
      (fun _ _ _ hb _ => absurd hb (Nat.not_lt_zero _)) (m := (childInst J k off mk B Bi).d k')
      (by omega)
    exact (congrArg (fun F => SubPres _ F _ _) (funext fun σ => congrArg toLin' (hρk σ))).mpr this

/-- **A call with the frame of another is a restriction of it** (the same group, arguments and
bookkeeping: the comparison after the origin update of Step G6, the ordinary comparison of Step
G7). -/
theorem restr_sameFrame {f g : CallSt} (h : GroupIso.W12Glue.SameFrame f g) : Restr f g := by
  obtain ⟨N, c, x, y, rfl⟩ := h
  exact Restr.refl f

/-- **The quotient call of Step G1 is a restriction** (the top layer of the split argument). -/
theorem restr_qCall {f : CallSt} {k : ℕ} (hs : GroupIso.W4Deep.SplitData R f k) :
    Restr f (GroupIso.W4Deep.qCall f k) := by
  have : Fact (pOf f).Prime := hs.fact
  refine ⟨rfl, MonoidHom.id _, fun p _ hp ρf hρf ρg hρg k' hk' => ?_⟩
  subst hp
  have hv := hs.tinv.ok.1.2.2
  have hl := hs.hl
  exact child_pres (J := f.1) rfl hv.reps_len hs.par.mods hs.k_lt (by omega)
    (GroupIso.W4Deep.mode_top (by omega)) hs.hinv (hs.htri ρf hρf) hρf hρg k' hk'

/-- **A restricted comparison of a family of candidate cosets is a restriction**
(`(tensor:restricted-call)`, `tensor:the-tensor-reductions`). -/
theorem restr_qT {g : CallSt} (hg : TInv R g) {us gs : List (List ℕ)}
    (hc : GroupIso.W11DeepT.CoverOK R g us gs) {u : List ℕ} (hu : u ∈ us) :
    Restr g (GroupIso.W11DeepT.qT g gs u) := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  obtain ⟨u', hu', huH⟩ := hc.reps u hu
  have hv := hg.ok.1.2.2
  have hfield : g.1.field = FieldPres.prime (pOf g) := hg.ok.1.2.1
  have hF := GroupIso.W5Deep.fibIn_rCall hg hu' huH hc.perms hc.gsH
  have hr := GroupIso.W5Deep.tinv_rCall hg hu' huH hc.perms hc.gsH hc.len
  have hJ := GroupIso.W4Deep.parOK_of_tinv hr
  refine ⟨rfl, GroupIso.Deg2.Alg2.inclHom (GroupIso.Deg2.Alg2.fibInst_H_le
    (memb := GroupIso.W4Deep.membA) hF), fun p _ hp ρf hρf ρg hρg k' hk' => ?_⟩
  subst hp
  have hρJ := GroupIso.Deg2.Alg2.resRep_ok hv hfield GroupIso.W4Deep.membA_spec hF hρf
  exact child_pres (p := pOf g) (J := (GroupIso.W5Deep.rCall g u gs).1) (k := 0) rfl
    hJ.valid.reps_len hJ.mods (by norm_num) le_rfl
    (GroupIso.W4Deep.mode_top (zero_add _)) (GroupIso.W11DeepT.hinvI _)
    (GroupIso.W11DeepT.triI _ _) hρJ hρg k' hk'

/-- **The fibre call of Step G1 is a restriction** (the bottom layer of the split argument, for
the group `⟨gs⟩` of the answer of the quotient call). -/
theorem restr_fCall {f : CallSt} {k : ℕ} (hs : GroupIso.W4Deep.SplitData R f k) {a : List ℕ}
    {gs : List (List ℕ)} (hpost : PostT R (GroupIso.W4Deep.qCall f k) (some (a, gs))) :
    Restr f (GroupIso.W4Deep.fCall GroupIso.W4Deep.membA (f, 0, (a, gs)) k) := by
  have : Fact (pOf f).Prime := hs.fact
  have hm : f.1.m = R.m := hs.tinv.ok.2
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  obtain ⟨hpost1, -⟩ := hpost
  have hF := hs.fibIn hpost1
  have hv := hs.tinv.ok.1.2.2
  have hfield : f.1.field = FieldPres.prime (pOf f) := hs.par.field
  have hvJ : (GroupIso.Deg2.Alg2.fibInst GroupIso.W4Deep.membA f.1
      (GroupIso.W4Deep.fibF f.1 k (GroupIso.W4Deep.biK f.1 k)) a gs).ValidOver (decFp (pOf f)) 3 :=
    GroupIso.Deg2.Alg2.fibInst_valid hv hfield GroupIso.W4Deep.membA_spec hF
  have hlenB := (GroupIso.W4Deep.colsK_spec (I := f.1) (k := k) (p := pOf f) rfl hs.hd hs.hb).2
  have hl := hs.hl
  refine ⟨rfl, GroupIso.Deg2.Alg2.inclHom (GroupIso.Deg2.Alg2.fibInst_H_le
    (memb := GroupIso.W4Deep.membA) hF), fun p _ hp ρf hρf ρg hρg k' hk' => ?_⟩
  subst hp
  have hρJ := GroupIso.Deg2.Alg2.resRep_ok hv hfield GroupIso.W4Deep.membA_spec hF hρf
  exact child_pres (p := pOf f) (J := GroupIso.Deg2.Alg2.fibInst GroupIso.W4Deep.membA f.1
      (GroupIso.W4Deep.fibF f.1 k (GroupIso.W4Deep.biK f.1 k)) a gs) (k := k) (off := 0)
    (mk := (GroupIso.W4Deep.subK f.1 k).length) rfl hvJ.reps_len hs.par.mods hs.k_lt
    (show (GroupIso.W4Deep.subK f.1 k).length + 0 ≤ f.1.d k by omega)
    GroupIso.W4Deep.mode_bot hs.hinv
    (GroupIso.W4Deep.triK_of (J := GroupIso.Deg2.Alg2.fibInst GroupIso.W4Deep.membA f.1
      (GroupIso.W4Deep.fibF f.1 k (GroupIso.W4Deep.biK f.1 k)) a gs) (GroupIso.W4Deep.subK f.1 k)
      (GroupIso.MatrixGroup.Alg.selB f.1.field.p (f.1.d k) (GroupIso.W4Deep.subK f.1 k)
        (GroupIso.GroupIsoSec.ModAlg.units (f.1.d k))) hlenB hs.hinv
      (GroupIso.Deg2.Alg2.resRep (I := f.1) (memb := GroupIso.W4Deep.membA)
        (GroupIso.Deg2.Alg2.fibInst_H_le (memb := GroupIso.W4Deep.membA) hF) ρf)
      (fun g u hu => hs.invar hρf _ u hu)) hρJ hρg k' hk'

end GroupIso.W19Nu
