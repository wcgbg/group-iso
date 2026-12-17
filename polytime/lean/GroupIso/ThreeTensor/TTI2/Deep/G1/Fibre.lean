import GroupIso.ThreeTensor.TTI2.Deep.G1.Quot

/-!
# Step G1: the fibre call

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`, `tensor:flag-layer-inputs`) and
`transport:fiber`: after a complete answer `a ⟨gs⟩` of the quotient call
(the top layer `V_k/L`), the fibre call `fCall` compares, under `K = ⟨gs⟩`, the source `0` with
`α_{a⁻¹}(y) - x` on the bottom layer of `N`, presented on the coordinates of `L`. It satisfies the
invariant, carries the original spaces, is the complementary layer of the split, has group
`⟨gs⟩` and transporter `{h ∈ K : a h ∈ Trans(f)}` (`fib_props`).
-/

namespace GroupIso.W4Deep

open Matrix Module GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM rep_unique trans_unique
  permsOK_of_forall₂ closure_eq_genGroup genGroup_le)
open GroupIso.Deg2.Alg2 (fibInst MembOK' FibIn resRep resCh resRep_ok resCh_ok fibInst_valid
  fibInst_trans fibInst_H_le inclHom mem_of_forall₂ fix_mod)
open GroupIso.MatrixGroup (vecSpan)
open GroupIso.MatrixGroup.Alg (selB)
open GroupIso.GroupIsoSec.ModAlg (units velt combo)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan rootShape rootBook)
open GroupIso.ThreeTensor.TTI2

theorem membA_spec : MembOK' membA := (Classical.choose_spec GroupIso.Cited.sims71_membership).2

theorem wf_combo {p : ℕ} (hp : 0 < p) (N : ℕ) (c : FVec) (vs : List FVec) :
    WellFormedVec p 1 N (combo p N c vs) := by
  refine ⟨by simp [combo], fun e he => ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  unfold GroupIso.GroupIsoSec.ModAlg.dotRow
  have : max p 1 = p := max_eq_left hp
  rw [this]
  exact foldl_mod_lt hp _ _ _ hp

variable {R : TRoot}

section

variable {f : CallSt} {k : ℕ} (hs : SplitData R f k) [Fact (pOf f).Prime]
include hs

/-- The vectors moved by the quotient transporter into the bottom layer of `N`. -/
theorem SplitData.memT {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) {ch : f.1.H → Fin f.1.D → ZMod (pOf f)}
    (hch : f.1.CocycleOK (decFp (pOf f)) ρ ch) (g : f.1.H)
    (hg : ∀ ρq chq, (instM (qCall f k) f.1.m).RepOK (decFp (pOf f)) ρq →
      (instM (qCall f k) f.1.m).CocycleOK (decFp (pOf f)) ρq chq →
      g.1 ∈ (instM (qCall f k) f.1.m).Trans (decFp (pOf f)) ρq chq) :
    f.1.L ρ g *ᵥ decVec (decFp (pOf f)) f.1.D f.1.x + ch g - decVec (decFp (pOf f)) f.1.D f.1.y ∈
      spanVecs (decFp (pOf f)) f.1.D (fibF f.1 k (biK f.1 k)) := by
  have hv := hs.tinv.ok.1.2.2
  obtain ⟨hval, htr⟩ := hs.top
  obtain ⟨ρq, hρq⟩ := hval.rep
  obtain ⟨chq, hchq⟩ := hval.cocycle ρq hρq
  obtain ⟨h', hh', h0⟩ := (htr ρ ch hρ hch ρq chq hρq hchq g.1).1 (hg ρq chq hρq hchq)
  obtain rfl : h' = g := Subtype.ext hh'
  rw [span_fibF hs.par hs.k_lt hs.hl (bK f.1 k)]
  refine ⟨?_, h0⟩
  exact (f.1.Nsp (decFp (pOf f))).sub_mem ((f.1.Nsp (decFp (pOf f))).add_mem
    ((hv.invariant ρ hρ h').1 ⟨_, hv.x_mem, rfl⟩) (hch.1 h')) hv.y_mem

/-- **The hypotheses of the fibre instance** (`transport:fiber`) after a complete answer
`a ⟨gs⟩` of the quotient call. -/
theorem SplitData.fibIn {a : List ℕ} {gs : List (List ℕ)}
    (hpost : TransOutSpec (genGroup f.1.m f.1.gens) (tr (qCall f k) f.1.m) (some (a, gs))) :
    FibIn f.1 (pOf f) (fibF f.1 k (biK f.1 k)) a gs := by
  have hv := hs.tinv.ok.1.2.2
  have hp0 : 0 < pOf f := (Fact.out : (pOf f).Prime).pos
  obtain ⟨a', ha', ha'H, ha'T, gs', hgs, hgsH, hcl⟩ := hpost
  have hspan := span_fibF hs.par hs.k_lt hs.hl (bK f.1 k) (biK f.1 k)
  have hP := Psp_eq_bot hs.par.P_nil (pOf f)
  have hinvT : ∀ ρ, f.1.RepOK (decFp (pOf f)) ρ → ∀ h,
      (spanVecs (decFp (pOf f)) f.1.D (fibF f.1 k (biK f.1 k))).map (Matrix.toLin' (f.1.L ρ h)) ≤
        spanVecs (decFp (pOf f)) f.1.D (fibF f.1 k (biK f.1 k)) := by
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
    rw [show f.1.D = f.1.d 0 * f.1.d 1 * f.1.d 2 by rw [D_root hs.par.shape, shapeDim_root]]
    exact wf_combo hp0 _ _ _
  · obtain rfl : h = ⟨a', ha'H⟩ := Subtype.ext (hh.unique ha')
    exact hs.memT hρ hch _ ha'T
  · have hcl' := (hcl h.1).1 (by rwa [closure_eq_genGroup hgs])
    have hu := hs.memT hρ hch ⟨a', ha'H⟩ ha'T
    have huv := hs.memT hρ hch ((⟨a', ha'H⟩ : f.1.H) * h)
      (fun ρq chq h1 h2 => hcl'.2 ρq chq h1 h2)
    exact fix_mod rfl hch (by rw [hP]; exact bot_le) (hinvT ρ hρ) hu huv

/-- **The fibre call of Step G1** after a complete answer `a ⟨gs⟩` of the quotient call: it
satisfies the invariant, carries the original spaces, is the bottom layer of the split, has group
`⟨gs⟩` and transporter `{h ∈ ⟨gs⟩ : a h ∈ Trans(f)}`. -/
theorem SplitData.fib_props {a : List ℕ} {gs : List (List ℕ)}
    (hpost : PostT R (qCall f k) (some (a, gs))) :
    TInv R (fCall membA (f, 0, (a, gs)) k) ∧ CarriesOrig R f (fCall membA (f, 0, (a, gs)) k) ∧
      FLayer f (qCall f k) (fCall membA (f, 0, (a, gs)) k) k ∧
      grp (fCall membA (f, 0, (a, gs)) k) R.m = genGroup R.m gs ∧
      ∀ a', PermRep R.m a a' → tr (fCall membA (f, 0, (a, gs)) k) R.m =
        {x | x ∈ genGroup R.m gs ∧ a' * x ∈ tr f R.m} := by
  have hm : f.1.m = R.m := hs.tinv.ok.2
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  dsimp only
  obtain ⟨hpost1, hlen⟩ := hpost
  have hF := hs.fibIn hpost1
  have hv := hs.tinv.ok.1.2.2
  have hfield : f.1.field = FieldPres.prime (pOf f) := hs.par.field
  have hvJ : (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs).ValidOver (decFp (pOf f)) 3 :=
    fibInst_valid hv hfield membA_spec hF
  have hJ : ParOK (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) (pOf f) :=
    ⟨hfield, hvJ, hs.par.shape, hs.par.P_nil, hs.par.mods⟩
  have hlenB := (colsK_spec (I := f.1) (k := k) (p := pOf f) rfl hs.hd hs.hb).2
  have htriJ : ∀ ρJ, (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs).RepOK (decFp (pOf f)) ρJ →
      TriK (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) k (bK f.1 k) (biK f.1 k) hs.hinv ρJ
        (subK f.1 k).length := by
    intro ρJ hρJ
    obtain ⟨ρ, hρ⟩ := hv.rep
    obtain rfl := rep_unique hρJ (resRep_ok hv hfield membA_spec hF hρ)
    exact triK_of (J := fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) (subK f.1 k)
      (selB f.1.field.p (f.1.d k) (subK f.1 k) (units (f.1.d k))) hlenB hs.hinv _
      (fun g u hu => hs.invar hρ _ u hu)
  have hl0 : (subK f.1 k).length + 0 ≤ f.1.d k := by have := hs.hl; omega
  have hN : ∀ u ∈ (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs).Nsp (decFp (pOf f)),
      Supp (childBox (J := fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) (B := bK f.1 k)
        (Bi := biK f.1 k) (off := 0) (mk := (subK f.1 k).length) hs.k_lt hl0)
        (Tm (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) k (biK f.1 k) *ᵥ
          castL (D_root hJ.shape) u) := by
    intro u hu
    have hu' : u ∈ spanVecs (decFp (pOf f)) f.1.D (fibF f.1 k (biK f.1 k)) := hu
    rw [span_fibF hs.par hs.k_lt hs.hl (bK f.1 k)] at hu'
    exact supp_of_top (J := fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) hJ.shape hs.k_lt
      hs.hl u (LinearMap.mem_ker.1 hu'.2)
  obtain ⟨hvalC, htrC⟩ := child_bot hJ hs.k_lt hl0 hs.hinv htriJ hN
  have hlt := hs.split
  refine ⟨tinv_childCall hs.tinv hs.init hvalC rfl rfl rfl rfl
    (by show gs.length ≤ _; exact hlen a gs rfl)
    (by show (gs.map _).length ≤ _; simpa using hlen a gs rfl)
    (by show (subK f.1 k).length ≤ f.1.d k; exact hs.hl), ?_,
    ⟨⟨rfl, hs.k_lt, fun i hi hik => ?_, ?_⟩, ?_⟩, rfl, fun a' ha' => ?_⟩
  · refine carries_childCall rfl rfl (by simp [fibInst]) (genGroup_le hF.gs_mem)
      fun ρ hρ i hi j hj σ hσ hσf => ?_
    have hρJ := resRep_ok hv hfield membA_spec hF hρ
    have hoi : origIdx f i < f.1.dims.length := by
      unfold origIdx; split_ifs <;> rcases hs.par.mods with h | h <;> omega
    have hσ' : PermRep (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs).m
        (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs).gens[j] σ := by
      rw [← List.getD_eq_getElem _ []]; exact hσ
    exact (repOK_apply (J := fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) (i := origIdx f i)
      hρJ (by simp [fibInst]) hoi hj hσ' ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ'⟩
      rfl).symm
  · show (childInst _ k 0 (subK f.1 k).length _ _).d i = f.1.d i
    rw [childInst_d _ _ _ _ _ _ hi]; unfold cdim; rw [ite_eq_right hik]; rfl
  · show (childInst _ k 0 (subK f.1 k).length _ _).d k < f.1.d k
    rw [childInst_d _ _ _ _ _ _ hs.k_lt]; unfold cdim; rw [ite_eq_left rfl]; exact hlt
  · show (qCall f k).1.d k + (childInst _ k 0 (subK f.1 k).length _ _).d k = f.1.d k
    rw [childInst_d _ _ _ _ _ _ hs.k_lt, qCall_d hs.k_lt]; unfold cdim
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

end GroupIso.W4Deep
