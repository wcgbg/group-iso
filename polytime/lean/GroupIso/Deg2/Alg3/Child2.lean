import GroupIso.Deg2.Alg3.Child1
import GroupIso.Deg2.Alg2.Flag

/-!
# The children of step R3: the intermediate calls

`rewrite:common-algorithm`. Facts about the calls built by `qsAlg` and `fsAlg`: the restriction `g1Of`
to `⟨gA⟩` (a fibre call on `F = N`, `fibHyp_g1`), the fibre call on `(N ∩ ker pr_A) + P`, and the
restriction `corrCall` to `ker pr_A`. They keep the tensor structure and bookkeeping of the
parent, so their label projections are those of the parent (`prLbl_fibCall`, `srcAOf_fibCall`,
`srcAOf_corrCall`), and the kernel of `pr_A` is `kerSub` (`ker_prLbl`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.CohomAlg

variable {R : RootPar} {f g : CallSt} {i : ℕ} {S A : List (ℕ × ℕ)}
  {memb : PermGrp × List ℕ → Option SLP}

theorem capOf_fibCall (g : CallSt) (F : List FVec) (a : List ℕ) (gs : List (List ℕ)) :
    capOf (fibCall memb (g, F, (a, gs))) = capOf g := by
  simp [capOf, fibCall, fibInst, FpA.normVecP]

theorem capOf_corrCall (g : CallSt) (sl : List ℕ) : capOf (corrCall g sl) = capOf g := by
  simp [capOf, corrCall, withData, movedV, FpA.vecAddP]

theorem srcAOf_fibCall (g : CallSt) (F : List FVec) (a : List ℕ) (gs : List (List ℕ)) :
    srcAOf (fibCall memb (g, F, (a, gs))) i S = srcAOf g i S := by
  unfold srcAOf; rw [capOf_fibCall]; rfl

theorem srcAOf_corrCall (g : CallSt) (sl : List ℕ) : srcAOf (corrCall g sl) i S = srcAOf g i S := by
  unfold srcAOf; rw [capOf_corrCall]; rfl

theorem prLbl_fibCall (g : CallSt) (F : List FVec) (a : List ℕ) (gs : List (List ℕ)) :
    prLbl R (fibCall memb (g, F, (a, gs))) i S = prLbl R g i S := by
  show prL _ _ (srcAOf (fibCall memb (g, F, (a, gs))) i S) = prL _ _ (srcAOf g i S)
  rw [srcAOf_fibCall]

/-- The kernel of the label projection is `kerSub`. -/
theorem ker_prLbl (hg : Pre g R) :
    LinearMap.ker (prLbl R g i S) = kerSub R.p g.1.D (srcAOf g i S) := by
  ext z
  rw [mem_ker_prLbl hg, mem_ker_prL rfl]

theorem nbOf_span (hf : Pre f R) : spanVecs (decFp R.p) f.1.D (nbOf f) = f.1.Nsp (decFp R.p) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  have hD : f.1.x.length = f.1.D := (hf.valid.vecs_wf f.1.x (by simp)).1
  rw [nbOf, hp, hD, FpLA.spanBasis_span]; rfl

theorem subOK_nb (hf : Pre f R) : SubOK R f (nbOf f) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  have hD : f.1.x.length = f.1.D := (hf.valid.vecs_wf f.1.x (by simp)).1
  have hspan := nbOf_span hf
  refine ⟨fun v hv => ?_, ?_, ?_, ?_, fun ρ hρ h => ?_⟩
  · unfold nbOf at hv; rw [hp, hD] at hv; exact FpLA.spanBasis_wellFormed _ _ v hv
  · unfold nbOf; rw [hp, hD]; exact lp_spanBasis_length_le _ _ _
  · show f.1.Psp (decFp R.p) ≤ spanVecs (decFp R.p) f.1.D (nbOf f)
    rw [hspan]; exact hf.valid.P_le_N
  · show spanVecs (decFp R.p) f.1.D (nbOf f) ≤ _
    rw [hspan]
  · show (spanVecs (decFp R.p) f.1.D (nbOf f)).map _ ≤ spanVecs (decFp R.p) f.1.D (nbOf f)
    rw [hspan]; exact (hf.valid.invariant ρ hρ h).1

/-- The data `α_h(x) - y` of a valid call lie in `N`, read in the coordinates of `tr`. -/
theorem affine_mem_N (hf : Pre f R)
    {ρ : (μ : ℕ) → (instM f R.m).H →* Matrix (Fin ((instM f R.m).d μ)) (Fin ((instM f R.m).d μ))
      (ZMod (pOf f))}
    (hρ : (instM f R.m).RepOK (decFp (pOf f)) ρ)
    {ch : (instM f R.m).H → Fin (instM f R.m).D → ZMod (pOf f)}
    (hch : (instM f R.m).CocycleOK (decFp (pOf f)) ρ ch) (h : (instM f R.m).H) (u : FVec)
    (hu : decVec (decFp (pOf f)) (instM f R.m).D u ∈ (instM f R.m).Nsp (decFp (pOf f))) :
    ((instM f R.m).L ρ h).mulVec (decVec (decFp (pOf f)) (instM f R.m).D f.1.x) + ch h -
      decVec (decFp (pOf f)) (instM f R.m).D u ∈ (instM f R.m).Nsp (decFp (pOf f)) := by
  have hv := pre_validM hf
  exact Submodule.sub_mem _ (Submodule.add_mem _ ((hv.invariant ρ hρ h).1 ⟨_, hv.x_mem, rfl⟩)
    (hch.1 h)) hu

theorem nbOf_span' (hf : Pre f R) :
    spanVecs (decFp (pOf f)) (instM f R.m).D (nbOf f) = (instM f R.m).Nsp (decFp (pOf f)) := by
  have := nbOf_span hf
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  exact this

/-- **The restriction to `⟨gA⟩` is a fibre call on `N`**: its hypotheses hold for every
`r ∈ H` and generators `gA ⊆ H`. -/
theorem fibHyp_g1 (hf : Pre f R) {rl : List ℕ} {r' : Equiv.Perm (Fin R.m)} (hrl : PermRep R.m rl r')
    (hr' : r' ∈ grp f R.m) {gA : List (List ℕ)} (hgA : PermsOK R.m gA)
    (hgAm : ∀ l ∈ gA, ∀ σ, PermRep R.m l σ → σ ∈ grp f R.m) (hgAL : gA.length ≤ R.L * R.L) :
    FibHyp R f (nbOf f) rl gA := by
  have hv := pre_validM hf
  refine ⟨subOK_nb hf, ⟨r', hrl, hr'⟩, hgA, hgAm, hgAL, fun ρ ch hρ hch h _ => ?_,
    fun ρ ch hρ hch h _ => ?_⟩
  · rw [nbOf_span' hf]; exact affine_mem_N hf hρ hch h _ hv.y_mem
  · rw [nbOf_span' hf]; exact affine_mem_N hf hρ hch h _ hv.x_mem

end GroupIso.Deg2.Alg3
