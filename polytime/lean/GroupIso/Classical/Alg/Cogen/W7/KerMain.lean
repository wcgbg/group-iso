import GroupIso.Classical.Alg.Cogen.W7.KerGreedy
import GroupIso.Classical.Alg.Cogen.W7.KerPolyTime

/-!
# The kernel presentation of Step 1 of `family:representation-reduction` ("The kernel presentation and bounds"): when `I`, `E`, `π` and the target
coordinates satisfy the specification apart from `ι`, and `ker π` has some presentation as a
direct sum `⊕_λ U_λ ⊗ F_p^{m_λ}` of natural, dual and trivial modules, the algorithm `kerAlg`
computes such a presentation in polynomial time (`kerPres_alg`).

Proof (`kerAlg_spec`): the candidates span `Hom_D(U, ker π)` for every type `U`
(`mem_span_solMats`, `solTy_iff_homK`); the greedy choice keeps a candidate exactly when its image
is not contained in the sum already constructed, and simplicity of the types makes the kept images
independent (`kerStep_inv`). The given presentation shows that the images of all maps
`U → ker π` exhaust `ker π`: every copy inside one of its summands is a map `U → ker π`
(`homK_copy`), hence a combination of candidates, whose images lie in the final span
(`fold_inv`). Not a numbered environment; all proved.
-/

namespace GroupIso.W7Cogen

open GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg Matrix
  Turing.MultiTapeTM

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- **Correctness of the computed kernel presentation.** -/
theorem kerAlg_spec (hI : I.Valid) (o : ReprRedOut)
    (h : ∃ ker, I.SpecCore { o with ker := ker }) :
    I.SpecCore { o with ker := kerAlg I o } := by
  obtain ⟨ker', ρI, ρE, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  change I.PresRep o.modI ρI at h1
  change IsInv (matRepZ ρI) (I.denOf o.modI) at h4
  set L := kerItemsT I.p I.dims I.gens o.modI.dim o.modE.dim o.modI.act o.modI.A o.modI.B o.modE.B
    o.pi
  have hL := fun it (hit : it ∈ L) => (mem_kerItemsT I o it).1 hit
  have hinit : Inv I o ρI (([] : List (Option (ℕ × Bool) × ℕ × FMat)), o.modI.B) :=
    ⟨by simp, fun y => by rw [mem_rng_nil]; exact Iff.rfl, indep_nil I o⟩
  obtain ⟨⟨ha, hb, hc⟩, hP, hle⟩ := fold_inv I o hI ρI h1 h4 L hL _ hinit
  set S := (L.foldl (kerStep I.p o.modI.dim) ([], o.modI.B)).2
  have hker : kerAlg I o = (L.foldl (kerStep I.p o.modI.dim) ([], o.modI.B)).1 := rfl
  -- every summand of the given presentation has its image in the final span
  have hemb : ∀ e ∈ ker', ∀ v, I.kerEmb o.modI.dim e v ∈ spanVecs (decFp I.p) o.modI.dim S := by
    intro e he v
    have hE : EntryOK I o ρI e := h12 e he
    show decMat (decFp I.p) o.modI.dim (I.kerDim e) e.2.2 *ᵥ v ∈ _
    rw [mulVec_eq_sum_copyMat]
    refine Submodule.sum_mem _ fun k _ => ?_
    have hsol := (solTy_iff_homK I o hI ρI h1 h4 e.1 hE.1 _).2 (homK_copy I o ρI e hE k)
    have hspan := mem_span_solMats hsol
    generalize copyMat (decMat (decFp I.p) o.modI.dim (I.udim e.1 * e.2.1) e.2.2) k = X at hspan ⊢
    generalize (fun i => v (finProdFinEquiv (i, k))) = x
    refine Submodule.span_induction (p := fun X _ => ∀ x, X *ᵥ x ∈
      spanVecs (decFp I.p) o.modI.dim S) ?_ ?_ ?_ ?_ hspan x
    · rintro _ ⟨Y, hY, rfl⟩ x
      exact hP (e.1, I.udim e.1, Y) ((mem_kerItemsT I o _).2 ⟨e.1, hE.1, Y, hY, rfl⟩) x
    · intro x; simp
    · intro X X' _ _ hX hX' x
      rw [Matrix.add_mulVec]
      exact Submodule.add_mem _ (hX x) (hX' x)
    · intro c X _ hX x
      rw [Matrix.smul_mulVec]
      exact Submodule.smul_mem _ _ (hX x)
  refine ⟨ρI, ρE, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_, ?_, ?_⟩
  · intro e he
    rw [hker] at he
    exact (ha e he).1
  · intro y hy hπ
    obtain ⟨xs, hxs⟩ := h13 y hy hπ
    have hyS : y ∈ spanVecs (decFp I.p) o.modI.dim S := by
      have hd : y - ∑ e, I.kerEmb o.modI.dim ker'[e] (xs e) ∈
          spanVecs (decFp I.p) o.modI.dim S := hle hxs
      have hs : ∑ e, I.kerEmb o.modI.dim ker'[e] (xs e) ∈ spanVecs (decFp I.p) o.modI.dim S :=
        Submodule.sum_mem _ fun e _ => hemb _ (List.getElem_mem e.2) _
      simpa using Submodule.add_mem _ hd hs
    exact (hb y).1 hyS
  · exact hc

/-- **The kernel presentation** (`family:representation-reduction`): from an answer that satisfies the
specification apart from `ι` with some kernel presentation, compute a kernel presentation, in
polynomial time. -/
theorem kerPres_alg : ∃ alg : ReprRedInst × ReprRedOut → List (Option (ℕ × Bool) × ℕ × FMat),
    ComputableInPolyTime alg (encPair ReprRedInst.enc ReprRedOut.enc) (encList encIt) ∧
      ∀ (I : ReprRedInst) (o : ReprRedOut), ∀ hI : I.Valid,
        haveI : Fact I.p.Prime := ⟨hI.prime⟩;
        (∃ ker, I.SpecCore { o with ker := ker }) → I.SpecCore { o with ker := alg (I, o) } :=
  ⟨fun x => kerAlg x.1 x.2, kerAlg_polyTime, fun I o hI => by
    have : Fact I.p.Prime := ⟨hI.prime⟩
    exact kerAlg_spec I hI o⟩

/-- Replacing the kernel presentation of an answer is computed in polynomial time. -/
theorem setKer_polyTime : ComputableInPolyTime
    (fun x : ReprRedOut × List (Option (ℕ × Bool) × ℕ × FMat) => { x.1 with ker := x.2 })
    (encPair ReprRedOut.enc (encList encIt)) ReprRedOut.enc := by
  have hO : ComputableInPolyTime (fun x : ReprRedOut × List (Option (ℕ × Bool) × ℕ × FMat) =>
      ReprRedOut.equivTuple x.1) (encPair ReprRedOut.enc (encList encIt)) encTO :=
    (ComputableInPolyTime.of_eq fun _ => by rw [ReprRedOut.enc, encOfEquiv_apply]).comp
      (ComputableInPolyTime.fst _ _)
  have hout : ComputableInPolyTime ReprRedOut.equivTuple.symm encTO ReprRedOut.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [ReprRedOut.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hT : ComputableInPolyTime (fun x : ReprRedOut.Tuple × List (Option (ℕ × Bool) × ℕ × FMat) =>
      ((x.1.1, x.1.2.1, x.1.2.2.1, x.2, x.1.2.2.2.2) : ReprRedOut.Tuple))
      (encPair encTO (encList encIt)) encTO := by
    polytime
  have h := hout.comp (hT.comp (hO.prod (ComputableInPolyTime.snd _ _)))
  have heq : (fun x : ReprRedOut × List (Option (ℕ × Bool) × ℕ × FMat) => { x.1 with ker := x.2 }) =
      ReprRedOut.equivTuple.symm ∘
        ((fun x : ReprRedOut.Tuple × List (Option (ℕ × Bool) × ℕ × FMat) =>
        ((x.1.1, x.1.2.1, x.1.2.2.1, x.2, x.1.2.2.2.2) : ReprRedOut.Tuple)) ∘
        fun x => (ReprRedOut.equivTuple x.1, x.2)) := by
    funext x
    obtain ⟨⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _, _, _⟩, _⟩ := x
    rfl
  rw [heq]
  exact h

end GroupIso.W7Cogen
