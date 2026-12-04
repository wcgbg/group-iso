import GroupIso.F2SLP.KerWords
import GroupIso.Deg2.LocalOps

/-!
# `transport:local-size` (i) with straight-line programs

`transport:local-size`, item (i): "generators of `π(S)` with lifts in `S`, and
a basis of `S ∩ M` with words in the generators of `S`", with the output convention of `prelim:group-encoding` (straight-line programs in `𝒮`, as defined at `prelim:permutation-model`).

`transport_local_size` (`Deg2/LocalOps.lean`) computes the basis of `S ∩ M` without words. Here:

* `wordBound_poly`: the length bound `wordBound memb pres I` of `kerVec_slp` is polynomial in the
  encoded length of `I`, for the polynomial-time cited algorithms `memb` and `pres`;
* `affine_kernel_slp`: every translation `inl(v) ∈ S` is computed by a well-formed straight-line
  program in the generators of `S` of length polynomial in the input;
* `GroupIso.Deg2.transport_local_size_words` (**`transport:local-size`** with item (i) in full):
  the algorithm of `transport_local_size`, whose basis vectors of `S ∩ M` are, in addition, each
  computed by a straight-line program in the generators of `S` of polynomial length. The programs
  are shown to exist with polynomial length (they are built from the presentation program, the
  relator words and the membership programs of the computation, and conjugation and product
  steps, `KerWords.lean`); they are not output by the algorithm.

The item (iii) clause "with the corresponding group elements" is already determined by the output
`u`: the group element is `(u, 1) = inl(u)`, and by `affine_kernel_slp` it has a straight-line
program as well.
-/

namespace GroupIso.F2SLP

open GroupIso GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.GroupIsoSec.ModAlg GroupIso.W4DMisc
  Turing.MultiTapeTM ComputableInPolyTime

/-! ### Encoding lengths -/

theorem length_le_encList {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem instrs_le_enc (P : SLP) : P.instrs.length ≤ (SLP.enc P).length := by
  have h : (SLP.enc P).length = (encPair (encList SLPInstr.enc) (encList encUnary)
      (P.instrs, P.outs)).length := by simp [SLP.enc, SLP.equivPair]
  rw [h]
  exact (length_le_encList SLPInstr.enc P.instrs).trans
    (length_le_encPair_left (encList SLPInstr.enc) (encList encUnary) (P.instrs, P.outs))

/-- The membership programs of the corrections, for all generators of `S`. -/
def corrSLPs (memb : PermGrp × List ℕ → Option SLP) (pres : QuotGrp → ElemsOut × List QuotGrp.Word)
    (I : AffGroupInst) : List SLP :=
  I.sGens.map (corrSLP memb pres I)

section Poly

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
  (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hpres : ComputableInPolyTime pres QuotGrp.enc
    (encPair encElemsOut (encList (encList (encPair encUnary encBool)))))

local notation "E" => AffGroupInst.enc

include hmemb hpres in
theorem corrSLPs_polyTime : ComputableInPolyTime (corrSLPs memb pres) E (encList SLP.enc) := by
  have hP : ComputableInPolyTime (fun x : AffGroupInst × (FVec × List ℕ) => presOut pres x.1)
      (encPair E AffGroupInst.encPairElt)
      (encPair encElemsOut (encList (encList (encPair encUnary encBool)))) :=
    (presOut_polyTime hpres).comp (fst _ _)
  have hreps : ComputableInPolyTime
      (fun x : AffGroupInst × (FVec × List ℕ) => (presOut pres x.1).1.1)
      (encPair E AffGroupInst.encPairElt) encPermLs :=
    (fst _ _).comp ((fst _ _).comp hP)
  have hG : ComputableInPolyTime
      (fun x : AffGroupInst × (FVec × List ℕ) => (⟨x.1.m, (presOut pres x.1).1.1⟩ : PermGrp))
      (encPair E AffGroupInst.encPairElt) PermGrp.enc :=
    (permGrp_mk_polyTime').comp (g := fun x : AffGroupInst × (FVec × List ℕ) =>
      (x.1.m, (presOut pres x.1).1.1)) ((ag_m_polyTime.comp (fst _ _)).prod hreps)
  have hσ : ComputableInPolyTime (fun x : AffGroupInst × (FVec × List ℕ) => x.2.2)
      (encPair E AffGroupInst.encPairElt) encPermL :=
    (snd _ _).comp (snd _ _)
  have hbody := slpOf_polyTime' hmemb hG hσ
  exact mapWithInput (f := corrSLP memb pres) ag_sGens_polyTime hbody

include hmemb hpres in
/-- **The length bound is polynomial** in the encoded length of the instance. -/
theorem wordBound_poly : PolyBounded (fun I => (E I).length) (wordBound memb pres) := by
  have hA := (presOut_polyTime hpres).polyBounded_length
  have hB := (corrSLPs_polyTime hmemb hpres).polyBounded_length
  have hk := ag_sGens_polyTime.polyBounded_length
  have hn := ag_n_polyTime.polyBounded_length
  have hp := ag_p_polyTime.polyBounded_length
  set A := fun I => (encPair encElemsOut (encList (encList (encPair encUnary encBool)))
    (presOut pres I)).length
  set B := fun I => (encList SLP.enc (corrSLPs memb pres I)).length
  set K := fun I : AffGroupInst => (encList AffGroupInst.encPairElt I.sGens).length
  refine (((((PolyBounded.const 1).add (hA.mul (PolyBounded.const 4))).add hB).add
    (hk.mul (PolyBounded.const 3))).add (hn.mul (PolyBounded.const 4)) |>.add
    ((hA.add hk |>.add hn).mul hp)).mono fun I => ?_
  simp only [encUnary_apply, List.length_replicate] at *
  -- the pieces
  have hP0 : (presOut pres I).1.2.instrs.length ≤ A I :=
    (instrs_le_enc _).trans ((length_le_encPair_right _ _ _).trans (length_le_encPair_left _ _ _))
  have hR : (presOut pres I).2.length ≤ A I :=
    (length_le_encList _ _).trans (length_le_encPair_right _ _ _)
  have hRs : ((presOut pres I).2.map fun r => 1 + 3 * r.length).sum ≤ 3 * A I := by
    have h1 : ((presOut pres I).2.map fun r => 1 + 3 * r.length).sum ≤
        3 * ((presOut pres I).2.map fun r =>
          2 * (encList (encPair encUnary encBool) r).length + 1).sum := by
      rw [← List.sum_map_mul_left]
      refine List.sum_le_sum fun r _ => ?_
      have := length_le_encList (encPair encUnary encBool) r
      omega
    have h2 : ((presOut pres I).2.map fun r =>
        2 * (encList (encPair encUnary encBool) r).length + 1).sum ≤ A I := by
      rw [← length_encList]
      exact length_le_encPair_right _ _ _
    omega
  have hk' : I.sGens.length ≤ K I := length_le_encList _ _
  have hQ : (I.sGens.map fun q => (corrSLP memb pres I q).instrs.length + 3).sum ≤
      B I + 3 * I.sGens.length := by
    have h1 : (I.sGens.map fun q => (corrSLP memb pres I q).instrs.length + 3).sum =
        (I.sGens.map fun q => (corrSLP memb pres I q).instrs.length).sum + 3 * I.sGens.length := by
      rw [List.sum_map_add]; simp [mul_comm]
    have h2 : (I.sGens.map fun q => (corrSLP memb pres I q).instrs.length).sum ≤ B I := by
      refine le_trans ?_ (sum_length_le_length_encList (enc := SLP.enc) (corrSLPs memb pres I))
      simp only [corrSLPs, List.map_map]
      exact List.sum_le_sum fun q _ => instrs_le_enc _
    omega
  unfold wordBound
  have hmul : ((presOut pres I).2.length + I.sGens.length + I.n) * I.p ≤
      (A I + K I + I.n) * I.p := Nat.mul_le_mul_right _ (by omega)
  nlinarith

end Poly

/-- **Polynomial-size straight-line programs for the translations of `S`** (`transport:local-size`,
item (i), with `prelim:group-encoding`, `prelim:permutation-model`): there is a polynomial bound such that, for
every valid instance and every representation `ρ` with the listed matrices, every translation
`inl(v) ∈ S` is computed, from the generators of `S`, by a well-formed straight-line program of
length at most the bound. -/
theorem affine_kernel_slp : ∃ c d : ℕ, ∀ (I : AffGroupInst) (hv : I.Valid)
    (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)), I.RepOK ρ →
    ∀ v : Fin I.n → ZMod I.p,
      SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ I.pairGroup ρ I.sGens →
      ∃ P : SLP, P.WellFormed I.sGens.length ∧
        P.instrs.length ≤ c * ((AffGroupInst.enc I).length + 1) ^ d ∧
        P.eval (sElts hv ρ) = [SemidirectProduct.inl (Multiplicative.ofAdd v)] := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨pres, hpresPT, hpres⟩ := Cited.kl90_presentation
  obtain ⟨c, d, hcd⟩ := (wordBound_poly hmembPT hpresPT).exists_le
  refine ⟨c, d, fun I hv ρ hρ v hvS => ?_⟩
  obtain ⟨P, h1, h2, h3⟩ := kerVec_slp (fun G σ hG hσ => hmemb G σ hG hσ) hpres hv hρ hvS
  exact ⟨P, h1, h2.trans (hcd I), h3⟩

end GroupIso.F2SLP

namespace GroupIso.Deg2

open GroupIso.W4DMisc Turing.MultiTapeTM

/-- **`transport:local-size`, item (i) with words** (`transport:local-size`; the output convention
`prelim:group-encoding`). The algorithm of `transport_local_size` (items (i)–(iii) for `S ≤ E ≤ M⁺ ⋊ G`), whose
basis of `S ∩ M` has, in addition, words in the generators of `S`: there is a polynomial bound such
that every basis vector `b` is, as the translation `inl(b)`, computed from the generators of `S` by
a well-formed straight-line program of length at most the bound. -/
theorem transport_local_size_words : ∃ alg : AffGroupInst → AffGroupInst.Out,
    ComputableInPolyTime alg AffGroupInst.enc AffGroupInst.encOut ∧
      (∀ I : AffGroupInst, I.Valid → AffGroupInst.Spec I (alg I)) ∧
      ∃ c d : ℕ, ∀ (I : AffGroupInst) (hv : I.Valid)
        (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)), I.RepOK ρ →
        ∀ b ∈ (alg I).2.1, ∃ P : SLP, P.WellFormed I.sGens.length ∧
          P.instrs.length ≤ c * ((AffGroupInst.enc I).length + 1) ^ d ∧
          P.eval (sElts hv ρ) =
            [SemidirectProduct.inl (Multiplicative.ofAdd (decVec (decFp I.p) I.n b))] := by
  obtain ⟨alg, hpt, hspec⟩ := transport_local_size
  obtain ⟨c, d, h⟩ := F2SLP.affine_kernel_slp
  refine ⟨alg, hpt, hspec, c, d, fun I hv ρ hρ b hb => h I hv ρ hρ _ ?_⟩
  obtain ⟨-, ⟨-, hspan⟩, -⟩ := hspec I hv ρ hρ
  have hmem : decVec (decFp I.p) I.n b ∈
      ((Submodule.span (ZMod I.p) {v | ∃ u ∈ (alg I).2.1, decVec (decFp I.p) I.n u = v} :
        Submodule (ZMod I.p) (Fin I.n → ZMod I.p)) : Set (Fin I.n → ZMod I.p)) :=
    Submodule.subset_span ⟨b, hb, rfl⟩
  rw [hspan] at hmem
  exact hmem

end GroupIso.Deg2
