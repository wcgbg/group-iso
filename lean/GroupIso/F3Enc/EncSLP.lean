import GroupIso.Deg2.Enc.Main
import GroupIso.MTC.Deg1Enc
import GroupIso.F2SLP.Outputs

/-!
# Answers in the original encoding with straight-line programs (trivial additive kernel)

`prelim:group-encoding`: "All subgroup generators, witnesses, and kernel
elements are returned in the original group encoding, with straight-line programs in `𝒮`"
(straight-line programs: `prelim:permutation-model`), for groups given by matrix and permutation
coordinates (`QTMTEncInst`, the case `a = 0` of `prelim:group-encoding`).

The reduction `F1Deg2.enc_of_perm_Fp` / `enc_of_perm_Fq` solves such an instance through the
faithful permutation representation `phiE : GL(c, q') × Sym(Ω) → Sym(F_p'^{c f'} ⊔ Ω)` and reads
the answer back in the original encoding. A straight-line program in the generators of the
permutation group computes the image of an element; since `phiE` is an injective homomorphism and
programs commute with homomorphisms (`SLP.eval_map`, `prelim:permutation-model`: "the same instructions
evaluate any additional matrix or affine actions"), the same program computes the element itself
from the original generators.

* `EncSLPSpec I out slps`: one well-formed program per listed element of `out` (witness first),
  computing that element from the generators of `H` in `GL(c, q') × Sym(Ω)`.
* `enc_slp_of_perm_Fp`, `enc_slp_of_perm_Fq`: the generic reductions with programs.
* `Deg2.thm_deg2_enc_slp`, `MTC.thm_deg1_enc_slp`: **`thm:deg2`** and **`thm:deg1`** in the
  original encoding with `a = 0`, with straight-line programs.

The case of a nontrivial additive kernel (`QTMTSymInst`, `a > 0`), where the permutation image
does not determine the element, is `GroupIso/F3Enc/SymEncSLP.lean`: there the programs are built
along the kernel computation of `F2Enc` (`F3Enc.symSLP`).
-/

namespace GroupIso.F3Enc

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.F1Deg2

/-- The listed elements of an answer in the original encoding: the witness, then the stabilizer
generators. -/
def elemsOfE : QTMTEncInst.Out → List QTMTEncInst.Elt
  | none => []
  | some (w, gs) => w :: gs

/-- `gs` lists the generators `𝒮` of `H`, as elements of `GL(c, q') × Sym(Ω)`. -/
def IsGens (I : QTMTEncInst) (gs : List I.Γ) : Prop :=
  gs.length = I.base.gens.length ∧ ∀ (j : ℕ) (hj : j < gs.length), I.GenRep j gs[j]

/-- **Straight-line programs for an answer in the original encoding** (`prelim:group-encoding`, `prelim:permutation-model`): one program for each listed element of `out`, in order; each program is well formed
for the generators of `H` and computes that element from them. -/
def EncSLPSpec (I : QTMTEncInst) (out : QTMTEncInst.Out) (slps : List SLP) : Prop :=
  List.Forall₂ (fun e P => P.WellFormed I.base.gens.length ∧
    ∃ g : I.Γ, I.EltRep e g ∧ ∀ gs : List I.Γ, IsGens I gs → P.eval gs = [g])
    (elemsOfE out) slps

theorem elemsOfE_outE (I : QTMTEncInst) (o : TransOut) :
    elemsOfE (outE I o) = (F2SLP.elemsOf o).map (eltE I) := by
  rcases o with _ | ⟨w, gs⟩ <;> rfl

theorem forall₂_and_left {α β : Type*} {R : α → β → Prop} {Q : α → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → (∀ a ∈ l₁, Q a) →
      List.Forall₂ (fun a b => R a b ∧ Q a) l₁ l₂
  | _, _, .nil, _ => .nil
  | _, _, .cons h t, hQ =>
    .cons ⟨h, hQ _ (List.mem_cons_self ..)⟩
      (forall₂_and_left t fun a ha => hQ a (List.mem_cons_of_mem _ ha))

section Transfer

variable {I : QTMTEncInst} {K : Type*} [CommRing K] {dec : FElt → K} {k : ℕ}
  (hv : I.ValidOver dec k) (hb : I.ef.p ^ (eA I) ≤ I.base.budget)

include hv hb in
/-- The generators of the permutation group are the images of the generators of `H`. -/
theorem gensE_map {gs : List I.Γ} (hgs : IsGens I gs) :
    (gensE I).map (decPerm (nV I + I.base.m)) = gs.map (phiE hv.ef hb) := by
  have hlen : (gensE I).length = gs.length := by rw [gensE_length, hgs.1]
  refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
  simp only [List.getElem_map]
  have hj : j < gs.length := by simpa using h2
  exact decPerm_eq (gensE_rep hv.ef hb (hgs.2 j hj) (by rw [hlen]; exact hj))

include hv hb in
/-- **A program for the image computes the element.** -/
theorem encSLP_of_permSLP {l : List ℕ} {P : SLP}
    (hP : PermSLP (nV I + I.base.m) (gensE I) P [l])
    (hl : ∃ σ, PermRep (nV I + I.base.m) l σ ∧ σ ∈ (redInst I).H) :
    P.WellFormed I.base.gens.length ∧
      ∃ g : I.Γ, I.EltRep (eltE I l) g ∧ ∀ gs : List I.Γ, IsGens I gs → P.eval gs = [g] := by
  obtain ⟨hwf, hs, hrep, heval⟩ := hP
  obtain ⟨σ, hσ, hσH⟩ := hl
  rw [redH hv hb, Subgroup.mem_map] at hσH
  obtain ⟨g, -, rfl⟩ := hσH
  refine ⟨gensE_length (I := I) ▸ hwf, g, eltE_rep hv.ef hb hσ, fun gs hgs => ?_⟩
  obtain ⟨σ', hσ', rfl⟩ : ∃ σ', PermRep (nV I + I.base.m) l σ' ∧ hs = [σ'] := by
    rcases hrep with _ | ⟨h1, h2⟩
    exact ⟨_, h1, by rw [List.forall₂_nil_left_iff.mp h2]⟩
  have hσσ : σ' = phiE hv.ef hb g := PermRep.unique hσ' hσ
  rw [gensE_map hv hb hgs, SLP.eval_map] at heval
  obtain ⟨x, hx1, hx2⟩ : ∃ x, P.eval gs = [x] ∧ phiE hv.ef hb x = σ' := by
    rcases h : P.eval gs with _ | ⟨x, _ | ⟨y, t⟩⟩ <;> rw [h] at heval <;> simp at heval
    exact ⟨x, rfl, heval⟩
  rw [hx1, phiE_injective hv.ef hb (hx2.trans hσσ)]

include hv hb in
/-- Programs for the permutation answer give programs for the answer read back. -/
theorem encSLPSpec_of_trans {o : TransOut} {slps : List SLP}
    (hT : F2SLP.TransSLPSpec (redInst I).m (redInst I).gens o slps)
    (hmem : ∀ l ∈ F2SLP.elemsOf o, ∃ σ, PermRep (redInst I).m l σ ∧ σ ∈ (redInst I).H) :
    EncSLPSpec I (outE I o) slps := by
  unfold EncSLPSpec F2SLP.TransSLPSpec at *
  rw [elemsOfE_outE, List.forall₂_map_left_iff]
  exact (forall₂_and_left hT hmem).imp fun l P h =>
    encSLP_of_permSLP hv hb h.1 h.2

end Transfer

/-! ### The reductions with programs -/

/-- **Transporters over `F_p` in the original encoding, with straight-line programs**
(`prelim:group-encoding`, `prelim:matrix-to-permutation`, for `a = 0`): `F1Deg2.enc_of_perm_Fp` with one program in the
generators of `H` for each listed element of the answer. -/
theorem enc_slp_of_perm_Fp (k : ℕ) {A : QTMTInst → TransOut}
    (hA : ComputableInPolyTime A QTMTInst.enc QTMTInst.encOut)
    (hs : ∀ J : QTMTInst, J.ValidFp k → J.SpecFp (A J)) :
    ∃ alg : QTMTEncInst → QTMTEncInst.Out × List SLP,
      ComputableInPolyTime alg QTMTEncInst.enc (encPair QTMTEncInst.encOut (encList SLP.enc)) ∧
        ∀ I : QTMTEncInst, I.ValidFp k → I.SpecFp (alg I).1 ∧ EncSLPSpec I (alg I).1 (alg I).2 := by
  obtain ⟨alg', hpt', h'⟩ := F2SLP.qtmt_with_slp hA (V := fun J => J.ValidFp k)
    fun J hJ => ⟨_, inferInstance, decFp J.field.p, k, hJ.2.2, hs J hJ⟩
  have hR : ComputableInPolyTime (fun I => alg' (redInst I)) QTMTEncInst.enc
      (encPair QTMTInst.encOut (encList SLP.enc)) := hpt'.comp redInst_polyTime
  refine ⟨fun I => (outE I (alg' (redInst I)).1, (alg' (redInst I)).2), ?_, fun I hI => ?_⟩
  · exact (outE_polyTime.comp (g := fun I => (I, (alg' (redInst I)).1))
      (id'.prod ((fst _ _).comp hR))).prod ((snd _ _).comp hR)
  · obtain ⟨hp, hf, hv⟩ := hI
    have hb := hb_of_valid hv
    have hJ : (redInst I).ValidFp k := ⟨hp, hf, redInst_validOver hv hb⟩
    obtain ⟨h1, h2⟩ := h' _ hJ
    have hsJ := hs _ hJ
    refine ⟨?_, ?_⟩
    · show I.SpecOver _ (outE I (alg' (redInst I)).1)
      rw [h1]; exact specOver_of_red hv hb hsJ
    · show EncSLPSpec I (outE I (alg' (redInst I)).1) (alg' (redInst I)).2
      rw [h1]
      exact encSLPSpec_of_trans hv hb h2 (F2SLP.mem_of_specOver (redInst_validOver hv hb) hsJ).2

/-- **Transporters over `F_q` in the original encoding, with straight-line programs**, as
`enc_slp_of_perm_Fp`. -/
theorem enc_slp_of_perm_Fq (k : ℕ) {A : QTMTInst → TransOut}
    (hA : ComputableInPolyTime A QTMTInst.enc QTMTInst.encOut)
    (hs : ∀ J : QTMTInst, J.ValidFq k → J.SpecFq (A J)) :
    ∃ alg : QTMTEncInst → QTMTEncInst.Out × List SLP,
      ComputableInPolyTime alg QTMTEncInst.enc (encPair QTMTEncInst.encOut (encList SLP.enc)) ∧
        ∀ I : QTMTEncInst, I.ValidFq k → I.SpecFq (alg I).1 ∧ EncSLPSpec I (alg I).1 (alg I).2 := by
  obtain ⟨alg', hpt', h'⟩ := F2SLP.qtmt_with_slp hA (V := fun J => J.ValidFq k)
    fun J hJ => ⟨_, inferInstance, J.field.dec, k, hJ.2, hs J hJ⟩
  have hR : ComputableInPolyTime (fun I => alg' (redInst I)) QTMTEncInst.enc
      (encPair QTMTInst.encOut (encList SLP.enc)) := hpt'.comp redInst_polyTime
  refine ⟨fun I => (outE I (alg' (redInst I)).1, (alg' (redInst I)).2), ?_, fun I hI => ?_⟩
  · exact (outE_polyTime.comp (g := fun I => (I, (alg' (redInst I)).1))
      (id'.prod ((fst _ _).comp hR))).prod ((snd _ _).comp hR)
  · obtain ⟨hF, hv⟩ := hI
    have hb := hb_of_valid hv
    have hJ : (redInst I).ValidFq k := ⟨hF, redInst_validOver hv hb⟩
    obtain ⟨h1, h2⟩ := h' _ hJ
    have hsJ := hs _ hJ
    refine ⟨?_, ?_⟩
    · show I.SpecOver _ (outE I (alg' (redInst I)).1)
      rw [h1]; exact specOver_of_red hv hb hsJ
    · show EncSLPSpec I (outE I (alg' (redInst I)).1) (alg' (redInst I)).2
      rw [h1]
      exact encSLPSpec_of_trans hv hb h2 (F2SLP.mem_of_specOver (redInst_validOver hv hb) hsJ).2

end GroupIso.F3Enc

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- **`thm:deg2`** in the original group encoding (`a = 0`) **with straight-line programs**
(`thm:deg2` with the output convention of `prelim:group-encoding`): `thm_deg2_enc`, together
with one straight-line program in the generators `𝒮` for the witness and for each source-stabilizer
generator, each computing that element of `GL(c, q') × Sym(Ω)` (`F3Enc.EncSLPSpec`). -/
theorem thm_deg2_enc_slp : ∃ alg : QTMTEncInst → QTMTEncInst.Out × List SLP,
    ComputableInPolyTime alg QTMTEncInst.enc (encPair QTMTEncInst.encOut (encList SLP.enc)) ∧
      ∀ I : QTMTEncInst, I.ValidFp 2 → I.SpecFp (alg I).1 ∧
        F3Enc.EncSLPSpec I (alg I).1 (alg I).2 := by
  obtain ⟨A, hA, hs⟩ := thm_deg2
  exact F3Enc.enc_slp_of_perm_Fp 2 hA hs

end GroupIso.Deg2

namespace GroupIso.MTC

open Turing.MultiTapeTM

/-- **`thm:deg1`** in the original group encoding (`a = 0`) **with straight-line programs**
(`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter` with the output convention of `prelim:group-encoding`): `thm_deg1_enc`, together
with one straight-line program in the generators `𝒮` for each listed element of the answer
(`F3Enc.EncSLPSpec`). -/
theorem thm_deg1_enc_slp : ∃ alg : QTMTEncInst → QTMTEncInst.Out × List SLP,
    ComputableInPolyTime alg QTMTEncInst.enc (encPair QTMTEncInst.encOut (encList SLP.enc)) ∧
      ∀ I : QTMTEncInst, I.ValidFq 1 → I.SpecFq (alg I).1 ∧
        F3Enc.EncSLPSpec I (alg I).1 (alg I).2 := by
  obtain ⟨A, hA, hs⟩ := thm_deg1
  exact F3Enc.enc_slp_of_perm_Fq 1 hA hs

end GroupIso.MTC
