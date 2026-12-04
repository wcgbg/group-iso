import GroupIso.ThreeTensor.Alg2.DataPolyTime

/-!
# Images under the cover map

In the proof of `thm:deg3` the natural modules are defined on a cover `Ĥ = ⟨cGens⟩` of
`H_D / R₀`, with a map `κ : Ĥ → H` given by the images `cImg` of the generators (the specified
product cover of `tensor:completing-equation-m`). The answers computed in `Ĥ` are projected to `H`
(`GroupIso.ThreeTensor.Alg.coverProj`), which needs `κ(g)` for listed elements `g ∈ Ĥ`. As in
`prelim:permutation-model`, constructive membership (`GroupIso.Cited.sims71_membership`) writes `g` as a
straight-line program in `cGens`, and the same program is evaluated on the images `cImg`, by
products and inverses of permutations.

* `coverImg memb (J, l)`: the image list of `κ(g)`, for `g` listed by `l`.
* `coverImg_spec`, `coverImg_polyTime`; `cover_image_alg`: the statement of
  `GroupIso.ThreeTensor.Alg.cover_image`.
-/

namespace GroupIso.ThreeTensor.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.ThreeTensor.Alg (LocInst)

/-- The cover `Ĥ` of a local call, as a permutation group. -/
def coverGrp (J : LocInst) : PermGrp := ⟨J.cm, J.cGens⟩

/-- The image list of `κ(g)` for `g ∈ Ĥ` listed by `x.2`: the program of `g` in the generators of
`Ĥ`, evaluated on their listed images. -/
def coverImg (memb : PermGrp × List ℕ → Option SLP) (x : LocInst × List ℕ) : List ℕ :=
  (slpEval List.range pmul GroupIso.ThreeTensor.Alg.permInv x.1.base.m x.1.cImg
    ((memb (coverGrp x.1, x.2)).getD ⟨[], []⟩)).headD []

/-! ### Correctness -/

/-- **Images under the cover map are correct**, for a correct membership algorithm. -/
theorem coverImg_spec {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb)
    (J : LocInst) (l : List ℕ) (g : Equiv.Perm (Fin J.cm)) (hg : g ∈ J.Hc) (hJ : J.Valid)
    (hl : PermRep J.cm l g) (κ : J.Hc →* Equiv.Perm (Fin J.base.m)) (hκ : J.CoverOK κ) :
    PermRep J.base.m (coverImg memb (J, l)) (κ ⟨g, hg⟩) := by
  have hP : PermsOK J.cm J.cGens := hJ.perms.2.2.2.2
  have heval : SLP.eval (G := J.Hc) (gensIn J.cGens hP) ((memb (coverGrp J, l)).getD ⟨[], []⟩) =
      [⟨g, hg⟩] := memb_eval hmemb hP hl hg
  -- the listed images of the generators
  have hgens : List.Forall₂ (fun a (h : J.Hc) => PermRep J.base.m a (κ h)) J.cImg
      (gensIn J.cGens hP) := by
    refine List.forall₂_iff_get.2 ⟨by rw [length_gensIn, hJ.cImg_len], fun r hr hr' => ?_⟩
    have hr0 : r < J.cGens.length := by rw [← hJ.cImg_len]; exact hr
    obtain ⟨σ, hσ⟩ := hP _ (List.getElem_mem hr0)
    have hx : (gensIn J.cGens hP).get ⟨r, hr'⟩ =
        ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr0) hσ⟩ := by
      apply Subtype.ext
      show ((gensIn J.cGens hP)[r]).1 = σ
      rw [getElem_gensIn, List.getD_eq_getElem _ _ hr0, decPerm_eq hσ]
    rw [hx, hκ r hr0 σ hσ]
    obtain ⟨τ, hτ⟩ := hJ.perms.2.2.2.1 _ (List.getElem_mem hr)
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map, decPerm_eq hτ]
    exact hτ
  have hrel := slpEval_spec (one := List.range) (mul := pmul)
    (inv := GroupIso.ThreeTensor.Alg.permInv) (par := J.base.m)
    (R := fun a (h : J.Hc) => PermRep J.base.m a (κ h))
    (by rw [map_one]; exact permRep_range)
    (fun a b g h ha hb => by rw [map_mul]; exact permRep_pmul ha hb)
    (fun a g ha => by rw [map_inv]; exact GroupIso.ThreeTensor.Alg.permRep_permInv ha)
    hgens ((memb (coverGrp J, l)).getD ⟨[], []⟩)
  rw [heval] at hrel
  obtain ⟨e, rest, he, hrest, heq⟩ := List.forall₂_cons_right_iff.1 hrel
  rw [List.forall₂_nil_right_iff] at hrest
  subst hrest
  rw [coverImg, heq, List.headD_cons]
  exact he

/-! ### Polynomial time -/

theorem BL_range' {N m : ℕ} (hm : m ≤ N) : BL N (List.range m) :=
  ⟨by simpa using hm, fun x hx => (le_of_lt (List.mem_range.1 hx)).trans hm⟩

theorem BL_pmul' {N m : ℕ} (hm : m ≤ N) (σ τ : List ℕ) : BL N (pmul m σ τ) := by
  refine ⟨by simpa [pmul] using hm, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact ((Nat.mod_lt _ (by have := List.mem_range.1 hi; omega)).le).trans hm

theorem BL_permInv' {N m : ℕ} (hm : m ≤ N) (σ : List ℕ) :
    BL N (GroupIso.ThreeTensor.Alg.permInv m σ) := by
  refine ⟨by simpa [GroupIso.ThreeTensor.Alg.permInv] using hm, fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  cases h : (List.range m).filter (fun j => σ.getD j 0 == i) with
  | nil => simp
  | cons y rest =>
    have hy : y ∈ (List.range m).filter (fun j => σ.getD j 0 == i) := by
      rw [h]; exact List.mem_cons_self ..
    simp only [List.mem_filter, List.mem_range] at hy
    simp only [List.headD_cons]
    omega

theorem size_perm {N : ℕ} {l : List ℕ} (h : BL N l) :
    (encPermL l).length ≤ 3 * (N + 1) ^ 2 := size_BL h

/-- **Evaluation of a straight-line program on permutations** is polynomial-time. -/
theorem slpEvalPerm_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List (List ℕ)) × SLP =>
      slpEval List.range pmul GroupIso.ThreeTensor.Alg.permInv x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encPermLs) SLP.enc) encPermLs := by
  have hone : ComputableInPolyTime List.range encUnary encPermL := by polytime
  have hmul : ComputableInPolyTime (fun x : ℕ × List ℕ × List ℕ => pmul x.1 x.2.1 x.2.2)
      (encPair encUnary (encPair encPermL encPermL)) encPermL := pmul_polyTime
  have hinv : ComputableInPolyTime (fun x : ℕ × List ℕ => GroupIso.ThreeTensor.Alg.permInv x.1 x.2)
      (encPair encUnary encPermL) encPermL := GroupIso.ThreeTensor.Alg.permInv_polyTime
  have hle : ∀ m : ℕ, m ≤ (encUnary m).length := fun m => by
    simp [encUnary_apply]
  exact slpEval_polyTime hone hmul hinv (bound := fun m => 3 * ((encUnary m).length + 1) ^ 2)
    (PolyBounded.of_forall_le 3 2 fun _ => le_rfl)
    (fun m => size_perm (BL_range' (hle m)))
    (fun m a b => size_perm (BL_pmul' (hle m) a b))
    (fun m a => size_perm (BL_permInv' (hle m) a))

theorem coverGrp_polyTime : ComputableInPolyTime coverGrp LocInst.enc PermGrp.enc := by
  have h1 : ComputableInPolyTime (fun t : LocInst.Tuple => (t.2.2.2.2.1, t.2.2.2.2.2.1))
      Alg.encLocTup (encPair encUnary encPermLs) := by polytime
  have h2 : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
      PermGrp.enc :=
    of_eq fun t => by simp only [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  exact (h2.comp h1).comp Alg.locTuple_polyTime

theorem locMImg_polyTime : ComputableInPolyTime (fun J : LocInst => (J.base.m, J.cImg))
    LocInst.enc (encPair encUnary encPermLs) := by
  have hm := Alg.qtmtM_polyTime.comp Alg.locBase_polyTime
  have h1 : ComputableInPolyTime (fun t : LocInst.Tuple => t.2.2.2.2.2.2.1) Alg.encLocTup
      encPermLs := by polytime
  exact hm.prod (h1.comp Alg.locTuple_polyTime)

/-- **Images under the cover map are computed in polynomial time.** -/
theorem coverImg_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (coverImg memb) (encPair LocInst.enc encPermL) encPermL := by
  let E := encPair LocInst.enc encPermL
  have hJ : ComputableInPolyTime (fun x : LocInst × List ℕ => x.1) E LocInst.enc := fst _ _
  have hP : ComputableInPolyTime (fun x : LocInst × List ℕ =>
      (memb (coverGrp x.1, x.2)).getD ⟨[], []⟩) E SLP.enc :=
    optionGetDWithInput (hmembPT.comp (g := fun x : LocInst × List ℕ => (coverGrp x.1, x.2))
      ((coverGrp_polyTime.comp hJ).prod (snd _ _))) (const _)
  have hev := slpEvalPerm_polyTime.comp (g := fun x : LocInst × List ℕ =>
    ((x.1.base.m, x.1.cImg), (memb (coverGrp x.1, x.2)).getD ⟨[], []⟩))
    ((locMImg_polyTime.comp hJ).prod hP)
  have h := getOr_polyTime hev (const 0) (const ([] : List ℕ))
  convert h using 1
  funext x
  simp only [coverImg, headD_eq_getOr', Function.comp_def]

/-- **Images under the cover map** (the statement of `GroupIso.ThreeTensor.Alg.cover_image`):
`GroupIso.Cited.sims71_membership` in `Ĥ`, then the program evaluated on the listed images. -/
theorem cover_image_alg : ∃ img : LocInst × List ℕ → List ℕ,
    ComputableInPolyTime img (encPair LocInst.enc encPermL) encPermL ∧
      ∀ (J : LocInst) (l : List ℕ) (g : Equiv.Perm (Fin J.cm)) (hg : g ∈ J.Hc), J.Valid →
        PermRep J.cm l g → ∀ κ, J.CoverOK κ → PermRep J.base.m (img (J, l)) (κ ⟨g, hg⟩) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := GroupIso.Cited.sims71_membership
  exact ⟨coverImg memb, coverImg_polyTime hmembPT, fun J l g hg hJ hl κ hκ =>
    coverImg_spec (fun G σ hG hσ => hmemb G σ hG hσ) J l g hg hJ hl κ hκ⟩

end GroupIso.ThreeTensor.Alg2
