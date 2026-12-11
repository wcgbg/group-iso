import GroupIso.MTC.Leaves.Restrict
import GroupIso.Algo.FqLinAlg.PolyTime

/-!
# Restriction of scalars for `lem:semisimple-quotient`: polynomial time

The instance `toAlgInst x` of `struct:algebra` (`MTC/Leaves/Restrict.lean`) is computed from `x`
in polynomial time: it lists `f · (number of basis pairs)` matrices of size `2 n f`, each built by
`FqLA.expandMat`.
-/

namespace GroupIso.MTC.Leaves

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem blockDiag_polyTime : ComputableInPolyTime
    (fun q : ℕ × FMat × FMat => blockDiag q.1 q.2.1 q.2.2)
    (encPair encUnary (encPair encFMat encFMat)) encFMat := by
  unfold blockDiag
  polytime

theorem shiftMat_polyTime : ComputableInPolyTime (fun q : ℕ × FMat => shiftMat q.1 q.2)
    (encPair encUnary encFMat) encFMat := by
  unfold shiftMat shiftVec
  polytime

/-- The encoding of `((p, poly), n, b)`. -/
abbrev encFNB : ((ℕ × List ℕ) × ℕ × FPair) ↪ List Bool :=
  encPair encField (encPair encUnary (encPair encFMat encFMat))

theorem restrictPair_polyTime : ComputableInPolyTime
    (fun q : ((ℕ × List ℕ) × ℕ × FPair) × ℕ =>
      restrictPair ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 q.1.2.2 q.2)
    (encPair encFNB encUnary) encFMat := by
  have h1 := fst encFNB encUnary
  have hk := snd encFNB encUnary
  have hp := h1.fst'.fst'
  have hpoly := h1.fst'.snd'
  have hn := h1.snd'.fst'
  have hU := h1.snd'.snd'.fst'
  have hV := h1.snd'.snd'.snd'
  have hsU := shiftMat_polyTime.comp (g := fun q : ((ℕ × List ℕ) × ℕ × FPair) × ℕ =>
    (q.2, q.1.2.2.1)) (hk.prod hU)
  have hsV := shiftMat_polyTime.comp (g := fun q : ((ℕ × List ℕ) × ℕ × FPair) × ℕ =>
    (q.2, q.1.2.2.2)) (hk.prod hV)
  have heU := expandMat_polyTime hp hpoly hn hn hsU
  have heV := expandMat_polyTime hp hpoly hn hn hsV
  have hN := unary_mul' hn (deg_polyTime hpoly)
  exact blockDiag_polyTime.comp (g := fun q : ((ℕ × List ℕ) × ℕ × FPair) × ℕ =>
    (q.1.2.1 * (q.1.1.2.length - 1),
      expandMat ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 q.1.2.1 (shiftMat q.2 q.1.2.2.1),
      expandMat ⟨q.1.1.1, q.1.1.2⟩ q.1.2.1 q.1.2.1 (shiftMat q.2 q.1.2.2.2)))
    (hN.prod (heU.prod heV))

/-- The encoding of `((p, poly), n, basis)`. -/
abbrev encFNL : ((ℕ × List ℕ) × ℕ × List FPair) ↪ List Bool :=
  encPair encField (encPair encUnary (encList (encPair encFMat encFMat)))

theorem restrictBasis_eq (q : (ℕ × List ℕ) × ℕ × List FPair) :
    restrictBasis ⟨q.1.1, q.1.2⟩ q.2.1 q.2.2 = q.2.2.flatMap fun b =>
      (List.range (q.1.2.length - 1)).map fun k =>
        restrictPair ⟨q.1.1, q.1.2⟩ q.2.1 b k := rfl

theorem restrictBasis_polyTime : ComputableInPolyTime
    (fun q : (ℕ × List ℕ) × ℕ × List FPair => restrictBasis ⟨q.1.1, q.1.2⟩ q.2.1 q.2.2)
    encFNL (encList encFMat) := by
  have h1 := fst encFNL (encPair encFMat encFMat)
  have hb := snd encFNL (encPair encFMat encFMat)
  have g1 := fst (encPair encFNL (encPair encFMat encFMat)) encUnary
  have hk := snd (encPair encFNL (encPair encFMat encFMat)) encUnary
  have hpair : ComputableInPolyTime
      (fun z : (((ℕ × List ℕ) × ℕ × List FPair) × FPair) × ℕ =>
        ((((z.1.1.1.1, z.1.1.1.2), z.1.1.2.1, z.1.2) : (ℕ × List ℕ) × ℕ × FPair), z.2))
      (encPair (encPair encFNL (encPair encFMat encFMat)) encUnary) (encPair encFNB encUnary) :=
    (((h1.comp' g1).fst'.prod ((h1.comp' g1).snd'.fst'.prod (hb.comp' g1))).prod hk)
  have hinner : ComputableInPolyTime
      (fun z : (((ℕ × List ℕ) × ℕ × List FPair) × FPair) × ℕ =>
        restrictPair ⟨z.1.1.1.1, z.1.1.1.2⟩ z.1.1.2.1 z.1.2 z.2)
      (encPair (encPair encFNL (encPair encFMat encFMat)) encUnary) encFMat :=
    restrictPair_polyTime.comp (g := fun z : (((ℕ × List ℕ) × ℕ × List FPair) × FPair) × ℕ =>
      ((((z.1.1.1.1, z.1.1.1.2), z.1.1.2.1, z.1.2) : (ℕ × List ℕ) × ℕ × FPair), z.2)) hpair
  have hrange : ComputableInPolyTime
      (fun z : ((ℕ × List ℕ) × ℕ × List FPair) × FPair => List.range (z.1.1.2.length - 1))
      (encPair encFNL (encPair encFMat encFMat)) (encList encUnary) :=
    range.comp' (deg_polyTime h1.fst'.snd')
  have hmap := mapWithInput (f := fun (z : ((ℕ × List ℕ) × ℕ × List FPair) × FPair) k =>
      restrictPair ⟨z.1.1.1, z.1.1.2⟩ z.1.2.1 z.2 k) hrange hinner
  have hlist : ComputableInPolyTime (fun q : (ℕ × List ℕ) × ℕ × List FPair => q.2.2) encFNL
      (encList (encPair encFMat encFMat)) := (snd _ _).snd'
  have h := flatMapWithInput (f := fun (q : (ℕ × List ℕ) × ℕ × List FPair) (b : FPair) =>
      (List.range (q.1.2.length - 1)).map fun k => restrictPair ⟨q.1.1, q.1.2⟩ q.2.1 b k)
    hlist hmap
  simpa only [restrictBasis_eq] using h

end PolyTime

/-- **`toAlgInst` is polynomial-time.** -/
theorem toAlgInst_polyTime : ComputableInPolyTime toAlgInst SSQInst.enc AlgInst.enc := by
  have ht : ComputableInPolyTime SSQInst.equivTuple SSQInst.enc
      (encPair encField (encPair encUnary (encPair (encList encFMat)
        (encPair (encList encFPair) encFPair)))) :=
    ComputableInPolyTime.of_eq fun _ => by rw [SSQInst.enc, encOfEquiv_apply]
  have hs : ComputableInPolyTime AlgInst.equivTuple.symm
      (encPair encUnary (encPair encUnary (encPair (encList encFMat) encUnary))) AlgInst.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [AlgInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  let encT := encPair encField (encPair encUnary (encPair (encList encFMat)
    (encPair (encList encFPair) encFPair)))
  have hp : ComputableInPolyTime (fun t : SSQInst.Tuple => t.1.1) encT encUnary :=
    (fst _ _).fst'
  have hpoly : ComputableInPolyTime (fun t : SSQInst.Tuple => t.1.2) encT (encList encUnary) :=
    (fst _ _).snd'
  have hn : ComputableInPolyTime (fun t : SSQInst.Tuple => t.2.1) encT encUnary :=
    (snd _ _).fst'
  have hbasis : ComputableInPolyTime (fun t : SSQInst.Tuple => t.2.2.2.1) encT
      (encList encFPair) :=
    (snd _ _).snd'.snd'.fst'
  have hm := unary_add' (unary_mul' hn (deg_polyTime hpoly)) (unary_mul' hn (deg_polyTime hpoly))
  have hB := restrictBasis_polyTime.comp (g := fun t : SSQInst.Tuple =>
    ((t.1.1, t.1.2), t.2.1, t.2.2.2.1)) ((hp.prod hpoly).prod (hn.prod hbasis))
  have htup : ComputableInPolyTime (fun t : SSQInst.Tuple =>
      (t.1.1, t.2.1 * (t.1.2.length - 1) + t.2.1 * (t.1.2.length - 1),
        restrictBasis ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.2.1, t.1.1)) encT
      (encPair encUnary (encPair encUnary (encPair (encList encFMat) encUnary))) :=
    hp.prod (hm.prod (hB.prod hp))
  have e : toAlgInst = fun x => AlgInst.equivTuple.symm
      ((fun t : SSQInst.Tuple => (t.1.1, t.2.1 * (t.1.2.length - 1) + t.2.1 * (t.1.2.length - 1),
        restrictBasis ⟨t.1.1, t.1.2⟩ t.2.1 t.2.2.2.1, t.1.1)) (SSQInst.equivTuple x)) :=
    funext fun _ => rfl
  rw [e]
  exact hs.comp (htup.comp ht)

end GroupIso.MTC.Leaves
