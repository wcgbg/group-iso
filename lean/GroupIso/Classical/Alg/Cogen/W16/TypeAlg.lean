import GroupIso.Classical.Alg.Cogen.W16.TypeNat
import GroupIso.Classical.Alg.Cogen.W4.FieldPolyTime

/-!
# The classical type of the factor of a block: the algorithm

A helper for `W14Cogen.factorEnvCover_alg` (`matrix:local-structural-input-its-construction`, `family:binary-target-models`), namespace
`GroupIso.W16Cogen`. `typesAlg` lists the classical types of the factors of an instance: for each
factor, the type test `W5MG.formCore` of `LC.classical_form` (`matrix:local-structural-input-its-construction`) on the natural
matrices of the factor computed by `W3Coords.natCoords`.

* `facType`, `typesAlg`: the type of one factor and the list of the types.
* `typesAlg_polyTime`: polynomial time (`natCoords_polyTime`, `formCore_polyTime`).
* `typesAlg_spec`: for every classical witness `(Fs, Φ)` and every factor `i`, the entry `i` of
  `typesAlg` is the type of `Fs i` (`natC_type`).
-/

namespace GroupIso.W16Cogen

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.MatrixGroup
  GroupIso.MatrixGroup.W3Coords GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg
  GroupIso.W4Cogen GroupIso.Deg2

/-! ### The algorithm -/

attribute [local irreducible] natCoords W5MG.formCore interBasis primElt kBasis unitCoords

/-- **The classical type of one factor** (`matrix:local-structural-input-its-construction`), as a pair of bits
(`ClassicalType.equivBool`): the type test of `LC.classical_form` on the natural matrices computed
by `natCoords` from the listed matrices `xs` of the factor on `F_p^d`. -/
def facType (p d b : ℕ) (xs : List FMat) : Bool × Bool :=
  (W5MG.formCore ⟨p, (natCoords p d b xs).1⟩ (natCoords p d b xs).2.1 (natCoords p d b xs).2.2.2).1

/-- The types of the factors, on tuples. -/
def typesT (t : ReprRedInst.Tuple) : List (Bool × Bool) :=
  (List.range t.2.1.length).map fun i =>
    facType t.1 (t.2.1.getD i 0) t.2.2.2.2.2.2 (t.2.2.1.map fun r => r.getD i [])

/-- **The classical types of the factors**, one entry per factor. The field data are not used (the
natural coordinates are recomputed by `natCoords`, which shares the field and the basis with
`W4Cogen.fieldOf`). -/
def typesAlg (x : ReprRedInst × FieldData) : List (Bool × Bool) := typesT (ReprRedInst.equivTuple x.1)

/-! ### Polynomial time -/

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem natCoords_polyTime' {p n b : γ → ℕ} {xs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hxs : ComputableInPolyTime xs enc (encList encFMat)) :
    ComputableInPolyTime (fun a => natCoords (p a) (n a) (b a) (xs a)) enc
      (encPair (encList encUnary) (encPair encUnary (encPair encFMat (encList encFMat)))) :=
  natCoords_polyTime.comp (g := fun a => (p a, n a, b a, xs a)) (hp.prod (hn.prod (hb.prod hxs)))

@[fun_prop]
theorem formCore_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {a : γ → ℕ} {nat : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (ha : ComputableInPolyTime a enc encUnary) (hnat : ComputableInPolyTime nat enc (encList encFMat)) :
    ComputableInPolyTime (fun x => W5MG.formCore ⟨p x, poly x⟩ (a x) (nat x)) enc
      (encPair (encPair encBool encBool) encFMat) :=
  W5MG.formCore_polyTime.comp (g := fun x => ((p x, poly x), a x, nat x))
    ((hp.prod hpoly).prod (ha.prod hnat))

end Compositional

theorem facType_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat => facType x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat))))
    (encPair encBool encBool) := by
  unfold facType
  polytime

@[fun_prop]
theorem facType_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p d b : γ → ℕ} {xs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encFMat)) :
    ComputableInPolyTime (fun x => facType (p x) (d x) (b x) (xs x)) enc (encPair encBool encBool) :=
  facType_polyTime.comp (g := fun x => (p x, d x, b x, xs x)) (hp.prod (hd.prod (hb.prod hxs)))

theorem typesT_polyTime : ComputableInPolyTime typesT Alg.encTI (encList (encPair encBool encBool)) := by
  unfold typesT
  polytime

/-- **The types of the factors are computed in polynomial time.** -/
theorem typesAlg_polyTime : ComputableInPolyTime typesAlg (encPair ReprRedInst.enc encFD)
    (encList (encPair encBool encBool)) := by
  have hin : ComputableInPolyTime (fun x : ReprRedInst × FieldData => ReprRedInst.equivTuple x.1)
      (encPair ReprRedInst.enc encFD) Alg.encTI :=
    (ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]).comp
      (fst _ _)
  exact typesT_polyTime.comp hin

/-! ### Correctness -/

/-- **The types of the factors** (`matrix:local-structural-input-its-construction`): for every classical witness `(Fs, Φ)` and
every factor `i`, the entry `i` of `typesAlg` is the type of `Fs i`. -/
theorem typesAlg_spec (I : ReprRedInst) (fd : FieldData) (hI : I.Valid) [Fact I.p.Prime]
    {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp} (hw : I.ClassicalWitness Fs Φ)
    {i : ℕ} (hi : i < I.t) :
    (typesAlg (I, fd)).getD i (false, false) = ClassicalType.equivBool (clKind (Fs ⟨i, hi⟩).form) := by
  have h := natC_type I hI hi hw
  have hi' : i < (List.range I.dims.length).length := by rw [List.length_range]; exact hi
  unfold typesAlg typesT
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi'), List.getElem_map,
    List.getElem_range]
  exact h

end GroupIso.W16Cogen
