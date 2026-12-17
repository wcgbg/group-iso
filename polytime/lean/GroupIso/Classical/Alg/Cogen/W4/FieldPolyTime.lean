import GroupIso.Classical.Alg.Cogen.W4.FieldAlg
import GroupIso.MatrixGroup.LC.CoordsPolyTime
import GroupIso.Classical.Alg.EmbedPolyTime

/-!
# The field data: polynomial time

`fieldData_polyTime`: the field data of an instance are computed in time polynomial in its
encoded length. Per factor, `fieldOf` composes the certified steps of the coordinate algorithm of
`thm:large-component` (`interBasis`, `primElt` over at most `budget` candidates, `polyOf`,
`kBasis`, `unitCoords`, `MatrixGroup/LC/CoordsPolyTime.lean`) with the trace matrix (`trElt`, a
fold with a state below `p`, over Horner reductions `FqLA.red`), its inverse (`invL`) and one
matrix product (`matMulF`, `blockDiagL`).
-/

namespace GroupIso.W4Cogen

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.MatrixGroup.W3Coords
  GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg GroupIso.GroupIsoSec.CohomAlg2

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem red_polyTime'' {p : γ → ℕ} {poly e : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (he : ComputableInPolyTime e enc (encList encUnary)) :
    ComputableInPolyTime (fun x => FqLA.red ⟨p x, poly x⟩ (e x)) enc (encList encUnary) :=
  FqLA.red_polyTime hp hpoly he

end Compositional

/-- `trElt` on tuples `((p, poly), k)`. -/
def trEltT (x : (ℕ × List ℕ) × ℕ) : ℕ := trElt ⟨x.1.1, x.1.2⟩ x.2

theorem trEltT_polyTime : ComputableInPolyTime trEltT
    (encPair (encPair encUnary (encList encUnary)) encUnary) encUnary := by
  unfold trEltT trElt FieldPres.deg
  refine ComputableInPolyTime.foldlWith (encA := encUnary) (encL := encList encUnary)
    (par := fun x : (ℕ × List ℕ) × ℕ => x) (list := fun x => List.range (x.1.2.length - 1))
    (init := fun _ => 0)
    (step := fun q acc i =>
      (acc + (FqLA.red ⟨q.1.1, q.1.2⟩ (List.replicate (q.2 + i) 0 ++ [1])).getD i 0) %
        max q.1.1 1)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (B := fun x => x.1.1 + 1) ?_ ?_
  · refine PolyBounded.mono (PolyBounded.self.add (PolyBounded.const 1)) fun x => ?_
    have : x.1.1 ≤ (encPair (encPair encUnary (encList encUnary)) encUnary x).length := by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    omega
  · intro x i _
    simp only [encUnary_apply, List.length_replicate]
    have := foldl_mod_le (max x.1.1 1) (by omega)
      (fun acc i => acc + (FqLA.red ⟨x.1.1, x.1.2⟩ (List.replicate (x.2 + i) 0 ++ [1])).getD i 0)
      ((List.range (x.1.2.length - 1)).take i) 0 (by omega)
    have h2 : max x.1.1 1 ≤ x.1.1 + 1 := by omega
    exact this.trans h2

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem trElt_polyTime' {p : γ → ℕ} {poly : γ → List ℕ} {k : γ → ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary))
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => trElt ⟨p x, poly x⟩ (k x)) enc encUnary :=
  trEltT_polyTime.comp (g := fun x => ((p x, poly x), k x)) ((hp.prod hpoly).prod hk)

@[fun_prop]
theorem primElt_polyTime' {p n b : γ → ℕ} {Cb : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hCb : ComputableInPolyTime Cb enc (encList encFVec)) :
    ComputableInPolyTime (fun x => primElt (p x) (n x) (b x) (Cb x)) enc encFMat :=
  primElt_polyTime.comp (g := fun x => (p x, n x, b x, Cb x)) (hp.prod (hn.prod (hb.prod hCb)))

@[fun_prop]
theorem polyOf_polyTime' {p n f : γ → ℕ} {θ : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hθ : ComputableInPolyTime θ enc encFMat) :
    ComputableInPolyTime (fun x => polyOf (p x) (n x) (f x) (θ x)) enc (encList encUnary) :=
  polyOf_polyTime.comp (g := fun x => (p x, n x, f x, θ x)) (hp.prod (hn.prod (hf.prod hθ)))

@[fun_prop]
theorem kBasis_polyTime' {p n f : γ → ℕ} {θ : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hθ : ComputableInPolyTime θ enc encFMat) :
    ComputableInPolyTime (fun x => kBasis (p x) (n x) (f x) (θ x)) enc
      (encPair encUnary (encList encFVec)) :=
  kBasis_polyTime.comp (g := fun x => (p x, n x, f x, θ x)) (hp.prod (hn.prod (hf.prod hθ)))

@[fun_prop]
theorem unitCoords_polyTime' {p n : γ → ℕ} {Sv : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hSv : ComputableInPolyTime Sv enc (encList encFVec)) :
    ComputableInPolyTime (fun x => unitCoords (p x) (n x) (Sv x)) enc (encList encFVec) :=
  unitCoords_polyTime.comp (g := fun x => (p x, n x, Sv x)) (hp.prod (hn.prod hSv))

end Compositional

/-- The encoding of the field data of one factor. -/
noncomputable abbrev encFO : List ℕ × ℕ × FMat × FMat ↪ List Bool :=
  encPair (encList encUnary) (encPair encUnary (encPair encFMat encFMat))

theorem trMat_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => trMat ⟨x.1, x.2⟩)
    (encPair encUnary (encList encUnary)) encFMat := by
  unfold trMat FieldPres.deg
  polytime

@[fun_prop]
theorem trMat_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p : γ → ℕ} {poly : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary)
    (hpoly : ComputableInPolyTime poly enc (encList encUnary)) :
    ComputableInPolyTime (fun x => trMat ⟨p x, poly x⟩) enc encFMat :=
  trMat_polyTime.comp (g := fun x => (p x, poly x)) (hp.prod hpoly)

theorem fieldOf_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FMat => fieldOf x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) encFO := by
  unfold fieldOf dualCoord
  polytime

@[fun_prop]
theorem fieldOf_polyTime' {γ : Type} {enc : γ ↪ List Bool} {p d b : γ → ℕ} {xs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encFMat)) :
    ComputableInPolyTime (fun x => fieldOf (p x) (d x) (b x) (xs x)) enc encFO :=
  fieldOf_polyTime.comp (g := fun x => (p x, d x, b x, xs x)) (hp.prod (hd.prod (hb.prod hxs)))

/-- `fieldData` on tuples. -/
def fieldDataT (t : ReprRedInst.Tuple) : FieldData :=
  (List.range t.2.1.length).map fun i =>
    fieldOf t.1 (t.2.1.getD i 0) t.2.2.2.2.2.2 (t.2.2.1.map fun r => r.getD i [])

theorem fieldDataT_polyTime : ComputableInPolyTime fieldDataT Alg.encTI encFD := by
  unfold fieldDataT
  polytime

/-- **The field data are computed in polynomial time.** -/
theorem fieldData_polyTime : ComputableInPolyTime fieldData ReprRedInst.enc encFD := by
  have hin : ComputableInPolyTime ReprRedInst.equivTuple ReprRedInst.enc Alg.encTI :=
    ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]
  have heq : fieldData = fun I => fieldDataT (ReprRedInst.equivTuple I) := by
    funext I
    rfl
  rw [heq]
  exact fieldDataT_polyTime.comp hin

end GroupIso.W4Cogen
