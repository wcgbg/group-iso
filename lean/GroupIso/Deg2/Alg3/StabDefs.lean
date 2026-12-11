import GroupIso.Deg2.Alg2.Split
import GroupIso.Deg2.Alg2.FpArithPolyTime
import GroupIso.GroupIsoSec.SmallSubset

/-!
# The set stabilizer of step R3(b): definitions and polynomial time

`transport:selected-coordinates-splitting-parameter` (the selected summand indices `I_j` and `b_j = |I_j|`) and `rewrite:step-evaluate` (step
R3(b) of `rewrite:common-algorithm`). The computations of `sel_stab` on the lists of a call state:

* `usedB`, `botB`, `lblL`: the labels `I_j`, as the list of pairs `(μ, α)` of a selected part `μ`
  used in position `j` and a block `α` of it, followed by `⊥_j = (n, 0)` when present;
* `argmaxL`: a position with maximal `b_j`;
* `blkL`, `imgBlk`, `imgLbl`, `genPerm`, `lamGensL`: the permutation of `I_i` induced by a
  generator of `H`, read from its matrices: the block `α` goes to the block of the first nonzero
  entry of the first column of `α`;
* `stabAlg`: the output `(i, A, gA, reps)`, from the setwise transporter of `group:small-subset`
  (stabilizer of `A`, and one witness for each `k`-subset `B` of `I_i`, as a bit mask) and
  the succinct generating sets of `sims71_succinctGens`.

Each helper has a polynomial-time certificate, with a composed `@[fun_prop]` form.
-/

namespace GroupIso.Deg2.Alg3.Stab

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA Turing.MultiTapeTM
open GroupIso.GroupIsoSec.SmallSubsetAlg

/-! ### Definitions -/

/-- The factor row `row` (module indices) with positions `pos` has the module `μ` in position
`j`. -/
def anyRow (row pos : List ℕ) (μ j : ℕ) : Bool :=
  (List.range row.length).any fun t => row.getD t 0 == μ && pos.getD t 0 == j

/-- The module `μ` is used in position `j` (`usedAt`). -/
def usedB (idx pos : List (List ℕ)) (μ j : ℕ) : Bool :=
  (List.range idx.length).any fun c => anyRow (idx.getD c []) (pos.getD c []) μ j

/-- The summand with factor row `row` has no factor or an active factor in position `j`. -/
def botRow (row pos kinds : List ℕ) (j : ℕ) : Bool :=
  (List.range row.length).all (fun t => pos.getD t 0 != j) ||
    (List.range row.length).any fun t => pos.getD t 0 == j && kinds.getD (row.getD t 0) 0 == 0

/-- The fixed symbol `⊥_j` is present (`botAt`). -/
def botB (idx pos : List (List ℕ)) (kinds : List ℕ) (j : ℕ) : Bool :=
  (List.range idx.length).any fun c => botRow (idx.getD c []) (pos.getD c []) kinds j

/-- The selected parts used in position `j`. -/
def selMods (n : ℕ) (kinds : List ℕ) (idx pos : List (List ℕ)) (j : ℕ) : List ℕ :=
  (List.range n).filter fun μ => kinds.getD μ 0 == 1 && usedB idx pos μ j

/-- The labels `(μ, 0), …, (μ, n - 1)`. -/
def pairsOf (μ n : ℕ) : List (ℕ × ℕ) := (List.range n).map fun α => (μ, α)

/-- **The labels `I_j`** (`transport:selected-coordinates-splitting-parameter`): `(μ, α)` for the selected parts `μ` used in
position `j` and their blocks `α`, then `⊥_j = (n, 0)` if present. -/
def lblL (n : ℕ) (kinds blens : List ℕ) (idx pos : List (List ℕ)) (j : ℕ) : List (ℕ × ℕ) :=
  (selMods n kinds idx pos j).flatMap (fun μ => pairsOf μ (blens.getD μ 0)) ++
    if botB idx pos kinds j then pairsOf n 1 else []

/-- The first index of a maximal entry. -/
def argmaxL (l : List ℕ) : ℕ :=
  ((List.range l.length).filter fun j =>
    (List.range l.length).all fun j' => decide (l.getD j' 0 ≤ l.getD j 0)).headD 0

/-- The block of each coordinate of a module with block dimensions `bs`. -/
def blkL (bs : List ℕ) : List ℕ :=
  (List.range bs.length).flatMap fun β => List.replicate (bs.getD β 0) β

/-- The first index of `a` in `l`. -/
def firstIdx (l : List ℕ) (a : ℕ) : ℕ := ((List.range l.length).filter fun k => l.getD k 0 == a).headD 0

/-- The first nonzero row of the column `k0` of `M`. -/
def rowOf (p d : ℕ) (M : FMat) (k0 : ℕ) : ℕ :=
  ((List.range d).filter fun k => 0 < md p (elt M k k0)).headD 0

/-- The image of the block `α` under the matrix `M`: the block of the first nonzero entry of the
first column of `α`. -/
def imgBlk (p d : ℕ) (M : FMat) (bs : List ℕ) (α : ℕ) : ℕ :=
  (blkL bs).getD (rowOf p d M (firstIdx (blkL bs) α)) 0

/-- The image block of the label `(μ, α)` under the generator with matrices `Ms` (the label
`(μ, α)` goes to `(μ, imgA … μ α)`; the fixed symbol `(n, 0)` is fixed). -/
def imgA (p n : ℕ) (dims : List ℕ) (Ms : List FMat) (blocks : List (List ℕ)) (μ α : ℕ) : ℕ :=
  if μ < n then imgBlk p (dims.getD μ 0) (Ms.getD μ []) (blocks.getD μ []) α else α

/-- The index of the label `(a, b)` in the label list with components `L1`, `L2`. -/
def idxIn (L1 L2 : List ℕ) (a b : ℕ) : ℕ :=
  ((List.range L1.length).filter fun t => L1.getD t 0 == a && L2.getD t 0 == b).headD 0

/-- The permutation of the label list with components `L1`, `L2` induced by the generator with
matrices `Ms`, as a list of label indices. -/
def genPerm (p n : ℕ) (dims : List ℕ) (Ms : List FMat) (blocks : List (List ℕ)) (L1 L2 : List ℕ) :
    List ℕ :=
  (List.range L1.length).map fun t =>
    idxIn L1 L2 (L1.getD t 0) (imgA p n dims Ms blocks (L1.getD t 0) (L2.getD t 0))

/-! ### Polynomial time of the helpers -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem anyRow_polyTime : ComputableInPolyTime (fun x : List ℕ × List ℕ × ℕ × ℕ =>
    anyRow x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encList encUnary) (encPair (encList encUnary) (encPair encUnary encUnary))) encBool := by
  unfold anyRow; polytime

@[fun_prop]
theorem anyRow_polyTime' {row pos : γ → List ℕ} {μ j : γ → ℕ}
    (h1 : ComputableInPolyTime row enc (encList encUnary))
    (h2 : ComputableInPolyTime pos enc (encList encUnary))
    (h3 : ComputableInPolyTime μ enc encUnary) (h4 : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => anyRow (row x) (pos x) (μ x) (j x)) enc encBool :=
  anyRow_polyTime.comp (g := fun x => (row x, pos x, μ x, j x)) (h1.prod (h2.prod (h3.prod h4)))

theorem usedB_polyTime : ComputableInPolyTime (fun x : List (List ℕ) × List (List ℕ) × ℕ × ℕ =>
    usedB x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encList (encList encUnary)) (encPair (encList (encList encUnary))
      (encPair encUnary encUnary))) encBool := by
  unfold usedB; polytime

@[fun_prop]
theorem usedB_polyTime' {idx pos : γ → List (List ℕ)} {μ j : γ → ℕ}
    (h1 : ComputableInPolyTime idx enc (encList (encList encUnary)))
    (h2 : ComputableInPolyTime pos enc (encList (encList encUnary)))
    (h3 : ComputableInPolyTime μ enc encUnary) (h4 : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => usedB (idx x) (pos x) (μ x) (j x)) enc encBool :=
  usedB_polyTime.comp (g := fun x => (idx x, pos x, μ x, j x)) (h1.prod (h2.prod (h3.prod h4)))

theorem botRow_polyTime : ComputableInPolyTime (fun x : List ℕ × List ℕ × List ℕ × ℕ =>
    botRow x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encList encUnary) (encPair (encList encUnary) (encPair (encList encUnary) encUnary)))
    encBool := by
  unfold botRow; polytime

@[fun_prop]
theorem botRow_polyTime' {row pos kinds : γ → List ℕ} {j : γ → ℕ}
    (h1 : ComputableInPolyTime row enc (encList encUnary))
    (h2 : ComputableInPolyTime pos enc (encList encUnary))
    (h3 : ComputableInPolyTime kinds enc (encList encUnary)) (h4 : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => botRow (row x) (pos x) (kinds x) (j x)) enc encBool :=
  botRow_polyTime.comp (g := fun x => (row x, pos x, kinds x, j x)) (h1.prod (h2.prod (h3.prod h4)))

theorem botB_polyTime : ComputableInPolyTime (fun x : List (List ℕ) × List (List ℕ) × List ℕ × ℕ =>
    botB x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encList (encList encUnary)) (encPair (encList (encList encUnary))
      (encPair (encList encUnary) encUnary))) encBool := by
  unfold botB; polytime

@[fun_prop]
theorem botB_polyTime' {idx pos : γ → List (List ℕ)} {kinds : γ → List ℕ} {j : γ → ℕ}
    (h1 : ComputableInPolyTime idx enc (encList (encList encUnary)))
    (h2 : ComputableInPolyTime pos enc (encList (encList encUnary)))
    (h3 : ComputableInPolyTime kinds enc (encList encUnary)) (h4 : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => botB (idx x) (pos x) (kinds x) (j x)) enc encBool :=
  botB_polyTime.comp (g := fun x => (idx x, pos x, kinds x, j x)) (h1.prod (h2.prod (h3.prod h4)))

theorem pairsOf_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => pairsOf x.1 x.2)
    (encPair encUnary encUnary) (encList (encPair encUnary encUnary)) := by
  unfold pairsOf; polytime

@[fun_prop]
theorem pairsOf_polyTime' {μ n : γ → ℕ}
    (h1 : ComputableInPolyTime μ enc encUnary) (h2 : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x => pairsOf (μ x) (n x)) enc (encList (encPair encUnary encUnary)) :=
  pairsOf_polyTime.comp (g := fun x => (μ x, n x)) (h1.prod h2)

theorem selMods_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List ℕ) × List (List ℕ) × ℕ =>
      selMods x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encUnary))
      (encPair (encList (encList encUnary)) encUnary)))) (encList encUnary) := by
  unfold selMods; polytime

@[fun_prop]
theorem selMods_polyTime' {n j : γ → ℕ} {kinds : γ → List ℕ} {idx pos : γ → List (List ℕ)}
    (h1 : ComputableInPolyTime n enc encUnary) (h2 : ComputableInPolyTime kinds enc (encList encUnary))
    (h3 : ComputableInPolyTime idx enc (encList (encList encUnary)))
    (h4 : ComputableInPolyTime pos enc (encList (encList encUnary)))
    (h5 : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => selMods (n x) (kinds x) (idx x) (pos x) (j x)) enc
      (encList encUnary) :=
  selMods_polyTime.comp (g := fun x => (n x, kinds x, idx x, pos x, j x))
    (h1.prod (h2.prod (h3.prod (h4.prod h5))))

theorem lblL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List ℕ × List (List ℕ) × List (List ℕ) × ℕ =>
      lblL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair (encList encUnary) (encPair (encList encUnary)
      (encPair (encList (encList encUnary)) (encPair (encList (encList encUnary)) encUnary)))))
    (encList (encPair encUnary encUnary)) := by
  unfold lblL; polytime

@[fun_prop]
theorem lblL_polyTime' {n j : γ → ℕ} {kinds blens : γ → List ℕ} {idx pos : γ → List (List ℕ)}
    (h1 : ComputableInPolyTime n enc encUnary) (h2 : ComputableInPolyTime kinds enc (encList encUnary))
    (h3 : ComputableInPolyTime blens enc (encList encUnary))
    (h4 : ComputableInPolyTime idx enc (encList (encList encUnary)))
    (h5 : ComputableInPolyTime pos enc (encList (encList encUnary)))
    (h6 : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun x => lblL (n x) (kinds x) (blens x) (idx x) (pos x) (j x)) enc
      (encList (encPair encUnary encUnary)) :=
  lblL_polyTime.comp (g := fun x => (n x, kinds x, blens x, idx x, pos x, j x))
    (h1.prod (h2.prod (h3.prod (h4.prod (h5.prod h6)))))

theorem argmaxL_polyTime : ComputableInPolyTime argmaxL (encList encUnary) encUnary := by
  unfold argmaxL; polytime

@[fun_prop]
theorem argmaxL_polyTime' {l : γ → List ℕ} (h : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun x => argmaxL (l x)) enc encUnary :=
  argmaxL_polyTime.comp h

theorem blkL_polyTime : ComputableInPolyTime blkL (encList encUnary) (encList encUnary) := by
  unfold blkL; polytime

@[fun_prop]
theorem blkL_polyTime' {l : γ → List ℕ} (h : ComputableInPolyTime l enc (encList encUnary)) :
    ComputableInPolyTime (fun x => blkL (l x)) enc (encList encUnary) :=
  blkL_polyTime.comp h

theorem firstIdx_polyTime : ComputableInPolyTime (fun x : List ℕ × ℕ => firstIdx x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold firstIdx; polytime

@[fun_prop]
theorem firstIdx_polyTime' {l : γ → List ℕ} {a : γ → ℕ}
    (h1 : ComputableInPolyTime l enc (encList encUnary)) (h2 : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => firstIdx (l x) (a x)) enc encUnary :=
  firstIdx_polyTime.comp (g := fun x => (l x, a x)) (h1.prod h2)

theorem rowOf_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat × ℕ =>
    rowOf x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encUnary))) encUnary := by
  unfold rowOf; polytime

@[fun_prop]
theorem rowOf_polyTime' {p d k : γ → ℕ} {M : γ → FMat}
    (h1 : ComputableInPolyTime p enc encUnary) (h2 : ComputableInPolyTime d enc encUnary)
    (h3 : ComputableInPolyTime M enc encFMat) (h4 : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => rowOf (p x) (d x) (M x) (k x)) enc encUnary :=
  rowOf_polyTime.comp (g := fun x => (p x, d x, M x, k x)) (h1.prod (h2.prod (h3.prod h4)))

theorem imgBlk_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat × List ℕ × ℕ =>
    imgBlk x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat (encPair (encList encUnary) encUnary))))
    encUnary := by
  unfold imgBlk; polytime

@[fun_prop]
theorem imgBlk_polyTime' {p d α : γ → ℕ} {M : γ → FMat} {bs : γ → List ℕ}
    (h1 : ComputableInPolyTime p enc encUnary) (h2 : ComputableInPolyTime d enc encUnary)
    (h3 : ComputableInPolyTime M enc encFMat) (h4 : ComputableInPolyTime bs enc (encList encUnary))
    (h5 : ComputableInPolyTime α enc encUnary) :
    ComputableInPolyTime (fun x => imgBlk (p x) (d x) (M x) (bs x) (α x)) enc encUnary :=
  imgBlk_polyTime.comp (g := fun x => (p x, d x, M x, bs x, α x))
    (h1.prod (h2.prod (h3.prod (h4.prod h5))))

theorem imgA_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List ℕ × List FMat × List (List ℕ) × ℕ × ℕ =>
      imgA x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encPair (encList encFMat)
      (encPair (encList (encList encUnary)) (encPair encUnary encUnary)))))) encUnary := by
  unfold imgA; polytime

@[fun_prop]
theorem imgA_polyTime' {p n μ α : γ → ℕ} {dims : γ → List ℕ} {Ms : γ → List FMat}
    {blocks : γ → List (List ℕ)}
    (h1 : ComputableInPolyTime p enc encUnary) (h2 : ComputableInPolyTime n enc encUnary)
    (h3 : ComputableInPolyTime dims enc (encList encUnary))
    (h4 : ComputableInPolyTime Ms enc (encList encFMat))
    (h5 : ComputableInPolyTime blocks enc (encList (encList encUnary)))
    (h6 : ComputableInPolyTime μ enc encUnary) (h7 : ComputableInPolyTime α enc encUnary) :
    ComputableInPolyTime (fun x => imgA (p x) (n x) (dims x) (Ms x) (blocks x) (μ x) (α x)) enc
      encUnary :=
  imgA_polyTime.comp (g := fun x => (p x, n x, dims x, Ms x, blocks x, μ x, α x))
    (h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod h7))))))

theorem idxIn_polyTime : ComputableInPolyTime (fun x : List ℕ × List ℕ × ℕ × ℕ =>
    idxIn x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encList encUnary) (encPair (encList encUnary) (encPair encUnary encUnary))) encUnary := by
  unfold idxIn; polytime

@[fun_prop]
theorem idxIn_polyTime' {L1 L2 : γ → List ℕ} {a b : γ → ℕ}
    (h1 : ComputableInPolyTime L1 enc (encList encUnary))
    (h2 : ComputableInPolyTime L2 enc (encList encUnary))
    (h3 : ComputableInPolyTime a enc encUnary) (h4 : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => idxIn (L1 x) (L2 x) (a x) (b x)) enc encUnary :=
  idxIn_polyTime.comp (g := fun x => (L1 x, L2 x, a x, b x)) (h1.prod (h2.prod (h3.prod h4)))

theorem genPerm_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List ℕ × List FMat × List (List ℕ) × List ℕ × List ℕ =>
      genPerm x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encPair (encList encFMat)
      (encPair (encList (encList encUnary)) (encPair (encList encUnary) (encList encUnary)))))))
    (encList encUnary) := by
  unfold genPerm; polytime

@[fun_prop]
theorem genPerm_polyTime' {p n : γ → ℕ} {dims L1 L2 : γ → List ℕ} {Ms : γ → List FMat}
    {blocks : γ → List (List ℕ)}
    (h1 : ComputableInPolyTime p enc encUnary) (h2 : ComputableInPolyTime n enc encUnary)
    (h3 : ComputableInPolyTime dims enc (encList encUnary))
    (h4 : ComputableInPolyTime Ms enc (encList encFMat))
    (h5 : ComputableInPolyTime blocks enc (encList (encList encUnary)))
    (h6 : ComputableInPolyTime L1 enc (encList encUnary))
    (h7 : ComputableInPolyTime L2 enc (encList encUnary)) :
    ComputableInPolyTime (fun x => genPerm (p x) (n x) (dims x) (Ms x) (blocks x) (L1 x) (L2 x)) enc
      (encList encUnary) :=
  genPerm_polyTime.comp (g := fun x => (p x, n x, dims x, Ms x, blocks x, L1 x, L2 x))
    (h1.prod (h2.prod (h3.prod (h4.prod (h5.prod (h6.prod h7))))))

end PolyTime

end GroupIso.Deg2.Alg3.Stab
