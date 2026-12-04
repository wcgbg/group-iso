import GroupIso.MatrixGroup.Alg.HomogSpecProof
import GroupIso.MatrixGroup.Alg.PolyTime
import GroupIso.MatrixGroup.Alg.LayerPoly

/-!
# `app:matrix-layer`: extracting quasisimple components

`app:matrix-components` (statement of `app:matrix-layer`, proof of `app:matrix-layer`). The statement `app_matrix_layer` moved
here unchanged from `GroupIso.MatrixGroup.Components` (which defines `LayerOut` and `LayerSpec`).
It is proved from two steps, both proved:

* `app_matrix_layer_components` (`app:matrix-layer`): the components of `A`, listed once each by
  generators in `A`. The algorithm `W3Layer.compAlg` (`GroupIso.MatrixGroup.Alg.LayerComp`) takes
  a composition series `A = P_0 ▷ ⋯ ▷ P_{t-1} = 1`, the centralisers `C_i = C_{P_i}(P_{i+1})` and
  their derived subgroups, and keeps the nontrivial ones. The group theory is in
  `GroupIso.MatrixGroup.Alg.LayerGroup`; the operations run on the action on the `p^r` vectors
  (`GroupIso.MatrixGroup.Alg.LayerOps`, `app:matrix-operations`).
* `app_matrix_layer_quotient` (`app:matrix-layer`): for a quasisimple `Q ≤ GL(r, p)`, its centre
  `Z(Q) = C_Q(Q)` and a permutation representation of `Q` with kernel `Z(Q)`: the action on the
  `Z(Q)`-orbits of vectors (`W3Layer.quotAlg`, `GroupIso.MatrixGroup.Alg.LayerQuot`).

`app_matrix_layer` assembles them: each listed component is passed to the second step as a
matrix group of its own. Cited inputs: `Cited.kl90_compositionSeries` and `Cited.kl90_centralizer`
(both depend on the classification of finite simple groups; see `Cited/README.md`),
`Cited.sims71_normalClosure` and `Cited.sims71_transporter`.

**Note on the specification.** `LayerSpec.quotient` asks for an explicit permutation
representation of `Q` with kernel exactly `Z(Q)`, of polynomial (unary) degree. The paper only
says that the simple central quotients "are obtained by the same normal-subgroup operations"
(`app:matrix-layer`), that is, in the quotient-group model of Kantor–Luks. The action of `Q` on
the orbits of `Z(Q)` on the `p^r` vectors has degree at most `p^r` and kernel `Z(Q)`: the kernel is
normal and contains `Z(Q)`, and if it were all of `Q`, every element of `Q` would move each vector
by an element of `Z(Q)`, so `Q` would be commutative.
-/

namespace GroupIso.MatrixGroup

open Turing.MultiTapeTM

/-- The output of `app_matrix_layer_quotient`: generators of `Z(Q)`, and a permutation
representation of `Q` (degree and images of the generators) with kernel `Z(Q)`. -/
abbrev ZQOut : Type := List FMat × ℕ × List (List ℕ)

/-- The encoding of `ZQOut`. -/
noncomputable abbrev encZQOut : ZQOut ↪ List Bool :=
  encPair (encList QTMTInst.encFMat) (encPair encUnary (encList (encList encUnary)))

/-- **`app:matrix-layer`, the components** (`app:matrix-layer`). Given generators of
`A ≤ GL(r, p)`, generators in `A` of its components (its subnormal quasisimple subgroups), each
listed once, are computable in time `p^{O(r)}·poly(insize)`.

Proof: the algorithm `W3Layer.compAlg` (`W3Layer.compAlg_polyTime`, `W3Layer.compAlg_spec`) with
a composition series (`Cited.kl90_compositionSeries`), centralisers of normal subgroups
(`Cited.kl90_centralizer`; both depend on the classification of finite simple groups) and normal
closures (`Cited.sims71_normalClosure`). The components are the nontrivial derived subgroups of
the centralisers `C_{P_i}(P_{i+1})` of consecutive terms of the series (`app:matrix-layer`). -/
theorem app_matrix_layer_components : ∃ alg : MatGrpInst → List (List FMat),
    ComputableInPolyTime alg MatGrpInst.enc (encList (encList QTMTInst.encFMat)) ∧
      ∀ I : MatGrpInst, I.Valid →
        (∀ c ∈ alg I, LiftsOK I.p I.d I.H c ∧
          ((matGroup I.p I.d c).subgroupOf I.H).IsSubnormal ∧ IsQuasisimple (matGroup I.p I.d c)) ∧
        (∀ Q : Subgroup (GLin (ZMod I.p) (Vec I.p I.d)), Q ≤ I.H → (Q.subgroupOf I.H).IsSubnormal →
          IsQuasisimple Q → ∃ c ∈ alg I, matGroup I.p I.d c = Q) ∧
        (alg I).Pairwise fun c c' => matGroup I.p I.d c ≠ matGroup I.p I.d c' := by
  obtain ⟨cs, hcsP, hcs⟩ := Cited.kl90_compositionSeries
  obtain ⟨cen, hcenP, hcen⟩ := Cited.kl90_centralizer
  obtain ⟨nc, hncP, hnc⟩ := Cited.sims71_normalClosure
  exact ⟨W3Layer.compAlg cs cen nc, W3Layer.compAlg_polyTime hcsP hcenP hncP,
    fun I hI => W3Layer.compAlg_spec hcs hcen hnc I hI⟩

/-- **`app:matrix-layer`, centre and simple central quotient** (`app:matrix-layer`). Given
generators of a quasisimple `Q ≤ GL(r, p)`, generators of `Z(Q)` and a permutation
representation of `Q` with kernel `Z(Q)` (its degree and the images of the generators) are
computable in time `p^{O(r)}·poly(insize)`.

Proof: the algorithm `W3Layer.quotAlg` (`W3Layer.quotAlg_polyTime`, `W3Layer.quotAlg_spec`). The
centre is `C_Q(Q)`, the centraliser of a normal subgroup (`Cited.kl90_centralizer`, as in "the
same normal-subgroup operations", `app:matrix-layer`). The permutation representation, which the
paper leaves in the quotient-group model, is the action on the orbits of `Z(Q)` on the `p^r`
vectors, each orbit represented by its least point (`Cited.sims71_transporter`); its kernel is
`Z(Q)` (see the module docstring). -/
theorem app_matrix_layer_quotient : ∃ alg : MatGrpInst → ZQOut,
    ComputableInPolyTime alg MatGrpInst.enc encZQOut ∧
      ∀ I : MatGrpInst, I.Valid → IsQuasisimple I.H →
        LiftsOK I.p I.d I.H (alg I).1 ∧
        matGroup I.p I.d (alg I).1 = (Subgroup.center I.H).map I.H.subtype ∧
        ∃ φ : I.H →* Equiv.Perm (Fin (alg I).2.1), φ.ker = Subgroup.center I.H ∧
          ∀ j (hj : j < I.gens.length) (g : I.H),
            ((g : GLin (ZMod I.p) (Vec I.p I.d)) : Vec I.p I.d →ₗ[ZMod I.p] Vec I.p I.d) =
              matLin I.p I.d I.gens[j] → PermRep (alg I).2.1 ((alg I).2.2.getD j []) (φ g) := by
  obtain ⟨cen, hcenP, hcen⟩ := Cited.kl90_centralizer
  obtain ⟨tr, htrP, htr⟩ := Cited.sims71_transporter
  exact ⟨W3Layer.quotAlg cen tr, W3Layer.quotAlg_polyTime hcenP htrP,
    fun I hI hq => W3Layer.quotAlg_spec hcen htr I hI hq⟩

theorem liftsOK_mono {p d : ℕ} {H H' : Subgroup (GLin (ZMod p) (Vec p d))} {gs : List FMat}
    (h : LiftsOK p d H gs) (hHH' : H ≤ H') : LiftsOK p d H' gs := fun M hM =>
  ⟨(h M hM).1, by obtain ⟨g, hg, e⟩ := (h M hM).2; exact ⟨g, hHH' hg, e⟩⟩

/-- The instance of a listed component. -/
def subInst (I : MatGrpInst) (c : List FMat) : MatGrpInst := ⟨I.p, I.d, c, I.budget⟩

theorem subInst_polyTime : ComputableInPolyTime (fun x : MatGrpInst × List FMat => subInst x.1 x.2)
    (encPair MatGrpInst.enc (encList QTMTInst.encFMat)) MatGrpInst.enc := by
  have hsymm : ComputableInPolyTime MatGrpInst.equivTuple.symm MatGrpInst.encTuple
      MatGrpInst.enc :=
    ComputableInPolyTime.of_eq fun t => by
      rw [show MatGrpInst.enc (MatGrpInst.equivTuple.symm t) =
        MatGrpInst.encTuple (MatGrpInst.equivTuple (MatGrpInst.equivTuple.symm t)) from rfl,
        Equiv.apply_symm_apply]
  have htup : ComputableInPolyTime MatGrpInst.equivTuple MatGrpInst.enc MatGrpInst.encTuple :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h1 : ComputableInPolyTime (fun x : MatGrpInst × List FMat => MatGrpInst.equivTuple x.1)
      (encPair MatGrpInst.enc (encList QTMTInst.encFMat)) MatGrpInst.encTuple :=
    htup.comp (ComputableInPolyTime.fst _ _)
  have h2 : ComputableInPolyTime (fun x : MatGrpInst × List FMat =>
      ((MatGrpInst.equivTuple x.1).1, (MatGrpInst.equivTuple x.1).2.1, x.2,
        (MatGrpInst.equivTuple x.1).2.2.2))
      (encPair MatGrpInst.enc (encList QTMTInst.encFMat)) MatGrpInst.encTuple := by
    have hp := (ComputableInPolyTime.fst _ _).comp h1
    have hd := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp h1)
    have hb := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp h1))
    exact hp.prod (hd.prod ((ComputableInPolyTime.snd _ _).prod hb))
  exact hsymm.comp h2

/-- **`app:matrix-layer`**. Given generators of `A ≤ GL(r, p)`, its
quasisimple components, their centres and their simple central quotients can be constructed in
time `p^{O(r)}·poly(insize)`. Proved from `app_matrix_layer_components` and
`app_matrix_layer_quotient`. -/
theorem app_matrix_layer : ∃ alg : MatGrpInst → LayerOut,
    ComputableInPolyTime alg MatGrpInst.enc encLayerOut ∧
      ∀ I : MatGrpInst, I.Valid → LayerSpec I.H (alg I) := by
  obtain ⟨comps, hcP, hcS⟩ := app_matrix_layer_components
  obtain ⟨zq, hzP, hzS⟩ := app_matrix_layer_quotient
  refine ⟨fun I => (comps I).map fun c => (c, zq (subInst I c)), ?_, fun I hI => ?_⟩
  · have hf : ComputableInPolyTime (fun x : MatGrpInst × List FMat => (x.2, zq (subInst x.1 x.2)))
        (encPair MatGrpInst.enc (encList QTMTInst.encFMat))
        (encPair (encList QTMTInst.encFMat) encZQOut) :=
      (ComputableInPolyTime.snd _ _).prod (hzP.comp subInst_polyTime)
    exact ComputableInPolyTime.mapWith (encA := encList QTMTInst.encFMat)
      (encB := encPair (encList QTMTInst.encFMat) encZQOut)
      (f := fun x : MatGrpInst × List FMat => (x.2, zq (subInst x.1 x.2)))
      (par := fun I => I) (list := comps) hf ComputableInPolyTime.id' hcP
  · obtain ⟨hcomp, hcompl, hnodup⟩ := hcS I hI
    have hsub : ∀ c ∈ comps I, (subInst I c).Valid ∧ IsQuasisimple (subInst I c).H := by
      intro c hc
      obtain ⟨hl, -, hq⟩ := hcomp c hc
      exact ⟨⟨hI.prime, fun M hM => (hl M hM).1, hI.budget⟩, hq⟩
    refine ⟨fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun Q hQ hQs hQq => ?_,
      ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      obtain ⟨hl, -, -⟩ := hcomp c hc
      obtain ⟨hv, hq⟩ := hsub c hc
      exact ⟨hl, liftsOK_mono (hzS _ hv hq).1 (Alg.matGroup_le_of_liftsOK hl)⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      exact (hcomp c hc).2
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      obtain ⟨hv, hq⟩ := hsub c hc
      exact (hzS _ hv hq).2.1
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
      obtain ⟨hv, hq⟩ := hsub c hc
      exact (hzS _ hv hq).2.2
    · obtain ⟨c, hc, hcQ⟩ := hcompl Q hQ hQs hQq
      exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, hcQ⟩
    · exact List.Pairwise.map _ (fun _ _ h => h) hnodup

end GroupIso.MatrixGroup
