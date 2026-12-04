import GroupIso.ThreeTensor.Alg2.DataPolyTime
import GroupIso.GroupIsoSec.AddKer.Spec

/-!
# The case `d = 0` of `thm:deg3`: "If `d = 0`, the linear action is trivial and `h ↦ c_h` is an additive
homomorphism. Compute its image, lifts, and kernel as in Section `struct:permutation-operations`;
membership of `y - x` in that image gives the complete answer in polynomial time."

When every argument space has dimension `0`, every factor matrix is the `0 × 0` identity, so
`L_h = 1` (`L_eq_one`) and a translation lift `ĉ` is a homomorphism `H → N` modulo `P`. Coordinates
of `F_p^D / P` are given by a basis `u_1, …, u_t` of the vectors orthogonal to `P`
(`annL`): `Π(v) = (u_i ⬝ v)_i` has kernel exactly `P`. Then
`η = Π ∘ ĉ : H → F_p^t` is an additive homomorphism, determined by its values `Π(c_s)` on the
generators, and

  `Trans_H(x + P, y + P) = {h ∈ H : η(h) = Π(y - x)}`.

`struct:additive-kernel` (`additive_kernel_alg`) gives a basis `b_i` of
`η(H)`, lifts `h_i` and generators of `ker η`. If `Π(y - x) = Σ_i c_i b_i` (span membership and
solving over `F_p`), the witness is `w = Π_i h_i^{c_i}` and the stabilizer is `ker η`; otherwise
the transporter is empty.

* `dimZeroAlg`, `dimZeroAlg_spec`, `dimZeroAlg_polyTime`; `deg3_dim_zero_alg`: the statement of
  `GroupIso.ThreeTensor.Alg.deg3_dim_zero`.
-/

namespace GroupIso.ThreeTensor.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2 Matrix
open GroupIso.GroupIsoSec (AddKerInst)
open GroupIso.GroupIsoSec.AddKer (wordN coefK permRep_wordN coefK_spec)

/-! ### Definitions -/

/-- The coordinates `(u ⬝ v)_{u ∈ U}` of `v ∈ F_p^D`. -/
def projP (p D : ℕ) (U : List FVec) (v : FVec) : FVec := U.map fun u => [md p (dotP p D u v)]

/-- The basis of the vectors orthogonal to `P`, in `F_p^D` with `D` read from `x`. -/
def annP (I : QTMTInst) : List FVec := annL I.field.p I.x.length I.P

/-- The instance of `struct:additive-kernel` for `η = Π ∘ ĉ`. -/
def dzInst (I : QTMTInst) : AddKerInst :=
  ⟨I.m, I.gens, I.field.p, (annP I).length,
    (List.range I.gens.length).map fun j => projP I.field.p I.x.length (annP I) (I.c.getD j [])⟩

/-- The target `Π(y - x)`. -/
def dzTarget (I : QTMTInst) : FVec :=
  projP I.field.p I.x.length (annP I)
    (vecAddP I.field.p I.x.length I.y (vecNegP I.field.p I.x.length I.x))

/-- **The algorithm for `d = 0`**, given an algorithm `ak` for `struct:additive-kernel`. -/
def dimZeroAlg (ak : AddKerInst → AddKerInst.Out) (I : QTMTInst) : TransOut :=
  if FpLA.memSpan I.field.p (annP I).length (ak (dzInst I)).1 (dzTarget I) then
    some (wordN I.m (ak (dzInst I)).2.1
      (coefK I.field.p (annP I).length (ak (dzInst I)).1 (dzTarget I)), (ak (dzInst I)).2.2)
  else none

/-- The coordinates `Π(v) = (u_i ⬝ v)_i` modulo `P`. -/
def piU (I : QTMTInst) (v : Fin I.D → ZMod I.field.p) : Fin (annP I).length → ZMod I.field.p :=
  fun i => decVec (decFp I.field.p) I.D ((annP I)[i]) ⬝ᵥ v

theorem piU_add (I : QTMTInst) (v v' : Fin I.D → ZMod I.field.p) :
    piU I (v + v') = piU I v + piU I v' := by
  funext i; simp [piU, dotProduct_add]

theorem piU_sub (I : QTMTInst) (v v' : Fin I.D → ZMod I.field.p) :
    piU I (v - v') = piU I v - piU I v' := by
  funext i; simp [piU, dotProduct_sub]

theorem piU_neg (I : QTMTInst) (v : Fin I.D → ZMod I.field.p) : piU I (-v) = -piU I v := by
  funext i; simp [piU, dotProduct_neg]

/-! ### Correctness -/

section Spec

variable {I : QTMTInst} (hI : I.ValidFp 3) (hd : I.dims.sum = 0)

include hd in
theorem d_eq_zero_of_sum (i : ℕ) : I.d i = 0 := by
  unfold QTMTInst.d
  by_cases hi : i < I.dims.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.sum_eq_zero_iff.1 hd _ (List.getElem_mem hi)
  · exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)

include hI hd in
/-- With every argument space of dimension `0`, the linear action is trivial. -/
theorem L_eq_one (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (h : I.H) : I.L ρ h = 1 := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  have e : (fun i => ρ i h) = fun i => (1 : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) :=
    funext fun i => matrix_subsingleton' (d_eq_zero_of_sum hd i) _ _
  show shapeMat I.field.p I.d (fun i => ρ i h) I.shape = 1
  rw [e]
  exact shapeMat_one _

include hI in
/-- `Π` has kernel exactly `P`. -/
theorem mem_Psp_iff_piU (v : Fin I.D → ZMod I.field.p) :
    v ∈ I.Psp (decFp I.field.p) ↔ piU I v = 0 := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  have h := mem_spanVecs_iff_annL (p := I.field.p) I.D I.P v
  have hA : annP I = annL I.field.p I.D I.P := by
    rw [annP, aparOf_D hI]
  show v ∈ spanVecs (decFp I.field.p) I.D I.P ↔ _
  rw [h, ← hA]
  constructor
  · intro hz
    funext i
    exact hz _ (List.getElem_mem i.2)
  · intro hz z hzm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzm
    exact congrFun hz ⟨i, hi⟩

include hI in
theorem decVec_projP (v : FVec) :
    decVec (decFp I.field.p) (annP I).length (projP I.field.p I.x.length (annP I) v) =
      piU I (decVec (decFp I.field.p) I.D v) := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  funext i
  simp only [decVec, projP, piU]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, decFp_singleton, cast_md,
    aparOf_D hI, cast_dotP]
  rfl

include hI in
theorem decVec_dzTarget :
    decVec (decFp I.field.p) (annP I).length (dzTarget I) =
      piU I (decVec (decFp I.field.p) I.D I.y - decVec (decFp I.field.p) I.D I.x) := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  rw [dzTarget, decVec_projP hI, aparOf_D hI, decVec_vecAddP, decVec_vecNegP, sub_eq_add_neg]

/-- The additive homomorphism `η = Π ∘ ĉ`. -/
noncomputable def etaZ (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (ch : I.H → Fin I.D → ZMod I.field.p) (hch : I.CocycleOK (decFp I.field.p) ρ ch) :
    I.H →* Multiplicative (Fin (annP I).length → ZMod I.field.p) where
  toFun h := Multiplicative.ofAdd (piU I (ch h))
  map_one' := by
    rw [← ofAdd_zero]
    congr 1
    exact (mem_Psp_iff_piU hI _).1 (ch_one_mem hI hch)
  map_mul' g h := by
    rw [← ofAdd_add, ← piU_add]
    congr 1
    have hc := hch.2.1 g h
    rw [L_eq_one hI hd, one_mulVec] at hc
    have := (mem_Psp_iff_piU hI _).1 hc
    rw [piU_sub] at this
    exact sub_eq_zero.1 this

theorem etaZ_apply (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (ch : I.H → Fin I.D → ZMod I.field.p) (hch : I.CocycleOK (decFp I.field.p) ρ ch) (h : I.H) :
    (etaZ hI hd ρ ch hch h).toAdd = piU I (ch h) := rfl

include hI hd in
/-- The instance of `struct:additive-kernel` is valid, with `η = Π ∘ ĉ`. -/
theorem dzInst_valid {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    {ch : I.H → Fin I.D → ZMod I.field.p} (hch : I.CocycleOK (decFp I.field.p) ρ ch) :
    (dzInst I).Valid ∧ (dzInst I).EtaOK (etaZ hI hd ρ ch hch) := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  have hEta : (dzInst I).EtaOK (etaZ hI hd ρ ch hch) := by
    intro j hj σ hσ
    replace hj : j < I.gens.length := hj
    show etaZ hI hd ρ ch hch ⟨σ, _⟩ = (((List.range I.gens.length).map fun j =>
        projP I.field.p I.x.length (annP I) (I.c.getD j [])).map fun v =>
          Multiplicative.ofAdd (decVec (decFp I.field.p) (annP I).length v)).getD j 1
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_map,
      List.getElem_range, decVec_projP hI]
    apply Multiplicative.toAdd.injective
    rw [etaZ_apply, toAdd_ofAdd]
    have h3 := hch.2.2 j hj σ hσ
    have := (mem_Psp_iff_piU hI _).1 h3
    rw [piU_sub] at this
    exact sub_eq_zero.1 this
  refine ⟨⟨hI.1, hI.2.2.perms, by simp [dzInst], fun v hv => ?_, _, hEta⟩, hEta⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
  refine ⟨by simp only [projP, List.length_map]; rfl, fun e he => ?_⟩
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩

end Spec

/-- **Correctness of the algorithm for `d = 0`** (`thm:deg3`). -/
theorem dimZeroAlg_spec {ak : AddKerInst → AddKerInst.Out}
    (hak : ∀ A : AddKerInst, A.Valid → A.Spec (ak A)) (I : QTMTInst) (hI : I.ValidFp 3)
    (hd : I.dims.sum = 0) : I.SpecFp (dimZeroAlg ak I) := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  intro ρ hρ ch hch
  obtain ⟨hval, hEta⟩ := dzInst_valid hI hd hch
  set η := etaZ hI hd ρ ch hch with hηdef
  obtain ⟨-, hspan, hlift, hkern⟩ := hak _ hval η hEta
  obtain ⟨hsH, hsrep, hsval⟩ : ∃ hs' : List I.H,
      List.Forall₂ (fun l (h : I.H) => PermRep I.m l h.1) (ak (dzInst I)).2.1 hs' ∧
      List.Forall₂ (fun w (h : I.H) => decVec (decFp I.field.p) (annP I).length w = (η h).toAdd)
        (ak (dzInst I)).1 hs' := hlift
  obtain ⟨ks', hks, hker⟩ : ∃ ks' : List (Equiv.Perm (Fin I.m)),
      List.Forall₂ (PermRep I.m) (ak (dzInst I)).2.2 ks' ∧
      ∀ g, g ∈ Subgroup.closure {x | x ∈ ks'} ↔ ∃ h : I.H, h.1 = g ∧ η h = 1 := hkern
  replace hspan : spanVecs (decFp I.field.p) (annP I).length (ak (dzInst I)).1 =
      Submodule.span (ZMod I.field.p) (Set.range fun h => (η h).toAdd) := hspan
  set τ := decVec (decFp I.field.p) (annP I).length (dzTarget I) with hτ
  -- the transporter is a fibre of `η`
  have htrans : ∀ h : I.H, h.1 ∈ I.Trans (decFp I.field.p) ρ ch ↔ (η h).toAdd = τ := by
    intro h
    rw [hτ, decVec_dzTarget hI, etaZ_apply, piU_sub]
    constructor
    · rintro ⟨h', hh', hm⟩
      have e : h' = h := Subtype.ext hh'
      subst e
      rw [L_eq_one hI hd, one_mulVec, mem_Psp_iff_piU hI, piU_sub, piU_add, sub_eq_zero] at hm
      rw [← hm]
      abel
    · intro he
      refine ⟨h, rfl, ?_⟩
      rw [L_eq_one hI hd, one_mulVec, mem_Psp_iff_piU hI, piU_sub, piU_add, he]
      abel
  have hlen1 := hsrep.length_eq
  have hlen2 := hsval.length_eq
  unfold dimZeroAlg
  split_ifs with hm
  · -- the witness `Π_i h_i^{c_i}`
    have hmem := (FpLA.memSpan_iff _ _ _).1 hm
    have hc := coefK_spec (annP I).length _ (dzTarget I) hmem
    set bs := (ak (dzInst I)).1
    set hs := (ak (dzInst I)).2.1
    set c := coefK I.field.p (annP I).length bs (dzTarget I)
    let wH : I.H := ((List.range hs.length).map fun i => hsH.getD i 1 ^ c.getD i 0).prod
    have hrepi : ∀ i < hs.length, PermRep I.m (hs.getD i []) (hsH.getD i 1).1 := by
      intro i hi
      have := (List.forall₂_iff_get.1 hsrep).2 i hi (hlen1 ▸ hi)
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen1 ▸ hi)]
      exact this
    have hrepw : PermRep I.m (wordN I.m hs c) wH.1 := by
      have h := permRep_wordN (n := I.m) (hs := hs) (f := fun i => (hsH.getD i 1).1) hrepi c
      have e : wH.1 = ((List.range hs.length).map fun i => (hsH.getD i 1).1 ^ c.getD i 0).prod := by
        simp only [wH, Subgroup.val_list_prod, List.map_map, Function.comp_def,
          Subgroup.coe_pow]
      rw [e]
      exact h
    have hvali : ∀ i < bs.length, (η (hsH.getD i 1)).toAdd =
        decVec (decFp I.field.p) (annP I).length (bs.getD i []) := by
      intro i hi
      have := (List.forall₂_iff_get.1 hsval).2 i hi (hlen2 ▸ hi)
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen2 ▸ hi)]
      exact this.symm
    have hηw : (η wH).toAdd = τ := by
      rw [hτ, ← hc]
      simp only [wH, map_list_prod, toAdd_list_sum, List.map_map]
      rw [GroupIso.GroupIsoSec.AddKer.sum_range_eq_sum_fin]
      simp only [Function.comp_def]
      rw [GroupIso.GroupIsoSec.AddKer.sum_fin_congr (hlen1.trans hlen2.symm)
        (fun i => (η (hsH.getD i 1 ^ c.getD i 0)).toAdd)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod I.field.p), hvali i i.2,
        List.getD_eq_getElem _ _ i.2]
      rfl
    refine ⟨wH.1, hrepw, wH.2, (htrans wH).2 hηw, ks', hks, fun g hg => ?_, fun h => ?_⟩
    · obtain ⟨h', hh', -⟩ := (hker g).1 (Subgroup.subset_closure hg)
      rw [← hh']
      exact h'.2
    · rw [hker h]
      constructor
      · rintro ⟨h', rfl, hη1⟩
        refine ⟨h'.2, (htrans (wH * h')).2 ?_⟩
        rw [map_mul, toAdd_mul, hη1, toAdd_one, add_zero, hηw]
      · rintro ⟨hH, hT⟩
        refine ⟨⟨h, hH⟩, rfl, ?_⟩
        have := (htrans (wH * ⟨h, hH⟩)).1 hT
        rw [map_mul, toAdd_mul, hηw, add_eq_left] at this
        exact Multiplicative.toAdd.injective (this.trans toAdd_one.symm)
  · -- the target is not in the image of `η`
    intro σ hσ hT
    apply hm
    rw [FpLA.memSpan_iff]
    have hτm : τ ∈ Submodule.span (ZMod I.field.p) (Set.range fun h => (η h).toAdd) :=
      Submodule.subset_span ⟨⟨σ, hσ⟩, (htrans ⟨σ, hσ⟩).1 hT⟩
    rw [← hspan] at hτm
    exact hτm

end GroupIso.ThreeTensor.Alg2

/-! ### Polynomial time -/

namespace GroupIso.ThreeTensor.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.GroupIsoSec (AddKerInst)
open GroupIso.GroupIsoSec.AddKer (wordN coefK)

/-- `annP` on the tuple form of instances. -/
def annT (t : QTMTInst.Tuple) : List FVec :=
  annL t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.2.2.2.1

/-- `dzInst` on the tuple form of instances. -/
def instT (t : QTMTInst.Tuple) : AddKerInst :=
  AddKerInst.equivTuple.symm (t.2.1, t.2.2.1, t.1.1, (annT t).length,
    (List.range t.2.2.1.length).map fun j =>
      projP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length (annT t) (t.2.2.2.2.2.2.2.2.1.getD j []))

/-- `dzTarget` on the tuple form of instances. -/
def tgtT (t : QTMTInst.Tuple) : FVec :=
  projP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length (annT t)
    (vecAddP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.2.2.2.2.2.2.2.1
      (vecNegP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length t.2.2.2.2.2.2.2.2.2.1))

/-- `dimZeroAlg` on the tuple form of instances. -/
def dimZeroT (ak : AddKerInst → AddKerInst.Out) (t : QTMTInst.Tuple) : TransOut :=
  if FpLA.memSpan t.1.1 (annT t).length (ak (instT t)).1 (tgtT t) then
    some (wordN t.2.1 (ak (instT t)).2.1
      (coefK t.1.1 (annT t).length (ak (instT t)).1 (tgtT t)), (ak (instT t)).2.2)
  else none

theorem dimZeroAlg_eq (ak : AddKerInst → AddKerInst.Out) (I : QTMTInst) :
    dimZeroAlg ak I = dimZeroT ak (QTMTInst.equivTuple I) := rfl

theorem projP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × FVec => projP x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) encFVec))) encFVec := by
  unfold projP
  polytime

theorem annT_polyTime : ComputableInPolyTime annT encQT (encList encFVec) := by
  unfold annT
  polytime

/-- The listed values of `η` on the generators, on tuples. -/
def etaT (t : QTMTInst.Tuple) : List FVec :=
  (List.range t.2.2.1.length).map fun j =>
    projP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length (annT t) (t.2.2.2.2.2.2.2.2.1.getD j [])

theorem etaT_polyTime : ComputableInPolyTime etaT encQT (encList encFVec) := by
  have hb : ComputableInPolyTime (fun x : QTMTInst.Tuple × ℕ =>
      projP x.1.1.1 x.1.2.2.2.2.2.2.2.2.2.1.length (annT x.1)
        (x.1.2.2.2.2.2.2.2.2.1.getD x.2 [])) (encPair encQT encUnary) encFVec := by
    have h1' := annT_polyTime.comp (fst encQT encUnary)
    have h2 := projP_polyTime
    polytime
  have hl : ComputableInPolyTime (fun t : QTMTInst.Tuple => List.range t.2.2.1.length) encQT
      (encList encUnary) := by polytime
  exact mapWithInput (f := fun (t : QTMTInst.Tuple) (j : ℕ) =>
    projP t.1.1 t.2.2.2.2.2.2.2.2.2.1.length (annT t) (t.2.2.2.2.2.2.2.2.1.getD j [])) hl hb

theorem instT_polyTime : ComputableInPolyTime instT encQT AddKerInst.enc := by
  have h3 : ComputableInPolyTime AddKerInst.equivTuple.symm
      (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
        (encPair encUnary (encList QTMTInst.encFVec))))) AddKerInst.enc :=
    of_eq fun t => by simp only [AddKerInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have h4 : ComputableInPolyTime (fun t : QTMTInst.Tuple => (t.2.1, t.2.2.1, t.1.1,
      (annT t).length, etaT t))
      encQT (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
        (encPair encUnary (encList QTMTInst.encFVec))))) := by
    have h1 := annT_polyTime
    have h2 := etaT_polyTime
    polytime
  exact h3.comp h4

theorem tgtT_polyTime : ComputableInPolyTime tgtT encQT encFVec := by
  have h1 := annT_polyTime
  have h2 := projP_polyTime
  unfold tgtT
  polytime

/-- **The algorithm for `d = 0` is polynomial-time.** -/
theorem dimZeroAlg_polyTime {ak : AddKerInst → AddKerInst.Out}
    (hakPT : ComputableInPolyTime ak AddKerInst.enc AddKerInst.encOut) :
    ComputableInPolyTime (dimZeroAlg ak) QTMTInst.enc QTMTInst.encOut := by
  have hT : ComputableInPolyTime (dimZeroT ak) encQT QTMTInst.encOut := by
    have h1 := annT_polyTime
    have h2 := instT_polyTime
    have h3 := tgtT_polyTime
    have h4 := hakPT.comp h2
    have h5 := FpLA.memSpan_polyTime
    unfold dimZeroT
    polytime
  have h := hT.comp qtup_polyTime
  convert h using 1
  funext I
  exact dimZeroAlg_eq ak I

/-- The algorithm of `struct:additive-kernel` (`GroupIso.GroupIsoSec.struct_additive_kernel`,
restated here from its proof to keep the import closure of `thm:deg3` small). -/
theorem additive_kernel_alg : ∃ alg : AddKerInst → AddKerInst.Out,
    ComputableInPolyTime alg AddKerInst.enc AddKerInst.encOut ∧
      ∀ I : AddKerInst, I.Valid → I.Spec (alg I) := by
  obtain ⟨nc, hncP, hnc⟩ := GroupIso.Cited.sims71_normalClosure
  exact ⟨GroupIso.GroupIsoSec.AddKer.addKerAlg nc,
    GroupIso.GroupIsoSec.AddKer.addKerAlg_polyTime hncP,
    fun I hI => GroupIso.GroupIsoSec.AddKer.addKerAlg_spec hnc I hI⟩

/-- **The case `d = 0` of `thm:deg3`**: the statement of
`GroupIso.ThreeTensor.Alg.deg3_dim_zero`, from `struct:additive-kernel`. -/
theorem deg3_dim_zero_alg : Alg.SolvesDeg3 fun I => I.dims.sum = 0 := by
  obtain ⟨ak, hakPT, hak⟩ := additive_kernel_alg
  exact ⟨dimZeroAlg ak, dimZeroAlg_polyTime hakPT, fun I hI hd => dimZeroAlg_spec hak I hI hd⟩

end GroupIso.ThreeTensor.Alg2
