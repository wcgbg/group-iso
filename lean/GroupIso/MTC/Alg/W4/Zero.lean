import GroupIso.MTC.Alg.W4.Red
import GroupIso.MTC.Alg.Deg1PolyTime
import GroupIso.GroupIsoSec.AddKer.Spec

/-!
# The case `d = 0` of `thm:deg1`: "If `d = 0`, then every `L_h` is the identity on `Q`, so `h ↦ c_h` is a
homomorphism `H → (Q, +)`. The image and kernel of this homomorphism are computed over `F_p`
by `struct:additive-kernel`, and `y - x` is tested against the image by Gaussian elimination."

With `π : N → Q = F_q^e` the coordinates modulo `P` (`piQ`) and `flat : F_q^e ≅ F_p^{e f}` the
`F_p`-coordinates, `η = flat ∘ π ∘ ĉ : H → F_p^{e f}` is an additive homomorphism determined by
its values on the generators, and `Trans_H(x + P, y + P) = {h ∈ H : η(h) = flat(π(y - x))}`.
`struct:additive-kernel` gives a basis `b_i` of `η(H)`, lifts `h_i` and generators of `ker η`; if
`flat(π(y - x)) = Σ_i c_i b_i`, the witness is `Π_i h_i^{c_i}` and the stabilizer is `ker η`,
otherwise the transporter is empty.

* `zAlg`, `zAlg_spec`, `zAlg_polyTime`.
-/

namespace GroupIso.W4MTC

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MTC GroupIso.MTC.Alg GroupIso.FqLA Matrix
open GroupIso.GroupIsoSec (AddKerInst)
open GroupIso.GroupIsoSec.AddKer (wordN coefK permRep_wordN coefK_spec)

/-! ### Definitions -/

/-- `y - z` over `F_q`, in `F_q^D`. -/
def subL (F : FieldPres) (D : ℕ) (y z : FVec) : FVec :=
  (List.range D).map fun i => addE (y.getD i []) (scaleE (F.p - 1) (z.getD i []))

/-- The dimension of `Z`, computed. -/
def DzL (x : QTMTInst) : ℕ := dimL x.dims (shapeT x.shape)

/-- The basis of `N` modulo `P`, computed. -/
def cpZ (x : QTMTInst) : List FVec := cplL x.field (DzL x) x.N x.P

/-- The coordinates modulo `P`, computed. -/
def qZ (x : QTMTInst) (v : FVec) : FVec :=
  lamQ x.field (DzL x) (cpZ x) (spanBasis x.field (DzL x) x.P) v

/-- The instance of `struct:additive-kernel` for `η = flat ∘ π ∘ ĉ`. -/
def zInst (x : QTMTInst) : AddKerInst :=
  ⟨x.m, x.gens, x.field.p, (cpZ x).length * x.field.deg,
    (List.range x.gens.length).map fun j => expandVec x.field (cpZ x).length (qZ x (x.c.getD j []))⟩

/-- The target `flat(π(y - x))`. -/
def zTgt (x : QTMTInst) : FVec :=
  expandVec x.field (cpZ x).length (qZ x (subL x.field (DzL x) x.y x.x))

/-- **The algorithm for `d = 0`**, given an algorithm `ak` for `struct:additive-kernel`. -/
def zAlg (ak : AddKerInst → AddKerInst.Out) (x : QTMTInst) : TransOut :=
  if FpLA.memSpan x.field.p ((cpZ x).length * x.field.deg) (ak (zInst x)).1 (zTgt x) then
    some (wordN x.m (ak (zInst x)).2.1
      (coefK x.field.p ((cpZ x).length * x.field.deg) (ak (zInst x)).1 (zTgt x)), (ak (zInst x)).2.2)
  else none

/-! ### Correctness -/

theorem decVec_subL {F : FieldPres} (hF : F.Valid) (D : ℕ) (y z : FVec) :
    decVec F.dec D (subL F D y z) = decVec F.dec D y - decVec F.dec D z := by
  funext i
  simp only [decVec, subL, getD_map_range _ _ _ i.2, dec_addE, dec_scaleE, Pi.sub_apply]
  have hp : ((F.p - 1 : ℕ) : F.K) = -1 := by
    rw [Nat.cast_sub hF.p_pos, natCast_p, zero_sub, Nat.cast_one]
  rw [hp, neg_one_mul, sub_eq_add_neg]

theorem wellFormed_expandVec {F : FieldPres} (hF : F.Valid) (n : ℕ) (v : FVec) :
    WellFormedVec F.p 1 (n * F.deg) (expandVec F n v) := by
  refine ⟨by simp [expandVec], fun e he => ?_⟩
  obtain ⟨s, -, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  by_cases hk : s % F.deg < (red F (v.getD (s / F.deg) [])).length
  · rw [List.getD_eq_getElem _ _ hk]
    exact lt_of_mem_red hF (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
    exact hF.p_pos

section Spec

variable {x : QTMTInst} (hF : x.field.Valid) (V : x.ValidOver x.field.dec 1)
  (hd : x.dims.sum = 0)

include V in
theorem DzL_eq : DzL x = x.D := dimL_eqD V

include V in
theorem cpZ_eq : cpZ x = cpQ x := by rw [cpZ, DzL_eq V]

include V in
theorem qZ_eq (v : FVec) : qZ x v = lamQx x v := by rw [qZ, cpZ_eq V, DzL_eq V]; rfl

include hd in
theorem d_eq_zero (i : ℕ) : x.d i = 0 := by
  unfold QTMTInst.d
  by_cases hi : i < x.dims.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact List.sum_eq_zero_iff.1 hd _ (List.getElem_mem hi)
  · exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)

include hF hd in
/-- With every argument space of dimension `0`, the linear action is trivial. -/
theorem L_eq_one (ρ : (i : ℕ) → x.H →* Matrix (Fin (x.d i)) (Fin (x.d i)) x.field.K) (h : x.H) :
    x.L ρ h = 1 := by
  have e : x.L ρ h = x.L ρ 1 := by
    simp only [QTMTInst.L]
    congr 1
    funext i
    ext a b
    have h1 := a.2
    have h2 := d_eq_zero hd i
    omega
  rw [e, L_one hF]

variable {ρ : (i : ℕ) → x.H →* Matrix (Fin (x.d i)) (Fin (x.d i)) x.field.K}
  {ch : x.H → Fin x.D → x.field.K} (hch : x.CocycleOK x.field.dec ρ ch)

include hF hch in
theorem ch_one_mem : ch 1 ∈ x.Psp x.field.dec := by
  have h := hch.2.1 1 1
  rw [L_one hF, one_mulVec, mul_one, sub_add_cancel_left] at h
  exact neg_mem_iff.1 h

/-- The coordinates `Φ = flat ∘ π` of `N/P` over `F_p`. -/
noncomputable def phiZ (v : Fin x.D → x.field.K) : Fin (eQ x * x.field.deg) → ZMod x.field.p :=
  flat hF (eQ x) (piQ x v)

/-- The additive homomorphism `η = Φ ∘ ĉ`. -/
noncomputable def etaZ : x.H →* Multiplicative (Fin (eQ x * x.field.deg) → ZMod x.field.p) where
  toFun h := Multiplicative.ofAdd (phiZ hF (ch h))
  map_one' := by
    rw [← ofAdd_zero]
    congr 1
    have hPN := V.P_le_N
    have h0 := (piQ_eq_iff hF hPN (hch.1 1) (zero_mem _)).2 (by rw [sub_zero]; exact ch_one_mem hF hch)
    rw [phiZ, h0, show piQ x 0 = 0 from lam_zero (indepQ hF), map_zero]
  map_mul' g h := by
    rw [← ofAdd_add]
    congr 1
    have hPN := V.P_le_N
    have hc := hch.2.1 g h
    rw [L_eq_one hF hd, one_mulVec] at hc
    rw [phiZ, phiZ, phiZ, ← map_add, (piQ_eq_iff hF hPN (hch.1 _) (add_mem (hch.1 g) (hch.1 h))).2 hc,
      piQ_add hF hPN (hch.1 g) (hch.1 h)]

theorem etaZ_apply (h : x.H) : (etaZ hF V hd hch h).toAdd = phiZ hF (ch h) := rfl

/-- The instance of `struct:additive-kernel` in normal form. -/
def zInstNF (x : QTMTInst) : AddKerInst :=
  ⟨x.m, x.gens, x.field.p, eQ x * x.field.deg,
    (List.range x.gens.length).map fun j => expandVec x.field (eQ x) (lamQx x (x.c.getD j []))⟩

include V in
theorem zInst_eq : zInst x = zInstNF x := by
  unfold zInst zInstNF
  simp only [cpZ_eq V, qZ_eq V]

theorem zInst_valid :
    (zInstNF x).Valid ∧ (zInstNF x).EtaOK (etaZ hF V hd hch) := by
  have hPN := V.P_le_N
  have := Fact.mk hF.prime
  have hEta : (zInstNF x).EtaOK (etaZ hF V hd hch) := by
    intro j hj σ hσ
    replace hj : j < x.gens.length := hj
    show etaZ hF V hd hch ⟨σ, _⟩ = (((List.range x.gens.length).map fun j =>
        expandVec x.field (eQ x) (lamQx x (x.c.getD j []))).map fun v =>
          Multiplicative.ofAdd (decVec (decFp x.field.p) (eQ x * x.field.deg) v)).getD j 1
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_map,
      List.getElem_range, decVec_expandVec hF, (decVec_lamQx hF hPN (c_mem V hch hj)).1]
    apply Multiplicative.toAdd.injective
    rw [etaZ_apply, toAdd_ofAdd, phiZ,
      (piQ_eq_iff hF hPN (hch.1 _) (c_mem V hch hj)).2 (hch.2.2 j hj σ hσ)]
  refine ⟨⟨hF.prime, V.perms, by simp [zInstNF], fun v hv => ?_, _, hEta⟩, hEta⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
  exact wellFormed_expandVec hF _ _

end Spec

/-- **Correctness of the algorithm for `d = 0`** (`thm:deg1`). -/
theorem zAlg_spec {ak : AddKerInst → AddKerInst.Out}
    (hak : ∀ A : AddKerInst, A.Valid → A.Spec (ak A)) (x : QTMTInst) (hx : x.ValidFq 1)
    (hd : x.dims.sum = 0) : x.SpecFq (zAlg ak x) := by
  obtain ⟨hF, V⟩ := hx
  have : Fact x.field.p.Prime := ⟨hF.prime⟩
  have hPN := V.P_le_N
  intro ρ hρ ch hch
  obtain ⟨hval, hEta⟩ := zInst_valid hF V hd hch
  set η := etaZ hF V hd hch with hηdef
  set T := expandVec x.field (eQ x) (lamQx x (subL x.field x.D x.y x.x)) with hT
  have hzI := zInst_eq V (x := x)
  have hzT : zTgt x = T := by rw [zTgt, cpZ_eq V, qZ_eq V, DzL_eq V]
  have hzA : zAlg ak x = if FpLA.memSpan x.field.p (eQ x * x.field.deg) (ak (zInstNF x)).1 T then
      some (wordN x.m (ak (zInstNF x)).2.1 (coefK x.field.p (eQ x * x.field.deg) (ak (zInstNF x)).1 T),
        (ak (zInstNF x)).2.2) else none := by
    rw [zAlg, hzI, hzT, cpZ_eq V]
  rw [hzA]
  obtain ⟨-, hspan, hlift, hkern⟩ := hak _ hval η hEta
  obtain ⟨hsH, hsrep, hsval⟩ : ∃ hs' : List x.H,
      List.Forall₂ (fun l (h : x.H) => PermRep x.m l h.1) (ak (zInstNF x)).2.1 hs' ∧
      List.Forall₂ (fun w (h : x.H) => decVec (decFp x.field.p) (eQ x * x.field.deg) w = (η h).toAdd)
        (ak (zInstNF x)).1 hs' := hlift
  obtain ⟨ks', hks, hker⟩ : ∃ ks' : List (Equiv.Perm (Fin x.m)),
      List.Forall₂ (PermRep x.m) (ak (zInstNF x)).2.2 ks' ∧
      ∀ g, g ∈ Subgroup.closure {x | x ∈ ks'} ↔ ∃ h : x.H, h.1 = g ∧ η h = 1 := hkern
  replace hspan : spanVecs (decFp x.field.p) (eQ x * x.field.deg) (ak (zInstNF x)).1 =
      Submodule.span (ZMod x.field.p) (Set.range fun h => (η h).toAdd) := hspan
  set τ := decVec (decFp x.field.p) (eQ x * x.field.deg) T with hτ
  have hyx : decVec x.field.dec x.D (subL x.field x.D x.y x.x) ∈ x.Nsp x.field.dec := by
    rw [decVec_subL hF]; exact sub_mem V.y_mem V.x_mem
  have hτ' : τ = phiZ hF (decVec x.field.dec x.D x.y - decVec x.field.dec x.D x.x) := by
    rw [hτ, hT, decVec_expandVec hF, (decVec_lamQx hF hPN hyx).1, decVec_subL hF]
    rfl
  -- the transporter is a fibre of `η`
  have htrans : ∀ h : x.H, h.1 ∈ x.Trans x.field.dec ρ ch ↔ (η h).toAdd = τ := by
    intro h
    rw [hτ', etaZ_apply, phiZ, phiZ, (flat hF (eQ x)).injective.eq_iff,
      piQ_eq_iff hF hPN (hch.1 h) (sub_mem V.y_mem V.x_mem)]
    constructor
    · rintro ⟨h', hh', hm⟩
      have e' : h' = h := Subtype.ext hh'
      subst e'
      rw [L_eq_one hF hd, one_mulVec] at hm
      have e2 : ch h' - (decVec x.field.dec x.D x.y - decVec x.field.dec x.D x.x) =
          decVec x.field.dec x.D x.x + ch h' - decVec x.field.dec x.D x.y := by abel
      rwa [e2]
    · intro hm
      refine ⟨h, rfl, ?_⟩
      rw [L_eq_one hF hd, one_mulVec]
      have e2 : ch h - (decVec x.field.dec x.D x.y - decVec x.field.dec x.D x.x) =
          decVec x.field.dec x.D x.x + ch h - decVec x.field.dec x.D x.y := by abel
      rwa [← e2]
  have hlen1 := hsrep.length_eq
  have hlen2 := hsval.length_eq
  split_ifs with hm
  · -- the witness `Π_i h_i^{c_i}`
    have hmem := (FpLA.memSpan_iff _ _ _).1 hm
    have hc := coefK_spec (eQ x * x.field.deg) _ T hmem
    set bs := (ak (zInstNF x)).1
    set hs := (ak (zInstNF x)).2.1
    set c := coefK x.field.p (eQ x * x.field.deg) bs T
    let wH : x.H := ((List.range hs.length).map fun i => hsH.getD i 1 ^ c.getD i 0).prod
    have hrepi : ∀ i < hs.length, PermRep x.m (hs.getD i []) (hsH.getD i 1).1 := by
      intro i hi
      have := (List.forall₂_iff_get.1 hsrep).2 i hi (hlen1 ▸ hi)
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen1 ▸ hi)]
      exact this
    have hrepw : PermRep x.m (wordN x.m hs c) wH.1 := by
      have h := permRep_wordN (n := x.m) (hs := hs) (f := fun i => (hsH.getD i 1).1) hrepi c
      have e' : wH.1 = ((List.range hs.length).map fun i => (hsH.getD i 1).1 ^ c.getD i 0).prod := by
        simp only [wH, Subgroup.val_list_prod, List.map_map, Function.comp_def,
          Subgroup.coe_pow]
      rw [e']
      exact h
    have hvali : ∀ i < bs.length, (η (hsH.getD i 1)).toAdd =
        decVec (decFp x.field.p) (eQ x * x.field.deg) (bs.getD i []) := by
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
      rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod x.field.p), hvali i i.2,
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
      · rintro ⟨hH, hT'⟩
        refine ⟨⟨h, hH⟩, rfl, ?_⟩
        have := (htrans (wH * ⟨h, hH⟩)).1 hT'
        rw [map_mul, toAdd_mul, hηw, add_eq_left] at this
        exact Multiplicative.toAdd.injective (this.trans toAdd_one.symm)
  · -- the target is not in the image of `η`
    intro σ hσ hT'
    apply hm
    rw [FpLA.memSpan_iff]
    have hτm : τ ∈ Submodule.span (ZMod x.field.p) (Set.range fun h => (η h).toAdd) :=
      Submodule.subset_span ⟨⟨σ, hσ⟩, (htrans ⟨σ, hσ⟩).1 hT'⟩
    rw [← hspan] at hτm
    exact hτm

/-! ### Polynomial time -/

/-- The dimension of `Z`, on tuples. -/
def tD (t : QTMTInst.Tuple) : ℕ := dimL t.2.2.2.1 t.2.2.2.2.2.1

/-- The basis of `N` modulo `P`, on tuples. -/
def tcp (t : QTMTInst.Tuple) : List FVec :=
  cplL ⟨t.1.1, t.1.2⟩ (tD t) t.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.1

/-- The basis of `P`, on tuples. -/
def tbP (t : QTMTInst.Tuple) : List FVec := spanBasis ⟨t.1.1, t.1.2⟩ (tD t) t.2.2.2.2.2.2.1

/-- `e f`, on tuples. -/
def tmB (t : QTMTInst.Tuple) : ℕ := (tcp t).length * (t.1.2.length - 1)

/-- The listed values of `η`, on tuples. -/
def tEta (t : QTMTInst.Tuple) : List FVec :=
  (List.range t.2.2.1.length).map fun j => expandVec ⟨t.1.1, t.1.2⟩ (tcp t).length
    (lamQ ⟨t.1.1, t.1.2⟩ (tD t) (tcp t) (tbP t) (t.2.2.2.2.2.2.2.2.1.getD j []))

/-- The instance of `struct:additive-kernel`, on tuples. -/
def tInst (t : QTMTInst.Tuple) : AddKerInst :=
  AddKerInst.equivTuple.symm (t.2.1, t.2.2.1, t.1.1, tmB t, tEta t)

/-- `y - x`, on tuples. -/
def tSub (t : QTMTInst.Tuple) : FVec :=
  subL ⟨t.1.1, t.1.2⟩ (tD t) t.2.2.2.2.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2.2.2.1

/-- The target, on tuples. -/
def tTgt (t : QTMTInst.Tuple) : FVec :=
  expandVec ⟨t.1.1, t.1.2⟩ (tcp t).length (lamQ ⟨t.1.1, t.1.2⟩ (tD t) (tcp t) (tbP t) (tSub t))

/-- `zAlg` on tuples. -/
def zAlgT (ak : AddKerInst → AddKerInst.Out) (t : QTMTInst.Tuple) : TransOut :=
  if FpLA.memSpan t.1.1 (tmB t) (ak (tInst t)).1 (tTgt t) then
    some (wordN t.2.1 (ak (tInst t)).2.1 (coefK t.1.1 (tmB t) (ak (tInst t)).1 (tTgt t)),
      (ak (tInst t)).2.2)
  else none

theorem zAlg_eq (ak : AddKerInst → AddKerInst.Out) (x : QTMTInst) :
    zAlg ak x = zAlgT ak (QTMTInst.equivTuple x) := rfl

section PolyTime

/-- The projections of the tuple encoding. -/
private abbrev encRest : (ℕ × List (List ℕ) × List ℕ × List (List FMat) ×
    List (List (ℕ × Bool × ℕ)) × List FVec × List FVec × List FVec × FVec × FVec × ℕ) ↪
    List Bool :=
  encPair encUnary (encPair (encList (encList encUnary)) (encPair (encList encUnary)
    (encPair (encList (encList encFMat))
      (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
        (encPair (encList encFVec) (encPair (encList encFVec) (encPair (encList encFVec)
          (encPair encFVec (encPair encFVec encUnary)))))))))

theorem tD_polyTime : ComputableInPolyTime tD encQTup encUnary :=
  dimL_polyTime' (snd (encPair encUnary (encList encUnary)) encRest).snd'.snd'.fst'
    (snd (encPair encUnary (encList encUnary)) encRest).snd'.snd'.snd'.snd'.fst'

theorem tcp_polyTime : ComputableInPolyTime tcp encQTup (encList encFVec) := by
  have h1 := fst (encPair encUnary (encList encUnary)) encRest
  have r := snd (encPair encUnary (encList encUnary)) encRest
  exact cplL_polyTime' h1.fst' h1.snd' tD_polyTime r.snd'.snd'.snd'.snd'.snd'.snd'.fst'
    r.snd'.snd'.snd'.snd'.snd'.fst'

theorem tbP_polyTime : ComputableInPolyTime tbP encQTup (encList encFVec) := by
  have h1 := fst (encPair encUnary (encList encUnary)) encRest
  have r := snd (encPair encUnary (encList encUnary)) encRest
  exact spanBasis_polyTime'' h1.fst' h1.snd' tD_polyTime r.snd'.snd'.snd'.snd'.snd'.fst'

theorem tmB_polyTime : ComputableInPolyTime tmB encQTup encUnary := by
  have h := tcp_polyTime
  unfold tmB
  polytime

theorem tEta_polyTime : ComputableInPolyTime tEta encQTup (encList encFVec) := by
  have h1 := fst (encPair encUnary (encList encUnary)) encRest
  have r := snd (encPair encUnary (encList encUnary)) encRest
  have g3 := fst encQTup encUnary
  exact mapWithInput (f := fun (t : QTMTInst.Tuple) (j : ℕ) =>
      expandVec ⟨t.1.1, t.1.2⟩ (tcp t).length
        (lamQ ⟨t.1.1, t.1.2⟩ (tD t) (tcp t) (tbP t) (t.2.2.2.2.2.2.2.2.1.getD j [])))
    (range.comp' ((length_list _).comp' r.snd'.fst'))
    (expandVec_polyTime (h1.fst'.comp' g3) (h1.snd'.comp' g3)
      (((length_list _).comp' tcp_polyTime).comp' g3)
      (lamQ_polyTime' (h1.fst'.comp' g3) (h1.snd'.comp' g3) (tD_polyTime.comp' g3)
        (tcp_polyTime.comp' g3) (tbP_polyTime.comp' g3)
        (listGetDWithInput (r.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'.comp' g3) (snd _ _) [])))

theorem tInst_polyTime : ComputableInPolyTime tInst encQTup AddKerInst.enc := by
  have h3 : ComputableInPolyTime AddKerInst.equivTuple.symm
      (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
        (encPair encUnary (encList QTMTInst.encFVec))))) AddKerInst.enc :=
    of_eq fun t => by simp only [AddKerInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have h1 := fst (encPair encUnary (encList encUnary)) encRest
  have r := snd (encPair encUnary (encList encUnary)) encRest
  exact h3.comp (g := fun t : QTMTInst.Tuple => (t.2.1, t.2.2.1, t.1.1, tmB t, tEta t))
    (r.fst'.prod (r.snd'.fst'.prod (h1.fst'.prod (tmB_polyTime.prod tEta_polyTime))))

theorem tSub_polyTime : ComputableInPolyTime tSub encQTup encFVec := by
  have h1 := fst (encPair encUnary (encList encUnary)) encRest
  have r := snd (encPair encUnary (encList encUnary)) encRest
  have g3 := fst encQTup encUnary
  have hp1 : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.1.1 - 1) encQTup encUnary := by
    polytime
  exact mapWithInput (f := fun (t : QTMTInst.Tuple) (i : ℕ) =>
      addE (t.2.2.2.2.2.2.2.2.2.2.1.getD i []) (scaleE (t.1.1 - 1)
        (t.2.2.2.2.2.2.2.2.2.1.getD i [])))
    (range.comp' tD_polyTime)
    (addE_polyTime' (listGetDWithInput (r.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'.comp' g3)
        (snd _ _) [])
      (scaleE_polyTime' (hp1.comp' g3)
        (listGetDWithInput (r.snd'.snd'.snd'.snd'.snd'.snd'.snd'.snd'.fst'.comp' g3) (snd _ _) [])))

theorem tTgt_polyTime : ComputableInPolyTime tTgt encQTup encFVec := by
  have h1 := fst (encPair encUnary (encList encUnary)) encRest
  exact expandVec_polyTime h1.fst' h1.snd' ((length_list _).comp' tcp_polyTime)
    (lamQ_polyTime' h1.fst' h1.snd' tD_polyTime tcp_polyTime tbP_polyTime tSub_polyTime)

/-- **The algorithm for `d = 0` is polynomial-time.** -/
theorem zAlg_polyTime {ak : AddKerInst → AddKerInst.Out}
    (hakPT : ComputableInPolyTime ak AddKerInst.enc AddKerInst.encOut) :
    ComputableInPolyTime (zAlg ak) QTMTInst.enc QTMTInst.encOut := by
  have hT : ComputableInPolyTime (zAlgT ak) encQTup QTMTInst.encOut := by
    have h1 := tmB_polyTime
    have h2 := tInst_polyTime
    have h3 := tTgt_polyTime
    have h4 := hakPT.comp tInst_polyTime
    have h5 := FpLA.memSpan_polyTime
    unfold zAlgT
    polytime
  have hin : ComputableInPolyTime QTMTInst.equivTuple QTMTInst.enc encQTup :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have h := hT.comp hin
  convert h using 1
  funext x
  exact zAlg_eq ak x

end PolyTime

end GroupIso.W4MTC
