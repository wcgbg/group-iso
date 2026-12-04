import GroupIso.ThreeTensor.Alg3.CubicDefs
import GroupIso.GroupIsoSec.CohomTransport.Filtration.Succinct

/-!
# Imposing pairing equations successively

`tensor:completing-equation-m` ("Impose these equations successively, using the full transporter and
source stabilizer returned by each preceding equation, as in the successive-equation
construction `transport:successive`", `prelim:successive-equations`). Proof of
`GroupIso.ThreeTensor.W3Cubic.successive_pairing`.

* `restPI memb (I, w, gs)`: the pairing instance `I` restricted to the coset `w ⟨gs⟩`: the group
  `K = ⟨gs⟩`, the matrices of its generators along straight-line programs in the group of `I`
  (`GroupIso.Cited.sims71_membership`, as in `Alg2.fibInst`), and the target pulled back to
  `L_{w⁻¹} y` (plus a translation lift of `w⁻¹`, which lies in `P` since the translations are
  zero). `rest_valid`: it is a valid pairing instance; `rest_trans`: for `σ` in the coset,
  `σ` lies in the transporter of `I` iff `w⁻¹ σ` lies in that of `restPI`.
* The loop (`sStep`, `sInit`, `sAlg`, with `loopFuel`): the state is `(i, w, gs, ok)`, describing
  the intersection of the first `i` transporters as `w ⟨gs⟩` (`TrPre`), or its emptiness. One
  round solves `restPI` of the next instance with `cubic:pairing-transport`, multiplies the
  witness into `w` and keeps a succinct generating set of the returned stabilizer
  (`GroupIso.Cited.sims71_succinctGens`, `succGens`).
-/

namespace GroupIso.ThreeTensor.W3Cubic

open Turing.MultiTapeTM GroupIso Matrix GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.ThreeTensor.Alg (PairingSolver)
open GroupIso.ThreeTensor.Alg2 (APar AData aparOf adataOf fibRep ARel adInv lMat)

/-! ### The restricted instance -/

/-- `L_b y + ĉ_b`, from the data `b` of an element. -/
def restY (par : APar) (y : FVec) (b : AData) : FVec :=
  vecAddP par.1 par.2.2.1 (matVecP par.1 par.2.2.1 (lMat par b.1) y) b.2

/-- **The pairing instance `I` restricted to the coset `w ⟨gs⟩`**: the group `⟨gs⟩` with the
matrices of its generators along straight-line programs, and the target `L_{w⁻¹} y + ĉ_{w⁻¹}`. -/
def restPI (memb : PermGrp × List ℕ → Option SLP) (z : PairingInst × List ℕ × List (List ℕ)) :
    PairingInst where
  base := { z.1.base with
    gens := z.2.2
    reps := z.2.2.map fun l => fibRep (aparOf z.1.base) (adataOf memb z.1.base l)
    y := restY (aparOf z.1.base) z.1.base.y (adInv (aparOf z.1.base) (adataOf memb z.1.base z.2.1)) }
  forms := z.1.forms

section Rest

variable {I : PairingInst} (hI : I.Valid)

include hI in
/-- The zero translation lift is a cocycle of a valid pairing instance. -/
theorem zero_cocycle (ρ : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i))
    (ZMod I.p)) : I.base.CocycleOK (decFp I.p) ρ fun _ => 0 := by
  have : Fact I.p.Prime := ⟨hI.base.1⟩
  refine ⟨fun _ => zero_mem _, fun g h => by simp, fun j hj σ hσ => ?_⟩
  rw [hI.zero_c, List.getD_nil, decVec_nil, sub_zero]
  exact zero_mem _

/-- The representations of a valid instance are determined by the listed matrices. -/
theorem rep_unique {J : QTMTInst} {ρ ρ' : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i))
    (ZMod J.field.p)} (hρ : J.RepOK (decFp J.field.p) ρ) (hρ' : J.RepOK (decFp J.field.p) ρ') :
    ρ = ρ' := by
  funext i
  by_cases hi : i < J.dims.length
  · exact Alg2.homOnGens_unique' (hρ i hi) (hρ' i hi)
  · exact MonoidHom.ext fun g => Alg2.matrix_subsingleton'
      (List.getD_eq_default _ _ (Nat.le_of_not_lt hi)) _ _

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : Alg2.MembOK memb)
  {w : List ℕ} {w' : Equiv.Perm (Fin I.base.m)} (hw : PermRep I.base.m w w')
  (hwH : w' ∈ I.base.H) {gs : List (List ℕ)} (hgs : PermsOK I.base.m gs)
  (hsub : genGroup I.base.m gs ≤ I.base.H)

include hI hmemb in
/-- **The listed matrices of the restricted instance** are those of the representations of `I`
on its generators. -/
theorem rest_repOK {ρ : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i))
    (ZMod I.p)} (hρ : I.base.RepOK (decFp I.p) ρ) :
    (restPI memb (I, w, gs)).base.RepOK (decFp I.p)
      (fun i => (ρ i).comp (Subgroup.inclusion hsub)) := by
  have hIb := hI.base
  have : Fact I.p.Prime := ⟨hIb.1⟩
  intro i hi j hj σ hσ
  have hj' : j < gs.length := hj
  have hσ' : PermRep I.base.m gs[j] σ := hσ
  have hσH : σ ∈ I.base.H := hsub (mem_genGroup_of_permRep (List.getElem_mem hj') hσ')
  have hA := Alg2.adataOf_rel hIb hρ (zero_cocycle hI ρ) hmemb hσ' hσH
  show ((ρ i).comp (Subgroup.inclusion hsub)) _ =
    ((gs.map fun l => fibRep (aparOf I.base) (adataOf memb I.base l)).map fun r =>
      decMat (decFp I.p) (I.base.d i) (I.base.d i) (r.getD i [])).getD j 1
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, List.getElem_map]
  have e : (fibRep (aparOf I.base) (adataOf memb I.base gs[j])).getD i [] =
      normMatP I.p (I.base.dims.getD i 0) ((adataOf memb I.base gs[j]).1.1.getD i []) := by
    simp only [fibRep, aparOf]
    exact getD_map_range _ _ hi
  rw [e]
  refine Eq.trans ?_ (decMat_normMatP (I.base.dims.getD i 0) _).symm
  exact ((hA.1 i).1).symm

include hI hmemb in
/-- Every representation of the restricted instance with the listed matrices is the
restriction. -/
theorem rest_rep_eq {ρ : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i))
    (ZMod I.p)} (hρ : I.base.RepOK (decFp I.p) ρ)
    (ρF : (i : ℕ) → genGroup I.base.m gs →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i))
      (ZMod I.p)) (hF : (restPI memb (I, w, gs)).base.RepOK (decFp I.p) ρF) :
    ρF = fun i => (ρ i).comp (Subgroup.inclusion hsub) :=
  rep_unique hF (rest_repOK hI hmemb hsub hρ)

include hI hmemb hw hwH in
/-- The pulled-back target: `y_R = L_{w⁻¹} y + c` with `c ∈ P`. -/
theorem rest_y {ρ : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i))
    (ZMod I.p)} (hρ : I.base.RepOK (decFp I.p) ρ) :
    decVec (decFp I.p) I.base.D (restPI memb (I, w, gs)).base.y -
      I.base.L ρ (⟨w', hwH⟩ : I.base.H)⁻¹ *ᵥ decVec (decFp I.p) I.base.D I.base.y ∈
        I.base.Psp (decFp I.p) := by
  have hIb := hI.base
  have : Fact I.p.Prime := ⟨hIb.1⟩
  have hb := Alg2.aRel_inv hIb hρ (zero_cocycle hI ρ)
    (Alg2.adataOf_rel hIb hρ (zero_cocycle hI ρ) hmemb hw hwH)
  have hL := Alg2.decMat_lMat hIb hb.1
  have hD := Alg2.aparOf_D hIb
  show decVec (decFp I.p) I.base.D (restY (aparOf I.base) I.base.y
    (adInv (aparOf I.base) (adataOf memb I.base w))) - _ ∈ _
  simp only [restY, aparOf] at hL ⊢
  rw [hD] at hL ⊢
  rw [decVec_vecAddP, decVec_matVecP, hL, add_sub_cancel_left]
  have h2 := hb.2
  simp only [aparOf, sub_zero] at h2
  rw [hD] at h2
  exact h2

include hI hmemb hgs hsub in
/-- **The restricted instance is valid.** -/
theorem rest_valid : (restPI memb (I, w, gs)).Valid := by
  have hIb := hI.base
  have : Fact I.p.Prime := ⟨hIb.1⟩
  obtain ⟨ρ₀, hρ₀⟩ := hIb.2.2.rep
  have hdeg : I.base.field.deg = 1 := by rw [hIb.2.1]; rfl
  have hD := Alg2.aparOf_D hIb
  have huniq := rest_rep_eq hI hmemb hsub hρ₀ (w := w)
  have hwhole : I.base.Nsp (decFp I.p) = ⊤ := hI.whole
  refine
    { base := ⟨hIb.1, hIb.2.1, ?_⟩
      three := hI.three
      shape := hI.shape
      whole := hI.whole
      zero_c := hI.zero_c
      forms_len := hI.forms_len
      forms_wf := hI.forms_wf
      forms_inv := ?_
      N_le := hI.N_le
      budget := hI.budget }
  · refine
      { perms := hgs
        reps_len := by simp [restPI]
        reps_wf := ?_
        rep := ⟨fun i => (ρ₀ i).comp (Subgroup.inclusion hsub), rest_repOK hI hmemb hsub hρ₀⟩
        factors := hIb.2.2.factors
        degree := hIb.2.2.degree
        vecs_wf := ?_
        P_le_N := hIb.2.2.P_le_N
        invariant := ?_
        cocycle := ?_
        x_mem := by
          show _ ∈ I.base.Nsp (decFp I.p)
          rw [hwhole]; exact Submodule.mem_top
        y_mem := by
          show _ ∈ I.base.Nsp (decFp I.p)
          rw [hwhole]; exact Submodule.mem_top
        budget := hIb.2.2.budget }
    · intro r hr
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
      refine ⟨by simp only [fibRep, aparOf, List.length_map, List.length_range]; rfl,
        fun i hi => ?_⟩
      have e : (fibRep (aparOf I.base) (adataOf memb I.base l)).getD i [] =
          normMatP I.p (I.base.dims.getD i 0) ((adataOf memb I.base l).1.1.getD i []) := by
        simp only [fibRep, aparOf]
        exact getD_map_range _ _ hi
      show WellFormedMat I.p I.base.field.deg (I.base.d i) (I.base.d i) _
      rw [e, hdeg]
      exact Alg2.wellFormed_normMatP _ _
    · intro v hv
      show WellFormedVec I.p I.base.field.deg I.base.D v
      simp only [restPI, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hv
      rcases hv with ((hv | hv) | hv) | hv | hv
      · exact hIb.2.2.vecs_wf v (by simp [hv])
      · exact hIb.2.2.vecs_wf v (by simp [hv])
      · exact hIb.2.2.vecs_wf v (by simp [hv])
      · exact hIb.2.2.vecs_wf v (by simp [hv])
      · rw [hv, hdeg, ← hD]
        exact wellFormed_vecAddP _ _ _
    · intro ρF hρF h
      rw [huniq ρF hρF]
      exact hIb.2.2.invariant ρ₀ hρ₀ (Subgroup.inclusion hsub h)
    · intro ρF _
      refine ⟨fun _ => 0, fun _ => zero_mem _, fun g h => by simp, fun j hj σ hσ => ?_⟩
      show (0 : Fin I.base.D → ZMod I.p) - decVec (decFp I.p) I.base.D (I.base.c.getD j []) ∈ _
      rw [hI.zero_c, List.getD_nil, decVec_nil, sub_zero]
      exact zero_mem _
  · intro ρF hρF h
    rw [huniq ρF hρF]
    exact hI.forms_inv ρ₀ hρ₀ (Subgroup.inclusion hsub h)

include hI hmemb hw hwH in
/-- **The transporter on the coset**: for `σ ∈ H` with `w⁻¹ σ ∈ ⟨gs⟩`, `σ` transports `x + P` to
`y + P` iff `w⁻¹ σ` transports `x + P` to `y_R + P` in the restricted instance. -/
theorem rest_trans {ρ : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i))
    (ZMod I.p)} (hρ : I.base.RepOK (decFp I.p) ρ) (σ : Equiv.Perm (Fin I.base.m))
    (hσ : σ ∈ I.base.H) (hK : w'⁻¹ * σ ∈ genGroup I.base.m gs) :
    σ ∈ PTr I ↔ w'⁻¹ * σ ∈ (restPI memb (I, w, gs)).base.Trans (decFp I.p)
      (fun i => (ρ i).comp (Subgroup.inclusion hsub)) fun _ => 0 := by
  have hIb := hI.base
  have : Fact I.p.Prime := ⟨hIb.1⟩
  set X := decVec (decFp I.p) I.base.D I.base.x
  set Y := decVec (decFp I.p) I.base.D I.base.y
  set P := I.base.Psp (decFp I.p)
  let wH : I.base.H := ⟨w', hwH⟩
  let sH : I.base.H := ⟨σ, hσ⟩
  have hP : ∀ g, ∀ v ∈ P, I.base.L ρ g *ᵥ v ∈ P := fun g v hv => Alg2.Psp_mulVec_mem hIb hρ g hv
  have hy := rest_y hI hmemb hw hwH (gs := gs) hρ
  -- the transporter of `I` at `σ`
  have key1 : σ ∈ PTr I ↔ I.base.L ρ sH *ᵥ X - Y ∈ P := by
    constructor
    · rintro ⟨h, hh, hm⟩
      have : h = sH := Subtype.ext hh
      subst this
      exact hm ρ hρ
    · intro hm
      refine ⟨sH, rfl, fun ρ' hρ' => ?_⟩
      rw [← rep_unique hρ hρ']
      exact hm
  -- the restricted transporter at `w⁻¹ σ`
  have key2 : w'⁻¹ * σ ∈ (restPI memb (I, w, gs)).base.Trans (decFp I.p)
      (fun i => (ρ i).comp (Subgroup.inclusion hsub)) (fun _ => 0) ↔
      I.base.L ρ (wH⁻¹ * sH) *ᵥ X -
        decVec (decFp I.p) I.base.D (restPI memb (I, w, gs)).base.y ∈ P := by
    constructor
    · rintro ⟨k, hk, hm⟩
      have e : Subgroup.inclusion hsub k = wH⁻¹ * sH := Subtype.ext hk
      have hm' : I.base.L ρ (Subgroup.inclusion hsub k) *ᵥ X + (0 : Fin I.base.D → ZMod I.p) -
          decVec (decFp I.p) I.base.D (restPI memb (I, w, gs)).base.y ∈ P := hm
      rw [e, add_zero] at hm'
      exact hm'
    · intro hm
      refine ⟨⟨w'⁻¹ * σ, hK⟩, rfl, ?_⟩
      have e : Subgroup.inclusion hsub ⟨w'⁻¹ * σ, hK⟩ = wH⁻¹ * sH := rfl
      show I.base.L ρ (Subgroup.inclusion hsub ⟨w'⁻¹ * σ, hK⟩) *ᵥ X + (0 : Fin I.base.D → ZMod I.p) -
        decVec (decFp I.p) I.base.D (restPI memb (I, w, gs)).base.y ∈ P
      rw [e, add_zero]
      exact hm
  rw [key1, key2, Alg2.L_mul hIb]
  have e : (I.base.L ρ wH⁻¹ * I.base.L ρ sH) *ᵥ X -
      decVec (decFp I.p) I.base.D (restPI memb (I, w, gs)).base.y =
      I.base.L ρ wH⁻¹ *ᵥ (I.base.L ρ sH *ᵥ X - Y) -
        (decVec (decFp I.p) I.base.D (restPI memb (I, w, gs)).base.y -
          I.base.L ρ wH⁻¹ *ᵥ Y) := by
    rw [mulVec_sub, ← mulVec_mulVec]; abel
  rw [e, Submodule.sub_mem_iff_left _ hy]
  constructor
  · intro h
    exact hP _ _ h
  · intro h
    have h2 := hP wH _ h
    rwa [mulVec_mulVec, ← Alg2.L_mul hIb, mul_inv_cancel, Alg2.L_one hIb, one_mulVec] at h2

end Rest

/-! ### One round -/

/-- A normalized product represents the product. -/
theorem permRep_pmul_of_permMul {m : ℕ} {w u : List ℕ} {v : Equiv.Perm (Fin m)}
    (h : PermRep m (Alg.permMul m w u) v) : PermRep m (pmul m w u) v := by
  refine ⟨by simp [pmul], fun i => ?_⟩
  have hi := h.2 i
  rw [Alg.permMul, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range] at hi
  rw [pmul, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range, hi,
    Nat.mod_eq_of_lt (v i).2]

/-- Replacing the generators of a coset answer by a succinct generating set and the witness by
its normal form. -/
theorem transOutSpec_normalize {succ : PermGrp → List ℕ} (hsucc : Alg2.SuccOK succ) {m : ℕ}
    {H : Subgroup (Equiv.Perm (Fin m))} {T : Set (Equiv.Perm (Fin m))} {w u : List ℕ}
    {hs : List (List ℕ)} (h : TransOutSpec H T (some (Alg.permMul m w u, hs))) :
    TransOutSpec H T (some (pmul m w u, succGens succ m hs)) := by
  obtain ⟨v', hv, hvH, hvT, hs', hhs, hhsH, hcl⟩ := h
  obtain ⟨hperms, hgen⟩ := succGens_spec hsucc hhs
  have hrep := Alg.forall₂_decPerm hperms
  refine ⟨v', permRep_pmul_of_permMul hv, hvH, hvT, _, hrep, fun g hg => ?_, fun g => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
    obtain ⟨σ, hσ⟩ := hperms l hl
    have hmem : decPerm m l ∈ genGroup m (succGens succ m hs) := by
      rw [decPerm_eq hσ]; exact mem_genGroup_of_permRep hl hσ
    rw [hgen] at hmem
    exact (Subgroup.closure_le H).2 (fun g hg => hhsH g hg) hmem
  · rw [← genGroup_eq_closure_decPerm hperms, hgen]
    exact hcl g

section Round

variable {G : PermGrp} {memb : PermGrp × List ℕ → Option SLP} (hmemb : Alg2.MembOK memb)
  {I0 : PairingInst} (hI : (withGroup G I0).Valid) {A : Set (Equiv.Perm (Fin G.m))}
  {w : List ℕ} {gs : List (List ℕ)}
  (hA : TransOutSpec (genGroup G.m G.gens) A (some (w, gs)))

include hmemb hI hA in
/-- The restricted instance of a state is valid. -/
theorem round_valid : (restPI memb (withGroup G I0, w, gs)).Valid := by
  obtain ⟨w', hw, hwH, -, gs', hgs, hgsH, -⟩ := hA
  have hP : PermsOK G.m gs := fun l hl => by
    obtain ⟨g, -, hR⟩ := Alg.forall₂_exists_left hgs hl
    exact ⟨g, hR⟩
  have hsub : genGroup G.m gs ≤ genGroup G.m G.gens := by
    rw [Alg2.genGroup_eq_closure_of_forall₂ hgs, Subgroup.closure_le]
    exact fun g hg => hgsH g hg
  exact rest_valid (I := withGroup G I0) hI hmemb (w := w) hP hsub

include hmemb hI hA in
/-- **One round** (`transport:successive`): if `w ⟨gs⟩` describes `A` in `G`, the answer of the
restricted instance, multiplied by `w` and normalized, describes `A ∩ PTr I` in `G`. -/
theorem round_spec {succ : PermGrp → List ℕ} (hsucc : Alg2.SuccOK succ) {out : TransOut}
    (hout : (restPI memb (withGroup G I0, w, gs)).base.SpecFp out) :
    TransOutSpec (genGroup G.m G.gens) {σ | σ ∈ A ∧ σ ∈ PTrG G I0}
      (out.elim none fun wg => some (pmul G.m w wg.1, succGens succ G.m wg.2)) := by
  have hR := round_valid hmemb hI hA
  obtain ⟨w', hw, hwH, hwA, gs', hgs, hgsH, hcl⟩ := hA
  have hP : PermsOK G.m gs := fun l hl => by
    obtain ⟨g, -, hR⟩ := Alg.forall₂_exists_left hgs hl
    exact ⟨g, hR⟩
  have hK : genGroup G.m gs = Subgroup.closure {g | g ∈ gs'} :=
    Alg2.genGroup_eq_closure_of_forall₂ hgs
  have hsub : genGroup G.m gs ≤ genGroup G.m G.gens := by
    rw [hK, Subgroup.closure_le]
    exact fun g hg => hgsH g hg
  obtain ⟨ρ₀, hρ₀⟩ := hI.base.2.2.rep
  have hρR := rest_repOK (I := withGroup G I0) hI hmemb (w := w) hsub hρ₀
  have hout' := hout _ hρR _ (zero_cocycle hR _)
  have hT : ∀ σ ∈ genGroup G.m G.gens, σ ∈ {σ | σ ∈ A ∧ σ ∈ PTrG G I0} ↔
      w'⁻¹ * σ ∈ genGroup G.m gs ∧ w'⁻¹ * σ ∈ (restPI memb (withGroup G I0, w, gs)).base.Trans
        (decFp (withGroup G I0).p) (fun i => (ρ₀ i).comp (Subgroup.inclusion hsub))
        fun _ => 0 := by
    intro σ hσ
    have hA' : σ ∈ A ↔ w'⁻¹ * σ ∈ genGroup G.m gs := by
      rw [hK, hcl, mul_inv_cancel_left]
      exact ⟨fun h => ⟨(genGroup G.m G.gens).mul_mem
        ((genGroup G.m G.gens).inv_mem hwH) hσ, h⟩, fun h => h.2⟩
    constructor
    · rintro ⟨hσA, hσT⟩
      have hk := hA'.1 hσA
      exact ⟨hk, (rest_trans (I := withGroup G I0) hI hmemb hw hwH hsub hρ₀ σ hσ hk).1 hσT⟩
    · rintro ⟨hk, hT⟩
      exact ⟨hA'.2 hk, (rest_trans (I := withGroup G I0) hI hmemb hw hwH hsub hρ₀ σ hσ hk).2 hT⟩
  have h1 := Alg2.transOutSpec_mulOut' hsub hw hwH hT hout'
  rcases out with _ | ⟨u, hs⟩
  · exact h1
  · exact transOutSpec_normalize hsucc h1

end Round

/-! ### The loop -/

/-- The state: the number `i` of equations imposed, the witness `w`, the generators `gs`, and
whether the intersection can still be nonempty. -/
abbrev SState : Type := ℕ × List ℕ × List (List ℕ) × Bool

/-- The encoding of states. -/
abbrev encSState : SState ↪ List Bool :=
  encPair encUnary (encPair encPermL (encPair encPermLs encBool))

/-- The input: the pairing instances and the group. -/
abbrev SIn : Type := List PairingInst × PermGrp

/-- The encoding of inputs. -/
noncomputable abbrev encSIn : SIn ↪ List Bool := encPair (encList PairingInst.enc) PermGrp.enc

/-- A default pairing instance. -/
def dummyPI : PairingInst := ⟨⟨⟨0, []⟩, 0, [], [], [], [], [], [], [], [], [], 0⟩, []⟩

/-- The loop stops when the intersection is empty or all equations are imposed. -/
def sDone (x : SIn) (s : SState) : Bool := !s.2.2.2 || (x.1.length - s.1 == 0)

/-- One round: impose the next equation on the coset `w ⟨gs⟩`. -/
def sStep (solver : PairingInst → TransOut) (succ : PermGrp → List ℕ)
    (memb : PermGrp × List ℕ → Option SLP) (x : SIn) (s : SState) : SState :=
  (solver (restPI memb (withGroup x.2 (x.1.getD s.1 dummyPI), s.2.1, s.2.2.1))).elim
    (s.1 + 1, s.2.1, s.2.2.1, false)
    fun wg => (s.1 + 1, pmul x.2.m s.2.1 wg.1, succGens succ x.2.m wg.2, true)

/-- The initial state: no equation, the identity and the generators of `G`. -/
def sInit (x : SIn) : SState := (0, List.range x.2.m, x.2.gens, true)

/-- The final state. -/
def sFinal (solver : PairingInst → TransOut) (succ : PermGrp → List ℕ)
    (memb : PermGrp × List ℕ → Option SLP) (x : SIn) : SState :=
  loopFuel (sDone x) (sStep solver succ memb x) (x.1.length + 1) (sInit x)

/-- The answer. -/
def sAns (s : SState) : TransOut := if s.2.2.2 then some (s.2.1, s.2.2.1) else none

/-- **The successive algorithm.** -/
def sAlg (solver : PairingInst → TransOut) (succ : PermGrp → List ℕ)
    (memb : PermGrp × List ℕ → Option SLP) (x : SIn) : TransOut :=
  sAns (sFinal solver succ memb x)

/-- The intersection of the first `i` transporters. -/
def TrPre (x : SIn) (i : ℕ) : Set (Equiv.Perm (Fin x.2.m)) :=
  {σ | ∀ I ∈ x.1.take i, σ ∈ PTrG x.2 I}

/-- Valid inputs. -/
def SValid (x : SIn) : Prop := PermsOK x.2.m x.2.gens ∧ ∀ I ∈ x.1, (withGroup x.2 I).Valid

/-- The bound on the generators kept in the state. -/
def sBound (x : SIn) : ℕ :=
  (encPermLs x.2.gens).length + x.2.m * x.2.m * (2 * (x.2.m * (2 * x.2.m + 1)) + 1)

/-- The invariant of the loop: size bounds, and on valid inputs the description of the
intersection of the first `i` transporters. -/
def SInv (x : SIn) (s : SState) : Prop :=
  (s.1 ≤ x.1.length ∧ (encPermL s.2.1).length ≤ x.2.m * (2 * x.2.m + 1) ∧
      (encPermLs s.2.2.1).length ≤ sBound x) ∧
    (SValid x → TransOutSpec (genGroup x.2.m x.2.gens) (TrPre x s.1) (sAns s))

/-- The measure of the loop. -/
def sMeasure (x : SIn) (s : SState) : ℕ := if s.2.2.2 then x.1.length + 1 - s.1 else 0

theorem length_encPermL_le' {m : ℕ} {l : List ℕ} (hl : l.length ≤ m) (h : ∀ x ∈ l, x ≤ m) :
    (encPermL l).length ≤ m * (2 * m + 1) :=
  (length_encList_le _ l (b := m) fun x hx => by simpa using h x hx).trans
    (Nat.mul_le_mul_right _ hl)

theorem length_pmul_le' (m : ℕ) (σ τ : List ℕ) :
    (encPermL (pmul m σ τ)).length ≤ m * (2 * m + 1) := by
  refine length_encPermL_le' (by simp [pmul]) fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact (Nat.mod_lt _ (by have := List.mem_range.1 hi; omega)).le

theorem length_range_le' (m : ℕ) : (encPermL (List.range m)).length ≤ m * (2 * m + 1) :=
  length_encPermL_le' (by simp) fun x hx => (List.mem_range.1 hx).le

theorem trPre_anti (x : SIn) {i j : ℕ} (hij : i ≤ j) : TrPre x j ⊆ TrPre x i := by
  intro σ hσ I hI
  refine hσ I ?_
  have e : x.1.take i = (x.1.take j).take i := by rw [List.take_take, Nat.min_eq_left hij]
  rw [e] at hI
  exact List.take_subset _ _ hI

theorem trPre_succ (x : SIn) {i : ℕ} (hi : i < x.1.length) :
    TrPre x (i + 1) = {σ | σ ∈ TrPre x i ∧ σ ∈ PTrG x.2 (x.1.getD i dummyPI)} := by
  ext σ
  rw [List.getD_eq_getElem _ _ hi]
  simp only [TrPre, Set.mem_ofPred_eq, List.take_add_one, List.getElem?_eq_getElem hi,
    Option.toList_some, List.mem_append, List.mem_singleton]
  constructor
  · intro h
    exact ⟨fun I hI => h I (Or.inl hI), h _ (Or.inr rfl)⟩
  · rintro ⟨h1, h2⟩ I (hI | rfl)
    · exact h1 I hI
    · exact h2

theorem sInv_init (x : SIn) : SInv x (sInit x) := by
  refine ⟨⟨Nat.zero_le _, length_range_le' _, Nat.le_add_right _ _⟩, fun hx => ?_⟩
  refine ⟨1, permRep_range, Subgroup.one_mem _, fun I hI => by simp [sInit] at hI,
    x.2.gens.map (decPerm x.2.m), Alg.forall₂_decPerm hx.1, fun g hg => ?_, fun h => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
    obtain ⟨σ, hσ⟩ := hx.1 l hl
    rw [decPerm_eq hσ]
    exact mem_genGroup_of_permRep hl hσ
  · rw [← genGroup_eq_closure_decPerm hx.1, one_mul]
    exact ⟨fun hh => ⟨hh, fun I hI => by simp [sInit] at hI⟩, fun hh => hh.1⟩

theorem sStep_decrease {solver : PairingInst → TransOut} {succ : PermGrp → List ℕ}
    {memb : PermGrp × List ℕ → Option SLP} (x : SIn) (s : SState) (hd : sDone x s = false) :
    sMeasure x (sStep solver succ memb x s) < sMeasure x s := by
  obtain ⟨i, w, gs, alive⟩ := s
  simp only [sDone, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
    beq_eq_false_iff_ne, ne_eq] at hd
  obtain ⟨rfl, hi⟩ := hd
  unfold sStep sMeasure
  cases solver (restPI memb (withGroup x.2 (x.1.getD i dummyPI), w, gs)) with
  | none => simp only [Option.elim_none, ite_true]; simp; omega
  | some wg => simp only [Option.elim_some, ite_true]; omega

theorem sInv_step {solver : PairingInst → TransOut}
    (hsolver : ∀ I : PairingInst, I.Valid → I.base.SpecFp (solver I)) {succ : PermGrp → List ℕ}
    (hsucc : Alg2.SuccOK succ) {memb : PermGrp × List ℕ → Option SLP} (hmemb : Alg2.MembOK memb)
    (x : SIn) (s : SState) (hs : SInv x s) (hd : sDone x s = false) :
    SInv x (sStep solver succ memb x s) := by
  obtain ⟨i, w, gs, alive⟩ := s
  simp only [sDone, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
    beq_eq_false_iff_ne, ne_eq] at hd
  obtain ⟨rfl, hi⟩ := hd
  have hi' : i < x.1.length := by omega
  obtain ⟨⟨-, hw1, hs1⟩, hcorr⟩ := hs
  have hround : SValid x → TransOutSpec (genGroup x.2.m x.2.gens) (TrPre x (i + 1))
      ((solver (restPI memb (withGroup x.2 (x.1.getD i dummyPI), w, gs))).elim none
        fun wg => some (pmul x.2.m w wg.1, succGens succ x.2.m wg.2)) := by
    intro hx
    have hA : TransOutSpec (genGroup x.2.m x.2.gens) (TrPre x i) (some (w, gs)) := hcorr hx
    have hI : (withGroup x.2 (x.1.getD i dummyPI)).Valid :=
      hx.2 _ (by rw [List.getD_eq_getElem _ _ hi']; exact List.getElem_mem hi')
    rw [trPre_succ x hi']
    exact round_spec hmemb hI hA hsucc (hsolver _ (round_valid hmemb hI hA))
  unfold sStep
  rcases hsol : solver (restPI memb (withGroup x.2 (x.1.getD i dummyPI), w, gs)) with _ | ⟨u, hs⟩
  · refine ⟨⟨hi', hw1, hs1⟩, fun hx => ?_⟩
    have := hround hx
    rw [hsol] at this
    exact this
  · refine ⟨⟨hi', length_pmul_le' _ _ _, (length_succGens_le _ _).trans (Nat.le_add_left _ _)⟩,
      fun hx => ?_⟩
    have := hround hx
    rw [hsol] at this
    exact this

theorem trPre_length (x : SIn) : TrPre x x.1.length = {σ | ∀ I ∈ x.1, σ ∈ PTrG x.2 I} := by
  simp only [TrPre, List.take_length]

theorem sAns_spec (x : SIn) (hx : SValid x) (s : SState) (hs : SInv x s)
    (hd : sDone x s = true) :
    TransOutSpec (genGroup x.2.m x.2.gens) {σ | ∀ I ∈ x.1, σ ∈ PTrG x.2 I} (sAns s) := by
  obtain ⟨i, w, gs, alive⟩ := s
  obtain ⟨⟨hi, -, -⟩, hcorr⟩ := hs
  have h := hcorr hx
  rw [← trPre_length]
  cases alive with
  | false =>
    intro σ hσ hT
    exact h σ hσ (trPre_anti x hi hT)
  | true =>
    simp only [sDone, Bool.not_true, Bool.false_or, beq_iff_eq] at hd
    have hil : i = x.1.length := by omega
    subst hil
    exact h

/-! ### Polynomial time -/

section PolyTime

open ComputableInPolyTime
open GroupIso.ThreeTensor.Alg2 (encAData encAPar encQT qtup_polyTime qtupSymm_polyTime
  aparOf_polyTime adataOf_polyTime adInv_polyTime)

/-- The tuple encoding of pairing instances. -/
noncomputable abbrev encPT : QTMTInst × List (List FMat) ↪ List Bool :=
  encPair QTMTInst.enc (encList (encList QTMTInst.encFMat))

theorem ptup_polyTime : ComputableInPolyTime PairingInst.equivPair PairingInst.enc encPT :=
  of_eq fun _ => rfl

theorem ptupSymm_polyTime : ComputableInPolyTime PairingInst.equivPair.symm encPT
    PairingInst.enc :=
  of_eq fun t => by simp only [PairingInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]

theorem pbase_polyTime : ComputableInPolyTime (fun I : PairingInst => I.base) PairingInst.enc
    QTMTInst.enc :=
  (fst _ _).comp ptup_polyTime

theorem pforms_polyTime : ComputableInPolyTime (fun I : PairingInst => I.forms) PairingInst.enc
    (encList (encList QTMTInst.encFMat)) :=
  (snd _ _).comp ptup_polyTime

/-- `withGroup` in tuple form. -/
def wgT (G : PermGrp) (I : PairingInst) : QTMTInst.Tuple :=
  ((QTMTInst.equivTuple I.base).1, G.m, G.gens, (QTMTInst.equivTuple I.base).2.2.2)

theorem withGroup_eq (G : PermGrp) (I : PairingInst) :
    withGroup G I = PairingInst.equivPair.symm (QTMTInst.equivTuple.symm (wgT G I), I.forms) := by
  show _ = PairingInst.mk (QTMTInst.equivTuple.symm (wgT G I)) I.forms
  rw [withGroup]
  congr 1
  rw [← Equiv.symm_apply_apply QTMTInst.equivTuple { I.base with m := G.m, gens := G.gens }]
  rfl

theorem withGroup_polyTime : ComputableInPolyTime (fun z : PermGrp × PairingInst => withGroup z.1 z.2)
    (encPair PermGrp.enc PairingInst.enc) PairingInst.enc := by
  have hG : ComputableInPolyTime (fun z : PermGrp × PairingInst => PermGrp.equivTuple z.1)
      (encPair PermGrp.enc PairingInst.enc) (encPair encUnary encPermLs) :=
    (of_eq fun _ => rfl).comp (fst _ _)
  have ht : ComputableInPolyTime (fun z : PermGrp × PairingInst => QTMTInst.equivTuple z.2.base)
      (encPair PermGrp.enc PairingInst.enc) encQT :=
    qtup_polyTime.comp (pbase_polyTime.comp (snd _ _))
  have hf : ComputableInPolyTime (fun z : PermGrp × PairingInst => z.2.forms)
      (encPair PermGrp.enc PairingInst.enc) (encList (encList QTMTInst.encFMat)) :=
    pforms_polyTime.comp (snd _ _)
  have hT : ComputableInPolyTime (fun z : PermGrp × PairingInst => wgT z.1 z.2)
      (encPair PermGrp.enc PairingInst.enc) encQT := by
    unfold wgT
    have h1 : ComputableInPolyTime (fun z : PermGrp × PairingInst => z.1.m)
        (encPair PermGrp.enc PairingInst.enc) encUnary := (fst _ _).comp hG
    have h2 : ComputableInPolyTime (fun z : PermGrp × PairingInst => z.1.gens)
        (encPair PermGrp.enc PairingInst.enc) encPermLs := (snd _ _).comp hG
    polytime
  have h := ptupSymm_polyTime.comp (g := fun z : PermGrp × PairingInst =>
    (QTMTInst.equivTuple.symm (wgT z.1 z.2), z.2.forms)) ((qtupSymm_polyTime.comp hT).prod hf)
  convert h using 1
  funext z
  exact withGroup_eq z.1 z.2

theorem restY_polyTime : ComputableInPolyTime
    (fun x : APar × FVec × AData => restY x.1 x.2.1 x.2.2)
    (encPair encAPar (encPair encFVec encAData)) encFVec := by
  unfold restY lMat
  polytime

/-- `restPI` in tuple form. -/
def restT (memb : PermGrp × List ℕ → Option SLP) (z : PairingInst × List ℕ × List (List ℕ)) :
    QTMTInst.Tuple :=
  ((QTMTInst.equivTuple z.1.base).1, (QTMTInst.equivTuple z.1.base).2.1, z.2.2,
    (QTMTInst.equivTuple z.1.base).2.2.2.1,
    z.2.2.map (fun l => fibRep (aparOf z.1.base) (adataOf memb z.1.base l)),
    (QTMTInst.equivTuple z.1.base).2.2.2.2.2.1, (QTMTInst.equivTuple z.1.base).2.2.2.2.2.2.1,
    (QTMTInst.equivTuple z.1.base).2.2.2.2.2.2.2.1,
    (QTMTInst.equivTuple z.1.base).2.2.2.2.2.2.2.2.1,
    (QTMTInst.equivTuple z.1.base).2.2.2.2.2.2.2.2.2.1,
    restY (aparOf z.1.base) z.1.base.y (adInv (aparOf z.1.base) (adataOf memb z.1.base z.2.1)),
    (QTMTInst.equivTuple z.1.base).2.2.2.2.2.2.2.2.2.2.2)

theorem restPI_eq (memb : PermGrp × List ℕ → Option SLP)
    (z : PairingInst × List ℕ × List (List ℕ)) :
    restPI memb z = PairingInst.equivPair.symm (QTMTInst.equivTuple.symm (restT memb z),
      z.1.forms) := by
  show _ = PairingInst.mk (QTMTInst.equivTuple.symm (restT memb z)) z.1.forms
  rw [restPI]
  congr 1
  rw [← Equiv.symm_apply_apply QTMTInst.equivTuple { z.1.base with
    gens := z.2.2
    reps := z.2.2.map fun l => fibRep (aparOf z.1.base) (adataOf memb z.1.base l)
    y := restY (aparOf z.1.base) z.1.base.y
      (adInv (aparOf z.1.base) (adataOf memb z.1.base z.2.1)) }]
  rfl

/-- The encoding of the input of the restriction. -/
noncomputable abbrev encRestIn : PairingInst × List ℕ × List (List ℕ) ↪ List Bool :=
  encPair PairingInst.enc (encPair encPermL encPermLs)

theorem restPI_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (restPI memb) encRestIn PairingInst.enc := by
  let E := encRestIn
  have hB : ComputableInPolyTime (fun z : PairingInst × List ℕ × List (List ℕ) => z.1.base) E
      QTMTInst.enc := pbase_polyTime.comp (fst _ _)
  have ht := qtup_polyTime.comp hB
  have hpar := aparOf_polyTime.comp hB
  have had := adataOf_polyTime hmembPT
  have hgs : ComputableInPolyTime (fun z : PairingInst × List ℕ × List (List ℕ) => z.2.2) E
      encPermLs := (snd _ _).comp (snd _ _)
  have hreps : ComputableInPolyTime (fun z : PairingInst × List ℕ × List (List ℕ) =>
      z.2.2.map (fun l => fibRep (aparOf z.1.base) (adataOf memb z.1.base l)))
      E (encList (encList QTMTInst.encFMat)) :=
    mapWithInput (f := fun (z : PairingInst × List ℕ × List (List ℕ)) l =>
        fibRep (aparOf z.1.base) (adataOf memb z.1.base l)) hgs
      (Alg2.fibRep_polyTime.comp (g := fun q : (PairingInst × List ℕ × List (List ℕ)) ×
          List ℕ => (aparOf q.1.1.base, adataOf memb q.1.1.base q.2))
        ((hpar.comp (fst _ _)).prod (had.comp (g := fun q : (PairingInst × List ℕ ×
          List (List ℕ)) × List ℕ => (q.1.1.base, q.2)) ((hB.comp (fst _ _)).prod
            (snd _ _)))))
  have hy : ComputableInPolyTime (fun z : PairingInst × List ℕ × List (List ℕ) =>
      restY (aparOf z.1.base) z.1.base.y (adInv (aparOf z.1.base) (adataOf memb z.1.base z.2.1)))
      E encFVec := by
    have hyy : ComputableInPolyTime (fun z : PairingInst × List ℕ × List (List ℕ) =>
        z.1.base.y) E encFVec := Alg2.qy_polyTime.comp hB
    have hw : ComputableInPolyTime (fun z : PairingInst × List ℕ × List (List ℕ) =>
        adataOf memb z.1.base z.2.1) E encAData :=
      had.comp (g := fun z : PairingInst × List ℕ × List (List ℕ) => (z.1.base, z.2.1))
        (hB.prod ((fst _ _).comp (snd _ _)))
    have hb := adInv_polyTime.comp (g := fun z : PairingInst × List ℕ × List (List ℕ) =>
      (aparOf z.1.base, adataOf memb z.1.base z.2.1)) (hpar.prod hw)
    exact restY_polyTime.comp (g := fun z : PairingInst × List ℕ × List (List ℕ) =>
      (aparOf z.1.base, z.1.base.y, adInv (aparOf z.1.base) (adataOf memb z.1.base z.2.1)))
      (hpar.prod (hyy.prod hb))
  have hT : ComputableInPolyTime (restT memb) E encQT := by
    unfold restT
    polytime
  have hf : ComputableInPolyTime (fun z : PairingInst × List ℕ × List (List ℕ) => z.1.forms) E
      (encList (encList QTMTInst.encFMat)) := pforms_polyTime.comp (fst _ _)
  have h := ptupSymm_polyTime.comp (g := fun z : PairingInst × List ℕ × List (List ℕ) =>
    (QTMTInst.equivTuple.symm (restT memb z), z.1.forms)) ((qtupSymm_polyTime.comp hT).prod hf)
  convert h using 1
  funext z
  exact restPI_eq memb z

theorem sStep_polyTime {solver : PairingInst → TransOut} {succ : PermGrp → List ℕ}
    {memb : PermGrp × List ℕ → Option SLP}
    (hsolver : ComputableInPolyTime solver PairingInst.enc QTMTInst.encOut)
    (hsuccPT : ComputableInPolyTime succ PermGrp.enc (encList encUnary))
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (fun q : SIn × SState => sStep solver succ memb q.1 q.2)
      (encPair encSIn encSState) encSState := by
  let E := encPair encSIn encSState
  have hI : ComputableInPolyTime (fun q : SIn × SState => q.1.1.getD q.2.1 dummyPI) E
      PairingInst.enc :=
    listGetDWithInput ((fst _ _).comp (fst _ _)) ((fst _ _).comp (snd _ _)) dummyPI
  have hW : ComputableInPolyTime
      (fun q : SIn × SState => withGroup q.1.2 (q.1.1.getD q.2.1 dummyPI)) E PairingInst.enc :=
    withGroup_polyTime.comp (g := fun q : SIn × SState => (q.1.2, q.1.1.getD q.2.1 dummyPI))
      (((snd _ _).comp (fst _ _)).prod hI)
  have hR : ComputableInPolyTime (fun q : SIn × SState =>
      restPI memb (withGroup q.1.2 (q.1.1.getD q.2.1 dummyPI), q.2.2.1, q.2.2.2.1)) E
      PairingInst.enc :=
    (restPI_polyTime hmembPT).comp (g := fun q : SIn × SState =>
      (withGroup q.1.2 (q.1.1.getD q.2.1 dummyPI), q.2.2.1, q.2.2.2.1))
      (hW.prod (((fst _ _).comp ((snd _ _).comp (snd _ _))).prod
        ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (snd _ _))))))
  have hout := hsolver.comp hR
  have hm : ComputableInPolyTime (fun q : SIn × SState => q.1.2.m) E encUnary :=
    (fst _ _).comp ((of_eq fun _ => rfl : ComputableInPolyTime PermGrp.equivTuple PermGrp.enc
      (encPair encUnary encPermLs)).comp ((snd _ _).comp (fst _ _)))
  have hfb : ComputableInPolyTime
      (fun q : SIn × SState => ((q.2.1 + 1, q.2.2.1, q.2.2.2.1, false) : SState)) E encSState := by
    polytime
  have hbody : ComputableInPolyTime
      (fun r : (SIn × SState) × (List ℕ × List (List ℕ)) =>
        ((r.1.2.1 + 1, pmul r.1.1.2.m r.1.2.2.1 r.2.1, succGens succ r.1.1.2.m r.2.2, true) :
          SState))
      (encPair E (encPair encPermL encPermLs)) encSState := by
    have hm' := hm.comp (fst E (encPair encPermL encPermLs))
    have hsg := (succGens_polyTime hsuccPT).comp
      (g := fun r : (SIn × SState) × (List ℕ × List (List ℕ)) => (r.1.1.2.m, r.2.2))
      (hm'.prod ((snd _ _).comp (snd _ _)))
    have hpm : ComputableInPolyTime
        (fun r : (SIn × SState) × (List ℕ × List (List ℕ)) => pmul r.1.1.2.m r.1.2.2.1 r.2.1)
        (encPair E (encPair encPermL encPermLs)) encPermL :=
      pmul_polyTime' hm' ((fst _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))
        ((fst _ _).comp (snd _ _))
    polytime
  unfold sStep
  exact optionElimWithInput hout hfb hbody

/-- **Imposing pairing equations successively** (`tensor:completing-equation-m`): the statement of
`successive_pairing`, by `sAlg` with the solver of `cubic:pairing-transport`, the succinct
generating sets of `GroupIso.Cited.sims71_succinctGens` and the straight-line programs of
`GroupIso.Cited.sims71_membership`. -/
theorem successive_pairing_alg (hP : PairingSolver) :
    ∃ alg : List PairingInst × PermGrp → TransOut,
      ComputableInPolyTime alg (encPair (encList PairingInst.enc) PermGrp.enc) QTMTInst.encOut ∧
      ∀ (Is : List PairingInst) (G : PermGrp), PermsOK G.m G.gens →
        (∀ I ∈ Is, (withGroup G I).Valid) →
        TransOutSpec (genGroup G.m G.gens) {σ | ∀ I ∈ Is, σ ∈ PTrG G I} (alg (Is, G)) := by
  obtain ⟨solver, hsolverPT, hsolver⟩ := hP
  obtain ⟨succ, hsuccPT, hsucc⟩ := GroupIso.Cited.sims71_succinctGens
  obtain ⟨memb, hmembPT, hmemb⟩ := GroupIso.Cited.sims71_membership
  have hmemb' : Alg2.MembOK memb := fun G σ hG hσ => hmemb G σ hG hσ
  have hm : ComputableInPolyTime (fun x : SIn => x.2.m) encSIn encUnary :=
    (fst _ _).comp ((of_eq fun _ => rfl : ComputableInPolyTime PermGrp.equivTuple PermGrp.enc
      (encPair encUnary encPermLs)).comp (snd _ _))
  have hgens : ComputableInPolyTime (fun x : SIn => x.2.gens) encSIn encPermLs :=
    (snd _ _).comp ((of_eq fun _ => rfl : ComputableInPolyTime PermGrp.equivTuple PermGrp.enc
      (encPair encUnary encPermLs)).comp (snd _ _))
  have hbudget : ComputableInPolyTime (fun x : SIn => x.1.length + 1) encSIn encUnary := by
    have h1 : ComputableInPolyTime (fun x : SIn => x.1) encSIn (encList PairingInst.enc) :=
      fst _ _
    polytime
  have hinit : ComputableInPolyTime sInit encSIn encSState := by
    unfold sInit
    polytime
  have hdone : ComputableInPolyTime (fun q : SIn × SState => sDone q.1 q.2)
      (encPair encSIn encSState) encBool := by
    have h1 : ComputableInPolyTime (fun q : SIn × SState => q.1.1) (encPair encSIn encSState)
        (encList PairingInst.enc) := (fst _ _).comp (fst _ _)
    unfold sDone
    polytime
  have hsize : PolyBounded (fun x : SIn => (encSIn x).length)
      (fun x => 2 * x.1.length + 2 * (x.2.m * (2 * x.2.m + 1)) + 2 * sBound x + 4) := by
    have h1 := hbudget.polyBounded
    have h2 := hm.polyBounded
    have h3 := hgens.polyBounded_length
    have hmm : PolyBounded (fun x : SIn => (encSIn x).length)
        (fun x => x.2.m * (2 * x.2.m + 1)) :=
      h2.mul (((PolyBounded.const 2).mul h2).add (PolyBounded.const 1))
    have hhs : PolyBounded (fun x : SIn => (encSIn x).length) sBound :=
      h3.add ((h2.mul h2).mul (((PolyBounded.const 2).mul hmm).add (PolyBounded.const 1)))
    have h1' : PolyBounded (fun x : SIn => (encSIn x).length) (fun x => x.1.length) :=
      h1.mono fun x => Nat.le_succ _
    exact ((((PolyBounded.const 2).mul h1').add ((PolyBounded.const 2).mul hmm)).add
      ((PolyBounded.const 2).mul hhs)).add (PolyBounded.const 4)
  have hloop := GroupIso.loopFuelWith_spec (encPar := encSIn) (encState := encSState)
    (par := fun x : SIn => x) (budget := fun x => x.1.length + 1) (init := sInit)
    (done := sDone) (step := sStep solver succ memb)
    ComputableInPolyTime.id' hbudget hinit hdone (sStep_polyTime hsolverPT hsuccPT hmembPT)
    SValid (fun x _ s => SInv x s) sMeasure
    (fun x => sInv_init x)
    (fun x _ s _ hs hd => sInv_step hsolver hsucc hmemb' x s hs hd)
    (fun x _ => by simp [sMeasure, sInit])
    (fun x _ s _ _ hd => sStep_decrease x s hd) hsize
    (fun x _ s _ hs => by
      obtain ⟨⟨h1, h2, h3⟩, -⟩ := hs
      simp only [encSState, length_encPair, encUnary_apply, List.length_replicate]
      have h4 : (encBool s.2.2.2).length ≤ 1 := by cases s.2.2.2 <;> rfl
      omega)
  refine ⟨sAlg solver succ memb, ?_, fun Is G hG hIs => ?_⟩
  · have hfin : ComputableInPolyTime (sFinal solver succ memb) encSIn encSState := hloop.1
    unfold sAlg sAns
    polytime
  · obtain ⟨⟨i, -, hinv⟩, hd⟩ := hloop.2 (Is, G)
    exact sAns_spec (Is, G) ⟨hG, hIs⟩ _ hinv (hd ⟨hG, hIs⟩)

end PolyTime

end GroupIso.ThreeTensor.W3Cubic
