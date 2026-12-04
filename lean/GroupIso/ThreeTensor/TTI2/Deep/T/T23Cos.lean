import GroupIso.ThreeTensor.TTI2.Deep.T.T23Inst
import GroupIso.ThreeTensor.TTI2.Deep.T.T23Defs

/-!
# Step T2: the cosets of a failing tuple

Step T2 of Algorithm `tensor:algorithm` (`tensor:T2`) and the covering part of
`tensor:ordinary-tuples` (`tensor:T2-proof`): for a source triple `S = (v₁, v₂, v₃)` of `A₁`,
for every candidate image `S'` (all triples of vectors of `A₁`, at most `p^{3 dim A₁}`), compute by
`transport:degree-two-evaluation` the `h ∈ H` with `h vᵢ = wᵢ` and `h·C_{vᵢ}(T) = C_{wᵢ}(T')`
(`evalInst6`); by covariance these cosets cover the transporter, and their common group is the
stabilizer `K = Stab_H(S, C_S(T))` of the triple and its contractions. The remaining candidates lie
in the cosets `u K`, in each of which the whole tensor equation is retained by
`(tensor:restricted-call)` (`W11DeepT.CoreOK`). The paper enumerates the orbit of `S` and matches
the contractions under `H_S`; one degree-2 comparison per candidate image gives the same cosets (as
in Step T1, `W11DeepT.cosT1`).

* `triples I`, `decTr`: all triples of listed vectors of `A₁`, and their decoding.
* `cosT2 alg2 I S`: the cosets of the triple `S`.
* `cosT2_ok`: on an ordinary comparison satisfying the invariant without nonzero `H`-fixed vector
  in `A₁`, whose action on `A₁` is determined by the action on the original spaces, the cosets of
  a triple with a nonzero entry are a correct outcome (`CoreOK`; `|K| ≤ |H|/2` on the original
  spaces since `K` fixes a nonzero vector of `A₁`).
* `cosT2_stab`: the common group fixes the triple and its contractions.
* `cosT2_len`: at most `p^{3 dim A₁}` cosets (`tensor:ordinary-tuples`: "The orbit of the tuple has at most
  `p^{3 dim A₁}` members").

Not a numbered environment; all proved.
-/

namespace GroupIso.W14T23

open Matrix
open GroupIso.Deg2 (EvalQTMTInst)
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM compress compress_spec
  permsOK_of_forall₂ closure_eq_genGroup)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (imgCard origCard origRep)
open GroupIso.W5Deep (sgT sgT_ok)
open GroupIso.GroupIsoSec.ModAlg (allVecs allVecs_complete)
open GroupIso.W11DeepT (Ordinary TCore CoreOK contr actA actC marks NoFixed ArgFactor actA_one actC_one
  actA_mul actC_mul actA_inj actC_inj trans_root contr_actA two_mul_imgCard_le)

/-! ### The algorithm -/

/-- **All triples of listed vectors of `A₁`** (when `p^{dim A₁}` is within the budget). -/
def triples (I : QTMTInst) : List (FVec × FVec × FVec) :=
  (marks I).flatMap fun a => (marks I).flatMap fun b => (marks I).map fun c => (a, b, c)

/-- The decoded triple. -/
noncomputable def decTr (p n : ℕ) (S : FVec × FVec × FVec) : Fin 3 → Fin n → ZMod p :=
  ![decVec (decFp p) n S.1, decVec (decFp p) n S.2.1, decVec (decFp p) n S.2.2]

/-- The nonempty answers of the degree-2 comparisons of a triple, one per candidate image. -/
noncomputable def ansT2 (alg2 : EvalQTMTInst → TransOut) (I : QTMTInst) (S : FVec × FVec × FVec) :
    List (List ℕ × List (List ℕ)) :=
  (triples I).filterMap fun S' => alg2 (evalInst6 I S S')

/-- **The cosets of Step T2** for the source triple `S` (`tensor:T2`): the witnesses of the
nonempty answers, with a succinct generating set of the common group `K`. -/
noncomputable def cosT2 (alg2 : EvalQTMTInst → TransOut) (I : QTMTInst) (S : FVec × FVec × FVec) :
    TCore :=
  (none, (ansT2 alg2 I S).map Prod.fst, compress sgT I.m ((ansT2 alg2 I S).headD ([], [])).2)

/-! ### Elementary facts -/

theorem length_extendVecs_le (p b : ℕ) (acc : List FVec) :
    (GroupIso.GroupIsoSec.ModAlg.extendVecs p b acc).length ≤ acc.length * p := by
  unfold GroupIso.GroupIsoSec.ModAlg.extendVecs
  refine (List.length_take_le' _ _).trans ?_
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate]

theorem length_allVecs_le (p a b : ℕ) : (GroupIso.GroupIsoSec.ModAlg.allVecs p a b).length ≤ p ^ a := by
  unfold GroupIso.GroupIsoSec.ModAlg.allVecs
  induction a with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact (length_extendVecs_le _ _ _).trans (Nat.mul_le_mul_right _ ih)


theorem length_triples (I : QTMTInst) : (triples I).length ≤ I.field.p ^ (3 * I.d 0) := by
  have hm : (marks I).length ≤ I.field.p ^ I.d 0 :=
    length_allVecs_le _ _ _
  unfold triples
  rw [List.length_flatMap]
  have : ∀ a ∈ marks I, ((marks I).flatMap fun b => (marks I).map fun c => (a, b, c)).length ≤
      I.field.p ^ I.d 0 * I.field.p ^ I.d 0 := by
    intro a _
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ (I.field.p ^ I.d 0) ?_).trans ?_
    · intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      rw [List.length_map]; exact hm
    · rw [List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hm
  refine (List.sum_le_length_nsmul _ (I.field.p ^ I.d 0 * I.field.p ^ I.d 0) ?_).trans ?_
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact this a ha
  · rw [List.length_map, smul_eq_mul, show 3 * I.d 0 = I.d 0 + I.d 0 + I.d 0 by ring, pow_add,
      pow_add]
    exact Nat.mul_le_mul_right _ hm |>.trans (le_of_eq (by ring))

theorem triples_complete {I : QTMTInst} [Fact I.field.p.Prime] (hb : I.field.p ^ I.d 0 ≤ I.budget)
    (x y z : Fin (I.d 0) → ZMod I.field.p) :
    ∃ S ∈ triples I, decVec (decFp I.field.p) (I.d 0) S.1 = x ∧
      decVec (decFp I.field.p) (I.d 0) S.2.1 = y ∧ decVec (decFp I.field.p) (I.d 0) S.2.2 = z := by
  obtain ⟨a, ha, rfl⟩ := allVecs_complete hb x
  obtain ⟨b, hb', rfl⟩ := allVecs_complete hb y
  obtain ⟨c, hc, rfl⟩ := allVecs_complete hb z
  exact ⟨(a, b, c), List.mem_flatMap.2 ⟨a, ha, List.mem_flatMap.2 ⟨b, hb', List.mem_map.2
    ⟨c, hc, rfl⟩⟩⟩, rfl, rfl, rfl⟩

/-- **Step T2 lists at most `p^{3 dim A₁}` cosets** (`tensor:ordinary-tuples`). -/
theorem cosT2_len (alg2 : EvalQTMTInst → TransOut) (I : QTMTInst) (S : FVec × FVec × FVec) :
    (cosT2 alg2 I S).2.1.length ≤ I.field.p ^ (3 * I.d 0) := by
  show ((ansT2 alg2 I S).map Prod.fst).length ≤ _
  rw [List.length_map]
  exact (List.length_filterMap_le _ _).trans (length_triples I)

/-! ### Correctness -/

section Spec

variable {G : Type*} [Group G] {K : Type*} [CommRing K] {d : ℕ → ℕ}
  (ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) K)

/-- `h` fixes the pairs `(vᵢ, Cᵢ)`. -/
def FixT (h : G) (v : Fin 3 → Fin (d 0) → K) (C : Fin 3 → Matrix (Fin (d 1)) (Fin (d 2)) K) : Prop :=
  ∀ i, actA ρ h (v i) = v i ∧ actC ρ h (C i) = C i

/-- `h` maps the pairs `(vᵢ, Cᵢ)` to `(wᵢ, Dᵢ)`. -/
def MapT (h : G) (v w : Fin 3 → Fin (d 0) → K) (C D : Fin 3 → Matrix (Fin (d 1)) (Fin (d 2)) K) :
    Prop :=
  ∀ i, actA ρ h (v i) = w i ∧ actC ρ h (C i) = D i

theorem coset_iffT {u : G} {v w : Fin 3 → Fin (d 0) → K} {C D : Fin 3 → Matrix (Fin (d 1)) (Fin (d 2)) K}
    (hu : MapT ρ u v w C D) (h : G) : MapT ρ (u * h) v w C D ↔ FixT ρ h v C := by
  refine forall_congr' fun i => ?_
  exact GroupIso.W11DeepT.coset_iff ρ (hu i).1 (hu i).2 h

theorem fixT_one (v : Fin 3 → Fin (d 0) → K) (C : Fin 3 → Matrix (Fin (d 1)) (Fin (d 2)) K) :
    FixT ρ 1 v C := fun _ => ⟨actA_one ρ _, actC_one ρ _⟩

end Spec

variable {p : ℕ}

theorem mapT_iff {I : QTMTInst} [Fact p.Prime]
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (h : I.H)
    (S S' : FVec × FVec × FVec) :
    (PairEq ρ h S.1 S'.1 ∧ PairEq ρ h S.2.1 S'.2.1 ∧ PairEq ρ h S.2.2 S'.2.2) ↔
      MapT ρ h (decTr p (I.d 0) S) (decTr p (I.d 0) S')
        (fun i => contr I.d (decTr p (I.d 0) S i) (decVec (decFp p) (shapeDim I.d rootShape) I.x))
        (fun i => contr I.d (decTr p (I.d 0) S' i) (decVec (decFp p) (shapeDim I.d rootShape) I.y)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩ i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  · intro h
    exact ⟨h 0, h 1, h 2⟩

/-- **The cosets of Step T2 are a correct outcome, and their group fixes the triple and its
contractions** (`tensor:T2`, `tensor:ordinary-tuples`). -/
theorem cosT2_spec (C : ℕ) {alg2 : EvalQTMTInst → TransOut}
    (halg : ∀ J : EvalQTMTInst, J.Valid 2 0 0 C → J.base.SpecFp (alg2 J))
    {R : TRoot} {f : CallSt} (hf : TInv R f) (hord : Ordinary f)
    (hnf : NoFixed f) (hfac : ArgFactor R f) {S : FVec × FVec × FVec}
    (hS : ∃ i, decTr (pOf f) (f.1.d 0) S i ≠ 0) :
    CoreOK R f (cosT2 alg2 f.1 S) ∧
      ∀ ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)),
        f.1.RepOK (decFp (pOf f)) ρ → ∀ σ ∈ genGroup f.1.m (cosT2 alg2 f.1 S).2.2,
          ∃ h : f.1.H, h.1 = σ ∧ ∀ i, actA ρ h (decTr (pOf f) (f.1.d 0) S i) =
            decTr (pOf f) (f.1.d 0) S i ∧
            actC ρ h (contr f.1.d (decTr (pOf f) (f.1.d 0) S i)
              (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)) =
            contr f.1.d (decTr (pOf f) (f.1.d 0) S i)
              (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv : f.1.ValidOver (decFp (pOf f)) 3 := hf.ok.1.2.2
  have hm : f.1.m = R.m := hf.ok.2
  have hs3 : 3 ≤ f.1.dims.length := by rcases hf.mods with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have hb : pOf f ^ f.1.d 0 ≤ f.1.budget := GroupIso.W4Deep.pd_le_budget hf (by norm_num)
  have hmL : R.m ≤ R.L := hf.m_le
  -- the statement for an arbitrary representation, from the one for a fixed one
  suffices H : ∀ ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)),
      f.1.RepOK (decFp (pOf f)) ρ → CoreOK R f (cosT2 alg2 f.1 S) ∧
        ∀ σ ∈ genGroup f.1.m (cosT2 alg2 f.1 S).2.2,
          ∃ h : f.1.H, h.1 = σ ∧ ∀ i, actA ρ h (decTr (pOf f) (f.1.d 0) S i) =
            decTr (pOf f) (f.1.d 0) S i ∧
            actC ρ h (contr f.1.d (decTr (pOf f) (f.1.d 0) S i)
              (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x)) =
            contr f.1.d (decTr (pOf f) (f.1.d 0) S i)
              (decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x) by
    obtain ⟨ρ₀, hρ₀⟩ := hv.rep
    exact ⟨(H ρ₀ hρ₀).1, fun ρ hρ => (H ρ hρ).2⟩
  intro ρ hρ
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hmL
  subst hm
  set dS := decTr (pOf f) (f.1.d 0) S with hdS
  set dT := decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.x with hdT
  set dT' := decVec (decFp (pOf f)) (shapeDim f.1.d rootShape) f.1.y with hdT'
  set Cs : Fin 3 → Matrix (Fin (f.1.d 1)) (Fin (f.1.d 2)) (ZMod (pOf f)) :=
    fun i => contr f.1.d (dS i) dT with hCs
  -- the stabilizer of the source
  set St : Set (Equiv.Perm (Fin f.1.m)) := {σ | ∃ h : f.1.H, h.1 = σ ∧ FixT ρ h dS Cs} with hSt
  -- the transporters of the degree-2 comparisons
  set Tw : FVec × FVec × FVec → Set (Equiv.Perm (Fin f.1.m)) := fun S' =>
    {σ | ∃ h : f.1.H, h.1 = σ ∧ MapT ρ h dS (decTr (pOf f) (f.1.d 0) S') Cs
      (fun i => contr f.1.d (decTr (pOf f) (f.1.d 0) S' i) dT')} with hTw
  have hspec : ∀ S', TransOutSpec f.1.H (Tw S') (alg2 (evalInst6 f.1 S S')) := by
    intro S'
    have hval := valid6 hf.ok.1 hs3 S S' 0 0 C
    obtain ⟨ch, hch⟩ := hval.base.2.2.cocycle ρ hρ
    have h1 := halg _ hval ρ hρ ch hch
    have h2 : Tw S' = (evalInst6 f.1 S S').base.Trans
        (decFp (evalInst6 f.1 S S').base.field.p) ρ ch := by
      ext σ
      refine Iff.trans ?_ (trans6_iff rfl S S' hch σ).symm
      exact exists_congr fun h => and_congr_right fun _ => (mapT_iff h S S').symm
    rw [h2]; exact h1
  -- the group of a nonempty answer is the stabilizer of the source
  have hgrp : ∀ S' u gs, alg2 (evalInst6 f.1 S S') = some (u, gs) →
      (∃ u', PermRep f.1.m u u' ∧ u' ∈ f.1.H) ∧
      ∃ gs' : List (Equiv.Perm (Fin f.1.m)), List.Forall₂ (PermRep f.1.m) gs gs' ∧
        (∀ g ∈ gs', g ∈ f.1.H) ∧ ∀ h, h ∈ Subgroup.closure {g | g ∈ gs'} ↔ h ∈ f.1.H ∧ h ∈ St := by
    intro S' u gs he
    have hsp := hspec S'
    rw [he] at hsp
    obtain ⟨u', hu', huH, ⟨h0, rfl, hmap⟩, gs', hgs', hgsH, hcl⟩ := hsp
    refine ⟨⟨_, hu', huH⟩, gs', hgs', hgsH, fun h => ?_⟩
    rw [hcl h]
    constructor
    · rintro ⟨hH, h1, rfl', h2⟩
      refine ⟨hH, ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = h0 * ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (coset_iffT ρ hmap _).1 h2
    · rintro ⟨hH, h1, rfl', h2⟩
      refine ⟨hH, h0 * ⟨h, hH⟩, rfl, ?_⟩
      have e : h1 = ⟨h, hH⟩ := Subtype.ext rfl'
      subst e
      exact (coset_iffT ρ hmap _).2 h2
  -- the generators of `K`
  have hmemA : ∀ x ∈ ansT2 alg2 f.1 S, ∃ S', alg2 (evalInst6 f.1 S S') = some x := fun x hx => by
    obtain ⟨S', -, hw⟩ := List.mem_filterMap.1 hx
    exact ⟨S', hw⟩
  have hgs0 : PermsOK f.1.m ((ansT2 alg2 f.1 S).headD ([], [])).2 ∧
      (∀ l ∈ ((ansT2 alg2 f.1 S).headD ([], [])).2, ∀ σ, PermRep f.1.m l σ → σ ∈ f.1.H) ∧
      ∀ σ ∈ genGroup f.1.m ((ansT2 alg2 f.1 S).headD ([], [])).2, σ ∈ St := by
    rcases hAe : ansT2 alg2 f.1 S with _ | ⟨⟨u, gs⟩, A'⟩
    · simp only [List.headD_nil]
      refine ⟨fun l hl => by simp at hl, fun l hl => by simp at hl, fun σ hσ => ?_⟩
      have : σ = 1 := by
        have : genGroup f.1.m ([] : List (List ℕ)) = ⊥ := by simp [genGroup]
        rw [this] at hσ; exact hσ
      subst this
      exact ⟨1, rfl, fixT_one ρ _ _⟩
    · simp only [List.headD_cons]
      obtain ⟨S', hw⟩ := hmemA (u, gs) (by rw [hAe]; exact List.mem_cons_self)
      obtain ⟨-, gs', hgs', hgsH, hcl⟩ := hgrp S' u gs hw
      refine ⟨permsOK_of_forall₂ hgs', fun l hl σ hσ => ?_, fun σ hσ => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        have := List.Forall₂.get hgs' hi (hgs'.length_eq ▸ hi)
        exact hgsH _ (List.getElem_mem _) |> fun h => (hσ.unique this) ▸ h
      · rw [← closure_eq_genGroup hgs'] at hσ
        exact ((hcl σ).1 hσ).2
  obtain ⟨hcm, hcg, hcl⟩ := compress_spec sgT_ok hgs0.1
  -- the head answer generates the stabilizer
  have hhead : (ansT2 alg2 f.1 S) ≠ [] → ∀ σ, σ ∈ f.1.H → σ ∈ St →
      σ ∈ genGroup f.1.m ((ansT2 alg2 f.1 S).headD ([], [])).2 := by
    intro hne σ hσH hσS
    rcases hAe : ansT2 alg2 f.1 S with _ | ⟨⟨u, gs⟩, A'⟩
    · exact absurd hAe hne
    · simp only [List.headD_cons]
      obtain ⟨S', hw⟩ := hmemA (u, gs) (by rw [hAe]; exact List.mem_cons_self)
      obtain ⟨-, gs', hgs', -, hcl'⟩ := hgrp S' u gs hw
      rw [← closure_eq_genGroup hgs']
      exact (hcl' σ).2 ⟨hσH, hσS⟩
  have hK : ∀ σ ∈ genGroup f.1.m (cosT2 alg2 f.1 S).2.2, σ ∈ St := by
    intro σ hσ
    exact hgs0.2.2 σ (by rw [← hcg]; exact hσ)
  refine ⟨⟨fun a ha => by simp [cosT2] at ha, fun _ => ?_, fun _ => ?_⟩, fun σ hσ => ?_⟩
  · refine ⟨fun u hu => ?_, fun l hl => hgs0.1 l (hcm l hl),
      fun l hl σ hσ => hgs0.2.1 l (hcm l hl) σ hσ, le_trans hcl (Nat.mul_le_mul hmL hmL),
      fun g hg => ?_⟩
    · simp only [cosT2, List.mem_map] at hu
      obtain ⟨⟨u', gs⟩, hx, rfl⟩ := hu
      obtain ⟨S', hw⟩ := hmemA _ hx
      exact (hgrp S' _ _ hw).1
    · obtain ⟨h0, rfl, hT⟩ := (trans_root hv hf.shape hf.P_nil hord hρ g).1 hg
      obtain ⟨S', hS'm, h1, h2, h3⟩ := triples_complete hb (actA ρ h0 (dS 0)) (actA ρ h0 (dS 1))
        (actA ρ h0 (dS 2))
      have hdec : decTr (pOf f) (f.1.d 0) S' = fun i => actA ρ h0 (dS i) := by
        funext i
        fin_cases i
        · exact h1
        · exact h2
        · exact h3
      have hgT : h0.1 ∈ Tw S' := ⟨h0, rfl, fun i => ⟨by rw [hdec], by
        rw [hdec]; exact (contr_actA ρ h0 hT (dS i)).symm⟩⟩
      have hsp := hspec S'
      rcases he : alg2 (evalInst6 f.1 S S') with _ | ⟨u, gs⟩
      · rw [he] at hsp
        exact absurd hgT (hsp _ h0.2)
      · have hmem : (u, gs) ∈ ansT2 alg2 f.1 S := List.mem_filterMap.2 ⟨S', hS'm, he⟩
        rw [he] at hsp
        obtain ⟨u', hu', -, ⟨h1', rfl, hmap1⟩, -⟩ := hsp
        refine ⟨u, List.mem_map.2 ⟨(u, gs), hmem, rfl⟩, h1'.1, hu', ?_⟩
        rw [show cosT2 alg2 f.1 S = (none, (ansT2 alg2 f.1 S).map Prod.fst,
          compress sgT f.1.m ((ansT2 alg2 f.1 S).headD ([], [])).2) from rfl]
        dsimp only
        rw [hcg]
        refine hhead (List.ne_nil_of_mem hmem) _ (f.1.H.mul_mem (f.1.H.inv_mem h1'.2) h0.2) ?_
        refine ⟨h1'⁻¹ * h0, rfl, ?_⟩
        have hh : h1' * (h1'⁻¹ * h0) = h0 := by group
        refine (coset_iffT ρ hmap1 (h1'⁻¹ * h0)).1 ?_
        rw [hh]
        exact fun i => ⟨by rw [hdec], by rw [hdec]; exact (contr_actA ρ h0 hT (dS i)).symm⟩
  · -- the half order
    obtain ⟨i, hi⟩ := hS
    obtain ⟨σ, hσ⟩ : ∃ σ : f.1.H, actA ρ σ (dS i) ≠ dS i :=
      not_forall.1 fun hc => hi (hnf ρ hρ (dS i) hc)
    refine two_mul_imgCard_le hf.ok _ ⟨σ, fun τ hτ he => ?_⟩
    obtain ⟨τ', hτ', hτa⟩ := hK τ.1 hτ
    have e1 : τ' = τ := Subtype.ext hτ'
    subst e1
    have e2 := hfac ρ hρ τ' σ he
    apply hσ
    calc actA ρ σ (dS i) = actA ρ τ' (dS i) := congrArg (fun M => M⁻¹ᵀ *ᵥ dS i) e2.symm
      _ = dS i := (hτa i).1
  · obtain ⟨h, hh, hfix⟩ := hK σ hσ
    exact ⟨h, hh, fun i => hfix i⟩

end GroupIso.W14T23
