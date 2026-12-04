import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.ExitI
import GroupIso.ThreeTensor.TTI2.Deep.W15Alt.Solve

/-!
# Step G7: the parameter comparison of `tensor:affine-parameter-separation`

Every original solution matches the parameters. An empty parameter answer gives emptiness. For a nonempty answer `uK`, continue the original affine comparison in this single coset. Failure of direct test (ii) makes `K` proper (`tensor:affine-parameter-separation`).

Transported to `J(Z)` by the isomorphism `J̄ : 𝒮/ker 𝒥 → J(Z)`, the parameters are
`a = J̄(s(x))`, `b = J̄(s(y))`, and the parameter comparison is the comparison `callP g a b`
inside `J(Z)` (translations `c_h`, source `a`, target `b`). For a call `g` with `N = Z`, an
invariant `J(Z)` containing every translation, and parameters with the laws of
`tensor:affine-parameter-separation` (`ParamG`):

* `tinv_callP`, `callP_lifts`, `callP_pts`: the parameter comparison satisfies the invariant, and
  its translation lifts and points lie in `J(Z)` (the hypotheses of `jz_transporter`);
* `tr_sub_callP`: every solution of `g` solves the parameter comparison (`tensor:affine-parameter-separation`);
* `stab_callP`: the group `K` of a nonempty parameter answer `u K` fixes `a` (`K` is the source
  stabilizer `Stab_{H,β}(s(x))`, `tensor:affine-parameter-separation`);
* `param_half`: if the direct test (ii) of `tensor:affine-direct-exits` has failed, some element of
  `H` acts on the original spaces differently from every element of `K`. Indeed, if `K` met every
  fibre of the action on the original spaces, then (the actions on the arguments and the
  translations factoring through it) every `h ∈ H` would fix `a`, and `-a` would solve the system
  `(ρ_s - I) b = c_s` of the direct test (`tensor:affine-parameter-separation`);
* `paramOut_ok`: the outcome `paramOut` of a correct parameter answer is correct (emptiness, or
  the single candidate coset `u K` with `|K| ≤ |H|/2` on the original spaces) and has the charge
  of the paper (at most one candidate coset, `tensor:affine-reduction`, `tensor:G7-proof`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W15Alt

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr pOf instM L_mul L_one closure_eq_genGroup
  permsOK_of_forall₂)
open GroupIso.Deg2.Alg2 (xlen_eq')
open GroupIso.Deg2.Alg2.FpA (normVecP decVec_normVecP wellFormed_normVecP)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (origRep imgCard origCard)
open GroupIso.W11DeepT (TCore CoreOK CoverOK locOf locT planT two_mul_imgCard_le)
open GroupIso.W12G7 (withPts exitC solC ArgFactor3 TransFactor)
open GroupIso.W14G7P (AltOut AltOK G7Charge)

variable {R : TRoot}

/-- **The scalar pairing parameters at a call `g`** (`ParamOK` at a general call): a domain
`Ω ∋ x, y` preserved by every `ρ_h` and by addition of `J(Z)`, and `π = J̄ ∘ s : Ω → J(Z)` with
`π(ρ_h t) = ρ_h π(t)` and `π(t + j) = π(t) + j`, such that `a`, `b` represent `π(x)`, `π(y)`. -/
def ParamG (C : ℕ) (g : CallSt) (a b : FVec) : Prop :=
  ∃ (Ω : Set (Fin g.1.D → ZMod (pOf g)))
    (π : (Fin g.1.D → ZMod (pOf g)) → Fin g.1.D → ZMod (pOf g)),
    decVec (decFp (pOf g)) g.1.D g.1.x ∈ Ω ∧ decVec (decFp (pOf g)) g.1.D g.1.y ∈ Ω ∧
    (∀ ρ, g.1.RepOK (decFp (pOf g)) ρ → ∀ h, ∀ t ∈ Ω,
      (g.1.L ρ h) *ᵥ t ∈ Ω ∧ π ((g.1.L ρ h) *ᵥ t) = (g.1.L ρ h) *ᵥ π t) ∧
    (∀ j ∈ jz C g, ∀ t ∈ Ω, t + j ∈ Ω ∧ π (t + j) = π t + j) ∧
    (∀ t ∈ Ω, π t ∈ jz C g) ∧
    decVec (decFp (pOf g)) g.1.D a = π (decVec (decFp (pOf g)) g.1.D g.1.x) ∧
    decVec (decFp (pOf g)) g.1.D b = π (decVec (decFp (pOf g)) g.1.D g.1.y)

section Param

variable {C : ℕ} {g : CallSt} (hg : TInv R g) (hN : g.1.Nsp (decFp (pOf g)) = ⊤)
include hg

/-- The normalized parameters decode to the parameters. -/
theorem decVec_norm (a : FVec) :
    decVec (decFp (pOf g)) g.1.D (normVecP g.1.field.p g.1.x.length a) =
      decVec (decFp (pOf g)) g.1.D a := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  rw [xlen_eq' hg.ok.1.2.2]; exact decVec_normVecP _ _

include hN

/-- **The parameter comparison satisfies the invariant.** -/
theorem tinv_callP (a b : FVec) : TInv R (callP g a b) := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  have hdeg : g.1.field.deg = 1 := by rw [hg.ok.1.2.1]; rfl
  have hD := xlen_eq' hv
  refine tinv_withPts hg hN (fun v hv' => ?_) ?_ ?_ hg.c_le fun ρ hρ => ?_
  · have := hv.vecs_wf v (by simp [hv']); rwa [hdeg] at this
  · rw [hD]; exact wellFormed_normVecP _ _
  · rw [hD]; exact wellFormed_normVecP _ _
  · obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    exact ⟨ch, hch⟩

omit hg hN in
/-- **The translation lifts of the parameter comparison lie in `J(Z)`**: they are those of the
call. -/
theorem callP_lifts
    (hJc : ∀ ρ, g.1.RepOK (decFp (pOf g)) ρ → ∀ ch, g.1.CocycleOK (decFp (pOf g)) ρ ch →
      ∀ h, ch h ∈ jz C g) (a b : FVec) :
    ∀ ρ, g.1.RepOK (decFp (pOf g)) ρ → ∀ ch,
      (callP g a b).1.CocycleOK (decFp (pOf g)) ρ ch → ∀ h, ch h ∈ jz C g :=
  fun ρ hρ ch hch h => hJc ρ hρ ch hch h

/-- **Every solution of the call solves the parameter comparison** (`tensor:affine-parameter-separation`). -/
theorem tr_sub_callP
    (hJc : ∀ ρ, g.1.RepOK (decFp (pOf g)) ρ → ∀ ch, g.1.CocycleOK (decFp (pOf g)) ρ ch →
      ∀ h, ch h ∈ jz C g) {a b : FVec} (hpar : ParamG C g a b) :
    tr g R.m ⊆ tr (callP g a b) R.m := by
  obtain ⟨Ω, π, hxΩ, hyΩ, hρΩ, hJΩ, -, ha, hb⟩ := hpar
  have hm : g.1.m = R.m := hg.ok.2
  obtain ⟨ρ, hρ⟩ := hg.ok.1.2.2.rep
  obtain ⟨ch, hch⟩ := hg.ok.1.2.2.cocycle ρ hρ
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  intro σ hσ
  obtain ⟨h, rfl, he⟩ := (mem_tr_iff hg hρ hch σ).1 hσ
  refine (mem_tr_iff (tinv_callP hg hN a b) (ρ := ρ) hρ (ch := ch) hch h.1).2 ⟨h, rfl, ?_⟩
  show g.1.L ρ h *ᵥ decVec (decFp (pOf g)) g.1.D (normVecP g.1.field.p g.1.x.length a) + ch h =
    decVec (decFp (pOf g)) g.1.D (normVecP g.1.field.p g.1.x.length b)
  rw [decVec_norm hg, decVec_norm hg, ha, hb, ← he]
  have hLx := (hρΩ ρ hρ h _ hxΩ)
  rw [(hJΩ (ch h) (hJc ρ hρ ch hch h) _ hLx.1).2, hLx.2]

end Param

/-! ### The group of a nonempty parameter answer -/

section Stab

variable {C : ℕ} {g : CallSt} {RL : ℕ} (hg : TInv ⟨g.1.m, RL⟩ g)
  (hN : g.1.Nsp (decFp (pOf g)) = ⊤)
include hg hN

/-- **The group `K` of a nonempty parameter answer `u K` fixes the source parameter** (`tensor:affine-parameter-separation`: `K = Stab_{H,β}(s(x))`): `ρ_τ(a) + ĉ_τ = a` for `τ ∈ K`. -/
theorem stab_callP {a b : FVec} {u : List ℕ} {gs : List (List ℕ)}
    (ho : PostT ⟨g.1.m, RL⟩ (callP g a b) (some (u, gs)))
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {ch : g.1.H → Fin g.1.D → ZMod (pOf g)}
    (hch : g.1.CocycleOK (decFp (pOf g)) ρ ch) (τ : g.1.H) (hτ : τ.1 ∈ genGroup g.1.m gs) :
    g.1.L ρ τ *ᵥ decVec (decFp (pOf g)) g.1.D a + ch τ = decVec (decFp (pOf g)) g.1.D a := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hPb : g.1.Psp (decFp (pOf g)) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hg.P_nil _
  have hmul : ∀ x y, ch (x * y) = ch x + g.1.L ρ x *ᵥ ch y := by
    intro x y
    have := hch.2.1 x y
    rwa [hPb, Submodule.mem_bot, sub_eq_zero] at this
  obtain ⟨⟨w', -, hwH, hwT, gs', hgs', -, hcl⟩, -⟩ := ho
  have hgP := tinv_callP hg hN a b
  have hτ' : τ.1 ∈ Subgroup.closure {x | x ∈ gs'} := by rw [closure_eq_genGroup hgs']; exact hτ
  obtain ⟨-, hwτ⟩ := (hcl τ.1).1 hτ'
  obtain ⟨⟨h0, hhH⟩, rfl, he⟩ := (mem_tr_iff hgP (ρ := ρ) hρ (ch := ch) hch w').1 hwT
  obtain ⟨⟨k, hkH⟩, hk, hke⟩ := (mem_tr_iff hgP (ρ := ρ) hρ (ch := ch) hch _).1 hwτ
  dsimp only at hk
  subst hk
  change g.1.L ρ (⟨h0, hhH⟩ * τ) *ᵥ
    decVec (decFp (pOf g)) g.1.D (normVecP g.1.field.p g.1.x.length a) +
    ch (⟨h0, hhH⟩ * τ) = decVec (decFp (pOf g)) g.1.D (normVecP g.1.field.p g.1.x.length b) at hke
  change g.1.L ρ ⟨h0, hhH⟩ *ᵥ decVec (decFp (pOf g)) g.1.D (normVecP g.1.field.p g.1.x.length a) +
    ch ⟨h0, hhH⟩ = decVec (decFp (pOf g)) g.1.D (normVecP g.1.field.p g.1.x.length b) at he
  set h : g.1.H := ⟨h0, hhH⟩
  rw [decVec_norm hg] at hke he
  set va := decVec (decFp (pOf g)) g.1.D a
  rw [hmul, L_mul g.1 ρ rfl, ← mulVec_mulVec, ← he] at hke
  have e : g.1.L ρ h *ᵥ (g.1.L ρ τ *ᵥ va + ch τ - va) = 0 := by
    rw [mulVec_sub, mulVec_add]
    linear_combination hke
  have e' := congrArg (fun v => g.1.L ρ h⁻¹ *ᵥ v) e
  simp only [mulVec_mulVec, ← L_mul g.1 ρ rfl, inv_mul_cancel, L_one g.1 ρ rfl, one_mulVec,
    mulVec_zero] at e'
  exact sub_eq_zero.1 e'

/-- **The parameter answer has a proper image on the original spaces** once the direct test (ii)
has failed (`tensor:affine-parameter-separation`; `TransFactor`, `ArgFactor3`): some `σ ∈ H` acts on the original
spaces differently from every element of `K`. -/
theorem param_half (hA : ArgFactor3 ⟨g.1.m, RL⟩ g) (hT : TransFactor ⟨g.1.m, RL⟩ g)
    (hx : exitC g = none) {a b : FVec} {u : List ℕ} {gs : List (List ℕ)}
    (ho : PostT ⟨g.1.m, RL⟩ (callP g a b) (some (u, gs))) :
    ∃ σ : grp g g.1.m, ∀ τ : grp g g.1.m, τ.1 ∈ genGroup g.1.m gs →
      origRep ⟨g.1.m, RL⟩ g τ ≠ origRep ⟨g.1.m, RL⟩ g σ := by
  have : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hv : g.1.ValidOver (decFp (pOf g)) 3 := hg.ok.1.2.2
  have hPb : g.1.Psp (decFp (pOf g)) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hg.P_nil _
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  by_contra hcon
  push Not at hcon
  set va := decVec (decFp (pOf g)) g.1.D a
  have hfix : ∀ σ : g.1.H, g.1.L ρ σ *ᵥ va + ch σ = va := by
    intro σ
    obtain ⟨τ, hτK, hτσ⟩ := hcon σ
    have hL : g.1.L ρ τ = g.1.L ρ σ := by
      show shapeMat _ _ _ g.1.shape = shapeMat _ _ _ g.1.shape
      rw [hg.shape]
      exact GroupIso.W4Deep.shapeMat_root_congr _ _ fun i hi => hA ρ hρ τ σ hτσ i hi
    have hc : ch τ = ch σ := by
      have := hT ρ hρ ch hch τ σ hτσ
      change ch τ - ch σ ∈ g.1.Psp (decFp (pOf g)) at this
      rw [hPb, Submodule.mem_bot, sub_eq_zero] at this
      exact this
    rw [← hL, ← hc]
    exact stab_callP hg hN ho hρ hch τ hτK
  have hsol := solC_ne_none hv rfl hg.P_nil hρ hch (-va) fun h => by
    rw [mulVec_neg, neg_sub_neg, sub_eq_iff_eq_add, add_comm]
    exact (hfix h).symm
  exact hsol (Option.map_eq_none_iff.1 hx)

end Stab

/-! ### The outcome of the parameter comparison -/

/-- **The outcome of a correct parameter answer is correct and has the charge of the paper**
(`tensor:affine-reduction`, `tensor:G7-proof`): emptiness for an empty answer; for an answer `u K`, the
single candidate coset `u K`, which covers the transporter (`tr_sub_callP`) and has `|K| ≤ |H|/2`
on the original spaces (`param_half`). -/
theorem paramOut_ok {C : ℕ} {g : CallSt} (hg : TInv R g) (hN : g.1.Nsp (decFp (pOf g)) = ⊤)
    (hJc : ∀ ρ, g.1.RepOK (decFp (pOf g)) ρ → ∀ ch, g.1.CocycleOK (decFp (pOf g)) ρ ch →
      ∀ h, ch h ∈ jz C g)
    (hA : ArgFactor3 R g) (hT : TransFactor R g) (hx : exitC g = none) {a b : FVec}
    (hpar : ParamG C g a b) {o : GroupIso.TransOut} (ho : PostT R (callP g a b) o) :
    AltOK R g (paramOut o) ∧ ((paramOut o).1 = none → G7Charge C g (locOf g (paramOut o).2)) := by
  have hsub := tr_sub_callP hg hN hJc hpar
  have hm : g.1.m = R.m := hg.ok.2
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  rcases o with _ | ⟨u, gs⟩
  · refine ⟨⟨fun g' h => by simp [paramOut, emptyOut] at h, fun _ => ⟨fun a ha => ?_,
      fun h => by simp [paramOut, emptyOut] at h, fun h => by simp [paramOut, emptyOut] at h⟩⟩,
      fun _ pl hpl => by simp [paramOut, emptyOut, locOf] at hpl⟩
    simp only [paramOut, emptyOut, Option.some.injEq] at ha
    subst ha
    exact ⟨fun σ hσ hσT => ho.1 σ hσ (hsub hσT), fun w gs h => by simp at h⟩
  · obtain ⟨⟨w', hw', hwH, hwT, gs', hgs', hgsH, hcl⟩, hlen⟩ := ho
    have hcov : CoverOK ⟨g.1.m, RL⟩ g [u] gs := by
      refine ⟨fun u' hu' => ?_, permsOK_of_forall₂ hgs', fun l hl σ hσ => ?_,
        hlen u gs rfl, fun σ hσ => ⟨u, List.mem_singleton_self _, w', hw', ?_⟩⟩
      · rw [List.mem_singleton.1 hu']; exact ⟨w', hw', hwH⟩
      · obtain ⟨σ', hσ', hR⟩ := GroupIso.Deg2.Alg2.forall₂_left_mem hgs' hl
        rw [← hR.unique hσ]
        exact hgsH σ' hσ'
      · rw [← closure_eq_genGroup hgs', hcl]
        refine ⟨mul_mem (inv_mem hwH) (GroupIso.ThreeTensor.TTI.tr_subsetT hg.ok hσ), ?_⟩
        rw [mul_inv_cancel_left]
        exact hsub hσ
    refine ⟨⟨fun g' h => by simp [paramOut] at h, fun _ => ⟨fun a ha => by simp [paramOut] at ha,
      fun _ => hcov, fun _ => ?_⟩⟩, fun _ pl hpl => ?_⟩
    · exact two_mul_imgCard_le hg.ok _
        (param_half hg hN hA hT hx ⟨⟨w', hw', hwH, hwT, gs', hgs', hgsH, hcl⟩, hlen⟩)
    · left
      simp only [paramOut, locOf, Option.elim_none, locT, List.length_singleton] at hpl
      simp only [one_ne_zero, ↓reduceIte, Option.some.injEq] at hpl
      subst hpl
      simp [planT]

end GroupIso.W15Alt
