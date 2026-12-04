import GroupIso.Deg2.Alg2.Fibre
import GroupIso.Deg2.R4.Core

/-!
# The call of a coset of the classical core

`rewrite:step-local` (steps R4(b)–(c) of `rewrite:common-algorithm`: for each coset of `D` in `J`,
normalize the target by the inverse affine action of its representative), `quadratic:step-classical` (Step L2
of `quadratic:completion`) and `transport:fiber`. For a coset representative `u ∈ H`
and generators `gs` of a subgroup `H_D ≤ H`, the call restricted to `H_D` with source `0`, target
`α_{u⁻¹}(y) - x` and translations `β_k = α_k(x) - x` is the fibre call of `transport:fiber` on the
whole quotient `N/P` (`Alg2.fibCall`, with a basis of `N`). Its transporter is
`{k ∈ H_D : u k ∈ Trans(f)}`, and it is a classical core call when `H_D` is a classical core.

* `nBasis f`: a basis of `N`, by Gaussian elimination.
* `resCall memb (f, u, gs)`: the restricted call.
* `subOK_nBasis`, `fibHyp_nBasis`: the hypotheses of the fibre call hold.
* `coreGrp_resCall`: the restricted call is a classical core call (`CoreGrp`) when `⟨gs⟩` is a
  classical core of `f` (`CoreSub`).
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 Turing.MultiTapeTM

/-- A basis of `N`, by Gaussian elimination over `F_p`. -/
def nBasis (f : CallSt) : List FVec := FpLA.spanBasis (cpOf f) (cxOf f).length (cNOf f)

/-- **The call restricted to a coset of `⟨gs⟩`** (`rewrite:step-local`): the fibre call of
`transport:fiber` on the whole quotient, with group `⟨gs⟩` and the coset representative `u`. -/
def resCall (memb : PermGrp × List ℕ → Option SLP) (x : CallSt × List ℕ × List (List ℕ)) :
    CallSt :=
  fibCall memb (x.1, nBasis x.1, (x.2.1, x.2.2))

/-- The encoding of the inputs `(f, u, gs)` of `resCall`. -/
noncomputable abbrev encResIn : CallSt × List ℕ × List (List ℕ) ↪ List Bool :=
  encPair encCallSt (encPair encPermL encPermLs)

theorem nBasis_polyTime : ComputableInPolyTime nBasis encCallSt (encList QTMTInst.encFVec) := by
  have h := FpLA.spanBasis_polyTime
  have := cpOf_polyTime
  have := cxOf_polyTime
  have := cNOf_polyTime
  unfold nBasis
  polytime

theorem resCall_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc)) :
    ComputableInPolyTime (resCall memb) encResIn encCallSt := by
  have h := fibCall_polyTime hmembPT
  have hb := nBasis_polyTime
  have h1 : ComputableInPolyTime (fun x : CallSt × List ℕ × List (List ℕ) =>
      (x.1, nBasis x.1, (x.2.1, x.2.2))) encResIn encFibIn := by
    clear h hmembPT; polytime
  exact h.comp h1

variable {R : RootPar} {f : CallSt}

/-- `N` is an invariant intermediate subspace, spanned by `nBasis f`. -/
theorem subOK_nBasis (hf : Pre f R) : SubOK R f (nBasis f) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hv := hf.valid
  have : Fact R.p.Prime := ⟨hf.prime⟩
  set I : QTMTInst := ⟨⟨R.p, [0, 1]⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩ with hIdef
  have hx : x.length = I.D := (hv.vecs_wf x (List.mem_append_right _ (List.mem_cons_self ..))).1
  have hnb : nBasis (I, bk) = FpLA.spanBasis R.p I.D N := by
    show FpLA.spanBasis R.p x.length N = _
    rw [hx]
  have hspan : spanZ R (I, bk) (nBasis (I, bk)) = I.Nsp (decFp R.p) := by
    rw [hnb]
    exact FpLA.spanBasis_span (p := R.p) I.D N
  refine ⟨?_, ?_, ?_, hspan.le, ?_⟩
  · rw [hnb]
    exact FpLA.spanBasis_wellFormed (p := R.p) I.D N
  · rw [hnb]
    have hli := FpLA.spanBasis_linearIndependent (p := R.p) I.D N
    have := hli.fintype_card_le_finrank
    simpa using this
  · rw [hspan]; exact hv.P_le_N
  · intro ρ hρ h
    rw [hspan]
    exact (hv.invariant ρ hρ h).1

/-- `N` lies in the span of `nBasis f`, read in the coordinates of `tr`. -/
theorem mem_span_nBasis (hf : Pre f R) {v : Fin (instM f R.m).D → ZMod (pOf f)}
    (hv : v ∈ (instM f R.m).Nsp (decFp (pOf f))) :
    v ∈ spanVecs (decFp (pOf f)) (instM f R.m).D (nBasis f) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  have hval := hf.valid
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hx : x.length = QTMTInst.D ⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y,
      bud⟩ := (hval.vecs_wf x (List.mem_append_right _ (List.mem_cons_self ..))).1
  have key := FpLA.spanBasis_span (p := R.p) (QTMTInst.D ⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps,
    shape, P, N, c, x, y, bud⟩) N
  have e : nBasis (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk) =
      FpLA.spanBasis R.p (QTMTInst.D ⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y,
        bud⟩) N := by
    rw [← hx]; rfl
  rw [e]
  erw [key]
  exact hv

/-- **The hypotheses of the fibre call on the whole quotient** (`rewrite:step-local`): for `u ∈ H`
and listed `gs ⊆ H`, the conditions modulo `N` are empty. -/
theorem fibHyp_nBasis (hf : Pre f R) {u : List ℕ} {gs : List (List ℕ)}
    (hu : ∃ σ, PermRep R.m u σ ∧ σ ∈ grp f R.m) (hgs : PermsOK R.m gs)
    (hgsH : ∀ l ∈ gs, ∀ σ, PermRep R.m l σ → σ ∈ grp f R.m) (hlen : gs.length ≤ R.L * R.L) :
    FibHyp R f (nBasis f) u gs := by
  have hv := pre_validM hf
  have hLx : ∀ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ → ∀ h,
      ((instM f R.m).L ρ h).mulVec (decVec (decFp (pOf f)) (instM f R.m).D f.1.x) ∈
        (instM f R.m).Nsp (decFp (pOf f)) := fun ρ hρ h => by
    have := (hv.invariant ρ hρ h).1 (Submodule.mem_map_of_mem hv.x_mem)
    rwa [Matrix.toLin'_apply] at this
  refine ⟨subOK_nBasis hf, hu, hgs, hgsH, hlen, fun ρ ch hρ hch h _ => ?_,
    fun ρ ch hρ hch h _ => ?_⟩
  · exact mem_span_nBasis hf (Submodule.sub_mem _
      (Submodule.add_mem _ (hLx ρ hρ h) (hch.1 h)) hv.y_mem)
  · exact mem_span_nBasis hf (Submodule.sub_mem _
      (Submodule.add_mem _ (hLx ρ hρ h) (hch.1 h)) hv.x_mem)

/-- **The restricted call is a classical core call** (`rewrite:step-local`): the representations
of the restricted call are the restrictions to `⟨gs⟩` of those of `f`, so a classical core
`⟨gs⟩` of `f` (`CoreSub`) gives a classical core call (`CoreGrp`). -/
theorem coreGrp_resCall {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
    (hf : Pre f R) {u : List ℕ} {gs : List (List ℕ)} (hF : FibHyp R f (nBasis f) u gs)
    (hcore : CoreSub R f gs) : CoreGrp R (resCall memb (f, u, gs)) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  have : Fact R.p.Prime := ⟨hf.prime⟩
  set I : QTMTInst := ⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩ with hIdef
  have hv : I.ValidOver (decFp R.p) R.r := hf.valid
  have hIf : I.field = FieldPres.prime R.p := rfl
  have hFI : FibIn I R.p (nBasis (I, bk)) u gs := ⟨hF.sub.wf, hF.sub.P_le, hF.sub.le_N,
    hF.sub.inv, hF.a_mem, hF.gs_perm, hF.gs_mem, hF.a_mod, hF.gs_mod⟩
  set J := fibInst memb I (nBasis (I, bk)) u gs with hJdef
  have hle : J.H ≤ I.H := fibInst_H_le hFI
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hρJ := resRep_ok hv hIf hmemb hFI hρ
  show ∀ ρ', J.RepOK (decFp R.p) ρ' → _
  intro ρ' hρ'
  have hrep : ρ' = resRep hle ρ := rep_unique hρ' hρJ
  subst hrep
  obtain ⟨haux, cp, π, hcp, hst, hrange, hnat⟩ := hcore ρ hρ
  have hk : ∀ i, kindOf (J, bk) i = kindOf (I, bk) i := fun _ => rfl
  have hact : ∀ h, actImage (J, bk) R (resRep hle ρ) h = actImage (I, bk) R ρ (inclHom hle h) := by
    intro h
    funext i
    show (if kindOf (J, bk) i = 0 then (resRep hle ρ i).toHomUnits else 1) h =
      (if kindOf (I, bk) i = 0 then (ρ i).toHomUnits else 1) (inclHom hle h)
    by_cases hki : kindOf (I, bk) i = 0
    · rw [ite_eq_left hki, ite_eq_left ((hk i).trans hki)]; rfl
    · rw [ite_eq_right hki, ite_eq_right (fun e => hki ((hk i).symm.trans e))]; rfl
  have haux' : ∀ h, auxImage (J, bk) R (resRep hle ρ) h = auxImage (I, bk) R ρ (inclHom hle h) := by
    intro h
    funext i
    show (if kindOf (J, bk) i = 1 then (resRep hle ρ i).toHomUnits else 1) h =
      (if kindOf (I, bk) i = 1 then (ρ i).toHomUnits else 1) (inclHom hle h)
    by_cases hki : kindOf (I, bk) i = 1
    · rw [ite_eq_left hki, ite_eq_left ((hk i).trans hki)]; rfl
    · rw [ite_eq_right hki, ite_eq_right (fun e => hki ((hk i).symm.trans e))]; rfl
  refine ⟨fun h => (haux' h).trans (haux _ h.2), cp, π, hcp, hst, ?_, hnat⟩
  refine Eq.trans hrange ?_
  ext a
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨⟨g.1, hg⟩, hact ⟨g.1, hg⟩⟩
  · rintro ⟨h, rfl⟩
    exact ⟨inclHom hle h, h.2, (hact h).symm⟩

end GroupIso.Deg2.R4
