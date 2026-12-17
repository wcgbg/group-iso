import GroupIso.Deg2.Alg3.Child2

/-!
# The children of step R3: the quotient child

`rewrite:common-algorithm` (steps R3(c) and R3(d)(1) of `rewrite:common-algorithm`): the quotient child
`qsAlg` for a coset representative `r ∈ H` is a valid call with group `⟨gA⟩`, its transporter
contains every `h ∈ ⟨gA⟩` with `r h ∈ Trans`, its dimension is `dim pr_A(N) - dim pr_A(P)`
(independent of `r`), and `b' + (b_i - |A|) ≤ b`, `v' ≤ v` (`quot_ok`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

/-- **The hypotheses of `sel_children`** (`rewrite:step-evaluate`). -/
structure SelHyp (R : RootPar) (f : CallSt) (i : ℕ) (A : List (ℕ × ℕ)) (gA : List (List ℕ)) :
    Prop where
  pre : Pre f R
  i_lt : i < R.r
  A_sub : ∀ l ∈ A, l ∈ lblSet f i
  A_nodup : A.Nodup
  gA_perm : PermsOK R.m gA
  gA_mem : ∀ l ∈ gA, ∀ σ, PermRep R.m l σ → σ ∈ grp f R.m
  gA_len : gA.length ≤ R.L * R.L
  stab : StabIn f R i A gA

theorem genGroup_le_m {m m' : ℕ} (hm : m = m') {gs gA : List (List ℕ)}
    (h : ∀ l ∈ gs, ∀ σ, PermRep m' l σ → σ ∈ genGroup m' gA) : genGroup m gs ≤ genGroup m gA := by
  subst hm; exact genGroup_le h

variable {R : RootPar} {f : CallSt} {i : ℕ} {A : List (ℕ × ℕ)} {gA : List (List ℕ)}
  {memb : PermGrp × List ℕ → Option SLP}

/-- The restriction to `⟨gA⟩`: a valid fibre call with stable blocks for `A`. -/
theorem g1_ok (hmemb : MembOK' memb) (hS : SelHyp R f i A gA) {rl : List ℕ}
    {r' : Equiv.Perm (Fin R.m)} (hrl : PermRep R.m rl r') (hr' : r' ∈ grp f R.m) :
    FibOK R f (nbOf f) rl gA (g1Of memb f gA rl) ∧ LblHyp R (g1Of memb f gA rl) i A := by
  have hFH := fibHyp_g1 hS.pre hrl hr' hS.gA_perm hS.gA_mem hS.gA_len
  have hFO := fibCall_ok hmemb hS.pre hFH
  have hle : (g1Of memb f gA rl).1.H ≤ f.1.H := genGroup_le_m hS.pre.m_eq hS.gA_mem
  refine ⟨hFO, hFO.pre, hS.i_lt, hS.A_sub, hS.A_nodup, ?_⟩
  refine blkStab_A (hle := hle) hS.A_sub hS.stab (fun h hh => hh) ?_
  intro ρ' hρ'
  obtain ⟨ρ, hρ, he⟩ := rep_fibCall hmemb hS.pre hFH hρ'
  exact ⟨ρ, hρ, fun μ h => he μ h (hle h.2)⟩

/-- The image of a quotient has at most its dimension. -/
theorem map_sub_le {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (pr : V →ₗ[K] W) {P N : Submodule K V} (hPN : P ≤ N) :
    Module.finrank K (N.map pr) - Module.finrank K (P.map pr) ≤
      Module.finrank K N - Module.finrank K P := by
  have h1 := rn_map pr N
  have h2 := rn_map pr P
  have h3 : Module.finrank K ↥(P ⊓ LinearMap.ker pr) ≤ Module.finrank K ↥(N ⊓ LinearMap.ker pr) :=
    Submodule.finrank_mono (inf_le_inf_right _ hPN)
  omega

/-- **The dimension of the quotient child**: `dim pr_A(N) - dim pr_A(P)`, independent of the
coset representative. -/
theorem mOf_qs (hmemb : MembOK' memb) (hS : SelHyp R f i A gA) {rl : List ℕ}
    {r' : Equiv.Perm (Fin R.m)} (hrl : PermRep R.m rl r') (hr' : r' ∈ grp f R.m) :
    mOf (qsAlg memb R.r (f, (i, A, gA), rl)) =
      Module.finrank (ZMod R.p) ((f.1.Nsp (decFp R.p)).map (prLbl R f i A)) -
        Module.finrank (ZMod R.p) ((f.1.Psp (decFp R.p)).map (prLbl R f i A)) := by
  obtain ⟨hFO, -⟩ := g1_ok hmemb hS hrl hr'
  show mOf (lblCall R.r (g1Of memb f gA rl) i A) = _
  rw [lblCall_mOf hFO.pre]
  have hN : (g1Of memb f gA rl).1.Nsp (decFp R.p) = f.1.Nsp (decFp R.p) := nbOf_span hS.pre
  have hpr : prLbl R (g1Of memb f gA rl) i A = prLbl R f i A := prLbl_fibCall _ _ _ _
  rw [hN, hpr]
  rfl

/-- **The quotient child** (`rewrite:common-algorithm`). -/
theorem quot_ok (hmemb : MembOK' memb) (hB : R.Bounds) (hS : SelHyp R f i A gA) {rl : List ℕ}
    {r' : Equiv.Perm (Fin R.m)} (hrl : PermRep R.m rl r') (hr' : r' ∈ grp f R.m) :
    Pre (qsAlg memb R.r (f, (i, A, gA), rl)) R ∧
      grp (qsAlg memb R.r (f, (i, A, gA), rl)) R.m = genGroup R.m gA ∧
      (∀ h ∈ genGroup R.m gA, r' * h ∈ tr f R.m → h ∈ tr (qsAlg memb R.r (f, (i, A, gA), rl)) R.m) ∧
      mOf (qsAlg memb R.r (f, (i, A, gA), rl)) ≤ mOf f ∧
      bnum (qsAlg memb R.r (f, (i, A, gA), rl)) + (bAt f i - A.length) ≤ bnum f ∧
      vOf (qsAlg memb R.r (f, (i, A, gA), rl)) ≤ vOf f := by
  obtain ⟨hFO, hLH⟩ := g1_ok hmemb hS hrl hr'
  have hpre := lblCall_pre hB hLH
  have : Fact R.p.Prime := ⟨hS.pre.prime⟩
  refine ⟨hpre, hFO.grp_eq, fun h hh hrh => ?_, ?_, ?_, ?_⟩
  · have h1 : h ∈ tr (g1Of memb f gA rl) R.m := by rw [hFO.tr_eq r' hrl]; exact ⟨hh, hrh⟩
    exact (lblCall_tr hLH hpre).1 h1
  · rw [mOf_qs hmemb hS hrl hr', mOf_eq' hS.pre]
    exact map_sub_le _ hS.pre.valid.P_le_N
  · have := lblCall_bnum hLH
    rw [hFO.b_eq] at this
    exact this
  · have := lblCall_vOf hLH
    rw [hFO.v_eq] at this
    exact this

end GroupIso.Deg2.Alg3
