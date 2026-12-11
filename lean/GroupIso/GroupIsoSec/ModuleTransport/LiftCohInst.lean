import GroupIso.GroupIsoSec.ModuleTransport.LiftCohSem

/-!
# The liftable triples by `group:h1-transport`: correctness and polynomial time

`group:lifting-the-triples`, in the proof of `group:module-transport`: "the liftable triples form exactly
`h₀ Trans_Δ([z], h₀⁻¹ [z'])`. Compute this transporter by Theorem `group:h1-transport` on
`X = U ⊗ V^*`, whose two arguments have total dimension `a`."

The instance `liftInst` and the faithful action `tripHom` of the triples are defined in
`LiftCohDefs.lean`. Here:

* `liftInst_valid`, `liftInst_sem`: the instance is valid, and its transporter is the set of
  liftable triples (proved in `LiftCohValid.lean` and `LiftCohSem.lean`, namespace `ModAlg5`);
* `ltAlg_spec`: the correctness of the algorithm `ltAlg`;
* `liftInst_polyTime`, `ltAlg_polyTime`, `liftTransport_exists`: polynomial time.
-/

namespace GroupIso.GroupIsoSec.ModAlg4

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 GroupIso.GroupIsoSec.ModAlg3 Matrix
  Turing.MultiTapeTM ComputableInPolyTime GroupIso.CayleyTable

/-! ### The two elementary steps -/

section Steps

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))

include hmemb in
/-- **The instance of `group:h1-transport` is valid** (`group:lifting-the-triples`). For a coset `h₀ Δ`
of the triples compatible on both layers (`w` lists `h₀`, `ks` lists generators of `Δ`), the data
of `liftInst` satisfy `CohomTransInst.Valid`: `θ_U`, `θ_V` are representations (the blocks of
`P⁻¹ θ P`), `Δ` acts compatibly on the arguments (it stabilizes the actions on both layers);
`N_B = Z_B`, `P_B = 0`; the listed cochains of `N` are cocycles and span `Z^1` (`d1Mat` is the
matrix of `δ`, `lqMat` that of `θ_U ⊗ θ_V^{-t}`), which is `Δ`-invariant, as is `B^1`; the
translations are zero; `z` and `y` are cocycles (`BlockRep.z_mul`, `pullback_cocycle`); the
listed vectors have the dimension `D = s (a - s)` of `U ⊗ V^*`; and `p^{s + (a - s)} ≤ budget`.

Proof: `ModAlg5.liftInst_valid'` (`LiftCohValid.lean`), the list computations of `liftInst`
against `CohomTransInst.Valid`, with the cocycle identities of `ModuleCompat.lean` in
coordinates. -/
theorem liftInst_valid (I : ModuleCompatInst) (d : SocleOut × SocleOut) (w : TripleL)
    (ks : List TripleL) (wT : Triple I d) (kTs : List (Triple I d)) (hL : LayerOK I d)
    (hw : TripleRep I d w wT) (hks : List.Forall₂ (TripleRep I d) ks kTs)
    (hQ : IsGroupTable I.base.Q)
    (θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p))
    (β : I.base.Γ →* TableAut hQ)
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    (hβ : I.base.BetaOK hQ β) (hwG : wT ∈ tripleGroup I d)
    (hwD : wT ∈ DiagCompat I d hQ θ θ' β) (hkG : ∀ k ∈ kTs, k ∈ tripleGroup I d)
    (hcl : ∀ h, h ∈ Subgroup.closure {k | k ∈ kTs} ↔
      h ∈ tripleGroup I d ∧ wT * h ∈ DiagCompat I d hQ θ θ' β) :
    (liftInst memb I d w ks).Valid :=
  ModAlg5.liftInst_valid' hmemb I d w ks wT kTs hL hw hks hQ θ θ' β hθ hθ' hβ hwG hwD hkG hcl

include hmemb in
/-- **The transporter of the instance is the set of liftable triples** (`group:lifting-the-triples`).
In the setting of `liftInst_valid`, there are actions `ρ, α, β'` of `Q` and of the instance
group with the listed values, compatible, for which the zero translation is admissible, and for
`k ∈ Δ` the permutation of `k` lies in `Trans_Δ([z], [y])` exactly when `h₀ k` lifts:
`k = (u, v, g)` maps `z` to `q ↦ u z(β_g⁻¹ q) v⁻¹`, and `h₀ k` lifts exactly when this is
`y + δb` for some `b` (`liftable_triples_transport`, item 4, after the substitution
`q ↦ β_g q`).

Proof: `ModAlg5.liftInst_sem'` (`LiftCohSem.lean`), `liftable_triples_transport` in the
coordinates of `liftInst` (`vecM`, `shapeMat` of `U ⊗ V^*` acting as `t ↦ u t v⁻¹`). -/
theorem liftInst_sem (I : ModuleCompatInst) (d : SocleOut × SocleOut) [Fact I.base.p.Prime]
    (hbs : I.base.p ^ d.1.s ≤ I.budget) (hbt : I.base.p ^ (I.a - d.1.s) ≤ I.budget)
    (w : TripleL) (ks : List TripleL) (wT : Triple I d) (kTs : List (Triple I d))
    (hL : LayerOK I d) (hw : TripleRep I d w wT) (hks : List.Forall₂ (TripleRep I d) ks kTs)
    (hQ : IsGroupTable I.base.Q)
    (θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p))
    (β : I.base.Γ →* TableAut hQ)
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    (hβ : I.base.BetaOK hQ β) (hwG : wT ∈ tripleGroup I d)
    (hwD : wT ∈ DiagCompat I d hQ θ θ' β) (hkG : ∀ k ∈ kTs, k ∈ tripleGroup I d)
    (hcl : ∀ h, h ∈ Subgroup.closure {k | k ∈ kTs} ↔
      h ∈ tripleGroup I d ∧ wT * h ∈ DiagCompat I d hQ θ θ' β) :
    ∃ ρ α β', (liftInst memb I d w ks).ActionsOK hQ ρ α β' ∧
      (liftInst memb I d w ks).CocycleOK hQ ρ α β' 0 ∧
      ∀ k ∈ Subgroup.closure {k | k ∈ kTs},
        (tripHom hbs hbt k ∈ (liftInst memb I d w ks).Trans hQ ρ α β' 0 ↔
          wT * k ∈ Liftable I d hQ θ θ' β) :=
  ModAlg5.liftInst_sem' hmemb I d hbs hbt w ks wT kTs hL hw hks hQ θ θ' β hθ hθ' hβ hwG hwD hkG
    hcl

end Steps

/-! ### Correctness -/

section Spec

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
  {h1 : CohomTransInst → TransOut}
  (hh1 : ∀ C : CohomTransInst, C.Valid → C.j = 1 → C.Spec (h1 C))

include hmemb hh1 in
/-- **Correctness of `ltAlg`** (`group:lifting-the-triples`): from the validity of the instance, its
transporter, and the decoding of permutations into triples. -/
theorem ltAlg_spec (I : ModuleCompatInst) (d : SocleOut × SocleOut) (w : TripleL)
    (ks : List TripleL) (wT : Triple I d) (kTs : List (Triple I d)) (hL : LayerOK I d)
    (hw : TripleRep I d w wT) (hks : List.Forall₂ (TripleRep I d) ks kTs)
    (hQ : IsGroupTable I.base.Q)
    (θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p))
    (β : I.base.Γ →* TableAut hQ)
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    (hβ : I.base.BetaOK hQ β) (hwG : wT ∈ tripleGroup I d)
    (hwD : wT ∈ DiagCompat I d hQ θ θ' β) (hkG : ∀ k ∈ kTs, k ∈ tripleGroup I d)
    (hcl : ∀ h, h ∈ Subgroup.closure {k | k ∈ kTs} ↔
      h ∈ tripleGroup I d ∧ wT * h ∈ DiagCompat I d hQ θ θ' β) :
    CosetOutSpec (TripleRep I d) (Subgroup.closure {k | k ∈ kTs})
      {k | wT * k ∈ Liftable I d hQ θ θ' β} (ltAlg memb h1 ((I, d), (w, ks))) := by
  have hI := hL.valid
  have := Fact.mk hI.base.prime
  have hs : d.1.s ≤ I.a := hL.lt.le
  have hbs : I.base.p ^ d.1.s ≤ I.budget :=
    le_trans (Nat.pow_le_pow_right hI.base.prime.one_lt.le hs) hI.budget
  have hbt : I.base.p ^ (I.a - d.1.s) ≤ I.budget :=
    le_trans (Nat.pow_le_pow_right hI.base.prime.one_lt.le (Nat.sub_le _ _)) hI.budget
  obtain ⟨ρ, α, β', hA, hch, htr⟩ := liftInst_sem hmemb I d hbs hbt w ks wT kTs hL hw hks hQ
    θ θ' β hθ hθ' hβ hwG hwD hkG hcl
  have hspec := hh1 _ (liftInst_valid hmemb I d w ks wT kTs hL hw hks hQ θ θ' β hθ hθ' hβ hwG
    hwD hkG hcl) rfl hQ ρ α β' hA 0 hch
  rw [transOutSpec_iff] at hspec
  exact cosetOutSpec_comap (tripHom_injective hbs hbt)
    (decTrip I.base.p d.1.s (I.a - d.1.s) I.budget I.base.m) (liftInst_Γ hbs hbt memb w hks)
    (fun k hk => htr k hk) (fun e x _ h => decTrip_spec hbs hbt h) hspec

end Spec

/-! ### Polynomial time of the list operations -/

section PolyTimeOps

variable {γ : Type} {enc : γ ↪ List Bool}

theorem lrMat_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × FMat =>
    lrMat x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) encFMat) encFMat := by
  unfold lrMat
  polytime

@[fun_prop]
theorem lrMat_polyTime' {p a s : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => lrMat (p x) (a x) (s x) (A x)) enc encFMat :=
  lrMat_polyTime.comp (g := fun x => ((p x, a x, s x), A x)) ((hp.prod (ha.prod hs)).prod hA)

theorem urMat_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × FMat =>
    urMat x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) encFMat) encFMat := by
  unfold urMat
  polytime

@[fun_prop]
theorem urMat_polyTime' {p a s : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => urMat (p x) (a x) (s x) (A x)) enc encFMat :=
  urMat_polyTime.comp (g := fun x => ((p x, a x, s x), A x)) ((hp.prod (ha.prod hs)).prod hA)

@[fun_prop]
theorem ulMat_polyTime' {p s : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => ulMat (p x) (s x) (A x)) enc encFMat :=
  ulMat_polyTime.comp (g := fun x => ((p x, s x), A x)) ((hp.prod hs).prod hA)

@[fun_prop]
theorem conjL_polyTime' {p a : γ → ℕ} {P T : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hP : ComputableInPolyTime P enc encFMat)
    (hT : ComputableInPolyTime T enc encFMat) :
    ComputableInPolyTime (fun x => conjL (p x) (a x) (P x) (T x)) enc encFMat :=
  conjL_polyTime.comp (g := fun x => ((p x, a x), P x, T x)) ((hp.prod ha).prod (hP.prod hT))

theorem rmul_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × FMat × FMat =>
    rmul x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair encFMat encFMat)) encFMat := by
  unfold rmul
  polytime

@[fun_prop]
theorem rmul_polyTime' {p n m k : γ → ℕ} {A B : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun x => rmul (p x) (n x) (m x) (k x) (A x) (B x)) enc encFMat :=
  rmul_polyTime.comp (g := fun x => ((p x, n x, m x, k x), A x, B x))
    ((hp.prod (hn.prod (hm.prod hk))).prod (hA.prod hB))

theorem vecM_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ) × FMat => vecM x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) encFMat) encFVec := by
  unfold vecM
  polytime

@[fun_prop]
theorem vecM_polyTime' {s t : γ → ℕ} {Z : γ → FMat} (hs : ComputableInPolyTime s enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary) (hZ : ComputableInPolyTime Z enc encFMat) :
    ComputableInPolyTime (fun x => vecM (s x) (t x) (Z x)) enc encFVec :=
  vecM_polyTime.comp (g := fun x => ((s x, t x), Z x)) ((hs.prod ht).prod hZ)

@[fun_prop]
theorem zMat_polyTime' {p a s : γ → ℕ} {X : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hX : ComputableInPolyTime X enc encFMat) :
    ComputableInPolyTime (fun x => zMat (p x) (a x) (s x) (X x)) enc encFMat := by
  unfold zMat
  polytime

theorem chunkL_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ) × FVec × ℕ =>
    chunkL x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair encUnary encUnary) (encPair encFVec encUnary)) encFVec := by
  unfold chunkL
  polytime

@[fun_prop]
theorem lqMat_polyTime' {p a s : γ → ℕ} {X : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (ha : ComputableInPolyTime a enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hX : ComputableInPolyTime X enc encFMat) :
    ComputableInPolyTime (fun x => lqMat (p x) (a x) (s x) (X x)) enc encFMat := by
  unfold lqMat liftShapeT
  polytime

/-- The encoding of the parameters and the position of an entry of `d1Mat`. -/
abbrev encD1 : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × ℕ × ℕ ↪ List Bool :=
  encPair (encPair (encPair encUnary (encPair encUnary encUnary))
    (encPair encTable (encList encFMat))) (encPair encUnary encUnary)

theorem d1Entry_polyTime : ComputableInPolyTime (fun x : ((ℕ × ℕ × ℕ) × CayleyTable ×
    List FMat) × ℕ × ℕ => d1Entry x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    encD1 encUnary := by
  have hA : ComputableInPolyTime (fun x : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × ℕ × ℕ =>
      d1A x.1.1.2.1 x.1.1.2.2 x.1.2.2 x.2.1 x.2.2) encD1 encUnary := by
    have hrow : ComputableInPolyTime (fun x : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × ℕ × ℕ =>
        (x.1.2.2.getD (x.2.1 / x.1.1.2.2 / x.1.1.2.1) []).getD (x.2.1 % x.1.1.2.2) [])
        encD1 encFVec :=
      listGetDWithInput (listGetDWithInput (by polytime) (by polytime) []) (by polytime) []
    have hv : ComputableInPolyTime (fun x : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × ℕ × ℕ =>
        velt ((x.1.2.2.getD (x.2.1 / x.1.1.2.2 / x.1.1.2.1) []).getD (x.2.1 % x.1.1.2.2) [])
          (x.2.2 % x.1.1.2.2)) encD1 encUnary :=
      velt_polyTime' hrow (by polytime)
    unfold d1A
    exact ComputableInPolyTime.ite (show ComputableInPolyTime
      (fun x : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × ℕ × ℕ =>
        x.2.2 / x.1.1.2.2 == x.2.1 / x.1.1.2.2 % x.1.1.2.1) encD1 encBool by polytime) hv
      (ComputableInPolyTime.const _)
  have hB : ComputableInPolyTime (fun x : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × ℕ × ℕ =>
      d1B x.1.1.1 x.1.1.2.1 x.1.1.2.2 x.1.2.1 x.2.1 x.2.2) encD1 encUnary := by
    unfold d1B; polytime
  have hC : ComputableInPolyTime (fun x : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × ℕ × ℕ =>
      d1C x.1.1.2.1 x.1.1.2.2 x.2.1 x.2.2) encD1 encUnary := by
    unfold d1C; polytime
  have hp : ComputableInPolyTime (fun x : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × ℕ × ℕ =>
      x.1.1.1) encD1 encUnary := by polytime
  unfold d1Entry
  exact ((hA.unary_add' hB).unary_add' hC).unary_mod' hp

@[fun_prop]
theorem d1Entry_polyTime' {p n D r c : γ → ℕ} {Q : γ → CayleyTable} {lqs : γ → List FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hD : ComputableInPolyTime D enc encUnary) (hQ : ComputableInPolyTime Q enc encTable)
    (hl : ComputableInPolyTime lqs enc (encList encFMat)) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => d1Entry (p x) (n x) (D x) (Q x) (lqs x) (r x) (c x)) enc
      encUnary :=
  d1Entry_polyTime.comp (g := fun x => (((p x, n x, D x), Q x, lqs x), r x, c x))
    (((hp.prod (hn.prod hD)).prod (hQ.prod hl)).prod (hr.prod hc))

theorem d1Mat_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × CayleyTable × List FMat =>
    d1Mat x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary encUnary))
      (encPair encTable (encList encFMat))) encFMat := by
  have hrow : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × ℕ =>
      (List.range (q.1.1.2.1 * q.1.1.2.2)).map fun c =>
        [d1Entry q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2 q.2 c])
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair encTable (encList encFMat))) encUnary) encFVec :=
    mapWithInput (f := fun (q : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × ℕ) (c : ℕ) =>
      [d1Entry q.1.1.1 q.1.1.2.1 q.1.1.2.2 q.1.2.1 q.1.2.2 q.2 c]) (by polytime) (by polytime)
  unfold d1Mat
  exact mapWithInput (f := fun (x : (ℕ × ℕ × ℕ) × CayleyTable × List FMat) (r : ℕ) =>
    (List.range (x.1.2.1 * x.1.2.2)).map fun c => [d1Entry x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2 r c])
    (by polytime) hrow

theorem z1Basis_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × CayleyTable × List FMat =>
    z1Basis x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary encUnary))
      (encPair encTable (encList encFMat))) (encList (encList encFVec)) := by
  have hk : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × CayleyTable × List FMat =>
      FpLA.kernel x.1.1 (x.1.2.1 * x.1.2.1 * x.1.2.2) (x.1.2.1 * x.1.2.2)
        (d1Mat x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2))
      (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair encTable (encList encFMat))) (encList encFVec) := by
    have := d1Mat_polyTime
    exact FpLA.kernel_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ) × CayleyTable × List FMat =>
      (x.1.1, x.1.2.1 * x.1.2.1 * x.1.2.2, x.1.2.1 * x.1.2.2,
        d1Mat x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)) (by polytime)
  have hb : ComputableInPolyTime (fun q : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × FVec =>
      (List.range q.1.1.2.1).map (chunkL q.1.1.1 q.1.1.2.2 q.2))
      (encPair (encPair (encPair encUnary (encPair encUnary encUnary))
        (encPair encTable (encList encFMat))) encFVec) (encList encFVec) :=
    mapWithInput (f := fun (q : ((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × FVec) (t : ℕ) =>
      chunkL q.1.1.1 q.1.1.2.2 q.2 t) (by polytime)
      (chunkL_polyTime.comp (g := fun r : (((ℕ × ℕ × ℕ) × CayleyTable × List FMat) × FVec) × ℕ =>
        ((r.1.1.1.1, r.1.1.1.2.2), r.1.2, r.2)) (by polytime))
  unfold z1Basis
  exact mapWithInput (f := fun (x : (ℕ × ℕ × ℕ) × CayleyTable × List FMat) (v : FVec) =>
    (List.range x.1.2.1).map (chunkL x.1.1 x.1.2.2 v)) hk hb

theorem tripPerm_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × TripleL =>
    tripPerm x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      encTripleL) encPermL := by
  have h1 := pairPerm_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × TripleL =>
    ((x.1.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2), (x.2.2.1, x.2.2.2)))
    (show ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × TripleL =>
      ((x.1.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2), (x.2.2.1, x.2.2.2)))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
        encTripleL) (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
          (encPair encFMat encPermL)) by polytime)
  have h2 := pairPerm_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × TripleL =>
    ((x.1.1, x.1.2.1, x.1.2.2.2.1,
      (allVecs x.1.1 x.1.2.2.1 x.1.2.2.2.1).length + x.1.2.2.2.2),
      (x.2.1, pairPerm x.1.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 (x.2.2.1, x.2.2.2))))
    ((show ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × TripleL =>
      (x.1.1, x.1.2.1, x.1.2.2.2.1, (allVecs x.1.1 x.1.2.2.1 x.1.2.2.2.1).length + x.1.2.2.2.2))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
        encTripleL) (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) by
          polytime).prod
      ((show ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × TripleL => x.2.1)
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
          encUnary)))) encTripleL) encFMat by polytime).prod h1))
  unfold tripPerm
  exact h2

theorem decTrip_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ =>
    decTrip x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      encPermL) encTripleL := by
  have h1 := decPairP_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ =>
    ((x.1.1, x.1.2.1, x.1.2.2.2.1, (allVecs x.1.1 x.1.2.2.1 x.1.2.2.2.1).length + x.1.2.2.2.2),
      x.2)) (show ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      ((x.1.1, x.1.2.1, x.1.2.2.2.1, (allVecs x.1.1 x.1.2.2.1 x.1.2.2.2.1).length + x.1.2.2.2.2),
        x.2)) (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary
          encUnary)))) encPermL) (encPair (encPair encUnary (encPair encUnary (encPair encUnary
            encUnary))) encPermL) by polytime)
  have h2 := decPairP_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ =>
    ((x.1.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2),
      (decPairP x.1.1 x.1.2.1 x.1.2.2.2.1 ((allVecs x.1.1 x.1.2.2.1 x.1.2.2.2.1).length +
        x.1.2.2.2.2) x.2).2))
    ((show ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ × ℕ) × List ℕ =>
      (x.1.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
        encPermL) (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) by
          polytime).prod ((ComputableInPolyTime.snd _ _).comp h1))
  unfold decTrip
  exact ((ComputableInPolyTime.fst _ _).comp h1).prod h2

end PolyTimeOps

/-! ### Polynomial time of the instance and of the algorithm -/

section PolyTime

/-- The input of `liftTransport_step`. -/
abbrev LTIn : Type := (ModuleCompatInst × (SocleOut × SocleOut)) × (TripleL × List TripleL)

/-- The encoding of the input of `liftTransport_step`. -/
noncomputable abbrev encLTIn : LTIn ↪ List Bool :=
  encPair (encPair ModuleCompatInst.enc SocleOut.encPair') (encPair encTripleL (encList encTripleL))

variable (memb : PermGrp × List ℕ → Option SLP)

/-- `liftInst` in tuple form. -/
theorem liftInst_eq (I : ModuleCompatInst) (d : SocleOut × SocleOut) (w : TripleL)
    (ks : List TripleL) : liftInst memb I d w ks = CohomTransInst.equivTuple.symm
      ((I.base.p, I.base.Q, I.base.qgens,
        (allVecs I.base.p d.1.s I.budget).length +
          ((allVecs I.base.p (I.a - d.1.s) I.budget).length + I.base.m),
        ks.map (tripPerm I.base.p d.1.s (I.a - d.1.s) I.budget I.base.m),
        ks.map fun e => betaOf memb I.base.Q.length I.base.m I.base.Γgens I.base.βgens e.2.2),
      1, [d.1.s, I.a - d.1.s],
      I.θ.map (fun T => [ulMat I.base.p d.1.s (conjL I.base.p I.a d.1.P T),
        lrMat I.base.p I.a d.1.s (conjL I.base.p I.a d.1.P T)]),
      ks.map (fun e => [e.1, e.2.1]), [[(0, false, 0), (1, true, 0)]], [],
      units (d.1.s * (I.a - d.1.s)),
      z1Basis I.base.p I.base.Q.length (d.1.s * (I.a - d.1.s)) I.base.Q (lqList memb I d), [],
      ks.map (fun _ =>
        List.replicate I.base.Q.length (List.replicate (d.1.s * (I.a - d.1.s)) [0])),
      zCoch memb I d, yCoch memb I d w, I.budget) := rfl

variable {memb}
  (hmembP : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))

include hmembP in
theorem liftInst_polyTime : ComputableInPolyTime
    (fun x : LTIn => liftInst memb x.1.1 x.1.2 x.2.1 x.2.2) encLTIn CohomTransInst.enc := by
  have hI : ComputableInPolyTime (fun x : LTIn => x.1.1) encLTIn ModuleCompatInst.enc :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hdd : ComputableInPolyTime (fun x : LTIn => x.1.2) encLTIn SocleOut.encPair' :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hd1 : ComputableInPolyTime (fun x : LTIn => x.1.2.1) encLTIn SocleOut.enc :=
    (ComputableInPolyTime.fst _ _).comp hdd
  have hd2 : ComputableInPolyTime (fun x : LTIn => x.1.2.2) encLTIn SocleOut.enc :=
    (ComputableInPolyTime.snd _ _).comp hdd
  have hw : ComputableInPolyTime (fun x : LTIn => x.2.1) encLTIn encTripleL :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hks : ComputableInPolyTime (fun x : LTIn => x.2.2) encLTIn (encList encTripleL) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hT : ComputableInPolyTime (fun x : LTIn => ModuleCompatInst.equivTuple x.1.1) encLTIn
      encMCT := mc_equivTuple_polyTime.comp hI
  have hp : ComputableInPolyTime (fun x : LTIn => x.1.1.base.p) encLTIn encUnary :=
    mc_p_polyTime.comp hI
  have ha : ComputableInPolyTime (fun x : LTIn => x.1.1.a) encLTIn encUnary :=
    mc_a_polyTime.comp hI
  have hm : ComputableInPolyTime (fun x : LTIn => x.1.1.base.m) encLTIn encUnary :=
    mc_m_polyTime.comp hI
  have hbud : ComputableInPolyTime (fun x : LTIn => x.1.1.budget) encLTIn encUnary :=
    (show ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.2.2.2.2) encMCT encUnary by
      polytime).comp hT
  have hs : ComputableInPolyTime (fun x : LTIn => x.1.2.1.s) encLTIn encUnary :=
    so_s_polyTime.comp hd1
  have hP : ComputableInPolyTime (fun x : LTIn => x.1.2.1.P) encLTIn encFMat :=
    so_P_polyTime.comp hd1
  have hP' : ComputableInPolyTime (fun x : LTIn => x.1.2.2.P) encLTIn encFMat :=
    so_P_polyTime.comp hd2
  have hθ : ComputableInPolyTime (fun x : LTIn => x.1.1.θ) encLTIn (encList encFMat) :=
    mc_θ_polyTime.comp hI
  have hθ' : ComputableInPolyTime (fun x : LTIn => x.1.1.θ') encLTIn (encList encFMat) :=
    mc_θ'_polyTime.comp hI
  have hQ : ComputableInPolyTime (fun x : LTIn => x.1.1.base.Q) encLTIn encTable :=
    (show ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.1.2.1) encMCT encTable by
      polytime).comp hT
  have hqg : ComputableInPolyTime (fun x : LTIn => x.1.1.base.qgens) encLTIn (encList encUnary) :=
    (show ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.1.2.2.1) encMCT
      (encList encUnary) by polytime).comp hT
  have hn : ComputableInPolyTime (fun x : LTIn => x.1.1.base.Q.length) encLTIn encUnary :=
    (show ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.1.2.1.length) encMCT
      encUnary by polytime).comp hT
  have hΓ : ComputableInPolyTime (fun x : LTIn => x.1.1.base.Γgens) encLTIn encPermLs :=
    (show ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.1.2.2.2.2.1) encMCT
      encPermLs by polytime).comp hT
  have hβ : ComputableInPolyTime (fun x : LTIn => x.1.1.base.βgens) encLTIn encPermLs :=
    (show ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.1.2.2.2.2.2) encMCT
      encPermLs by polytime).comp hT
  have hsub : ComputableInPolyTime (fun x : LTIn => x.1.1.a - x.1.2.1.s) encLTIn encUnary :=
    (show ComputableInPolyTime (fun y : ℕ × ℕ => y.1 - y.2) (encPair encUnary encUnary) encUnary
      by polytime).comp (ha.prod hs)
  have hD : ComputableInPolyTime (fun x : LTIn => x.1.2.1.s * (x.1.1.a - x.1.2.1.s)) encLTIn
      encUnary :=
    (show ComputableInPolyTime (fun y : ℕ × ℕ => y.1 * y.2) (encPair encUnary encUnary) encUnary
      by polytime).comp (hs.prod hsub)
  have hpar5 : ComputableInPolyTime (fun x : LTIn =>
      (x.1.1.base.p, x.1.2.1.s, x.1.1.a - x.1.2.1.s, x.1.1.budget, x.1.1.base.m)) encLTIn
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) :=
    hp.prod (hs.prod (hsub.prod (hbud.prod hm)))
  -- the group data
  have hm' : ComputableInPolyTime (fun x : LTIn => (allVecs x.1.1.base.p x.1.2.1.s x.1.1.budget).length +
      ((allVecs x.1.1.base.p (x.1.1.a - x.1.2.1.s) x.1.1.budget).length + x.1.1.base.m)) encLTIn
      encUnary :=
    (show ComputableInPolyTime (fun y : ℕ × ℕ × ℕ × ℕ × ℕ =>
      (allVecs y.1 y.2.1 y.2.2.2.1).length + ((allVecs y.1 y.2.2.1 y.2.2.2.1).length + y.2.2.2.2))
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary))))
      encUnary by polytime).comp hpar5
  have hΓg : ComputableInPolyTime (fun x : LTIn =>
      x.2.2.map (tripPerm x.1.1.base.p x.1.2.1.s (x.1.1.a - x.1.2.1.s) x.1.1.budget x.1.1.base.m))
      encLTIn encPermLs :=
    mapWithInput (f := fun (x : LTIn) (e : TripleL) =>
      tripPerm x.1.1.base.p x.1.2.1.s (x.1.1.a - x.1.2.1.s) x.1.1.budget x.1.1.base.m e) hks
      (tripPerm_polyTime.comp (g := fun q : LTIn × TripleL =>
        ((q.1.1.1.base.p, q.1.1.2.1.s, q.1.1.1.a - q.1.1.2.1.s, q.1.1.1.budget, q.1.1.1.base.m),
          q.2)) ((hpar5.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  have hβg : ComputableInPolyTime (fun x : LTIn => x.2.2.map fun e =>
      betaOf memb x.1.1.base.Q.length x.1.1.base.m x.1.1.base.Γgens x.1.1.base.βgens e.2.2)
      encLTIn encPermLs :=
    mapWithInput (f := fun (x : LTIn) (e : TripleL) =>
      betaOf memb x.1.1.base.Q.length x.1.1.base.m x.1.1.base.Γgens x.1.1.base.βgens e.2.2) hks
      ((betaOf_polyTime hmembP).comp (g := fun q : LTIn × TripleL =>
        (q.1.1.1.base.Q.length, q.1.1.1.base.m, q.1.1.1.base.Γgens, q.1.1.1.base.βgens, q.2.2.2))
        ((hn.comp (ComputableInPolyTime.fst _ _)).prod ((hm.comp (ComputableInPolyTime.fst _ _)).prod
          ((hΓ.comp (ComputableInPolyTime.fst _ _)).prod ((hβ.comp
            (ComputableInPolyTime.fst _ _)).prod ((ComputableInPolyTime.snd _ _).comp
              ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))))))
  -- the actions on the generators
  have hrho : ComputableInPolyTime (fun x : LTIn => x.1.1.θ.map fun T =>
      [ulMat x.1.1.base.p x.1.2.1.s (conjL x.1.1.base.p x.1.1.a x.1.2.1.P T),
        lrMat x.1.1.base.p x.1.1.a x.1.2.1.s (conjL x.1.1.base.p x.1.1.a x.1.2.1.P T)])
      encLTIn (encList (encList encFMat)) :=
    mapWithInput (f := fun (x : LTIn) (T : FMat) =>
      [ulMat x.1.1.base.p x.1.2.1.s (conjL x.1.1.base.p x.1.1.a x.1.2.1.P T),
        lrMat x.1.1.base.p x.1.1.a x.1.2.1.s (conjL x.1.1.base.p x.1.1.a x.1.2.1.P T)]) hθ
      (by
        have hc : ComputableInPolyTime (fun q : LTIn × FMat =>
            conjL q.1.1.1.base.p q.1.1.1.a q.1.1.2.1.P q.2) (encPair encLTIn encFMat) encFMat :=
          conjL_polyTime' (hp.comp (ComputableInPolyTime.fst _ _))
            (ha.comp (ComputableInPolyTime.fst _ _)) (hP.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.snd _ _)
        have h1 := ulMat_polyTime' (hp.comp (ComputableInPolyTime.fst _ _))
          (hs.comp (ComputableInPolyTime.fst _ _)) hc
        have h2 := lrMat_polyTime' (hp.comp (ComputableInPolyTime.fst _ _))
          (ha.comp (ComputableInPolyTime.fst _ _)) (hs.comp (ComputableInPolyTime.fst _ _)) hc
        exact ComputableInPolyTime.cons' h1 (ComputableInPolyTime.cons' h2
          (ComputableInPolyTime.const _)))
  have halpha : ComputableInPolyTime (fun x : LTIn => x.2.2.map fun e => [e.1, e.2.1]) encLTIn
      (encList (encList encFMat)) :=
    mapWithInput (f := fun (_ : LTIn) (e : TripleL) => [e.1, e.2.1]) hks (by polytime)
  -- `X_q` on all of `Q`
  have hX : ∀ {P : LTIn → FMat} {θs : LTIn → List FMat} {q : LTIn × ℕ → ℕ},
      ComputableInPolyTime P encLTIn encFMat → ComputableInPolyTime θs encLTIn (encList encFMat) →
      ComputableInPolyTime q (encPair encLTIn encUnary) encUnary →
      ComputableInPolyTime (fun r : LTIn × ℕ => xAt memb r.1.1.1 (P r.1) (θs r.1) (q r))
        (encPair encLTIn encUnary) encFMat := by
    intro P θs q hPP hθs hq
    have hth := (thetaAt_polyTime hmembP).comp (g := fun r : LTIn × ℕ =>
      ((r.1.1.1.base.p, r.1.1.1.a, r.1.1.1.base.Q, r.1.1.1.base.qgens, θs r.1), q r))
      (((hp.comp (ComputableInPolyTime.fst _ _)).prod ((ha.comp (ComputableInPolyTime.fst _ _)).prod
        ((hQ.comp (ComputableInPolyTime.fst _ _)).prod ((hqg.comp (ComputableInPolyTime.fst _ _)).prod
          (hθs.comp (ComputableInPolyTime.fst _ _)))))).prod hq)
    exact conjL_polyTime' (hp.comp (ComputableInPolyTime.fst _ _))
      (ha.comp (ComputableInPolyTime.fst _ _)) (hPP.comp (ComputableInPolyTime.fst _ _)) hth
  have hXs := hX hP hθ (ComputableInPolyTime.snd _ _)
  have hrange : ComputableInPolyTime (fun x : LTIn => List.range x.1.1.base.Q.length) encLTIn
      (encList encUnary) :=
    (show ComputableInPolyTime (fun n : ℕ => List.range n) encUnary (encList encUnary) by
      polytime).comp hn
  have hfst := fun {β : Type} {encB : β ↪ List Bool} {f : LTIn → β}
      (h : ComputableInPolyTime f encLTIn encB) =>
    h.comp (ComputableInPolyTime.fst encLTIn encUnary)
  have hlq : ComputableInPolyTime (fun x : LTIn => lqList memb x.1.1 x.1.2) encLTIn
      (encList encFMat) :=
    mapWithInput (f := fun (x : LTIn) (q : ℕ) =>
      lqMat x.1.1.base.p x.1.1.a x.1.2.1.s (xAt memb x.1.1 x.1.2.1.P x.1.1.θ q)) hrange
      (lqMat_polyTime' (hfst hp) (hfst ha) (hfst hs) hXs)
  have hN : ComputableInPolyTime (fun x : LTIn => z1Basis x.1.1.base.p x.1.1.base.Q.length
      (x.1.2.1.s * (x.1.1.a - x.1.2.1.s)) x.1.1.base.Q (lqList memb x.1.1 x.1.2)) encLTIn
      (encList (encList encFVec)) :=
    z1Basis_polyTime.comp (g := fun x : LTIn => ((x.1.1.base.p, x.1.1.base.Q.length,
      x.1.2.1.s * (x.1.1.a - x.1.2.1.s)), x.1.1.base.Q, lqList memb x.1.1 x.1.2))
      ((hp.prod (hn.prod hD)).prod (hQ.prod hlq))
  have hz : ComputableInPolyTime (fun x : LTIn => zCoch memb x.1.1 x.1.2) encLTIn
      (encList encFVec) :=
    mapWithInput (f := fun (x : LTIn) (q : ℕ) => vecM x.1.2.1.s (x.1.1.a - x.1.2.1.s)
      (zMat x.1.1.base.p x.1.1.a x.1.2.1.s (xAt memb x.1.1 x.1.2.1.P x.1.1.θ q))) hrange
      (vecM_polyTime' (hfst hs) (hfst hsub) (zMat_polyTime' (hfst hp) (hfst ha) (hfst hs) hXs))
  have hbg : ComputableInPolyTime (fun r : LTIn × ℕ =>
      (betaOf memb r.1.1.1.base.Q.length r.1.1.1.base.m r.1.1.1.base.Γgens r.1.1.1.base.βgens
        r.1.2.1.2.2).getD r.2 0) (encPair encLTIn encUnary) encUnary := by
    have hb := (betaOf_polyTime hmembP).comp (g := fun x : LTIn =>
      (x.1.1.base.Q.length, x.1.1.base.m, x.1.1.base.Γgens, x.1.1.base.βgens, x.2.1.2.2))
      (hn.prod (hm.prod (hΓ.prod (hβ.prod ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp hw))))))
    exact listGetDWithInput (hfst hb) (ComputableInPolyTime.snd _ _) 0
  have hX' := hX hP' hθ' hbg
  have hy : ComputableInPolyTime (fun x : LTIn => yCoch memb x.1.1 x.1.2 x.2.1) encLTIn
      (encList encFVec) := by
    have hw1 : ComputableInPolyTime (fun r : LTIn × ℕ => r.1.2.1.1) (encPair encLTIn encUnary)
        encFMat := hfst ((ComputableInPolyTime.fst _ _).comp hw)
    have hw2 : ComputableInPolyTime (fun r : LTIn × ℕ => r.1.2.1.2.1) (encPair encLTIn encUnary)
        encFMat := hfst ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hw))
    have hin := rmul_polyTime' (hfst hp) (hfst hs) (hfst hsub) (hfst hsub)
      (zMat_polyTime' (hfst hp) (hfst ha) (hfst hs) hX') hw2
    have hout := rmul_polyTime' (hfst hp) (hfst hs) (hfst hs) (hfst hsub)
      (invL_polyTime' (hfst hp) (hfst hs) hw1) hin
    exact mapWithInput (f := fun (x : LTIn) (q : ℕ) => vecM x.1.2.1.s (x.1.1.a - x.1.2.1.s)
      (rmul x.1.1.base.p x.1.2.1.s x.1.2.1.s (x.1.1.a - x.1.2.1.s)
        (invL x.1.1.base.p x.1.2.1.s x.2.1.1)
        (rmul x.1.1.base.p x.1.2.1.s (x.1.1.a - x.1.2.1.s) (x.1.1.a - x.1.2.1.s)
          (zMat x.1.1.base.p x.1.1.a x.1.2.1.s (xAt memb x.1.1 x.1.2.2.P x.1.1.θ'
            ((betaOf memb x.1.1.base.Q.length x.1.1.base.m x.1.1.base.Γgens x.1.1.base.βgens
              x.2.1.2.2).getD q 0))) x.2.1.2.1))) hrange
      (vecM_polyTime' (hfst hs) (hfst hsub) hout)
  have hc : ComputableInPolyTime (fun x : LTIn => x.2.2.map fun _ =>
      List.replicate x.1.1.base.Q.length (List.replicate (x.1.2.1.s * (x.1.1.a - x.1.2.1.s)) [0]))
      encLTIn (encList (encList encFVec)) :=
    mapWithInput (f := fun (x : LTIn) (_ : TripleL) =>
      List.replicate x.1.1.base.Q.length (List.replicate (x.1.2.1.s * (x.1.1.a - x.1.2.1.s)) [0]))
      hks ((show ComputableInPolyTime (fun y : ℕ × ℕ => List.replicate y.1 (List.replicate y.2
        ([0] : FElt))) (encPair encUnary encUnary) (encList encFVec) by polytime).comp
        (g := fun q : LTIn × TripleL =>
          (q.1.1.1.base.Q.length, q.1.1.2.1.s * (q.1.1.1.a - q.1.1.2.1.s)))
        ((hn.comp (ComputableInPolyTime.fst _ _)).prod (hD.comp (ComputableInPolyTime.fst _ _))))
  have hNB : ComputableInPolyTime (fun x : LTIn => units (x.1.2.1.s * (x.1.1.a - x.1.2.1.s)))
      encLTIn (encList encFVec) := units_polyTime.comp hD
  have hdims : ComputableInPolyTime (fun x : LTIn => [x.1.2.1.s, x.1.1.a - x.1.2.1.s]) encLTIn
      (encList encUnary) :=
    (show ComputableInPolyTime (fun y : ℕ × ℕ => [y.1, y.2]) (encPair encUnary encUnary)
      (encList encUnary) by polytime).comp (hs.prod hsub)
  have hbase := hp.prod (hQ.prod (hqg.prod (hm'.prod (hΓg.prod hβg))))
  have h1 : ComputableInPolyTime (fun _ : LTIn => (1 : ℕ)) encLTIn encUnary :=
    ComputableInPolyTime.const _
  have hsh : ComputableInPolyTime (fun _ : LTIn =>
      ([[(0, false, 0), (1, true, 0)]] : List (List (ℕ × Bool × ℕ)))) encLTIn
      (encList (encList (encPair encUnary (encPair encBool encUnary)))) :=
    ComputableInPolyTime.const _
  have hPB : ComputableInPolyTime (fun _ : LTIn => ([] : List FVec)) encLTIn
      (encList QTMTInst.encFVec) := ComputableInPolyTime.const _
  have hPP : ComputableInPolyTime (fun _ : LTIn => ([] : List (List FVec))) encLTIn
      (encList (encList QTMTInst.encFVec)) := ComputableInPolyTime.const _
  have hrest := hc.prod (hz.prod (hy.prod hbud))
  have hmid := hNB.prod (hN.prod (hPP.prod hrest))
  have htup := hbase.prod (h1.prod (hdims.prod (hrho.prod (halpha.prod (hsh.prod
    (hPB.prod hmid))))))
  simp only [liftInst_eq]
  exact CohomAlg2.cohomOfTuple_polyTime.comp htup

theorem tripPar_polyTime : ComputableInPolyTime
    (fun x : ModuleCompatInst × (SocleOut × SocleOut) => tripPar x.1 x.2)
    (encPair ModuleCompatInst.enc SocleOut.encPair')
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) := by
  have hI : ComputableInPolyTime (fun x : ModuleCompatInst × (SocleOut × SocleOut) => x.1)
      (encPair ModuleCompatInst.enc SocleOut.encPair') ModuleCompatInst.enc :=
    ComputableInPolyTime.fst _ _
  have hs : ComputableInPolyTime (fun x : ModuleCompatInst × (SocleOut × SocleOut) => x.2.1.s)
      (encPair ModuleCompatInst.enc SocleOut.encPair') encUnary :=
    so_s_polyTime.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hsub : ComputableInPolyTime (fun y : ℕ × ℕ => y.1 - y.2) (encPair encUnary encUnary)
      encUnary := by
    polytime
  have hb : ComputableInPolyTime (fun I : ModuleCompatInst => I.budget) ModuleCompatInst.enc
      encUnary :=
    (show ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.2.2.2.2) encMCT encUnary by
      polytime).comp mc_equivTuple_polyTime
  exact (mc_p_polyTime.comp hI).prod (hs.prod ((hsub.comp ((mc_a_polyTime.comp hI).prod hs)).prod
    ((hb.comp hI).prod (mc_m_polyTime.comp hI))))

include hmembP in
theorem ltAlg_polyTime {h1 : CohomTransInst → TransOut}
    (hh1P : ComputableInPolyTime h1 CohomTransInst.enc QTMTInst.encOut) :
    ComputableInPolyTime (ltAlg memb h1) encLTIn encTripleOut := by
  have hval : ComputableInPolyTime (fun x : LTIn => h1 (liftInst memb x.1.1 x.1.2 x.2.1 x.2.2))
      encLTIn QTMTInst.encOut := hh1P.comp (liftInst_polyTime hmembP)
  have hpar : ComputableInPolyTime (fun q : LTIn × (List ℕ × List (List ℕ)) =>
      tripPar q.1.1.1 q.1.1.2)
      (encPair encLTIn (encPair (encList encUnary) (encList (encList encUnary))))
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) :=
    tripPar_polyTime.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hw : ComputableInPolyTime (fun q : LTIn × (List ℕ × List (List ℕ)) =>
      decTrip (tripPar q.1.1.1 q.1.1.2).1 (tripPar q.1.1.1 q.1.1.2).2.1
        (tripPar q.1.1.1 q.1.1.2).2.2.1 (tripPar q.1.1.1 q.1.1.2).2.2.2.1
        (tripPar q.1.1.1 q.1.1.2).2.2.2.2 q.2.1)
      (encPair encLTIn (encPair (encList encUnary) (encList (encList encUnary)))) encTripleL :=
    decTrip_polyTime.comp (g := fun q : LTIn × (List ℕ × List (List ℕ)) =>
      (tripPar q.1.1.1 q.1.1.2, q.2.1))
      (hpar.prod ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
  have hgs : ComputableInPolyTime (fun q : LTIn × (List ℕ × List (List ℕ)) =>
      q.2.2.map (decTrip (tripPar q.1.1.1 q.1.1.2).1 (tripPar q.1.1.1 q.1.1.2).2.1
        (tripPar q.1.1.1 q.1.1.2).2.2.1 (tripPar q.1.1.1 q.1.1.2).2.2.2.1
        (tripPar q.1.1.1 q.1.1.2).2.2.2.2))
      (encPair encLTIn (encPair (encList encUnary) (encList (encList encUnary))))
      (encList encTripleL) :=
    mapWithInput (f := fun (q : LTIn × (List ℕ × List (List ℕ))) (l : List ℕ) =>
      decTrip (tripPar q.1.1.1 q.1.1.2).1 (tripPar q.1.1.1 q.1.1.2).2.1
        (tripPar q.1.1.1 q.1.1.2).2.2.1 (tripPar q.1.1.1 q.1.1.2).2.2.2.1
        (tripPar q.1.1.1 q.1.1.2).2.2.2.2 l)
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      (decTrip_polyTime.comp (g := fun r : (LTIn × (List ℕ × List (List ℕ))) × List ℕ =>
        (tripPar r.1.1.1.1 r.1.1.1.2, r.2))
        ((hpar.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  have hbody := (ComputableInPolyTime.optionSome (encPair encTripleL (encList encTripleL))).comp
    (hw.prod hgs)
  have h := optionElimWithInput (encA := encLTIn)
    (encB := encPair (encList encUnary) (encList (encList encUnary))) (encC := encTripleOut)
    (value := fun x : LTIn => h1 (liftInst memb x.1.1 x.1.2 x.2.1 x.2.2))
    (fallback := fun _ => none)
    (body := fun x o => some (decTrip (tripPar x.1.1 x.1.2).1 (tripPar x.1.1 x.1.2).2.1
        (tripPar x.1.1 x.1.2).2.2.1 (tripPar x.1.1 x.1.2).2.2.2.1 (tripPar x.1.1 x.1.2).2.2.2.2 o.1,
      o.2.map (decTrip (tripPar x.1.1 x.1.2).1 (tripPar x.1.1 x.1.2).2.1
        (tripPar x.1.1 x.1.2).2.2.1 (tripPar x.1.1 x.1.2).2.2.2.1 (tripPar x.1.1 x.1.2).2.2.2.2)))
    hval (ComputableInPolyTime.const _) hbody
  have e : ltAlg memb h1 = fun x : LTIn =>
      (h1 (liftInst memb x.1.1 x.1.2 x.2.1 x.2.2)).elim none fun o =>
        some (decTrip (tripPar x.1.1 x.1.2).1 (tripPar x.1.1 x.1.2).2.1
          (tripPar x.1.1 x.1.2).2.2.1 (tripPar x.1.1 x.1.2).2.2.2.1 (tripPar x.1.1 x.1.2).2.2.2.2 o.1,
        o.2.map (decTrip (tripPar x.1.1 x.1.2).1 (tripPar x.1.1 x.1.2).2.1
          (tripPar x.1.1 x.1.2).2.2.1 (tripPar x.1.1 x.1.2).2.2.2.1
          (tripPar x.1.1 x.1.2).2.2.2.2)) := by
    funext x
    unfold ltAlg
    cases h1 (liftInst memb x.1.1 x.1.2 x.2.1 x.2.2) <;> rfl
  rw [e]
  exact h

end PolyTime

/-! ### The sub-step -/

/-- **The liftable triples on the coset** (`group:lifting-the-triples`): the statement of
`ModAlg3.liftTransport_step`. The instance `liftInst` of `group:cohomology-problem` with `j = 1`
on `U ⊗ V^*` is valid (`liftInst_valid`); `group:h1-transport` (`group_h1_transport`) computes
its transporter, which is the set of `k ∈ Δ` with `h₀ k` liftable (`liftInst_sem`, from
`liftable_triples_transport`); and the answer decodes into listed triples (`decTrip_spec`,
`cosetOutSpec_comap`). -/
theorem liftTransport_exists : ∃ lt : (ModuleCompatInst × (SocleOut × SocleOut)) ×
      (TripleL × List TripleL) → TripleOut,
    ComputableInPolyTime lt (encPair (encPair ModuleCompatInst.enc SocleOut.encPair')
      (encPair encTripleL (encList encTripleL))) encTripleOut ∧
    ∀ I d w ks (wT : Triple I d) (kTs : List (Triple I d)), LayerOK I d → TripleRep I d w wT →
      List.Forall₂ (TripleRep I d) ks kTs →
      ∀ (hQ : IsGroupTable I.base.Q) θ θ' β,
        I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ' →
        I.base.BetaOK hQ β → wT ∈ tripleGroup I d → wT ∈ DiagCompat I d hQ θ θ' β →
        (∀ k ∈ kTs, k ∈ tripleGroup I d) →
        (∀ h, h ∈ Subgroup.closure {k | k ∈ kTs} ↔
          h ∈ tripleGroup I d ∧ wT * h ∈ DiagCompat I d hQ θ θ' β) →
          CosetOutSpec (TripleRep I d) (Subgroup.closure {k | k ∈ kTs})
            {k | wT * k ∈ Liftable I d hQ θ θ' β} (lt ((I, d), (w, ks))) := by
  obtain ⟨memb, hmembP, hmemb⟩ := Cited.sims71_membership
  obtain ⟨h1, hh1P, hh1⟩ := group_h1_transport
  exact ⟨ltAlg memb h1, ltAlg_polyTime hmembP hh1P,
    fun I d w ks wT kTs hL hw hks hQ θ θ' β hθ hθ' hβ hwG hwD hkG hcl =>
      ltAlg_spec hmemb hh1 I d w ks wT kTs hL hw hks hQ θ θ' β hθ hθ' hβ hwG hwD hkG hcl⟩

end GroupIso.GroupIsoSec.ModAlg4
