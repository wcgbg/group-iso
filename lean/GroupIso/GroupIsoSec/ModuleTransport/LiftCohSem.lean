import GroupIso.GroupIsoSec.ModuleTransport.LiftCohValid

/-!
# The transporter of the instance of `group:h1-transport` is the set of liftable triples

`group:lifting-the-triples`, in the proof of `group:module-transport`: "the liftable triples form exactly
`h₀ Trans_Δ([z], h₀⁻¹ [z'])`". This proves `ModAlg4.liftInst_sem` (`liftInst_sem'`), in the
coordinates of `liftInst`; it is `liftable_triples_transport` (`ModuleCompat.lean`), item 4, for
matrices.

* `liftable_iff_cob`: a triple `x = (u, v, g)` compatible on both layers lifts exactly when
  `u z(q) v⁻¹ - z'(β_g q)` is a coboundary for the target action (`lift_block_iff`: the upper
  right block of `group:module-condition`, multiplied by `θ_V(q)⁻¹ v⁻¹`);
* `trans_iff_cob`: `tripHom k` lies in the transporter of the instance exactly when
  `u_k z(β_k⁻¹ q) v_k⁻¹ - y(q)` is a coboundary for the source action;
* `cob_conj`: the two conditions correspond under `T ↦ u₀ T v₀⁻¹` and `q ↦ β_k q`, for
  `x = h₀ k` (the substitution of `ModuleCompat.lean`).
-/

namespace GroupIso.GroupIsoSec.ModAlg5

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 GroupIso.GroupIsoSec.ModAlg3
  GroupIso.GroupIsoSec.ModAlg4 GroupIso.CayleyTable Matrix

/-! ### Matrix lemmas -/

section MatrixLemmas

variable {K : Type*} [Field K] {s t : ℕ}

/-- **The upper right block of `group:module-condition`** (`group:lifting-the-triples`): for
`v B = B' v`, the equation `u C + t B = A' t + C' v` holds exactly when
`u (C B⁻¹) v⁻¹ - C' B'⁻¹ = A' (t v⁻¹) B'⁻¹ - t v⁻¹` (`blockLift_iff_cocycleLift`). -/
theorem lift_block_iff (u : GL (Fin s) K) (v : GL (Fin t) K) {A' : Matrix (Fin s) (Fin s) K}
    {B Bi B' B'i : Matrix (Fin t) (Fin t) K} {C C' tm : Matrix (Fin s) (Fin t) K}
    (hB : B * Bi = 1) (hBi : Bi * B = 1) (hB'i : B'i * B' = 1)
    (hv : v.val * B = B' * v.val) :
    u.val * C + tm * B = A' * tm + C' * v.val ↔
      u.val * (C * Bi) * (v⁻¹).val - C' * B'i = A' * (tm * (v⁻¹).val) * B'i - tm * (v⁻¹).val := by
  -- `B⁻¹ v⁻¹ = v⁻¹ B'⁻¹`
  have hBiv : Bi * (v⁻¹).val = (v⁻¹).val * B'i := by
    calc Bi * (v⁻¹).val = (v⁻¹).val * B'i * (B' * v.val) * Bi * (v⁻¹).val := by
          rw [Matrix.mul_assoc ((v⁻¹).val), ← Matrix.mul_assoc B'i, hB'i, Matrix.one_mul,
            ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = (v⁻¹).val * B'i * (v.val * B) * Bi * (v⁻¹).val := by rw [hv]
      _ = (v⁻¹).val * B'i * (v.val * (B * Bi) * (v⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = (v⁻¹).val * B'i := by
          rw [hB, Matrix.mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  have hR : Bi * (v⁻¹).val * (v.val * B) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v⁻¹).val, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul, hBi]
  have key : (u.val * C + tm * B - (A' * tm + C' * v.val)) * (Bi * (v⁻¹).val) =
      u.val * (C * Bi) * (v⁻¹).val - C' * B'i - (A' * (tm * (v⁻¹).val) * B'i - tm * (v⁻¹).val) := by
    have e1 : u.val * C * (Bi * (v⁻¹).val) = u.val * (C * Bi) * (v⁻¹).val := by
      simp only [Matrix.mul_assoc]
    have e2 : tm * B * (Bi * (v⁻¹).val) = tm * (v⁻¹).val := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hB, Matrix.one_mul]
    have e3 : A' * tm * (Bi * (v⁻¹).val) = A' * (tm * (v⁻¹).val) * B'i := by
      rw [hBiv]; simp only [Matrix.mul_assoc]
    have e4 : C' * v.val * (Bi * (v⁻¹).val) = C' * B'i := by
      rw [hBiv, Matrix.mul_assoc, ← Matrix.mul_assoc v.val, ← Units.val_mul, mul_inv_cancel,
        Units.val_one, Matrix.one_mul]
    rw [Matrix.sub_mul, Matrix.add_mul, Matrix.add_mul, e1, e2, e3, e4]
    abel
  rw [← sub_eq_zero, ← sub_eq_zero (a := u.val * (C * Bi) * (v⁻¹).val - C' * B'i), ← key]
  constructor
  · intro h
    rw [h, Matrix.zero_mul]
  · intro h
    have := congrArg (· * (v.val * B)) h
    simp only [Matrix.zero_mul] at this
    rwa [Matrix.mul_assoc, hR, Matrix.mul_one] at this

/-- **Transporting the coboundary condition** along `(u, v)` over `τ` and the substitution `σ`:
if `Ft(q') = u Fs(σ q') v⁻¹`, `u A(r) = A'(τ r) u` and `B(r) v⁻¹ = v⁻¹ B'(τ r)`, then `Fs` is a
coboundary for `(A, B)` exactly when `Ft` is one for `(A' ∘ τ ∘ σ, B' ∘ τ ∘ σ)`. -/
theorem cob_conj {G : Type*} {A A' : G → Matrix (Fin s) (Fin s) K}
    {B B' : G → Matrix (Fin t) (Fin t) K} (σ τ : G ≃ G) (u : GL (Fin s) K) (v : GL (Fin t) K)
    (hu : ∀ r, u.val * A r = A' (τ r) * u.val) (hv : ∀ r, B r * (v⁻¹).val = (v⁻¹).val * B' (τ r))
    {Fs Ft : G → Matrix (Fin s) (Fin t) K} (hF : ∀ q', Ft q' = u.val * Fs (σ q') * (v⁻¹).val) :
    (∃ T : Matrix (Fin s) (Fin t) K, ∀ q, Fs q = A q * T * B q - T) ↔
      ∃ T' : Matrix (Fin s) (Fin t) K, ∀ q', Ft q' = A' (τ (σ q')) * T' * B' (τ (σ q')) - T' := by
  constructor
  · rintro ⟨T, hT⟩
    refine ⟨u.val * T * (v⁻¹).val, fun q' => ?_⟩
    rw [hF, hT, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc u.val * (A (σ q') * T * B (σ q')) * (v⁻¹).val
        = (u.val * A (σ q')) * T * (B (σ q') * (v⁻¹).val) := by simp only [Matrix.mul_assoc]
      _ = (A' (τ (σ q')) * u.val) * T * ((v⁻¹).val * B' (τ (σ q'))) := by rw [hu, hv]
      _ = A' (τ (σ q')) * (u.val * T * (v⁻¹).val) * B' (τ (σ q')) := by
          simp only [Matrix.mul_assoc]
  · rintro ⟨T', hT'⟩
    refine ⟨(u⁻¹).val * T' * v.val, fun q => ?_⟩
    have hu' : (u⁻¹).val * A' (τ q) = A q * (u⁻¹).val :=
      calc (u⁻¹).val * A' (τ q) = (u⁻¹).val * A' (τ q) * (u.val * (u⁻¹).val) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = (u⁻¹).val * (A' (τ q) * u.val) * (u⁻¹).val := by simp only [Matrix.mul_assoc]
        _ = (u⁻¹).val * (u.val * A q) * (u⁻¹).val := by rw [hu]
        _ = A q * (u⁻¹).val := by
            rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              Matrix.one_mul]
    have hv' : B' (τ q) * v.val = v.val * B q :=
      calc B' (τ q) * v.val = (v.val * (v⁻¹).val) * B' (τ q) * v.val := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
        _ = v.val * ((v⁻¹).val * B' (τ q)) * v.val := by simp only [Matrix.mul_assoc]
        _ = v.val * (B q * (v⁻¹).val) * v.val := by rw [hv]
        _ = v.val * B q := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
              Units.val_one, Matrix.mul_one]
    have hFs : Fs q = (u⁻¹).val * Ft (σ.symm q) * v.val := by
      rw [hF, Equiv.apply_symm_apply]
      simp only [← Matrix.mul_assoc]
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_assoc,
        ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one]
    rw [hFs, hT', Equiv.apply_symm_apply, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    calc (u⁻¹).val * (A' (τ q) * T' * B' (τ q)) * v.val
        = ((u⁻¹).val * A' (τ q)) * T' * (B' (τ q) * v.val) := by simp only [Matrix.mul_assoc]
      _ = (A q * (u⁻¹).val) * T' * (v.val * B q) := by rw [hu', hv']
      _ = A q * ((u⁻¹).val * T' * v.val) * B q := by simp only [Matrix.mul_assoc]

/-- From `v B = B' v`: `B v⁻¹ = v⁻¹ B'`. -/
theorem inv_compat {n : ℕ} (v : GL (Fin n) K) {B B' : Matrix (Fin n) (Fin n) K}
    (h : v.val * B = B' * v.val) : B * (v⁻¹).val = (v⁻¹).val * B' :=
  calc B * (v⁻¹).val = ((v⁻¹).val * v.val) * B * (v⁻¹).val := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ = (v⁻¹).val * (v.val * B) * (v⁻¹).val := by simp only [Matrix.mul_assoc]
    _ = (v⁻¹).val * (B' * v.val) * (v⁻¹).val := by rw [h]
    _ = (v⁻¹).val * B' := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.mul_one]

end MatrixLemmas

/-! ### The liftable triples -/

section Lift

variable {I : ModuleCompatInst} {d : SocleOut × SocleOut} {hQ : IsGroupTable I.base.Q}
  {θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

/-- **A triple compatible on both layers lifts exactly when `u z v⁻¹ - z' ∘ β_g` is a coboundary**
(`group:lifting-the-triples`, `liftable_triples_transport` item 3): `x = (u, v, g)` lifts to
`P' [[u, t], [0, v]] P⁻¹` exactly when
`u z(q) v⁻¹ - z'(β_g q) = θ'_U(β_g q) T θ'_V(β_g q)⁻¹ - T` with `T = t v⁻¹`, where
`z(q) = C(q) θ_V(q)⁻¹` and `z'(r) = C'(r) θ'_V(r)⁻¹` are the cocycles of the two modules. -/
theorem liftable_iff_cob [Fact I.base.p.Prime] (hs : d.1.s ≤ I.a) (hP : IsUnit (srcP I d))
    (hinv : letI := hQ.group; Invariant θ (colSpan d.1.s (srcP I d))) (hP' : IsUnit (tgtP I d))
    (hinv' : letI := hQ.group; Invariant θ' (colSpan d.1.s (tgtP I d))) {x : Triple I d}
    (hg : x.2.2 ∈ I.base.Γ)
    (hc : letI := hQ.group; ∀ q,
      x.1.val * upperLeft d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) =
          upperLeft d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨x.2.2, hg⟩ q) * tgtP I d) * x.1.val ∧
        x.2.1.val * lowerRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) =
          lowerRight d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨x.2.2, hg⟩ q) * tgtP I d) * x.2.1.val) :
    letI := hQ.group
    x ∈ Liftable I d hQ θ θ' β ↔ ∃ T : Matrix (Fin d.1.s) (Fin (I.a - d.1.s)) (ZMod I.base.p),
      ∀ q, x.1.val * (upperRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) *
            quotRep θ d.1.s (srcP I d) hP hinv q⁻¹) * (x.2.1⁻¹).val -
          upperRight d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨x.2.2, hg⟩ q) * tgtP I d) *
            quotRep θ' d.1.s (tgtP I d) hP' hinv' (β ⟨x.2.2, hg⟩ q)⁻¹ =
        subRep θ' d.1.s (tgtP I d) hP' hinv' hs (β ⟨x.2.2, hg⟩ q) * T *
            quotRep θ' d.1.s (tgtP I d) hP' hinv' (β ⟨x.2.2, hg⟩ q)⁻¹ - T := by
  let _ := hQ.group
  set σ := β ⟨x.2.2, hg⟩
  have hXb : ∀ q, (srcP I d)⁻¹ * θ q * srcP I d =
      blockMat d.1.s (subRep θ d.1.s (srcP I d) hP hinv hs q)
        (upperRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d)) (quotRep θ d.1.s (srcP I d) hP hinv q) :=
    fun q => (blockMat_eq hs (fun i j hi hj => lower_zero hP hinv q i j hi hj)).symm
  have hX'b : ∀ r, (tgtP I d)⁻¹ * θ' r * tgtP I d =
      blockMat d.1.s (subRep θ' d.1.s (tgtP I d) hP' hinv' hs r)
        (upperRight d.1.s ((tgtP I d)⁻¹ * θ' r * tgtP I d))
        (quotRep θ' d.1.s (tgtP I d) hP' hinv' r) :=
    fun r => (blockMat_eq hs (fun i j hi hj => lower_zero hP' hinv' r i j hi hj)).symm
  -- the equation of a lift, blockwise
  have hblk : ∀ (tm : Matrix (Fin d.1.s) (Fin (I.a - d.1.s)) (ZMod I.base.p)) q,
      liftMat I d x tm * θ q = θ' (σ q) * liftMat I d x tm ↔
        x.1.val * upperRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) +
            tm * quotRep θ d.1.s (srcP I d) hP hinv q =
          subRep θ' d.1.s (tgtP I d) hP' hinv' hs (σ q) * tm +
            upperRight d.1.s ((tgtP I d)⁻¹ * θ' (σ q) * tgtP I d) * x.2.1.val := by
    intro tm q
    rw [liftMat, conj_comm_iff hP hP']
    conv_lhs => rw [hXb q, hX'b (σ q), blockMat_mul hs, blockMat_mul hs]
    constructor
    · intro h
      exact (blockMat_inj hs h).2.1
    · intro h
      rw [h]
      congr 1
      · exact (hc q).1
      · exact (hc q).2
  constructor
  · rintro ⟨_, tm, -, hcomp⟩
    refine ⟨tm * (x.2.1⁻¹).val, fun q => ?_⟩
    have E1 := (hblk tm q).1 (hcomp q)
    exact (lift_block_iff x.1 x.2.1 (hom_mul_inv _ q) (hom_inv_mul _ q)
      (hom_inv_mul (quotRep θ' d.1.s (tgtP I d) hP' hinv') (σ q))
      (hc q).2).1 E1
  · rintro ⟨T, hT⟩
    refine ⟨hg, T * x.2.1.val, ?_, fun q => (hblk _ q).2 ?_⟩
    · exact (hP'.mul (blockMat_isUnit hs _ x.1.isUnit x.2.1.isUnit)).mul
        ((Matrix.isUnit_nonsing_inv_iff).2 hP)
    · refine (lift_block_iff x.1 x.2.1 (hom_mul_inv _ q) (hom_inv_mul _ q)
      (hom_inv_mul (quotRep θ' d.1.s (tgtP I d) hP' hinv') (σ q))
        (hc q).2).2 ?_
      have e : T * x.2.1.val * (x.2.1⁻¹).val = T := by
        rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      rw [e]
      exact hT q

end Lift

/-! ### The transporter of the instance -/

section Sem

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))

include hmemb in
/-- **The transporter of the instance is the set of liftable triples** (`group:lifting-the-triples`); the
statement of `ModAlg4.liftInst_sem`. With the action data of `liftInst_actions_canon` and the
zero translation, `tripHom k` lies in `Trans_Δ([z], [y])` exactly when
`u_k z(β_k⁻¹ q) v_k⁻¹ - y(q)` is a coboundary (`mem_trivial_iff`, `toQ_act`); after the
substitution `q ↦ β_k q` and `T ↦ u₀ T v₀⁻¹` (`cob_conj`) this is the condition of
`liftable_iff_cob` for `h₀ k`. -/
theorem liftInst_sem' (I : ModuleCompatInst) (d : SocleOut × SocleOut) [Fact I.base.p.Prime]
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
          wT * k ∈ Liftable I d hQ θ θ' β) := by
  let _ := hQ.group
  have hI := hL.valid
  obtain ⟨hP, hs, hcol, hP', hcol'⟩ := socle_facts hL hQ hθ hθ'
  have hinv : Invariant θ (colSpan d.1.s (srcP I d)) := hcol ▸ socle_invariant θ
  have hinv' : Invariant θ' (colSpan d.1.s (tgtP I d)) := hcol' ▸ socle_invariant θ'
  have hg0 : wT.2.2 ∈ I.base.Γ := hwG.2.2
  obtain ⟨_, hc0⟩ := id hwD
  obtain ⟨ρ, α, β', hA, hAρ, hBρ, hαβ⟩ :=
    liftInst_actions_canon (w := w) hmemb hL hbs hbt hks hθ hθ' hβ hwD hkG hcl
  refine ⟨ρ, α, β', hA, liftInst_cocycleOK_zero ρ α β', fun k hk => ?_⟩
  have hA' : ∀ q, ρ 0 q = subRep θ d.1.s (srcP I d) hP hinv hs q := hAρ
  have hB' : ∀ q, ρ 1 q = quotRep θ d.1.s (srcP I d) hP hinv q := hBρ
  have hinvV : (fun q => (quotRep θ d.1.s (srcP I d) hP hinv q)⁻¹) =
      fun q => quotRep θ d.1.s (srcP I d) hP hinv q⁻¹ :=
    funext (hom_nonsing_inv (quotRep θ d.1.s (srcP I d) hP hinv))
  have hzx : toQ ((liftInst memb I d w ks).decCochain hQ (liftInst memb I d w ks).x) =
      fun q => upperRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) *
        quotRep θ d.1.s (srcP I d) hP hinv q⁻¹ :=
    funext (toQ_zCoch hmemb hI hs hθ hP hinv)
  have hzy : toQ ((liftInst memb I d w ks).decCochain hQ (liftInst memb I d w ks).y) =
      fun q => (wT.1⁻¹).val * (upperRight d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨wT.2.2, hg0⟩ q) * tgtP I d) *
        quotRep θ' d.1.s (tgtP I d) hP' hinv' (β ⟨wT.2.2, hg0⟩ q)⁻¹) * wT.2.1.val :=
    funext (toQ_yCoch hmemb hI hs hw hβ hθ' hP' hinv' hg0)
  -- the element of the instance group
  have hmem : tripHom hbs hbt k ∈ (liftInst memb I d w ks).base.Γ := by
    rw [liftInst_Γ hbs hbt memb w hks]
    exact ⟨k, hk, rfl⟩
  obtain ⟨k', -, hkk, hα0, hα1, hkΓ, hβg⟩ := hαβ ⟨_, hmem⟩
  obtain rfl : k' = k := tripHom_injective hbs hbt hkk
  -- `h₀ k` is compatible on both layers
  obtain ⟨-, hxD⟩ := (hcl k').1 hk
  obtain ⟨hgx, hcx⟩ := id hxD
  have hσx : ∀ q, β ⟨(wT * k').2.2, hgx⟩ q = β ⟨wT.2.2, hg0⟩ (β ⟨k'.2.2, hkΓ⟩ q) := by
    intro q
    have e : (⟨(wT * k').2.2, hgx⟩ : I.base.Γ) = ⟨wT.2.2, hg0⟩ * ⟨k'.2.2, hkΓ⟩ := Subtype.ext rfl
    rw [e, map_mul, MulAut.mul_apply]
  -- the transporter condition is a coboundary condition at the source
  have key : (liftInst memb I d w ks).act hQ α β' ⟨_, hmem⟩
        ((liftInst memb I d w ks).decCochain hQ (liftInst memb I d w ks).x) +
        (0 : (liftInst memb I d w ks).base.Γ → (liftInst memb I d w ks).Cochain hQ) ⟨_, hmem⟩ -
        (liftInst memb I d w ks).decCochain hQ (liftInst memb I d w ks).y ∈
        (liftInst memb I d w ks).Psp hQ ρ ↔
      ∃ T : Matrix (Fin d.1.s) (Fin (I.a - d.1.s)) (ZMod I.base.p), ∀ q,
        k'.1.val * (upperRight d.1.s ((srcP I d)⁻¹ * θ ((β ⟨k'.2.2, hkΓ⟩)⁻¹ q) * srcP I d) *
            quotRep θ d.1.s (srcP I d) hP hinv ((β ⟨k'.2.2, hkΓ⟩)⁻¹ q)⁻¹) * (k'.2.1⁻¹).val -
          (wT.1⁻¹).val * (upperRight d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨wT.2.2, hg0⟩ q) * tgtP I d) *
            quotRep θ' d.1.s (tgtP I d) hP' hinv' (β ⟨wT.2.2, hg0⟩ q)⁻¹) * wT.2.1.val =
        subRep θ d.1.s (srcP I d) hP hinv hs q * T * quotRep θ d.1.s (srcP I d) hP hinv q⁻¹ -
          T := by
    rw [Psp_eq_trivial, mem_trivial_iff ρ hA' hB', hinvV]
    have hF : toQ ((liftInst memb I d w ks).act hQ α β' ⟨_, hmem⟩
          ((liftInst memb I d w ks).decCochain hQ (liftInst memb I d w ks).x) +
          (0 : (liftInst memb I d w ks).base.Γ → (liftInst memb I d w ks).Cochain hQ) ⟨_, hmem⟩ -
          (liftInst memb I d w ks).decCochain hQ (liftInst memb I d w ks).y) =
        fun q => k'.1.val * (upperRight d.1.s ((srcP I d)⁻¹ * θ ((β ⟨k'.2.2, hkΓ⟩)⁻¹ q) *
              srcP I d) * quotRep θ d.1.s (srcP I d) hP hinv ((β ⟨k'.2.2, hkΓ⟩)⁻¹ q)⁻¹) *
            (k'.2.1⁻¹).val -
          (wT.1⁻¹).val * (upperRight d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨wT.2.2, hg0⟩ q) * tgtP I d) *
            quotRep θ' d.1.s (tgtP I d) hP' hinv' (β ⟨wT.2.2, hg0⟩ q)⁻¹) * wT.2.1.val := by
      funext q
      have hsum : ∀ a b c : (liftInst memb I d w ks).Cochain hQ,
          toQ (a + b - c) q = toQ a q + toQ b q - toQ c q := fun _ _ _ => rfl
      have h0 : toQ ((0 : (liftInst memb I d w ks).base.Γ → (liftInst memb I d w ks).Cochain hQ)
          ⟨_, hmem⟩) q = 0 := rfl
      rw [hsum, h0, add_zero, toQ_act α β' _ _ q hα0 hα1, hzx, hzy, hβg,
        ← Matrix.coe_units_inv]
    rw [hF]
    rfl
  have htrans : tripHom hbs hbt k' ∈ (liftInst memb I d w ks).Trans hQ ρ α β' 0 ↔
      ∃ T : Matrix (Fin d.1.s) (Fin (I.a - d.1.s)) (ZMod I.base.p), ∀ q,
        k'.1.val * (upperRight d.1.s ((srcP I d)⁻¹ * θ ((β ⟨k'.2.2, hkΓ⟩)⁻¹ q) * srcP I d) *
            quotRep θ d.1.s (srcP I d) hP hinv ((β ⟨k'.2.2, hkΓ⟩)⁻¹ q)⁻¹) * (k'.2.1⁻¹).val -
          (wT.1⁻¹).val * (upperRight d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨wT.2.2, hg0⟩ q) * tgtP I d) *
            quotRep θ' d.1.s (tgtP I d) hP' hinv' (β ⟨wT.2.2, hg0⟩ q)⁻¹) * wT.2.1.val =
        subRep θ d.1.s (srcP I d) hP hinv hs q * T * quotRep θ d.1.s (srcP I d) hP hinv q⁻¹ -
          T := by
    constructor
    · rintro ⟨g, hg1, hgm⟩
      obtain rfl : g = ⟨_, hmem⟩ := Subtype.ext hg1
      exact key.1 hgm
    · intro h
      exact ⟨⟨_, hmem⟩, rfl, key.2 h⟩
  rw [htrans, liftable_iff_cob hs hP hinv hP' hinv' hgx hcx]
  simp only [hσx]
  -- the substitution `q ↦ β_k q` and `T ↦ u₀ T v₀⁻¹`
  have hv : ∀ r, quotRep θ d.1.s (srcP I d) hP hinv r⁻¹ * (wT.2.1⁻¹).val =
      (wT.2.1⁻¹).val * quotRep θ' d.1.s (tgtP I d) hP' hinv' ((β ⟨wT.2.2, hg0⟩) r)⁻¹ := by
    intro r
    have h : wT.2.1.val * quotRep θ d.1.s (srcP I d) hP hinv r⁻¹ =
        quotRep θ' d.1.s (tgtP I d) hP' hinv' ((β ⟨wT.2.2, hg0⟩) r)⁻¹ * wT.2.1.val := by
      have := (hc0 r⁻¹).2
      rw [map_inv (β ⟨wT.2.2, hg0⟩) r] at this
      exact this
    exact inv_compat wT.2.1 h
  refine cob_conj (A := fun q => subRep θ d.1.s (srcP I d) hP hinv hs q)
    (A' := fun r => subRep θ' d.1.s (tgtP I d) hP' hinv' hs r)
    (B := fun q => quotRep θ d.1.s (srcP I d) hP hinv q⁻¹)
    (B' := fun r => quotRep θ' d.1.s (tgtP I d) hP' hinv' r⁻¹)
    (β ⟨k'.2.2, hkΓ⟩).toEquiv (β ⟨wT.2.2, hg0⟩).toEquiv wT.1 wT.2.1 (fun r => (hc0 r).1) hv
    (fun q' => ?_)
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.inv_apply_self]
  rw [Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  · simp only [Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  · simp only [← Matrix.mul_assoc]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

end Sem

end GroupIso.GroupIsoSec.ModAlg5
