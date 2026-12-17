import GroupIso.GroupIsoSec.ModuleTransport.LiftCohActions

/-!
# The instance of `group:h1-transport` on `Hom(V, U)` is valid

`group:lifting-the-triples`, in the proof of `group:module-transport`: the data of `ModAlg4.liftInst`
satisfy `CohomTransInst.Valid` (`liftInst_valid'`, which proves `ModAlg4.liftInst_valid`).

* the listed points (`vecM`, read by `toQ_vecM`) decode to the cocycles of `ModuleCompat.lean`:
  `x` to `z(q) = C(q) θ_V(q)⁻¹` with `C(q)` the upper right block of `P⁻¹ θ(q) P` (`toQ_zCoch`), and
  `y` to `u₀⁻¹ z'(β_{g₀} q) v₀` (`toQ_yCoch`); both are cocycles (`isZ1_blockCocycle`,
  `isZ1_pullback`);
* `B^1` is invariant under compatible triples (`b1Sub_act`), and `Z^1` under all of `Γ`
  (`CohomAlg2.delta_act`);
* the listed vectors are well formed, of the dimension `s (a - s)` of `Z_B`.
-/

namespace GroupIso.GroupIsoSec.ModAlg5

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 GroupIso.GroupIsoSec.ModAlg3
  GroupIso.GroupIsoSec.ModAlg4 GroupIso.CayleyTable Matrix

/-! ### Matrix lemmas -/

section MatrixLemmas

variable {G : Type*} [Group G] {K : Type*} [Field K] {s t : ℕ}

theorem mem_z1Sub_of_isZ1 {A : G → Matrix (Fin s) (Fin s) K} {B : G → Matrix (Fin t) (Fin t) K}
    {F : G → Matrix (Fin s) (Fin t) K} (h : IsZ1 A B F) : F ∈ z1Sub A (fun q => B q⁻¹) := by
  intro q r
  simp only
  rw [h q r]
  abel

/-- **`B^1` is invariant under a compatible pair** `(u, v)` over `σ`: if `F(q) = A(q) T B(q)⁻¹ - T`
then `u F(σ⁻¹ q) v⁻¹ = A(q) T' B(q)⁻¹ - T'` with `T' = u T v⁻¹`. -/
theorem b1Sub_act {A : G →* Matrix (Fin s) (Fin s) K} {B : G →* Matrix (Fin t) (Fin t) K}
    (σ : G ≃* G) (u : GL (Fin s) K) (v : GL (Fin t) K) (hu : ∀ r, u.val * A r = A (σ r) * u.val)
    (hv : ∀ r, v.val * B r = B (σ r) * v.val) {F : G → Matrix (Fin s) (Fin t) K}
    (hF : F ∈ b1Sub A (fun q => B q⁻¹)) :
    (fun q => u.val * F (σ.symm q) * (v⁻¹).val) ∈ b1Sub A (fun q => B q⁻¹) := by
  obtain ⟨T, hT⟩ := hF
  refine ⟨u.val * T * (v⁻¹).val, fun q => ?_⟩
  simp only
  have h1 : u.val * A (σ.symm q) = A q * u.val := by rw [hu, MulEquiv.apply_symm_apply]
  have h2 : B ((σ.symm q)⁻¹) * (v⁻¹).val = (v⁻¹).val * B q⁻¹ := by
    have h := hv ((σ.symm q)⁻¹)
    rw [map_inv σ, MulEquiv.apply_symm_apply] at h
    calc B ((σ.symm q)⁻¹) * (v⁻¹).val
        = ((v⁻¹).val * v.val) * B ((σ.symm q)⁻¹) * (v⁻¹).val := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = (v⁻¹).val * (v.val * B ((σ.symm q)⁻¹)) * (v⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = (v⁻¹).val * (B q⁻¹ * v.val) * (v⁻¹).val := by rw [h]
      _ = (v⁻¹).val * B q⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mul_one]
  rw [hT, Matrix.mul_sub, Matrix.sub_mul]
  congr 1
  calc u.val * (A (σ.symm q) * T * B ((σ.symm q)⁻¹)) * (v⁻¹).val
      = (u.val * A (σ.symm q)) * T * (B ((σ.symm q)⁻¹) * (v⁻¹).val) := by
        simp only [Matrix.mul_assoc]
    _ = (A q * u.val) * T * ((v⁻¹).val * B q⁻¹) := by rw [h1, h2]
    _ = A q * (u.val * T * (v⁻¹).val) * B q⁻¹ := by simp only [Matrix.mul_assoc]

end MatrixLemmas

/-! ### The listed points -/

section Points

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
  {I : ModuleCompatInst} {d : SocleOut × SocleOut} {w : TripleL} {ks : List TripleL}
  {hQ : IsGroupTable I.base.Q}

theorem vecM_getD_eV (Z : FMat) (i : Fin d.1.s) (j : Fin (I.a - d.1.s)) :
    (ModAlg4.vecM d.1.s (I.a - d.1.s) Z).getD (eV memb I d w ks (i, j)) [] =
      [velt (Z.getD i []) j] := by
  have hlt : (j : ℕ) + (I.a - d.1.s) * i < d.1.s * (I.a - d.1.s) := by
    have h := lt_of_lt_of_eq (eV memb I d w ks (i, j)).2 liftInst_D
    rwa [eV_val] at h
  have h1 : ((j : ℕ) + (I.a - d.1.s) * i) / (I.a - d.1.s) = i := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt j.2, zero_add]
  have h2 : ((j : ℕ) + (I.a - d.1.s) * i) % (I.a - d.1.s) = j := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  rw [eV_val]
  dsimp only
  rw [ModAlg4.vecM, getD_map_range _ _ _ hlt, h1, h2]

/-- A listed cochain of matrices `Z(q)` (`vecM`) reads as `Z(q)`. -/
theorem toQ_vecM {n : ℕ} (Zs : ℕ → FMat) (q : TableGroup I.base.Q) (hq : q.1 < n)
    (i : Fin d.1.s) (j : Fin (I.a - d.1.s)) :
    toQ ((liftInst memb I d w ks).decCochain hQ
        ((List.range n).map fun q => ModAlg4.vecM d.1.s (I.a - d.1.s) (Zs q))) q i j =
      decMat (decFp I.base.p) d.1.s (I.a - d.1.s) (Zs q.1) i j := by
  rw [toQ_decCochain, getD_map_range _ _ _ hq, vecM_getD_eV]
  rfl

variable [Fact I.base.p.Prime]

include hmemb in
/-- **The listed source cocycle** (`group:lifting-the-triples`): `x(q) = C(q) θ_V(q)⁻¹`, with `C(q)` and
`θ_V(q)` the upper right and lower right blocks of `P⁻¹ θ(q) P`. -/
theorem toQ_zCoch (hI : I.Valid) (hs : d.1.s ≤ I.a)
    {θ : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hP : IsUnit (srcP I d)) (hinv : letI := hQ.group; Invariant θ (colSpan d.1.s (srcP I d)))
    (q : TableGroup I.base.Q) :
    letI := hQ.group
    toQ ((liftInst memb I d w ks).decCochain hQ (zCoch memb I d)) q =
      upperRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) *
        quotRep θ d.1.s (srcP I d) hP hinv q⁻¹ := by
  let _ := hQ.group
  have hX := xAt_dec hmemb hI hI.theta_len.1 hθ hP q
  have hU : IsUnit (quotRep θ d.1.s (srcP I d) hP hinv q) :=
    (Group.isUnit q).map (quotRep θ d.1.s (srcP I d) hP hinv)
  have hLR : decMat (decFp I.base.p) (I.a - d.1.s) (I.a - d.1.s)
      (lrMat I.base.p I.a d.1.s (xAt memb I d.1.P I.θ q.1)) =
      quotRep θ d.1.s (srcP I d) hP hinv q := by
    rw [lrMat_dec, hX]
    rfl
  ext i j
  rw [zCoch, toQ_vecM _ q q.2, zMat, rmul_dec, urMat_dec hs, hX,
    (invL_dec (I.a - d.1.s) (lrMat I.base.p I.a d.1.s (xAt memb I d.1.P I.θ q.1)) (hLR ▸ hU)).1,
    hLR, ← hom_nonsing_inv (quotRep θ d.1.s (srcP I d) hP hinv) q]
  rfl

include hmemb in
/-- **The listed pulled-back target cocycle** (`group:lifting-the-triples`):
`y(q) = u₀⁻¹ z'(β_{g₀} q) v₀`. -/
theorem toQ_yCoch (hI : I.Valid) (hs : d.1.s ≤ I.a) {wT : Triple I d} (hw : TripleRep I d w wT)
    {θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ} (hβ : I.base.BetaOK hQ β)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    (hP' : IsUnit (tgtP I d)) (hinv' : letI := hQ.group; Invariant θ' (colSpan d.1.s (tgtP I d)))
    (hg : wT.2.2 ∈ I.base.Γ) (q : TableGroup I.base.Q) :
    letI := hQ.group
    toQ ((liftInst memb I d w ks).decCochain hQ (yCoch memb I d w)) q =
      (wT.1⁻¹).val * (upperRight d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨wT.2.2, hg⟩ q) * tgtP I d) *
        quotRep θ' d.1.s (tgtP I d) hP' hinv' (β ⟨wT.2.2, hg⟩ q)⁻¹) * wT.2.1.val := by
  let _ := hQ.group
  set r := β ⟨wT.2.2, hg⟩ q
  have hb := betaOf_spec hmemb hI.base hQ hβ hw.2.2 hg
  have hr : (betaOf memb I.base.Q.length I.base.m I.base.Γgens I.base.βgens w.2.2).getD q.1 0 =
      r.1 := hb.2 q
  have hX := xAt_dec hmemb hI hI.theta_len.2 hθ' hP' r
  have hU : IsUnit (quotRep θ' d.1.s (tgtP I d) hP' hinv' r) :=
    (Group.isUnit r).map (quotRep θ' d.1.s (tgtP I d) hP' hinv')
  have hu : IsUnit (decMat (decFp I.base.p) d.1.s d.1.s w.1) := by
    rw [hw.1]; exact wT.1.isUnit
  have hLR : decMat (decFp I.base.p) (I.a - d.1.s) (I.a - d.1.s)
      (lrMat I.base.p I.a d.1.s (xAt memb I d.2.P I.θ' r.1)) =
      quotRep θ' d.1.s (tgtP I d) hP' hinv' r := by
    rw [lrMat_dec, hX]
    rfl
  ext i j
  rw [yCoch, toQ_vecM _ q q.2, rmul_dec, rmul_dec, hr, zMat, rmul_dec, urMat_dec hs, hX,
    (invL_dec (I.a - d.1.s) (lrMat I.base.p I.a d.1.s (xAt memb I d.2.P I.θ' r.1)) (hLR ▸ hU)).1,
    hLR, (invL_dec d.1.s w.1 hu).1, hw.1, hw.2.1, ← Matrix.coe_units_inv,
    ← hom_nonsing_inv (quotRep θ' d.1.s (tgtP I d) hP' hinv') r]
  simp only [Matrix.mul_assoc]
  rfl

end Points

/-! ### Well-formedness and the zero translations -/

section WF

variable {p : ℕ}

theorem units_wf (hp : 1 < p) (n : ℕ) : ∀ v ∈ units n, WellFormedVec p 1 n v := by
  intro v hv
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  split_ifs
  · exact ⟨rfl, fun x hx => by rw [List.mem_singleton] at hx; omega⟩
  · exact ⟨rfl, fun x hx => by rw [List.mem_singleton] at hx; omega⟩

theorem chunkL_wf (hp : 0 < p) (D : ℕ) (v : FVec) (t : ℕ) :
    WellFormedVec p 1 D (chunkL p D v t) := by
  refine ⟨by simp [chunkL], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact Nat.mod_lt _ hp⟩

theorem vecM_wf {s t : ℕ} (Z : FMat) (hZ : ∀ i j, velt (Z.getD i []) j < p) :
    WellFormedVec p 1 (s * t) (ModAlg4.vecM s t Z) := by
  refine ⟨by simp [ModAlg4.vecM], fun e he => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact hZ _ _⟩

theorem zeros_wf (hp : 0 < p) (n D : ℕ) :
    ∀ v ∈ List.replicate n (List.replicate D ([0] : FElt)), WellFormedVec p 1 D v := by
  intro v hv
  rw [List.eq_of_mem_replicate hv]
  refine ⟨by simp, fun e he => ?_⟩
  rw [List.eq_of_mem_replicate he]
  exact ⟨rfl, fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact hp⟩

end WF

section Zero

variable {memb : PermGrp × List ℕ → Option SLP} {I : ModuleCompatInst} {d : SocleOut × SocleOut}
  {w : TripleL} {ks : List TripleL} {hQ : IsGroupTable I.base.Q}

theorem getD_replicate_eq {α : Type*} (n i : ℕ) (x d : α) :
    (List.replicate n x).getD i d = if i < n then x else d := by
  by_cases h : i < n
  · rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_replicate]
    simp [h]
  · rw [List.getD_eq_default _ _ (by simpa using h)]
    simp [h]

theorem decCochain_zeros (n D : ℕ) :
    (liftInst memb I d w ks).decCochain hQ (List.replicate n (List.replicate D ([0] : FElt))) =
      0 := by
  funext g c
  show decFp I.base.p (((List.replicate n (List.replicate D ([0] : FElt))).getD _ []).getD c []) = 0
  rw [getD_replicate_eq]
  split_ifs
  · rw [getD_replicate_eq]
    split_ifs <;> simp [decFp]
  · simp [decFp]

/-- **The zero translation** is a cocycle of the affine action of the instance (`c = 0`). -/
theorem liftInst_cocycleOK_zero
    (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin ((liftInst memb I d w ks).d k)) (Fin ((liftInst memb I d w ks).d k))
        (ZMod I.base.p)))
    (α : (k : ℕ) → (liftInst memb I d w ks).base.Γ →*
      Matrix (Fin ((liftInst memb I d w ks).d k)) (Fin ((liftInst memb I d w ks).d k))
        (ZMod I.base.p))
    (β : (liftInst memb I d w ks).base.Γ →* TableAut hQ) :
    (liftInst memb I d w ks).CocycleOK hQ ρ α β 0 := by
  refine ⟨fun _ => zero_mem _, fun g k => ?_, fun r hr σ hσ => ?_⟩
  · show (0 : (liftInst memb I d w ks).Cochain hQ) -
      (0 + (liftInst memb I d w ks).act hQ α β g 0) ∈ (liftInst memb I d w ks).Psp hQ ρ
    rw [CohomAlg2.act_zero, add_zero, sub_zero]
    exact zero_mem _
  · show (0 : (liftInst memb I d w ks).Cochain hQ) -
      (liftInst memb I d w ks).decCochain hQ ((liftInst memb I d w ks).c.getD r []) ∈
        (liftInst memb I d w ks).Psp hQ ρ
    have hr' : r < ks.length := by simpa using hr
    have hc : (liftInst memb I d w ks).c.getD r [] = List.replicate I.base.Q.length
        (List.replicate (d.1.s * (I.a - d.1.s)) ([0] : FElt)) := by
      rw [List.getD_eq_getElem _ _ (by simpa using hr')]
      simp
    rw [hc, decCochain_zeros, sub_zero]
    exact zero_mem _

end Zero

/-! ### Validity -/

section Valid

theorem conjP_mul {K : Type*} [Field K] {G : Type*} [Monoid G] {a : ℕ}
    (θ : G →* Matrix (Fin a) (Fin a) K) {P : Matrix (Fin a) (Fin a) K} (hP : IsUnit P) (q r : G) :
    P⁻¹ * θ (q * r) * P = (P⁻¹ * θ q * P) * (P⁻¹ * θ r * P) := by
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hP
  rw [map_mul]
  calc P⁻¹ * (θ q * θ r) * P = P⁻¹ * θ q * (P * P⁻¹) * θ r * P := by
        rw [Matrix.mul_nonsing_inv P hdet]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = (P⁻¹ * θ q * P) * (P⁻¹ * θ r * P) := by simp only [Matrix.mul_assoc]

/-- **The source cocycle** `z(q) = C(q) θ_V(q)⁻¹` of a block upper triangular representation
`P⁻¹ θ P` (`group:lifting-the-triples`, `BlockRep.z_mul`). -/
theorem isZ1_srcCocycle {K : Type*} [Field K] {G : Type*} [Group G] {a s : ℕ}
    {θ : G →* Matrix (Fin a) (Fin a) K} {P : Matrix (Fin a) (Fin a) K} (hP : IsUnit P)
    (hinv : Invariant θ (colSpan s P)) (hs : s ≤ a) :
    IsZ1 (subRep θ s P hP hinv hs) (quotRep θ s P hP hinv)
      (fun q => upperRight s (P⁻¹ * θ q * P) * quotRep θ s P hP hinv q⁻¹) :=
  isZ1_blockCocycle _ _ (C := fun q => upperRight s (P⁻¹ * θ q * P)) fun q r =>
    upperRight_mul_of hs (X := fun q => P⁻¹ * θ q * P) (conjP_mul θ hP)
      (fun q i j hi hj => lower_zero hP hinv q i j hi hj) q r

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))

include hmemb in
/-- **The instance of `group:h1-transport` is valid** (`group:lifting-the-triples`); the statement of
`ModAlg4.liftInst_valid`. -/
theorem liftInst_valid' (I : ModuleCompatInst) (d : SocleOut × SocleOut) (w : TripleL)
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
    (liftInst memb I d w ks).Valid := by
  let _ := hQ.group
  have hI := hL.valid
  have hp := hI.base.prime
  have : Fact I.base.p.Prime := Fact.mk hp
  obtain ⟨hP, hs, hcol, hP', hcol'⟩ := socle_facts hL hQ hθ hθ'
  have hinv : Invariant θ (colSpan d.1.s (srcP I d)) := hcol ▸ socle_invariant θ
  have hinv' : Invariant θ' (colSpan d.1.s (tgtP I d)) := hcol' ▸ socle_invariant θ'
  have hbs : I.base.p ^ d.1.s ≤ I.budget :=
    le_trans (Nat.pow_le_pow_right hp.one_lt.le hs) hI.budget
  have hbt : I.base.p ^ (I.a - d.1.s) ≤ I.budget :=
    le_trans (Nat.pow_le_pow_right hp.one_lt.le (Nat.sub_le _ _)) hI.budget
  have hg0 : wT.2.2 ∈ I.base.Γ := hwG.2.2
  obtain ⟨_, hc0⟩ := id hwD
  obtain ⟨ρ0, α0, β0, hA0, -, -, -⟩ :=
    liftInst_actions_canon (w := w) hmemb hL hbs hbt hks hθ hθ' hβ hwD hkG hcl
  -- the two cocycles
  have hz := isZ1_srcCocycle hP hinv hs
  have hz' := isZ1_srcCocycle hP' hinv' hs
  have hy := isZ1_pullback (A := subRep θ d.1.s (srcP I d) hP hinv hs)
    (B := quotRep θ d.1.s (srcP I d) hP hinv) (A' := subRep θ' d.1.s (tgtP I d) hP' hinv' hs)
    (B' := quotRep θ' d.1.s (tgtP I d) hP' hinv') (β ⟨wT.2.2, hg0⟩).toMonoidHom wT.1 wT.2.1.val
    (fun q => (hc0 q).1) (fun q => (hc0 q).2) hz'
  have hzx : toQ ((liftInst memb I d w ks).decCochain hQ (zCoch memb I d)) =
      fun q => upperRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) *
        quotRep θ d.1.s (srcP I d) hP hinv q⁻¹ :=
    funext (toQ_zCoch hmemb hI hs hθ hP hinv)
  have hzy : toQ ((liftInst memb I d w ks).decCochain hQ (yCoch memb I d w)) =
      fun q => (wT.1⁻¹).val * (upperRight d.1.s ((tgtP I d)⁻¹ * θ' (β ⟨wT.2.2, hg0⟩ q) * tgtP I d) *
        quotRep θ' d.1.s (tgtP I d) hP' hinv' (β ⟨wT.2.2, hg0⟩ q)⁻¹) * wT.2.1.val :=
    funext (toQ_yCoch hmemb hI hs hw hβ hθ' hP' hinv' hg0)
  have hinvV : (fun q => (quotRep θ d.1.s (srcP I d) hP hinv q)⁻¹) =
      fun q => quotRep θ d.1.s (srcP I d) hP hinv q⁻¹ :=
    funext (hom_nonsing_inv (quotRep θ d.1.s (srcP I d) hP hinv))
  refine
    { base :=
        { prime := hp
          table := hQ
          gens := hI.base.gens
          perms := fun l hl => ?_
          beta_len := by simp
          beta := ⟨β0, hA0.2.2.1⟩ }
      degree_mem := Or.inl rfl
      factors := ?_
      degree := fun _ => (by decide : TensorShape.degree homShape ≤ 2)
      single := fun h => absurd (h : (1 : ℕ) = 2) (by norm_num)
      actions := ⟨ρ0, α0, β0, hA0⟩
      wf := ?_
      cochains_wf := ?_
      coeff := ?_
      subquotient := ?_
      budget := ?_ }
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
    obtain ⟨k, -, hk⟩ := ModAlg3.forall₂_mem_left hks he
    exact ⟨_, tripPerm_rep hbs hbt hk⟩
  · intro c hc f hf
    simp only [List.mem_singleton] at hc
    subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact ⟨by simp, rfl⟩
  · intro v hv
    rw [List.nil_append] at hv
    rw [liftInst_D]
    exact units_wf hp.one_lt _ v hv
  · intro f hf
    rw [liftInst_D, show I.base.Q.length ^ (liftInst memb I d w ks).j = I.base.Q.length from
      pow_one _]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (hf | hf) | hf | hf
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨by simp, fun u hu => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hu
        exact chunkL_wf hp.pos _ _ _⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨by simp, zeros_wf hp.pos _ _⟩
    · subst hf
      exact ⟨by simp [zCoch], fun u hu => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hu
        exact vecM_wf _ fun i j => rmul_velt_lt _ _ _ _ _ _ _⟩
    · subst hf
      exact ⟨by simp [yCoch], fun u hu => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hu
        exact vecM_wf _ fun i j => rmul_velt_lt _ _ _ _ _ _ _⟩
  · refine ⟨by rw [PBsp_eq_bot]; exact bot_le, fun ρ α β' _ =>
      ⟨fun q => ⟨by rw [NBsp_eq_top]; exact le_top, by rw [PBsp_eq_bot, Submodule.map_bot]⟩,
        fun g => ⟨by rw [NBsp_eq_top]; exact le_top, by rw [PBsp_eq_bot, Submodule.map_bot]⟩⟩⟩
  · intro ρ α β' hA
    obtain ⟨hAρ, hBρ, hαβ⟩ := actionsOK_spec hmemb hL hbs hbt hks hθ hθ' hβ hwD hkG hcl hA
    have hA' : ∀ q, ρ 0 q = subRep θ d.1.s (srcP I d) hP hinv hs q := hAρ
    have hB' : ∀ q, ρ 1 q = quotRep θ d.1.s (srcP I d) hP hinv q := hBρ
    have hLq := lqList_dec (w := w) (ks := ks) hmemb hL hθ hθ' hAρ hBρ
    have hNsp := mem_Nsp_iff ρ _ _ hA' hB' hLq
    have hcoc := isCocycle_iff ρ hA' hB'
    have hxc : (liftInst memb I d w ks).IsCocycle hQ ρ
        ((liftInst memb I d w ks).decCochain hQ (zCoch memb I d)) := by
      rw [hcoc, hinvV, hzx]
      exact mem_z1Sub_of_isZ1 hz
    have hyc : (liftInst memb I d w ks).IsCocycle hQ ρ
        ((liftInst memb I d w ks).decCochain hQ (yCoch memb I d w)) := by
      rw [hcoc, hinvV, hzy]
      exact mem_z1Sub_of_isZ1 hy
    refine ⟨fun f hf => ?_, ?_, fun g f hf => ?_, fun g f hf => ?_,
      ⟨0, liftInst_cocycleOK_zero ρ α β'⟩, (hNsp _).2 hxc, (hNsp _).2 hyc⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with (hf | hf) | hf | hf
      · exact (hNsp _).1 (Submodule.mem_sup_left (Submodule.subset_span ⟨f, hf, rfl⟩))
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hf
        rw [decCochain_zeros]
        exact CohomAlg2.isCocycle_zero
      · subst hf; exact hxc
      · subst hf; exact hyc
    · rw [Psp_eq_trivial]
      exact le_sup_right
    · rw [hNsp] at hf ⊢
      refine ⟨fun q => by rw [NBsp_eq_top]; trivial, fun q => ?_⟩
      rw [CohomAlg2.delta_act hQ hp hA g f]
      have h0 := hf.2 (fun t => (β' g)⁻¹ (q t))
      rw [PBsp_eq_bot, Submodule.mem_bot] at h0 ⊢
      simp only [h0, Matrix.mulVec_zero]
    · rw [Psp_eq_trivial] at hf ⊢
      rw [mem_trivial_iff ρ hA' hB', hinvV] at hf ⊢
      obtain ⟨k, hk, -, hα0, hα1, hkΓ, hβg⟩ := hαβ g
      obtain ⟨hg, hck⟩ := selfCompat hwD hcl hk
      have hact : toQ ((liftInst memb I d w ks).act hQ α β' g f) =
          fun q => k.1.val * toQ f ((β ⟨k.2.2, hg⟩).symm q) * (k.2.1⁻¹).val := by
        funext q
        rw [toQ_act α β' g f q hα0 hα1, Matrix.coe_units_inv, hβg]
        rfl
      rw [hact]
      exact b1Sub_act (β ⟨k.2.2, hg⟩) k.1 k.2.1 (fun r => (hck r).1) (fun r => (hck r).2) hf
  · show I.base.p ^ [d.1.s, I.a - d.1.s].sum ≤ I.budget
    simp only [List.sum_cons, List.sum_nil, add_zero]
    rw [Nat.add_sub_cancel' hs]
    exact hI.budget

end Valid

end GroupIso.GroupIsoSec.ModAlg5
