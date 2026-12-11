import GroupIso.GroupIsoSec.ModuleTransport.LiftCohNsp
import GroupIso.GroupIsoSec.ModuleTransport.SocleAllowed

/-!
# The actions of the instance of `group:h1-transport` on `Hom(V, U)`

`group:lifting-the-triples`, in the proof of `group:module-transport`. For the instance
`ModAlg4.liftInst`, with adapted bases `P`, `P'` and `X_q = P⁻¹ θ(q) P`:

* the listed blocks decode to the blocks of `X_q` and to products (`lrMat_dec`, `urMat_dec`,
  `rmul_dec`, `xAt_dec`);
* `Q` acts on the arguments by `θ_U(q) = (X_q)_{UL}` and `θ_V(q) = (X_q)_{LR}`, the triples
  `k = (u, v, g)` of `Δ` act by `u`, `v` and `β_g` (`liftInst_actions_canon`), compatibly because a
  triple of `Δ` intertwines `θ_U` and `θ_V` with themselves (`selfCompat`): `h₀` and `h₀ k` are
  compatible on both layers;
* these are the only action data (`actionsOK_spec`);
* `lqList` decodes to the matrices of `Q` on `Z_B` (`lqList_dec`, by `decMat_tensorMatP`).
-/

namespace GroupIso.GroupIsoSec.ModAlg5

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 GroupIso.GroupIsoSec.ModAlg3
  GroupIso.GroupIsoSec.ModAlg4 GroupIso.CayleyTable Matrix

/-! ### Decoding the listed blocks -/

section Decode

variable {p : ℕ} [Fact p.Prime]

local notation "M[" n "] " A => decMat (decFp p) n n A

theorem lrMat_dec (a s : ℕ) (A : FMat) : (M[a - s] (lrMat p a s A)) = lowerRight s (M[a] A) := by
  ext i j
  simp only [decMat_apply, lrMat, lowerRight]
  rw [velt_mat (a - s) _ i.2 j.2, List.headD_cons, entry_cast]

theorem urMat_dec {a s : ℕ} (hs : s ≤ a) (A : FMat) :
    decMat (decFp p) s (a - s) (urMat p a s A) = upperRight s (M[a] A) := by
  ext i j
  simp only [upperRight, dite_eq_left (show (i : ℕ) < a by omega)]
  show (velt ((urMat p a s A).getD i []) j : ZMod p) = _
  simp only [urMat]
  rw [getD_map_range _ _ _ i.2, getD_map_range' j.2]
  · simp only [List.headD_cons, velt, entry_cast]
    rfl
where
  getD_map_range' {k : ℕ} (hk : k < a - s) {f : ℕ → FElt} :
      velt ((List.range (a - s)).map f) k = (f k).headD 0 := by
    simp only [velt]; rw [getD_map_range _ _ _ hk]

theorem rmul_dec (n m k : ℕ) (A B : FMat) :
    decMat (decFp p) n k (rmul p n m k A B) = decMat (decFp p) n m A * decMat (decFp p) m k B := by
  ext i j
  simp only [Matrix.mul_apply, rmul]
  show (velt (((List.range n).map fun i => (List.range k).map fun j =>
    [dotRow p A i (colOf m B j) m]).getD i []) j : ZMod p) = _
  simp only [velt]
  rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ j.2, List.headD_cons, dotRow_cast]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [colOf, velt]
  rw [getD_map_range _ _ _ l.2, List.headD_cons]
  rfl

theorem rmul_velt_lt (n m k : ℕ) (A B : FMat) (i j : ℕ) :
    velt ((rmul p n m k A B).getD i []) j < p := by
  have hp := (Fact.out : p.Prime).pos
  have hmax : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  by_cases hi : i < n
  · by_cases hj : j < k
    · simp only [rmul, velt]
      rw [getD_map_range _ _ _ hi, getD_map_range _ _ _ hj, List.headD_cons]
      exact lt_of_lt_of_eq (dotRow_lt A i _ m) hmax
    · simp only [rmul, velt]
      rw [getD_map_range _ _ _ hi, List.getD_eq_default _ _ (by simpa using hj)]
      exact hp
  · have h0 : (rmul p n m k A B).getD i [] = [] :=
      List.getD_eq_default _ _ (by simpa [rmul] using hi)
    rw [h0]
    simp [velt, hp]

end Decode

/-! ### `xAt`: the action on all of `Q`, in the adapted basis -/

section XAt

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))

include hmemb in
/-- `X_q = P⁻¹ θ(q) P` for every `q ∈ Q`. -/
theorem xAt_dec {I : ModuleCompatInst} (hI : I.Valid) [Fact I.base.p.Prime]
    {hQ : IsGroupTable I.base.Q} {Ts : List FMat} (hlen : Ts.length = I.base.qgens.length)
    {θ : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
    (hθ : I.base.QHomOK hQ (Ts.map (decMat (decFp I.base.p) I.a I.a)) θ) {P : FMat}
    (hP : IsUnit (decMat (decFp I.base.p) I.a I.a P)) (q : TableGroup I.base.Q) :
    decMat (decFp I.base.p) I.a I.a (xAt memb I P Ts q.1) =
      (decMat (decFp I.base.p) I.a I.a P)⁻¹ * θ q * decMat (decFp I.base.p) I.a I.a P := by
  rw [xAt, conjL_dec hP, thetaAt_spec hmemb hQ hI.base.gens hlen hθ q]

end XAt

/-! ### Two representations as action data -/

section OnTwo

variable {M : Type*} [MulOneClass M] {K : Type*} [CommRing K] {s t : ℕ}

/-- The action data `ρ_0 = A`, `ρ_1 = B`, trivial on the (zero-dimensional) other arguments. -/
def onTwo (A : M →* Matrix (Fin s) (Fin s) K) (B : M →* Matrix (Fin t) (Fin t) K) :
    (k : ℕ) → M →* Matrix (Fin ([s, t].getD k 0)) (Fin ([s, t].getD k 0)) K
  | 0 => A
  | 1 => B
  | _ + 2 => 1

@[simp] theorem onTwo_zero (A : M →* Matrix (Fin s) (Fin s) K) (B : M →* Matrix (Fin t) (Fin t) K) :
    onTwo A B 0 = A := rfl

@[simp] theorem onTwo_one (A : M →* Matrix (Fin s) (Fin s) K) (B : M →* Matrix (Fin t) (Fin t) K) :
    onTwo A B 1 = B := rfl

end OnTwo

/-! ### The triples of `Δ` are compatible with the source module on both layers -/

section SelfCompat

variable {K : Type*} [CommRing K] {G : Type*} {n : ℕ}

/-- If `u₀ A(q) = A'(σ₀ q) u₀` and `u₀ u A(q) = A'(σ₀ (σ q)) u₀ u`, then `u A(q) = A(σ q) u`. -/
theorem cancel_compat {u₀ u : GL (Fin n) K} {A A' : G → Matrix (Fin n) (Fin n) K} {σ₀ σ : G → G}
    (h0 : ∀ q, u₀.val * A q = A' (σ₀ q) * u₀.val)
    (h1 : ∀ q, (u₀ * u).val * A q = A' (σ₀ (σ q)) * (u₀ * u).val) (q : G) :
    u.val * A q = A (σ q) * u.val := by
  have hc : u₀.val * (u.val * A q) = u₀.val * (A (σ q) * u.val) := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, h1 q, Units.val_mul, ← Matrix.mul_assoc, ← h0 (σ q),
      Matrix.mul_assoc]
  calc u.val * A q = ((u₀⁻¹).val * u₀.val) * (u.val * A q) := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
    _ = (u₀⁻¹).val * (u₀.val * (u.val * A q)) := Matrix.mul_assoc _ _ _
    _ = (u₀⁻¹).val * (u₀.val * (A (σ q) * u.val)) := by rw [hc]
    _ = A (σ q) * u.val := by
        rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

variable {I : ModuleCompatInst} {d : SocleOut × SocleOut} {wT : Triple I d}
  {kTs : List (Triple I d)} {hQ : IsGroupTable I.base.Q}
  {θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

/-- **A triple of `Δ` intertwines the source module with itself on both layers**: `h₀` and `h₀ k`
are compatible on both layers. -/
theorem selfCompat (hwD : wT ∈ DiagCompat I d hQ θ θ' β)
    (hcl : ∀ h, h ∈ Subgroup.closure {k | k ∈ kTs} ↔
      h ∈ tripleGroup I d ∧ wT * h ∈ DiagCompat I d hQ θ θ' β)
    {h : Triple I d} (hh : h ∈ Subgroup.closure {k | k ∈ kTs}) :
    letI := hQ.group
    ∃ hg : h.2.2 ∈ I.base.Γ, ∀ q,
      h.1.val * upperLeft d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) =
          upperLeft d.1.s ((srcP I d)⁻¹ * θ (β ⟨h.2.2, hg⟩ q) * srcP I d) * h.1.val ∧
        h.2.1.val * lowerRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d) =
          lowerRight d.1.s ((srcP I d)⁻¹ * θ (β ⟨h.2.2, hg⟩ q) * srcP I d) * h.2.1.val := by
  let _ := hQ.group
  obtain ⟨hhG, hg1, h1⟩ := (hcl h).1 hh
  obtain ⟨hg0, h0⟩ := hwD
  have hg : h.2.2 ∈ I.base.Γ := hhG.2.2
  have hβ : ∀ q, β ⟨(wT * h).2.2, hg1⟩ q = β ⟨wT.2.2, hg0⟩ (β ⟨h.2.2, hg⟩ q) := by
    intro q
    have e : (⟨(wT * h).2.2, hg1⟩ : I.base.Γ) = ⟨wT.2.2, hg0⟩ * ⟨h.2.2, hg⟩ := Subtype.ext rfl
    rw [e, map_mul, MulAut.mul_apply]
  refine ⟨hg, fun q => ⟨?_, ?_⟩⟩
  · refine cancel_compat (u₀ := wT.1) (u := h.1)
      (A := fun q => upperLeft d.1.s ((srcP I d)⁻¹ * θ q * srcP I d))
      (A' := fun r => upperLeft d.1.s ((tgtP I d)⁻¹ * θ' r * tgtP I d))
      (σ₀ := β ⟨wT.2.2, hg0⟩) (σ := β ⟨h.2.2, hg⟩) (fun q => (h0 q).1) (fun q => ?_) q
    have := (h1 q).1
    rw [hβ] at this
    exact this
  · refine cancel_compat (u₀ := wT.2.1) (u := h.2.1)
      (A := fun q => lowerRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d))
      (A' := fun r => lowerRight d.1.s ((tgtP I d)⁻¹ * θ' r * tgtP I d))
      (σ₀ := β ⟨wT.2.2, hg0⟩) (σ := β ⟨h.2.2, hg⟩) (fun q => (h0 q).2) (fun q => ?_) q
    have := (h1 q).2
    rw [hβ] at this
    exact this

end SelfCompat

/-! ### The action data of the instance -/

section Actions

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
  {I : ModuleCompatInst} {d : SocleOut × SocleOut} {w : TripleL} {ks : List TripleL}
  {wT : Triple I d} {kTs : List (Triple I d)} {hQ : IsGroupTable I.base.Q}
  {θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

/-- The triples of `Δ` lie in `GL(s) × GL(a - s) × Γ`. -/
theorem closure_le_tripleGroup (hkG : ∀ k ∈ kTs, k ∈ tripleGroup I d) :
    Subgroup.closure {k | k ∈ kTs} ≤ tripleGroup I d :=
  (Subgroup.closure_le _).2 fun k hk => hkG k hk

include hmemb in
/-- **The action data of the instance** (`group:lifting-the-triples`): `Q` acts by the diagonal blocks
`θ_U(q) = (P⁻¹ θ(q) P)_{UL}` and `θ_V(q) = (P⁻¹ θ(q) P)_{LR}`, the group `tripHom(Δ)` by `u`, `v`
and `β_g` for `k = (u, v, g)`. -/
theorem liftInst_actions_canon (hL : LayerOK I d) [Fact I.base.p.Prime]
    (hbs : I.base.p ^ d.1.s ≤ I.budget) (hbt : I.base.p ^ (I.a - d.1.s) ≤ I.budget)
    (hks : List.Forall₂ (TripleRep I d) ks kTs)
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    (hβ : I.base.BetaOK hQ β) (hwD : wT ∈ DiagCompat I d hQ θ θ' β)
    (hkG : ∀ k ∈ kTs, k ∈ tripleGroup I d)
    (hcl : ∀ h, h ∈ Subgroup.closure {k | k ∈ kTs} ↔
      h ∈ tripleGroup I d ∧ wT * h ∈ DiagCompat I d hQ θ θ' β) :
    letI := hQ.group
    ∃ ρ α β', (liftInst memb I d w ks).ActionsOK hQ ρ α β' ∧
      (∀ q, ρ 0 q = upperLeft d.1.s ((srcP I d)⁻¹ * θ q * srcP I d)) ∧
      (∀ q, ρ 1 q = lowerRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d)) ∧
      ∀ g : (liftInst memb I d w ks).base.Γ, ∃ k ∈ Subgroup.closure {k | k ∈ kTs},
        tripHom hbs hbt k = g.1 ∧ α 0 g = k.1.val ∧ α 1 g = k.2.1.val ∧
          ∃ hk : k.2.2 ∈ I.base.Γ, β' g = β ⟨k.2.2, hk⟩ := by
  let _ := hQ.group
  have hI := hL.valid
  obtain ⟨hP, hs, hcol, hP', hcol'⟩ := socle_facts hL hQ hθ hθ'
  have hinv : Invariant θ (colSpan d.1.s (srcP I d)) := hcol ▸ socle_invariant θ
  set Δ := Subgroup.closure {k | k ∈ kTs}
  have hΔ := closure_le_tripleGroup hkG
  set pre : (liftInst memb I d w ks).base.Γ →* Δ :=
    preHom (tripHom_injective hbs hbt) Δ (liftInst_Γ hbs hbt memb w hks)
  have hpre : ∀ g, tripHom hbs hbt (pre g : Triple I d) = g.1 := fun g =>
    preHom_spec (tripHom_injective hbs hbt) Δ (liftInst_Γ hbs hbt memb w hks) g
  have hmemΓ : ∀ g, (pre g : Triple I d).2.2 ∈ I.base.Γ := fun g => (hΔ (pre g).2).2.2
  let γ : (liftInst memb I d w ks).base.Γ →* I.base.Γ :=
    ((MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (Δ.subtype.comp pre))).codRestrict
      I.base.Γ hmemΓ
  let uH : (liftInst memb I d w ks).base.Γ →* Matrix (Fin d.1.s) (Fin d.1.s) (ZMod I.base.p) :=
    (Units.coeHom _).comp ((MonoidHom.fst _ _).comp (Δ.subtype.comp pre))
  let vH : (liftInst memb I d w ks).base.Γ →*
      Matrix (Fin (I.a - d.1.s)) (Fin (I.a - d.1.s)) (ZMod I.base.p) :=
    (Units.coeHom _).comp ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (Δ.subtype.comp pre)))
  let θU := subRep θ d.1.s (srcP I d) hP hinv hs
  let θV := quotRep θ d.1.s (srcP I d) hP hinv
  have hlen : I.θ.length = I.base.qgens.length := hI.theta_len.1
  -- the generators of the instance
  have hgen : ∀ (j : ℕ) (hj : j < ks.length) (σ) (hσ : PermRep _ (tripPerm I.base.p d.1.s
      (I.a - d.1.s) I.budget I.base.m ks[j]) σ) (hmem : σ ∈ (liftInst memb I d w ks).base.Γ),
      ∃ hj' : j < kTs.length, (pre ⟨σ, hmem⟩ : Triple I d) = kTs[j] := by
    intro j hj σ hσ hmem
    have hj' : j < kTs.length := hks.length_eq ▸ hj
    refine ⟨hj', ?_⟩
    have hR := (List.forall₂_iff_get.1 hks).2 j hj hj'
    simp only [List.get_eq_getElem] at hR
    obtain rfl : σ = tripHom hbs hbt kTs[j] := hσ.unique (tripPerm_rep hbs hbt hR)
    exact preHom_apply (tripHom_injective hbs hbt) Δ (liftInst_Γ hbs hbt memb w hks) _
  refine ⟨onTwo θU θV, onTwo uH vH, β.comp γ, ⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_⟩,
    fun q => rfl, fun q => rfl, fun g => ⟨pre g, (pre g).2, hpre g, rfl, rfl, hmemΓ g, rfl⟩⟩
  · -- `ρ` on the generators of `Q`
    have hk2 : k < 2 := hk
    intro r hr h
    have hr' : r < I.θ.length := hlen ▸ hr
    have hθr := hθ r hr h
    rw [List.getD_eq_getElem _ _ (by simpa using hr'), List.getElem_map] at hθr
    rw [List.getD_eq_getElem _ _ (by simpa using hr'), List.getElem_map, List.getElem_map]
    match k, hk2 with
    | 0, _ =>
      show upperLeft d.1.s _ = decMat (decFp I.base.p) d.1.s d.1.s
        (ulMat I.base.p d.1.s (conjL I.base.p I.a d.1.P I.θ[r]))
      rw [ulMat_dec hs, conjL_dec hP, ← hθr]
      rfl
    | 1, _ =>
      have key : decMat (decFp I.base.p) (I.a - d.1.s) (I.a - d.1.s)
          (lrMat I.base.p I.a d.1.s (conjL I.base.p I.a d.1.P I.θ[r])) =
          lowerRight d.1.s ((srcP I d)⁻¹ * θ ⟨I.base.qgens[r], h⟩ * srcP I d) := by
        rw [lrMat_dec, conjL_dec hP, ← hθr]
        rfl
      exact key.symm
  · -- `α` on the generators of the instance group
    have hk2 : k < 2 := hk
    intro j hj σ hσ
    have hj0 : j < ks.length := by simpa using hj
    have hσ' : PermRep _ (tripPerm I.base.p d.1.s (I.a - d.1.s) I.budget I.base.m ks[j]) σ := by
      simpa using hσ
    obtain ⟨hj', hpk⟩ := hgen j hj0 σ hσ' (mem_genGroup_of_permRep (List.getElem_mem hj) hσ)
    have hR := (List.forall₂_iff_get.1 hks).2 j hj0 hj'
    simp only [List.get_eq_getElem] at hR
    rw [List.getD_eq_getElem _ _ (by simpa using hj0), List.getElem_map, List.getElem_map]
    match k, hk2 with
    | 0, _ =>
      refine (congrArg (fun x : Triple I d => (x.1.val : Matrix (Fin d.1.s) (Fin d.1.s)
        (ZMod I.base.p))) hpk).trans ?_
      rw [← hR.1]
      rfl
    | 1, _ =>
      refine (congrArg (fun x : Triple I d => (x.2.1.val : Matrix (Fin (I.a - d.1.s))
        (Fin (I.a - d.1.s)) (ZMod I.base.p))) hpk).trans ?_
      rw [← hR.2.1]
      rfl
  · -- `β` on the generators of the instance group
    intro r hr σ hσ
    have hr0 : r < ks.length := by simpa using hr
    have hσ' : PermRep _ (tripPerm I.base.p d.1.s (I.a - d.1.s) I.budget I.base.m ks[r]) σ := by
      simpa using hσ
    obtain ⟨hj', hpk⟩ := hgen r hr0 σ hσ' (mem_genGroup_of_permRep (List.getElem_mem hr) hσ)
    have hR := (List.forall₂_iff_get.1 hks).2 r hr0 hj'
    simp only [List.get_eq_getElem] at hR
    have e : (liftInst memb I d w ks).base.βgens.getD r [] =
        betaOf memb I.base.Q.length I.base.m I.base.Γgens I.base.βgens ks[r].2.2 := by
      rw [List.getD_eq_getElem _ _ (by simpa using hr0)]
      simp
    rw [e]
    have hg : kTs[r].2.2 ∈ I.base.Γ := (hΔ (Subgroup.subset_closure (List.getElem_mem hj'))).2.2
    have hb := betaOf_spec hmemb hI.base hQ hβ hR.2.2 hg
    have hγ : γ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩ = ⟨kTs[r].2.2, hg⟩ :=
      Subtype.ext (congrArg (fun x : Triple I d => x.2.2) hpk)
    simp only [MonoidHom.comp_apply, hγ]
    exact ⟨hb.1, hb.2⟩
  · -- compatibility
    intro k g q
    obtain ⟨hg, hc⟩ := selfCompat hwD hcl (pre g).2
    have hγ : γ g = ⟨(pre g : Triple I d).2.2, hg⟩ := rfl
    match k with
    | 0 => exact ((hc q).1).trans (by rw [MonoidHom.comp_apply, hγ]; rfl)
    | 1 => exact ((hc q).2).trans (by rw [MonoidHom.comp_apply, hγ]; rfl)
    | _ + 2 => rfl

include hmemb in
/-- **The action data of the instance are unique** (`CohomAlg2.actionsOK_unique`): every choice
of `ρ, α, β'` with `ActionsOK` is that of `liftInst_actions_canon`. -/
theorem actionsOK_spec (hL : LayerOK I d) [Fact I.base.p.Prime]
    (hbs : I.base.p ^ d.1.s ≤ I.budget) (hbt : I.base.p ^ (I.a - d.1.s) ≤ I.budget)
    (hks : List.Forall₂ (TripleRep I d) ks kTs)
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    (hβ : I.base.BetaOK hQ β) (hwD : wT ∈ DiagCompat I d hQ θ θ' β)
    (hkG : ∀ k ∈ kTs, k ∈ tripleGroup I d)
    (hcl : ∀ h, h ∈ Subgroup.closure {k | k ∈ kTs} ↔
      h ∈ tripleGroup I d ∧ wT * h ∈ DiagCompat I d hQ θ θ' β)
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin ((liftInst memb I d w ks).d k)) (Fin ((liftInst memb I d w ks).d k))
        (ZMod I.base.p))}
    {α : (k : ℕ) → (liftInst memb I d w ks).base.Γ →*
      Matrix (Fin ((liftInst memb I d w ks).d k)) (Fin ((liftInst memb I d w ks).d k))
        (ZMod I.base.p)}
    {β' : (liftInst memb I d w ks).base.Γ →* TableAut hQ}
    (hA : (liftInst memb I d w ks).ActionsOK hQ ρ α β') :
    letI := hQ.group
    (∀ q, ρ 0 q = upperLeft d.1.s ((srcP I d)⁻¹ * θ q * srcP I d)) ∧
      (∀ q, ρ 1 q = lowerRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d)) ∧
      ∀ g : (liftInst memb I d w ks).base.Γ, ∃ k ∈ Subgroup.closure {k | k ∈ kTs},
        tripHom hbs hbt k = g.1 ∧ α 0 g = k.1.val ∧ α 1 g = k.2.1.val ∧
          ∃ hk : k.2.2 ∈ I.base.Γ, β' g = β ⟨k.2.2, hk⟩ := by
  obtain ⟨ρ0, α0, β0, hA0, h1, h2, h3⟩ :=
    liftInst_actions_canon (w := w) hmemb hL hbs hbt hks hθ hθ' hβ hwD hkG hcl
  obtain ⟨rfl, rfl, rfl⟩ := CohomAlg2.actionsOK_unique (I := liftInst memb I d w ks)
    hL.valid.base.gens hA0 hA
  exact ⟨h1, h2, h3⟩

end Actions

/-! ### The matrices of `Q` on `Z_B` -/

section LQ

theorem decMat_tensorMatP_cast {p : ℕ} [Fact p.Prime] {dims : List ℕ} {as ais : List FMat}
    {M : (k : ℕ) → Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)}
    (hM : CohomAlg2.FacOK p dims as ais M) (Z : TensorShape) (hZ : ∀ c ∈ Z, ∀ f ∈ c, f.twist = 0)
    {n : ℕ} (h : n = shapeDim (fun k => dims.getD k 0) Z) :
    decMat (decFp p) n n (CohomAlg2.tensorMatP p n dims as ais (CohomAlg2.shapeT Z)) =
      (shapeMat p (fun k => dims.getD k 0) M Z).submatrix (finCongr h) (finCongr h) := by
  subst h
  rw [CohomAlg2.decMat_tensorMatP hM Z hZ]
  rfl

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
  {I : ModuleCompatInst} {d : SocleOut × SocleOut} {w : TripleL} {ks : List TripleL}
  {hQ : IsGroupTable I.base.Q}
  {θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}

include hmemb in
/-- **`lqList` lists the matrices of `Q` on `Z_B`**, `θ_U(q) ⊗ θ_V(q)^{-t}`, in the coordinates
`Fin (s (a - s))` (`decMat_tensorMatP`). -/
theorem lqList_dec (hL : LayerOK I d) [Fact I.base.p.Prime]
    (hθ : I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin ((liftInst memb I d w ks).d k)) (Fin ((liftInst memb I d w ks).d k))
        (ZMod I.base.p))}
    (hA : ∀ q, ρ 0 q = upperLeft d.1.s ((srcP I d)⁻¹ * θ q * srcP I d))
    (hB : ∀ q, ρ 1 q = lowerRight d.1.s ((srcP I d)⁻¹ * θ q * srcP I d))
    (q : TableGroup I.base.Q) :
    decMat (decFp I.base.p) (d.1.s * (I.a - d.1.s)) (d.1.s * (I.a - d.1.s))
        ((lqList memb I d).getD q.1 []) =
      ((liftInst memb I d w ks).LQ hQ ρ q).submatrix (eD memb I d w ks) (eD memb I d w ks) := by
  let _ := hQ.group
  have hI := hL.valid
  obtain ⟨hP, hs, -, -, -⟩ := socle_facts hL hQ hθ hθ'
  have hX := xAt_dec hmemb hI hI.theta_len.1 hθ hP q
  rw [lqList, getD_map_range _ _ _ q.2, lqMat]
  have hU : IsUnit (ρ 0 q) := (Group.isUnit q).map (ρ 0)
  have hV : IsUnit (ρ 1 q) := (Group.isUnit q).map (ρ 1)
  have hFac : CohomAlg2.FacOK I.base.p [d.1.s, I.a - d.1.s]
      [ulMat I.base.p d.1.s (xAt memb I d.1.P I.θ q.1),
        lrMat I.base.p I.a d.1.s (xAt memb I d.1.P I.θ q.1)]
      [invL I.base.p d.1.s (ulMat I.base.p d.1.s (xAt memb I d.1.P I.θ q.1)),
        invL I.base.p (I.a - d.1.s) (lrMat I.base.p I.a d.1.s (xAt memb I d.1.P I.θ q.1))]
      (fun k => ρ k q) := by
    intro k
    match k with
    | 0 =>
      have e : decMat (decFp I.base.p) d.1.s d.1.s
          (ulMat I.base.p d.1.s (xAt memb I d.1.P I.θ q.1)) = ρ 0 q := by
        rw [ulMat_dec hs, hX, hA]
        rfl
      refine ⟨e, ?_⟩
      have e2 := (invL_dec d.1.s _ (e ▸ hU)).1
      rw [e] at e2
      exact e2
    | 1 =>
      have e : decMat (decFp I.base.p) (I.a - d.1.s) (I.a - d.1.s)
          (lrMat I.base.p I.a d.1.s (xAt memb I d.1.P I.θ q.1)) = ρ 1 q := by
        rw [lrMat_dec, hX, hB]
        rfl
      refine ⟨e, ?_⟩
      have e2 := (invL_dec (I.a - d.1.s) _ (e ▸ hV)).1
      rw [e] at e2
      exact e2
    | k + 2 =>
      have h0 : [d.1.s, I.a - d.1.s].getD (k + 2) 0 = 0 := by simp
      exact ⟨CohomAlg2.matrix_subsingleton h0 _ _, CohomAlg2.matrix_subsingleton h0 _ _⟩
  exact decMat_tensorMatP_cast hFac homShape (by simp)
    (liftInst_D (memb := memb) (w := w) (ks := ks)).symm

end LQ

end GroupIso.GroupIsoSec.ModAlg5
