import GroupIso.F2Enc.JValid

/-!
# Transporters in the original encoding with an additive kernel: correctness

`prelim:translations-from-linear-kernel` (`transport:translation-kernel`) applied to the visible action `λ` of the input
group (`prelim:matrix-to-permutation`, `transport:local-size`): for a valid instance `I : QTMTSymInst S` over `F_p` and a
correct algorithm `A` for the permutation-group form, `symAlg` returns the complete transporter
in the original encoding (`symAlg_specFp`).

The answer of `A` for `J = λ(H)` acting on `N/(P + E)` is lifted: the witness and the stabilizer
generators of `J` are lifted to `H` (`liftE_spec`) and corrected by elements of `K = ker λ`
(`fixE_spec`); together with generators of `ker τ` (`kerGensC_spec`) they generate the source
stabilizer `{s ∈ H : α_s(x) - x ∈ P}` (`stabS`).
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg
  GroupIso.W4DMisc GroupIso.F1Deg2 GroupIso.Deg2.R4b

variable {S : GrpEncScheme} {I : QTMTSymInst S}
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p)}
  {ch : I.H → Fin I.B.D → ZMod I.B.field.p} [Fact I.B.field.p.Prime] {k : ℕ}
  (hv : I.ValidOver (decFp I.B.field.p) k) (hρ : I.RepOK (decFp I.B.field.p) ρ)
  (hch : I.CocycleOK (decFp I.B.field.p) ρ ch)

/-! ### The source stabilizer -/

local notation "X" => decVec (decFp I.B.field.p) I.B.D I.B.x
local notation "Y" => decVec (decFp I.B.field.p) I.B.D I.B.y

theorem L_inv_mul (g : I.H) (v : Fin I.B.D → ZMod I.B.field.p) :
    (I.L ρ g⁻¹).mulVec ((I.L ρ g).mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← L_mulS, inv_mul_cancel, L_oneS, Matrix.one_mulVec]

include hch in
/-- **The transporter condition for a product**: for a subspace `U ⊇ P` invariant under `L`, if
`α_{h₀}(x) - y ∈ U`, then `α_{h₀ s}(x) - y ∈ U` exactly when `α_s(x) - x ∈ U`. -/
theorem prod_iff (U : Submodule (ZMod I.B.field.p) (Fin I.B.D → ZMod I.B.field.p))
    (hPU : I.B.Psp (decFp I.B.field.p) ≤ U) (hU : ∀ g v, v ∈ U → (I.L ρ g).mulVec v ∈ U)
    {h0 s : I.H} (h0U : (I.L ρ h0).mulVec X + ch h0 - Y ∈ U) :
    (I.L ρ (h0 * s)).mulVec X + ch (h0 * s) - Y ∈ U ↔ (I.L ρ s).mulVec X + ch s - X ∈ U := by
  have c := hPU (hch.2.1 h0 s)
  have e : (I.L ρ (h0 * s)).mulVec X + ch (h0 * s) - Y =
      (I.L ρ h0).mulVec ((I.L ρ s).mulVec X + ch s - X) + ((I.L ρ h0).mulVec X + ch h0 - Y) +
        (ch (h0 * s) - (ch h0 + (I.L ρ h0).mulVec (ch s))) := by
    rw [L_mulS, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add]; abel
  rw [e]
  constructor
  · intro hs
    have h1 : (I.L ρ h0).mulVec ((I.L ρ s).mulVec X + ch s - X) ∈ U := by
      have := Submodule.sub_mem _ (Submodule.sub_mem _ hs c) h0U
      convert this using 1; abel
    have := hU h0⁻¹ _ h1
    rwa [L_inv_mul] at this
  · intro hs
    exact Submodule.add_mem _ (Submodule.add_mem _ (hU h0 _ hs) h0U) c

include hv hρ hch in
/-- The source stabilizer `{s ∈ H : α_s(x) - x ∈ P}`, a subgroup. -/
def stabS : Subgroup I.H where
  carrier := {s | (I.L ρ s).mulVec X + ch s - X ∈ I.B.Psp (decFp I.B.field.p)}
  one_mem' := by
    show (I.L ρ 1).mulVec X + ch 1 - X ∈ I.B.Psp (decFp I.B.field.p)
    rw [L_oneS, Matrix.one_mulVec, add_sub_cancel_left]
    exact ch_one_memS hch
  mul_mem' := fun {s t} hs ht => by
    have hP : ∀ (g : I.H) (v : Fin I.B.D → ZMod I.B.field.p), v ∈ I.B.Psp (decFp I.B.field.p) →
        (I.L ρ g).mulVec v ∈ I.B.Psp (decFp I.B.field.p) :=
      fun g v hv' => (hv.invariant ρ hρ g).2 ⟨v, hv', by rw [Matrix.toLin'_apply]⟩
    have c := hch.2.1 s t
    show (I.L ρ (s * t)).mulVec X + ch (s * t) - X ∈ I.B.Psp (decFp I.B.field.p)
    have e : (I.L ρ (s * t)).mulVec X + ch (s * t) - X =
        (I.L ρ s).mulVec ((I.L ρ t).mulVec X + ch t - X) + ((I.L ρ s).mulVec X + ch s - X) +
          (ch (s * t) - (ch s + (I.L ρ s).mulVec (ch t))) := by
      rw [L_mulS, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add]; abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (hP s _ ht) hs) c
  inv_mem' := fun {s} hs => by
    have hP : ∀ (g : I.H) (v : Fin I.B.D → ZMod I.B.field.p), v ∈ I.B.Psp (decFp I.B.field.p) →
        (I.L ρ g).mulVec v ∈ I.B.Psp (decFp I.B.field.p) :=
      fun g v hv' => (hv.invariant ρ hρ g).2 ⟨v, hv', by rw [Matrix.toLin'_apply]⟩
    have c := ch_inv_memS hch s
    show (I.L ρ s⁻¹).mulVec X + ch s⁻¹ - X ∈ I.B.Psp (decFp I.B.field.p)
    have e : (I.L ρ s⁻¹).mulVec X + ch s⁻¹ - X =
        -(I.L ρ s⁻¹).mulVec ((I.L ρ s).mulVec X + ch s - X) +
          (ch s⁻¹ + (I.L ρ s⁻¹).mulVec (ch s)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_add, L_inv_mul]; abel
    rw [e]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (hP _ _ hs)) c

/-! ### Lifting permutations of `J` -/

section Lift

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
  {π : I.H →* GL (Fin I.enc.c) I.enc.ef.K × Equiv.Perm (Fin I.B.m)} (hπ : I.PiOK π)
  (hb1 : I.B.field.p ^ dimSum I.B.dims ≤ I.B.budget)
  (hb2 : I.enc.ef.p ^ eA (Iaux I) ≤ (Iaux I).base.budget)

include hv hπ hρ hch in
/-- **An element of `H` over a permutation of `J`**, by a membership program. -/
theorem liftE_spec (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
      G.MembSpec σ (memb (G, σ))) {σl : List ℕ} {σ : Equiv.Perm (Fin (mX I))}
    (hσ : PermRep (mX I) σl σ) (hmem : σ ∈ genGroup (mX I) (lamGens I)) :
    ∃ h, CRel ρ ch (liftE memb I σl) h ∧ lam π ρ hb1 hv.ef hb2 h = σ := by
  obtain ⟨y, hy, hψ⟩ := eval_lift hmemb (G' := jGrp I) (lamGens_perms hv hπ hρ hch hb1 hb2)
    (lam π ρ hb1 hv.ef hb2) (map_lam_genHs hv hπ hρ hch hb1 hb2) hσ hmem
  have hE := cEval_rel hv hρ hch (carGens_rel hv hρ hch) (slpOf memb (jGrp I) σl)
  rw [hy] at hE
  obtain ⟨a, ha, har⟩ := forall₂_singleton_right hE
  refine ⟨y, ?_, hψ⟩
  show CRel ρ ch ((cEval (par I) (carGens I) (slpOf memb (jGrp I) σl)).headD (cOne (par I))) y
  rw [ha]
  exact har

include hπ hρ hch in
/-- **The transporter of `J`** corresponds to the transporter modulo `W'`. -/
theorem memTJ (hR : (Jinst memb pres I).H = (lam π ρ hb1 hv.ef hb2).range)
    (hB : BasisOK (memb := memb) (pres := pres) (π := π) (ρ := ρ) (ch := ch) hv hb1 hb2)
    (h : I.H) :
    lam π ρ hb1 hv.ef hb2 h ∈ (Jinst memb pres I).Trans (decFp I.B.field.p)
        (rhoJ hv hb1 hb2 hR) (chJ (ch := ch) hv hb1 hb2 hR) ↔
      (I.L ρ h).mulVec X + ch h - Y ∈ Wp memb pres I := by
  have hrep := rhoJ_repOK hv hπ hρ hch hb1 hb2 hR (memb := memb) (pres := pres)
  have key : ∀ j : (Jinst memb pres I).H, j.1 = lam π ρ hb1 hv.ef hb2 h →
      ((I.L ρ (liftJ hv hb1 hb2 hR j)).mulVec X + ch (liftJ hv hb1 hb2 hR j) - Y ∈
        Wp memb pres I ↔ (I.L ρ h).mulVec X + ch h - Y ∈ Wp memb pres I) := by
    intro j hj
    have hl : lam π ρ hb1 hv.ef hb2 (liftJ hv hb1 hb2 hR j) = lam π ρ hb1 hv.ef hb2 h := by
      rw [liftJ_spec, hj]
    rw [L_eq_of_lam hv hb1 hb2 hl]
    have hd := ch_sub_mem_Wp hv hρ hch hb1 hb2 hB hl
    constructor
    · intro hm
      have := Submodule.sub_mem _ hm hd
      convert this using 1; abel
    · intro hm
      have := Submodule.add_mem _ hm hd
      convert this using 1; abel
  constructor
  · rintro ⟨j, hj, hmem⟩
    have e := L_J hv hπ hρ hch hb1 hb2 hR hrep j
    have hmem' : (I.L ρ (liftJ hv hb1 hb2 hR j)).mulVec X + ch (liftJ hv hb1 hb2 hR j) - Y ∈
        Wp memb pres I := by
      rw [← e]; exact hmem
    exact (key j hj).1 hmem'
  · intro hmem
    refine ⟨lamJ hv hb1 hb2 hR h, rfl, ?_⟩
    rw [L_J hv hπ hρ hch hb1 hb2 hR hrep]
    exact (key (lamJ hv hb1 hb2 hR h) rfl).2 hmem

end Lift

end GroupIso.F2Enc
