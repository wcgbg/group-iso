import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GComm
import GroupIso.ThreeTensor.TTI2.Deep.W20PNat.Call

/-!
# The mixed general-linear pattern: small natural constituents of the children

The progress of the bad-tuple family of `tensor:affine-reduction` in the mixed general-linear
pattern (`tensor:g7-centralizer-progress`, with
`tensor:field-quotient-alternative`(ii), for the projected operators of the marks
`(x, φ)`, `tensor:mixed-general-linear-pattern`, as used in `tensor:affine-reduction`, charged in
`tensor:g7-image-budget`), as `W20PNat.natSmall_ofP` for the self-dual pattern:

1. the third derived subgroup of the stabilizer `K = ⟨gs⟩` of the marks and the projected
   observations centralizes the projected tuple algebra (`W21PGL.derived_comm_tAlgG`);
2. a large classical block of `K` on `V_j` gives a simple subquotient of `V_j` for elements of
   `K^{(3)}` (`W19NatSmall.block_simple`);
3. if `64 dim X_s > 63 d_j`, `W19NatSmall.qpass_of_simple` gives the algebra a field quotient with
   an annihilator of dimension at least `f (a - ⌊a/32⌋)`, so the triple passes, a contradiction.

* `natSmall_ofG`: the argument on a comparison `g`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix Module
open GroupIso.MatrixGroup
open GroupIso.Deg2.Alg (CallSt pOf origDim genGroup_le)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.GroupIsoSec.CohomAlg (mv mv_fin)
open GroupIso.W11DeepT (qT hinvI triI)
open GroupIso.W17Bal
open GroupIso.W19NatSmall
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W16Jz (commSub pairSp)
open GroupIso.W5Deep (matK flagA)
open GroupIso.W6Deep (locK jK)

/-- **The bad-tuple family of the mixed general-linear pattern has small natural constituents on
the operator argument** (`tensor:g7-centralizer-progress`, proof of `tensor:g7-centralizer-progress`,
with `tensor:field-quotient-alternative`(ii), proof of `tensor:field-quotient-alternative`, for the marks
`(x, φ)` of `tensor:mixed-general-linear-pattern`): on a comparison `g` with the invariant, the setting of
`W17Bal.Bridge`, insertions `Jl`, `Jj` invariant under the action, `d_j = [𝕂 : F_p] a` with
`a > 68` and `d_j ≤ d₀`, if `S` is a failing triple of marks `(ξ, u, ψ)` and `gs` generates the
stabilizer of the marks and of the projected observations modulo the relations, every child of a
coset of it has new large natural constituents on `V_j` of dimension at most `63/64` of `d_j`.
This is `W20PNat.natSmall_ofP` for these marks. -/
theorem natSmall_ofG {C : ℕ} (hC : lcC1 ≤ C) {R : TRoot} {g : CallSt} (hg : TInv R g)
    (hini : Initialized g) (hirr : ∀ k < 3, IrredArg g k) {i : ℕ} [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
    (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
    {Jl Jj : Set (Ten (ZMod g.1.field.p) (g.1.d i) (g.1.d (othJ i)) (g.1.d (othL i)))}
    (hJl : ∀ h, ∀ T ∈ Jl, act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ Jl)
    (hJj : ∀ h, ∀ T ∈ Jj, act (ρ i) (ρ (othJ i)) (ρ (othL i)) h T ∈ Jj)
    {a : ℕ} (hda : g.1.d (othJ i) =
      finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ (othJ i))) * a) (ha68 : 68 < a)
    (hdD : g.1.d (othJ i) ≤ origDim g)
    {o : Bool} {S : Fin 3 → MG (ZMod g.1.field.p) (g.1.d i) (g.1.d (othJ i))}
    (hTP : ¬ TPassG o (Dh C g ρ) (ρ (othJ i)) Jl Jj
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) S)
    {X : Fin 3 → Matrix (Fin (g.1.d (othJ i))) (Fin (g.1.d (othJ i))) (ZMod g.1.field.p)}
    (hX : ∀ k, X k * vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
        (eta0 C g.1 i)) = con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) (S k).1)
    {gs : List (List ℕ)} (hgs : PermsOK g.1.m gs)
    (hgen : ∀ σ, σ ∈ genGroup g.1.m gs ↔ σ ∈ g.1.H ∧
        ∃ h : g.1.H, h.1 = σ ∧ FixG (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) Jl Jj
          (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) h S
          (fun k => pvG (Dh C g ρ) (ρ (othJ i)) Jl Jj (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
              (eta0 C g.1 i))) (S k) * X k *
            pvG (Dh C g ρ) (ρ (othJ i)) Jl Jj (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
              (eta0 C g.1 i))) (S k) *
            vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
    {u : List ℕ} {σ : Equiv.Perm (Fin g.1.m)} (hu : PermRep g.1.m u σ) (hσ : σ ∈ g.1.H) :
    GroupIso.W14G7P.NatSmall C g (qT g gs u) (othJ i) := by
  classical
  have hj : othJ i < 3 := GroupIso.W16Jz.othJ_lt' i
  have hgsH : ∀ l ∈ gs, ∀ τ, PermRep g.1.m l τ → τ ∈ g.1.H := fun l hl τ hτ =>
    ((hgen τ).1 (mem_genGroup_of_permRep hl hτ)).1
  -- the invariant for the restricted comparison, with a large enough root parameter
  have hg' : TInv ⟨R.m, max R.L gs.length⟩ g := tinv_mono hg (le_max_left _ _)
  have hlen' : gs.length ≤ max R.L gs.length * max R.L gs.length :=
    le_trans (le_max_right R.L gs.length) (Nat.le_mul_self _)
  have hq : TInv ⟨R.m, max R.L gs.length⟩ (qT g gs u) :=
    GroupIso.W11DeepT.tinv_augC (GroupIso.W5Deep.tinv_rCall hg' hu hσ hgs hgsH hlen') hini
  have hpg : Fact (pOf g).Prime := ⟨hg.ok.1.1⟩
  have hpq : Fact (qT g gs u).1.field.p.Prime := ⟨hg.ok.1.1⟩
  have hqd : (qT g gs u).1.d (othJ i) = g.1.d (othJ i) := GroupIso.W11DeepT.qT_d u hj
  -- the representations of `q`
  obtain ⟨ρc, hρc⟩ := hq.ok.1.2.2.rep
  have hentry := qT_rep_entry' hg' hgs hgsH hlen' hu hσ hρ hρc hj
  -- the matrix group of `q` on `V_j` is the image of the group of `q`
  have hHq : (matK (qT g gs u).1 (othJ i)).H =
      (⊤ : Subgroup (qT g gs u).1.H).map (GroupIso.W5Deep.rhoU ρc (othJ i)) :=
    Subgroup.ext fun x => by
      have hx := GroupIso.W5Deep.mem_matK_iff hρc hq.ok.1.2.2.reps_len
        hq.ok.1.2.2.perms (GroupIso.W5Deep.k_lt_dims hq hj) x
      constructor
      · intro hm
        obtain ⟨h, hh⟩ := hx.1 hm
        exact ⟨h, trivial, hh⟩
      · intro hm
        obtain ⟨h, -, hh⟩ := hm
        exact hx.2 ⟨h, hh⟩
  -- the numerical facts
  have hfK := fK_eq hg hC hρ hirr (i := i)
  set fk := finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ (othJ i))) with hfk
  have hdpos : 0 < g.1.d (othJ i) := pos_a hS
  have hfpos : 0 < fk := by
    rcases Nat.eq_zero_or_pos fk with h0 | h0
    · exfalso
      have h1 : g.1.d (othJ i) = 0 := by rw [hda, h0, zero_mul]
      omega
    · exact h0
  have hneed : needT C g.1 i = fk * (a - a / 32) := by
    rw [needT, hfK, hda, Nat.mul_div_cancel_left _ hfpos]
  have hn1 : 64 * needT C g.1 i ≤ 63 * g.1.d (othJ i) := by
    rw [hneed, hda]
    have key : 64 * (a - a / 32) ≤ 63 * a := by omega
    calc 64 * (fk * (a - a / 32)) = fk * (64 * (a - a / 32)) := by ring
      _ ≤ fk * (63 * a) := Nat.mul_le_mul_left _ key
      _ = 63 * (fk * a) := by ring
  -- the conclusion of `NatSmall`
  unfold GroupIso.W14G7P.NatSmall
  intro s hs sg w hsw hcl hbig
  by_contra hlt
  push Not at hlt
  have hJ : (jK (qT g gs u).1 (othJ i)).Valid := GroupIso.W6Deep.jK_valid hq hj
  have hspec := GroupIso.W10Deep.lcAlg_spec hC (jK (qT g gs u).1 (othJ i)) hJ
  have hloc := hspec.item1 s hs
  have hFS : FlagOut.Spec (matK (qT g gs u).1 (othJ i)).p (matK (qT g gs u).1 (othJ i)).d
      (flagA (matK (qT g gs u).1 (othJ i))) (matK (qT g gs u).1 (othJ i)).H := hJ.2
  have hpm : Fact (matK (qT g gs u).1 (othJ i)).p.Prime := ⟨hg.ok.1.1⟩
  have hdims : FlagOut.dim (matK (qT g gs u).1 (othJ i)).p (matK (qT g gs u).1 (othJ i)).d
      (flagA (matK (qT g gs u).1 (othJ i))) s ≤ g.1.d (othJ i) := by
    have h1 := Submodule.finrank_le (FlagOut.U (matK (qT g gs u).1 (othJ i)).p
      (matK (qT g gs u).1 (othJ i)).d
      (flagA (matK (qT g gs u).1 (othJ i))) s)
    rw [Module.finrank_fin_fun] at h1
    have h2 : (matK (qT g gs u).1 (othJ i)).d = g.1.d (othJ i) := hqd
    unfold FlagOut.dim
    omega
  have hbig68 : (matK (qT g gs u).1 (othJ i)).p ^ (68 * FlagOut.dim (matK (qT g gs u).1 (othJ i)).p
      (matK (qT g gs u).1 (othJ i)).d (flagA (matK (qT g gs u).1 (othJ i))) s) <
      centralQuotCard (localS (matK (qT g gs u).1 (othJ i)).H (flagA (matK (qT g gs u).1 (othJ i)))
        (GroupIso.W9Deep.lcAlg C (jK (qT g gs u).1 (othJ i))).1 s)
        (blockKer (matK (qT g gs u).1 (othJ i)).H
          (FlagOut.L (matK (qT g gs u).1 (othJ i)).p (matK (qT g gs u).1 (othJ i)).d
            (flagA (matK (qT g gs u).1 (othJ i))) s)
          (FlagOut.U (matK (qT g gs u).1 (othJ i)).p (matK (qT g gs u).1 (othJ i)).d
            (flagA (matK (qT g gs u).1 (othJ i))) s)) := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_right hg.ok.1.1.pos ?_) hbig
    calc 68 * FlagOut.dim (matK (qT g gs u).1 (othJ i)).p (matK (qT g gs u).1 (othJ i)).d
          (flagA (matK (qT g gs u).1 (othJ i))) s ≤ 68 * g.1.d (othJ i) :=
            Nat.mul_le_mul_left _ hdims
      _ ≤ C * origDim (qT g gs u) := Nat.mul_le_mul (le_trans GroupIso.W9Deep.le_lcC1 hC) hdD
  -- the family `H^{(3)} ∩ Ŝ_s` on `V_j` of `q`, in the coordinates of `q`
  let Sgq : Set ((Fin ((qT g gs u).1.d (othJ i)) → ZMod g.1.field.p) →ₗ[ZMod g.1.field.p]
      (Fin ((qT g gs u).1.d (othJ i)) → ZMod g.1.field.p)) :=
    sigD (matK (qT g gs u).1 (othJ i)).H (localS (matK (qT g gs u).1 (othJ i)).H
      (flagA (matK (qT g gs u).1 (othJ i)))
      (GroupIso.W9Deep.lcAlg C (jK (qT g gs u).1 (othJ i))).1 s)
  obtain ⟨L', U', hL', hU', hLU', hsimple, hdim⟩ : ∃ L' U' : Submodule (ZMod g.1.field.p)
      (Fin ((qT g gs u).1.d (othJ i)) → ZMod g.1.field.p), Inv Sgq L' ∧ Inv Sgq U' ∧ L' ≤ U' ∧
      (∀ M, Inv Sgq M → L' ≤ M → M ≤ U' → M = L' ∨ M = U') ∧
      finrank (ZMod g.1.field.p) U' = finrank (ZMod g.1.field.p) L' + coordN w :=
    block_simple hFS hs hsw hloc hcl hbig68
  -- transport to the coordinates of `g`
  let cE : (Fin ((qT g gs u).1.d (othJ i)) → ZMod g.1.field.p) ≃ₗ[ZMod g.1.field.p]
      (Fin (g.1.d (othJ i)) → ZMod g.1.field.p) :=
    LinearEquiv.funCongrLeft _ _ (finCongr hqd.symm)
  -- the subgroup `K_h` and its fixing property
  let Kh : Subgroup g.1.H := (genGroup g.1.m gs).comap g.1.H.subtype
  have hfix : ∀ h ∈ Kh, FixG (Dh C g ρ) (ρ i) (ρ (othJ i)) (ρ (othL i)) Jl Jj
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) h S
      (fun k => pvG (Dh C g ρ) (ρ (othJ i)) Jl Jj (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
          (eta0 C g.1 i))) (S k) * X k *
        pvG (Dh C g ρ) (ρ (othJ i)) Jl Jj (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i))
          (eta0 C g.1 i))) (S k) *
        vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))) :=
    fix_of_gen hgen
  obtain ⟨hV, hQ⟩ := not_imp.1 hTP
  -- the inclusion of the group of `q`
  let ι : (qT g gs u).1.H →* g.1.H :=
    { toFun := fun h => ⟨h.1, genGroup_le hgsH h.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hιK : (⊤ : Subgroup (qT g gs u).1.H).map ι ≤ Kh := by
    rintro _ ⟨h, -, rfl⟩
    exact h.2
  -- every element of the family is the action of an element of `K^{(3)}`
  have hfam : ∀ σ' ∈ Sgq, ∃ h : (qT g gs u).1.H, ι h ∈ der3 Kh ∧
      ∀ y, σ' y = ρc (othJ i) h *ᵥ y := by
    intro σ' hσ'
    obtain ⟨x, ⟨hxD, -⟩, rfl⟩ := hσ'
    obtain ⟨h, hh, hx⟩ := der3_map_of_eq (GroupIso.W5Deep.rhoU ρc (othJ i)) hHq hxD
    refine ⟨h, ?_, fun y => ?_⟩
    · have : ι h ∈ (der3 (⊤ : Subgroup (qT g gs u).1.H)).map ι := ⟨h, hh, rfl⟩
      rw [map_der3] at this
      exact der3_mono hιK this
    · subst hx
      exact congrArg (fun F => F y) (GroupIso.W5Deep.rhoU_apply ρc (othJ i) h)
  have hcomm : ∀ τ ∈ conjSet cE Sgq, ∀ Y ∈ tAlgG (Dh C g ρ) (ρ (othJ i)) Jl Jj
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) S, ∀ v, τ (Y *ᵥ v) = Y *ᵥ τ v := by
    intro τ hτ Y hY v
    obtain ⟨σ', hσ', rfl⟩ := hτ
    obtain ⟨h, hιh, hσy⟩ := hfam σ' hσ'
    have hcX := derived_comm_tAlgG hS hJl hJj hV hX hfix (ι h) hιh Y hY
    have hcast : ∀ y, cE (σ' (cE.symm y)) = ρ (othJ i) (ι h) *ᵥ y := by
      intro y
      rw [hσy]
      exact cast_mulVec hqd _ _ (fun a b => hentry h a b) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hcast, hcast, Matrix.mulVec_mulVec, hcX, ← Matrix.mulVec_mulVec]
  -- the core lemma
  have hfr : finrank (ZMod g.1.field.p) (U'.map (cE : (Fin ((qT g gs u).1.d (othJ i)) →
      ZMod g.1.field.p) →ₗ[ZMod g.1.field.p] (Fin (g.1.d (othJ i)) → ZMod g.1.field.p))) =
      finrank (ZMod g.1.field.p) (L'.map (cE : (Fin ((qT g gs u).1.d (othJ i)) →
      ZMod g.1.field.p) →ₗ[ZMod g.1.field.p] (Fin (g.1.d (othJ i)) → ZMod g.1.field.p))) +
        coordN w := by
    rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]
    exact hdim
  exact hQ (qpass_of_simple (inv_map hL') (inv_map hU') (Submodule.map_mono hLU')
    (simple_map hsimple) (by omega) _ hcomm (by omega))

end GroupIso.W21PGL
