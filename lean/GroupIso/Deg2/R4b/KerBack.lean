import GroupIso.Deg2.R4b.KerCorr

/-!
# Restoring the kernel translations (Step L3)

`quadratic:completion` (Step L3 of `quadratic:completion`), `rewrite:common-algorithm` (R4(d)) and `transport:translation-kernel`
(`transport:translation-kernel`, with the reconstruction `translationKernel_reconstruct`). From a
complete answer `w ⟨gs⟩` of the call with `P` replaced by `P + Δ` (`tkOf`), the complete answer of
the original call is read off:

* the witness `w` is replaced by `k⁻¹ w`, with `k ∈ K` and `ĉ_k ≡ α_w(x) - y` modulo `P`;
* each stabilizer generator `g` is replaced by `k_g⁻¹ g`, with `ĉ_{k_g} ≡ α_g(x) - x`;
* generators of `ker(Π ∘ ĉ|_K)` are added (`struct:additive-kernel`), and the generating set is
  compressed (`Cited.sims71_succinctGens`).

`tkBack`, `fixL_spec`, `back_spec`, `post_tkBack`.
-/

namespace GroupIso.Deg2.R4b

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.R4 Matrix
  Turing.MultiTapeTM
open GroupIso.GroupIsoSec (AddKerInst)

/-! ### Definitions -/

/-- The listed element `l` corrected by the kernel: `k⁻¹ l`, with `ĉ_k ≡ α_l(x) - z`. -/
def fixL (memb : PermGrp × List ℕ → Option SLP) (ao : AddKerInst.Out) (I : QTMTInst)
    (l : List ℕ) (z : FVec) : List ℕ :=
  permMulL I.m (permInvL I.m (corrK ao I (affSub (parQ I) (elemData memb I l) I.x z))) l

/-- **Step L3**: the complete answer of the call `f` from a complete answer of the call with the
kernel translations removed: the corrected witness, and the corrected stabilizer generators with
the generators of `ker(Π ∘ ĉ|_K)`, compressed. -/
def tkBack (memb : PermGrp × List ℕ → Option SLP) (pws : PermGrp × List ℕ → ElemsOut)
    (ak : AddKerInst → AddKerInst.Out) (sg : ℕ × List (List ℕ) → List ℕ)
    (x : CallSt × TransOut) : TransOut :=
  x.2.map fun wg =>
    (fixL memb (ak (akInst memb pws x.1.1)) x.1.1 wg.1 x.1.1.y,
      compress sg x.1.1.m ((wg.2.map fun g => fixL memb (ak (akInst memb pws x.1.1)) x.1.1 g x.1.1.x)
        ++ (ak (akInst memb pws x.1.1)).2.2))

/-! ### Affine computations -/

section Affine

variable {I : QTMTInst} [Fact I.field.p.Prime]
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
  {ch : I.H → Fin I.D → ZMod I.field.p} (hch : I.CocycleOK (decFp I.field.p) ρ ch)
include hch

/-- If `u` sends `x` to `y` and `v` fixes `x` modulo an invariant `T ⊇ P`, then `u v` sends `x` to
`y` modulo `T`. -/
theorem mod_mul_of {T : Submodule (ZMod I.field.p) (Fin I.D → ZMod I.field.p)}
    (hPT : I.Psp (decFp I.field.p) ≤ T) (hT : ∀ g, T.map (Matrix.toLin' (I.L ρ g)) ≤ T)
    {u v : I.H} {x y : Fin I.D → ZMod I.field.p} (hu : (I.L ρ u).mulVec x + ch u - y ∈ T)
    (hv : (I.L ρ v).mulVec x + ch v - x ∈ T) :
    (I.L ρ (u * v)).mulVec x + ch (u * v) - y ∈ T := by
  have e1 := hPT (hch.2.1 u v)
  have e : (I.L ρ (u * v)).mulVec x + ch (u * v) - y =
      (I.L ρ u).mulVec ((I.L ρ v).mulVec x + ch v - x) + ((I.L ρ u).mulVec x + ch u - y) +
        (ch (u * v) - (ch u + (I.L ρ u).mulVec (ch v))) := by
    rw [L_mul I ρ rfl, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add]
    abel
  rw [e]
  have h2 := hT u (Submodule.mem_map_of_mem hv)
  rw [Matrix.toLin'_apply] at h2
  exact T.add_mem (T.add_mem h2 hu) e1

/-- Correcting by a kernel element: if `ĉ_k ≡ L_σ x + ĉ_σ - z` modulo `P`, then `k⁻¹ σ` sends `x`
to `z` modulo `P`. -/
theorem mod_corr {k σ : I.H} (hk : k ∈ (bdHom ρ).ker) {x z : Fin I.D → ZMod I.field.p}
    (hkc : ch k - ((I.L ρ σ).mulVec x + ch σ - z) ∈ I.Psp (decFp I.field.p)) :
    (I.L ρ (k⁻¹ * σ)).mulVec x + ch (k⁻¹ * σ) - z ∈ I.Psp (decFp I.field.p) := by
  have h1 := ch_mul_ker hch (inv_mem hk) σ
  have h2 := ch_inv_ker hch hk
  have hL : I.L ρ (k⁻¹ * σ) = I.L ρ σ := by
    rw [L_mul I ρ rfl, L_ker (inv_mem hk), one_mul]
  rw [hL]
  have e : (I.L ρ σ).mulVec x + ch (k⁻¹ * σ) - z =
      (ch (k⁻¹ * σ) - (ch k⁻¹ + ch σ)) + (ch k⁻¹ + ch k) -
        (ch k - ((I.L ρ σ).mulVec x + ch σ - z)) := by abel
  rw [e]
  exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h2) hkc

end Affine

/-! ### The corrected elements -/

section Fix

variable {I : QTMTInst} [Fact I.field.p.Prime] {k : ℕ} (hv : I.ValidOver (decFp I.field.p) k)
  (hdeg : I.field.deg = 1)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
  (hρ : I.RepOK (decFp I.field.p) ρ)
  {ch : I.H → Fin I.D → ZMod I.field.p} (hch : I.CocycleOK (decFp I.field.p) ρ ch)
  {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
  {pws : PermGrp × List ℕ → ElemsOut} (hpws : PwsOK pws)
  {ak : AddKerInst → AddKerInst.Out} (hak : ∀ A : AddKerInst, A.Valid → A.Spec (ak A))

local notation "SV" => spanVecs (decFp I.field.p) I.D

include hv hdeg hρ hch hmemb hpws in
/-- `Π(P + Δ) ⊆ η(K)`. -/
theorem piU_mem_of_newP {v : Fin I.D → ZMod I.field.p} (hvP : v ∈ SV (newP memb pws I)) :
    piU I v ∈ Submodule.span (ZMod I.field.p)
      (Set.range fun g => (etaK hv hdeg hρ hch hpws g).toAdd) := by
  rw [span_newP hv, Submodule.mem_sup] at hvP
  obtain ⟨a, ha, b, hb, rfl⟩ := hvP
  rw [piU_add, (mem_Psp_iff_piU hv a).1 ha, zero_add]
  refine Submodule.span_induction (fun x hx => ?_) (by rw [piU_zero]; exact Submodule.zero_mem _)
    (fun x y _ _ hx hy => ?_) (fun t x _ hx => ?_) hb
  · obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    obtain ⟨h, -, hlh, hrel⟩ := kerC_rel hv hdeg hρ hch hmemb hpws hl
    have hmem : h.1 ∈ genGroup I.m (kerGens pws I) := mem_genGroup_of_permRep hl hlh
    refine Submodule.subset_span ⟨⟨h.1, hmem⟩, ?_⟩
    show (etaK hv hdeg hρ hch hpws ⟨h.1, hmem⟩).toAdd = _
    rw [etaK_apply, chK_eq]
    have := (mem_Psp_iff_piU hv _).1 hrel.2.2
    rw [piU_sub] at this
    exact (sub_eq_zero.1 this).symm
  · rw [piU_add]; exact Submodule.add_mem _ hx hy
  · rw [piU_smul]; exact Submodule.smul_mem _ t hx

include hv hdeg hρ hch hmemb hpws hak in
/-- **The corrected element** (`quadratic:completion`): if `σ` sends `x` to `z` modulo `P + Δ`,
then `fixL` lists `k⁻¹ σ` for some `k ∈ K`, and `k⁻¹ σ` sends `x` to `z` modulo `P`. -/
theorem fixL_spec {l : List ℕ} {σ : I.H} (hl : PermRep I.m l σ.1) {z : FVec}
    (hδ : (I.L ρ σ).mulVec (decVec (decFp I.field.p) I.D I.x) + ch σ -
      decVec (decFp I.field.p) I.D z ∈ SV (newP memb pws I)) :
    ∃ k : I.H, k ∈ (bdHom ρ).ker ∧
      PermRep I.m (fixL memb (ak (akInst memb pws I)) I l z) (k⁻¹ * σ).1 ∧
      (I.L ρ (k⁻¹ * σ)).mulVec (decVec (decFp I.field.p) I.D I.x) + ch (k⁻¹ * σ) -
        decVec (decFp I.field.p) I.D z ∈ I.Psp (decFp I.field.p) := by
  obtain ⟨g, hg, hrel⟩ := elemData_rel hv rfl hρ hch hmemb hl σ.2
  have : g = σ := Subtype.ext hg
  subst this
  set δ := decVec (decFp I.field.p) I.D (affSub (parQ I) (elemData memb I l) I.x z) with hδdef
  have hδe : δ = (I.L ρ g).mulVec (decVec (decFp I.field.p) I.D I.x) +
      decVec (decFp I.field.p) I.D (elemData memb I l).2.2 - decVec (decFp I.field.p) I.D z :=
    decVec_affSub hv rfl hrel.1 I.x z
  have hdiff : δ - ((I.L ρ g).mulVec (decVec (decFp I.field.p) I.D I.x) + ch g -
      decVec (decFp I.field.p) I.D z) ∈ I.Psp (decFp I.field.p) := by
    rw [hδe]
    have e : (I.L ρ g).mulVec (decVec (decFp I.field.p) I.D I.x) +
        decVec (decFp I.field.p) I.D (elemData memb I l).2.2 - decVec (decFp I.field.p) I.D z -
          ((I.L ρ g).mulVec (decVec (decFp I.field.p) I.D I.x) + ch g -
            decVec (decFp I.field.p) I.D z) =
        decVec (decFp I.field.p) I.D (elemData memb I l).2.2 - ch g := by abel
    rw [e]; exact hrel.2.2
  have hPN : I.Psp (decFp I.field.p) ≤ SV (newP memb pws I) := by
    rw [span_newP hv]; exact le_sup_left
  have hδN : δ ∈ SV (newP memb pws I) := by
    have e : δ = (δ - ((I.L ρ g).mulVec (decVec (decFp I.field.p) I.D I.x) + ch g -
        decVec (decFp I.field.p) I.D z)) + ((I.L ρ g).mulVec (decVec (decFp I.field.p) I.D I.x) +
          ch g - decVec (decFp I.field.p) I.D z) := by abel
    rw [e]
    exact Submodule.add_mem _ (hPN hdiff) hδ
  obtain ⟨k, hk, hrepk, hkc⟩ := corrK_spec hv hdeg hρ hch hmemb hpws hak
    (piU_mem_of_newP hv hdeg hρ hch hmemb hpws hδN)
  refine ⟨k, hk, ?_, mod_corr hch hk ?_⟩
  · exact permRep_permMulL (permRep_permInvL hrepk) hl
  · have e : ch k - ((I.L ρ g).mulVec (decVec (decFp I.field.p) I.D I.x) + ch g -
        decVec (decFp I.field.p) I.D z) =
        (ch k - δ) + (δ - ((I.L ρ g).mulVec (decVec (decFp I.field.p) I.D I.x) + ch g -
          decVec (decFp I.field.p) I.D z)) := by abel
    rw [e]
    exact Submodule.add_mem _ hkc hdiff

end Fix

/-! ### The complete answer of the original call -/

section Back

variable {I : QTMTInst} [Fact I.field.p.Prime] {k : ℕ} (hv : I.ValidOver (decFp I.field.p) k)
  (hdeg : I.field.deg = 1)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
  (hρ : I.RepOK (decFp I.field.p) ρ)
  {ch : I.H → Fin I.D → ZMod I.field.p} (hch : I.CocycleOK (decFp I.field.p) ρ ch)
  {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
  {pws : PermGrp × List ℕ → ElemsOut} (hpws : PwsOK pws)
  {ak : AddKerInst → AddKerInst.Out} (hak : ∀ A : AddKerInst, A.Valid → A.Spec (ak A))
  {sg : ℕ × List (List ℕ) → List ℕ} (hsg : SgOK sg)

local notation "SV" => spanVecs (decFp I.field.p) I.D
local notation "X" => decVec (decFp I.field.p) I.D I.x
local notation "Y" => decVec (decFp I.field.p) I.D I.y

include hv hdeg hρ hch hmemb hpws hak hsg in
/-- **Restoring the kernel translations** (`quadratic:completion`, `transport:translation-kernel`):
from a complete answer `w ⟨gs⟩` of the transporter modulo `P + Δ`, the corrected witness and
stabilizer generators, with the generators of `ker(Π ∘ ĉ|_K)`, give the complete transporter
modulo `P`. -/
theorem back_spec {w : List ℕ} {gs : List (List ℕ)}
    (hpost : TransOutSpec I.H {σ | ∃ h : I.H, h.1 = σ ∧ (I.L ρ h).mulVec X + ch h - Y ∈
      SV (newP memb pws I)} (some (w, gs))) :
    TransOutSpec I.H (I.Trans (decFp I.field.p) ρ ch)
      (some (fixL memb (ak (akInst memb pws I)) I w I.y,
        compress sg I.m ((gs.map fun g => fixL memb (ak (akInst memb pws I)) I g I.x) ++
          (ak (akInst memb pws I)).2.2))) ∧
    (compress sg I.m ((gs.map fun g => fixL memb (ak (akInst memb pws I)) I g I.x) ++
      (ak (akInst memb pws I)).2.2)).length ≤ I.m * I.m := by
  obtain ⟨w', hw, hw'H, ⟨W, hWw, hWT⟩, gs', hgs, hgsH, hcl⟩ := hpost
  subst hWw
  set ao := ak (akInst memb pws I) with hao
  have hPN : I.Psp (decFp I.field.p) ≤ SV (newP memb pws I) := by
    rw [span_newP hv]; exact le_sup_left
  have hinvP : ∀ g, (I.Psp (decFp I.field.p)).map (Matrix.toLin' (I.L ρ g)) ≤
      I.Psp (decFp I.field.p) := fun g => (hv.invariant ρ hρ g).2
  have hinvN : ∀ g, (SV (newP memb pws I)).map (Matrix.toLin' (I.L ρ g)) ≤
      SV (newP memb pws I) := newP_inv hv hdeg hρ hch hmemb hpws
  -- the corrected witness
  obtain ⟨kw, hkw, hrepw, hmodw⟩ := fixL_spec hv hdeg hρ hch hmemb hpws hak (σ := W) hw hWT
  set W0 := kw⁻¹ * W with hW0
  have hW0T : W0.1 ∈ I.Trans (decFp I.field.p) ρ ch := ⟨W0, rfl, hmodw⟩
  -- elements of the stabilizers
  have hS : ∀ h : I.H, W0.1 * h.1 ∈ I.Trans (decFp I.field.p) ρ ch ↔
      (I.L ρ h).mulVec X + ch h - X ∈ I.Psp (decFp I.field.p) := by
    intro h
    constructor
    · rintro ⟨u, hu, hmod⟩
      have : u = W0 * h := Subtype.ext hu
      subst this
      exact fix_mod rfl hch le_rfl hinvP hmodw hmod
    · intro hfix
      exact ⟨W0 * h, rfl, mod_mul_of hch le_rfl hinvP hmodw hfix⟩
  have hS' : ∀ h : I.H, h.1 ∈ Subgroup.closure {g | g ∈ gs'} ↔
      (I.L ρ h).mulVec X + ch h - X ∈ SV (newP memb pws I) := by
    intro h
    rw [hcl]
    constructor
    · rintro ⟨-, u, hu, hmod⟩
      have : u = W * h := Subtype.ext hu
      subst this
      exact fix_mod rfl hch hPN hinvN hWT hmod
    · intro hfix
      exact ⟨h.2, W * h, rfl, mod_mul_of hch hPN hinvN hWT hfix⟩
  -- the generators of `ker η`
  obtain ⟨hval, hEta⟩ := akInst_valid hv hdeg hρ hch hmemb hpws
  set η := etaK hv hdeg hρ hch hpws with hηdef
  obtain ⟨ks', hks, hkern⟩ : ∃ ks' : List (Equiv.Perm (Fin I.m)),
      List.Forall₂ (PermRep I.m) ao.2.2 ks' ∧
      ∀ g, g ∈ Subgroup.closure {x | x ∈ ks'} ↔
        ∃ h : genGroup I.m (kerGens pws I), h.1 = g ∧ etaK hv hdeg hρ hch hpws h = 1 :=
    (hak _ hval η hEta).2.2.2
  set G₀ := (gs.map fun g => fixL memb ao I g I.x) ++ ao.2.2 with hG₀
  -- the corrected generators
  have hfixg : ∀ l ∈ gs, ∃ g : I.H, PermRep I.m l g.1 ∧ ∃ kk : I.H, kk ∈ (bdHom ρ).ker ∧
      PermRep I.m (fixL memb ao I l I.x) (kk⁻¹ * g).1 ∧
      (I.L ρ (kk⁻¹ * g)).mulVec X + ch (kk⁻¹ * g) - X ∈ I.Psp (decFp I.field.p) := by
    intro l hl
    obtain ⟨g, hg, hlg⟩ := forall₂_mem_left' hgs hl
    have hgH := hgsH g hg
    have hfix := (hS' ⟨g, hgH⟩).1 (Subgroup.subset_closure hg)
    exact ⟨⟨g, hgH⟩, hlg, fixL_spec hv hdeg hρ hch hmemb hpws hak hlg hfix⟩
  -- kernel elements with `ĉ ∈ P` are generated by `ks'`
  have hkerS : ∀ kk : I.H, kk ∈ (bdHom ρ).ker → ch kk ∈ I.Psp (decFp I.field.p) →
      kk.1 ∈ Subgroup.closure {g | g ∈ ks'} := by
    intro kk hkk hc
    refine (hkern kk.1).2 ⟨⟨kk.1, (mem_genGroup_kerGens hv hdeg hρ hpws).2 ⟨kk, hkk, rfl⟩⟩, rfl, ?_⟩
    apply Multiplicative.toAdd.injective
    rw [etaK_apply, chK_eq, (mem_Psp_iff_piU hv _).1 hc, toAdd_one]
  have hksS : ∀ σ ∈ Subgroup.closure {g | g ∈ ks'}, ∃ kk : I.H, kk ∈ (bdHom ρ).ker ∧
      kk.1 = σ ∧ ch kk ∈ I.Psp (decFp I.field.p) := by
    intro σ hσ
    obtain ⟨h, rfl, hη⟩ := (hkern σ).1 hσ
    obtain ⟨kk, hkk, hkh⟩ := exists_ker_of_mem hv hdeg hρ hpws h.2
    refine ⟨kk, hkk, hkh, ?_⟩
    rw [mem_Psp_iff_piU hv]
    have := congrArg Multiplicative.toAdd hη
    rw [etaK_apply, ← hkh, chK_eq, toAdd_one] at this
    exact this
  have hks_le : Subgroup.closure {g | g ∈ ks'} ≤ genGroup I.m G₀ := by
    rw [Subgroup.closure_le]
    intro g hg
    obtain ⟨l, hl, hlg⟩ := forall₂_mem_right' hks hg
    exact mem_genGroup_of_permRep (List.mem_append_right _ hl) hlg
  -- the subgroup `S = {h ∈ H : W0 h ∈ Trans}`
  let S : Subgroup (Equiv.Perm (Fin I.m)) :=
    { carrier := {σ | σ ∈ I.H ∧ W0.1 * σ ∈ I.Trans (decFp I.field.p) ρ ch}
      mul_mem' := fun {a b} ha hb => ⟨I.H.mul_mem ha.1 hb.1, by
        have := trans_coset hv rfl hρ hch ha.2 hW0T hb.2
        rwa [show W0.1 * a * (W0.1)⁻¹ * (W0.1 * b) = W0.1 * (a * b) by group] at this⟩
      one_mem' := ⟨I.H.one_mem, by rw [mul_one]; exact hW0T⟩
      inv_mem' := fun {a} ha => ⟨I.H.inv_mem ha.1, by
        have := trans_coset hv rfl hρ hch hW0T ha.2 hW0T
        rwa [show W0.1 * (W0.1 * a)⁻¹ * W0.1 = W0.1 * a⁻¹ by group] at this⟩ }
  have hmemS : ∀ h : I.H, h.1 ∈ S ↔ (I.L ρ h).mulVec X + ch h - X ∈ I.Psp (decFp I.field.p) :=
    fun h => ⟨fun hh => (hS h).1 hh.2, fun hh => ⟨h.2, (hS h).2 hh⟩⟩
  have hkerP : ∀ kk : I.H, kk ∈ (bdHom ρ).ker →
      ((I.L ρ kk).mulVec X + ch kk - X ∈ I.Psp (decFp I.field.p) ↔
        ch kk ∈ I.Psp (decFp I.field.p)) := by
    intro kk hkk
    rw [L_ker hkk, one_mulVec, add_sub_cancel_left]
  -- `⟨G₀⟩ ≤ S`
  have hG0S : genGroup I.m G₀ ≤ S := by
    refine genGroup_le fun l hl σ hσ => ?_
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨g, -, kk, -, hrep, hfix⟩ := hfixg l0 hl0
      rw [hσ.unique hrep]
      exact (hmemS _).2 hfix
    · have hσk : σ ∈ ks' := mem_of_forall₂ hks hl hσ
      obtain ⟨kk, hkk, rfl, hc⟩ := hksS σ (Subgroup.subset_closure hσk)
      exact (hmemS kk).2 ((hkerP kk hkk).2 hc)
  have hG0H : ∀ σ ∈ genGroup I.m G₀, σ ∈ I.H := fun σ hσ => (hG0S hσ).1
  -- the decomposition `⟨gs'⟩ ⊆ K ⟨G₀⟩`
  have hdec : ∀ τ ∈ Subgroup.closure {g | g ∈ gs'}, ∃ kk : I.H, kk ∈ (bdHom ρ).ker ∧
      ∃ s ∈ genGroup I.m G₀, τ = kk.1 * s := by
    intro τ hτ
    induction hτ using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨l, hl, hlg⟩ := forall₂_mem_right' hgs hg
      obtain ⟨g', hlg', kk, hkk, hrep, -⟩ := hfixg l hl
      have hgg : g = g'.1 := hlg.unique hlg'
      refine ⟨kk, hkk, (kk⁻¹ * g').1,
        mem_genGroup_of_permRep (List.mem_append_left _ (List.mem_map.2 ⟨l, hl, rfl⟩)) hrep, ?_⟩
      rw [hgg, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
    | one => exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
    | mul a b _ _ iha ihb =>
      obtain ⟨k1, hk1, s1, hs1, rfl⟩ := iha
      obtain ⟨k2, hk2, s2, hs2, rfl⟩ := ihb
      set s1' : I.H := ⟨s1, hG0H s1 hs1⟩
      refine ⟨k1 * (s1' * k2 * s1'⁻¹), mul_mem hk1 (conj_mem_ker hk2), s1 * s2,
        mul_mem hs1 hs2, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, s1']
      group
    | inv a _ iha =>
      obtain ⟨k1, hk1, s1, hs1, rfl⟩ := iha
      set s1' : I.H := ⟨s1, hG0H s1 hs1⟩
      refine ⟨s1'⁻¹ * k1⁻¹ * s1'⁻¹⁻¹, conj_mem_ker (inv_mem hk1), s1⁻¹, inv_mem hs1, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, s1']
      group
  -- `S ≤ ⟨G₀⟩`
  have hSG0 : S ≤ genGroup I.m G₀ := by
    intro σ hσ
    have hσH : σ ∈ I.H := hσ.1
    have hfix := (hmemS ⟨σ, hσH⟩).1 hσ
    have hτ := (hS' ⟨σ, hσH⟩).2 (hPN hfix)
    obtain ⟨kk, hkk, s, hs, hσe⟩ := hdec σ hτ
    have hkS : kk.1 ∈ S := by
      have : kk.1 = σ * s⁻¹ := by rw [hσe]; group
      rw [this]
      exact S.mul_mem hσ (S.inv_mem (hG0S hs))
    have hc := (hkerP kk hkk).1 ((hmemS kk).1 hkS)
    rw [hσe]
    exact mul_mem (hks_le (hkerS kk hkk hc)) hs
  -- `G₀` lists permutations
  have hpermG0 : PermsOK I.m G₀ := by
    intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
      obtain ⟨g, -, kk, -, hrep, -⟩ := hfixg l0 hl0
      exact ⟨_, hrep⟩
    · obtain ⟨σ, -, hσ⟩ := forall₂_mem_left' hks hl
      exact ⟨σ, hσ⟩
  obtain ⟨hsub, hgen, hlenC⟩ := compress_spec hsg hpermG0
  have hpermC : PermsOK I.m (compress sg I.m G₀) := fun l hl => hpermG0 l (hsub l hl)
  have hcl0 := closure_eq_genGroup (forall₂_decPerm hpermC)
  refine ⟨⟨W0.1, hrepw, W0.2, hW0T, (compress sg I.m G₀).map (decPerm I.m),
    forall₂_decPerm hpermC, fun g hg => ?_, fun h => ?_⟩, hlenC⟩
  · have : g ∈ Subgroup.closure {g | g ∈ (compress sg I.m G₀).map (decPerm I.m)} :=
      Subgroup.subset_closure hg
    rw [hcl0, hgen] at this
    exact hG0H g this
  · rw [hcl0, hgen]
    exact ⟨fun hh => hG0S hh, fun hh => hSG0 hh⟩

end Back

/-! ### Step L3 for a call -/

section Call

variable {R : RootPar} {f : CallSt} {memb : PermGrp × List ℕ → Option SLP}
  {pws : PermGrp × List ℕ → ElemsOut} {ak : AddKerInst → AddKerInst.Out}
  {sg : ℕ × List (List ℕ) → List ℕ}

/-- **Step L3 is correct** (`quadratic:completion`): a complete answer of the call with the kernel
translations removed gives, through `tkBack`, a complete answer of the original call. -/
theorem post_tkBack (hmemb : MembOK' memb) (hpws : PwsOK pws)
    (hak : ∀ A : AddKerInst, A.Valid → A.Spec (ak A)) (hsg : SgOK sg) (hB : R.Bounds)
    (hf : Pre f R) {out : TransOut} (hpost : Post (tkOf memb pws f) R out) :
    Post f R (tkBack memb pws ak sg (f, out)) := by
  have hsub := subOK_newP hmemb hpws hf
  have hpre := pre_tkOf hmemb hpws hf
  cases out with
  | none =>
    refine ⟨fun h hh htr => ?_, fun w gs h => by cases h⟩
    exact hpost.1 h hh (tr_subset_quotCall hf hsub htr)
  | some wg =>
    obtain ⟨w, gs⟩ := wg
    obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
    have hfield := hf.field
    simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
    obtain ⟨rfl, rfl⟩ := hfield
    have hm := hf.m_eq
    dsimp only at hm
    subst hm
    have hv := hf.valid
    have : Fact R.p.Prime := ⟨hf.prime⟩
    have hdeg : (FieldPres.mk R.p [0, 1]).deg = 1 := rfl
    obtain ⟨ρ0, hρ0⟩ := hv.rep
    obtain ⟨ch0, hch0⟩ := hv.cocycle ρ0 hρ0
    have hch0' : QTMTInst.CocycleOK (tkOf memb pws (⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape,
        P, N, c, x, y, bud⟩, bk)).1 (decFp R.p) ρ0 ch0 :=
      ⟨hch0.1, fun g h => hsub.P_le (hch0.2.1 g h), fun j hj σ hσ => hsub.P_le (hch0.2.2 j hj σ hσ)⟩
    have htr := tr_eq_trans hf hρ0 hch0
    have htr' := tr_eq_trans hpre hρ0 hch0'
    obtain ⟨hpost1, -⟩ := hpost
    rw [htr'] at hpost1
    obtain ⟨hspec, hlen⟩ := back_spec hv hdeg hρ0 hch0 hmemb hpws hak hsg hpost1
    refine ⟨?_, fun w' gs' h => ?_⟩
    · rw [htr]
      exact hspec
    · cases h
      exact hlen.trans (Nat.mul_le_mul hB.m_le hB.m_le)

/-- **Steps L1 and L3 for a call** (`quadratic:completion`): the new call satisfies the
invariants, is a classical core call when the old one is, its kernel fixes `Q`, and complete
answers are lifted back. -/
theorem trans_kernel_spec (hmemb : MembOK' memb) (hpws : PwsOK pws)
    (hak : ∀ A : AddKerInst, A.Valid → A.Spec (ak A)) (hsg : SgOK sg) (hB : R.Bounds)
    (hf : Pre f R) (hcg : CoreGrp R f) :
    Pre (tkOf memb pws f) R ∧ CoreGrp R (tkOf memb pws f) ∧ KerFree R (tkOf memb pws f) ∧
      ∀ out, Post (tkOf memb pws f) R out → Post f R (tkBack memb pws ak sg (f, out)) :=
  ⟨pre_tkOf hmemb hpws hf, coreGrp_tkOf hcg, kerFree_tkOf hmemb hpws hf,
    fun _ hpost => post_tkBack hmemb hpws hak hsg hB hf hpost⟩

end Call

end GroupIso.Deg2.R4b
