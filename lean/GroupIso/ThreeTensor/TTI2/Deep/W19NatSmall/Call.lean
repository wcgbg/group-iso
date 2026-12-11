import GroupIso.ThreeTensor.TTI2.Deep.W19NatSmall.Block
import GroupIso.ThreeTensor.TTI2.Deep.W19NatSmall.Comm
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.BadTrans
import GroupIso.ThreeTensor.TTI2.Deep.G7P.Charge
import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Cont
import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Card
import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.Child

/-!
# The bad-tuple family: small natural constituents of the children

The proof of `W18Bal.bad_natSmall` (`tensor:g7-centralizer-progress`, with
`tensor:field-quotient-alternative`(ii), for the bad-tuple family of
`tensor:affine-reduction`, charged in `tensor:g7-image-budget`), on the comparison
`g = W9Deep.tCall C f` of a call `f` on which Step G7 runs, for the restricted comparison
`q = qT g gs u` in a coset of the stabilizer `K = ⟨gs⟩` of a failing triple of marks `S` and of
its observations:

1. the third derived subgroup of `K` centralizes the tuple algebra `B = ⟨𝕂, T(ξ) N₀^{-1}⟩`
   (`derived_comm_tAlg`);
2. a large classical block of `K` on `V_j` (the data of `thm:group-1` and `thm:large-component`
   on which `W14G7P.NatSmall` is read) gives a simple subquotient of `V_j` of dimension `dim X_s`
   for elements of `K^{(3)}` (`block_simple`);
3. if `64 dim X_s > 63 d_j`, then `dim X_s > f (a - ⌊a/32⌋)` and `2 dim X_s > d_j`, and
   `qpass_of_simple` gives `B` a field quotient with an annihilator of dimension at least
   `f (a - ⌊a/32⌋)`, so the triple passes, a contradiction.

The numerical facts: `d_j = f a` with `a > 68` (`dj_big`, the argument of
`W17Unbal.pair_field_dim`: the large classical component of `V_j` commutes with `𝕂`), so
`64 f (a - ⌊a/32⌋) ≤ 63 f a`; this is the hypothesis `n ≥ 64` of `tensor:affine-reduction`, `tensor:g7-image-budget`.

* `tinv_mono`: the invariant for a larger root parameter `L` (the restricted comparison of a
  generating list `gs` of any length satisfies the invariant for `L ≥ |gs|`);
* `qT_rep_entry'`: `W18Nu.qT_rep_entry` without the covering hypothesis;
* `dj_big`: `d_j = [𝕂 : F_p] a` with `a > 68`, and `d_j ≤ d₀`;
* `natSmall_core`: the statement of `W18Bal.bad_natSmall` for `C ≥ W9Deep.lcC1`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W19NatSmall

open Matrix Module
open GroupIso.MatrixGroup
open GroupIso.Deg2.Alg (CallSt pOf origDim genGroup_le)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.GroupIsoSec.CohomAlg (mv mv_fin)
open GroupIso.Deg2.Alg3 (compF mv_compF)
open GroupIso.W11DeepT (qT hinvI triI)
open GroupIso.W17Bal
open GroupIso.W9Deep (othJ othL lcC1 tCall)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp)
open GroupIso.W16Pair (pairB)
open GroupIso.W16Jz (commSub pairSp)
open GroupIso.W5Deep (matK flagA)
open GroupIso.W6Deep (locK jK)

/-! ### The invariant for a larger root parameter -/

/-- **The invariant holds for every larger root parameter `L`.** -/
theorem tinv_mono {R : TRoot} {g : CallSt} (hg : TInv R g) {L : ℕ} (hL : R.L ≤ L) :
    TInv ⟨R.m, L⟩ g := by
  have hLL : R.L * R.L ≤ L * L := Nat.mul_le_mul hL hL
  refine ⟨hg.ok, ?_, hg.shape, hg.P_nil, le_trans hg.m_le hL, le_trans hg.p_le hL,
    le_trans hg.gens_le hLL, le_trans hg.c_le hLL, le_trans hg.N_le (Nat.add_le_add_left hL _), ?_⟩
  · rcases hg.mods with h | h
    · exact Or.inl ⟨h.1, le_trans h.2 hL⟩
    · exact Or.inr ⟨h.1, le_trans h.2 hLL⟩
  · rcases hg.book with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h.len, h.rest, h.dim_le, h.ref_le,
        le_trans h.pd_le (Nat.mul_le_mul hLL hLL)⟩

/-! ### The representations of a restricted comparison -/

/-- **The representations of a restricted comparison are the restrictions** (entrywise;
`W18Nu.qT_rep_entry` with the hypotheses on the coset only). -/
theorem qT_rep_entry' {R : TRoot} {g : CallSt} (hg : TInv R g) {gs : List (List ℕ)}
    (hgs : PermsOK g.1.m gs) (hgsH : ∀ l ∈ gs, ∀ σ, PermRep g.1.m l σ → σ ∈ g.1.H)
    (hlen : gs.length ≤ R.L * R.L) {u : List ℕ} {u' : Equiv.Perm (Fin g.1.m)}
    (hu' : PermRep g.1.m u u') (huH : u' ∈ g.1.H) [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ)
    {ρc : (i : ℕ) → (qT g gs u).1.H →* Matrix (Fin ((qT g gs u).1.d i))
      (Fin ((qT g gs u).1.d i)) (ZMod (pOf g))}
    (hρc : (qT g gs u).1.RepOK (decFp (pOf g)) ρc) {k : ℕ} (hk : k < 3)
    (h : (qT g gs u).1.H) (a b : ℕ) :
    mv (ρc k h) a b = mv (ρ k ⟨h.1, genGroup_le hgsH h.2⟩) a b := by
  have hv := hg.ok.1.2.2
  have hfield : g.1.field = FieldPres.prime (pOf g) := hg.ok.1.2.1
  have hF := GroupIso.W5Deep.fibIn_rCall hg hu' huH hgs hgsH
  have hρJ := GroupIso.Deg2.Alg2.resRep_ok hv hfield GroupIso.W4Deep.membA_spec hF hρ
  have hr := GroupIso.W5Deep.tinv_rCall hg hu' huH hgs hgsH hlen
  have hJ := GroupIso.W4Deep.parOK_of_tinv hr
  let J : QTMTInst := GroupIso.Deg2.Alg2.fibInst GroupIso.W4Deep.membA g.1 g.1.N u gs
  have hbox : J.d 0 + 0 ≤ J.d 0 := le_rfl
  have hmode : 0 + J.d 0 = J.d 0 := zero_add _
  let ρJ := GroupIso.Deg2.Alg2.resRep
    (GroupIso.Deg2.Alg2.fibInst_H_le (memb := GroupIso.W4Deep.membA) hF) ρ
  have hrep := GroupIso.W4Deep.repOK_rhoC (p := pOf g) (J := J) (k := 0) (off := 0)
    (mk := J.d 0) (B := GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))
    (Bi := GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0)) rfl hJ.valid.reps_len hJ.mods
    (by norm_num) hbox (GroupIso.W4Deep.mode_top hmode) (hinvI _) (triI J ρJ) hρJ
  have key : ∀ h' : J.H, mv (GroupIso.W4Deep.rhoC (by norm_num : (0 : ℕ) < 3) hbox
      (GroupIso.W4Deep.mode_top hmode) (hinvI _) ρJ (triI J ρJ) k h') a b =
      mv (ρ k ⟨h'.1, GroupIso.Deg2.Alg2.fibInst_H_le (memb := GroupIso.W4Deep.membA) hF
        h'.2⟩) a b := by
    intro h'
    erw [GroupIso.W4Deep.rhoC_lt _ _ _ _ _ _ hk]
    have hd : (GroupIso.W4Deep.childInst J 0 0 (J.d 0) (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))
        (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))).d k = g.1.d k := by
      rw [GroupIso.W4Deep.childInst_d _ _ _ _ _ _ hk]
      unfold GroupIso.W4Deep.cdim
      split_ifs with h0
      · subst h0; rfl
      · rfl
    by_cases hab : a < (GroupIso.W4Deep.childInst J 0 0 (J.d 0)
        (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))
        (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))).d k ∧ b < (GroupIso.W4Deep.childInst J 0 0
        (J.d 0) (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))
        (GroupIso.GroupIsoSec.ModAlg.idMatL (J.d 0))).d k
    · rw [mv_compF _ _ hab.1 hab.2]
      have hco : GroupIso.W4Deep.coff 0 0 k = 0 := by simp [GroupIso.W4Deep.coff]
      simp only [hco, add_zero]
      rcases eq_or_ne k 0 with rfl | hk0
      · erw [GroupIso.W4Deep.rho1_k]
        simp only [GroupIso.GroupIsoSec.ModAlg.idMatL_dec, one_mul, mul_one]
        rfl
      · erw [GroupIso.W4Deep.rho1_ne _ _ hk0]
        rfl
    · have h1 : ¬ (a < g.1.d k ∧ b < g.1.d k) := by rwa [hd] at hab
      simp only [mv]
      rw [dite_eq_right hab, dite_eq_right h1]
  have e := GroupIso.Deg2.Alg.rep_unique hρc hrep
  subst e
  exact key h

/-! ### The dimension of the operator argument over `𝕂` -/

/-- **`d_j = [𝕂 : F_p] a` with `a > 68`** (`tensor:writing-pairing-maps-coordinates`, `tensor:affine-reduction`: "every paired
natural space used below has dimension at least `64` over its defining field"; the argument of
`W17Unbal.pair_field_dim`): on the comparison `g = W9Deep.tCall C f` of a call on which Step G7
runs, every argument `V_k` is a `𝕂`-space for `𝕂 = End_D̂(V_k)`, and its large classical component
`S` (`W11Deep.G2Exit`, multiplicity one) consists of matrices commuting with `𝕂`, of which there
are at most `p^{d_k a}`, while `|S| > p^{C d₀} ≥ p^{68 d_k}`. Also `d_k ≤ d₀`. -/
theorem dj_big {R : TRoot} {C : ℕ} (hC : lcC1 ≤ C) {f : CallSt} (hf : G7Hyp R C f)
    [Fact (tCall C f).1.field.p.Prime]
    {ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i)) (Fin ((tCall C f).1.d i))
      (ZMod (tCall C f).1.field.p)}
    (hρ : (tCall C f).1.RepOK (decFp (tCall C f).1.field.p) ρ) {k : ℕ} (hk : k < 3) :
    ∃ a, (tCall C f).1.d k =
      finrank (ZMod (tCall C f).1.field.p) (commSub (Dh C (tCall C f) ρ) (ρ k)) * a ∧ 68 < a ∧
      (tCall C f).1.d k ≤ origDim (tCall C f) := by
  classical
  have hg : TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hp2 : 2 ≤ (tCall C f).1.field.p := (Fact.out : (tCall C f).1.field.p.Prime).two_le
  have hmult : ∀ sg w, locK (tCall C f).1 k = some (sg, w) → w.length < 2 := by
    intro sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hf.exit2 k hk
    exact hf.paper k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  have hD := irrOn_g hC hf hρ
  set E := commSub (Dh C (tCall C f) ρ) (ρ k) with hE
  have hEu : ∀ X : E, IsUnit X ∨ X = 0 := fun X => by
    by_cases hX : X = 0
    · exact Or.inr hX
    · exact Or.inl (GroupIso.W16Jz.isUnit_of_mem_comm (hD k hk) X hX)
  have hcardE : Nat.card E = (tCall C f).1.field.p ^ finrank (ZMod (tCall C f).1.field.p) E := by
    have : Finite (Matrix (Fin ((tCall C f).1.d k)) (Fin ((tCall C f).1.d k))
        (ZMod (tCall C f).1.field.p)) := inferInstanceAs (Finite (Fin _ → Fin _ → _))
    have := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod (tCall C f).1.field.p),
      ZMod.card]
  obtain ⟨a, hpa, hcomm⟩ := GroupIso.W18Unbal.card_comm_le E hEu
  rw [ZMod.card, hcardE, ← pow_mul] at hpa
  have hda : (tCall C f).1.d k = finrank (ZMod (tCall C f).1.field.p) E * a :=
    Nat.pow_right_injective hp2 hpa
  rw [ZMod.card] at hcomm
  obtain ⟨hbig, hdD, hcont⟩ := GroupIso.W18Unbal.cont_D hg hk (hf.irr k hk) (hf.prim k hk) hC
    hf.init (hf.exit2 k hk) hmult hρ
  let lin : GroupIso.W13Cover.locS (tCall C f) k →
      ((Fin ((tCall C f).1.d k) → ZMod (tCall C f).1.field.p) →ₗ[ZMod (tCall C f).1.field.p]
        (Fin ((tCall C f).1.d k) → ZMod (tCall C f).1.field.p)) := fun q => q.1.val
  let φ : GroupIso.W13Cover.locS (tCall C f) k →
      {M : Matrix (Fin ((tCall C f).1.d k)) (Fin ((tCall C f).1.d k)) (ZMod (tCall C f).1.field.p)
        // ∀ X ∈ E, M * X = X * M} := fun q =>
    ⟨LinearMap.toMatrix' (lin q), by
      obtain ⟨h, hDh, hq⟩ := hcont q q.2
      have e : lin q = Matrix.toLin' (ρ k h) := by
        rw [← GroupIso.W5Deep.rhoU_apply]; exact congrArg Units.val hq.symm
      rw [e, LinearMap.toMatrix'_toLin']
      intro X hX
      exact hX h ((GroupIso.W12Cubic.mem_Dh).2 hDh)⟩
  have hφ : Function.Injective φ := by
    intro q q' hqq
    have e := LinearMap.toMatrix'.injective (congrArg Subtype.val hqq)
    exact Subtype.ext (Units.ext e)
  have hfin : Finite {M : Matrix (Fin ((tCall C f).1.d k)) (Fin ((tCall C f).1.d k))
      (ZMod (tCall C f).1.field.p) // ∀ X ∈ E, M * X = X * M} := Subtype.finite
  have hlt : (tCall C f).1.field.p ^ (68 * (tCall C f).1.d k) <
      (tCall C f).1.field.p ^ ((tCall C f).1.d k * a) := by
    calc (tCall C f).1.field.p ^ (68 * (tCall C f).1.d k)
        ≤ (tCall C f).1.field.p ^ (C * origDim (tCall C f)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (le_trans GroupIso.W9Deep.le_lcC1 hC) hdD)
      _ < Nat.card (GroupIso.W13Cover.locS (tCall C f) k) := hbig
      _ ≤ _ := Nat.card_le_card_of_injective φ hφ
      _ ≤ _ := hcomm
  have h68 : 68 * (tCall C f).1.d k < (tCall C f).1.d k * a :=
    (Nat.pow_lt_pow_iff_right (by omega)).1 hlt
  refine ⟨a, hda, ?_, hdD⟩
  rw [Nat.mul_comm] at h68
  exact Nat.lt_of_mul_lt_mul_left h68

/-! ### Transport of a simple subquotient along a linear equivalence -/

section Transport

variable {K : Type} [Field K] {n n' : ℕ} (e : (Fin n' → K) ≃ₗ[K] (Fin n → K))

/-- The family conjugated by `e`. -/
def conjSet (Sg : Set ((Fin n' → K) →ₗ[K] (Fin n' → K))) :
    Set ((Fin n → K) →ₗ[K] (Fin n → K)) :=
  {τ | ∃ σ ∈ Sg, τ = (e : (Fin n' → K) →ₗ[K] (Fin n → K)) ∘ₗ σ ∘ₗ
    (e.symm : (Fin n → K) →ₗ[K] (Fin n' → K))}

variable {e} {Sg : Set ((Fin n' → K) →ₗ[K] (Fin n' → K))}

theorem inv_map {M : Submodule K (Fin n' → K)} (hM : Inv Sg M) :
    Inv (conjSet e Sg) (M.map (e : (Fin n' → K) →ₗ[K] (Fin n → K))) := by
  rintro τ ⟨σ, hσ, rfl⟩ _ ⟨v, hv, rfl⟩
  refine ⟨σ v, hM σ hσ v hv, ?_⟩
  simp

theorem inv_comap {M : Submodule K (Fin n → K)} (hM : Inv (conjSet e Sg) M) :
    Inv Sg (M.comap (e : (Fin n' → K) →ₗ[K] (Fin n → K))) := by
  intro σ hσ v hv
  have := hM _ ⟨σ, hσ, rfl⟩ _ hv
  simpa using this

theorem simple_map {L U : Submodule K (Fin n' → K)}
    (hsimple : ∀ M, Inv Sg M → L ≤ M → M ≤ U → M = L ∨ M = U) :
    ∀ M, Inv (conjSet e Sg) M → L.map (e : (Fin n' → K) →ₗ[K] (Fin n → K)) ≤ M →
      M ≤ U.map (e : (Fin n' → K) →ₗ[K] (Fin n → K)) →
      M = L.map (e : (Fin n' → K) →ₗ[K] (Fin n → K)) ∨
        M = U.map (e : (Fin n' → K) →ₗ[K] (Fin n → K)) := by
  intro M hM hLM hMU
  have hM' : M = (M.comap (e : (Fin n' → K) →ₗ[K] (Fin n → K))).map
      (e : (Fin n' → K) →ₗ[K] (Fin n → K)) :=
    (Submodule.map_comap_eq_of_surjective e.surjective M).symm
  have h1 : L ≤ M.comap (e : (Fin n' → K) →ₗ[K] (Fin n → K)) := fun v hv =>
    hLM ⟨v, hv, rfl⟩
  have h2 : M.comap (e : (Fin n' → K) →ₗ[K] (Fin n → K)) ≤ U := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ := hMU hv
    rw [e.injective hwv] at hw
    exact hw
  rcases hsimple _ (inv_comap hM) h1 h2 with h | h
  · left; rw [hM', h]
  · right; rw [hM', h]

end Transport

/-! ### The main argument -/

/-- Matrices with the same entries act alike after the identification of the coordinates. -/
theorem cast_mulVec {K : Type*} [CommRing K] {n m : ℕ} (hnm : n = m)
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin m) (Fin m) K)
    (hAB : ∀ a b : ℕ, mv A a b = mv B a b) (y : Fin m → K) :
    LinearEquiv.funCongrLeft K K (finCongr hnm.symm)
      (A *ᵥ (LinearEquiv.funCongrLeft K K (finCongr hnm.symm)).symm y) = B *ᵥ y := by
  have := GroupIso.W18Nu.mulVec_cast hnm A B hAB
    ((LinearEquiv.funCongrLeft K K (finCongr hnm.symm)).symm y)
  rw [this, LinearEquiv.apply_symm_apply]

/-- An element of the third derived subgroup of an image comes from the third derived subgroup. -/
theorem der3_map_of_eq {G G' : Type*} [Group G] [Group G'] (φ : G →* G') {H : Subgroup G'}
    (hH : H = (⊤ : Subgroup G).map φ) {x : G'} (hx : x ∈ der3 H) :
    ∃ h ∈ der3 (⊤ : Subgroup G), φ h = x := by
  subst hH
  rw [← map_der3] at hx
  exact hx

/-- An element of the group generated by `gs` has the property `P` of the characterization. -/
theorem fix_of_gen {m : ℕ} {H : Subgroup (Equiv.Perm (Fin m))} {P : H → Prop}
    {gs : List (List ℕ)} (hgen : ∀ σ, σ ∈ genGroup m gs ↔ σ ∈ H ∧ ∃ h : H, h.1 = σ ∧ P h) :
    ∀ h : H, h ∈ (genGroup m gs).comap H.subtype → P h := by
  intro h hh
  obtain ⟨-, h', hh', hP⟩ := (hgen h.1).1 hh
  have : h' = h := Subtype.ext hh'
  subst this
  exact hP

/-- **The bad-tuple family has small natural constituents on the operator argument** (the
argument of `W18Bal.bad_natSmall` on a comparison `g` with the facts used: the invariant, the
setting of `W17Bal.Bridge`, `d_j = [𝕂 : F_p] a` with `a > 68` and `d_j ≤ d₀`). -/
theorem natSmall_of {C : ℕ} (hC : lcC1 ≤ C) {R : TRoot} {g : CallSt} (hg : TInv R g)
    (hini : Initialized g) (hirr : ∀ k < 3, IrredArg g k) {i : ℕ} [Fact g.1.field.p.Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
    (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
    (hS : Setting (Dh C g ρ) (ρ (othJ i)) (ρ (othL i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i))))
    {a : ℕ} (hda : g.1.d (othJ i) =
      finrank (ZMod g.1.field.p) (commSub (Dh C g ρ) (ρ (othJ i))) * a) (ha68 : 68 < a)
    (hdD : g.1.d (othJ i) ≤ origDim g)
    {S : Fin 3 → Fin (g.1.d i) → ZMod g.1.field.p}
    (hTP : ¬ TPass (Dh C g ρ) (ρ (othJ i))
        (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
        (needT C g.1 i) (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) S)
    {gs : List (List ℕ)} (hgs : PermsOK g.1.m gs)
    (hgen : ∀ σ, σ ∈ genGroup g.1.m gs ↔ σ ∈ g.1.H ∧
        ∃ h : g.1.H, h.1 = σ ∧ GroupIso.W18Bal.FixB (Dh C g ρ) ρ i h S
          (fun k => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) (S k)))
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
  have hfix : ∀ h ∈ Kh, ∀ k, ρ (othJ i) h * con (slcN g.1.d i (decVec (decFp g.1.field.p)
      g.1.D g.1.x)) (S k) * (ρ (othL i) h)ᵀ - con (slcN g.1.d i (decVec (decFp g.1.field.p)
      g.1.D g.1.x)) (S k) ∈ pairSp (Dh C g ρ) (ρ (othJ i)) (ρ (othL i)) := by
    intro h hh k
    have hP := fix_of_gen (P := fun h => GroupIso.W18Bal.FixB (Dh C g ρ) ρ i h S
      (fun k => con (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) (S k))) hgen h hh
    exact (hP k).2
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
  have hcomm : ∀ τ ∈ conjSet cE Sgq, ∀ X ∈ tAlg (Dh C g ρ) (ρ (othJ i))
      (vmat (decVec (decFp g.1.field.p) (g.1.d (othJ i) * g.1.d (othL i)) (eta0 C g.1 i)))
      (slcN g.1.d i (decVec (decFp g.1.field.p) g.1.D g.1.x)) S, ∀ v, τ (X *ᵥ v) = X *ᵥ τ v := by
    intro τ hτ X hX v
    obtain ⟨σ', hσ', rfl⟩ := hτ
    obtain ⟨h, hιh, hσy⟩ := hfam σ' hσ'
    have hcX := derived_comm_tAlg hS hfix (ι h) hιh X hX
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
  apply hTP
  exact qpass_of_simple (inv_map hL') (inv_map hU') (Submodule.map_mono hLU')
    (simple_map hsimple) (by omega) _ hcomm (by omega)

end GroupIso.W19NatSmall
