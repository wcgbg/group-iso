import GroupIso.ThreeTensor.Alg2.DataPolyTime

/-!
# The remaining affine fibre (`transport:fiber`)

`transport:fiber`, used in the proof of `thm:deg3` at `thm:deg3`. Given a
valid instance `I` of the quotient tensor module transporter over `F_p`, an `H`-invariant
subspace `N_U` with `P ≤ N_U ≤ N`, and the complete answer `w ⟨gs⟩` of the comparison modulo
`N_U`, the fibre on `U = N_U/P` is the instance `fibInst` with

* group `K = ⟨gs⟩ = Stab_H(x + N_U)`, given by a succinct generating subset of `gs`
  (`GroupIso.Cited.sims71_succinctGens`);
* the matrices `ρ_i(k)` of its generators and one translation `β_k = L_k x + ĉ_k - x ∈ N_U` per
  generator, computed along straight-line programs (`adataOf`, `Data.lean`);
* numerator `N_U` (the listed vectors), denominator `P`, source `0` and target
  `y_U = α_{w⁻¹}(y) - x = L_{w⁻¹} y + ĉ_{w⁻¹} - x`.

Then `Trans_H(x + P, y + P) = w Trans_K(0 + P, y_U + P)` (`fib_trans_iff`), which is the
specification `FibreOK` of the local step. The affine identities used are those of the proof of
`transport:fiber`, modulo an invariant subspace (`aff_shift`, `aff_stab`, `aff_target`).

* `fib_spec`: correctness; `fibInst_polyTime`: polynomial time.
* `qtmt_fibre_alg`: the statement of `GroupIso.ThreeTensor.Alg.qtmt_fibre`.
-/

namespace GroupIso.ThreeTensor.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2 Matrix
open GroupIso.ThreeTensor.Alg (FibreOK FibPre quotInst NUsp mulOut permMul permRep_permMul)

/-! ### Affine actions modulo an invariant subspace -/

section Affine

variable {K : Type*} [Field K] {n : ℕ} {G : Type*} [Group G] {L : G → Matrix (Fin n) (Fin n) K}
  (hL1 : L 1 = 1) (hLm : ∀ g h, L (g * h) = L g * L h) {P : Submodule K (Fin n → K)}
  {c : G → Fin n → K} (hc : ∀ g h, c (g * h) - (c g + L g *ᵥ c h) ∈ P)
include hL1 hLm

theorem aff_mem_iff {Q : Submodule K (Fin n → K)} (hQ : ∀ g, ∀ v ∈ Q, L g *ᵥ v ∈ Q) (g : G)
    (v : Fin n → K) : L g *ᵥ v ∈ Q ↔ v ∈ Q := by
  refine ⟨fun h => ?_, hQ g v⟩
  have := hQ g⁻¹ _ h
  rwa [mulVec_mulVec, ← hLm, inv_mul_cancel, hL1, one_mulVec] at this

omit hLm in
include hc in
theorem aff_c_one : c 1 ∈ P := by
  have h := hc 1 1
  rw [mul_one, hL1, one_mulVec, sub_add_cancel_left] at h
  simpa using neg_mem h

omit hLm in
include hc in
theorem aff_c_inv (w : G) : c w + L w *ᵥ c w⁻¹ ∈ P := by
  have h := hc w w⁻¹
  rw [mul_inv_cancel] at h
  have e : c w + L w *ᵥ c w⁻¹ = c 1 - (c 1 - (c w + L w *ᵥ c w⁻¹)) := by abel
  rw [e]
  exact sub_mem (aff_c_one hL1 hc) h

variable {Q : Submodule K (Fin n → K)} (hQ : ∀ g, ∀ v ∈ Q, L g *ᵥ v ∈ Q) (hPQ : P ≤ Q)
include hc hQ hPQ

/-- `α_{wh}(x) ≡ y` exactly when `β_h(0) = α_h(x) - x ≡ α_{w⁻¹}(y) - x`, modulo `Q`. -/
theorem aff_shift (w h : G) (x y : Fin n → K) :
    L (w * h) *ᵥ x + c (w * h) - y ∈ Q ↔
      L h *ᵥ x + c h - x - (L w⁻¹ *ᵥ y + c w⁻¹ - x) ∈ Q := by
  have e : L (w * h) *ᵥ x + c (w * h) - y =
      L w *ᵥ (L h *ᵥ x + c h - x - (L w⁻¹ *ᵥ y + c w⁻¹ - x)) +
        ((c (w * h) - (c w + L w *ᵥ c h)) + (c w + L w *ᵥ c w⁻¹)) := by
    simp only [mulVec_sub, mulVec_add, mulVec_mulVec, ← hLm, mul_inv_cancel, hL1, one_mulVec]
    abel
  have hR : (c (w * h) - (c w + L w *ᵥ c h)) + (c w + L w *ᵥ c w⁻¹) ∈ Q :=
    hPQ (add_mem (hc w h) (aff_c_inv hL1 hc w))
  rw [e, Submodule.add_mem_iff_left Q hR, aff_mem_iff hL1 hLm hQ w]

/-- The target of the fibre lies in `Q`: if `α_w(x) ≡ y`, then `α_{w⁻¹}(y) - x ∈ Q`. -/
theorem aff_target {w : G} {x y : Fin n → K} (hw : L w *ᵥ x + c w - y ∈ Q) :
    L w⁻¹ *ᵥ y + c w⁻¹ - x ∈ Q := by
  have h := (aff_shift hL1 hLm hc hQ hPQ w 1 x y).1 (by rwa [mul_one])
  rw [hL1, one_mulVec, add_sub_cancel_left] at h
  have h1 : c 1 ∈ Q := hPQ (aff_c_one hL1 hc)
  have := sub_mem h1 h
  rwa [sub_sub_cancel] at this

/-- The stabilizer of `x + Q`: if `α_w(x) ≡ y`, then `α_{wh}(x) ≡ y` exactly when
`α_h(x) ≡ x`, modulo `Q`. -/
theorem aff_stab {w : G} {x y : Fin n → K} (hw : L w *ᵥ x + c w - y ∈ Q) (h : G) :
    L (w * h) *ᵥ x + c (w * h) - y ∈ Q ↔ L h *ᵥ x + c h - x ∈ Q := by
  rw [aff_shift hL1 hLm hc hQ hPQ w h x y]
  exact Submodule.sub_mem_iff_left Q (aff_target hL1 hLm hc hQ hPQ hw)

end Affine

/-! ### Multiplying a coset answer -/

/-- If `T ∩ H = w (T_F ∩ K)` with `K ≤ H` and `w ∈ H`, a complete answer for `T_F` in `K`,
multiplied by `w`, is a complete answer for `T` in `H`. -/
theorem transOutSpec_mulOut' {m : ℕ} {H K : Subgroup (Equiv.Perm (Fin m))} (hKH : K ≤ H)
    {T TF : Set (Equiv.Perm (Fin m))} {w : List ℕ} {w' : Equiv.Perm (Fin m)} (hw : PermRep m w w')
    (hwH : w' ∈ H) (hT : ∀ σ ∈ H, σ ∈ T ↔ w'⁻¹ * σ ∈ K ∧ w'⁻¹ * σ ∈ TF) {out : TransOut}
    (hout : TransOutSpec K TF out) : TransOutSpec H T (mulOut m w out) := by
  rcases out with _ | ⟨u, gs⟩
  · intro σ hσ hσT
    obtain ⟨h1, h2⟩ := (hT σ hσ).1 hσT
    exact hout _ h1 h2
  · obtain ⟨u', hu, huK, huT, gs', hgs, hgsK, hcl⟩ := hout
    refine ⟨w' * u', permRep_permMul hw hu, H.mul_mem hwH (hKH huK), ?_, gs', hgs,
      fun g hg => hKH (hgsK g hg), fun h => ?_⟩
    · rw [hT _ (H.mul_mem hwH (hKH huK)), inv_mul_cancel_left]
      exact ⟨huK, huT⟩
    · rw [hcl h]
      constructor
      · rintro ⟨hK, hT'⟩
        refine ⟨hKH hK, ?_⟩
        rw [hT _ (H.mul_mem (H.mul_mem hwH (hKH huK)) (hKH hK)), mul_assoc, inv_mul_cancel_left]
        exact ⟨K.mul_mem huK hK, hT'⟩
      · rintro ⟨hH, hT'⟩
        rw [hT _ (H.mul_mem (H.mul_mem hwH (hKH huK)) hH), mul_assoc, inv_mul_cancel_left] at hT'
        refine ⟨?_, hT'.2⟩
        have := K.mul_mem (K.inv_mem huK) hT'.1
        rwa [inv_mul_cancel_left] at this

/-! ### The fibre instance -/

/-- The matrices `ρ_i(k)` of an element, in normal form. -/
def fibRep (par : APar) (a : AData) : List FMat :=
  (List.range par.2.1.length).map fun k => normMatP par.1 (par.2.1.getD k 0) (a.1.1.getD k [])

/-- The translation `β_k = L_k x + ĉ_k - x` of an element. -/
def fibC (par : APar) (x : FVec) (a : AData) : FVec :=
  vecAddP par.1 par.2.2.1 (vecAddP par.1 par.2.2.1 (matVecP par.1 par.2.2.1 (lMat par a.1) x) a.2)
    (vecNegP par.1 par.2.2.1 x)

/-- The target `L_{w⁻¹} y + ĉ_{w⁻¹} - x`, from the data `b` of `w⁻¹`. -/
def fibY (par : APar) (x y : FVec) (b : AData) : FVec :=
  vecAddP par.1 par.2.2.1 (vecAddP par.1 par.2.2.1 (matVecP par.1 par.2.2.1 (lMat par b.1) y) b.2)
    (vecNegP par.1 par.2.2.1 x)

/-- The generators of the fibre: the succinct subset of `gs`. -/
def fibGens (succ : PermGrp → List ℕ) (m : ℕ) (gs : List (List ℕ)) : List (List ℕ) :=
  (succ ⟨m, gs⟩).map fun i => gs.getD i []

/-- **The fibre instance** of `transport:fiber` on `U = N_U/P`. -/
def fibInst (succ : PermGrp → List ℕ) (memb : PermGrp × List ℕ → Option SLP)
    (z : QTMTInst × List FVec × (List ℕ × List (List ℕ))) : QTMTInst :=
  { z.1 with
    gens := fibGens succ z.1.m z.2.2.2
    reps := (fibGens succ z.1.m z.2.2.2).map fun l => fibRep (aparOf z.1) (adataOf memb z.1 l)
    N := z.2.1
    c := (fibGens succ z.1.m z.2.2.2).map fun l => fibC (aparOf z.1) z.1.x (adataOf memb z.1 l)
    x := normVecP z.1.field.p z.1.x.length []
    y := fibY (aparOf z.1) z.1.x z.1.y (adInv (aparOf z.1) (adataOf memb z.1 z.2.2.1)) }

/-- The succinct generating set algorithm is correct (`GroupIso.Cited.sims71_succinctGens`). -/
def SuccOK (succ : PermGrp → List ℕ) : Prop := ∀ G : PermGrp, G.Valid → G.SuccinctSpec (succ G)

/-! ### Generalities -/

theorem genGroup_eq_closure_of_forall₂ {m : ℕ} {ls : List (List ℕ)}
    {gs' : List (Equiv.Perm (Fin m))} (h : List.Forall₂ (PermRep m) ls gs') :
    genGroup m ls = Subgroup.closure {g | g ∈ gs'} := by
  rw [genGroup]
  congr 1
  ext σ
  constructor
  · rintro ⟨l, hl, hσ⟩
    obtain ⟨g, hg, hR⟩ := Alg.forall₂_exists_left h hl
    rw [hσ.unique hR]
    exact hg
  · intro hσ
    obtain ⟨l, hl, hR⟩ := Alg.exists_mem_of_forall₂ h hσ
    exact ⟨l, hl, hR⟩

theorem card_log_le (m : ℕ) (K : Subgroup (Equiv.Perm (Fin m))) :
    Nat.log 2 (Nat.card K) ≤ m * m := by
  have hK : Nat.card K ≤ Nat.factorial m := by
    have := Subgroup.card_le_card_group K
    simpa [Nat.card_perm, Fintype.card_perm] using this
  calc Nat.log 2 (Nat.card K) ≤ Nat.log 2 (2 ^ (m * m)) := Nat.log_mono_right (by
        calc Nat.card K ≤ Nat.factorial m := hK
          _ ≤ m ^ m := Nat.factorial_le_pow m
          _ ≤ (2 ^ m) ^ m := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le m
          _ = 2 ^ (m * m) := by rw [← pow_mul])
    _ = m * m := Nat.log_pow (by norm_num) _

/-! ### Correctness -/

section Spec

variable {succ : PermGrp → List ℕ} (hsucc : SuccOK succ) {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : MembOK memb) {k : ℕ} {I : QTMTInst} (hI : I.ValidFp k) {NU : List FVec}
  (hNU : FibPre I NU) {w : List ℕ} {gs : List (List ℕ)}
  (hq : (quotInst I NU).SpecFp (some (w, gs)))

include hNU in
theorem cocycleOK_quot {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    {ch : I.H → Fin I.D → ZMod I.field.p} (hch : I.CocycleOK (decFp I.field.p) ρ ch) :
    (quotInst I NU).CocycleOK (decFp I.field.p) ρ ch :=
  ⟨hch.1, fun g h => hNU.P_le (hch.2.1 g h), fun j hj σ hσ => hNU.P_le (hch.2.2 j hj σ hσ)⟩

include hNU hq in
/-- The facts given by the comparison modulo `N_U`: `w` lists `w' ∈ H`, `gs` lists elements of
`H`, and `⟨gs⟩ = {h ∈ H : w' h ∈ Trans_H(x + N_U, y + N_U)} = Stab_H(x + N_U)`. -/
theorem quot_facts {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) {ch : I.H → Fin I.D → ZMod I.field.p}
    (hch : I.CocycleOK (decFp I.field.p) ρ ch) :
    PermRep I.m w (decPerm I.m w) ∧ decPerm I.m w ∈ I.H ∧ PermsOK I.m gs ∧
      genGroup I.m gs ≤ I.H ∧ decPerm I.m w ∈ (quotInst I NU).Trans (decFp I.field.p) ρ ch ∧
      ∀ h, h ∈ genGroup I.m gs ↔
        h ∈ I.H ∧ decPerm I.m w * h ∈ (quotInst I NU).Trans (decFp I.field.p) ρ ch := by
  obtain ⟨w', hw', hwH, hwT, gs', hgs, hgsH, hcl⟩ := hq ρ hρ ch (cocycleOK_quot hNU hch)
  replace hw' : PermRep I.m w w' := hw'
  replace hgs : List.Forall₂ (PermRep I.m) gs gs' := hgs
  replace hgsH : ∀ g ∈ gs', g ∈ I.H := hgsH
  replace hwH : w' ∈ I.H := hwH
  replace hcl : ∀ h, h ∈ Subgroup.closure {g | g ∈ gs'} ↔
      h ∈ I.H ∧ w' * h ∈ (quotInst I NU).Trans (decFp I.field.p) ρ ch := hcl
  rw [decPerm_eq hw']
  have hK := genGroup_eq_closure_of_forall₂ hgs
  refine ⟨hw', hwH, fun l hl => ?_, ?_, hwT, fun h => ?_⟩
  · obtain ⟨g, -, hR⟩ := Alg.forall₂_exists_left hgs hl
    exact ⟨g, hR⟩
  · rw [hK, Subgroup.closure_le]
    exact fun g hg => hgsH g hg
  · rw [hK]
    exact hcl h

include hI hNU hq in
theorem quot_facts₀ :
    PermRep I.m w (decPerm I.m w) ∧ decPerm I.m w ∈ I.H ∧ PermsOK I.m gs ∧
      genGroup I.m gs ≤ I.H := by
  obtain ⟨ρ, hρ⟩ := hI.2.2.rep
  obtain ⟨ch, hch⟩ := hI.2.2.cocycle ρ hρ
  obtain ⟨h1, h2, h3, h4, -⟩ := quot_facts hNU hq hρ hch
  exact ⟨h1, h2, h3, h4⟩

include hsucc in
/-- The listed generators of the fibre are elements of `⟨gs⟩`, and generate it. -/
theorem fibGens_facts (hP : PermsOK I.m gs) :
    (∀ l ∈ fibGens succ I.m gs, l ∈ gs) ∧ genGroup I.m (fibGens succ I.m gs) = genGroup I.m gs ∧
      (fibGens succ I.m gs).length ≤ I.m * I.m := by
  have hS := hsucc ⟨I.m, gs⟩ hP
  obtain ⟨hidx, hlen, hcl⟩ := hS
  have hmem : ∀ l ∈ fibGens succ I.m gs, l ∈ gs := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    rw [List.getD_eq_getElem _ _ (hidx i hi)]
    exact List.getElem_mem _
  refine ⟨hmem, ?_, ?_⟩
  · have e : {σ : Equiv.Perm (Fin I.m) | ∃ l ∈ fibGens succ I.m gs, PermRep I.m l σ} =
        {g | ∃ i ∈ succ ⟨I.m, gs⟩, decPerm I.m (gs.getD i []) = g} := by
      ext σ
      constructor
      · rintro ⟨l, hl, hσ⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
        exact ⟨i, hi, decPerm_eq hσ⟩
      · rintro ⟨i, hi, rfl⟩
        have hl : gs.getD i [] ∈ fibGens succ I.m gs := List.mem_map.2 ⟨i, hi, rfl⟩
        obtain ⟨τ, hτ⟩ := hP _ (hmem _ hl)
        exact ⟨_, hl, (decPerm_eq hτ).symm ▸ hτ⟩
    rw [genGroup, e]
    exact hcl
  · rw [fibGens, List.length_map]
    exact hlen.trans (card_log_le I.m _)

end Spec

/-! ### The fibre instance -/

section Fib

theorem wellFormed_normMatP {p : ℕ} [Fact p.Prime] (d : ℕ) (A : FMat) :
    WellFormedMat p 1 d d (normMatP p d A) := by
  refine ⟨by simp [normMatP], fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩

variable {k : ℕ} {I : QTMTInst} (hI : I.ValidFp k)

/-- The translations of the fibre: `β_h = L_h x + ĉ_h - x`. -/
noncomputable def chF (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (ch : I.H → Fin I.D → ZMod I.field.p) {K : Subgroup (Equiv.Perm (Fin I.m))} (hsub : K ≤ I.H)
    (h : K) : Fin I.D → ZMod I.field.p :=
  I.L ρ (Subgroup.inclusion hsub h) *ᵥ decVec (decFp I.field.p) I.D I.x +
    ch (Subgroup.inclusion hsub h) - decVec (decFp I.field.p) I.D I.x

include hI in
theorem decVec_fibC {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    {a : AData} {g : I.H} (ha : FacOK I.field.p I.dims a.1.1 a.1.2 fun k => ρ k g) :
    decVec (decFp I.field.p) I.D (fibC (aparOf I) I.x a) =
      I.L ρ g *ᵥ decVec (decFp I.field.p) I.D I.x + decVec (decFp I.field.p) I.D a.2 -
        decVec (decFp I.field.p) I.D I.x := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  have hL := decMat_lMat hI ha
  have hD := aparOf_D hI
  simp only [fibC, aparOf] at hL ⊢
  rw [hD] at hL ⊢
  rw [decVec_vecAddP, decVec_vecAddP, decVec_matVecP, hL, decVec_vecNegP, sub_eq_add_neg]

include hI in
theorem decVec_fibY {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    {b : AData} {g : I.H} (hb : FacOK I.field.p I.dims b.1.1 b.1.2 fun k => ρ k g) :
    decVec (decFp I.field.p) I.D (fibY (aparOf I) I.x I.y b) =
      I.L ρ g *ᵥ decVec (decFp I.field.p) I.D I.y + decVec (decFp I.field.p) I.D b.2 -
        decVec (decFp I.field.p) I.D I.x := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  have hL := decMat_lMat hI hb
  have hD := aparOf_D hI
  simp only [fibY, aparOf] at hL ⊢
  rw [hD] at hL ⊢
  rw [decVec_vecAddP, decVec_vecAddP, decVec_matVecP, hL, decVec_vecNegP, sub_eq_add_neg]

include hI in
theorem decVec_fibX : decVec (decFp I.field.p) I.D (normVecP I.field.p I.x.length []) = 0 := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  rw [aparOf_D hI, decVec_normVecP, decVec_nil]

variable {succ : PermGrp → List ℕ} (hsucc : SuccOK succ) {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : MembOK memb) {NU : List FVec} (hNU : FibPre I NU) {w : List ℕ}
  {gs : List (List ℕ)} (hq : (quotInst I NU).SpecFp (some (w, gs)))
  (hsub : genGroup I.m (fibGens succ I.m gs) ≤ I.H)

include hsucc hmemb hI hNU hq in
/-- **The listed matrices of the fibre** are those of the representations of `I` on its
generators. -/
theorem fib_repOK {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) : ∀ i < I.dims.length,
    HomOnGens (fibGens succ I.m gs) (((fibGens succ I.m gs).map fun l =>
        fibRep (aparOf I) (adataOf memb I l)).map fun r =>
          decMat (decFp I.field.p) (I.d i) (I.d i) (r.getD i []))
      ((ρ i).comp (Subgroup.inclusion hsub)) := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  obtain ⟨-, -, hP, hKH⟩ := quot_facts₀ hI hNU hq
  obtain ⟨hFmem, -, -⟩ := fibGens_facts hsucc hP
  obtain ⟨ch, hch⟩ := hI.2.2.cocycle ρ hρ
  intro i hi j hj σ hσ
  have hσH : σ ∈ I.H := hKH (mem_genGroup_of_permRep (hFmem _ (List.getElem_mem hj)) hσ)
  have hA := adataOf_rel hI hρ hch hmemb hσ hσH
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_map]
  have e : (fibRep (aparOf I) (adataOf memb I (fibGens succ I.m gs)[j])).getD i [] =
      normMatP I.field.p (I.dims.getD i 0) ((adataOf memb I (fibGens succ I.m gs)[j]).1.1.getD i []) := by
    simp only [fibRep, aparOf]
    exact getD_map_range _ _ hi
  rw [e]
  refine Eq.trans ?_ (decMat_normMatP (I.dims.getD i 0) _).symm
  exact ((hA.1 i).1).symm

include hsucc hmemb hI hNU hq in
/-- Every representation of the fibre with the listed matrices is the restriction. -/
theorem fib_rep_unique {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ)
    (ρF : (i : ℕ) → genGroup I.m (fibGens succ I.m gs) →* Matrix (Fin (I.d i)) (Fin (I.d i))
      (ZMod I.field.p))
    (hF : ∀ i < I.dims.length, HomOnGens (fibGens succ I.m gs) (((fibGens succ I.m gs).map fun l =>
        fibRep (aparOf I) (adataOf memb I l)).map fun r =>
          decMat (decFp I.field.p) (I.d i) (I.d i) (r.getD i [])) (ρF i)) :
    ρF = fun i => (ρ i).comp (Subgroup.inclusion hsub) := by
  funext i
  by_cases hi : i < I.dims.length
  · exact homOnGens_unique' (hF i hi) (fib_repOK hI hsucc hmemb hNU hq hsub hρ i hi)
  · exact MonoidHom.ext fun g => matrix_subsingleton'
      (List.getD_eq_default _ _ (Nat.le_of_not_lt hi)) _ _

include hsucc hmemb hI hNU hq in
/-- **The translations of the fibre** form a cocycle modulo `P`, with values in `N_U`, and are
represented by the listed translations. -/
theorem fib_cocycle {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) {ch : I.H → Fin I.D → ZMod I.field.p}
    (hch : I.CocycleOK (decFp I.field.p) ρ ch) :
    (fibInst succ memb (I, NU, (w, gs))).CocycleOK (decFp I.field.p)
      (fun i => (ρ i).comp (Subgroup.inclusion hsub)) (chF ρ ch hsub) := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  obtain ⟨-, -, hP, hKH, hwT, hcl⟩ := quot_facts hNU hq hρ hch
  obtain ⟨hFmem, hFK, -⟩ := fibGens_facts hsucc hP
  have hQ : ∀ g, ∀ v ∈ NUsp I NU, I.L ρ g *ᵥ v ∈ NUsp I NU :=
    fun g v hv => hNU.invariant ρ hρ g ⟨v, hv, rfl⟩
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · show chF ρ ch hsub h ∈ NUsp I NU
    have hhK : h.1 ∈ genGroup I.m gs := hFK ▸ h.2
    obtain ⟨-, ⟨h', hh'mem⟩, hh', hT'⟩ := (hcl h.1).1 hhK
    obtain ⟨⟨w0, hw0mem⟩, hw0, hwT0⟩ := hwT
    have hwT1 : I.L ρ ⟨w0, hw0mem⟩ *ᵥ decVec (decFp I.field.p) I.D I.x + ch ⟨w0, hw0mem⟩ -
        decVec (decFp I.field.p) I.D I.y ∈ NUsp I NU := hwT0
    have hT1 : I.L ρ ⟨h', hh'mem⟩ *ᵥ decVec (decFp I.field.p) I.D I.x + ch ⟨h', hh'mem⟩ -
        decVec (decFp I.field.p) I.D I.y ∈ NUsp I NU := hT'
    have e : (⟨h', hh'mem⟩ : I.H) = ⟨w0, hw0mem⟩ * Subgroup.inclusion hsub h :=
      Subtype.ext (by simp only at hh' hw0 ⊢; rw [hh', ← hw0]; rfl)
    rw [e] at hT1
    exact (aff_stab (L_one hI) (L_mul hI) hch.2.1 hQ hNU.P_le hwT1 _).1 hT1
  · show chF ρ ch hsub (g * h) - (chF ρ ch hsub g +
      I.L ρ (Subgroup.inclusion hsub g) *ᵥ chF ρ ch hsub h) ∈ I.Psp (decFp I.field.p)
    have e1 : Subgroup.inclusion hsub (g * h) =
        Subgroup.inclusion hsub g * Subgroup.inclusion hsub h := rfl
    simp only [chF]
    rw [e1, L_mul hI]
    have e : ∀ (A B : Matrix (Fin I.D) (Fin I.D) (ZMod I.field.p)) (X u v uv : Fin I.D → ZMod I.field.p),
        (A * B) *ᵥ X + uv - X - (A *ᵥ X + u - X + A *ᵥ (B *ᵥ X + v - X)) = uv - (u + A *ᵥ v) := by
      intro A B X u v uv
      simp only [mulVec_add, mulVec_sub, mulVec_mulVec]
      abel
    rw [e]
    exact hch.2.1 _ _
  · have hj' : j < (fibGens succ I.m gs).length := hj
    have hσ' : PermRep I.m ((fibGens succ I.m gs)[j]'hj') σ := hσ
    have hl := hFmem _ (List.getElem_mem hj')
    have hσH : σ ∈ I.H := hKH (mem_genGroup_of_permRep hl hσ')
    have hA := adataOf_rel hI hρ hch hmemb hσ' hσH
    have hc : ((fibGens succ I.m gs).map fun l => fibC (aparOf I) I.x (adataOf memb I l)).getD j [] =
        fibC (aparOf I) I.x (adataOf memb I ((fibGens succ I.m gs)[j]'hj')) := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hj'), List.getElem_map]
    show chF ρ ch hsub ⟨σ, _⟩ - decVec (decFp I.field.p) I.D
      (((fibGens succ I.m gs).map fun l => fibC (aparOf I) I.x (adataOf memb I l)).getD j []) ∈
        I.Psp (decFp I.field.p)
    rw [hc, decVec_fibC hI hA.1]
    have e : chF ρ ch hsub ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj') hσ'⟩ -
        (I.L ρ ⟨σ, hσH⟩ *ᵥ decVec (decFp I.field.p) I.D I.x +
          decVec (decFp I.field.p) I.D (adataOf memb I ((fibGens succ I.m gs)[j]'hj')).2 -
          decVec (decFp I.field.p) I.D I.x) =
        -(decVec (decFp I.field.p) I.D (adataOf memb I ((fibGens succ I.m gs)[j]'hj')).2 -
          ch ⟨σ, hσH⟩) := by
      simp only [chF]
      rw [show Subgroup.inclusion hsub ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj') hσ'⟩ =
        (⟨σ, hσH⟩ : I.H) from rfl]
      abel
    rw [e]
    exact neg_mem hA.2

include hsucc hmemb hI hNU hq in
/-- **The transporter and the fibre** (`transport:fiber`): `σ ∈ H` transports `x + P` to `y + P`
exactly when `w'⁻¹ σ` lies in the fibre group and transports `0` to `y_U` there. -/
theorem fib_trans_iff {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) {ch : I.H → Fin I.D → ZMod I.field.p}
    (hch : I.CocycleOK (decFp I.field.p) ρ ch) (σ : Equiv.Perm (Fin I.m)) (hσ : σ ∈ I.H) :
    σ ∈ I.Trans (decFp I.field.p) ρ ch ↔
      (decPerm I.m w)⁻¹ * σ ∈ genGroup I.m (fibGens succ I.m gs) ∧
        (decPerm I.m w)⁻¹ * σ ∈ (fibInst succ memb (I, NU, (w, gs))).Trans (decFp I.field.p)
          (fun i => (ρ i).comp (Subgroup.inclusion hsub)) (chF ρ ch hsub) := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  obtain ⟨hwrep, hwH, hP, hKH, -, hcl⟩ := quot_facts hNU hq hρ hch
  obtain ⟨-, hFK, -⟩ := fibGens_facts hsucc hP
  set wP := decPerm I.m w
  let wH : I.H := ⟨wP, hwH⟩
  let h0 : I.H := ⟨wP⁻¹ * σ, I.H.mul_mem (I.H.inv_mem hwH) hσ⟩
  have hσ0 : (wH * h0).1 = σ := by simp [wH, h0]
  set X := decVec (decFp I.field.p) I.D I.x
  set Y := decVec (decFp I.field.p) I.D I.y
  have hQ : ∀ g, ∀ v ∈ I.Psp (decFp I.field.p), I.L ρ g *ᵥ v ∈ I.Psp (decFp I.field.p) :=
    fun g v hv => Psp_mulVec_mem hI hρ g hv
  -- the transporter of `I` at `σ = w' h₀`
  have key : σ ∈ I.Trans (decFp I.field.p) ρ ch ↔
      I.L ρ (wH * h0) *ᵥ X + ch (wH * h0) - Y ∈ I.Psp (decFp I.field.p) := by
    constructor
    · rintro ⟨h', hh', hm⟩
      have : h' = wH * h0 := Subtype.ext (hh'.trans hσ0.symm)
      rwa [this] at hm
    · intro hm
      exact ⟨wH * h0, hσ0, hm⟩
  rw [key, aff_shift (L_one hI) (L_mul hI) hch.2.1 hQ le_rfl wH h0 X Y]
  -- the target of the fibre
  have hb := aRel_inv hI hρ hch (adataOf_rel hI hρ hch hmemb hwrep hwH)
  have hy : decVec (decFp I.field.p) I.D
      (fibY (aparOf I) I.x I.y (adInv (aparOf I) (adataOf memb I w))) -
        (I.L ρ wH⁻¹ *ᵥ Y + ch wH⁻¹ - X) ∈ I.Psp (decFp I.field.p) := by
    rw [decVec_fibY hI hb.1]
    have e : I.L ρ (⟨wP, hwH⟩ : I.H)⁻¹ *ᵥ Y +
        decVec (decFp I.field.p) I.D (adInv (aparOf I) (adataOf memb I w)).2 - X -
          (I.L ρ wH⁻¹ *ᵥ Y + ch wH⁻¹ - X) =
        decVec (decFp I.field.p) I.D (adInv (aparOf I) (adataOf memb I w)).2 - ch wH⁻¹ := by
      abel
    rw [e]
    exact hb.2
  have hx := decVec_fibX hI
  -- the transporter of the fibre at `h₀`
  have hF : ∀ hF : genGroup I.m (fibGens succ I.m gs), Subgroup.inclusion hsub hF = h0 →
      (hF.1 ∈ (fibInst succ memb (I, NU, (w, gs))).Trans (decFp I.field.p)
          (fun i => (ρ i).comp (Subgroup.inclusion hsub)) (chF ρ ch hsub) ↔
        I.L ρ h0 *ᵥ X + ch h0 - X - (I.L ρ wH⁻¹ *ᵥ Y + ch wH⁻¹ - X) ∈
          I.Psp (decFp I.field.p)) := by
    intro hF hFe
    have hm : ∀ hF' : genGroup I.m (fibGens succ I.m gs), hF'.1 = hF.1 →
        (I.L ρ (Subgroup.inclusion hsub hF') *ᵥ
          decVec (decFp I.field.p) I.D (normVecP I.field.p I.x.length []) + chF ρ ch hsub hF' -
          decVec (decFp I.field.p) I.D
            (fibY (aparOf I) I.x I.y (adInv (aparOf I) (adataOf memb I w))) ∈
            I.Psp (decFp I.field.p) ↔
          I.L ρ h0 *ᵥ X + ch h0 - X - (I.L ρ wH⁻¹ *ᵥ Y + ch wH⁻¹ - X) ∈
            I.Psp (decFp I.field.p)) := by
      intro hF' hF'e
      have e1 : hF' = hF := Subtype.ext hF'e
      subst e1
      rw [hx, mulVec_zero, zero_add]
      have e2 : chF ρ ch hsub hF' = I.L ρ h0 *ᵥ X + ch h0 - X := by
        simp only [chF, hFe]
        rfl
      rw [e2]
      have e3 : I.L ρ h0 *ᵥ X + ch h0 - X - decVec (decFp I.field.p) I.D
            (fibY (aparOf I) I.x I.y (adInv (aparOf I) (adataOf memb I w))) =
          (I.L ρ h0 *ᵥ X + ch h0 - X - (I.L ρ wH⁻¹ *ᵥ Y + ch wH⁻¹ - X)) -
            (decVec (decFp I.field.p) I.D
              (fibY (aparOf I) I.x I.y (adInv (aparOf I) (adataOf memb I w))) -
              (I.L ρ wH⁻¹ *ᵥ Y + ch wH⁻¹ - X)) := by abel
      rw [e3]
      exact Submodule.sub_mem_iff_left _ hy
    constructor
    · rintro ⟨hF', hF'e, hmem⟩
      exact (hm hF' hF'e).1 hmem
    · intro hmem
      exact ⟨hF, rfl, (hm hF rfl).2 hmem⟩
  constructor
  · intro hR
    -- `σ ∈ Trans` modulo `P`, hence modulo `N_U`
    have hσT : wP * (wP⁻¹ * σ) ∈ (quotInst I NU).Trans (decFp I.field.p) ρ ch := by
      rw [mul_inv_cancel_left]
      refine ⟨wH * h0, hσ0, hNU.P_le ?_⟩
      change I.L ρ (wH * h0) *ᵥ X + ch (wH * h0) - Y ∈ I.Psp (decFp I.field.p)
      rw [aff_shift (L_one hI) (L_mul hI) hch.2.1 hQ le_rfl wH h0 X Y]
      exact hR
    have hK : wP⁻¹ * σ ∈ genGroup I.m gs := (hcl _).2 ⟨h0.2, hσT⟩
    have hKF : wP⁻¹ * σ ∈ genGroup I.m (fibGens succ I.m gs) := hFK ▸ hK
    refine ⟨hKF, (hF ⟨_, hKF⟩ rfl).2 hR⟩
  · rintro ⟨hKF, hT⟩
    exact (hF ⟨_, hKF⟩ rfl).1 hT

include hsucc hmemb hI hNU hq hsub in
/-- **The fibre instance is valid.** -/
theorem fib_valid : (fibInst succ memb (I, NU, (w, gs))).ValidFp k := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  obtain ⟨ρ₀, hρ₀⟩ := hI.2.2.rep
  obtain ⟨ch₀, hch₀⟩ := hI.2.2.cocycle ρ₀ hρ₀
  obtain ⟨hwrep, hwH, hP, hKH, hwT, -⟩ := quot_facts hNU hq hρ₀ hch₀
  obtain ⟨hFmem, -, -⟩ := fibGens_facts hsucc hP
  have hdeg : I.field.deg = 1 := by rw [hI.2.1]; rfl
  have hD := aparOf_D hI
  have huniq : ∀ ρF, (fibInst succ memb (I, NU, (w, gs))).RepOK (decFp I.field.p) ρF →
      ρF = fun i => (ρ₀ i).comp (Subgroup.inclusion hsub) :=
    fun ρF h => fib_rep_unique hI hsucc hmemb hNU hq hsub hρ₀ ρF h
  -- the target lies in `N_U`
  have hy : decVec (decFp I.field.p) I.D
      (fibY (aparOf I) I.x I.y (adInv (aparOf I) (adataOf memb I w))) ∈ NUsp I NU := by
    have hb := aRel_inv hI hρ₀ hch₀ (adataOf_rel hI hρ₀ hch₀ hmemb hwrep hwH)
    rw [decVec_fibY hI hb.1]
    obtain ⟨⟨w0, hw0mem⟩, hw0, hwT0⟩ := hwT
    have hw0' : (⟨w0, hw0mem⟩ : I.H) = ⟨decPerm I.m w, hwH⟩ := Subtype.ext hw0
    have hwT1 : I.L ρ₀ ⟨decPerm I.m w, hwH⟩ *ᵥ decVec (decFp I.field.p) I.D I.x +
        ch₀ ⟨decPerm I.m w, hwH⟩ - decVec (decFp I.field.p) I.D I.y ∈ NUsp I NU := by
      rw [← hw0']; exact hwT0
    have hT := aff_target (L_one hI) (L_mul hI) hch₀.2.1
      (fun g v hv => hNU.invariant ρ₀ hρ₀ g ⟨v, hv, rfl⟩) hNU.P_le hwT1
    have e : I.L ρ₀ (⟨decPerm I.m w, hwH⟩ : I.H)⁻¹ *ᵥ decVec (decFp I.field.p) I.D I.y +
        decVec (decFp I.field.p) I.D (adInv (aparOf I) (adataOf memb I w)).2 -
          decVec (decFp I.field.p) I.D I.x =
        (I.L ρ₀ (⟨decPerm I.m w, hwH⟩ : I.H)⁻¹ *ᵥ decVec (decFp I.field.p) I.D I.y +
          ch₀ (⟨decPerm I.m w, hwH⟩ : I.H)⁻¹ - decVec (decFp I.field.p) I.D I.x) +
        (decVec (decFp I.field.p) I.D (adInv (aparOf I) (adataOf memb I w)).2 -
          ch₀ (⟨decPerm I.m w, hwH⟩ : I.H)⁻¹) := by abel
    rw [e]
    exact add_mem hT (hNU.P_le hb.2)
  refine ⟨hI.1, hI.2.1, ?_⟩
  refine
    { perms := fun l hl => hP l (hFmem l hl)
      reps_len := by simp [fibInst]
      reps_wf := ?_
      rep := ⟨fun i => (ρ₀ i).comp (Subgroup.inclusion hsub),
        fib_repOK hI hsucc hmemb hNU hq hsub hρ₀⟩
      factors := hI.2.2.factors
      degree := hI.2.2.degree
      vecs_wf := ?_
      P_le_N := hNU.P_le
      invariant := ?_
      cocycle := ?_
      x_mem := ?_
      y_mem := hy
      budget := hI.2.2.budget }
  · intro r hr
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp only [fibRep, aparOf, List.length_map, List.length_range]; rfl, fun i hi => ?_⟩
    have e : (fibRep (aparOf I) (adataOf memb I l)).getD i [] =
        normMatP I.field.p (I.dims.getD i 0) ((adataOf memb I l).1.1.getD i []) := by
      simp only [fibRep, aparOf]
      exact getD_map_range _ _ hi
    show WellFormedMat I.field.p I.field.deg (I.d i) (I.d i) _
    rw [e, hdeg]
    exact wellFormed_normMatP _ _
  · intro v hv
    show WellFormedVec I.field.p I.field.deg I.D v
    simp only [fibInst, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with ((hv | hv) | hv) | hv | hv
    · exact hI.2.2.vecs_wf v (by simp [hv])
    · rw [hdeg]; exact hNU.wf v hv
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hv
      rw [hdeg, ← hD]
      exact wellFormed_vecAddP _ _ _
    · rw [hv, hdeg, ← hD]
      exact wellFormed_normVecP _ _
    · rw [hv, hdeg, ← hD]
      exact wellFormed_vecAddP _ _ _
  · intro ρF hρF h
    rw [huniq ρF hρF]
    exact ⟨hNU.invariant ρ₀ hρ₀ (Subgroup.inclusion hsub h),
      (hI.2.2.invariant ρ₀ hρ₀ (Subgroup.inclusion hsub h)).2⟩
  · intro ρF hρF
    rw [huniq ρF hρF]
    exact ⟨chF ρ₀ ch₀ hsub, fib_cocycle hI hsucc hmemb hNU hq hsub hρ₀ hch₀⟩
  · show decVec (decFp I.field.p) I.D (normVecP I.field.p I.x.length []) ∈ NUsp I NU
    rw [decVec_fibX hI]
    exact zero_mem _

end Fib

/-- **Correctness of the fibre** (`transport:fiber`, used at `thm:deg3`). -/
theorem fib_spec {succ : PermGrp → List ℕ} (hsucc : SuccOK succ)
    {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) (k : ℕ) (I : QTMTInst)
    (NU : List FVec) (w : List ℕ) (gs : List (List ℕ)) (hI : I.ValidFp k) (hNU : FibPre I NU)
    (hq : (quotInst I NU).SpecFp (some (w, gs))) :
    FibreOK k I (fibInst succ memb (I, NU, (w, gs))) w ∧
      Module.finrank (ZMod (fibInst succ memb (I, NU, (w, gs))).field.p)
          ((fibInst succ memb (I, NU, (w, gs))).Nsp
            (decFp (fibInst succ memb (I, NU, (w, gs))).field.p)) =
        Module.finrank (ZMod I.field.p) (NUsp I NU) := by
  obtain ⟨-, -, hP, hKH⟩ := quot_facts₀ hI hNU hq
  obtain ⟨-, hFK, hFlen⟩ := fibGens_facts hsucc hP
  have hsub : genGroup I.m (fibGens succ I.m gs) ≤ I.H := hFK ▸ hKH
  refine ⟨{ valid := fib_valid hI hsucc hmemb hNU hq hsub
            field := rfl
            m := rfl
            dims := rfl
            shape := rfl
            P := rfl
            budget := rfl
            gens_len := hFlen
            N_len := hNU.len
            sub := hsub
            reps := fun ρ hρ => fib_repOK hI hsucc hmemb hNU hq hsub hρ
            c_len := by simp [fibInst]
            spec := ?_ }, rfl⟩
  intro out hout ρ hρ ch hch
  obtain ⟨hwrep, hwH, -, -, -, -⟩ := quot_facts hNU hq hρ hch
  have h1 := hout (fun i => (ρ i).comp (Subgroup.inclusion hsub))
    (fib_repOK hI hsucc hmemb hNU hq hsub hρ) (chF ρ ch hsub)
    (fib_cocycle hI hsucc hmemb hNU hq hsub hρ hch)
  exact transOutSpec_mulOut' hsub hwrep hwH
    (fun σ hσ => fib_trans_iff hI hsucc hmemb hNU hq hsub hρ hch σ hσ) h1

end GroupIso.ThreeTensor.Alg2

/-! ### Polynomial time -/

namespace GroupIso.ThreeTensor.Alg2

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.ThreeTensor.Alg (FibreOK FibPre quotInst NUsp)

/-- The encoding of the input of the fibre construction. -/
noncomputable abbrev encFibIn : QTMTInst × List FVec × (List ℕ × List (List ℕ)) ↪ List Bool :=
  encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs))

/-- The fibre instance in tuple form. -/
def fibT (succ : PermGrp → List ℕ) (memb : PermGrp × List ℕ → Option SLP)
    (z : QTMTInst × List FVec × (List ℕ × List (List ℕ))) : QTMTInst.Tuple :=
  ((QTMTInst.equivTuple z.1).1, (QTMTInst.equivTuple z.1).2.1, fibGens succ z.1.m z.2.2.2,
    (QTMTInst.equivTuple z.1).2.2.2.1,
    (fibGens succ z.1.m z.2.2.2).map (fun l => fibRep (aparOf z.1) (adataOf memb z.1 l)),
    (QTMTInst.equivTuple z.1).2.2.2.2.2.1, (QTMTInst.equivTuple z.1).2.2.2.2.2.2.1, z.2.1,
    (fibGens succ z.1.m z.2.2.2).map (fun l => fibC (aparOf z.1) z.1.x (adataOf memb z.1 l)),
    normVecP z.1.field.p z.1.x.length [],
    fibY (aparOf z.1) z.1.x z.1.y (adInv (aparOf z.1) (adataOf memb z.1 z.2.2.1)),
    (QTMTInst.equivTuple z.1).2.2.2.2.2.2.2.2.2.2.2)

theorem fibInst_eq (succ : PermGrp → List ℕ) (memb : PermGrp × List ℕ → Option SLP)
    (z : QTMTInst × List FVec × (List ℕ × List (List ℕ))) :
    fibInst succ memb z = QTMTInst.equivTuple.symm (fibT succ memb z) := by
  rw [← Equiv.symm_apply_apply QTMTInst.equivTuple (fibInst succ memb z)]
  rfl

theorem fibRep_polyTime : ComputableInPolyTime (fun x : APar × AData => fibRep x.1 x.2)
    (encPair encAPar encAData) (encList encFMat) := by
  unfold fibRep
  polytime

theorem fibC_polyTime : ComputableInPolyTime (fun x : APar × FVec × AData => fibC x.1 x.2.1 x.2.2)
    (encPair encAPar (encPair encFVec encAData)) encFVec := by
  unfold fibC lMat
  polytime

theorem fibY_polyTime : ComputableInPolyTime
    (fun x : APar × FVec × FVec × AData => fibY x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encAPar (encPair encFVec (encPair encFVec encAData))) encFVec := by
  unfold fibY lMat
  polytime

section Memb

variable {succ : PermGrp → List ℕ} {memb : PermGrp × List ℕ → Option SLP}
  (hsuccPT : ComputableInPolyTime succ PermGrp.enc (encList encUnary))
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))

include hsuccPT in
theorem fibGens_polyTime : ComputableInPolyTime
    (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) => fibGens succ z.1.m z.2.2.2)
    encFibIn encPermLs := by
  have ht := qtup_polyTime.comp (fst QTMTInst.enc (encPair (encList QTMTInst.encFVec)
    (encPair encPermL encPermLs)))
  have hgs : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
      z.2.2.2) encFibIn encPermLs := (snd _ _).comp ((snd _ _).comp (snd _ _))
  have hG : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
      (⟨z.1.m, z.2.2.2⟩ : PermGrp)) encFibIn PermGrp.enc := by
    have h2 : ComputableInPolyTime PermGrp.equivTuple.symm (encPair encUnary encPermLs)
        PermGrp.enc :=
      of_eq fun t => by simp only [PermGrp.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
    have hm : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
        z.1.m) encFibIn encUnary := (fst _ _).comp ((snd _ _).comp ht)
    exact h2.comp (g := fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
      (z.1.m, z.2.2.2)) (hm.prod hgs)
  have hidx := hsuccPT.comp hG
  unfold fibGens
  exact mapWithInput (f := fun (z : QTMTInst × List FVec × (List ℕ × List (List ℕ))) (i : ℕ) =>
    z.2.2.2.getD i []) hidx (listGetDWithInput (hgs.comp (fst _ _)) (snd _ _) [])

include hsuccPT hmembPT in
/-- **The fibre construction is polynomial-time.** -/
theorem fibInst_polyTime : ComputableInPolyTime (fibInst succ memb) encFibIn QTMTInst.enc := by
  let E := encFibIn
  have hI : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) => z.1)
      E QTMTInst.enc := fst _ _
  have ht := qtup_polyTime.comp hI
  have hpar := aparOf_polyTime.comp hI
  have hFg := fibGens_polyTime hsuccPT
  have had := adataOf_polyTime hmembPT
  have hreps : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
      (fibGens succ z.1.m z.2.2.2).map (fun l => fibRep (aparOf z.1) (adataOf memb z.1 l)))
      E (encList (encList encFMat)) :=
    mapWithInput (f := fun (z : QTMTInst × List FVec × (List ℕ × List (List ℕ))) l =>
        fibRep (aparOf z.1) (adataOf memb z.1 l)) hFg
      (fibRep_polyTime.comp (g := fun q : (QTMTInst × List FVec × (List ℕ × List (List ℕ))) ×
          List ℕ => (aparOf q.1.1, adataOf memb q.1.1 q.2))
        ((hpar.comp (fst _ _)).prod (had.comp (g := fun q : (QTMTInst × List FVec ×
          (List ℕ × List (List ℕ))) × List ℕ => (q.1.1, q.2)) ((hI.comp (fst _ _)).prod
            (snd _ _)))))
  have hx : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
      z.1.x) E encFVec := qx_polyTime.comp hI
  have hcs : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
      (fibGens succ z.1.m z.2.2.2).map (fun l => fibC (aparOf z.1) z.1.x (adataOf memb z.1 l)))
      E (encList encFVec) :=
    mapWithInput (f := fun (z : QTMTInst × List FVec × (List ℕ × List (List ℕ))) l =>
        fibC (aparOf z.1) z.1.x (adataOf memb z.1 l)) hFg
      (fibC_polyTime.comp (g := fun q : (QTMTInst × List FVec × (List ℕ × List (List ℕ))) ×
          List ℕ => (aparOf q.1.1, q.1.1.x, adataOf memb q.1.1 q.2))
        ((hpar.comp (fst _ _)).prod ((hx.comp (fst _ _)).prod
          (had.comp (g := fun q : (QTMTInst × List FVec × (List ℕ × List (List ℕ))) × List ℕ =>
            (q.1.1, q.2)) ((hI.comp (fst _ _)).prod (snd _ _))))))
  have hy : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
      fibY (aparOf z.1) z.1.x z.1.y (adInv (aparOf z.1) (adataOf memb z.1 z.2.2.1))) E encFVec := by
    have hyy : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
        z.1.y) E encFVec := qy_polyTime.comp hI
    have hw : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
        adataOf memb z.1 z.2.2.1) E encAData :=
      had.comp (g := fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) => (z.1, z.2.2.1))
        (hI.prod ((fst _ _).comp ((snd _ _).comp (snd _ _))))
    have hb := adInv_polyTime.comp (g := fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
      (aparOf z.1, adataOf memb z.1 z.2.2.1)) (hpar.prod hw)
    exact fibY_polyTime.comp (g := fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
      (aparOf z.1, z.1.x, z.1.y, adInv (aparOf z.1) (adataOf memb z.1 z.2.2.1)))
      (hpar.prod (hx.prod (hyy.prod hb)))
  have hT : ComputableInPolyTime (fibT succ memb) E MTC.Alg.encQTup := by
    unfold fibT
    have hNU : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
        z.2.1) E (encList QTMTInst.encFVec) := (fst _ _).comp (snd _ _)
    have hpx : ComputableInPolyTime (fun z : QTMTInst × List FVec × (List ℕ × List (List ℕ)) =>
        normVecP z.1.field.p z.1.x.length []) E encFVec := by
      have hp := qp_polyTime.comp hI
      polytime
    polytime
  have h := qtupSymm_polyTime.comp hT
  convert h using 1
  funext z
  exact fibInst_eq succ memb z

end Memb

/-- **The remaining affine fibre** (`transport:fiber`, used at `thm:deg3`):
the statement of `GroupIso.ThreeTensor.Alg.qtmt_fibre`, proved by `fibInst` with the succinct
generating sets of `GroupIso.Cited.sims71_succinctGens` and the straight-line programs of
`GroupIso.Cited.sims71_membership`. -/
theorem qtmt_fibre_alg (k : ℕ) :
    ∃ alg : QTMTInst × List FVec × (List ℕ × List (List ℕ)) → QTMTInst,
      ComputableInPolyTime alg
        (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs)))
        QTMTInst.enc ∧
      ∀ (I : QTMTInst) (NU : List FVec) (w : List ℕ) (gs : List (List ℕ)), I.ValidFp k →
        FibPre I NU → (quotInst I NU).SpecFp (some (w, gs)) →
          FibreOK k I (alg (I, NU, (w, gs))) w ∧
            Module.finrank (ZMod (alg (I, NU, (w, gs))).field.p)
                ((alg (I, NU, (w, gs))).Nsp (decFp (alg (I, NU, (w, gs))).field.p)) =
              Module.finrank (ZMod I.field.p) (NUsp I NU) := by
  obtain ⟨succ, hsuccPT, hsucc⟩ := GroupIso.Cited.sims71_succinctGens
  obtain ⟨memb, hmembPT, hmemb⟩ := GroupIso.Cited.sims71_membership
  exact ⟨fibInst succ memb, fibInst_polyTime hsuccPT hmembPT,
    fun I NU w gs hI hNU hq => fib_spec hsucc (fun G σ hG hσ => hmemb G σ hG hσ) k I NU w gs hI
      hNU hq⟩

end GroupIso.ThreeTensor.Alg2
