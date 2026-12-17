import GroupIso.ThreeTensor.Alg3.PairingValid
import GroupIso.ThreeTensor.Alg3.PairingLift
import GroupIso.ThreeTensor.Alg3.PairingPolyTime

/-!
# Transport modulo pairing insertions: the recovery in `H`

`cubic:pairing-transport`: project the answer of `tensor:three-tensor` through `π` (the
original-coordinate blocks) and lift through `θ` (the joint action on the `X_i`), adjoining the
generators of `ker θ`.

* `lift_spec`: the lifting instance `atL` of `prop:affine-transporter-flag` is valid, and its
  answer describes `{h ∈ H : θ(h) = θ(h₀)}` when the blocks of the triple are those of `h₀`
  (`PairingLift.lean`).
* `postL_spec'`: the recovery is the complete transporter in `H`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Matrix GroupIso.GroupIsoSec.CohomAlg2

section Inst

variable {I : PairingInst} [hp : Fact I.p.Prime]
  (rp : (i : ℕ) → I.base.H →* Matrix (Fin (I.base.d i)) (Fin (I.base.d i)) (ZMod I.p))
  (hI : I.Valid) (hrp : I.base.RepOK (decFp I.p) rp)

/-- `θ(h) = θ(h₀)`: `h` and `h₀` act alike on the three argument spaces (through their
contragredients). -/
def SameX (h h₀ : I.base.H) : Prop :=
  Xc I rp 0 h = Xc I rp 0 h₀ ∧ Xc I rp 1 h = Xc I rp 1 h₀ ∧ Xc I rp 2 h = Xc I rp 2 h₀

include hI hrp in
/-- **Lifting through `θ`** (`cubic:pairing-transport`; from
`GroupIso.MTC.prop_affine_transporter_flag`, `lift_spec_aux` in `PairingLift.lean`): if the
leading `d_i × d_i` blocks of the listed triple `γ` decode to the contragredient matrices
`X_i(h₀) = ρ_i(h₀⁻¹)ᵀ` of some `h₀ ∈ H`, then the lifting instance `atL I γ` (`H` acting on
`⊕_i Mat_{d_i}` by left multiplication, from `(γ_iᵀ)` to the identity, with the flag of the
leading columns: each layer has `d_i ≤ Σ dims` coordinates and `p^{Σ dims} ≤ budget`) is a
valid instance of `prop:affine-transporter-flag`, so a correct solver returns the coset
`{h ∈ H : ρ_i(h) = ρ_i(h₀), i = 1, 2, 3}`. -/
theorem lift_spec {atA : MTC.ATInst → TransOut}
    (hat : ∀ x : MTC.ATInst, x.ValidFq → x.SpecFq (atA x)) (γ : MatTriple) (h₀ : I.base.H)
    (hγ₀ : ∀ x y : Fin (I.d 0), decFp I.p ((γ.1.getD x []).getD y []) = Xc I rp 0 h₀ x y)
    (hγ₁ : ∀ x y : Fin (I.d 1), decFp I.p ((γ.2.1.getD x []).getD y []) = Xc I rp 1 h₀ x y)
    (hγ₂ : ∀ x y : Fin (I.d 2), decFp I.p ((γ.2.2.getD x []).getD y []) = Xc I rp 2 h₀ x y) :
    TransOutSpec I.base.H {σ | ∃ h : I.base.H, h.1 = σ ∧ SameX rp h h₀} (atA (atL I γ)) := by
  refine lift_spec_aux rp hI hrp hat γ h₀ fun b hb x y => ?_
  interval_cases b
  · exact hγ₀ x y
  · exact hγ₁ x y
  · exact hγ₂ x y

omit hp in
variable (I) in
/-- The source point `t` in the coordinates `(a, b, c)`. -/
abbrev tX : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) := tArr I.base.dims I.base.x

omit hp in
variable (I) in
/-- The target point `t'` in the coordinates `(a, b, c)`. -/
abbrev tY : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) := tArr I.base.dims I.base.y

/-- The action of `h` on `T` in the coordinates `(a, b, c)`. -/
abbrev XA (h : I.base.H) (t : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2)) :
    Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) :=
  tensorAct (Xc I rp 0 h) (Xc I rp 1 h) (Xc I rp 2 h) t

theorem XA_mul (g h : I.base.H) (t : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2)) :
    XA rp (g * h) t = XA rp g (XA rp h t) := by
  simp only [XA, map_mul, tensorAct_mul]

theorem XA_one (t : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2)) : XA rp 1 t = t := by
  simp only [XA, map_one, tensorAct_one]

theorem XA_sub (h : I.base.H) (u v : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2)) :
    XA rp h (u - v) = XA rp h u - XA rp h v := by
  funext a b c
  simp [XA, tensorAct, mul_sub, Finset.sum_sub_distrib]

theorem XA_add (h : I.base.H) (u v : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2)) :
    XA rp h (u + v) = XA rp h u + XA rp h v := by
  have := XA_sub rp h (u + v) v
  rw [add_sub_cancel_right] at this
  rw [this]; abel

theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) {b : β} (hb : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction h with
  | nil => exact absurd hb (List.not_mem_nil)
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hR⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : List.Forall₂ R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => exact absurd ha (List.not_mem_nil)
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hR⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

include hI hrp in
theorem XA_mem_iff (h : I.base.H) (u : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2)) :
    XA rp h u ∈ NA (p := I.p) I.base.dims I.base.P ↔ u ∈ NA (p := I.p) I.base.dims I.base.P := by
  constructor
  · intro hu
    have := NA_inv hI rp hrp h⁻¹ _ hu
    rwa [← XA, ← XA_mul, inv_mul_cancel, XA_one] at this
  · exact NA_inv hI rp hrp h u

include hI hrp in
/-- Membership in the transporter in the coordinates `(a, b, c)`: `h·t - t' ∈ N`. -/
theorem memT {ch : I.base.H → Fin I.base.D → ZMod I.p}
    (hch : I.base.CocycleOK (decFp I.p) rp ch) (h : I.base.H) :
    h.1 ∈ I.base.Trans (decFp I.p) rp ch ↔
      XA rp h (tX I) - tY I ∈
        NA (p := I.p) I.base.dims I.base.P := by
  have e : ∀ h' : I.base.H, h'.1 = h.1 → h' = h := fun h' e => Subtype.ext e
  constructor
  · rintro ⟨h', e', hm⟩
    obtain rfl := e h' e'
    have hc := ch_mem rp hI hrp hch h'
    have h2 : I.base.L rp h' *ᵥ decVec (decFp I.p) I.base.D I.base.x -
        decVec (decFp I.p) I.base.D I.base.y ∈ I.base.Psp (decFp I.p) := by
      have := Submodule.sub_mem _ hm hc
      convert this using 1; abel
    rw [mem_Psp_iff hI, map_sub, arrDL_L hI, arrDL_decVec hI, arrDL_decVec hI] at h2
    exact h2
  · intro hm
    refine ⟨h, rfl, ?_⟩
    have hc := ch_mem rp hI hrp hch h
    have h2 : I.base.L rp h *ᵥ decVec (decFp I.p) I.base.D I.base.x -
        decVec (decFp I.p) I.base.D I.base.y ∈ I.base.Psp (decFp I.p) := by
      rw [mem_Psp_iff hI, map_sub, arrDL_L hI, arrDL_decVec hI, arrDL_decVec hI]
      exact hm
    have := Submodule.add_mem _ h2 hc
    convert this using 1; abel

include hI in
theorem exR (h : I.base.H) (t t' : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2))
    (hm : XA rp h t - t' ∈ NA (p := I.p) I.base.dims I.base.P) :
    ∃ r ∈ RI (I := I), XA rp h t + phiLin (β₀ I) (β₁ I) (β₂ I) r = t' := by
  have hm' : t' - XA rp h t ∈ NA (p := I.p) I.base.dims I.base.P := by
    have := Submodule.neg_mem _ hm; rwa [neg_sub] at this
  obtain ⟨r, hr⟩ := NA_le_range hI hm'
  refine ⟨r, ?_, ?_⟩
  · change phiLin (β₀ I) (β₁ I) (β₂ I) r ∈ NA (p := I.p) I.base.dims I.base.P
    rw [hr]; exact hm'
  · rw [hr]; abel

theorem smul_aug_formula (r : Ins (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) (Bs I 0).length
    (Bs I 1).length (Bs I 2).length) (h : I.base.H) (u : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2)) :
    (sigma r * δI I rp hI hrp h) • aug (β₀ I) (β₁ I) (β₂ I) u =
      aug (β₀ I) (β₁ I) (β₂ I) (XA rp h u + phiLin (β₀ I) (β₁ I) (β₂ I) r) := by
  rw [mul_smul, delta_smul_aug (hβ I rp hI hrp), sigma_smul_aug]

theorem smul_src_iff' (g : Gam (ZMod I.p) (I.d 0 + (Bs I 0).length) (I.d 1 + (Bs I 1).length)
    (I.d 2 + (Bs I 2).length)) :
    ((show (buildL I).G from gamI I g) • (buildL I).src = (buildL I).tgt) ↔
      g • aug (β₀ I) (β₁ I) (β₂ I) (tX I) = aug (β₀ I) (β₁ I) (β₂ I) (tY I) := by
  rw [src_eq, tgt_eq]
  erw [gamMap_smul]
  refine ⟨fun e => arr_map_injective e, fun e => ?_⟩
  exact congrArg (fun B : Arr3 (ZMod I.p) _ _ _ => fun i j k => ιp I.p (B i j k)) e

include hI hrp in
theorem Γ₀_mem {g : Gam (ZMod I.p) (I.d 0 + (Bs I 0).length) (I.d 1 + (Bs I 1).length)
    (I.d 2 + (Bs I 2).length)} :
    g ∈ Γ₀ rp hI hrp ↔ ∃ r ∈ RI (I := I), ∃ h, g = sigma r * δI I rp hI hrp h := by
  rw [← SetLike.mem_coe, Γ₀_eq rp hI hrp]; rfl

theorem Xc_inv (i : ℕ) (h : I.base.H) : Xc I rp i h⁻¹ = (Xc I rp i h)⁻¹ :=
  (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm

theorem SameX_inv {h h' : I.base.H} (hX : SameX rp h h') : SameX rp h⁻¹ h'⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := hX
  exact ⟨by rw [Xc_inv, Xc_inv, h0], by rw [Xc_inv, Xc_inv, h1], by rw [Xc_inv, Xc_inv, h2]⟩

theorem XA_congr {h h' : I.base.H} (hX : SameX rp h h')
    (t : Arr3 (ZMod I.p) (I.d 0) (I.d 1) (I.d 2)) :
    XA rp h t = XA rp h' t := by
  obtain ⟨h0, h1, h2⟩ := hX
  simp only [XA, h0, h1, h2]

theorem formHom_congr {r c b : ℕ} {Xj : I.base.H →* Matrix (Fin r) (Fin r) (ZMod I.p)}
    {Xk : I.base.H →* Matrix (Fin c) (Fin c) (ZMod I.p)}
    {β : Fin b → Matrix (Fin r) (Fin c) (ZMod I.p)} (hli : LinearIndependent (ZMod I.p) β)
    (hinv : ∀ h l, Xj h * β l * (Xk h)ᵀ ∈ Submodule.span (ZMod I.p) (Set.range β))
    {g g' : I.base.H} (hj : Xj g = Xj g') (hk : Xk g = Xk g') :
    formHom Xj Xk hli hinv g = formHom Xj Xk hli hinv g' := by
  show formMat Xj Xk hli hinv g = formMat Xj Xk hli hinv g'
  unfold formMat
  congr 1
  ext x
  simp [congrRes, LinearMap.restrict_apply, congrLin_apply, hj, hk]

include hI hrp in
/-- `δ(h)` depends only on `θ(h)`. -/
theorem delta_congr {h h' : I.base.H} (hX : SameX rp h h') :
    δI I rp hI hrp h = δI I rp hI hrp h' := by
  obtain ⟨i0, i1, i2⟩ := SameX_inv rp hX
  obtain ⟨h0, h1, h2⟩ := hX
  refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · show blockSum (Xc I rp 0 h) (Yc₀ I rp hI hrp h) = blockSum (Xc I rp 0 h') (Yc₀ I rp hI hrp h')
    rw [h0]; congr 1
    simp only [Yc₀, contra_apply]
    rw [formHom_congr _ _ i1 i2]
  · show blockSum (Xc I rp 1 h) (Yc₁ I rp hI hrp h) = blockSum (Xc I rp 1 h') (Yc₁ I rp hI hrp h')
    rw [h1]; congr 1
    simp only [Yc₁, contra_apply]
    rw [formHom_congr _ _ i0 i2]
  · show blockSum (Xc I rp 2 h) (Yc₂ I rp hI hrp h) = blockSum (Xc I rp 2 h') (Yc₂ I rp hI hrp h')
    rw [h2]; congr 1
    simp only [Yc₂, contra_apply]
    rw [formHom_congr _ _ i0 i1]

include hI hrp in
theorem insAct_mem {r : Ins (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) (Bs I 0).length (Bs I 1).length
    (Bs I 2).length} (hr : r ∈ RI (I := I)) (h : I.base.H) :
    insAct (Xc I rp 0) (Xc I rp 1) (Xc I rp 2) (Yc₀ I rp hI hrp) (Yc₁ I rp hI hrp)
      (Yc₂ I rp hI hrp) h r ∈ RI (I := I) := by
  change phiLin (β₀ I) (β₁ I) (β₂ I) _ ∈ NA (p := I.p) I.base.dims I.base.P
  rw [phi_insAct (hβ I rp hI hrp)]
  exact NA_inv hI rp hrp h _ hr

include hI hrp in
/-- The elements `σ r δ h` with `r ∈ R` and `h` in a subgroup `K ≤ Sym(m)` form a subgroup. -/
def semiSub (K : Subgroup (Equiv.Perm (Fin I.base.m))) :
    Subgroup (Gam (ZMod I.p) (I.d 0 + (Bs I 0).length) (I.d 1 + (Bs I 1).length)
      (I.d 2 + (Bs I 2).length)) where
  carrier := {g | ∃ r ∈ RI (I := I), ∃ h : I.base.H, h.1 ∈ K ∧ g = sigma r * δI I rp hI hrp h}
  one_mem' := ⟨0, Submodule.zero_mem _, 1, K.one_mem, by
    rw [show (sigma (0 : Ins (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) (Bs I 0).length (Bs I 1).length
      (Bs I 2).length)) = 1 from by
        have := sigma_add (0 : Ins (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) (Bs I 0).length
          (Bs I 1).length (Bs I 2).length) 0
        rw [add_zero] at this; exact (mul_eq_left.1 this.symm), map_one, one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨r, hr, h, hK, rfl⟩ ⟨r', hr', h', hK', rfl⟩
    refine ⟨r + insAct (Xc I rp 0) (Xc I rp 1) (Xc I rp 2) (Yc₀ I rp hI hrp) (Yc₁ I rp hI hrp)
      (Yc₂ I rp hI hrp) h r', Submodule.add_mem _ hr (insAct_mem rp hI hrp hr' h), h * h',
      K.mul_mem hK hK', ?_⟩
    rw [sigma_add, map_mul, mul_assoc, ← mul_assoc (δI I rp hI hrp h), delta_mul_sigma]
    group
  inv_mem' := by
    rintro _ ⟨r, hr, h, hK, rfl⟩
    refine ⟨insAct (Xc I rp 0) (Xc I rp 1) (Xc I rp 2) (Yc₀ I rp hI hrp) (Yc₁ I rp hI hrp)
      (Yc₂ I rp hI hrp) h⁻¹ (-r), insAct_mem rp hI hrp (Submodule.neg_mem _ hr) h⁻¹, h⁻¹,
      K.inv_mem hK, ?_⟩
    have hneg : (sigma r)⁻¹ = sigma (-r) := by
      rw [eq_comm, eq_inv_iff_mul_eq_one, ← sigma_add, neg_add_cancel]
      have := sigma_add (0 : Ins (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) (Bs I 0).length
        (Bs I 1).length (Bs I 2).length) 0
      rw [add_zero] at this; exact (mul_eq_left.1 this.symm)
    rw [_root_.mul_inv_rev, hneg, ← map_inv, delta_mul_sigma]

include hI hrp in
/-- The blocks of a code of `σ r δ h` decode to the `X_i(h)`. -/
theorem blocks_of_codes {t : MatTriple} {r : Ins (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) (Bs I 0).length
    (Bs I 1).length (Bs I 2).length} {h : I.base.H}
    (hc : (buildL I).Codes t (gamI I (sigma r * δI I rp hI hrp h))) :
    (∀ x y : Fin (I.d 0), decFp I.p ((t.1.getD x []).getD y []) = Xc I rp 0 h x y) ∧
    (∀ x y : Fin (I.d 1), decFp I.p ((t.2.1.getD x []).getD y []) = Xc I rp 1 h x y) ∧
    (∀ x y : Fin (I.d 2), decFp I.p ((t.2.2.getD x []).getD y []) = Xc I rp 2 h x y) := by
  obtain ⟨c0, c1, c2⟩ := (codes_gamI _ _).1 hc
  obtain ⟨t0, t1, t2⟩ := topL_sigma_delta (Xc I rp 0) (Xc I rp 1) (Xc I rp 2) (Yc₀ I rp hI hrp)
    (Yc₁ I rp hI hrp) (Yc₂ I rp hI hrp) r h
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · rw [← t0]; show _ = (sigma r * δI I rp hI hrp h).1.val _ _; rw [c0]; rfl
  · rw [← t1]; show _ = (sigma r * δI I rp hI hrp h).2.1.val _ _; rw [c1]; rfl
  · rw [← t2]; show _ = (sigma r * δI I rp hI hrp h).2.2.val _ _; rw [c2]; rfl

include hI hrp in
/-- **The lifts of the stabilizer generators** (`cubic:pairing-transport`). -/
theorem lifts_exist {atA : MTC.ATInst → TransOut}
    (hat : ∀ x : MTC.ATInst, x.ValidFq → x.SpecFq (atA x)) :
    ∀ (gs : List MatTriple) (gs₀ : List (Gam (ZMod I.p) (I.d 0 + (Bs I 0).length)
      (I.d 1 + (Bs I 1).length) (I.d 2 + (Bs I 2).length))),
      List.Forall₂ (fun a g₀ => (buildL I).Codes a (gamI I g₀)) gs gs₀ →
      (∀ g₀ ∈ gs₀, g₀ ∈ Γ₀ rp hI hrp) →
      ∃ ls : List (Equiv.Perm (Fin I.base.m)),
        List.Forall₂ (PermRep I.base.m) (gs.map fun g => liftW atA (I, g)) ls ∧
        List.Forall₂ (fun g₀ k => ∃ hh : I.base.H, hh.1 = k ∧ ∃ r ∈ RI (I := I), ∃ hg,
          g₀ = sigma r * δI I rp hI hrp hg ∧ SameX rp hh hg) gs₀ ls := by
  intro gs gs₀ hgs hΓ
  induction hgs with
  | nil => exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | @cons a g₀ as bs hab _ ih =>
    obtain ⟨ls, h1, h2⟩ := ih fun b hb => hΓ b (List.mem_cons_of_mem _ hb)
    obtain ⟨r, hr, hg, rfl⟩ := (Γ₀_mem rp hI hrp).1 (hΓ _ List.mem_cons_self)
    obtain ⟨b0, b1, b2⟩ := blocks_of_codes rp hI hrp hab
    have hl := lift_spec rp hI hrp hat a hg b0 b1 b2
    rcases hla : atA (atL I a) with _ | ⟨k, ks⟩
    · rw [hla] at hl
      exact absurd ⟨hg, rfl, rfl, rfl, rfl⟩ (hl hg.1 hg.2)
    · rw [hla] at hl
      obtain ⟨k', hk, -, ⟨hh, hhe, hsame⟩, -⟩ := hl
      refine ⟨k' :: ls, ?_, List.Forall₂.cons ⟨hh, hhe, r, hr, hg, rfl, hsame⟩ h2⟩
      refine List.Forall₂.cons ?_ h1
      simp only [liftW, hla, Option.map_some, Option.getD_some]
      exact hk

end Inst

/-- **The recovery is correct** (`cubic:pairing-transport`). -/
theorem postL_spec' {atA : MTC.ATInst → TransOut}
    (hat : ∀ x : MTC.ATInst, x.ValidFq → x.SpecFq (atA x)) (I : PairingInst) (hI : I.Valid)
    (out : TI3CosetInst.Out) (hout : (buildL I).Spec out) :
    I.base.SpecFp (postL atA (I, out)) := by
  have : Fact I.p.Prime := ⟨hI.base.1⟩
  intro rp hrp ch hch
  have hout' := hout
  rw [TI3CosetInst.Spec, Γin_eq rp hI hrp] at hout'
  have h0 := cosetSpec_comap (G := (buildL I).G) (gamI I) (gamMap_injective _ _ _)
    (Γ₀ rp hI hrp) _ out hout'
  -- the source stabilizer predicate
  let Q : I.base.H → Prop := fun k =>
    XA rp k (tX I) - tX I ∈ NA (p := I.p) I.base.dims I.base.P
  have hφR : ∀ r ∈ RI (I := I), phiLin (β₀ I) (β₁ I) (β₂ I) r ∈
      NA (p := I.p) I.base.dims I.base.P := fun r hr => hr
  rcases out with _ | ⟨w, gs⟩
  · intro σ hσ hT
    have hm := (memT rp hI hrp hch ⟨σ, hσ⟩).1 hT
    obtain ⟨r, hr, e⟩ := exR rp hI ⟨σ, hσ⟩ _ _ hm
    refine h0 (sigma r * δI I rp hI hrp ⟨σ, hσ⟩) ((Γ₀_mem rp hI hrp).2 ⟨r, hr, _, rfl⟩) ?_
    show (show (buildL I).G from gamI I _) • (buildL I).src = (buildL I).tgt
    rw [smul_src_iff', smul_aug_formula, e]
  · obtain ⟨w₀, hcw, hw₀Γ, hw₀T, gs₀, hgs, hgsΓ, hcl⟩ := h0
    obtain ⟨rw, hrw, hw, rfl⟩ := (Γ₀_mem rp hI hrp).1 hw₀Γ
    have ew : XA rp hw (tX I) + phiLin (β₀ I) (β₁ I) (β₂ I) rw = tY I := by
      have := (smul_src_iff' _).1 hw₀T
      rw [smul_aug_formula] at this
      exact aug_injective _ _ _ this
    have hwT : XA rp hw (tX I) - tY I ∈ NA (p := I.p) I.base.dims I.base.P := by
      rw [← ew, sub_add_cancel_left]; exact Submodule.neg_mem _ hrw
    obtain ⟨b0, b1, b2⟩ := blocks_of_codes rp hI hrp hcw
    have hl := lift_spec rp hI hrp hat w hw b0 b1 b2
    obtain ⟨ls, hls, hls₀⟩ := lifts_exist rp hI hrp hat gs gs₀ hgs hgsΓ
    rcases hla : atA (atL I w) with _ | ⟨hwl, ks⟩
    · rw [hla] at hl
      exact absurd ⟨hw, rfl, rfl, rfl, rfl⟩ (hl hw.1 hw.2)
    rw [hla] at hl
    obtain ⟨hw', hwrep, hw'H, ⟨hh, hhe, hsame⟩, ks', hks, hksH, hkcl⟩ := hl
    have hpost : postL atA (I, some (w, gs)) =
        some (hwl, gs.map (fun g => liftW atA (I, g)) ++ ks) := by
      simp [postL, hla, liftW]
    rw [hpost]
    -- membership in the transporter through `θ`
    have hXhh : ∀ t, XA rp hh t = XA rp hw t := fun t => XA_congr rp hsame t
    have hTk : ∀ k : I.base.H, (hw' * k.1 ∈ I.base.Trans (decFp I.p) rp ch ↔ Q k) := by
      intro k
      rw [show hw' * k.1 = (hh * k).1 by rw [← hhe]; rfl, memT rp hI hrp hch, XA_mul]
      have e : XA rp hh (XA rp k (tX I)) - tY I =
          XA rp hh (XA rp k (tX I) - tX I) + (XA rp hh (tX I) - tY I) := by
        rw [XA_sub]; abel
      rw [e, hXhh (tX I)]
      constructor
      · intro hm
        have := Submodule.sub_mem _ hm hwT
        rw [add_sub_cancel_right] at this
        exact (XA_mem_iff rp hI hrp _ _).1 this
      · intro hq
        exact Submodule.add_mem _ ((XA_mem_iff rp hI hrp _ _).2 hq) hwT
    -- the subgroup of `H` cut out by `Q`
    let SQ : Subgroup (Equiv.Perm (Fin I.base.m)) :=
      { carrier := {σ | ∃ hσ : σ ∈ I.base.H, Q ⟨σ, hσ⟩}
        one_mem' := ⟨I.base.H.one_mem, by
          show XA rp 1 (tX I) - tX I ∈ _; rw [XA_one, sub_self]; exact Submodule.zero_mem _⟩
        mul_mem' := by
          rintro a b ⟨ha, qa⟩ ⟨hb, qb⟩
          refine ⟨I.base.H.mul_mem ha hb, ?_⟩
          show XA rp (⟨a, ha⟩ * ⟨b, hb⟩) (tX I) - tX I ∈ _
          have e : XA rp (⟨a, ha⟩ * ⟨b, hb⟩) (tX I) - tX I =
              XA rp ⟨a, ha⟩ (XA rp ⟨b, hb⟩ (tX I) - tX I) + (XA rp ⟨a, ha⟩ (tX I) - tX I) := by
            rw [XA_mul, XA_sub]; abel
          rw [e]
          exact Submodule.add_mem _ ((XA_mem_iff rp hI hrp _ _).2 qb) qa
        inv_mem' := by
          rintro a ⟨ha, qa⟩
          refine ⟨I.base.H.inv_mem ha, ?_⟩
          show XA rp (⟨a, ha⟩⁻¹) (tX I) - tX I ∈ _
          have e : XA rp (⟨a, ha⟩⁻¹) (tX I) - tX I =
              -XA rp (⟨a, ha⟩⁻¹) (XA rp ⟨a, ha⟩ (tX I) - tX I) := by
            rw [XA_sub, ← XA_mul, inv_mul_cancel, XA_one]; abel
          rw [e]
          exact Submodule.neg_mem _ ((XA_mem_iff rp hI hrp _ _).2 qa) }
    -- the action of `σ rw δ hw * g`
    have hact : ∀ (r : Ins (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) (Bs I 0).length (Bs I 1).length
        (Bs I 2).length) (h : I.base.H),
        gamI I (sigma rw * δI I rp hI hrp hw * (sigma r * δI I rp hI hrp h)) ∈
          {g : (buildL I).G | g • (buildL I).src = (buildL I).tgt} ↔
        XA rp hw (XA rp h (tX I) + phiLin (β₀ I) (β₁ I) (β₂ I) r) +
          phiLin (β₀ I) (β₁ I) (β₂ I) rw = tY I := by
      intro r h
      show (show (buildL I).G from gamI I _) • (buildL I).src = (buildL I).tgt ↔ _
      rw [smul_src_iff', mul_smul, smul_aug_formula, smul_aug_formula]
      exact (aug_injective _ _ _).eq_iff
    -- the lifts of the generators satisfy `Q`
    have hQg : ∀ (r : Ins (ZMod I.p) (I.d 0) (I.d 1) (I.d 2) (Bs I 0).length (Bs I 1).length
        (Bs I 2).length), r ∈ RI (I := I) → ∀ hg : I.base.H,
        sigma r * δI I rp hI hrp hg ∈ Subgroup.closure {g | g ∈ gs₀} → Q hg := by
      intro r hr hg hmem
      obtain ⟨-, hT⟩ := (hcl _).1 hmem
      have e := (hact r hg).1 hT
      have e2 : XA rp hw (XA rp hg (tX I) - tX I) =
          -(XA rp hw (tX I) - tY I) - phiLin (β₀ I) (β₁ I) (β₂ I) rw -
            XA rp hw (phiLin (β₀ I) (β₁ I) (β₂ I) r) := by
        rw [← e, XA_add, XA_sub]; abel
      have : XA rp hw (XA rp hg (tX I) - tX I) ∈ NA (p := I.p) I.base.dims I.base.P := by
        rw [e2]
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ hwT) hrw)
          (NA_inv hI rp hrp hw _ hr)
      exact (XA_mem_iff rp hI hrp _ _).1 this
    have hQks : ∀ k ∈ ks', ∃ hk : k ∈ I.base.H, Q ⟨k, hk⟩ := by
      intro k hk
      obtain ⟨hkH, hk'⟩ := (hkcl k).1 (Subgroup.subset_closure hk)
      obtain ⟨hk2, hk2e, hk2s⟩ := hk'
      refine ⟨hkH, ?_⟩
      have e1 : hk2 = hh * ⟨k, hkH⟩ := Subtype.ext (by rw [hk2e, ← hhe]; rfl)
      have e2 : XA rp ⟨k, hkH⟩ (tX I) = tX I := by
        have h1 := XA_congr rp hk2s (tX I)
        rw [e1] at h1
        have h1' : XA rp (hh * ⟨k, hkH⟩) (tX I) = XA rp hh (tX I) := h1.trans (hXhh _).symm
        calc XA rp ⟨k, hkH⟩ (tX I) = XA rp (hh⁻¹ * (hh * ⟨k, hkH⟩)) (tX I) := by
              rw [inv_mul_cancel_left]
          _ = XA rp hh⁻¹ (XA rp (hh * ⟨k, hkH⟩) (tX I)) := XA_mul rp _ _ _
          _ = XA rp hh⁻¹ (XA rp hh (tX I)) := by rw [h1']
          _ = tX I := by rw [← XA_mul, inv_mul_cancel, XA_one]
      show XA rp ⟨k, hkH⟩ (tX I) - tX I ∈ _
      rw [e2, sub_self]; exact Submodule.zero_mem _
    refine ⟨hw', hwrep, hw'H, ?_, ls ++ ks', List.rel_append hls hks, ?_, fun k => ?_⟩
    · rw [← hhe]
      exact (memT rp hI hrp hch hh).2 (by rw [hXhh]; exact hwT)
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨g₀, -, hh', hh'e, -⟩ := forall₂_mem_right hls₀ hg
        rw [← hh'e]; exact hh'.2
      · exact hksH g hg
    constructor
    · intro hk
      have hle : Subgroup.closure {g | g ∈ ls ++ ks'} ≤ SQ := by
        rw [Subgroup.closure_le]
        intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · obtain ⟨g₀, hg₀, hh', hh'e, r, hr, hg', rfl, hs⟩ := forall₂_mem_right hls₀ hg
          refine ⟨hh'e ▸ hh'.2, ?_⟩
          have hq := hQg r hr hg' (Subgroup.subset_closure hg₀)
          have e : (⟨g, hh'e ▸ hh'.2⟩ : I.base.H) = hh' := Subtype.ext hh'e.symm
          show XA rp _ (tX I) - tX I ∈ _
          rw [e, XA_congr rp hs]; exact hq
        · exact hQks g hg
      obtain ⟨hkH, hq⟩ := hle hk
      exact ⟨hkH, (hTk ⟨k, hkH⟩).2 hq⟩
    · rintro ⟨hkH, hkT⟩
      have hq := (hTk ⟨k, hkH⟩).1 hkT
      obtain ⟨r, hr, er⟩ := exR rp hI ⟨k, hkH⟩ _ _ hq
      have hg₀ : sigma r * δI I rp hI hrp ⟨k, hkH⟩ ∈ Subgroup.closure {g | g ∈ gs₀} := by
        refine (hcl _).2 ⟨(Γ₀_mem rp hI hrp).2 ⟨r, hr, _, rfl⟩, ?_⟩
        exact (hact r ⟨k, hkH⟩).2 (by rw [er]; exact ew)
      let K := Subgroup.closure {g | g ∈ ls ++ ks'}
      have hle : Subgroup.closure {g | g ∈ gs₀} ≤ semiSub rp hI hrp K := by
        rw [Subgroup.closure_le]
        intro g₀ hg₀'
        obtain ⟨k', hk', hh', hh'e, r', hr', hg', rfl, hs⟩ := forall₂_mem_left hls₀ hg₀'
        refine ⟨r', hr', hh', ?_, by rw [delta_congr rp hI hrp hs]⟩
        rw [hh'e]; exact Subgroup.subset_closure (List.mem_append_left _ hk')
      obtain ⟨r', -, h', h'K, e⟩ := hle hg₀
      obtain ⟨t0, t1, t2⟩ := topL_sigma_delta (Xc I rp 0) (Xc I rp 1) (Xc I rp 2)
        (Yc₀ I rp hI hrp) (Yc₁ I rp hI hrp) (Yc₂ I rp hI hrp) r ⟨k, hkH⟩
      obtain ⟨u0, u1, u2⟩ := topL_sigma_delta (Xc I rp 0) (Xc I rp 1) (Xc I rp 2)
        (Yc₀ I rp hI hrp) (Yc₁ I rp hI hrp) (Yc₂ I rp hI hrp) r' h'
      have hs : SameX rp ⟨k, hkH⟩ h' := by
        refine ⟨?_, ?_, ?_⟩
        · rw [← t0, ← u0, e]
        · rw [← t1, ← u1, e]
        · rw [← t2, ← u2, e]
      -- `h'⁻¹ k` acts trivially
      have hker : (h'⁻¹ * ⟨k, hkH⟩).1 ∈ Subgroup.closure {g | g ∈ ks'} := by
        refine (hkcl _).2 ⟨(h'⁻¹ * ⟨k, hkH⟩).2, hh * (h'⁻¹ * ⟨k, hkH⟩), ?_, ?_⟩
        · rw [← hhe]; rfl
        · obtain ⟨s0, s1, s2⟩ := hs
          obtain ⟨q0, q1, q2⟩ := hsame
          refine ⟨?_, ?_, ?_⟩
          · rw [map_mul, map_mul, s0, ← map_mul, inv_mul_cancel, map_one, mul_one, q0]
          · rw [map_mul, map_mul, s1, ← map_mul, inv_mul_cancel, map_one, mul_one, q1]
          · rw [map_mul, map_mul, s2, ← map_mul, inv_mul_cancel, map_one, mul_one, q2]
      have hks' : Subgroup.closure {g | g ∈ ks'} ≤ K :=
        Subgroup.closure_mono fun g hg => List.mem_append_right _ hg
      have := K.mul_mem h'K (hks' hker)
      have e : h'.1 * (h'⁻¹ * ⟨k, hkH⟩ : I.base.H).1 = k := by
        show (h' * (h'⁻¹ * ⟨k, hkH⟩) : I.base.H).1 = k
        rw [mul_inv_cancel_left]
      rw [e] at this
      exact this

end GroupIso.ThreeTensor.Alg3
