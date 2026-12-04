import GroupIso.Deg2.Cl.ResAT

/-!
# Step C5: the residual action and cocycle

For the input instance `J` with a representation `ρ` and a cocycle `c` (modulo `P`):

* `LZ`: the action of `H` on the coordinates of `ker π` (block diagonal, `1 ⊗ ρ_{U_λ}`);
* `δv h = ι(α_h(x) - x)`, and `δC h`: its coordinates in `ker π` when `h` stabilizes the
  projected point `X` (`transport:two-reductions-before-solving-matrices`: the residual cocycle of `family:affine-projection`);
* `δC_cocycle`: on the stabilizer, `δC` is a cocycle for `LZ` (exactly, not modulo anything);
* `δC_eq_iff`: the residual equation `δC(s) = z` holds exactly when `α_{ws}(x) = y` modulo `P`,
  for the target coordinates `z` of `ι(α_{w⁻¹}(y) - x)`.
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.Classical

variable {J : QTMTInst} {o : ReprRedOut} [Fact J.field.p.Prime] {ρ : Reps J}
  (hρ : J.RepOK (decFp J.field.p) ρ)

/-- The blocks `ρ_{U_λ}(g)`. -/
noncomputable def blkOf (g : (toRR J).grp) (e : Fin o.ker.length) :
    Matrix (Fin (udK J.dims o.ker e)) (Fin (udK J.dims o.ker e)) (ZMod J.field.p) :=
  ((toRR J).kerTypeRep (kTy o.ker e) g).val

omit [Fact J.field.p.Prime] in
theorem blkOf_eq [Fact (toRR J).p.Prime] (g : (toRR J).grp) (e : Fin o.ker.length) :
    blkOf (o := o) g e = ((toRR J).kerTypeRep (kTy o.ker e) g).val := rfl

theorem blkOf_one : blkOf (o := o) (1 : (toRR J).grp) = fun _ => 1 := by
  funext e
  rw [blkOf, map_one]
  rfl

theorem blkOf_mul (g h : (toRR J).grp) :
    blkOf (o := o) (g * h) = fun e => blkOf g e * blkOf h e := by
  funext e
  rw [blkOf, map_mul]
  rfl

/-- The action of `H` on the coordinates of `ker π`. -/
noncomputable def LZ : J.H →* Matrix (Fin (D1 J o)) (Fin (D1 J o)) (ZMod J.field.p) where
  toFun h := bdiag (nK J.dims o.ker) (kDim_eq J.dims o.ker)
    (copyBlk (nK J.dims o.ker) (nK_eq J.dims o.ker) (blkOf (kap J hρ h)))
  map_one' := by
    simp only [map_one, blkOf_one]
    rw [show copyBlk (R := ZMod J.field.p) (nK J.dims o.ker) (nK_eq J.dims o.ker)
        (fun _ => 1) = fun e => 1 from funext (copyBlk_one _ _)]
    exact bdiag_one _ _
  map_mul' g h := by
    simp only [map_mul, blkOf_mul]
    rw [← bdiag_mul]
    congr 1
    funext e
    exact copyBlk_mul _ _ _ _ e

theorem LZ_apply (h : J.H) : (LZ (o := o) hρ) h = bdiag (nK J.dims o.ker) (kDim_eq J.dims o.ker)
    (copyBlk (nK J.dims o.ker) (nK_eq J.dims o.ker) (blkOf (kap J hρ h))) := rfl

/-! ### The context of the residual step -/

/-- The hypotheses of the residual step, for a representation `ρ` and a cocycle `c` of the input
and the actions `ρI`, `ρE` of `family:representation-reduction`. -/
structure ResCtx (ρI : (toRR J).grp →* GL (Fin o.modI.dim) (ZMod J.field.p))
    (ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p))
    (ch : J.H → Fin J.D → ZMod J.field.p) (b : FVec) : Prop where
  hV : J.ValidOver (decFp J.field.p) 2
  hch : J.CocycleOK (decFp J.field.p) ρ ch
  hPE : (toRR J).PresRep o.modE ρE
  hM : MapsOK hρ ρI ρE
  hb : OriginOK J o b
  hker : ∀ e ∈ o.ker, MapsAdd ((toRR J).kerRep e) ⊤ ⊥ (matRepZ ρI)
    ((toRR J).numOf o.modI) ((toRR J).denOf o.modI) ((toRR J).kerEmb o.modI.dim e)
  hsurj : ∀ y ∈ (toRR J).numOf o.modI,
    (toRR J).matMap o.modE.dim o.modI.dim o.pi y ∈ (toRR J).denOf o.modE →
    ∃ xs : ∀ e : Fin o.ker.length, Fin ((toRR J).kerDim (ksE o e)) → ZMod (toRR J).p,
      y - ∑ e, (toRR J).kerEmb o.modI.dim (ksE o e) (xs e) ∈ (toRR J).denOf o.modI
  hinj : ∀ xs : ∀ e : Fin o.ker.length, Fin ((toRR J).kerDim (ksE o e)) → ZMod (toRR J).p,
    ∑ e, (toRR J).kerEmb o.modI.dim (ksE o e) (xs e) ∈ (toRR J).denOf o.modI → ∀ e, xs e = 0

variable {ρI : (toRR J).grp →* GL (Fin o.modI.dim) (ZMod J.field.p)}
  {ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)}
  {ch : J.H → Fin J.D → ZMod J.field.p} {b : FVec}

/-- The source point. -/
abbrev xv (J : QTMTInst) : Fin J.D → ZMod J.field.p := decVec (decFp J.field.p) J.D J.x

/-- The target point. -/
abbrev yv (J : QTMTInst) : Fin J.D → ZMod J.field.p := decVec (decFp J.field.p) J.D J.y

/-- The change of origin. -/
abbrev bv (o : ReprRedOut) (b : FVec) : Fin o.modE.dim → ZMod J.field.p :=
  decVec (decFp J.field.p) o.modE.dim b

/-- The projected source point `X = πι x + b`. -/
abbrev Xv (b : FVec) : Fin o.modE.dim → ZMod J.field.p := πM o *ᵥ (ιM o *ᵥ xv J) + bv o b

/-- `h` stabilizes `X` modulo the denominator of `E`. -/
def Stab (b : FVec) (h : J.H) : Prop :=
  ((ρE (kap J hρ h) : GL _ _) : Matrix _ _ (ZMod J.field.p)) *ᵥ Xv (o := o) b - Xv b ∈
    (toRR J).denOf o.modE

/-- The residual translation `ι(α_h(x) - x)`. -/
noncomputable def δv (o : ReprRedOut) (ρ : Reps J) (ch : J.H → Fin J.D → ZMod J.field.p)
    (h : J.H) : Fin o.modI.dim → ZMod J.field.p :=
  ιM o *ᵥ (J.L ρ h *ᵥ xv J + ch h - xv J)

variable {hρ}

theorem Stab_mul (C : ResCtx hρ ρI ρE ch b) {g h : J.H} (hg : Stab hρ (ρE := ρE) b g)
    (hh : Stab hρ (ρE := ρE) b h) : Stab hρ (ρE := ρE) b (g * h) := by
  unfold Stab at *
  have := C.hM.E_den (kap J hρ g) _ hh
  rw [map_mul, map_mul, Units.val_mul, ← mulVec_mulVec]
  rw [mulVec_sub] at this
  convert add_mem this hg using 1
  abel

theorem δv_ker (C : ResCtx hρ ρI ρE ch b) (hx : xv J ∈ J.Nsp (decFp J.field.p)) {h : J.H}
    (hs : Stab hρ (ρE := ρE) b h) :
    δv o ρ ch h ∈ (toRR J).numOf o.modI ∧
      (toRR J).matMap o.modE.dim o.modI.dim o.pi (δv o ρ ch h) ∈ (toRR J).denOf o.modE := by
  have hN : J.L ρ h *ᵥ xv J + ch h - xv J ∈ J.Nsp (decFp J.field.p) :=
    sub_mem (add_mem (L_mem_N C.hV hρ h hx) (C.hch.1 h)) hx
  refine ⟨C.hM.ι_num _ hN, ?_⟩
  have h1 := proj_equivariant hρ C.hM h hx
  have h2 := origin_all hρ C.hM C.hV C.hch C.hPE C.hb h
  show πM o *ᵥ (ιM o *ᵥ (J.L ρ h *ᵥ xv J + ch h - xv J)) ∈ _
  unfold Stab at hs
  convert add_mem (add_mem h1 h2) hs using 1
  simp only [Xv, bv, mulVec_sub, mulVec_add]
  abel

/-- The coordinates in `ker π` of the residual translation (`0` off the stabilizer). -/
noncomputable def δC (C : ResCtx hρ ρI ρE ch b) (hx : xv J ∈ J.Nsp (decFp J.field.p))
    (h : J.H) : Fin (D1 J o) → ZMod J.field.p :=
  @dite _ (Stab hρ (ρE := ρE) b h) (_root_.Classical.propDecidable _)
    (fun hs => _root_.Classical.choose (embZ_surj J o C.hsurj (δv_ker C hx hs).1
      (δv_ker C hx hs).2)) (fun _ => 0)

theorem δC_spec (C : ResCtx hρ ρI ρE ch b) (hx : xv J ∈ J.Nsp (decFp J.field.p)) {h : J.H}
    (hs : Stab hρ (ρE := ρE) b h) :
    δv o ρ ch h - embZ J o (δC C hx h) ∈ (toRR J).denOf o.modI := by
  rw [δC, dite_eq_left hs]
  exact _root_.Classical.choose_spec (embZ_surj J o C.hsurj (δv_ker C hx hs).1
    (δv_ker C hx hs).2)

/-- **The residual cocycle** (`family:affine-projection`): on the stabilizer of `X`, the
coordinates of `ι(α_h(x) - x)` form a cocycle for the action on `ker π`. -/
theorem δC_cocycle (C : ResCtx hρ ρI ρE ch b) (hx : xv J ∈ J.Nsp (decFp J.field.p)) {g h : J.H}
    (hg : Stab hρ (ρE := ρE) b g) (hh : Stab hρ (ρE := ρE) b h) :
    δC C hx (g * h) = δC C hx g + LZ (o := o) hρ g *ᵥ δC C hx h := by
  have hgh := Stab_mul C hg hh
  have hA := δC_spec C hx hgh
  have hB := δC_spec C hx hg
  have hE1 := embZ_equivariant J o ρI C.hker (kap J hρ g) (δC C hx h)
  have hE2 := C.hM.I_den (kap J hρ g) _ (δC_spec C hx hh)
  have hN : J.L ρ h *ᵥ xv J + ch h - xv J ∈ J.Nsp (decFp J.field.p) :=
    sub_mem (add_mem (L_mem_N C.hV hρ h hx) (C.hch.1 h)) hx
  have hK1 := C.hM.ι_den _ (C.hch.2.1 g h)
  have hK2 := C.hM.ι_eq g _ hN
  have hT : embZ J o (δC C hx (g * h) - (δC C hx g + LZ (o := o) hρ g *ᵥ δC C hx h)) ∈
      (toRR J).denOf o.modI := by
    rw [embZ_sub, embZ_add]
    have e : embZ J o (δC C hx (g * h)) - (embZ J o (δC C hx g) +
        embZ J o (LZ (o := o) hρ g *ᵥ δC C hx h)) =
        -(δv o ρ ch (g * h) - embZ J o (δC C hx (g * h))) + (δv o ρ ch g - embZ J o (δC C hx g)) -
          (embZ J o (LZ (o := o) hρ g *ᵥ δC C hx h) -
            ((ρI (kap J hρ g) : GL _ _) : Matrix _ _ _) *ᵥ embZ J o (δC C hx h)) +
          (ιM o *ᵥ (ch (g * h) - (ch g + J.L ρ g *ᵥ ch h)) +
            (ιM o *ᵥ (J.L ρ g *ᵥ (J.L ρ h *ᵥ xv J + ch h - xv J)) -
              ((ρI (kap J hρ g) : GL _ _) : Matrix _ _ _) *ᵥ
                (ιM o *ᵥ (J.L ρ h *ᵥ xv J + ch h - xv J)))) +
          ((ρI (kap J hρ g) : GL _ _) : Matrix _ _ _) *ᵥ
            (δv o ρ ch h - embZ J o (δC C hx h)) := by
      simp only [δv, mulVec_sub, mulVec_add, L_mul, ← mulVec_mulVec]
      abel
    rw [e]
    exact add_mem (add_mem (sub_mem (add_mem (neg_mem hA) hB) (by exact hE1)) (add_mem hK1 hK2)) hE2
  exact sub_eq_zero.1 (embZ_inj J o C.hinj hT)

/-- **The residual equation** (`family:affine-projection`): for `s` in the stabilizer of `X`, the
residual cocycle at `s` equals the target coordinates `z_w` of `ι(α_{w⁻¹}(y) - x)` exactly when
`α_{ws}(x) = y` modulo `P`. -/
theorem δC_eq_iff (C : ResCtx hρ ρI ρE ch b) (hx : xv J ∈ J.Nsp (decFp J.field.p))
    (hy : yv J ∈ J.Nsp (decFp J.field.p)) {w s : J.H} (hs : Stab hρ (ρE := ρE) b s)
    {vw : Fin J.D → ZMod J.field.p} (hvw : vw - ch w ∈ J.Psp (decFp J.field.p))
    {zw : Fin (D1 J o) → ZMod J.field.p}
    (hzw : ιM o *ᵥ (J.L ρ w⁻¹ *ᵥ yv J - J.L ρ w⁻¹ *ᵥ vw - xv J) - embZ J o zw ∈
      (toRR J).denOf o.modI) :
    δC C hx s = zw ↔ J.L ρ (w * s) *ᵥ xv J + ch (w * s) - yv J ∈ J.Psp (decFp J.field.p) := by
  have hvwN : vw ∈ J.Nsp (decFp J.field.p) := by
    have := add_mem (C.hV.P_le_N hvw) (C.hch.1 w)
    rwa [sub_add_cancel] at this
  set u := J.L ρ s *ᵥ xv J + ch s - (J.L ρ w⁻¹ *ᵥ yv J - J.L ρ w⁻¹ *ᵥ vw) with hu
  have huN : u ∈ J.Nsp (decFp J.field.p) :=
    sub_mem (add_mem (L_mem_N C.hV hρ s hx) (C.hch.1 s))
      (sub_mem (L_mem_N C.hV hρ _ hy) (L_mem_N C.hV hρ _ hvwN))
  have hδ := δC_spec C hx hs
  -- step 1: equality of coordinates is `ι u ∈ den I`
  have h1 : δC C hx s = zw ↔ ιM o *ᵥ u ∈ (toRR J).denOf o.modI := by
    have e : ιM o *ᵥ u = (δv o ρ ch s - embZ J o (δC C hx s)) -
        (ιM o *ᵥ (J.L ρ w⁻¹ *ᵥ yv J - J.L ρ w⁻¹ *ᵥ vw - xv J) - embZ J o zw) +
          embZ J o (δC C hx s - zw) := by
      rw [embZ_sub]; simp only [δv, hu, mulVec_sub, mulVec_add]; abel
    constructor
    · intro h
      rw [e, show δC C hx s - zw = 0 from sub_eq_zero.2 h]
      have : embZ J o 0 = 0 := by
        have := embZ_sub J o 0 0; rw [sub_self] at this; rw [this, sub_self]
      rw [this, add_zero]
      exact sub_mem hδ hzw
    · intro h
      have h' : embZ J o (δC C hx s - zw) ∈ (toRR J).denOf o.modI := by
        have := sub_mem h (sub_mem hδ hzw)
        rwa [e, add_sub_cancel_left] at this
      exact sub_eq_zero.1 (embZ_inj J o C.hinj h')
  rw [h1]
  -- step 2: `ι u ∈ den I` iff `u ∈ P`
  have h2 : ιM o *ᵥ u ∈ (toRR J).denOf o.modI ↔ u ∈ J.Psp (decFp J.field.p) :=
    ⟨C.hM.ι_inj u huN, C.hM.ι_den u⟩
  rw [h2]
  -- step 3: apply `L_w`
  have h3 : u ∈ J.Psp (decFp J.field.p) ↔ J.L ρ w *ᵥ u ∈ J.Psp (decFp J.field.p) := by
    refine ⟨L_mem_P C.hV hρ w, fun h => ?_⟩
    have := L_mem_P C.hV hρ w⁻¹ h
    rwa [mulVec_mulVec, L_inv_mul, one_mulVec] at this
  rw [h3]
  have e : J.L ρ w *ᵥ u = (J.L ρ (w * s) *ᵥ xv J + ch (w * s) - yv J) + (vw - ch w) -
      (ch (w * s) - (ch w + J.L ρ w *ᵥ ch s)) := by
    simp only [hu, mulVec_sub, mulVec_add, mulVec_mulVec, ← L_mul, mul_inv_cancel, L_one,
      one_mulVec]
    abel
  rw [e]
  constructor
  · intro h
    have := add_mem (sub_mem h hvw) (C.hch.2.1 w s)
    convert this using 1
    abel
  · intro h
    exact sub_mem (add_mem h hvw) (C.hch.2.1 w s)

end GroupIso.Deg2.Cl
