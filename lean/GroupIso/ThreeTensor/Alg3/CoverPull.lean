import GroupIso.ThreeTensor.Alg3.HeadInst
import GroupIso.ThreeTensor.Alg2.HeadRadical

/-!
# Pulling the coset comparison on `M` back to the cover

`tensor:completing-equation-m`: on the coset `a H_D`, pull the target on `M = N/N_U` back
by the affine action of `a⁻¹`, and work in the specified product cover `Ĥ`, pulling back the
action on `M` and its cocycle through `κ : Ĥ → H_D`. The result is a comparison `coverInst x`
(`HeadInst`) with

* group `Ĥ = ⟨cGens⟩ ≤ Sym(cm)`, the matrices `ρ_i(κ(s))` and translations `ĉ_{κ(s)}` of its
  generators (computed along straight-line programs, `Alg2.adataOf`, from the listed images
  `κ(s) = cImg`);
* numerator `N`, denominator `N_U`, source `x` and target `α_{a⁻¹}(y) = L_{a⁻¹} y + ĉ_{a⁻¹}`;
* the natural modules of the local call.

* `coverBase_trans_iff`: `g ∈ Ĥ` transports `x + N_U` to `α_{a⁻¹}(y) + N_U` exactly when
  `a κ(g)` transports `x + N_U` to `y + N_U`.
* `coverInst_valid`: `coverInst x` is a valid `HeadInst`: the guarantees of the local call
  (`Alg.LocInst.Valid`, `Alg.HeadOK`) transported through `κ`. The covering kernel maps into
  `R₀` (`Alg.LocInst.Valid.cover_ker`), so it acts trivially on `M` with zero cocycle there
  (`Alg.LocInst.Valid.ker_trivial`, `Alg.HeadOK.ker_transl`).
* `coverBase_spec`: a complete answer for `coverInst x` is a complete answer of `CoverSpec`.
* `coverInst_polyTime`: polynomial time.
-/

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso Matrix GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.ThreeTensor.Alg (LocInst CosetInst HeadOK quotInst NUsp)
open GroupIso.ThreeTensor.Alg2 (APar AData aparOf adataOf adInv lMat fibRep MembOK ARel)

/-! ### Definitions -/

/-- The target `α_{a⁻¹}(y) = L_{a⁻¹} y + ĉ_{a⁻¹}`, from the data `b` of `a⁻¹`. -/
def covY (par : APar) (y : FVec) (b : AData) : FVec :=
  vecAddP par.1 par.2.2.1 (matVecP par.1 par.2.2.1 (lMat par b.1) y) b.2

/-- The translation `ĉ_g` of an element, in normal form. -/
def covC (par : APar) (a : AData) : FVec := normVecP par.1 par.2.2.1 a.2

/-- **The comparison on `M` in the cover** (`tensor:completing-equation-m`): group `Ĥ` acting
through `κ`, denominator `N_U`, target `α_{a⁻¹}(y)`. -/
def coverBase (memb : PermGrp × List ℕ → Option SLP) (x : CosetInst) : QTMTInst :=
  { x.loc.base with
    m := x.loc.cm
    gens := x.loc.cGens
    reps := x.loc.cImg.map fun l => fibRep (aparOf x.loc.base) (adataOf memb x.loc.base l)
    P := x.NU
    c := x.loc.cImg.map fun l => covC (aparOf x.loc.base) (adataOf memb x.loc.base l)
    y := covY (aparOf x.loc.base) x.loc.base.y
      (adInv (aparOf x.loc.base) (adataOf memb x.loc.base x.a)) }

/-- **The comparison on `M` in the cover, with the natural modules.** -/
def coverInst (memb : PermGrp × List ℕ → Option SLP) (x : CosetInst) : HeadInst :=
  ⟨coverBase memb x, x.loc.natDims, x.loc.natReps⟩

/-! ### Correctness -/

section Sem

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : Alg2.MembOK memb) {x : CosetInst}

/-- `κ`, with values in `H`. -/
noncomputable def kapH (hJ : x.loc.Valid) {κ : x.loc.Hc →* Equiv.Perm (Fin x.loc.base.m)}
    (hκ : x.loc.CoverOK κ) : (coverBase memb x).H →* x.loc.base.H :=
  κ.codRestrict x.loc.base.H (Alg2.cover_mem_H hJ hκ)

theorem kapH_apply (hJ : x.loc.Valid) {κ : x.loc.Hc →* Equiv.Perm (Fin x.loc.base.m)}
    (hκ : x.loc.CoverOK κ) (g : (coverBase memb x).H) :
    ((kapH (memb := memb) hJ hκ g : x.loc.base.H) : Equiv.Perm (Fin x.loc.base.m)) = κ g := rfl

theorem coverBase_L {ρ : (i : ℕ) → x.loc.base.H →* Matrix (Fin (x.loc.base.d i))
      (Fin (x.loc.base.d i)) (ZMod x.loc.p)} (f : (coverBase memb x).H →* x.loc.base.H)
    (g : (coverBase memb x).H) :
    (coverBase memb x).L (fun i => (ρ i).comp f) g = x.loc.base.L ρ (f g) := rfl

theorem decVec_covY {I : QTMTInst} {k : ℕ} (hI : I.ValidFp k)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    {b : AData} {g : I.H} (hb : FacOK I.field.p I.dims b.1.1 b.1.2 fun k => ρ k g) :
    decVec (decFp I.field.p) I.D (covY (aparOf I) I.y b) =
      I.L ρ g *ᵥ decVec (decFp I.field.p) I.D I.y + decVec (decFp I.field.p) I.D b.2 := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  have hL := Alg2.decMat_lMat hI hb
  have hD := Alg2.aparOf_D hI
  simp only [covY, aparOf] at hL ⊢
  rw [hD] at hL ⊢
  rw [decVec_vecAddP, decVec_matVecP, hL]

theorem decVec_covC {I : QTMTInst} {k : ℕ} (hI : I.ValidFp k) (a : AData) :
    decVec (decFp I.field.p) I.D (covC (aparOf I) a) = decVec (decFp I.field.p) I.D a.2 := by
  have : Fact I.field.p.Prime := ⟨hI.1⟩
  simp only [covC, aparOf]
  rw [Alg2.aparOf_D hI, decVec_normVecP]

variable (hJ : x.loc.Valid) {κ : x.loc.Hc →* Equiv.Perm (Fin x.loc.base.m)}
  (hκ : x.loc.CoverOK κ)
  {ρ : (i : ℕ) → x.loc.base.H →* Matrix (Fin (x.loc.base.d i)) (Fin (x.loc.base.d i))
    (ZMod x.loc.p)} (hρ : x.loc.base.RepOK (decFp x.loc.p) ρ)

include hmemb hJ hρ in
/-- The listed images `κ(s)` of the generators of `Ĥ`, and their data. -/
theorem cImg_data {ch₀ : x.loc.base.H → Fin x.loc.base.D → ZMod x.loc.p}
    (hch₀ : x.loc.base.CocycleOK (decFp x.loc.p) ρ ch₀) (j : ℕ) (hj : j < x.loc.cGens.length)
    (σ : Equiv.Perm (Fin x.loc.cm)) (hσ : PermRep x.loc.cm x.loc.cGens[j] σ) :
    ∃ hjI : j < x.loc.cImg.length,
      ARel x.loc.base ρ ch₀ (adataOf memb x.loc.base (x.loc.cImg[j]'hjI))
        (kapH (memb := memb) hJ hκ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) := by
  have hjI : j < x.loc.cImg.length := by rw [hJ.cImg_len]; exact hj
  refine ⟨hjI, ?_⟩
  obtain ⟨τ, hτ⟩ := hJ.perms.2.2.2.1 _ (List.getElem_mem hjI)
  have hk := hκ j hj σ hσ
  rw [List.getD_eq_getElem _ _ (by simpa using hjI), List.getElem_map, decPerm_eq hτ] at hk
  have hτH : τ ∈ x.loc.base.H := by
    rw [← hk]; exact Alg2.cover_mem_H hJ hκ _
  have hA := Alg2.adataOf_rel hJ.base hρ hch₀ hmemb hτ hτH
  have e : kapH (memb := memb) hJ hκ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
      ⟨τ, hτH⟩ := Subtype.ext hk
  rw [e]
  exact hA

include hmemb hJ hρ in
/-- **The listed matrices of the cover** are those of `ρ_i ∘ κ`. -/
theorem coverBase_repOK :
    (coverBase memb x).RepOK (decFp x.loc.p) (fun i => (ρ i).comp (kapH (memb := memb) hJ hκ)) := by
  have hI := hJ.base
  have : Fact x.loc.p.Prime := ⟨hI.1⟩
  obtain ⟨ch₀, hch₀⟩ := hI.2.2.cocycle ρ hρ
  intro i hi j hj σ hσ
  obtain ⟨hjI, hA⟩ := cImg_data hmemb hJ hκ hρ hch₀ j hj σ hσ
  show ρ i (kapH hJ hκ _) = ((x.loc.cImg.map fun l => fibRep (aparOf x.loc.base)
    (adataOf memb x.loc.base l)).map fun r => decMat (decFp x.loc.p) (x.loc.base.d i)
      (x.loc.base.d i) (r.getD i [])).getD j 1
  rw [List.getD_eq_getElem _ _ (by simpa using hjI), List.getElem_map, List.getElem_map]
  have e : (fibRep (aparOf x.loc.base) (adataOf memb x.loc.base (x.loc.cImg[j]'hjI))).getD i [] =
      normMatP x.loc.p (x.loc.base.dims.getD i 0)
        ((adataOf memb x.loc.base (x.loc.cImg[j]'hjI)).1.1.getD i []) := by
    simp only [fibRep, aparOf]
    exact getD_map_range _ _ hi
  rw [e]
  refine Eq.trans ?_ (decMat_normMatP (x.loc.base.dims.getD i 0) _).symm
  exact ((hA.1 i).1).symm

include hmemb hJ hρ in
/-- Every representation of the cover with the listed matrices is `ρ ∘ κ`. -/
theorem coverBase_rep_unique
    (ρ' : (i : ℕ) → (coverBase memb x).H →* Matrix (Fin ((coverBase memb x).d i))
      (Fin ((coverBase memb x).d i)) (ZMod x.loc.p))
    (hρ' : (coverBase memb x).RepOK (decFp x.loc.p) ρ') :
    ρ' = fun i => (ρ i).comp (kapH (memb := memb) hJ hκ) := by
  funext i
  by_cases hi : i < x.loc.base.dims.length
  · exact Alg2.homOnGens_unique' (hρ' i hi) (coverBase_repOK hmemb hJ hκ hρ i hi)
  · exact MonoidHom.ext fun g => Alg2.matrix_subsingleton'
      (List.getD_eq_default _ _ (Nat.le_of_not_lt hi)) _ _

/-- A translation lift modulo `P` is one modulo `N_U`. -/
theorem quot_of_base (hH : HeadOK x.loc x.NU) {ch₀ : x.loc.base.H → Fin x.loc.base.D → ZMod x.loc.p}
    (hch₀ : x.loc.base.CocycleOK (decFp x.loc.p) ρ ch₀) :
    (quotInst x.loc.base x.NU).CocycleOK (decFp x.loc.p) ρ ch₀ :=
  ⟨hch₀.1, fun g h => hH.P_le (hch₀.2.1 g h), fun j hj σ hσ => hH.P_le (hch₀.2.2 j hj σ hσ)⟩

include hJ hρ in
/-- Two translation lifts modulo `N_U` agree modulo `N_U`. -/
theorem quot_agree (hH : HeadOK x.loc x.NU)
    {ch ch' : x.loc.base.H → Fin x.loc.base.D → ZMod x.loc.p}
    (hch : (quotInst x.loc.base x.NU).CocycleOK (decFp x.loc.p) ρ ch)
    (hch' : (quotInst x.loc.base x.NU).CocycleOK (decFp x.loc.p) ρ ch') (g : x.loc.base.H) :
    ch g - ch' g ∈ NUsp x.loc.base x.NU := by
  have : Fact x.loc.p.Prime := ⟨hJ.base.1⟩
  refine Alg2.cocycle_agree (L := x.loc.base.L ρ) (Alg2.L_one hJ.base)
    (fun g v hv => hH.invariant ρ hρ g ⟨v, hv, rfl⟩) hch.2.1 hch'.2.1 (fun j hj σ hσ => ?_) g
  have h1 : ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ -
      decVec (decFp x.loc.p) x.loc.base.D (x.loc.base.c.getD j []) ∈ NUsp x.loc.base x.NU :=
    hch.2.2 j hj σ hσ
  have h2 : ch' ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ -
      decVec (decFp x.loc.p) x.loc.base.D (x.loc.base.c.getD j []) ∈ NUsp x.loc.base x.NU :=
    hch'.2.2 j hj σ hσ
  have := sub_mem h1 h2
  rwa [sub_sub_sub_cancel_right] at this

include hmemb hJ hρ in
/-- **The translations of the cover**: `ĉ ∘ κ` is a translation lift for the cover modulo `N_U`. -/
theorem coverBase_cocycle (hH : HeadOK x.loc x.NU)
    {ch : x.loc.base.H → Fin x.loc.base.D → ZMod x.loc.p}
    (hch : (quotInst x.loc.base x.NU).CocycleOK (decFp x.loc.p) ρ ch) :
    (coverBase memb x).CocycleOK (decFp x.loc.p) (fun i => (ρ i).comp (kapH (memb := memb) hJ hκ))
      (fun g => ch (kapH hJ hκ g)) := by
  have hI := hJ.base
  have : Fact x.loc.p.Prime := ⟨hI.1⟩
  obtain ⟨ch₀, hch₀⟩ := hI.2.2.cocycle ρ hρ
  refine ⟨fun h => hch.1 _, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · show ch (kapH hJ hκ (g * h)) - (ch (kapH hJ hκ g) +
      x.loc.base.L ρ (kapH hJ hκ g) *ᵥ ch (kapH hJ hκ h)) ∈ NUsp x.loc.base x.NU
    rw [map_mul]
    exact hch.2.1 _ _
  · obtain ⟨hjI, hA⟩ := cImg_data hmemb hJ hκ hρ hch₀ j hj σ hσ
    show ch (kapH hJ hκ ⟨σ, _⟩) - decVec (decFp x.loc.p) x.loc.base.D
      ((x.loc.cImg.map fun l => covC (aparOf x.loc.base) (adataOf memb x.loc.base l)).getD j []) ∈
        NUsp x.loc.base x.NU
    rw [List.getD_eq_getElem _ _ (by simpa using hjI), List.getElem_map, decVec_covC hI]
    have hag := quot_agree hJ hρ hH hch (quot_of_base hH hch₀)
      (kapH (memb := memb) hJ hκ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩)
    have e : ∀ u v w : Fin x.loc.base.D → ZMod x.loc.p, u - v = (u - w) - (v - w) := fun u v w => by
      abel
    rw [e _ _ (ch₀ (kapH (memb := memb) hJ hκ
      ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩))]
    exact sub_mem hag (hH.P_le hA.2)

/-- The coset representative `a`, as an element of `H`. -/
noncomputable def aH (hJ : x.loc.Valid) (ha : x.a ∈ x.loc.reps) : x.loc.base.H :=
  ⟨decPerm x.loc.base.m x.a, hJ.reps_mem _ ha⟩

include hmemb hJ hρ in
/-- The listed target is `α_{a⁻¹}(y) = L_{a⁻¹} y + ĉ_{a⁻¹}` modulo `P`. -/
theorem coverBase_y_sub (ha : x.a ∈ x.loc.reps)
    {ch₀ : x.loc.base.H → Fin x.loc.base.D → ZMod x.loc.p}
    (hch₀ : x.loc.base.CocycleOK (decFp x.loc.p) ρ ch₀) :
    decVec (decFp x.loc.p) x.loc.base.D (coverBase memb x).y -
        (x.loc.base.L ρ (aH hJ ha)⁻¹ *ᵥ decVec (decFp x.loc.p) x.loc.base.D x.loc.base.y +
          ch₀ (aH hJ ha)⁻¹) ∈ x.loc.base.Psp (decFp x.loc.p) := by
  have hI := hJ.base
  have : Fact x.loc.p.Prime := ⟨hI.1⟩
  obtain ⟨τ, hτ⟩ := hJ.perms.2.2.1 _ ha
  have hτH : decPerm x.loc.base.m x.a ∈ x.loc.base.H := hJ.reps_mem _ ha
  have hA := Alg2.adataOf_rel hI hρ hch₀ hmemb hτ ((decPerm_eq hτ) ▸ hτH)
  have hb := Alg2.aRel_inv hI hρ hch₀ hA
  have eτ : (⟨τ, (decPerm_eq hτ) ▸ hτH⟩ : x.loc.base.H) = aH hJ ha :=
    Subtype.ext (decPerm_eq hτ).symm
  rw [eτ] at hb
  have hY : decVec (decFp x.loc.p) x.loc.base.D (coverBase memb x).y =
      x.loc.base.L ρ (aH hJ ha)⁻¹ *ᵥ decVec (decFp x.loc.p) x.loc.base.D x.loc.base.y +
        decVec (decFp x.loc.p) x.loc.base.D
          (adInv (aparOf x.loc.base) (adataOf memb x.loc.base x.a)).2 :=
    decVec_covY hI hb.1
  rw [hY, add_sub_add_left_eq_sub]
  exact hb.2

include hmemb hJ hρ in
/-- **The pulled-back target**: `g ∈ Ĥ` moves `x` to `α_{a⁻¹}(y)` modulo `N_U` exactly when
`a κ(g)` moves `x` to `y` modulo `N_U`. -/
theorem coverBase_mem_iff (hH : HeadOK x.loc x.NU) (ha : x.a ∈ x.loc.reps)
    {ch : x.loc.base.H → Fin x.loc.base.D → ZMod x.loc.p}
    (hch : (quotInst x.loc.base x.NU).CocycleOK (decFp x.loc.p) ρ ch) (g : x.loc.base.H) :
    x.loc.base.L ρ g *ᵥ decVec (decFp x.loc.p) x.loc.base.D x.loc.base.x + ch g -
        decVec (decFp x.loc.p) x.loc.base.D (coverBase memb x).y ∈ NUsp x.loc.base x.NU ↔
      x.loc.base.L ρ (aH hJ ha * g) *ᵥ decVec (decFp x.loc.p) x.loc.base.D x.loc.base.x +
        ch (aH hJ ha * g) - decVec (decFp x.loc.p) x.loc.base.D x.loc.base.y ∈
          NUsp x.loc.base x.NU := by
  have hI := hJ.base
  have : Fact x.loc.p.Prime := ⟨hI.1⟩
  obtain ⟨ch₀, hch₀⟩ := hI.2.2.cocycle ρ hρ
  have hQ : ∀ g, ∀ v ∈ NUsp x.loc.base x.NU, x.loc.base.L ρ g *ᵥ v ∈ NUsp x.loc.base x.NU :=
    fun g v hv => hH.invariant ρ hρ g ⟨v, hv, rfl⟩
  set X := decVec (decFp x.loc.p) x.loc.base.D x.loc.base.x
  set Y := decVec (decFp x.loc.p) x.loc.base.D x.loc.base.y
  set w := aH hJ ha
  have hdiff : x.loc.base.L ρ w⁻¹ *ᵥ Y + ch w⁻¹ -
      decVec (decFp x.loc.p) x.loc.base.D (coverBase memb x).y ∈ NUsp x.loc.base x.NU := by
    have e : x.loc.base.L ρ w⁻¹ *ᵥ Y + ch w⁻¹ -
        decVec (decFp x.loc.p) x.loc.base.D (coverBase memb x).y =
        (ch w⁻¹ - ch₀ w⁻¹) - (decVec (decFp x.loc.p) x.loc.base.D (coverBase memb x).y -
          (x.loc.base.L ρ w⁻¹ *ᵥ Y + ch₀ w⁻¹)) := by abel
    rw [e]
    exact sub_mem (quot_agree hJ hρ hH hch (quot_of_base hH hch₀) _)
      (hH.P_le (coverBase_y_sub hmemb hJ hρ ha hch₀))
  rw [Alg2.aff_shift (Alg2.L_one hI) (Alg2.L_mul hI) hch.2.1 hQ le_rfl w g X Y]
  have e : x.loc.base.L ρ g *ᵥ X + ch g - X - (x.loc.base.L ρ w⁻¹ *ᵥ Y + ch w⁻¹ - X) =
      (x.loc.base.L ρ g *ᵥ X + ch g - decVec (decFp x.loc.p) x.loc.base.D (coverBase memb x).y) -
        (x.loc.base.L ρ w⁻¹ *ᵥ Y + ch w⁻¹ -
          decVec (decFp x.loc.p) x.loc.base.D (coverBase memb x).y) := by abel
  rw [e, Submodule.sub_mem_iff_left _ hdiff]

include hmemb hJ hρ in
/-- **The transporter of the cover** is `{g ∈ Ĥ : a κ(g) ∈ Trans_H(x + N_U, y + N_U)}`. -/
theorem coverBase_trans_eq (hH : HeadOK x.loc x.NU) (ha : x.a ∈ x.loc.reps)
    {ch : x.loc.base.H → Fin x.loc.base.D → ZMod x.loc.p}
    (hch : (quotInst x.loc.base x.NU).CocycleOK (decFp x.loc.p) ρ ch) :
    (coverBase memb x).Trans (decFp x.loc.p) (fun i => (ρ i).comp (kapH (memb := memb) hJ hκ))
        (fun g => ch (kapH hJ hκ g)) =
      {g | ∃ hg : g ∈ x.loc.Hc, decPerm x.loc.base.m x.a * κ ⟨g, hg⟩ ∈
        (quotInst x.loc.base x.NU).Trans (decFp x.loc.p) ρ ch} := by
  ext σ
  constructor
  · rintro ⟨g, rfl, hm⟩
    refine ⟨g.2, aH hJ ha * kapH hJ hκ g, rfl, ?_⟩
    exact (coverBase_mem_iff hmemb hJ hρ hH ha hch _).1 hm
  · rintro ⟨hg, h', hh', hm'⟩
    refine ⟨⟨σ, hg⟩, rfl, (coverBase_mem_iff hmemb hJ hρ hH ha hch _).2 ?_⟩
    have e : aH hJ ha * kapH (memb := memb) hJ hκ ⟨σ, hg⟩ = h' := Subtype.ext hh'.symm
    rw [e]
    exact hm'

end Sem

section Valid

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : Alg2.MembOK memb) {x : CosetInst}
  (hx : x.Valid)

include hmemb hx in
/-- **The comparison on `M` in the cover is a valid instance.** -/
theorem coverBase_valid : (coverBase memb x).ValidFp 3 := by
  obtain ⟨hJ, hH, ha⟩ := hx
  have hI := hJ.base
  have : Fact x.loc.p.Prime := ⟨hI.1⟩
  obtain ⟨κ, hκ, -, -⟩ := hJ.cover
  obtain ⟨ρ₀, hρ₀⟩ := hI.2.2.rep
  obtain ⟨ch₀, hch₀⟩ := hI.2.2.cocycle ρ₀ hρ₀
  have hdeg : x.loc.base.field.deg = 1 := by rw [hI.2.1]; rfl
  have hD := Alg2.aparOf_D hI
  have huniq := coverBase_rep_unique hmemb hJ hκ hρ₀
  refine ⟨hI.1, hI.2.1, ?_⟩
  refine
    { perms := hJ.perms.2.2.2.2
      reps_len := by simp [coverBase, hJ.cImg_len]
      reps_wf := ?_
      rep := ⟨_, coverBase_repOK hmemb hJ hκ hρ₀⟩
      factors := hI.2.2.factors
      degree := hI.2.2.degree
      vecs_wf := ?_
      P_le_N := hH.lt.le
      invariant := ?_
      cocycle := ?_
      x_mem := hI.2.2.x_mem
      y_mem := ?_
      budget := hI.2.2.budget }
  · intro r hr
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp only [fibRep, aparOf, List.length_map, List.length_range]; rfl,
      fun i hi => ?_⟩
    have e : (fibRep (aparOf x.loc.base) (adataOf memb x.loc.base l)).getD i [] =
        normMatP x.loc.p (x.loc.base.dims.getD i 0)
          ((adataOf memb x.loc.base l).1.1.getD i []) := by
      simp only [fibRep, aparOf]
      exact getD_map_range _ _ hi
    show WellFormedMat x.loc.p x.loc.base.field.deg (x.loc.base.d i) (x.loc.base.d i) _
    rw [e, hdeg]
    exact Alg2.wellFormed_normMatP _ _
  · intro v hv
    show WellFormedVec x.loc.p x.loc.base.field.deg x.loc.base.D v
    simp only [coverBase, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with ((hv | hv) | hv) | hv | hv
    · rw [hdeg]; exact hH.wf v hv
    · exact hI.2.2.vecs_wf v (by simp [hv])
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hv
      rw [hdeg, ← hD]
      exact wellFormed_normVecP _ _
    · exact hI.2.2.vecs_wf v (by simp [hv])
    · rw [hv, hdeg, ← hD]
      exact wellFormed_vecAddP _ _ _
  · intro ρF hρF h
    rw [huniq ρF hρF]
    exact ⟨(hI.2.2.invariant ρ₀ hρ₀ (kapH hJ hκ h)).1, hH.invariant ρ₀ hρ₀ (kapH hJ hκ h)⟩
  · intro ρF hρF
    rw [huniq ρF hρF]
    exact ⟨_, coverBase_cocycle hmemb hJ hκ hρ₀ hH (quot_of_base hH hch₀)⟩
  · show decVec (decFp x.loc.p) x.loc.base.D (coverBase memb x).y ∈
      x.loc.base.Nsp (decFp x.loc.p)
    have h := hI.2.2.P_le_N (coverBase_y_sub hmemb hJ hρ₀ ha hch₀)
    have hm : x.loc.base.L ρ₀ (aH hJ ha)⁻¹ *ᵥ decVec (decFp x.loc.p) x.loc.base.D x.loc.base.y +
        ch₀ (aH hJ ha)⁻¹ ∈ x.loc.base.Nsp (decFp x.loc.p) :=
      add_mem (Alg2.Nsp_mulVec_mem hI hρ₀ _ hI.2.2.y_mem) (hch₀.1 _)
    have := add_mem h hm
    rwa [sub_add_cancel] at this

include hmemb hx in
/-- **The comparison on `M` in the cover, with the natural modules, is a valid `HeadInst`**: the
guarantees of the local call (`Alg.LocInst.Valid`, `Alg.HeadOK`) transported through `κ`. -/
theorem coverInst_valid : (coverInst memb x).Valid := by
  have hB := coverBase_valid hmemb hx
  obtain ⟨hJ, hH, ha⟩ := hx
  have hI := hJ.base
  have : Fact x.loc.p.Prime := ⟨hI.1⟩
  refine
    { base := hB
      natReps_len := hJ.natReps_len
      natReps_wf := hJ.natReps_wf
      natRep := hJ.natRep
      classical := hJ.classical
      fixedCopies := ?_
      semisimple := ?_
      kernel := ?_
      natBudget := hJ.natBudget }
  · obtain ⟨natShape, hdeg, hidx, hfc⟩ := hJ.fixedCopies
    refine ⟨natShape, hdeg, hidx, fun ρ' hρ' ρN hρN => ?_⟩
    obtain ⟨κ, hκ, -, -⟩ := hJ.cover
    obtain ⟨ρ₀, hρ₀⟩ := hI.2.2.rep
    obtain rfl := coverBase_rep_unique hmemb hJ hκ hρ₀ ρ' hρ'
    obtain ⟨Φ, hΦ⟩ := hfc ρ₀ hρ₀ ρN hρN κ hκ
    exact ⟨Φ, fun g v => hΦ g (kapH hJ hκ g) rfl v⟩
  · intro ρ' hρ' W hPW hWN hWinv
    obtain ⟨κ, hκ, -, -⟩ := hJ.cover
    obtain ⟨ρ₀, hρ₀⟩ := hI.2.2.rep
    obtain rfl := coverBase_rep_unique hmemb hJ hκ hρ₀ ρ' hρ'
    obtain ⟨W', h1, h2, h3, h4, h5⟩ := hH.semisimple ρ₀ hρ₀ κ hκ W hPW hWN fun g h hh => by
      have e : h = kapH (memb := memb) hJ hκ g := Subtype.ext hh
      subst e
      exact hWinv g
    exact ⟨W', h1, h2, fun g => h3 g (kapH (memb := memb) hJ hκ g) rfl, h4, h5⟩
  · intro ρ' hρ' ρN hρN g hg
    obtain ⟨κ, hκ, -, -⟩ := hJ.cover
    obtain ⟨ρ₀, hρ₀⟩ := hI.2.2.rep
    obtain rfl := coverBase_rep_unique hmemb hJ hκ hρ₀ ρ' hρ'
    have hR : κ g ∈ x.loc.R0 := hJ.cover_ker ρN hρN κ hκ g hg
    have hL : x.loc.base.L ρ₀ (kapH hJ hκ g) = 1 := hJ.ker_trivial ρ₀ hρ₀ _ hR
    refine ⟨fun (v : Fin x.loc.base.D → ZMod x.loc.p) _ => ?_, fun ch' hch' => ?_⟩
    · show x.loc.base.L ρ₀ (kapH hJ hκ g) *ᵥ v - v ∈ NUsp x.loc.base x.NU
      rw [hL, one_mulVec, sub_self]
      exact zero_mem _
    · obtain ⟨ch₀, hch₀⟩ := hI.2.2.cocycle ρ₀ hρ₀
      have hq := quot_of_base hH hch₀
      have hc := coverBase_cocycle hmemb hJ hκ hρ₀ hH hq
      let ch'' : (coverBase memb x).H → Fin x.loc.base.D → ZMod x.loc.p := ch'
      have hch'' : (coverBase memb x).CocycleOK (decFp x.loc.p)
          (fun i => (ρ₀ i).comp (kapH (memb := memb) hJ hκ)) ch'' := hch'
      let L : (coverBase memb x).H → Matrix (Fin x.loc.base.D) (Fin x.loc.base.D) (ZMod x.loc.p) :=
        fun g => x.loc.base.L ρ₀ (kapH hJ hκ g)
      have hL1 : L 1 = 1 := by
        simp only [L, map_one]
        exact Alg2.L_one hI
      have hag : ch'' g - ch₀ (kapH hJ hκ g) ∈ NUsp x.loc.base x.NU := by
        refine Alg2.cocycle_agree (L := L) (Q := NUsp x.loc.base x.NU) (f := ch'')
          (f' := fun g => ch₀ (kapH hJ hκ g)) hL1
          (fun g v hv => hH.invariant ρ₀ hρ₀ (kapH hJ hκ g) ⟨v, hv, rfl⟩)
          (fun g h => hch''.2.1 g h) (fun g h => hc.2.1 g h) (fun j hj σ hσ => ?_) g
        have h1 : ch'' ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ -
            decVec (decFp x.loc.p) x.loc.base.D ((coverBase memb x).c.getD j []) ∈
              NUsp x.loc.base x.NU := hch''.2.2 j hj σ hσ
        have h2 : ch₀ (kapH (memb := memb) hJ hκ
              ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) -
            decVec (decFp x.loc.p) x.loc.base.D ((coverBase memb x).c.getD j []) ∈
              NUsp x.loc.base x.NU := hc.2.2 j hj σ hσ
        have := sub_mem h1 h2
        rwa [sub_sub_sub_cancel_right] at this
      have hk : ch₀ (kapH hJ hκ g) ∈ NUsp x.loc.base x.NU := hH.ker_transl ρ₀ hρ₀ ch₀ hq _ hR
      have := add_mem hag hk
      rw [sub_add_cancel] at this
      exact this

include hmemb hx in
/-- **Correctness of the pull-back** (`tensor:completing-equation-m`): a complete answer for the
comparison on `M` in the cover is the cover answer `CoverSpec`. -/
theorem coverBase_spec {out : TransOut} (hout : (coverBase memb x).SpecFp out) :
    x.CoverSpec out := by
  obtain ⟨hJ, hH, ha⟩ := hx
  intro ρ hρ ch hch κ hκ
  have h := hout _ (coverBase_repOK hmemb hJ hκ hρ) _ (coverBase_cocycle hmemb hJ hκ hρ hH hch)
  have e : (coverBase memb x).Trans (decFp (coverBase memb x).field.p)
      (fun i => (ρ i).comp (kapH (memb := memb) hJ hκ)) (fun g => ch (kapH hJ hκ g)) =
      {g | ∃ hg : g ∈ x.loc.Hc, decPerm x.loc.base.m x.a * κ ⟨g, hg⟩ ∈
        (quotInst x.loc.base x.NU).Trans (decFp x.loc.p) ρ ch} :=
    coverBase_trans_eq hmemb hJ hκ hρ hH ha hch
  rw [← e]
  exact h

end Valid

/-! ### Polynomial time -/

/-- The comparison in the cover, in tuple form. -/
def coverT (memb : PermGrp × List ℕ → Option SLP) (x : CosetInst) : QTMTInst.Tuple :=
  ((QTMTInst.equivTuple x.loc.base).1, x.loc.cm, x.loc.cGens,
    (QTMTInst.equivTuple x.loc.base).2.2.2.1,
    x.loc.cImg.map (fun l => fibRep (aparOf x.loc.base) (adataOf memb x.loc.base l)),
    (QTMTInst.equivTuple x.loc.base).2.2.2.2.2.1, x.NU,
    (QTMTInst.equivTuple x.loc.base).2.2.2.2.2.2.2.1,
    x.loc.cImg.map (fun l => covC (aparOf x.loc.base) (adataOf memb x.loc.base l)),
    (QTMTInst.equivTuple x.loc.base).2.2.2.2.2.2.2.2.2.1,
    covY (aparOf x.loc.base) x.loc.base.y (adInv (aparOf x.loc.base) (adataOf memb x.loc.base x.a)),
    (QTMTInst.equivTuple x.loc.base).2.2.2.2.2.2.2.2.2.2.2)

theorem coverBase_eq (memb : PermGrp × List ℕ → Option SLP) (x : CosetInst) :
    coverBase memb x = QTMTInst.equivTuple.symm (coverT memb x) := by
  rw [← Equiv.symm_apply_apply QTMTInst.equivTuple (coverBase memb x)]
  rfl

theorem covC_polyTime : ComputableInPolyTime (fun z : APar × AData => covC z.1 z.2)
    (encPair Alg2.encAPar Alg2.encAData) encFVec := by
  unfold covC
  polytime

theorem covY_polyTime : ComputableInPolyTime
    (fun z : APar × FVec × AData => covY z.1 z.2.1 z.2.2)
    (encPair Alg2.encAPar (encPair encFVec Alg2.encAData)) encFVec := by
  unfold covY lMat
  polytime

theorem locCm_polyTime : ComputableInPolyTime (fun J : LocInst => J.cm) LocInst.enc encUnary := by
  have h : ComputableInPolyTime (fun t : LocInst.Tuple => t.2.2.2.2.1) Alg.encLocTup encUnary := by
    polytime
  exact h.comp Alg.locTuple_polyTime

theorem locCGens_polyTime : ComputableInPolyTime (fun J : LocInst => J.cGens) LocInst.enc
    encPermLs := by
  have h : ComputableInPolyTime (fun t : LocInst.Tuple => t.2.2.2.2.2.1) Alg.encLocTup
      encPermLs := by
    polytime
  exact h.comp Alg.locTuple_polyTime

theorem locNat_polyTime : ComputableInPolyTime (fun J : LocInst => (J.natDims, J.natReps))
    LocInst.enc (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))) := by
  have h : ComputableInPolyTime (fun t : LocInst.Tuple => t.2.2.2.2.2.2.2) Alg.encLocTup
      (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))) := by
    polytime
  exact h.comp Alg.locTuple_polyTime

section Memb

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))

include hmembPT in
/-- **The pull-back to the cover is polynomial-time.** -/
theorem coverBase_polyTime : ComputableInPolyTime (coverBase memb) CosetInst.enc QTMTInst.enc := by
  let E := CosetInst.enc
  have hloc : ComputableInPolyTime (fun x : CosetInst => x.loc) E LocInst.enc :=
    (fst _ _).comp Alg.cosetTriple_polyTime
  have hNU : ComputableInPolyTime (fun x : CosetInst => x.NU) E (encList QTMTInst.encFVec) :=
    (fst _ _).comp ((snd _ _).comp Alg.cosetTriple_polyTime)
  have ha : ComputableInPolyTime (fun x : CosetInst => x.a) E encPermL :=
    (snd _ _).comp ((snd _ _).comp Alg.cosetTriple_polyTime)
  have hI : ComputableInPolyTime (fun x : CosetInst => x.loc.base) E QTMTInst.enc :=
    Alg.locBase_polyTime.comp hloc
  have ht := Alg2.qtup_polyTime.comp hI
  have hpar := Alg2.aparOf_polyTime.comp hI
  have had := Alg2.adataOf_polyTime hmembPT
  have hcImg := Alg2.locCImg_polyTime.comp hloc
  have hcm := locCm_polyTime.comp hloc
  have hcG := locCGens_polyTime.comp hloc
  have hadq : ComputableInPolyTime (fun q : CosetInst × List ℕ => adataOf memb q.1.loc.base q.2)
      (encPair E encPermL) Alg2.encAData :=
    had.comp (g := fun q : CosetInst × List ℕ => (q.1.loc.base, q.2)) ((hI.comp (fst _ _)).prod
      (snd _ _))
  have hreps : ComputableInPolyTime (fun x : CosetInst =>
      x.loc.cImg.map (fun l => fibRep (aparOf x.loc.base) (adataOf memb x.loc.base l)))
      E (encList (encList encFMat)) :=
    mapWithInput (f := fun (x : CosetInst) l => fibRep (aparOf x.loc.base)
        (adataOf memb x.loc.base l)) hcImg
      (Alg2.fibRep_polyTime.comp (g := fun q : CosetInst × List ℕ =>
          (aparOf q.1.loc.base, adataOf memb q.1.loc.base q.2))
        ((hpar.comp (fst _ _)).prod hadq))
  have hcs : ComputableInPolyTime (fun x : CosetInst =>
      x.loc.cImg.map (fun l => covC (aparOf x.loc.base) (adataOf memb x.loc.base l)))
      E (encList encFVec) :=
    mapWithInput (f := fun (x : CosetInst) l => covC (aparOf x.loc.base)
        (adataOf memb x.loc.base l)) hcImg
      (covC_polyTime.comp (g := fun q : CosetInst × List ℕ =>
          (aparOf q.1.loc.base, adataOf memb q.1.loc.base q.2))
        ((hpar.comp (fst _ _)).prod hadq))
  have hy : ComputableInPolyTime (fun x : CosetInst => covY (aparOf x.loc.base) x.loc.base.y
      (adInv (aparOf x.loc.base) (adataOf memb x.loc.base x.a))) E encFVec := by
    have hyy := Alg2.qy_polyTime.comp hI
    have hw : ComputableInPolyTime (fun x : CosetInst => adataOf memb x.loc.base x.a) E
        Alg2.encAData :=
      had.comp (g := fun x : CosetInst => (x.loc.base, x.a)) (hI.prod ha)
    have hb := Alg2.adInv_polyTime.comp (g := fun x : CosetInst =>
      (aparOf x.loc.base, adataOf memb x.loc.base x.a)) (hpar.prod hw)
    exact covY_polyTime.comp (g := fun x : CosetInst => (aparOf x.loc.base, x.loc.base.y,
      adInv (aparOf x.loc.base) (adataOf memb x.loc.base x.a))) (hpar.prod (hyy.prod hb))
  have hT : ComputableInPolyTime (coverT memb) E MTC.Alg.encQTup := by
    unfold coverT
    polytime
  have h := Alg2.qtupSymm_polyTime.comp hT
  convert h using 1
  funext x
  exact coverBase_eq memb x

include hmembPT in
theorem coverInst_polyTime : ComputableInPolyTime (coverInst memb) CosetInst.enc HeadInst.enc := by
  have hsymm : ComputableInPolyTime HeadInst.equivTriple.symm
      (encPair QTMTInst.enc (encPair (encList encUnary) (encList (encList QTMTInst.encFMat))))
      HeadInst.enc :=
    of_eq fun t => by simp only [HeadInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hloc : ComputableInPolyTime (fun x : CosetInst => x.loc) CosetInst.enc LocInst.enc :=
    (fst _ _).comp Alg.cosetTriple_polyTime
  exact hsymm.comp (g := fun x : CosetInst => (coverBase memb x, x.loc.natDims, x.loc.natReps))
    ((coverBase_polyTime hmembPT).prod (locNat_polyTime.comp hloc))

end Memb

end GroupIso.ThreeTensor.Alg3
