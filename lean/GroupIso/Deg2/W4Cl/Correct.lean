import GroupIso.Deg2.W4Cl.AmbDefs
import GroupIso.Deg2.W4Cl.Join
import GroupIso.Deg2.Cl2.LiftSpec

/-!
# The derived-group filter and the reunion: correctness

Subsubsection `family:derived-filter-construction`, from the ambient
answer of Subsubsection `family:projected-equation-construction` (`AmbSpec`):

* `filtJ memb J`: one ambient coset `a ⟨S⟩` restricted to `D` (`W4Cl.filt` on listed tuples, with
  the membership test `inDB`);
* `projOf memb J`: all branches restricted to `D` and reunited (`joinL`);
* `projOf_spec`: the result describes the linear transporter inside `D` (`ProjMatSpec`).

The paper identifies the cosets of `D` in the ambient group by the values of the determinant,
spinor-norm and Dickson characters (`family:derived-filter-construction`). Here the right cosets of `D` are
compared directly, by constructive membership in `D` in its action on the vectors of the argument
spaces (`family:derived-filter-construction`); the characters only bound their number, which `AmbSpec` records as
the index bound.
-/

namespace GroupIso.W4Cl

open Turing.MultiTapeTM GroupIso.Classical GroupIso.Deg2.Cl GroupIso.Deg2.R4b GroupIso.Deg2.W3Cl
  GroupIso.GroupIsoSec.CohomAlg2

/-- **One ambient coset restricted to `D`.** -/
noncomputable def filtJ (memb : PermGrp × List ℕ → Option SLP) (J : QTMTInst)
    (aS : List FMat × List (List FMat)) : MatOut :=
  filt (tmulL J.field.p J.dims) (invsOfL J.field.p J.dims) (inDB memb J) J.budget aS.1 aS.2

/-- **The derived-group filter and the reunion**: every ambient coset restricted to `D`, and the
answers reunited. -/
noncomputable def projOf (memb : PermGrp × List ℕ → Option SLP) (J : QTMTInst) (out : AmbOut) :
    MatOut :=
  joinL J.field.p J.dims (out.map (filtJ memb J))

/-- At most `[𝒢 : D]` right cosets of `D` meet `𝒢`. -/
theorem length_le_index {G : Type*} [Group G] {D 𝒢 : Subgroup G}
    (h0 : 0 < (D.subgroupOf 𝒢).index) (l : List G) (hl : ∀ x ∈ l, x ∈ 𝒢)
    (hP : l.Pairwise fun x y => x * y⁻¹ ∉ D) : l.length ≤ (D.subgroupOf 𝒢).index := by
  have : Finite (𝒢 ⧸ D.subgroupOf 𝒢) := Subgroup.index_ne_zero_iff_finite.1 h0.ne'
  let := Fintype.ofFinite (𝒢 ⧸ D.subgroupOf 𝒢)
  let f : (x : G) → x ∈ 𝒢 → 𝒢 ⧸ D.subgroupOf 𝒢 := fun x hx =>
    QuotientGroup.mk (⟨x⁻¹, 𝒢.inv_mem hx⟩ : 𝒢)
  have hnd : (l.pmap f hl).Nodup := by
    refine hP.pmap hl fun x hx y hy hxy heq => hxy ?_
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at heq
    simpa using heq
  calc l.length = (l.pmap f hl).length := (List.length_pmap).symm
    _ ≤ Fintype.card _ := hnd.length_le_card
    _ = (D.subgroupOf 𝒢).index := by rw [Subgroup.index, Nat.card_eq_fintype_card]

/-- Two actions of `D` with the same matrices on the generators are equal. -/
theorem presRep_unique {R : ReprRedInst} {Q : QuotPres} {ρ ρ' : R.grp →* GL (Fin Q.dim) (ZMod R.p)}
    (h : R.PresRep Q ρ) (h' : R.PresRep Q ρ') : ρ = ρ' := by
  ext1 ⟨g, hg⟩
  have hg' : g ∈ Subgroup.closure R.genSet := hg
  induction hg' using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, hj, hxj⟩ := hx
    apply Units.ext
    rw [h j ⟨x, _⟩ hxj hj, h' j ⟨x, _⟩ hxj hj]
  | one => exact (map_one ρ).trans (map_one ρ').symm
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, R.grp.mul_mem hx hy⟩ : R.grp) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, map_mul, map_mul, ihx hx, ihy hy]
  | inv x hx ih =>
    have e : (⟨x⁻¹, R.grp.inv_mem hx⟩ : R.grp) = (⟨x, hx⟩ : R.grp)⁻¹ := rfl
    rw [e, map_inv, map_inv, ih hx]

/-- **The linear transporter inside `D` is closed under `x y⁻¹ z`**, when the denominator of `E` is
invariant. -/
theorem transD_cosetClosed (J : QTMTInst) (o : ReprRedOut)
    (ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p))
    (hinv : IsInv (matRepZ ρE) ((toRR J).denOf o.modE)) (X Y : FVec) :
    CosetClosed (transD J o ρE X Y) := by
  rintro x ⟨hx, ex⟩ y ⟨hy, ey⟩ z ⟨hz, ez⟩
  refine ⟨(toRR J).grp.mul_mem ((toRR J).grp.mul_mem hx ((toRR J).grp.inv_mem hy)) hz, ?_⟩
  set r := matRepZ ρE
  set gx : (toRR J).grp := ⟨x, hx⟩
  set gy : (toRR J).grp := ⟨y, hy⟩
  set gz : (toRR J).grp := ⟨z, hz⟩
  set X' := decVec (decFp J.field.p) o.modE.dim X
  set Y' := decVec (decFp J.field.p) o.modE.dim Y
  have e : (⟨x * y⁻¹ * z, (toRR J).grp.mul_mem ((toRR J).grp.mul_mem hx ((toRR J).grp.inv_mem hy))
      hz⟩ : (toRR J).grp) = gx * gy⁻¹ * gz := rfl
  change r ⟨x * y⁻¹ * z, _⟩ X' - Y' ∈ _
  change r gx X' - Y' ∈ _ at ex
  change r gy X' - Y' ∈ _ at ey
  change r gz X' - Y' ∈ _ at ez
  have key : r (gx * gy⁻¹ * gz) X' - Y' =
      (r gx X' - Y') + (r (gx * gy⁻¹) (r gz X' - Y') - r (gx * gy⁻¹) (r gy X' - Y')) := by
    have h1 : r (gx * gy⁻¹) (r gy X') = r gx X' := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right]
    have h2 : r (gx * gy⁻¹ * gz) X' = r (gx * gy⁻¹) (r gz X') := by
      rw [map_mul, mul_apply_eq_comp]
    rw [map_sub, map_sub, h1, h2]
    abel
  rw [e, key]
  exact AddSubgroup.add_mem _ ex (AddSubgroup.sub_mem _ (hinv _ _ ez) (hinv _ _ ey))

/-- **The derived-group filter and the reunion are correct** (`family:derived-filter-construction`): from an
ambient answer (`ProjAmbSpec`), `projOf` computes the linear transporter inside `D`. -/
theorem projOf_spec {memb : PermGrp × List ℕ → Option SLP} (hmemb : Deg2.W3Cl.MembOK memb)
    {J : QTMTInst} (hG : Good J) {o : ReprRedOut}
    (ho : haveI : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩; (toRR J).Spec o) {X Y : FVec}
    {out : AmbOut} (hout : ProjAmbSpec J o X Y out) :
    ProjMatSpec J o X Y (projOf memb J out) := by
  have : Fact J.field.p.Prime := ⟨hG.rr.prime⟩
  intro ρE hρE
  obtain ⟨𝒢, hD𝒢, h0, hN, cs, hcs, hcs𝒢, hT⟩ := hout ρE hρE
  have hv := hG.valid.2.2
  have hdeg : J.field.deg = 1 := by rw [hG.valid.2.1]; rfl
  have hb := budget_sum hv hdeg
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hR := tupRepOK hb hρ hv hmemb
  -- the transporter is a coset
  have hcc : CosetClosed (transD J o ρE X Y) := by
    obtain ⟨ρI, ρE', -, hρE', -, -, -, hden, -⟩ := ho
    have := presRep_unique hρE hρE'
    subst this
    exact transD_cosetClosed J o ρE hden X Y
  refine joinL_spec hcc (cs := cs) ?_ fun x => hT x
  rw [List.forall₂_map_left_iff]
  refine (forall₂_and_mem hcs hcs𝒢).imp fun oc c h => ?_
  obtain ⟨⟨ha, hS⟩, ha𝒢, hS𝒢⟩ := h
  exact filt_spec hR ha ha𝒢 hS hS𝒢 fun l hl hP => (length_le_index h0 l hl hP).trans hN

end GroupIso.W4Cl
