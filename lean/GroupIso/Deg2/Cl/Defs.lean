import GroupIso.Deg2.Classical
import GroupIso.Classical.Algorithms
import GroupIso.MTC.AffineTransporter
import GroupIso.GroupIsoSec.ModuleTransport.Twist
import GroupIso.GroupIsoSec.CohomTransport.Grade.Span

/-!
# The classical degree-2 solver: the data passed between its steps

`app:classical-transporter` (Appendix D, the proof of `prop:deg2-classical`), with the outline at
`sec:deg2-classical`. This file fixes the interfaces of the steps of the classical solver; the steps are
stated in `Cl/Steps.lean`, `Cl/Origin.lean` and `Cl/Residual.lean`, and assembled in
`Cl/Main.lean`.

After the setup step (`Cl.cl_merge`, `Cl.cl_good`), the instance is a degree-2 instance `J` over
`F_p` whose argument spaces `V_i` are natural modules of distinct factors of the product cover
(`Good`). Then:

* `toRR J`: the instance of `family:representation-reduction` (`ReprRedInst`) on the same data.
  Its group `D = ⟨(ρ_i(g))_i⟩ ≤ ∏_i GL(V_i)` is the image of the product cover (`app:classical-transporter`: the module is pulled back to the cover, and `D` acts faithfully on the natural
  modules).
* `kap J ρ hρ : H → D`, `h ↦ (ρ_i(h))_i`: the action of the input group on the natural modules.
  All auxiliary modules `I`, `E` are `D`-modules, and `H` acts on them through `kap`.
* `Good J`: the setup promises. Besides validity, the cocycle vanishes (modulo `P`) on the kernel
  of `kap` (`transport:two-reductions-before-solving-matrices`, `app:classical-transporter`: the covering kernel acts trivially, with zero
  pulled-back cocycle).
* `OriginOK J o b` (Step C2, `transport:two-reductions-before-solving-matrices`): `b ∈ E` solves `πι(c_g) = (L^E_g - 1) b`
  modulo the denominator of `E`, on the generators.
* `ptE J o b v = πι(v) + b`: the projected point, computed on lists.
* `ProjSpec J o X Y out` (Steps C3–C4, `transport:two-reductions-before-solving-matrices`): `out` is the complete linear
  transporter `{h ∈ H : L^E_{κ(h)} X - Y ∈ den E}`, as a witness and generators of the
  stabilizer, with a straight-line program in the generators of `H` computing them (the format of
  `Cited.sims71_transporter`).
-/

namespace GroupIso.Deg2.Cl

open Turing.MultiTapeTM GroupIso.Classical

noncomputable section

/-- The instance of `family:representation-reduction` on the data of a degree-2 instance over
`F_p`: the natural modules are the argument spaces, the generators of `D` are the tuples of
representation matrices of the generators of `H`, and the tensor module, `N` and `P` are those
of the instance. -/
abbrev toRR (J : QTMTInst) : ReprRedInst := ⟨J.field.p, J.dims, J.reps, J.shape, J.P, J.N, J.budget⟩

variable (J : QTMTInst)

/-- The prime `p`. -/
abbrev pp : ℕ := J.field.p

/-- The representations of `H` on the argument spaces, over `F_p`. -/
abbrev Reps : Type :=
  (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod J.field.p)

/-- The joint action `h ↦ (ρ_i(h))_i` of `H` on the argument spaces, as invertible matrices. -/
def joint (ρ : Reps J) : J.H →* (toRR J).Amb :=
  MonoidHom.pi fun i => (ρ i).toHomUnits

theorem joint_apply (ρ : Reps J) (h : J.H) (i : Fin (toRR J).t) :
    (joint J ρ h i).val = ρ i h := rfl

/-- The joint action lands in the group `D` of `toRR J`. -/
theorem joint_mem {ρ : Reps J} (hρ : J.RepOK (decFp J.field.p) ρ) (h : J.H) :
    joint J ρ h ∈ (toRR J).grp := by
  obtain ⟨σ, hσ⟩ := h
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    by_cases hjr : j < J.reps.length
    · apply Subgroup.subset_closure
      refine ⟨j, hjr, fun i => ?_⟩
      rw [joint_apply]
      refine (hρ i i.2 j hj x hxl).trans ?_
      rw [List.getD_eq_getElem _ _ (by simpa using hjr), List.getElem_map,
        List.getD_eq_getElem _ _ hjr]
      rfl
    · have h1 : joint J ρ ⟨x, mem_genGroup_of_permRep hl hxl⟩ = 1 := by
        funext i
        apply Units.ext
        rw [joint_apply]
        refine (hρ i i.2 j hj x hxl).trans ?_
        rw [List.getD_eq_default _ _ (by simpa using hjr)]
        rfl
      rw [h1]
      exact (toRR J).grp.one_mem
  | one =>
    have : joint J ρ ⟨1, J.H.one_mem⟩ = 1 := map_one _
    rw [this]
    exact (toRR J).grp.one_mem
  | mul x y hx hy ihx ihy =>
    have : joint J ρ ⟨x * y, J.H.mul_mem hx hy⟩ = joint J ρ ⟨x, hx⟩ * joint J ρ ⟨y, hy⟩ :=
      map_mul (joint J ρ) ⟨x, hx⟩ ⟨y, hy⟩
    rw [this]
    exact (toRR J).grp.mul_mem ihx ihy
  | inv x hx ih =>
    have : joint J ρ ⟨x⁻¹, J.H.inv_mem hx⟩ = (joint J ρ ⟨x, hx⟩)⁻¹ := map_inv (joint J ρ) ⟨x, hx⟩
    rw [this]
    exact (toRR J).grp.inv_mem ih

/-- **The map `κ : H → D`** to the group of `toRR J`. -/
def kap {ρ : Reps J} (hρ : J.RepOK (decFp J.field.p) ρ) : J.H →* (toRR J).grp :=
  (joint J ρ).codRestrict _ (joint_mem J hρ)

theorem kap_apply {ρ : Reps J} (hρ : J.RepOK (decFp J.field.p) ρ) (h : J.H) (i : Fin (toRR J).t) :
    ((kap J hρ h : (toRR J).Amb) i).val = ρ i h := rfl

/-- **The setup promises** (`app:classical-transporter`, `transport:two-reductions-before-solving-matrices`): a valid degree-2 instance over
`F_p` whose data form a valid instance of `family:representation-reduction` (so the group `D`
generated by the representation matrices is a product of stable derived classical groups acting
on its natural modules), and whose cocycle vanishes modulo `P` on the kernel of `H → D` (the
covering kernel has zero pulled-back cocycle). -/
structure Good : Prop where
  valid : J.ValidFp 2
  rr : (toRR J).Valid
  ker : ∀ ρ : Reps J, J.RepOK (decFp J.field.p) ρ → ∀ ch, J.CocycleOK (decFp J.field.p) ρ ch →
    ∀ h : J.H, (∀ i < J.dims.length, ρ i h = 1) → ch h ∈ J.Psp (decFp J.field.p)

/-- **Step C2, the change of origin** (`transport:two-reductions-before-solving-matrices`, `family:embedding-projection-construction`): `b` lies in the
numerator of `E` and `πι(c_g) - (L^E_g b - b)` lies in its denominator for every listed
generator `g` of `H`. -/
def OriginOK (o : ReprRedOut) (b : FVec) : Prop :=
  decVec (decFp J.field.p) o.modE.dim b ∈ (toRR J).numOf o.modE ∧
    ∀ j < J.gens.length,
      (toRR J).matMap o.modE.dim o.modI.dim o.pi
          ((toRR J).matMap o.modI.dim J.D o.iota (decVec (decFp J.field.p) J.D (J.c.getD j []))) -
        ((decMat (decFp J.field.p) o.modE.dim o.modE.dim (o.modE.act.getD j [])).mulVec
            (decVec (decFp J.field.p) o.modE.dim b) - decVec (decFp J.field.p) o.modE.dim b) ∈
        (toRR J).denOf o.modE

/-- The projected point `πι(v) + b` (`quadratic:local-embed`), on lists; the dimension of `v` is
read from its length. -/
def ptE (o : ReprRedOut) (b v : FVec) : FVec :=
  GroupIsoSec.CohomAlg2.vecAddP J.field.p o.modE.dim
    (GroupIsoSec.CohomAlg3.matVecR J.field.p o.modE.dim o.modI.dim o.pi
      (GroupIsoSec.CohomAlg3.matVecR J.field.p o.modI.dim v.length o.iota v)) b

/-- The linear transporter `{h ∈ H : L^E_{κ(h)} X - Y ∈ den E}` in the module `E` of `o`. -/
def transE {ρ : Reps J} (hρ : J.RepOK (decFp J.field.p) ρ) (o : ReprRedOut)
    (ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)) (X Y : FVec) :
    Set (Equiv.Perm (Fin J.m)) :=
  {σ | ∃ h : J.H, h.1 = σ ∧
    ((ρE (kap J hρ h) : GL (Fin o.modE.dim) (ZMod J.field.p)) : Matrix _ _ _).mulVec
        (decVec (decFp J.field.p) o.modE.dim X) - decVec (decFp J.field.p) o.modE.dim Y ∈
      (toRR J).denOf o.modE}

/-- **The answer of Steps C3–C4** (`transport:two-reductions-before-solving-matrices`, `app:classical-transporter`): the complete linear
transporter from `X` to `Y` in `E`, for the action of `H` through `κ`, as a witness and
generators of the stabilizer, together with a straight-line program in the generators of `H`
computing the witness followed by the generators (the format of `Cited.sims71_transporter`). -/
def ProjSpec (o : ReprRedOut) (X Y : FVec) (out : TransOut × SLP) : Prop :=
  ∀ (ρ : Reps J) (hρ : J.RepOK (decFp J.field.p) ρ)
    (ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)),
    (toRR J).PresRep o.modE ρE →
    TransOutSpec J.H (transE J hρ o ρE X Y) out.1 ∧
      ∀ w gs, out.1 = some (w, gs) → PermSLP J.m J.gens out.2 (w :: gs)

/-! ### Encodings -/

/-- Pairs of an instance and an answer of `family:representation-reduction`. -/
abbrev encJO : QTMTInst × ReprRedOut ↪ List Bool := encPair QTMTInst.enc ReprRedOut.enc

/-- The input of the projected step: the classical instance (with its factors, forms and supplied
coordinates), the reduction, and the two points of `E`. -/
abbrev encProjIn : ClassicalQTMTInst × ReprRedOut × FVec × FVec ↪ List Bool :=
  encPair ClassicalQTMTInst.enc
    (encPair ReprRedOut.enc (encPair QTMTInst.encFVec QTMTInst.encFVec))

/-- Transporter answers with a straight-line program. -/
abbrev encProjOut : TransOut × SLP ↪ List Bool := encPair QTMTInst.encOut SLP.enc

/-- The input of the residual step. -/
abbrev encResIn : QTMTInst × ReprRedOut × (TransOut × SLP) ↪ List Bool :=
  encPair QTMTInst.enc (encPair ReprRedOut.enc encProjOut)

end

end GroupIso.Deg2.Cl
