import GroupIso.MatrixGroup.Alg.LayerComp

/-!
# `app:matrix-layer`: the centre and the simple central quotient of a quasisimple group

`app:matrix-layer` ("Its centre and central quotient are then obtained by the same
normal-subgroup operations"), with the operations of `app:matrix-operations`. Given generators of a quasisimple `Q ≤ GL(d, p)`, `quotAlg` returns:

1. generators of `Z(Q) = C_Q(Q)`, the centraliser of the normal subgroup `Q` of `Q`
   (`cenM`, `Cited.kl90_centralizer`), evaluated on the listed matrices;
2. a permutation representation of `Q` with kernel `Z(Q)`, of degree `p^d`: the action of `Q` on
   the orbits of `Z(Q)` on the `p^d` vectors. Each orbit is represented by its least point
   (`orbRep`: the first point `v` with a nonempty transporter `Trans_{Z(Q)}(u, v)`,
   `Cited.sims71_transporter`); `Q` permutes the orbit
   representatives and fixes the other points (`actRep`).

`quotAlg_spec`: the kernel of the action on `Z(Q)`-orbits contains `Z(Q)`; it is normal, and it is
not `Q`, since otherwise every element of `Q` would move each vector within its `Z(Q)`-orbit and
`Q` would be commutative; so it is central (`IsQuasisimple.le_center_of_normal`).

The paper represents `Q/Z(Q)` in the quotient-group model of Kantor–Luks; the specification
`LayerSpec.quotient` asks for an explicit permutation representation, and the action on the
`Z(Q)`-orbits gives one of degree at most `p^d` by elementary means.
-/

namespace GroupIso.MatrixGroup.W3Layer

open Turing.MultiTapeTM GroupIso.MatrixGroup.LCLinks GroupIso.GroupIsoSec.ModAlg

/-! ### The algorithm -/

/-- The representative of the orbit of `u` under the listed group `Z`: the least point `v` of
the orbit, the first point of `0, …, m - 1` with a nonempty transporter `Trans_Z(u, v)`. -/
def orbRep (tr : PermGrp × ℕ × ℕ → TransOut × SLP) (Z : PermGrp) (u : ℕ) : ℕ :=
  ((List.range Z.m).filter fun v => (tr (Z, u, v)).1.isSome).headD u

/-- The table of orbit representatives. -/
def repTable (tr : PermGrp × ℕ × ℕ → TransOut × SLP) (Z : PermGrp) : List ℕ :=
  (List.range Z.m).map (orbRep tr Z)

/-- The induced action of a listed permutation `σ` on the orbit representatives (other points are
fixed). -/
def actRep (m : ℕ) (reps σ : List ℕ) : List ℕ :=
  (List.range m).map fun u => if reps.getD u 0 = u then reps.getD (σ.getD u 0) 0 else u

/-- **The centre and the simple central quotient**, given the cited operations. -/
def quotAlg (cen : QuotGrp × List (List ℕ) → ElemsOut) (tr : PermGrp × ℕ × ℕ → TransOut × SLP)
    (I : MatGrpInst) : List FMat × ℕ × List (List ℕ) :=
  (ev (I.p, I.d, I.budget) I.gens
      (cen (qg (I.p, I.d, I.budget) I.gens, toP (I.p, I.d, I.budget) I.gens)).2,
    deg (I.p, I.d, I.budget),
    (toP (I.p, I.d, I.budget) I.gens).map (actRep (deg (I.p, I.d, I.budget))
      (repTable tr ⟨deg (I.p, I.d, I.budget),
        (cen (qg (I.p, I.d, I.budget) I.gens, toP (I.p, I.d, I.budget) I.gens)).1⟩)))

/-- The specification of `Cited.sims71_transporter`. -/
def TransSpecA (tr : PermGrp × ℕ × ℕ → TransOut × SLP) : Prop :=
  ∀ (I : PermGrp) (u v : ℕ) (hu : u < I.m) (hv : v < I.m), I.Valid →
    I.TransSpec ⟨u, hu⟩ ⟨v, hv⟩ (tr (I, u, v))

/-! ### Orbit representatives -/

section Orbits

variable {m : ℕ} {Zp : Subgroup (Equiv.Perm (Fin m))} {tr : PermGrp × ℕ × ℕ → TransOut × SLP}
  {Z : PermGrp}

/-- The orbit relation of `Zp`. -/
def SameOrb (Zp : Subgroup (Equiv.Perm (Fin m))) (u v : Fin m) : Prop := ∃ z ∈ Zp, z u = v

theorem mem_filt_iff (htr : TransSpecA tr) (hZ : Z.Valid) (hm : Z.m = m) (hG : HEq Z.G Zp)
    (u : Fin m) (v : ℕ) :
    v ∈ (List.range Z.m).filter (fun w => (tr (Z, u, w)).1.isSome) ↔
      ∃ w : Fin m, (w : ℕ) = v ∧ SameOrb Zp u w := by
  subst hm
  cases hG
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨hv, hs⟩
    have hspec := (htr Z u v u.2 hv hZ).1
    cases h : (tr (Z, u, v)).1 with
    | none => rw [h] at hs; simp at hs
    | some val =>
      obtain ⟨w, gs⟩ := val
      rw [h] at hspec
      obtain ⟨w', -, hw'H, hw'T, -⟩ := hspec
      exact ⟨⟨v, hv⟩, rfl, w', hw'H, hw'T⟩
  · rintro ⟨w, rfl, g, hg, hgu⟩
    refine ⟨w.2, ?_⟩
    have hspec := (htr Z u w u.2 w.2 hZ).1
    cases h : (tr (Z, u, w)).1 with
    | none =>
      rw [h] at hspec
      exact absurd hgu (hspec g hg)
    | some val => rfl

theorem sameOrb_refl (u : Fin m) : SameOrb Zp u u := ⟨1, Zp.one_mem, rfl⟩

theorem sameOrb_symm {u v : Fin m} (h : SameOrb Zp u v) : SameOrb Zp v u := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨z⁻¹, Zp.inv_mem hz, by simp⟩

theorem sameOrb_trans {u v w : Fin m} (h : SameOrb Zp u v) (h' : SameOrb Zp v w) :
    SameOrb Zp u w := by
  obtain ⟨z, hz, rfl⟩ := h
  obtain ⟨z', hz', rfl⟩ := h'
  exact ⟨z' * z, Zp.mul_mem hz' hz, rfl⟩

variable (htr : TransSpecA tr) (hZ : Z.Valid) (hm : Z.m = m) (hG : HEq Z.G Zp)
include htr hZ hm hG

theorem orbRep_spec (u : Fin m) :
    ∃ w : Fin m, (w : ℕ) = orbRep tr Z u ∧ SameOrb Zp u w := by
  have hu : (u : ℕ) ∈ (List.range Z.m).filter fun v => (tr (Z, u, v)).1.isSome :=
    (mem_filt_iff htr hZ hm hG u u).2 ⟨u, rfl, sameOrb_refl u⟩
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
  have ha : a ∈ (List.range Z.m).filter fun v => (tr (Z, u, v)).1.isSome := by
    rw [hal]; exact List.mem_cons_self
  rw [orbRep, hal, List.headD_cons]
  exact (mem_filt_iff htr hZ hm hG u a).1 ha

theorem orbRep_eq {u v : Fin m} (h : SameOrb Zp u v) : orbRep tr Z u = orbRep tr Z v := by
  have hfilt : ((List.range Z.m).filter fun w => (tr (Z, u, w)).1.isSome) =
      (List.range Z.m).filter fun w => (tr (Z, v, w)).1.isSome := by
    apply List.filter_congr
    intro w hw
    have h1 := mem_filt_iff htr hZ hm hG u w
    have h2 := mem_filt_iff htr hZ hm hG v w
    rw [List.mem_filter] at h1 h2
    rw [Bool.eq_iff_iff]
    constructor
    · intro hs
      obtain ⟨x, hx, hux⟩ := h1.1 ⟨hw, hs⟩
      exact (h2.2 ⟨x, hx, sameOrb_trans (sameOrb_symm h) hux⟩).2
    · intro hs
      obtain ⟨x, hx, hvx⟩ := h2.1 ⟨hw, hs⟩
      exact (h1.2 ⟨x, hx, sameOrb_trans h hvx⟩).2
  have hu : (u : ℕ) ∈ (List.range Z.m).filter fun w => (tr (Z, u, w)).1.isSome :=
    (mem_filt_iff htr hZ hm hG u u).2 ⟨u, rfl, sameOrb_refl u⟩
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hu)
  rw [orbRep, orbRep, ← hfilt, hal, List.headD_cons, List.headD_cons]

/-- The representative map on `Fin m`. -/
noncomputable def repF (u : Fin m) : Fin m :=
  (orbRep_spec htr hZ hm hG u).choose

theorem repF_val (u : Fin m) : (repF htr hZ hm hG u : ℕ) = orbRep tr Z u :=
  (orbRep_spec htr hZ hm hG u).choose_spec.1

theorem repF_same (u : Fin m) : SameOrb Zp u (repF htr hZ hm hG u) :=
  (orbRep_spec htr hZ hm hG u).choose_spec.2

theorem repF_eq {u v : Fin m} (h : SameOrb Zp u v) :
    repF htr hZ hm hG u = repF htr hZ hm hG v :=
  Fin.ext (by rw [repF_val, repF_val, orbRep_eq htr hZ hm hG h])

theorem repF_idem (u : Fin m) : repF htr hZ hm hG (repF htr hZ hm hG u) = repF htr hZ hm hG u :=
  (repF_eq htr hZ hm hG (repF_same htr hZ hm hG u)).symm

theorem repTable_getD (u : Fin m) : (repTable tr Z).getD u 0 = repF htr hZ hm hG u := by
  rw [repF_val, repTable, List.getD_eq_getElem _ _ (by simp [hm]), List.getElem_map,
    List.getElem_range]

end Orbits

/-! ### The action on orbits -/

section Action

variable {m : ℕ} {Γ : Type*} [Group Γ] {H : Subgroup Γ} {ψ : Γ →* Equiv.Perm (Fin m)}
  {Zc : Subgroup Γ} (R : Fin m → Fin m)
  (hR : ∀ u, SameOrb (Zc.map ψ) u (R u))
  (hReq : ∀ {u v}, SameOrb (Zc.map ψ) u v → R u = R v)
  (hZc : ∀ z ∈ Zc, z ∈ H ∧ ∀ g ∈ H, g * z = z * g)

/-- The induced action of `g` on the representatives. -/
def actF (g : Γ) (u : Fin m) : Fin m := if R u = u then R (ψ g u) else u

include hR hReq hZc

omit hZc in
theorem R_idem (u : Fin m) : R (R u) = R u := (hReq (hR u)).symm

theorem R_act {g : Γ} (hg : g ∈ H) (u : Fin m) : R (ψ g (R u)) = R (ψ g u) := by
  obtain ⟨_, ⟨z, hz, rfl⟩, hzu⟩ := hR u
  rw [← hzu]
  apply hReq
  refine ⟨ψ z⁻¹, ⟨z⁻¹, Zc.inv_mem hz, rfl⟩, ?_⟩
  have e : z⁻¹ * g * z = g := by
    rw [mul_assoc, (hZc z hz).2 g hg, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, e]

theorem actF_mul {g h : Γ} (hg : g ∈ H) (u : Fin m) :
    actF R (ψ := ψ) (g * h) u = actF R (ψ := ψ) g (actF R (ψ := ψ) h u) := by
  unfold actF
  by_cases hu : R u = u
  · rw [ite_eq_left hu, ite_eq_left hu, ite_eq_left (R_idem R hR hReq _), R_act R hR hReq hZc hg, map_mul,
      Equiv.Perm.mul_apply]
  · rw [ite_eq_right hu, ite_eq_right hu, ite_eq_right hu]

omit hR hReq hZc in
theorem actF_one (u : Fin m) : actF R (ψ := ψ) 1 u = u := by
  unfold actF
  split_ifs with hu
  · rw [map_one, Equiv.Perm.one_apply, hu]
  · rfl

/-- The action of `H` on the orbit representatives. -/
def actHom : H →* Equiv.Perm (Fin m) where
  toFun g :=
    { toFun := actF R (ψ := ψ) g
      invFun := actF R (ψ := ψ) (g⁻¹ : H)
      left_inv := fun u => by
        rw [← actF_mul R hR hReq hZc (g⁻¹ : H).2]
        simp [actF_one R]
      right_inv := fun u => by
        rw [← actF_mul R hR hReq hZc g.2]
        simp [actF_one R] }
  map_one' := by
    ext u
    simp [actF_one R]
  map_mul' g h := by
    ext u
    simp only [Subgroup.coe_mul, Equiv.coe_fn_mk, Equiv.Perm.mul_apply]
    rw [actF_mul R hR hReq hZc g.2]

theorem actHom_apply (g : H) (u : Fin m) :
    actHom R hR hReq hZc g u = actF R (ψ := ψ) g u := rfl

/-- **Elements of the centre act trivially.** -/
theorem actHom_center {g : H} (hg : (g : Γ) ∈ Zc) : actHom R hR hReq hZc g = 1 := by
  ext u
  rw [actHom_apply, Equiv.Perm.one_apply, actF]
  split_ifs with hu
  · rw [← hReq ⟨ψ g, ⟨g, hg, rfl⟩, rfl⟩, hu]
  · rfl

/-- **The kernel moves points within their orbits.** -/
theorem actHom_ker_orb {g : H} (hg : actHom R hR hReq hZc g = 1) (u : Fin m) :
    ∃ z ∈ Zc, ψ g u = ψ z u := by
  obtain ⟨_, ⟨z0, hz0, rfl⟩, hz0u⟩ := hR u
  have h1 : R (ψ g (R u)) = R u := by
    have := congrArg (fun σ : Equiv.Perm (Fin m) => σ (R u)) hg
    simp only [actHom_apply, Equiv.Perm.one_apply, actF, ite_eq_left (R_idem R hR hReq u)] at this
    exact this
  obtain ⟨_, ⟨z1, hz1, rfl⟩, hz1u⟩ := hR (ψ g (R u))
  rw [h1, ← hz0u] at hz1u
  -- `ψ z1 (ψ g (ψ z0 u)) = ψ z0 u`
  have hcomm0 := (hZc z0 hz0).2 g g.2
  have hcomm1 : z1 * z0 = z0 * z1 := ((hZc z1 hz1).2 z0 (hZc z0 hz0).1).symm
  have key : z0 * (z1 * g) = z1 * (g * z0) := by
    calc z0 * (z1 * g) = (z0 * z1) * g := (mul_assoc ..).symm
      _ = (z1 * z0) * g := by rw [hcomm1]
      _ = z1 * (z0 * g) := mul_assoc ..
      _ = z1 * (g * z0) := by rw [hcomm0]
  have e : ψ z0 (ψ (z1 * g) u) = ψ z0 u := by
    have := congrArg (fun x => ψ x u) key
    simp only [map_mul, Equiv.Perm.mul_apply] at this
    rw [map_mul, Equiv.Perm.mul_apply, this, hz1u]
  have e2 := (ψ z0).injective e
  rw [map_mul, Equiv.Perm.mul_apply] at e2
  refine ⟨z1⁻¹, Zc.inv_mem hz1, ?_⟩
  calc ψ g u = ψ z1⁻¹ (ψ z1 (ψ g u)) := by simp
    _ = ψ z1⁻¹ u := by rw [e2]

end Action

/-! ### Correctness -/

section Spec

variable {p : ℕ} [Fact p.Prime] {d b : ℕ}

/-- The listed generators of `C_X(Y)` as permutations generate its image. -/
theorem cen_perms (hb : p ^ d ≤ b) {cen : QuotGrp × List (List ℕ) → ElemsOut}
    (hcen : CenSpecA cen) {H : Subgroup (GLin (ZMod p) (Vec p d))} {xs ys : List FMat}
    (hx : LiftsOK p d H xs) (hy : LiftsOK p d H ys) (hle : matGroup p d ys ≤ matGroup p d xs)
    (hn : NormalIn (matGroup p d xs) (matGroup p d ys)) :
    PermsOK (deg (p, d, b)) (cen (qg (p, d, b) xs, toP (p, d, b) ys)).1 ∧
      genGroup (deg (p, d, b)) (cen (qg (p, d, b) xs, toP (p, d, b) ys)).1 =
        (matGroup p d (cenM cen (p, d, b) (xs, ys))).map (vecHom hb) := by
  obtain ⟨es, hes, -⟩ := exists_forall₂_lifts hx
  obtain ⟨fs, hfs, -⟩ := exists_forall₂_lifts hy
  set I := qg (p, d, b) xs with hI
  have hRepsOK : I.RepsOK (toP (p, d, b) ys) := by
    refine ⟨toP_permsOK hb hfs, fun l hl => ?_⟩
    obtain ⟨σ, hσ, hlσ⟩ := forall₂_mem_left (toP_rep hb hfs) hl
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hσ
    rw [decPerm_eq hlσ, qg_G hb hes]
    refine ⟨y, hle ?_, rfl⟩
    rw [matGroup_eq_closure hfs]
    exact Subgroup.subset_closure hy'
  have hNorm : NormalIn I.G (I.preL (toP (p, d, b) ys)) := by
    rw [qg_G hb hes, qg_preL hb hfs]
    exact (normalIn_map_iff (vecHom_injective hb)).2 hn
  obtain ⟨⟨-, hs, hrep, heval⟩, -⟩ := hcen I _ (qg_valid hb hes) hRepsOK hNorm
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨σ, -, hσ⟩ := forall₂_mem_left hrep hl
    exact ⟨σ, hσ⟩
  · rw [cenM, matGroup_ev hes, MonoidHom.map_closure, genGroup]
    have hdec : (qg (p, d, b) xs).gens.map (decPerm (qg (p, d, b) xs).m) = es.map (vecHom hb) :=
      toP_dec hb hes
    rw [hdec, SLP.eval_map] at heval
    congr 1
    ext σ
    constructor
    · rintro ⟨l, hl, hlσ⟩
      obtain ⟨τ, hτ, hlτ⟩ := forall₂_mem_left hrep hl
      rw [hlσ.unique hlτ, ← heval] at *
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hτ
      exact ⟨e, he, rfl⟩
    · rintro ⟨e, he, rfl⟩
      have : vecHom hb e ∈ hs := by rw [← heval]; exact List.mem_map_of_mem he
      obtain ⟨l, hl, hlσ⟩ := forall₂_mem_right hrep this
      exact ⟨l, hl, hlσ⟩

theorem cent_self_eq (H : Subgroup (GLin (ZMod p) (Vec p d))) :
    cent H H = (Subgroup.center H).map H.subtype := by
  ext x
  rw [mem_cent]
  constructor
  · rintro ⟨hx, hc⟩
    refine ⟨⟨x, hx⟩, Subgroup.mem_center_iff.2 fun y => Subtype.ext (hc y y.2), rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, fun n hn => congrArg Subtype.val (Subgroup.mem_center_iff.1 hy ⟨n, hn⟩)⟩

/-- **Correctness of `quotAlg`**: generators of `Z(Q)` and a permutation representation of `Q`
with kernel `Z(Q)`. -/
theorem quotAlg_spec {cen : QuotGrp × List (List ℕ) → ElemsOut} (hcen : CenSpecA cen)
    {tr : PermGrp × ℕ × ℕ → TransOut × SLP} (htr : TransSpecA tr) (I : MatGrpInst) (hI : I.Valid)
    (hq : IsQuasisimple I.H) :
    LiftsOK I.p I.d I.H (quotAlg cen tr I).1 ∧
      matGroup I.p I.d (quotAlg cen tr I).1 = (Subgroup.center I.H).map I.H.subtype ∧
      ∃ φ : I.H →* Equiv.Perm (Fin (quotAlg cen tr I).2.1), φ.ker = Subgroup.center I.H ∧
        ∀ j (hj : j < I.gens.length) (g : I.H),
          ((g : GLin (ZMod I.p) (Vec I.p I.d)) : Vec I.p I.d →ₗ[ZMod I.p] Vec I.p I.d) =
            matLin I.p I.d I.gens[j] →
          PermRep (quotAlg cen tr I).2.1 ((quotAlg cen tr I).2.2.getD j []) (φ g) := by
  have : Fact I.p.Prime := ⟨hI.prime⟩
  have hb : I.p ^ I.d ≤ I.budget := hI.budget
  have hgens := liftsOK_gens I hI
  obtain ⟨es, hes, -⟩ := exists_forall₂_lifts hgens
  have hH : matGroup I.p I.d I.gens = I.H := rfl
  obtain ⟨hZl, hZeq0⟩ := cenM_spec hb hcen hgens hgens le_rfl (normalIn_self _)
  obtain ⟨hZok, hZG⟩ := cen_perms hb hcen hgens hgens le_rfl (normalIn_self _)
  rw [hH] at hZeq0
  have hZeq := hZeq0.trans (cent_self_eq _)
  refine ⟨hZl, hZeq, ?_⟩
  -- the orbit data
  set c : Ctx := (I.p, I.d, I.budget) with hc
  set m := deg c with hm
  set Zc := cent I.H I.H with hZc_def
  set oz := cen (qg c I.gens, toP c I.gens) with hoz
  set Z : PermGrp := ⟨m, oz.1⟩ with hZ
  set ψ := vecHom (p := I.p) (d := I.d) hb with hψ
  have hZv : Z.Valid := hZok
  have hZG' : HEq Z.G (Zc.map ψ) := by
    apply heq_of_eq
    show genGroup m oz.1 = _
    rw [hZG, hZeq0]
  let R := repF htr hZv rfl hZG'
  have hR : ∀ u, SameOrb (Zc.map ψ) u (R u) := repF_same htr hZv rfl hZG'
  have hReq : ∀ {u v}, SameOrb (Zc.map ψ) u v → R u = R v := repF_eq htr hZv rfl hZG'
  have hZcH : ∀ z ∈ Zc, z ∈ I.H ∧ ∀ g ∈ I.H, g * z = z * g :=
    fun z hz => ⟨(mem_cent.1 hz).1, fun g hg => (mem_cent.1 hz).2 g hg⟩
  refine ⟨actHom R hR hReq hZcH, le_antisymm ?_ ?_, ?_⟩
  · -- the kernel is central
    refine hq.le_center_of_normal (MonoidHom.normal_ker _) fun htop => ?_
    obtain ⟨x, hx, y, hy, hxy⟩ := hq.exists_ne_comm
    apply hxy
    apply vecHom_injective hb
    refine Equiv.ext fun u => ?_
    have hker : ∀ g : I.H, ∃ z ∈ Zc, ψ g u = ψ z u := fun g =>
      actHom_ker_orb R hR hReq hZcH (htop ▸ Subgroup.mem_top g : g ∈ (actHom R hR hReq hZcH).ker) u
    obtain ⟨zx, hzx, ex⟩ := hker ⟨x, hx⟩
    obtain ⟨zy, hzy, ey⟩ := hker ⟨y, hy⟩
    simp only at ex ey
    show ψ (x * y) u = ψ (y * x) u
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ey, ex,
      ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul,
      (hZcH zy hzy).2 x hx, (hZcH zx hzx).2 y hy, map_mul, map_mul, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, ex, ey, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul,
      ← map_mul, (hZcH zx hzx).2 zy (hZcH zy hzy).1]
  · intro g hg
    rw [MonoidHom.mem_ker]
    apply actHom_center
    rw [hZc_def, cent_self_eq]
    exact ⟨g, hg, rfl⟩
  · intro j hj g hgj
    have hlift : IsLift I.p I.d I.gens[j] (g : GLin (ZMod I.p) (Vec I.p I.d)) := hgj.symm
    have hσ := vecPermL_rep hb hlift
    show PermRep m (((toP c I.gens).map (actRep m (repTable tr Z))).getD j []) _
    rw [List.getD_eq_getElem _ _ (by simpa [toP] using hj), List.getElem_map]
    have hj' : (toP c I.gens)[j]'(by simpa [toP] using hj) =
        vecPermL I.p I.d I.budget I.gens[j] := by
      simp only [toP, List.getElem_map]
      rfl
    rw [hj']
    refine ⟨by simp [actRep], fun u => ?_⟩
    rw [actRep, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
      repTable_getD htr hZv rfl hZG' u]
    have hgu : (vecPermL I.p I.d I.budget I.gens[j]).getD u 0 = (ψ g u : ℕ) := hσ.2 u
    rw [hgu, repTable_getD htr hZv rfl hZG' (ψ g u)]
    show _ = ((actF R (ψ := ψ) (g : GLin (ZMod I.p) (Vec I.p I.d)) u : Fin _) : ℕ)
    unfold actF
    by_cases hu : repF htr hZv rfl hZG' u = u
    · rw [ite_eq_left (congrArg Fin.val hu), ite_eq_left hu]
    · rw [ite_eq_right (fun h => hu (Fin.ext h)), ite_eq_right hu]

end Spec

end GroupIso.MatrixGroup.W3Layer
