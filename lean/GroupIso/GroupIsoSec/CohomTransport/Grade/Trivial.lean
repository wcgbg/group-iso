import GroupIso.GroupIsoSec.CohomTransport.Grade.Cochain
import GroupIso.GroupIsoSec.CohomTransport.Filtration.Levels
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Coboundaries and the trivial cochains of an instance

For an instance of `group:cohomology-problem` (`CohomTransInst`, `group:problem-and-main-results`), the zero
subspace of `H^j(Q, B)` is represented at the cochain level by `CohomTransInst.Trivial`: the
coboundaries `δu` of `N_B`-valued `(j-1)`-cochains and the `P_B`-valued `j`-cochains. This file
lists spanning sets of it, and of the numerator and denominator `Nsp`, `Psp`, as flattened vectors
(`group:h1-transport`: "We compute cohomology in normalised cochain coordinates. Through degree two
this requires only the differentials through `C^3(Q, B)`").

* `cobdry_cobdry`: `δ ∘ δ = 0`, from Mathlib's complex of inhomogeneous cochains;
  `delta_delta` for instances.
* `deltaL`: the coboundary of a listed `(j-1)`-cochain, from the matrices `L_q` of all `q ∈ Q`;
  `decC_deltaL`.
* `trivial_eq`: `Trivial = δ(C^{j-1}(Q, N_B)) + C^j(Q, P_B)`.
* `trivGens`, `nGens`: spanning lists of `Trivial`, and of `Nsp` and `Psp`
  (`map_trivGens`, `map_nGens`).
* `delta_mem_of_mem_Nsp`: the cochains of `Nsp` are cocycles modulo `P_B`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix

/-! ### `δ ∘ δ = 0` -/

section DD

variable {k G V : Type} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The coboundary `cobdry` is the differential of Mathlib's inhomogeneous cochains. -/
theorem cobdry_eq_d {n : ℕ} (f : (Fin n → G) → V) :
    cobdry (fun g => (ρ g).toAddMonoidHom) f = (inhomogeneousCochains.d (Rep.of ρ) n).hom f := by
  funext g
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_castSucc]
  simp only [cobdry, LinearMap.toAddMonoidHom_coe, add_assoc]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.cast_smul_eq_zsmul k]
    push_cast
    rfl
  · rw [← Int.cast_smul_eq_zsmul k]
    push_cast
    congr 2
    funext t
    simp [Fin.contractNth, Fin.val_last, t.2]

/-- **`δ ∘ δ = 0`.** -/
theorem cobdry_cobdry {n : ℕ} (f : (Fin n → G) → V) :
    cobdry (fun g => (ρ g).toAddMonoidHom) (cobdry (fun g => (ρ g).toAddMonoidHom) f) = 0 := by
  rw [cobdry_eq_d, cobdry_eq_d]
  exact congrArg (fun φ => φ.hom f) (groupCohomology.inhomogeneousCochains.d_comp_d n (Rep.of ρ))

end DD

/-- The two facts about an instance used for its coboundaries: `p` is prime and `j ∈ {1, 2}`. -/
structure PD (I : CohomTransInst) : Prop where
  prime : I.base.p.Prime
  degree_mem : I.j = 1 ∨ I.j = 2

theorem _root_.GroupIso.CohomTransInst.Valid.pd {I : CohomTransInst} (hI : I.Valid) : PD I :=
  ⟨hI.base.prime, hI.degree_mem⟩

section Inst

variable {I : CohomTransInst} (hI : PD I) (hQ : IsGroupTable I.base.Q)
  (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)))

/-- The representation of `Q` on `Z_B`. -/
noncomputable def repZ : (letI := hQ.group; Representation (ZMod I.base.p) (TableGroup I.base.Q) I.Vec) :=
  letI := hQ.group
  { toFun := fun q => Matrix.toLin' (I.LQ hQ ρ q)
    map_one' := by rw [Filt.LQ_one hI.prime]; exact Matrix.toLin'_one
    map_mul' := fun q q' => by rw [Filt.LQ_mul hI.prime]; exact Matrix.toLin'_mul _ _ }

include hI in
/-- **`δ ∘ δ = 0`** for the coboundary of an instance. -/
theorem delta_delta {i : ℕ} (f : (letI := hQ.group; (Fin i → TableGroup I.base.Q) → I.Vec)) :
    I.δ hQ ρ (I.δ hQ ρ f) = 0 := by
  let _ := hQ.group
  exact cobdry_cobdry (repZ hI hQ ρ) f

end Inst

/-! ### Listed coboundaries -/

/-- The coboundary of a listed `(j-1)`-cochain `u`, for `j ∈ {1, 2}`, a table `T` of order `n`,
`L = n^j` values in `F_p^D`, and the matrices `lq` of the action of all elements. -/
def deltaL (p n D j L : ℕ) (T : CayleyTable) (lq : List FMat) (u : List FVec) : List FVec :=
  (List.range L).map fun t =>
    if j = 1 then vecAddP p D (matVecP p D (lq.getD t []) (u.getD 0 [])) (vecNegP p D (u.getD 0 []))
    else vecAddP p D (vecAddP p D (matVecP p D (lq.getD (t / n) []) (u.getD (t % n) []))
      (vecNegP p D (u.getD (T.mulD (t / n) (t % n)) []))) (u.getD (t / n) [])

section DeltaL

variable {p : ℕ} [Fact p.Prime] {D : ℕ} {T : CayleyTable} (hT : IsGroupTable T)
  (Lq : (letI := hT.group; TableGroup T → Matrix (Fin D) (Fin D) (ZMod p))) {lq : List FMat}
  (hlq : ∀ q : TableGroup T, decMat (decFp p) D D (lq.getD q.1 []) = Lq q)

omit [Fact p.Prime] in
theorem decC_zero (u : List FVec) (r : Fin 0 → TableGroup T) :
    decC (T := T) p D u r = decVec (decFp p) D (u.getD 0 []) := rfl

omit [Fact p.Prime] in
theorem decC_one (u : List FVec) (r : Fin 1 → TableGroup T) :
    decC (T := T) p D u r = decVec (decFp p) D (u.getD (Fin.val (n := T.length) (r 0)) []) := by
  simp only [decC]
  rw [cochainIndex_oneT]

include hlq in
/-- **The listed coboundary** decodes to the coboundary. -/
theorem decC_deltaL {j : ℕ} (hj : j = 1 ∨ j = 2) (e : j - 1 + 1 = j) (u : List FVec)
    (q : Fin j → TableGroup T) :
    decC (T := T) p D (deltaL p T.length D j (T.length ^ j) T lq u) q =
      (letI := hT.group; cobdry (fun g => (Matrix.toLin' (Lq g)).toAddMonoidHom)
        (decC (T := T) (i := j - 1) p D u) fun t => q (Fin.cast e t)) := by
  let _ := hT.group
  have hj2 : j ≤ 2 := by omega
  have hidx := cochainIndex_lt' hj2 q
  show decVec (decFp p) D ((deltaL p T.length D j (T.length ^ j) T lq u).getD
    (cochainIndex T.length q) []) = _
  simp only [deltaL]
  rw [getD_map_range _ _ hidx]
  rcases hj with rfl | rfl
  · rw [ite_eq_left rfl, decVec_vecAddP, decVec_vecNegP, decVec_matVecP, cochainIndex_oneT, hlq (q 0)]
    have hc : Fin.cast e 0 = 0 := rfl
    have hs : ∀ F : Fin (1 - 1) → Fin D → ZMod p, ∑ x, F x = 0 :=
      fun F => Finset.sum_eq_zero fun x _ => absurd x.2 (by omega)
    simp only [cobdry, LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, decC_zero, hs, hc,
      add_zero]
    simp only [Nat.reduceSub, zero_add, pow_one, neg_smul, one_smul]
  · have h1 := (q 1).2
    have e1 : (Fin.val (n := T.length) (q 0) * T.length + Fin.val (n := T.length) (q 1)) /
        T.length = Fin.val (n := T.length) (q 0) := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h1, zero_add]
    have e2 : (Fin.val (n := T.length) (q 0) * T.length + Fin.val (n := T.length) (q 1)) %
        T.length = Fin.val (n := T.length) (q 1) := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
    rw [ite_eq_right (by norm_num), decVec_vecAddP, decVec_vecAddP, decVec_vecNegP, decVec_matVecP,
      cochainIndex_twoT, e1, e2, hlq (q 0)]
    have m01 : T.mulD (Fin.val (n := T.length) (q 0)) (Fin.val (n := T.length) (q 1)) =
        Fin.val (n := T.length) (q 0 * q 1) := rfl
    rw [m01]
    have hs : ∀ F : Fin (2 - 1) → Fin D → ZMod p, ∑ x, F x = F 0 := fun F =>
      Finset.sum_eq_single 0 (fun b _ hb => absurd (Fin.ext (by have := b.2; omega)) hb)
        (fun h => absurd (Finset.mem_univ _) h)
    simp only [cobdry, LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, decC_one]
    rw [hs]
    have c0 : Fin.cast e 0 = 0 := rfl
    have c1 : Fin.cast e 1 = 1 := rfl
    have hsucc : (Fin.succ (0 : Fin (2 - 1))) = 1 := rfl
    have hcs : (Fin.castSucc (0 : Fin (2 - 1))) = 0 := rfl
    have hv : ((0 : Fin (2 - 1)) : ℕ) = 0 := rfl
    simp only [hsucc, hcs, c0, c1, hv]
    norm_num
    abel

end DeltaL

/-! ### The trivial cochains -/

/-- Reindexing the arguments of a cochain along `Fin.cast` commutes with the coboundary. -/
theorem cobdry_cast {G V : Type*} [Monoid G] [AddCommGroup V] (L : G → V →+ V) {m m' : ℕ}
    (e : m = m') (F : (Fin m → G) → V) (g : Fin (m' + 1) → G) :
    cobdry L (fun q : Fin m' → G => F fun t => q (Fin.cast e t)) g =
      cobdry L F fun t => g (Fin.cast (congrArg (· + 1) e) t) := by
  subst e
  rfl

section Inst

variable {I : CohomTransInst} (hI : PD I) (hQ : IsGroupTable I.base.Q)
  (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)))

include hI in
theorem j_pos : 1 ≤ I.j := by rcases hI.degree_mem with h | h <;> omega

include hI in
theorem j_le : I.j ≤ 2 := by rcases hI.degree_mem with h | h <;> omega

include hI in
theorem j_sub_le : I.j - 1 ≤ 2 := by have := j_le hI; omega

include hI in
theorem j_sub_add : I.j - 1 + 1 = I.j := by have := j_pos hI; omega

/-- The coboundary of `(j-1)`-cochains, as `j`-cochains. -/
noncomputable def deltaC :
    (letI := hQ.group; ((Fin (I.j - 1) → TableGroup I.base.Q) → I.Vec) →ₗ[ZMod I.base.p]
      I.Cochain hQ) :=
  letI := hQ.group
  LinearMap.funLeft (ZMod I.base.p) I.Vec (fun (q : Fin I.j → TableGroup I.base.Q) t =>
      q (Fin.cast (j_sub_add hI) t)) ∘ₗ
    (inhomogeneousCochains.d (Rep.of (repZ hI hQ ρ)) (I.j - 1)).hom

theorem deltaC_apply (u : (letI := hQ.group; (Fin (I.j - 1) → TableGroup I.base.Q) → I.Vec))
    (q : Fin I.j → TableGroup I.base.Q) :
    deltaC hI hQ ρ u q = I.δ hQ ρ u fun t => q (Fin.cast (j_sub_add hI) t) := by
  let _ := hQ.group
  simp only [deltaC, LinearMap.coe_comp, Function.comp_apply, LinearMap.funLeft_apply]
  rw [← cobdry_eq_d]
  rfl

theorem delta_deltaC (u : (letI := hQ.group; (Fin (I.j - 1) → TableGroup I.base.Q) → I.Vec)) :
    I.δ hQ ρ (deltaC hI hQ ρ u) = 0 := by
  let _ := hQ.group
  funext g
  have h : deltaC hI hQ ρ u = fun q : Fin I.j → TableGroup I.base.Q =>
      I.δ hQ ρ u fun t => q (Fin.cast (j_sub_add hI) t) :=
    funext fun q => deltaC_apply hI hQ ρ u q
  rw [h]
  show cobdry _ _ g = 0
  rw [cobdry_cast]
  have := delta_delta hI hQ ρ u
  exact congrFun this _

/-- **The trivial cochains** are `δ(C^{j-1}(Q, N_B)) + C^j(Q, P_B)`. -/
theorem trivial_eq : I.Trivial hQ ρ =
    (valSub (T := I.base.Q) (i := I.j - 1) I.NBsp).map (deltaC hI hQ ρ) ⊔
      valSub (T := I.base.Q) (i := I.j) I.PBsp := by
  let _ := hQ.group
  rw [CohomTransInst.Trivial, Submodule.span_union]
  congr 1
  · rw [← Submodule.span_eq (valSub (T := I.base.Q) (i := I.j - 1) I.NBsp), ← Submodule.span_image]
    congr 1
    ext f
    constructor
    · rintro ⟨i, e, u, hu, hf⟩
      have hi : i = I.j - 1 := by omega
      subst hi
      refine ⟨u, mem_valSub.2 hu, funext fun q => ?_⟩
      rw [deltaC_apply, hf q]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨I.j - 1, j_sub_add hI, u, mem_valSub.1 hu, fun q => deltaC_apply hI hQ ρ u q⟩
  · rw [← Submodule.span_eq (valSub (T := I.base.Q) (i := I.j) I.PBsp)]
    congr 1
    ext f
    exact mem_valSub.symm

end Inst

/-! ### Spanning lists -/

/-- Spanning listed cochains of the trivial cochains: the coboundaries of the indicator cochains of
`N_B`, then the indicator cochains of `P_B`. -/
def trivGens (p n D j L : ℕ) (T : CayleyTable) (lq : List FMat) (NB PB : List FVec) :
    List (List FVec) :=
  (indGens (if j = 1 then 1 else n) NB).map (deltaL p n D j L T lq) ++ indGens L PB

/-- Spans of decoded listed cochains, as flattened vectors. -/
theorem map_spanVecs_flatC {p : ℕ} [Fact p.Prime] {D i L : ℕ} {T : CayleyTable} (hi : i ≤ 2)
    (hL : L = T.length ^ i) (gs : List (List FVec)) :
    (spanVecs (decFp p) (L * D) (gs.map (flatC D L))).map
        (cochEquiv (T := T) (p := p) (D := D) hi hL).toLinearMap =
      Submodule.span (ZMod p) {f | ∃ g ∈ gs, decC (T := T) p D g = f} := by
  rw [spanVecs, Submodule.map_span]
  congr 1
  ext f
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hv
    exact ⟨g, hg, (cochEquiv_flatC hi hL g).symm⟩
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, ⟨_, List.mem_map_of_mem hg, rfl⟩, cochEquiv_flatC hi hL g⟩

section Gens

variable {I : CohomTransInst} (hI : PD I) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))} {lq : List FMat}
  (hlq : ∀ q : TableGroup I.base.Q, decMat (decFp I.base.p) I.D I.D (lq.getD q.1 []) =
    I.LQ hQ ρ q)
include hI hlq

omit hI hlq in
theorem span_decC_append (gs gs' : List (List FVec)) :
    Submodule.span (ZMod I.base.p) {f | ∃ g ∈ gs ++ gs', decC (T := I.base.Q) (i := I.j)
      I.base.p I.D g = f} =
      Submodule.span (ZMod I.base.p) {f | ∃ g ∈ gs, decC (T := I.base.Q) (i := I.j)
        I.base.p I.D g = f} ⊔
      Submodule.span (ZMod I.base.p) {f | ∃ g ∈ gs', decC (T := I.base.Q) (i := I.j)
        I.base.p I.D g = f} := by
  rw [← Submodule.span_union]
  congr 1
  ext f
  simp only [List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨g, hg | hg, rfl⟩
    · exact Or.inl ⟨g, hg, rfl⟩
    · exact Or.inr ⟨g, hg, rfl⟩
  · rintro (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact ⟨g, Or.inl hg, rfl⟩
    · exact ⟨g, Or.inr hg, rfl⟩

/-- **The listed generators span the trivial cochains.** -/
theorem span_trivGens :
    Submodule.span (ZMod I.base.p) {f | ∃ g ∈ trivGens I.base.p I.base.Q.length I.D I.j
      (I.base.Q.length ^ I.j) I.base.Q lq I.NB I.PB,
        decC (T := I.base.Q) (i := I.j) I.base.p I.D g = f} = I.Trivial hQ ρ := by
  let _ := hQ.group
  have : Fact I.base.p.Prime := ⟨hI.prime⟩
  rw [trivGens, span_decC_append, trivial_eq hI hQ ρ]
  congr 1
  · have hL : (if I.j = 1 then 1 else I.base.Q.length) = I.base.Q.length ^ (I.j - 1) := by
      rcases hI.degree_mem with h | h <;> simp [h]
    rw [show I.NBsp = spanVecs (decFp I.base.p) I.D I.NB from rfl,
      ← span_indGens (j_sub_le hI) hL, Submodule.map_span]
    congr 1
    ext f
    constructor
    · rintro ⟨g', hg', rfl⟩
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hg'
      refine ⟨_, ⟨g, hg, rfl⟩, funext fun q => ?_⟩
      rw [deltaC_apply, decC_deltaL hQ (I.LQ hQ ρ) hlq hI.degree_mem (j_sub_add hI)]
      rfl
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨_, List.mem_map_of_mem hg, funext fun q => ?_⟩
      rw [deltaC_apply, decC_deltaL hQ (I.LQ hQ ρ) hlq hI.degree_mem (j_sub_add hI)]
      rfl
  · rw [span_indGens (j_le hI) rfl]
    rfl

/-- **Spanning lists of the numerator and the denominator.** -/
theorem span_nGens (fs : List (List FVec)) :
    Submodule.span (ZMod I.base.p) {f | ∃ g ∈ fs ++ trivGens I.base.p I.base.Q.length I.D I.j
      (I.base.Q.length ^ I.j) I.base.Q lq I.NB I.PB,
        decC (T := I.base.Q) (i := I.j) I.base.p I.D g = f} =
      Submodule.span (ZMod I.base.p) {f | ∃ g ∈ fs, I.decCochain hQ g = f} ⊔ I.Trivial hQ ρ := by
  rw [span_decC_append, span_trivGens hI hlq]
  rfl

end Gens

end GroupIso.GroupIsoSec.CohomAlg3
