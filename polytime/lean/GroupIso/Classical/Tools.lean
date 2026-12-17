import GroupIso.Classical.Basic
import GroupIso.Classical.Duality
import GroupIso.Cited.Textbook.Taylor92
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.GroupTheory.Index

/-!
# Basic tools for classical-group representations

`family:preliminaries` with proofs in Appendix C.1 (`app:classical-preliminaries`):

* **`family:joint-enveloping-splitting`** (proof of `family:joint-enveloping-splitting`):
  `family_joint_enveloping_splitting`.
* **`family:cogenerator`** (proof of `family:cogenerator`): `family_cogenerator`, from the duality facts
  of `family:cogenerators` (`cogenerator_of_embeds_injectives`, `Duality.lean`). The computation of
  the basis and of `A` by linear algebra is part of `family_representation_reduction`
  (`Algorithms.lean`).
* **`family:affine-projection`** (proof of `family:affine-projection`): `family_affine_projection`, the
  mathematical core: the change of origin `b`, the equivariant map `ψ`, and the decomposition of
  the complete affine transporter into a complete linear transporter in `E` and a complete affine
  transporter in `ker π` under the returned stabilizer.
* **`family:scalar-shifts`** (proof of `family:scalar-shifts`): `family_scalar_shifts` (the counting
  statements); the algorithm is `family_scalar_shifts_alg` in `Algorithms.lean`.
* **`family:classical-characters`** (proof of `family:classical-characters`): `family_classical_characters`
  (the character kernels and the index bound); the algorithm is `family_classical_characters_alg`
  in `Algorithms.lean`.
-/

namespace GroupIso.Classical

open Matrix

/-! ## `family:joint-enveloping-splitting` -/

section SplittingAux

variable {F G : Type*} [Field F] [Group G]
variable {V V' V'' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup V'] [Module F V']
  [AddCommGroup V''] [Module F V'']

/-- `P ≤ N`, both invariant. -/
private def InvPair (ρ : Representation F G V) (N P : Submodule F V) : Prop :=
  P ≤ N ∧ (∀ g, ∀ x ∈ N, ρ g x ∈ N) ∧ ∀ g, ∀ x ∈ P, ρ g x ∈ P

private theorem invPair_of_simple {ρ : Representation F G V} {N P : Submodule F V}
    (h : IsSimpleSubquot ρ N P) : InvPair ρ N P :=
  ⟨h.le.le, h.invN, h.invP⟩

/-- Subquotient isomorphisms are symmetric. -/
private theorem sqi_symm {ρ : Representation F G V} {ρ' : Representation F G V'}
    {N P : Submodule F V} {N' P' : Submodule F V'} (hA : InvPair ρ N P) (hB : InvPair ρ' N' P')
    (h : SubquotIso ρ N P ρ' N' P') : SubquotIso ρ' N' P' ρ N P := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  set P'' : Submodule F N' := P'.comap N'.subtype
  let ψ : N →ₗ[F] N' := (f ∘ₗ N.subtype).codRestrict N' (fun x => h1 x x.2)
  have hψ : ∀ z, (ψ z : V') = f z := fun _ => rfl
  let φ : N →ₗ[F] N' ⧸ P'' := P''.mkQ ∘ₗ ψ
  have hφ : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective P'' z
    obtain ⟨x, hx, hxy⟩ := h3 y y.2
    refine ⟨⟨x, hx⟩, ?_⟩
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simpa [P'', hψ] using hxy
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective φ hφ
  obtain ⟨g', hg'⟩ := LinearMap.exists_extend (N.subtype ∘ₗ s ∘ₗ P''.mkQ)
  have key : ∀ y ∈ N', g' y ∈ N ∧ f (g' y) - y ∈ P' := by
    intro y hy
    have e : g' y = (s (P''.mkQ ⟨y, hy⟩) : V) := by
      simpa using LinearMap.congr_fun hg' ⟨y, hy⟩
    refine ⟨by rw [e]; exact (s _).2, ?_⟩
    have := LinearMap.congr_fun hs (P''.mkQ ⟨y, hy⟩)
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
      Submodule.mkQ_apply] at this
    rw [Submodule.Quotient.eq] at this
    rw [e]; simpa [P'', hψ] using this
  have hfP : ∀ x ∈ P, f x ∈ P' := fun x hx => (h2 x (hA.1 hx)).2 hx
  refine ⟨g', fun y hy => (key y hy).1, fun y hy => ⟨fun hgy => ?_, fun hyP => ?_⟩,
    fun x hx => ?_, fun g y hy => ?_⟩
  · simpa using P'.sub_mem (hfP _ hgy) (key y hy).2
  · refine (h2 _ (key y hy).1).1 ?_
    simpa using P'.add_mem (key y hy).2 hyP
  · refine ⟨f x, h1 x hx, (h2 _ (N.sub_mem (key _ (h1 x hx)).1 hx)).1 ?_⟩
    rw [map_sub]; exact (key _ (h1 x hx)).2
  · have hρy : ρ' g y ∈ N' := hB.2.1 g y hy
    have hmem : g' (ρ' g y) - ρ g (g' y) ∈ N :=
      N.sub_mem (key _ hρy).1 (hA.2.1 g _ (key y hy).1)
    refine (h2 _ hmem).1 ?_
    have e1 := (key _ hρy).2
    have e2 := h4 g (g' y) (key y hy).1
    have e3 := hB.2.2 g _ (key y hy).2
    rw [map_sub] at e3 ⊢
    have := P'.sub_mem (P'.sub_mem e1 e2) e3
    convert this using 1; abel

/-- Subquotient isomorphisms compose. -/
private theorem sqi_trans {ρ : Representation F G V} {ρ' : Representation F G V'}
    {ρ'' : Representation F G V''} {N P : Submodule F V} {N' P' : Submodule F V'}
    {N'' P'' : Submodule F V''} (hB : P' ≤ N') (h : SubquotIso ρ N P ρ' N' P')
    (h' : SubquotIso ρ' N' P' ρ'' N'' P'') : SubquotIso ρ N P ρ'' N'' P'' := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  obtain ⟨f', h1', h2', h3', h4'⟩ := h'
  refine ⟨f' ∘ₗ f, fun x hx => h1' _ (h1 x hx), fun x hx => ?_, fun z hz => ?_,
    fun g x hx => ?_⟩
  · simp only [LinearMap.comp_apply]; rw [h2' _ (h1 x hx), h2 x hx]
  · obtain ⟨y, hy, hyz⟩ := h3' z hz
    obtain ⟨x, hx, hxy⟩ := h3 y hy
    refine ⟨x, hx, ?_⟩
    have e := (h2' _ (hB hxy)).2 hxy
    rw [map_sub] at e
    simp only [LinearMap.comp_apply]
    convert P''.add_mem e hyz using 1; abel
  · simp only [LinearMap.comp_apply]
    have e1 := (h2' _ (hB (h4 g x hx))).2 (h4 g x hx)
    have e2 := h4' g (f x) (h1 x hx)
    rw [map_sub] at e1
    convert P''.add_mem e1 e2 using 1; abel

/-- Simplicity transfers along a subquotient isomorphism. -/
private theorem simple_of_sqi {ρ : Representation F G V} {ρ' : Representation F G V'}
    {N P : Submodule F V} {N' P' : Submodule F V'} (hA : IsSimpleSubquot ρ N P)
    (hB : InvPair ρ' N' P') (h : SubquotIso ρ N P ρ' N' P') : IsSimpleSubquot ρ' N' P' := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  refine ⟨lt_of_le_of_ne hB.1 fun he => ?_, hB.2.1, hB.2.2, fun X hPX hXN hX => ?_⟩
  · refine hA.le.not_ge fun x hx => (h2 x hx).1 ?_
    rw [he]; exact h1 x hx
  have hZinv : ∀ g, ∀ x ∈ N ⊓ X.comap f, ρ g x ∈ N ⊓ X.comap f := by
    intro g x hx
    refine ⟨hA.invN g x hx.1, ?_⟩
    show f (ρ g x) ∈ X
    have := X.add_mem (hPX (h4 g x hx.1)) (hX g _ hx.2)
    simpa using this
  rcases hA.simple (N ⊓ X.comap f)
      (le_inf hA.le.le fun x hx => hPX ((h2 x (hA.le.le hx)).2 hx)) inf_le_left hZinv with
    hZ | hZ
  · left
    refine le_antisymm (fun y hy => ?_) hPX
    obtain ⟨x, hx, hxy⟩ := h3 y (hXN hy)
    have hfx : f x ∈ X := by simpa using X.add_mem (hPX hxy) hy
    have hxP : x ∈ P := by rw [← hZ]; exact ⟨hx, hfx⟩
    simpa using P'.sub_mem ((h2 x hx).2 hxP) hxy
  · right
    refine le_antisymm hXN fun y hy => ?_
    obtain ⟨x, hx, hxy⟩ := h3 y hy
    have hxZ : x ∈ N ⊓ X.comap f := by rw [hZ]; exact hx
    simpa using X.sub_mem hxZ.2 (hPX hxy)

/-- An equivariant map whose kernel on `N` lies in `P` gives an isomorphism onto the images. -/
private theorem sqi_of_map {ρ : Representation F G V} {ρ' : Representation F G V'}
    (q : V →ₗ[F] V') (hq : ∀ g x, q (ρ g x) = ρ' g (q x)) {N P : Submodule F V}
    (hPN : P ≤ N) (hker : ∀ x ∈ N, q x = 0 → x ∈ P) :
    SubquotIso ρ N P ρ' (N.map q) (P.map q) := by
  refine ⟨q, fun x hx => Submodule.mem_map_of_mem hx,
    fun x hx => ⟨fun h => ?_, fun h => Submodule.mem_map_of_mem h⟩, fun y hy => ?_,
    fun g x _ => by simp [hq]⟩
  · obtain ⟨p, hp, hpx⟩ := Submodule.mem_map.1 h
    have : x - p ∈ P := hker _ (N.sub_mem hx (hPN hp)) (by rw [map_sub, hpx, sub_self])
    simpa using P.add_mem this hp
  · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, by simp⟩

private theorem invPair_map {ρ : Representation F G V} {ρ' : Representation F G V'}
    (q : V →ₗ[F] V') (hq : ∀ g x, q (ρ g x) = ρ' g (q x)) {N P : Submodule F V}
    (h : InvPair ρ N P) : InvPair ρ' (N.map q) (P.map q) := by
  refine ⟨Submodule.map_mono h.1, fun g y hy => ?_, fun g y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    rw [← hq]; exact Submodule.mem_map_of_mem (h.2.1 g x hx)
  · obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    rw [← hq]; exact Submodule.mem_map_of_mem (h.2.2 g x hx)

/-- Second isomorphism theorem: `N ∩ S / P ∩ S ≅ N / P` when `N = N ∩ S + P`. -/
private theorem sqi_of_sub {ρ : Representation F G V} {N P S : Submodule F V}
    (hN : N ≤ (N ⊓ S) ⊔ P) : SubquotIso ρ (N ⊓ S) (P ⊓ S) ρ N P := by
  refine ⟨LinearMap.id, fun x hx => hx.1, fun x hx => ⟨fun h => ⟨h, hx.2⟩, fun h => h.1⟩,
    fun y hy => ?_, fun g x _ => by simp⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hN hy)
  exact ⟨a, ha, by simpa using hb⟩

/-- A proper invariant inclusion `Y < X` refines to a simple subquotient `X/P`, `Y ≤ P`. -/
private theorem exists_simple [FiniteDimensional F V] {ρ : Representation F G V}
    {X Y : Submodule F V} (hX : ∀ g, ∀ x ∈ X, ρ g x ∈ X) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y)
    (hYX : Y < X) : ∃ P, Y ≤ P ∧ IsSimpleSubquot ρ X P := by
  let S : Set (Submodule F V) := {Z | (∀ g, ∀ x ∈ Z, ρ g x ∈ Z) ∧ Y ≤ Z ∧ Z < X}
  obtain ⟨P, ⟨hPinv, hYP, hPX⟩, hmax⟩ :=
    (wellFounded_gt (α := Submodule F V)).has_min S ⟨Y, hY, le_rfl, hYX⟩
  refine ⟨P, hYP, hPX, hX, hPinv, fun Z hPZ hZX hZ => ?_⟩
  by_cases hZX' : Z = X
  · exact Or.inr hZX'
  · left
    by_contra hne
    exact hmax Z ⟨hZ, hYP.trans hPZ, lt_of_le_of_ne hZX hZX'⟩ (lt_of_le_of_ne hPZ (Ne.symm hne))

/-- The projection onto an invariant summand along an invariant complement is equivariant. -/
private theorem proj_comm {ρ : Representation F G V} {U W : Submodule F V} (h : IsCompl U W)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) (g : G) (x : V) :
    U.projection W h (ρ g x) = ρ g (U.projection W h x) := by
  conv_lhs => rw [← Submodule.projection_add_projection_eq_self h x]
  rw [map_add, map_add,
    Submodule.projection_apply_of_mem_left h (hU g _ (Submodule.projection_apply_mem h x)),
    (Submodule.projection_apply_eq_zero_iff h).2
      (hW g _ (Submodule.projection_apply_mem h.symm x)), add_zero]

/-- The splitting `X = (X ∩ U) ⊕ (X ∩ W)` for composition-disjoint invariant complements. -/
private theorem split_of_compDisjoint [FiniteDimensional F V] (ρ : Representation F G V)
    {U W : Submodule F V} (h : IsCompl U W) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U)
    (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W) (hdisj : CompDisjoint ρ U ρ W) (X : Submodule F V)
    (hX : ∀ g, ∀ x ∈ X, ρ g x ∈ X) : X = (X ⊓ U) ⊔ (X ⊓ W) := by
  have hYX : (X ⊓ U) ⊔ (X ⊓ W) ≤ X := sup_le inf_le_left inf_le_left
  by_contra hne
  have hY : ∀ g, ∀ x ∈ (X ⊓ U) ⊔ (X ⊓ W), ρ g x ∈ (X ⊓ U) ⊔ (X ⊓ W) := by
    intro g x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup ⟨hX g a ha.1, hU g a ha.2⟩ ⟨hX g b hb.1, hW g b hb.2⟩
  obtain ⟨P, hYP, hs⟩ := exists_simple hX hY (lt_of_le_of_ne hYX (Ne.symm hne))
  have hcU := proj_comm h hU hW
  have hcW := proj_comm h.symm hW hU
  have hkU : ∀ x ∈ X, U.projection W h x = 0 → x ∈ P := fun x hx h0 =>
    hYP (Submodule.mem_sup_right ⟨hx, (Submodule.projection_apply_eq_zero_iff h).1 h0⟩)
  have hkW : ∀ x ∈ X, W.projection U h.symm x = 0 → x ∈ P := fun x hx h0 =>
    hYP (Submodule.mem_sup_left ⟨hx, (Submodule.projection_apply_eq_zero_iff h.symm).1 h0⟩)
  have isoU := sqi_of_map _ hcU hs.le.le hkU
  have isoW := sqi_of_map _ hcW hs.le.le hkW
  have pU := invPair_map _ hcU (invPair_of_simple hs)
  have pW := invPair_map _ hcW (invPair_of_simple hs)
  refine hdisj _ _ _ _ ?_ ?_ (simple_of_sqi hs pU isoU) (simple_of_sqi hs pW isoW)
    (sqi_trans hs.le.le (sqi_symm (invPair_of_simple hs) pU isoU) isoW)
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.1 hy
    exact Submodule.projection_apply_mem h x
  · intro y hy
    obtain ⟨x, -, rfl⟩ := Submodule.mem_map.1 hy
    exact Submodule.projection_apply_mem h.symm x

/-- The action of `G` on `End(V)` by left multiplication. -/
private noncomputable def lmulRep (ρ : Representation F G V) :
    Representation F G (Module.End F V) where
  toFun g := LinearMap.mulLeft F (ρ g)
  map_one' := by ext T x; simp
  map_mul' g h := by ext T x; simp

private theorem lmulRep_apply (ρ : Representation F G V) (g : G) (T : Module.End F V) (x : V) :
    lmulRep ρ g T x = ρ g (T x) := rfl

/-- The linear maps with values in `U`. -/
private def homInto (U : Submodule F V) : Submodule F (Module.End F V) where
  carrier := {T | ∀ x, T x ∈ U}
  add_mem' ha hb x := U.add_mem (ha x) (hb x)
  zero_mem' _ := U.zero_mem
  smul_mem' c _ hT x := U.smul_mem c (hT x)

/-- A simple subquotient of `Hom(V, U)` under left multiplication is isomorphic to a simple
subquotient of `U`. -/
private theorem reduce_hom [FiniteDimensional F V] (ρ : Representation F G V)
    (U : Submodule F V) {N P : Submodule F (Module.End F V)} (hNU : N ≤ homInto U)
    (hs : IsSimpleSubquot (lmulRep ρ) N P) :
    ∃ N0 P0 : Submodule F V, N0 ≤ U ∧ IsSimpleSubquot ρ N0 P0 ∧
      SubquotIso (lmulRep ρ) N P ρ N0 P0 := by
  classical
  set r := Module.finrank F V
  let b := Module.finBasis F V
  let Vs : ℕ → Submodule F (Module.End F V) := fun j =>
    { carrier := {T | ∀ i : Fin r, j ≤ (i : ℕ) → T (b i) = 0}
      add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c _ hT i hi => by simp [hT i hi] }
  have hVinv : ∀ j g, ∀ T ∈ Vs j, lmulRep ρ g T ∈ Vs j := by
    intro j g T hT i hi
    rw [lmulRep_apply, hT i hi, map_zero]
  have hV0 : Vs 0 = ⊥ := by
    rw [eq_bot_iff]
    intro T hT
    exact (Submodule.mem_bot F).2 (b.ext fun i => hT i (Nat.zero_le _))
  have hVr : Vs r = ⊤ := by
    rw [eq_top_iff]
    intro T _ i hi
    exact absurd i.2 (not_lt.2 hi)
  have hex : ∃ j, N ≤ (N ⊓ Vs j) ⊔ P := ⟨r, by rw [hVr, inf_top_eq]; exact le_sup_left⟩
  have hj : N ≤ (N ⊓ Vs (Nat.find hex)) ⊔ P := Nat.find_spec hex
  have hjr : Nat.find hex ≤ r := Nat.find_min' hex (by rw [hVr, inf_top_eq]; exact le_sup_left)
  have hj0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, hV0, inf_bot_eq, bot_sup_eq] at hj
    exact hs.le.not_ge hj
  obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
  have hmin : ¬ N ≤ (N ⊓ Vs j') ⊔ P := Nat.find_min hex (by omega)
  have hlow : N ⊓ Vs j' ≤ P := by
    rcases hs.simple ((N ⊓ Vs j') ⊔ P) le_sup_right (sup_le inf_le_left hs.le.le)
        (fun g x hx => by
          obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1 hx
          rw [map_add]
          exact Submodule.add_mem_sup ⟨hs.invN g a ha.1, hVinv j' g a ha.2⟩ (hs.invP g c hc))
      with h | h
    · exact le_sup_left.trans h.le
    · exact absurd h.ge hmin
  rw [hj'] at hj
  set S := Vs (j' + 1)
  have i0lt : j' < r := by omega
  let i0 : Fin r := ⟨j', i0lt⟩
  let q : Module.End F V →ₗ[F] V :=
    { toFun := fun T => T (b i0), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hq : ∀ g T, q (lmulRep ρ g T) = ρ g (q T) := fun _ _ => rfl
  have pairS : InvPair (lmulRep ρ) (N ⊓ S) (P ⊓ S) :=
    ⟨inf_le_inf_right _ hs.le.le, fun g x hx => ⟨hs.invN g x hx.1, hVinv _ g x hx.2⟩,
      fun g x hx => ⟨hs.invP g x hx.1, hVinv _ g x hx.2⟩⟩
  have hker : ∀ T ∈ N ⊓ S, q T = 0 → T ∈ P ⊓ S := by
    intro T hT h0
    refine ⟨hlow ⟨hT.1, fun i hi => ?_⟩, hT.2⟩
    rcases eq_or_lt_of_le hi with h | h
    · have : i = i0 := Fin.ext h.symm
      rw [this]; exact h0
    · exact hT.2 i h
  have iso1 := sqi_symm pairS (invPair_of_simple hs) (sqi_of_sub (S := S) hj)
  have iso2 := sqi_of_map q hq pairS.1 hker
  have iso := sqi_trans pairS.1 iso1 iso2
  refine ⟨(N ⊓ S).map q, (P ⊓ S).map q, ?_, simple_of_sqi hs (invPair_map q hq pairS) iso, iso⟩
  intro y hy
  obtain ⟨T, hT, rfl⟩ := Submodule.mem_map.1 hy
  exact hNU hT.1 _

end SplittingAux

/-- **`family:joint-enveloping-splitting`**. Let `D` be a finite group and
`M = U ⊕ W` a direct sum of composition-disjoint `D`-submodules. Then the two coordinate
projections belong to the (joint) enveloping algebra `A = Span_F ρ(D)`, and every `D`-invariant
subspace `X ≤ M` satisfies `X = (X ∩ U) ⊕ (X ∩ W)`. -/
theorem family_joint_enveloping_splitting {F D M : Type*} [Field F] [Group D] [Finite D]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] (ρ : Representation F D M)
    (U W : Submodule F M) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hW : ∀ g, ∀ x ∈ W, ρ g x ∈ W)
    (hUW : IsCompl U W) (hdisj : CompDisjoint ρ U ρ W) :
    U.subtype ∘ₗ Submodule.projectionOnto U W hUW ∈ envAlg ρ ∧
    W.subtype ∘ₗ Submodule.projectionOnto W U hUW.symm ∈ envAlg ρ ∧
    ∀ X : Submodule F M, (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X = (X ⊓ U) ⊔ (X ⊓ W) := by
  -- the left-multiplication module `End(M) = Hom(M, U) ⊕ Hom(M, W)`
  have hinvH : ∀ (Z : Submodule F M), (∀ g, ∀ x ∈ Z, ρ g x ∈ Z) →
      ∀ g, ∀ T ∈ homInto Z, lmulRep ρ g T ∈ homInto Z :=
    fun Z hZ g T hT x => by rw [lmulRep_apply]; exact hZ g _ (hT x)
  have hcomplH : IsCompl (homInto U) (homInto W) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro T hTU hTW
      ext x
      exact (Submodule.disjoint_def.1 hUW.disjoint) _ (hTU x) (hTW x)
    · rw [codisjoint_iff, eq_top_iff]
      intro T _
      refine Submodule.mem_sup.2 ⟨U.projection W hUW ∘ₗ T, fun x => ?_,
        W.projection U hUW.symm ∘ₗ T, fun x => ?_, ?_⟩
      · exact Submodule.projection_apply_mem hUW _
      · exact Submodule.projection_apply_mem hUW.symm _
      · ext x
        exact Submodule.projection_add_projection_eq_self hUW (T x)
  have hdisjH : CompDisjoint (lmulRep ρ) (homInto U) (lmulRep ρ) (homInto W) := by
    intro N P N' P' hN hN' hs hs' hiso
    obtain ⟨N0, P0, hN0, hs0, hiso0⟩ := reduce_hom ρ U hN hs
    obtain ⟨N1, P1, hN1, hs1, hiso1⟩ := reduce_hom ρ W hN' hs'
    exact hdisj N0 P0 N1 P1 hN0 hN1 hs0 hs1
      (sqi_trans hs.le.le (sqi_symm (invPair_of_simple hs) (invPair_of_simple hs0) hiso0)
        (sqi_trans hs'.le.le hiso hiso1))
  have hinvA : ∀ g, ∀ T ∈ envAlg ρ, lmulRep ρ g T ∈ envAlg ρ := by
    intro g T hT
    have hle : envAlg ρ ≤ (envAlg ρ).comap (lmulRep ρ g) := by
      rw [envAlg, Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      have e : lmulRep ρ g (ρ h) = ρ (g * h) := by ext x; simp [lmulRep_apply]
      rw [e]; exact Submodule.subset_span ⟨_, rfl⟩
    exact hle hT
  have hsplit := split_of_compDisjoint (lmulRep ρ) hcomplH (hinvH U hU) (hinvH W hW) hdisjH
    (envAlg ρ) hinvA
  have hid : (1 : Module.End F M) ∈ envAlg ρ := by
    rw [← map_one ρ]; exact Submodule.subset_span ⟨1, rfl⟩
  rw [hsplit] at hid
  obtain ⟨a, ⟨haA, haU⟩, c, ⟨hcA, hcW⟩, hac⟩ := Submodule.mem_sup.1 hid
  have hdec : ∀ x, a x - U.projection W hUW x = W.projection U hUW.symm x - c x := by
    intro x
    have h1 : a x + c x = x := by rw [← LinearMap.add_apply, hac]; rfl
    have h2 := Submodule.projection_add_projection_eq_self hUW x
    calc a x - U.projection W hUW x
        = (a x + c x) - c x - (U.projection W hUW x + W.projection U hUW.symm x)
          + W.projection U hUW.symm x := by abel
      _ = _ := by rw [h1, h2]; abel
  have hdis := Submodule.disjoint_def.1 hUW.disjoint
  have ha : a = U.projection W hUW := by
    ext x
    refine sub_eq_zero.1 (hdis _ (U.sub_mem (haU x) (Submodule.projection_apply_mem hUW x)) ?_)
    rw [hdec]; exact W.sub_mem (Submodule.projection_apply_mem hUW.symm x) (hcW x)
  have hc : c = W.projection U hUW.symm := by
    ext x
    have := hdis _ (U.sub_mem (haU x) (Submodule.projection_apply_mem hUW x))
      (by rw [hdec]; exact W.sub_mem (Submodule.projection_apply_mem hUW.symm x) (hcW x))
    rw [hdec] at this
    exact (sub_eq_zero.1 this).symm
  refine ⟨?_, ?_, split_of_compDisjoint ρ hUW hU hW hdisj⟩
  · rw [← Submodule.projection, ← ha]; exact haA
  · rw [← Submodule.projection, ← hc]; exact hcA

/-! ## `family:cogenerator` -/

/-- **`family:cogenerator`**. Let `A` be a finite-dimensional algebra over `F`
(in the paper `A ≤ End_{F_p}(M)` and `Q = N/P` with `P ≤ N ≤ M^{⊕k}` arbitrary `A`-submodules;
the statement holds for every finite-dimensional `A`-module `Q`). Suppose `C` contains a copy of
every indecomposable injective `A`-module. If `f_1, …, f_s` is an `F`-basis of `Hom_A(Q, C)`, then
`ι : v ↦ (f_1(v), …, f_s(v))`, `Q → C^s`, is injective, and the target has dimension
`s · dim C ≤ dim Q · (dim C)^2`. The proof (`family:cogenerator`) detects `v ≠ 0` by a map to an
indecomposable injective module (`cogenerator_of_embeds_injectives`). -/
theorem family_cogenerator {F A : Type} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]
    (C : Type) [AddCommGroup C] [Module A C] [Module F C] [IsScalarTower F A C]
    [FiniteDimensional F C]
    (hC : ∀ (I : Type) [AddCommGroup I] [Module A I] [Module F I] [IsScalarTower F A I]
      [FiniteDimensional F I], Module.Injective A I → IsIndecomposable A I →
        ∃ f : I →ₗ[A] C, Function.Injective f)
    (Q : Type) [AddCommGroup Q] [Module A Q] [Module F Q] [IsScalarTower F A Q]
    [FiniteDimensional F Q] {s : ℕ} (f : Fin s → Q →ₗ[A] C)
    (hspan : ∀ φ : Q →ₗ[A] C, ∃ c : Fin s → F, ∀ v, φ v = ∑ i, c i • f i v)
    (hind : ∀ c : Fin s → F, (∀ v, ∑ i, c i • f i v = 0) → c = 0) :
    Function.Injective (fun v : Q => fun i => f i v) ∧
      s * Module.finrank F C ≤ Module.finrank F Q * Module.finrank F C ^ 2 := by
  constructor
  · intro v w hvw
    by_contra hne
    have hne' : v - w ≠ 0 := sub_ne_zero.2 hne
    obtain ⟨φ, hφ⟩ := cogenerator_of_embeds_injectives (F := F) C hC Q (v - w) hne'
    obtain ⟨c, hc⟩ := hspan φ
    apply hφ
    rw [hc]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hvw i
    simp only at this
    rw [map_sub, this, sub_self, smul_zero]
  · -- the `f i`, as `F`-linear maps, are linearly independent in `Hom_F(Q, C)`
    have hli : LinearIndependent F (fun i => (f i).restrictScalars F) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have := hind c fun v => by
        have := LinearMap.congr_fun hc v
        simpa [LinearMap.sum_apply] using this
      simp [this]
    have hs : s ≤ Module.finrank F Q * Module.finrank F C := by
      have := hli.fintype_card_le_finrank
      simpa [Module.finrank_linearMap] using this
    calc s * Module.finrank F C ≤ Module.finrank F Q * Module.finrank F C * Module.finrank F C :=
          Nat.mul_le_mul_right _ hs
      _ = Module.finrank F Q * Module.finrank F C ^ 2 := by ring

/-! ## `family:affine-projection` -/

section AffineProjection

variable {k G Q I E : Type*} [CommRing k] [Group G] [AddCommGroup Q] [Module k Q]
  [AddCommGroup I] [Module k I] [AddCommGroup E] [Module k E]

/-- **`family:affine-projection`**. Let `ι : Q ↪ I` and `π : I → E` be
equivariant linear maps of `G`-modules (linear actions `L`, `L^I`, `L^E`), `c : G → Q` a cocycle,
and `α_g(v) = L_g(v) + c_g`. Suppose `H^1(G, E) = 0`. Then:

1. there is `b ∈ E` with `πι(c_g) = (L^E_g - 1) b` for all `g` (solved on generators);
2. for every such `b`, `ψ(v) = πι(v) + b` satisfies `ψ(α_g(v)) = L^E_g(ψ(v))`;
3. `Trans_{G,α}(x, y)` is contained in the linear transporter of `ψ(x)` to `ψ(y)` in `E` (so it is
   empty when that is empty);
4. if `a` lies in that linear transporter and `S` is the full linear stabilizer of `ψ(x)`, then the
   residual cocycle `c^res_s = ι(α_s(x) - x)` and target `w = ι(α_{a⁻¹}(y) - x)` lie in `ker π`
   (`c^res_s` for `s ∈ S`), `c^res` is a cocycle for `L^I`, and with
   `β_s(u) = L^I_s(u) + c^res_s` the complete affine transporter is
   `Trans_{G,α}(x, y) = a · Trans_{S,β}(0, w)`, while the affine stabilizer of `x` is
   `Stab_{S,β}(0)`. -/
theorem family_affine_projection (L : Representation k G Q) (LI : Representation k G I)
    (LE : Representation k G E) (ι : Q →ₗ[k] I) (π : I →ₗ[k] E) (hι : Function.Injective ι)
    (hιeq : ∀ g, ι ∘ₗ L g = LI g ∘ₗ ι) (hπeq : ∀ g, π ∘ₗ LI g = LE g ∘ₗ π)
    (c : G → Q) (hc : AffCocycle L c) (hE : H1Zero LE) :
    (∃ b : E, ∀ g, π (ι (c g)) = LE g b - b) ∧
    ∀ b : E, (∀ g, π (ι (c g)) = LE g b - b) →
      (∀ g v, π (ι (affAct L c g v)) + b = LE g (π (ι v) + b)) ∧
      ∀ x y : Q,
        ATrans L c x y ⊆ {g | LE g (π (ι x) + b) = π (ι y) + b} ∧
        ∀ a : G, LE a (π (ι x) + b) = π (ι y) + b →
          let S : Set G := {s | LE s (π (ι x) + b) = π (ι x) + b}
          let cres : G → I := fun s => ι (affAct L c s x - x)
          let w : I := ι (affAct L c a⁻¹ y - x)
          (∀ s ∈ S, cres s ∈ LinearMap.ker π) ∧ w ∈ LinearMap.ker π ∧
          AffCocycle LI cres ∧
          ATrans L c x y = (fun s => a * s) '' {s | s ∈ S ∧ affAct LI cres s 0 = w} ∧
          ATrans L c x x = {s | s ∈ S ∧ affAct LI cres s 0 = 0} := by
  have hιg : ∀ g v, ι (L g v) = LI g (ι v) := fun g v => LinearMap.congr_fun (hιeq g) v
  have hπg : ∀ g v, π (LI g v) = LE g (π v) := fun g v => LinearMap.congr_fun (hπeq g) v
  have hcocE : AffCocycle LE (fun g => π (ι (c g))) := by
    intro g h
    simp only [hc g h, map_add, hιg, hπg]
  refine ⟨?_, fun b hb => ?_⟩
  · obtain ⟨b, hb⟩ := (h1Zero_iff LE).1 hE _ hcocE
    exact ⟨b, hb⟩
  have hψ : ∀ g v, π (ι (affAct L c g v)) + b = LE g (π (ι v) + b) := by
    intro g v
    simp only [affAct, map_add, hιg, hπg, hb g]
    abel
  refine ⟨hψ, fun x y => ⟨?_, fun a ha => ?_⟩⟩
  · intro g hg
    simp only [ATrans, Set.mem_ofPred_eq] at hg
    simp only [Set.mem_ofPred_eq, ← hψ, hg]
  intro S cres w
  have hLE : ∀ (g : G) (z : E), LE g⁻¹ (LE g z) = z := fun g z => by
    show (LE g⁻¹ * LE g) z = z
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  have hmul : ∀ g h v, affAct L c (g * h) v = affAct L c g (affAct L c h v) :=
    affAct_mul_iff.2 hc
  have h0 : ∀ s, affAct LI cres s 0 = cres s := fun s => by simp [affAct]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [Set.mem_ofPred_eq, S] at hs
    simp only [LinearMap.mem_ker, cres, map_sub]
    have := hψ s x
    rw [hs] at this
    calc π (ι (affAct L c s x)) - π (ι x)
        = (π (ι (affAct L c s x)) + b) - (π (ι x) + b) := by abel
      _ = 0 := by rw [this, sub_self]
  · simp only [LinearMap.mem_ker, w, map_sub]
    have h1 := hψ a⁻¹ y
    rw [← ha, hLE] at h1
    calc π (ι (affAct L c a⁻¹ y)) - π (ι x)
        = (π (ι (affAct L c a⁻¹ y)) + b) - (π (ι x) + b) := by abel
      _ = 0 := by rw [h1, sub_self]
  · intro g h
    simp only [cres, affAct, map_sub, map_add, hιg, map_mul, mul_apply_eq_comp, hc g h]
    abel
  · ext g
    simp only [ATrans, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hg
      refine ⟨a⁻¹ * g, ⟨?_, ?_⟩, by group⟩
      · show LE (a⁻¹ * g) (π (ι x) + b) = π (ι x) + b
        rw [map_mul, mul_apply_eq_comp, ← hψ, hg, ← ha, hLE]
      · rw [h0]
        show ι (affAct L c (a⁻¹ * g) x - x) = ι (affAct L c a⁻¹ y - x)
        rw [hmul, hg]
    · rintro ⟨s, ⟨-, hs⟩, rfl⟩
      rw [h0] at hs
      have hs' : affAct L c s x - x = affAct L c a⁻¹ y - x := hι hs
      rw [sub_left_inj] at hs'
      rw [hmul, hs', affAct_affAct_inv hc]
  · ext s
    simp only [ATrans, Set.mem_ofPred_eq, h0]
    constructor
    · intro hs
      refine ⟨?_, ?_⟩
      · have := hψ s x
        rw [show affAct L c s x = x from hs] at this
        exact this.symm
      · change ι (affAct L c s x - x) = 0
        rw [show affAct L c s x = x from hs, sub_self, map_zero]
    · rintro ⟨-, hs⟩
      have : affAct L c s x - x = 0 := hι (by rw [show ι (affAct L c s x - x) = 0 from hs, map_zero])
      exact sub_eq_zero.1 this

end AffineProjection

/-! ## `family:scalar-shifts` -/

section ScalarShifts

variable {K : Type*} [Field K] {n s : ℕ}

/-- The operator `X ↦ X A - B X` on `Mat(n, K)`. -/
def shiftOp (A B : Matrix (Fin n) (Fin n) K) : Module.End K (Matrix (Fin n) (Fin n) K) where
  toFun X := X * A - B * X
  map_add' X Y := by simp [Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c X := by simp [smul_sub]

/-- The common scalar eigenspace `{X : X A_j - B_j X = λ_j X for all j}`. -/
def jointEig (A B : Fin s → Matrix (Fin n) (Fin n) K) (lam : Fin s → K) :
    Submodule K (Matrix (Fin n) (Fin n) K) :=
  ⨅ j, LinearMap.ker (shiftOp (A j) (B j) - lam j • LinearMap.id)

theorem mem_jointEig {A B : Fin s → Matrix (Fin n) (Fin n) K} {lam : Fin s → K}
    {X : Matrix (Fin n) (Fin n) K} :
    X ∈ jointEig A B lam ↔ ∀ j, X * A j - B j * X = lam j • X := by
  simp [jointEig, Submodule.mem_iInf, shiftOp, sub_eq_zero]

/-- Joint eigenvectors with distinct joint eigenvalues: a vector of `E_μ` that is a sum of vectors
of `E_λ`, `λ ∈ S ∌ μ`, is zero. -/
theorem jointEig_sum_eq_zero (A B : Fin s → Matrix (Fin n) (Fin n) K) :
    ∀ (S : Finset (Fin s → K)) (μ : Fin s → K), μ ∉ S → ∀ (x : (Fin s → K) → Matrix (Fin n) (Fin n) K)
      (y : Matrix (Fin n) (Fin n) K), (∀ l ∈ S, x l ∈ jointEig A B l) →
      y ∈ jointEig A B μ → y = ∑ l ∈ S, x l → y = 0 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro μ _ x y _ _ hy; simpa using hy
  | insert ν S hν ih =>
    intro μ hμ x y hx hyμ hy
    have hνμ : ν ≠ μ := fun h => hμ (by rw [← h]; exact Finset.mem_insert_self _ _)
    obtain ⟨j, hj⟩ : ∃ j, ν j ≠ μ j := Function.ne_iff.1 hνμ
    -- apply `shiftOp_j - ν_j`
    set T := shiftOp (A j) (B j) - ν j • LinearMap.id
    have hT : ∀ l (z : Matrix (Fin n) (Fin n) K), z ∈ jointEig A B l → T z = (l j - ν j) • z := by
      intro l z hz
      have := (mem_jointEig.1 hz) j
      simp only [T, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, shiftOp,
        LinearMap.coe_mk, AddHom.coe_mk, this, sub_smul]
    have hTy := hT μ y hyμ
    have hTsum : T y = ∑ l ∈ S, (l j - ν j) • x l := by
      rw [hy, map_sum, Finset.sum_insert hν, hT ν (x ν) (hx ν (Finset.mem_insert_self _ _)),
        sub_self, zero_smul, zero_add]
      exact Finset.sum_congr rfl fun l hl => hT l (x l) (hx l (Finset.mem_insert_of_mem hl))
    have hz := ih μ (fun h => hμ (Finset.mem_insert_of_mem h)) (fun l => (l j - ν j) • x l)
      ((μ j - ν j) • y) (fun l hl => (jointEig A B l).smul_mem _ (hx l (Finset.mem_insert_of_mem hl)))
      ((jointEig A B μ).smul_mem _ hyμ) (hTy.symm.trans hTsum)
    have hne : μ j - ν j ≠ 0 := sub_ne_zero.2 (Ne.symm hj)
    exact (smul_eq_zero.1 hz).resolve_left hne

/-- **`family:scalar-shifts`**, counting statements. For `A_j, B_j ∈ Mat(n, K)`,
every solution `X ≠ 0`, `(λ_j)` of `X A_j - B_j X = λ_j X` lies in the common scalar eigenspace
`E_λ`, and at most `n²` of these eigenspaces are nonzero. For independent matrix factors with
`Σ_i [K_i : F_p] n_i ≤ d`, the joint choices number at most `∏ n_i² ≤ 4^d`. -/
theorem family_scalar_shifts [Finite K] (A B : Fin s → Matrix (Fin n) (Fin n) K) :
    (∀ (X : Matrix (Fin n) (Fin n) K) (lam : Fin s → K),
      (∀ j, X * A j - B j * X = lam j • X) → X ∈ jointEig A B lam) ∧
    Set.ncard {lam : Fin s → K | jointEig A B lam ≠ ⊥} ≤ n ^ 2 ∧
    ∀ (t d : ℕ) (m f : Fin t → ℕ), (∀ i, 1 ≤ f i) → ∑ i, f i * m i ≤ d →
      ∏ i, m i ^ 2 ≤ 4 ^ d := by
  refine ⟨fun X lam h => mem_jointEig.2 h, ?_, ?_⟩
  · classical
    set Λ := {lam : Fin s → K | jointEig A B lam ≠ ⊥}
    have hfin : Λ.Finite := Set.toFinite _
    -- choose a nonzero vector in each nonzero eigenspace
    have hex : ∀ l : Λ, ∃ X ∈ jointEig A B l, X ≠ 0 := fun l =>
      Submodule.exists_mem_ne_zero_of_ne_bot l.2
    choose X hXmem hX0 using hex
    let _ : Fintype Λ := hfin.fintype
    have hli : LinearIndependent K X := by
      rw [Fintype.linearIndependent_iff]
      intro c hc l
      by_contra hcl
      -- `c l • X l` is a sum of vectors of the other eigenspaces
      have key := jointEig_sum_eq_zero A B
        ((Finset.univ.erase l).image (fun l' : Λ => (l' : Fin s → K))) l
        (by
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, not_exists,
            not_and]
          intro l' hl' h; exact hl' (Subtype.ext h))
        (fun m => if h : m ∈ Λ then -(c ⟨m, h⟩ • X ⟨m, h⟩) else 0) (c l • X l)
        (by
          intro m hm
          simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hm
          obtain ⟨l', -, rfl⟩ := hm
          simp only [Subtype.coe_prop, dite_true]
          exact (jointEig A B _).neg_mem ((jointEig A B _).smul_mem _ (hXmem l')))
        ((jointEig A B l).smul_mem _ (hXmem l))
        (by
          rw [Finset.sum_image (fun a _ b _ h => Subtype.ext h)]
          simp only [Subtype.coe_prop, dite_true, Subtype.coe_eta, Finset.sum_neg_distrib]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hc
          exact (eq_neg_of_add_eq_zero_left hc))
      exact hcl ((smul_eq_zero.1 key).resolve_right (hX0 l))
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    rw [Set.ncard_eq_toFinset_card' Λ, Set.toFinset_card]
    simpa [sq] using this
  · intro t d m f hf hd
    have h1 : ∀ x : ℕ, x ^ 2 ≤ 4 ^ x := fun x => by
      have := Nat.lt_two_pow_self (n := x)
      calc x ^ 2 ≤ (2 ^ x) ^ 2 := Nat.pow_le_pow_left this.le 2
        _ = 4 ^ x := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc ∏ i, m i ^ 2 ≤ ∏ i, 4 ^ m i := Finset.prod_le_prod fun i _ => h1 (m i)
      _ = 4 ^ ∑ i, m i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ 4 ^ ∑ i, f i * m i := Nat.pow_le_pow_right (by norm_num)
          (Finset.sum_le_sum fun i _ => Nat.le_mul_of_pos_left _ (hf i))
      _ ≤ 4 ^ d := Nat.pow_le_pow_right (by norm_num) hd

end ScalarShifts

/-! ## `family:classical-characters` -/

/-- The character-kernel description of each derived group inside its full group
(`family:classical-characters`): `ker det` in `GL` and in `U`; all of `Sp`; `ker(det, sp)` (odd `p`) or
`ker Δ` (`p = 2`) in `O(Q)`. -/
def charKer {K : Type*} [Field K] [Fintype K] (p : ℕ) {n : ℕ} :
    ClForm K n → Set (GL (Fin n) K)
  | .linear => {g | Matrix.GeneralLinearGroup.det g = 1}
  | .symplectic J => spG J
  | .unitary σ H => {g | g ∈ uG σ H ∧ Matrix.GeneralLinearGroup.det g = 1}
  | .orthogonal Q => if p = 2 then dicksonKer Q else detSpinKer Q

/-- A subgroup has index at most `|X|` if some `χ : G → X` has `χ g = χ h → g⁻¹ h ∈ H`. -/
private theorem index_le_of_fun {G X : Type*} [Group G] [Finite X] (H : Subgroup G) (χ : G → X)
    (hχ : ∀ g h, χ g = χ h → g⁻¹ * h ∈ H) : H.index ≤ Nat.card X := by
  have hinj : Function.Injective (fun q : G ⧸ H => χ (Quotient.out q)) := by
    intro q q' hq
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
    exact QuotientGroup.eq.2 (hχ _ _ hq)
  exact Nat.card_le_card_of_injective _ hinj

/-- **`family:classical-characters`**. In the stable range the derived classical
groups are the kernels of the characters of their full groups: `SL_n = ker det`,
`SU_n = ker(det|_U)`, `Sp` needs no condition, `Ω(Q) = ker(det, sp)` for odd `p` and
`Ω(Q) = ker Δ`, `Δ(g) = rank(I - g) mod 2`, for `p = 2`. The joint image of these characters is
small: the index of the derived group in the full group is at most `2 |K|` (so `p^{O(d)}` for a
product). -/
theorem family_classical_characters {K : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) :
    (F.derived : Set (GL (Fin n) K)) = charKer p F ∧
      (F.derived.subgroupOf F.full).index ≤ 2 * Fintype.card K := by
  have hK : 1 ≤ Fintype.card K := Fintype.card_pos
  have hunits : Nat.card Kˣ ≤ Fintype.card K := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective _ Units.val_injective
  cases F with
  | linear =>
    refine ⟨by ext g; simp [ClForm.derived, slG, charKer], ?_⟩
    refine (index_le_of_fun _ (fun g : (ClForm.linear : ClForm K n).full =>
      Matrix.GeneralLinearGroup.det (g : GL (Fin n) K)) fun g h hgh => ?_).trans (by omega)
    rw [Subgroup.mem_subgroupOf]
    simp only [ClForm.derived, slG, MonoidHom.mem_ker, Subgroup.coe_mul, Subgroup.coe_inv,
      map_mul, map_inv] at hgh ⊢
    rw [hgh, inv_mul_cancel]
  | symplectic J =>
    refine ⟨rfl, ?_⟩
    refine (index_le_of_fun _ (fun _ : (ClForm.symplectic J : ClForm K n).full => ())
      fun g h _ => ?_).trans (by simp; omega)
    rw [Subgroup.mem_subgroupOf]
    exact (g⁻¹ * h).2
  | unitary σ H =>
    refine ⟨by ext g; simp [ClForm.derived, suG, slG, charKer], ?_⟩
    refine (index_le_of_fun _ (fun g : (ClForm.unitary σ H : ClForm K n).full =>
      Matrix.GeneralLinearGroup.det (g : GL (Fin n) K)) fun g h hgh => ?_).trans (by omega)
    rw [Subgroup.mem_subgroupOf]
    refine ⟨(g⁻¹ * h).2, ?_⟩
    change Matrix.GeneralLinearGroup.det ((g : GL (Fin n) K)⁻¹ * (h : GL (Fin n) K)) = 1
    rw [map_mul, map_inv, hgh, inv_mul_cancel]
  | orthogonal Q =>
    classical
    by_cases hp : p = 2
    · subst hp
      have hset := Cited.taylor92_omega_two Q hV hS
      refine ⟨by simp only [ClForm.derived, charKer]; exact hset, ?_⟩
      have hinv : ∀ g ∈ oG Q, dicksonEven g⁻¹ ↔ dicksonEven g := by
        intro g hg
        have := Cited.taylor92_dickson_mul Q hV hS ((oG Q).inv_mem hg) hg
        rw [inv_mul_cancel] at this
        have h1 : dicksonEven (1 : GL (Fin n) K) := by simp [dicksonEven]
        tauto
      refine (index_le_of_fun _ (fun g : (ClForm.orthogonal Q : ClForm K n).full =>
        decide (dicksonEven (g : GL (Fin n) K))) fun g h hgh => ?_).trans (by simp; omega)
      rw [Subgroup.mem_subgroupOf]
      have hg : (g : GL (Fin n) K) ∈ oG Q := g.2
      have hh : (h : GL (Fin n) K) ∈ oG Q := h.2
      have hm : ((g⁻¹ * h : (ClForm.orthogonal Q : ClForm K n).full) : GL (Fin n) K) ∈
          dicksonKer Q := by
        refine ⟨(g⁻¹ * h).2, ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [Cited.taylor92_dickson_mul Q hV hS ((oG Q).inv_mem hg) hh, hinv _ hg]
        simpa using hgh
      rw [← hset] at hm
      exact hm
    · have hset := Cited.taylor92_omega_odd hp Q hV hS
      refine ⟨by simp only [ClForm.derived, charKer, hp, ↓reduceIte]; exact hset, ?_⟩
      have hone : IsSquare (wallDet Q (1 : GL (Fin n) K)) := by
        refine ⟨1, ?_⟩
        rw [mul_one]
        simp only [wallDet]
        have h0 : Module.finrank K (LinearMap.range (Matrix.toLin'
            (1 - ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)))) = 0 := by
          simp
        have : IsEmpty (Fin (Module.finrank K (LinearMap.range (Matrix.toLin'
            (1 - ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)))))) := by
          rw [h0]; infer_instance
        exact Matrix.det_isEmpty
      have hinv : ∀ g ∈ oG Q, IsSquare (wallDet Q g⁻¹) ↔ IsSquare (wallDet Q g) := by
        intro g hg
        have := Cited.taylor92_spinor_mul hp Q hV hS ((oG Q).inv_mem hg) hg
        rw [inv_mul_cancel] at this
        tauto
      refine (index_le_of_fun _ (fun g : (ClForm.orthogonal Q : ClForm K n).full =>
        (Matrix.GeneralLinearGroup.det (g : GL (Fin n) K),
          decide (IsSquare (wallDet Q (g : GL (Fin n) K))))) fun g h hgh => ?_).trans ?_
      · rw [Subgroup.mem_subgroupOf]
        have hg : (g : GL (Fin n) K) ∈ oG Q := g.2
        have hh : (h : GL (Fin n) K) ∈ oG Q := h.2
        simp only [Prod.mk.injEq, decide_eq_decide] at hgh
        have hm : ((g⁻¹ * h : (ClForm.orthogonal Q : ClForm K n).full) : GL (Fin n) K) ∈
            detSpinKer Q := by
          refine ⟨(g⁻¹ * h).2, ?_, ?_⟩
          · simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hgh.1,
              inv_mul_cancel]
          · simp only [Subgroup.coe_mul, Subgroup.coe_inv]
            rw [Cited.taylor92_spinor_mul hp Q hV hS ((oG Q).inv_mem hg) hh, hinv _ hg]
            exact hgh.2
        rw [← hset] at hm
        exact hm
      · rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
        nlinarith

end GroupIso.Classical
