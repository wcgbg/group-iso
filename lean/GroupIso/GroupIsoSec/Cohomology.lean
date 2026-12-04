import GroupIso.Prelim.AffineCocycle
import GroupIso.Prelim.RestrictionAverage
import Mathlib

/-!
# Cohomology for the transport proofs of §9

Cochains are inhomogeneous functions on the group; `Z1`, `B1` are the 1-cocycles and
1-coboundaries of a `Representation`, and `H1 = Z1 / B1`. Restriction to a subgroup of index
prime to `p` (`group:restriction-average`) is in `GroupIso/Prelim/RestrictionAverage.lean`,
stated with Mathlib's cocycle predicates because Appendix C uses it too; `mem_Z1_iff_isCocycle₁`
and `mem_B1_iff_isCoboundary₁` identify those predicates with `Z1`, `B1`.

This module formalizes mathematical cores of the proof of `group:h1-transport` and
`group:h2-transport` (`group:h1-transport`) that are not numbered environments:

* `act1`, `act1_mem` (`group:problem-and-main-results`, `group:extension`, degree one): a compatible pair acts on
  cochains by `(T z)(g) = α z(β⁻¹ g)`, preserving cocycles and coboundaries. In every degree the
  action commutes with the differential: `cochAct_cobdry` (`GroupIsoSec/CochainAction.lean`).
* `mem_B1_of_restrict` (`group:restriction-sylow-subgroup`): restriction to a subgroup of invertible index is
  injective on `H^1`, by `group:restriction-average`.
* `fixed_filtration` (`group:reduction-to-trivial-coefficients`): the fixed-point filtration `B_{i+1}/B_i = (B/B_i)^S` of
  the coefficients of a `p`-group reaches `B` within `dim B` steps, has trivial grades, and is
  invariant under compatible pairs.
* `cohomology_grade_subquotients` (`group:restriction-sylow-subgroup`, `group:reduction-to-trivial-coefficients`, `group:degree-two`): the linear
  algebra that presents each grade of a cohomology subquotient as a subquotient of the
  cohomology of a coefficient grade, transports the input through the injective restriction,
  and pulls a grade back through inflation.
* `h1_trivial_coeff` (`group:degree-one`): with trivial coefficients, the 1-cocycles are the
  homomorphisms and the 1-coboundaries vanish, so `H^1(S, D) = Hom(S, D)`.

The degree-two maps `κ, λ` and the claim `ker λ = im(inf)` (`group:degree-two`) are in
`GroupIsoSec/CentralFlag.lean`.

The algorithmic steps of the proofs (the search for a Sylow subgroup, `group:restriction-sylow-subgroup`; the reduction to
the stabilizer `K` of `S` in `Γ` and its cosets, `group:restriction-sylow-subgroup`; the tensor presentations of the
grades, `group:reduction-to-trivial-coefficients`, `group:degree-one`) are implemented and proved in `GroupIsoSec/CohomTransport/`. The
flag induced in degree one by a supplied characteristic series (`group:degree-one`) is in
`GroupIsoSec/SeriesFlag.lean`, and the argument dimensions of the terminal calls (`group:cost`) in
`GroupIsoSec/CallDims.lean`; the count of the calls is a clause about the execution of the
algorithm and is not stated.
-/

namespace GroupIso.GroupIsoSec

open Module Submodule

/-! ## Cochains of degrees one and two -/

section Cochains

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- The 1-cocycles `Z^1(G, V)`: `z(gh) = z(g) + g z(h)` (`AffCocycle`). -/
def Z1 : Submodule k (G → V) where
  carrier := {z | AffCocycle ρ z}
  add_mem' {z w} hz hw g h := by
    simp only [Pi.add_apply, hz g h, hw g h, map_add]; abel
  zero_mem' g h := by simp
  smul_mem' a z hz g h := by simp [hz g h, smul_add]

/-- The coboundary map `δ : V → C^1(G, V)`, `(δb)(g) = g b - b`. -/
def cobd0 : V →ₗ[k] (G → V) where
  toFun b g := ρ g b - b
  map_add' b c := by ext g; simp; abel
  map_smul' a b := by ext g; simp [smul_sub]

/-- The 1-coboundaries `B^1(G, V)`. -/
def B1 : Submodule k (G → V) := LinearMap.range (cobd0 ρ)

/-- `H^1(G, V) = Z^1 / B^1`. -/
abbrev H1 : Type _ := Z1 ρ ⧸ (B1 ρ).comap (Z1 ρ).subtype

variable {ρ}

theorem mem_Z1 {z : G → V} : z ∈ Z1 ρ ↔ ∀ g h, z (g * h) = z g + ρ g (z h) := Iff.rfl

theorem mem_B1 {z : G → V} : z ∈ B1 ρ ↔ ∃ b, ∀ g, z g = ρ g b - b := by
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b, fun g => rfl⟩
  · rintro ⟨b, hb⟩; exact ⟨b, funext fun g => (hb g).symm⟩

theorem Z1_map_one {z : G → V} (hz : z ∈ Z1 ρ) : z 1 = 0 := AffCocycle.map_one hz

/-! ### Compatible transformations -/

/-- The action of a compatible pair `(α, β)` on cochains: `(T z)(g) = α z(β⁻¹ g)` (`group:problem-and-main-results`, `group:extension`). -/
def act1 (α : V →ₗ[k] V) (β : G ≃* G) (z : G → V) : G → V := fun g => α (z (β.symm g))

/-- Compatible pairs act on `Z^1` and `B^1`, hence on `H^1` (`group:problem-and-main-results`, `group:extension`:
the action commutes with the differential), in degree one. -/
theorem act1_mem (α : V →ₗ[k] V) (β : G ≃* G) (hαβ : ∀ g v, α (ρ g v) = ρ (β g) (α v))
    {z : G → V} : (z ∈ Z1 ρ → act1 α β z ∈ Z1 ρ) ∧ (z ∈ B1 ρ → act1 α β z ∈ B1 ρ) := by
  refine ⟨fun hz g h => ?_, fun hz => ?_⟩
  · simp only [act1, map_mul, hz (β.symm g) (β.symm h), map_add, hαβ, MulEquiv.apply_symm_apply]
  · obtain ⟨b, hb⟩ := mem_B1.1 hz
    refine mem_B1.2 ⟨α b, fun g => ?_⟩
    simp only [act1, hb, map_sub, hαβ, MulEquiv.apply_symm_apply]

/-! ### Mathlib's cocycle predicates and restriction -/

/-- The action `g • v = ρ g v` of a representation, as a `DistribMulAction`. It is used locally to
apply results stated with Mathlib's `groupCohomology` predicates. -/
abbrev repAction (ρ : Representation k G V) : DistribMulAction G V where
  smul g v := ρ g v
  one_smul v := by
    show ρ 1 v = v
    rw [map_one]; rfl
  mul_smul g h v := by
    show ρ (g * h) v = ρ g (ρ h v)
    rw [map_mul]; rfl
  smul_zero g := map_zero (ρ g)
  smul_add g v w := map_add (ρ g) v w

/-- `Z1` is Mathlib's `groupCohomology.IsCocycle₁` for the action `g • v = ρ g v`: both say
`z(gh) = g z(h) + z(g)`. -/
theorem mem_Z1_iff_isCocycle₁ [DistribMulAction G V] (hρ : ∀ g v, ρ g v = g • v) {z : G → V} :
    z ∈ Z1 ρ ↔ groupCohomology.IsCocycle₁ z := by
  simp only [mem_Z1, groupCohomology.IsCocycle₁, hρ]
  constructor <;> intro H g h <;> rw [H g h, add_comm]

/-- `B1` is Mathlib's `groupCohomology.IsCoboundary₁` for the action `g • v = ρ g v`. -/
theorem mem_B1_iff_isCoboundary₁ [DistribMulAction G V] (hρ : ∀ g v, ρ g v = g • v)
    {z : G → V} : z ∈ B1 ρ ↔ groupCohomology.IsCoboundary₁ z := by
  rw [mem_B1]
  simp only [groupCohomology.IsCoboundary₁, hρ, eq_comm]

/-- **Restriction is injective on `H^1`** (`group:restriction-sylow-subgroup`, by `group:restriction-average`),
for the `Z1`, `B1` of this module: if `S ≤ G` has finite index `m`, `m` is a unit of `k`, and the
restriction to `S` of a 1-cocycle `z` is a coboundary, then `z` is a coboundary. This is
`GroupIso.restriction_average_one_of_isUnit` through `mem_Z1_iff_isCocycle₁` and
`mem_B1_iff_isCoboundary₁`; for a Sylow `p`-subgroup and `k = F_p` the index is prime to `p`. -/
theorem mem_B1_of_restrict (S : Subgroup G) [S.FiniteIndex] (hm : IsUnit (S.index : k))
    {z : G → V} (hz : z ∈ Z1 ρ) (hres : (fun s : S => z s) ∈ B1 (ρ.comp S.subtype)) :
    z ∈ B1 ρ := by
  let _ := repAction ρ
  have : SMulCommClass G k V := ⟨fun g c v => (ρ g).map_smul c v⟩
  have h1 : ∀ g v, ρ g v = g • v := fun _ _ => rfl
  rw [mem_B1_iff_isCoboundary₁ h1]
  exact restriction_average_one_of_isUnit S hm ((mem_Z1_iff_isCocycle₁ h1).1 hz)
    ((mem_B1_iff_isCoboundary₁ (ρ := ρ.comp S.subtype) fun _ _ => rfl).1 hres)

/-! ### Trivial coefficients -/

/-- **First cohomology with trivial coefficients** (`group:degree-one`, in the proof of
`group:h1-transport`). If `C` acts trivially on `D`, the 1-cocycles `C → D` are exactly the
additive homomorphisms and the 1-coboundaries vanish, so `H^1(C, D) = Hom(C, D)`. A compatible
pair `(α, β)` acts on cocycles by `f ↦ α ∘ f ∘ β⁻¹` (`act1_mem`). The paper writes this as
`Hom_{F_p}(V_S, D)`, `V_S = S/[S, S]S^p`, for an elementary abelian `D`; that factorization is not
formalized. -/
theorem h1_trivial_coeff {C D : Type*} [Group C] [AddCommGroup D] [Module k D]
    (ρ : Representation k C D) (htriv : ∀ c, ρ c = 1) :
    (∀ z : C → D, z ∈ Z1 ρ ↔ ∀ x y, z (x * y) = z x + z y) ∧
    (∀ z : C → D, z ∈ B1 ρ ↔ z = 0) ∧
    Nonempty (Z1 ρ ≃ₗ[k] (Additive C →+ D)) := by
  have hZ : ∀ z : C → D, z ∈ Z1 ρ ↔ ∀ x y, z (x * y) = z x + z y := fun z => by
    simp [mem_Z1, htriv]
  refine ⟨hZ, fun z => ?_, ⟨?_⟩⟩
  · rw [mem_B1]
    constructor
    · rintro ⟨b, hb⟩; funext g; simp [hb, htriv]
    · rintro rfl; exact ⟨0, fun g => by simp⟩
  · exact
    { toFun z := { toFun := fun x => (z : C → D) x.toMul
                   map_zero' := Z1_map_one z.2
                   map_add' := fun x y => (hZ _).1 z.2 x.toMul y.toMul }
      invFun f := ⟨fun x => f (Additive.ofMul x), (hZ _).2 fun x y => f.map_add _ _⟩
      map_add' z w := by ext; simp
      map_smul' a z := by ext; simp
      left_inv z := by ext; simp
      right_inv f := by ext; simp }

end Cochains

/-! ## The fixed-point filtration -/

section FixedFiltration

variable {k S W : Type*} [CommRing k] [Group S] [AddCommGroup W] [Module k W]

/-- The fixed-point filtration of the coefficients (`group:reduction-to-trivial-coefficients`): `B_0 = 0` and
`B_{i+1} = {b : s b - b ∈ B_i for all s ∈ S}`, so that `B_{i+1}/B_i = (B/B_i)^S`. -/
def fixFilt (ρ : Representation k S W) : ℕ → Submodule k W
  | 0 => ⊥
  | i + 1 =>
    { carrier := {w | ∀ s, ρ s w - w ∈ fixFilt ρ i}
      add_mem' := fun {v w} hv hw s => by
        simpa [map_add, add_sub_add_comm] using add_mem (hv s) (hw s)
      zero_mem' := fun s => by simp
      smul_mem' := fun c w hw s => by
        simpa [map_smul, smul_sub] using Submodule.smul_mem _ c (hw s) }

variable {ρ : Representation k S W}

/-- Each `B_i` is `S`-invariant. -/
theorem fixFilt_invariant (i : ℕ) (s : S) {w : W} (hw : w ∈ fixFilt ρ i) : ρ s w ∈ fixFilt ρ i := by
  cases i with
  | zero =>
    simp only [fixFilt, Submodule.mem_bot] at hw ⊢
    rw [hw, map_zero]
  | succ i =>
    intro t
    have : ρ t (ρ s w) - ρ s w = (ρ (t * s) w - w) - (ρ s w - w) := by
      rw [show ρ t (ρ s w) = ρ (t * s) w by rw [map_mul]; rfl]; abel
    rw [this]
    exact sub_mem (hw _) (hw _)

/-- The filtration is increasing. -/
theorem fixFilt_le_succ (i : ℕ) : fixFilt ρ i ≤ fixFilt ρ (i + 1) := fun _ hw s =>
  sub_mem (fixFilt_invariant i s hw) hw

/-- The filtration is invariant under every compatible pair `(T, β)`, `T ρ(s) = ρ(β s) T`, with
`β` an automorphism of `S`; in the paper, the elements of the stabilizer `K` of `S`. -/
theorem fixFilt_map_le (T : W →ₗ[k] W) (β : S ≃* S) (hT : ∀ s w, T (ρ s w) = ρ (β s) (T w))
    (i : ℕ) : (fixFilt ρ i).map T ≤ fixFilt ρ i := by
  induction i with
  | zero => simp [fixFilt]
  | succ i ih =>
    rintro _ ⟨w, hw, rfl⟩ t
    have : ρ t (T w) - T w = T (ρ (β.symm t) w - w) := by
      rw [map_sub, hT, MulEquiv.apply_symm_apply]
    rw [this]
    exact ih ⟨_, hw _, rfl⟩

section PGroup

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) W] [Finite W]

/-- A `p`-group acting linearly on a nonzero finite `F_p`-module fixes a nonzero vector: the orbits
of size greater than one have size divisible by `p`, and `0` is fixed (`group:reduction-to-trivial-coefficients`). -/
theorem exists_fixed_ne_zero (hS : IsPGroup p S) (ρ : Representation (ZMod p) S W)
    [Nontrivial W] : ∃ w : W, w ≠ 0 ∧ ∀ s, ρ s w = w := by
  let _ : MulAction S W := (repAction ρ).toMulAction
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  have hcard : p ∣ Nat.card W := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    exact dvd_pow_self p (Module.finrank_pos (R := ZMod p) (M := W)).ne'
  obtain ⟨w, hw, hne⟩ := hS.exists_fixed_point_of_prime_dvd_card_of_fixed_point W hcard
    (a := 0) fun s => map_zero (ρ s)
  exact ⟨w, hne.symm, fun s => hw s⟩

/-- A proper `S`-invariant step of the filtration grows strictly: `(B/B_i)^S ≠ 0`. -/
theorem fixFilt_lt_succ (hS : IsPGroup p S) {ρ : Representation (ZMod p) S W} {i : ℕ}
    (hne : fixFilt ρ i ≠ ⊤) : fixFilt ρ i < fixFilt ρ (i + 1) := by
  have : Nontrivial (W ⧸ fixFilt ρ i) := Submodule.Quotient.nontrivial_iff.2 hne
  have : Finite (W ⧸ fixFilt ρ i) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  obtain ⟨x, hx0, hfix⟩ := exists_fixed_ne_zero hS
    (ρ.quotient (fixFilt ρ i) fun s _ hw => fixFilt_invariant i s hw)
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
  refine lt_of_le_of_ne (fixFilt_le_succ i) fun h => hx0 ?_
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, h]
  intro s
  have := hfix s
  simp only [Representation.quotient_apply, Submodule.mkQ_apply, Submodule.mapQ_apply] at this
  exact (Submodule.Quotient.eq _).1 this

/-- **The fixed-point filtration** (`group:reduction-to-trivial-coefficients`, in the proof of `group:h1-transport` and
`group:h2-transport`). Let `S` be a `p`-group acting on a finite `F_p`-module `B`, and filter `B`
by `B_0 = 0`, `B_{i+1}/B_i = (B/B_i)^S` (`fixFilt`).

1. The filtration is increasing and reaches `B` after at most `dim B` steps, because each nonzero
   quotient `B/B_i` has a nonzero fixed vector (`exists_fixed_ne_zero`).
2. Each `B_i` is `S`-invariant, and the grades `B_{i+1}/B_i` are trivial `S`-modules.
3. The filtration is invariant under every compatible pair `(T, β)` with `β` an automorphism of `S`
   (`T ρ(s) = ρ(β s) T`), so the stabilizer `K` of `S` acts on each grade. -/
theorem fixed_filtration (hS : IsPGroup p S) (ρ : Representation (ZMod p) S W) :
    fixFilt ρ 0 = ⊥ ∧ fixFilt ρ (Module.finrank (ZMod p) W) = ⊤ ∧
      (∀ i, fixFilt ρ i ≤ fixFilt ρ (i + 1)) ∧
      (∀ i s w, w ∈ fixFilt ρ i → ρ s w ∈ fixFilt ρ i) ∧
      (∀ i s w, w ∈ fixFilt ρ (i + 1) → ρ s w - w ∈ fixFilt ρ i) ∧
      ∀ (T : W →ₗ[ZMod p] W) (β : S ≃* S), (∀ s w, T (ρ s w) = ρ (β s) (T w)) →
        ∀ i, (fixFilt ρ i).map T ≤ fixFilt ρ i := by
  have : Module.Finite (ZMod p) W := Module.Finite.of_finite
  refine ⟨rfl, ?_, fixFilt_le_succ, fun i s _ hw => fixFilt_invariant i s hw,
    fun _ s _ hw => hw s, fun T β hT => fixFilt_map_le T β hT⟩
  -- the dimension grows by one at each step until the filtration reaches `B`
  have key : ∀ i, fixFilt ρ i = ⊤ ∨ i ≤ Module.finrank (ZMod p) (fixFilt ρ i) := by
    intro i
    induction i with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ i ih =>
      by_cases htop : fixFilt ρ i = ⊤
      · exact Or.inl (top_le_iff.1 (htop ▸ fixFilt_le_succ i))
      · refine Or.inr ?_
        have := Submodule.finrank_lt_finrank_of_lt (fixFilt_lt_succ hS htop)
        have := ih.resolve_left htop
        omega
  rcases key (Module.finrank (ZMod p) W) with h | h
  · exact h
  · exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h)

end PGroup

end FixedFiltration

/-! ## Grades of cohomology subquotients -/

section Subquotients

variable {k X Y Z : Type*} [CommRing k] [AddCommGroup X] [Module k X] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Z] [Module k Z]

/-- The kernel identification behind `cohomology_grade_subquotients`: for `φ : X → Y`, `λ : X → Z`,
`P ≤ N ≤ Y` and `u` with `φ u ∈ N`, `φ u ∈ (N ∩ φ(ker λ)) + P` exactly when
`λ u ∈ λ(φ⁻¹ P)`. -/
theorem mem_grade_iff (φ : X →ₗ[k] Y) (lam : X →ₗ[k] Z) {N P : Submodule k Y} (hPN : P ≤ N)
    {u : X} (hu : φ u ∈ N) :
    φ u ∈ (N ⊓ (LinearMap.ker lam).map φ) ⊔ P ↔ lam u ∈ (P.comap φ).map lam := by
  constructor
  · intro h
    obtain ⟨y, ⟨-, v, hv, rfl⟩, q, hq, hyq⟩ := Submodule.mem_sup.1 h
    refine ⟨u - v, ?_, ?_⟩
    · show φ (u - v) ∈ P
      rw [map_sub, ← hyq, add_sub_cancel_left]; exact hq
    · rw [map_sub, LinearMap.mem_ker.1 hv, sub_zero]
  · rintro ⟨e, he, hle⟩
    refine Submodule.mem_sup.2 ⟨φ (u - e), ⟨?_, u - e, ?_, rfl⟩, φ e, he, by simp⟩
    · rw [map_sub]; exact sub_mem hu (hPN he)
    · show lam (u - e) = 0
      rw [map_sub, hle, sub_self]

/-- `W_F = ((N ∩ F) + P)/P` as a subspace of `Y / P`. -/
abbrev subq (N P F : Submodule k Y) : Submodule k (Y ⧸ P) := (N ⊓ F).map P.mkQ

/-- The grade isomorphism: `W_k / W_{k-1} ≅ λ(φ⁻¹ N) / λ(φ⁻¹ P)`, where `W_k` is the image of
`N ∩ im φ` and `W_{k-1}` that of `N ∩ φ(ker λ)` in `Y / P`. -/
theorem nonempty_grade_equiv (φ : X →ₗ[k] Y) (lam : X →ₗ[k] Z) {N P : Submodule k Y}
    (hPN : P ≤ N) :
    Nonempty (((subq N P (LinearMap.range φ)) ⧸
        (subq N P ((LinearMap.ker lam).map φ)).comap (subq N P (LinearMap.range φ)).subtype) ≃ₗ[k]
      (((N.comap φ).map lam) ⧸ ((P.comap φ).map lam).comap ((N.comap φ).map lam).subtype)) := by
  set A := N.comap φ
  set W := subq N P (LinearMap.range φ)
  set W' := subq N P ((LinearMap.ker lam).map φ)
  set T := (N.comap φ).map lam
  set T' := (P.comap φ).map lam
  -- `A → W`, `u ↦ [φ u]`
  let f1 : A →ₗ[k] W :=
    { toFun := fun u => ⟨P.mkQ (φ u), φ u, ⟨u.2, u, rfl⟩, rfl⟩
      map_add' := fun u v => by ext; simp
      map_smul' := fun a u => by ext; simp }
  let f2 : A →ₗ[k] T :=
    { toFun := fun u => ⟨lam u, u, u.2, rfl⟩
      map_add' := fun u v => by ext; simp
      map_smul' := fun a u => by ext; simp }
  have hf1 : Function.Surjective f1 := by
    rintro ⟨_, y, ⟨hyN, u, rfl⟩, rfl⟩
    exact ⟨⟨u, hyN⟩, rfl⟩
  have hf2 : Function.Surjective f2 := by
    rintro ⟨_, u, hu, rfl⟩
    exact ⟨⟨u, hu⟩, rfl⟩
  let g1 := (W'.comap W.subtype).mkQ ∘ₗ f1
  let g2 := (T'.comap T.subtype).mkQ ∘ₗ f2
  have hg1 : Function.Surjective g1 :=
    (Submodule.mkQ_surjective _).comp hf1
  have hg2 : Function.Surjective g2 :=
    (Submodule.mkQ_surjective _).comp hf2
  have hker : LinearMap.ker g1 = LinearMap.ker g2 := by
    ext u
    simp only [g1, g2, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply]
    have key := mem_grade_iff φ lam hPN u.2
    constructor
    · rintro ⟨y, ⟨hyN, hyF⟩, hy⟩
      apply key.1
      have : φ u - y ∈ P := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
        simp only [f1, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply] at hy
        rw [← hy, sub_self]
      rw [show φ u = y + (φ u - y) by abel]
      exact Submodule.add_mem_sup ⟨hyN, hyF⟩ this
    · intro h
      obtain ⟨y, hy, q, hq, hyq⟩ := Submodule.mem_sup.1 (key.2 h)
      refine ⟨y, hy, ?_⟩
      simp only [f1, LinearMap.coe_mk, AddHom.coe_mk, Submodule.mkQ_apply]
      rw [← hyq, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero P).2 hq, add_zero]
  exact ⟨(g1.quotKerEquivOfSurjective hg1).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ g2.quotKerEquivOfSurjective hg2⟩

/-- Pulling back along a linear map with image `F`: `inf⁻¹(N ∩ F)/inf⁻¹(P ∩ F)
≅ (N ∩ F)/(P ∩ F)`. -/
theorem nonempty_infl_equiv {X' : Type*} [AddCommGroup X'] [Module k X'] (inf : X' →ₗ[k] Y)
    (N P : Submodule k Y) :
    Nonempty ((↥((N ⊓ LinearMap.range inf).comap inf) ⧸
        ((P ⊓ LinearMap.range inf).comap inf).comap ((N ⊓ LinearMap.range inf).comap inf).subtype)
      ≃ₗ[k] (↥(N ⊓ LinearMap.range inf) ⧸
        (P ⊓ LinearMap.range inf).comap (N ⊓ LinearMap.range inf).subtype)) := by
  set F := LinearMap.range inf
  let f : ↥((N ⊓ F).comap inf) →ₗ[k] ↥(N ⊓ F) :=
    { toFun := fun u => ⟨inf u, u.2⟩
      map_add' := fun u v => by ext; exact map_add inf (u : X') v
      map_smul' := fun a u => by ext; exact map_smul inf a (u : X') }
  have hf : Function.Surjective f := by
    rintro ⟨y, hyN, x, rfl⟩; exact ⟨⟨x, hyN, x, rfl⟩, rfl⟩
  let g := ((P ⊓ F).comap (N ⊓ F).subtype).mkQ ∘ₗ f
  have hg : Function.Surjective g := (Submodule.mkQ_surjective _).comp hf
  have hker : LinearMap.ker g = ((P ⊓ F).comap inf).comap ((N ⊓ F).comap inf).subtype := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    rfl
  exact ⟨Submodule.quotEquivOfEq _ _ hker.symm ≪≫ₗ g.quotKerEquivOfSurjective hg⟩

/-- **Grades of cohomology subquotients** (`group:restriction-sylow-subgroup`, `group:reduction-to-trivial-coefficients`, `group:degree-two`, in the
proof of `group:h1-transport` and `group:h2-transport`), the linear-algebra core.

*Coefficient grades* (`group:reduction-to-trivial-coefficients`, degrees one and two). Let
`φ : H^j(S, B_i) → H^j(S, B)` and `λ : H^j(S, B_i) → H^j(S, D_i)` be the maps of the coefficient
sequence `B_{i-1} → B_i → D_i`, and `F_i = im φ`. The paper shows `φ(ker λ) ≤ F_{i-1}`; the
reverse inclusion holds because classes from `B_{i-1}` map to zero in `D_i`, and the statement
takes `F_{i-1} = φ(ker λ)` as a hypothesis. For `P ≤ N ≤ H^j(S, B)`, put
`W_i = ((N ∩ F_i) + P)/P`. Then `W_i / W_{i-1} ≅ λ(φ⁻¹ N) / λ(φ⁻¹ P)`, a subquotient of
`H^j(S, D_i)`, with numerator and denominator obtained by images and inverse images.

*Restriction* (`group:restriction-sylow-subgroup`). For a linear map `res` with kernel `F`,
`W / W_F ≅ res(N)/res(P)`. With `res` the restriction to a Sylow subgroup, injective by
`group:restriction-average`, `W_F = 0` and `W ≅ res(N)/res(P)`.

*Inflation* (`group:degree-two`). For any linear `inf` with image `F`,
`inf⁻¹(N ∩ F)/inf⁻¹(P ∩ F) ≅ (N ∩ F)/(P ∩ F)`; the denominator contains `ker inf`.

*Equivariance* (`group:reduction-to-trivial-coefficients`). If `T_X, T_Y, T_Z` commute with `φ, λ` and `T_Y` preserves `N` and
`P`, then `T_Z` preserves `λ(φ⁻¹ N)` and `λ(φ⁻¹ P)`. -/
theorem cohomology_grade_subquotients :
    -- coefficient grades
    (∀ (φ : X →ₗ[k] Y) (lam : X →ₗ[k] Z) (N P Fprev : Submodule k Y), P ≤ N →
      Fprev = (LinearMap.ker lam).map φ →
      Nonempty (((subq N P (LinearMap.range φ)) ⧸
        (subq N P Fprev).comap (subq N P (LinearMap.range φ)).subtype) ≃ₗ[k]
      (((N.comap φ).map lam) ⧸ ((P.comap φ).map lam).comap ((N.comap φ).map lam).subtype))) ∧
    -- restriction
    (∀ (res : Y →ₗ[k] Z) (N P : Submodule k Y), P ≤ N →
      Nonempty (((subq N P ⊤) ⧸ (subq N P (LinearMap.ker res)).comap (subq N P ⊤).subtype) ≃ₗ[k]
        ((N.map res) ⧸ (P.map res).comap (N.map res).subtype))) ∧
    -- inflation
    (∀ (inf : X →ₗ[k] Y) (N P : Submodule k Y),
      Nonempty ((↥((N ⊓ LinearMap.range inf).comap inf) ⧸
        ((P ⊓ LinearMap.range inf).comap inf).comap ((N ⊓ LinearMap.range inf).comap inf).subtype)
      ≃ₗ[k] (↥(N ⊓ LinearMap.range inf) ⧸
        (P ⊓ LinearMap.range inf).comap (N ⊓ LinearMap.range inf).subtype))) ∧
    -- equivariance
    (∀ (φ : X →ₗ[k] Y) (lam : X →ₗ[k] Z) (N P : Submodule k Y) (TX : X →ₗ[k] X)
      (TY : Y →ₗ[k] Y) (TZ : Z →ₗ[k] Z), φ ∘ₗ TX = TY ∘ₗ φ → lam ∘ₗ TX = TZ ∘ₗ lam →
      N.map TY ≤ N → P.map TY ≤ P →
      ((N.comap φ).map lam).map TZ ≤ (N.comap φ).map lam ∧
        ((P.comap φ).map lam).map TZ ≤ (P.comap φ).map lam) := by
  refine ⟨fun φ lam N P Fprev hPN hex => hex ▸ nonempty_grade_equiv φ lam hPN, ?_,
    nonempty_infl_equiv, ?_⟩
  · intro res N P hPN
    have := nonempty_grade_equiv LinearMap.id res hPN
    rwa [LinearMap.range_id, Submodule.map_id, Submodule.comap_id, Submodule.comap_id] at this
  · intro φ lam N P TX TY TZ hφ hlam hN hP
    have aux : ∀ M : Submodule k Y, M.map TY ≤ M →
        ((M.comap φ).map lam).map TZ ≤ (M.comap φ).map lam := by
      intro M hM
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨TX x, ?_, ?_⟩
      · show φ (TX x) ∈ M
        rw [← LinearMap.comp_apply, hφ, LinearMap.comp_apply]
        exact hM ⟨φ x, hx, rfl⟩
      · rw [← LinearMap.comp_apply, hlam, LinearMap.comp_apply]
    exact ⟨aux N hN, aux P hP⟩

end Subquotients

end GroupIso.GroupIsoSec
