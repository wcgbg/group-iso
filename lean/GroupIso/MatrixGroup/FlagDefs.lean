import GroupIso.MatrixGroup.Input
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.LinearMaps
import Mathlib.Algebra.Module.Torsion.Basic

/-!
# Step 1: invariant composition flags and primitive blocks (definitions)

`matrix:step-1-invariant-subspaces-imprimitive-systems` (Step 1, with `thm:group-1` at `thm:group-1`), proof `thm:group-1`. The
algorithmic statement `thm_group_1` is in `GroupIso.MatrixGroup.Flags`, which imports its proof
(`GroupIso.MatrixGroup.Alg`); the definitions below are used by that proof.

* `FlagOut`, `FlagOut.Spec`: the output of `thm:group-1` and its specification. The output lists
  spanning vectors of the flag `V_1 < ⋯ < V_ℓ` and, for each factor `V_{i+1}/V_i`, spanning
  vectors of lifts of its blocks. The specification is phrased with the relative-subspace
  vocabulary of `GroupIso.MatrixGroup.Linear`; since `O_p(H)` acts trivially on the graded space,
  statements about `G = H/O_p(H)` acting on it are statements about `H`.
* `thm_group_1_kernel` (proved): the mathematical core of item 1 (`thm:group-1`). For any
  invariant composition flag of a group `H ≤ GL(V)` over a finite field of characteristic `p`,
  the kernel of the action on the associated graded space is `O_p(H)`.
* `exists_fixed_mod` (proved): a `p`-group acting on a nonzero finite quotient `U/L` in
  characteristic `p` has a nonzero fixed vector (`thm:group-1`).
-/

namespace GroupIso.MatrixGroup

open Turing.MultiTapeTM

section Kernel

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem glin_mul_apply (g h : GLin K V) (v : V) :
    ((g * h : GLin K V) : V →ₗ[K] V) v = (g : V →ₗ[K] V) ((h : V →ₗ[K] V) v) := rfl

theorem glin_one_apply (v : V) : ((1 : GLin K V) : V →ₗ[K] V) v = v := rfl

theorem glin_apply_inv_apply (g : GLin K V) (v : V) :
    (g : V →ₗ[K] V) (((g⁻¹ : GLin K V) : V →ₗ[K] V) v) = v := by
  rw [← glin_mul_apply, mul_inv_cancel, glin_one_apply]

theorem glin_inv_apply_apply (g : GLin K V) (v : V) :
    ((g⁻¹ : GLin K V) : V →ₗ[K] V) ((g : V →ₗ[K] V) v) = v := by
  rw [← glin_mul_apply, inv_mul_cancel, glin_one_apply]

/-- The graded kernel is a normal subgroup when the flag is invariant. -/
def gradedKerSub (S : Subgroup (GLin K V)) (ℓ : ℕ) (F : ℕ → Submodule K V)
    (hinv : ∀ i ≤ ℓ, IsInvariant S (F i)) : Subgroup S where
  carrier := gradedKer S ℓ F
  one_mem' := fun i _ v _ => by simp
  mul_mem' := fun {g h} hg hh i hi v hv => by
    have h1 := hh i hi v hv
    have h2 := hg i hi v hv
    have h3 : ((g : GLin K V) : V →ₗ[K] V) (((h : GLin K V) : V →ₗ[K] V) v - v) ∈ F i :=
      hinv i hi.le g g.2 _ h1
    have e : (((g * h : S) : GLin K V) : V →ₗ[K] V) v - v =
        ((g : GLin K V) : V →ₗ[K] V) (((h : GLin K V) : V →ₗ[K] V) v - v) +
          (((g : GLin K V) : V →ₗ[K] V) v - v) := by
      rw [Subgroup.coe_mul, glin_mul_apply, map_sub]; abel
    rw [e]; exact (F i).add_mem h3 h2
  inv_mem' := fun {h} hh i hi v hv => by
    have hv' : (((h⁻¹ : S) : GLin K V) : V →ₗ[K] V) v ∈ F (i + 1) :=
      hinv (i + 1) hi (h⁻¹ : S) (h⁻¹ : S).2 v hv
    have h1 := hh i hi _ hv'
    rw [Subgroup.coe_inv, glin_apply_inv_apply] at h1
    rw [← neg_sub]; exact (F i).neg_mem h1

theorem gradedKerSub_normal (S : Subgroup (GLin K V)) (ℓ : ℕ) (F : ℕ → Submodule K V)
    (hinv : ∀ i ≤ ℓ, IsInvariant S (F i)) : (gradedKerSub S ℓ F hinv).Normal where
  conj_mem h hh g i hi v hv := by
    have hv' : (((g⁻¹ : S) : GLin K V) : V →ₗ[K] V) v ∈ F (i + 1) :=
      hinv (i + 1) hi (g⁻¹ : S) (g⁻¹ : S).2 v hv
    have h1 := hh i hi _ hv'
    have h2 := hinv i hi.le g g.2 _ h1
    have e : (((g * h * g⁻¹ : S) : GLin K V) : V →ₗ[K] V) v - v =
        ((g : GLin K V) : V →ₗ[K] V) ((((h : S) : GLin K V) : V →ₗ[K] V)
          ((((g⁻¹ : S) : GLin K V) : V →ₗ[K] V) v) - (((g⁻¹ : S) : GLin K V) : V →ₗ[K] V) v) := by
      rw [map_sub, Subgroup.coe_mul, Subgroup.coe_mul, glin_mul_apply, glin_mul_apply,
        Subgroup.coe_inv, glin_apply_inv_apply]
    rw [e]; exact h2

variable [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]

omit [Fintype K] in
/-- A unipotent-on-the-flag element has `p`-power order. -/
theorem gradedKer_pow_eq_one (ℓ : ℕ)
    (F : ℕ → Submodule K V) (h0 : F 0 = ⊥) (htop : F ℓ = ⊤) (h : GLin K V)
    (hh : ∀ i < ℓ, ∀ v ∈ F (i + 1), (h : V →ₗ[K] V) v - v ∈ F i) :
    h ^ p ^ ℓ = 1 := by
  set N : Module.End K V := (h : V →ₗ[K] V) - 1 with hN
  have hstep : ∀ j ≤ ℓ, ∀ v : V, (N ^ j) v ∈ F (ℓ - j) := by
    intro j
    induction j with
    | zero => intro _ v; simp [htop]
    | succ j ih =>
      intro hj v
      have := ih (Nat.le_of_succ_le hj) v
      rw [show ℓ - j = (ℓ - (j + 1)) + 1 by omega] at this
      have h2 := hh (ℓ - (j + 1)) (by omega) _ this
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      simpa [hN] using h2
  have hNl : N ^ ℓ = 0 := by
    ext v
    have := hstep ℓ le_rfl v
    rw [Nat.sub_self, h0, Submodule.mem_bot] at this
    simpa using this
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact Subsingleton.elim _ _
  · obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have : CharP (Module.End K V) p :=
      Module.charP_end ⟨x, (Ideal.torsionOf_eq_bot_iff_of_isTorsionFree (R := K) x).2 hx⟩
    have e : (h : V →ₗ[K] V) = 1 + N := by rw [hN]; abel
    rw [e, add_pow_char_pow_of_commute p ℓ (Commute.one_left N), one_pow]
    have : N ^ p ^ ℓ = 0 := by
      have hle : ℓ ≤ p ^ ℓ := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
      rw [← Nat.sub_add_cancel hle, pow_add, hNl, mul_zero]
    rw [this, add_zero]

/-- A `p`-group acting on a nonzero finite quotient `U/L` in characteristic `p` fixes a nonzero
vector of `U/L` (`thm:group-1`). -/
theorem exists_fixed_mod [FiniteDimensional K V] (P : Subgroup (GLin K V)) (hP : IsPGroup p P)
    {L U : Submodule K V} (hLU : L < U) (hU : ∀ g ∈ P, ∀ u ∈ U, (g : V →ₗ[K] V) u ∈ U)
    (hL : ∀ g ∈ P, ∀ u ∈ L, (g : V →ₗ[K] V) u ∈ L) :
    ∃ v ∈ U, v ∉ L ∧ ∀ g ∈ P, (g : V →ₗ[K] V) v - v ∈ L := by
  classical
  have : Finite V := Module.finite_of_finite K
  set L' : Submodule K U := L.comap U.subtype
  let φ : P → (U ⧸ L') →ₗ[K] (U ⧸ L') := fun g =>
    L'.mapQ L' (((g : GLin K V) : V →ₗ[K] V).restrict (hU g g.2)) (fun u hu => hL g g.2 _ hu)
  let act : MulAction P (U ⧸ L') :=
    { smul := fun g q => φ g q
      one_smul := fun q => by
        induction q using Submodule.Quotient.induction_on with
        | H u => rfl
      mul_smul := fun g h q => by
        induction q using Submodule.Quotient.induction_on with
        | H u =>
          show φ (g * h) _ = φ g (φ h _)
          simp only [φ]
          rfl }
  have : Finite (U ⧸ L') := Module.finite_of_finite K
  have hcard := IsPGroup.card_modEq_card_fixedPoints (α := U ⧸ L') hP
  -- `p` divides the order of the nonzero quotient
  have hnt : Nontrivial (U ⧸ L') := by
    obtain ⟨u, huU, huL⟩ := IsConcreteLE.exists_of_lt hLU
    refine ⟨⟨Submodule.Quotient.mk ⟨u, huU⟩, 0, ?_⟩⟩
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    exact huL
  have hdvd : p ∣ Nat.card (U ⧸ L') := by
    rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card]
    obtain ⟨n, _, hn⟩ := FiniteField.card K p
    rw [hn, ← pow_mul]
    exact dvd_pow_self p (Nat.mul_ne_zero (PNat.ne_zero n) Module.finrank_pos.ne')
  -- hence there is a nonzero fixed point
  have hfix : ∃ q ∈ MulAction.fixedPoints P (U ⧸ L'), q ≠ 0 := by
    by_contra hne
    push Not at hne
    have h1 : Nat.card (MulAction.fixedPoints P (U ⧸ L')) = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      refine ⟨⟨0, fun g => ?_⟩, fun q => Subtype.ext (hne q.1 q.2)⟩
      exact map_zero (φ g)
    rw [h1] at hcard
    have h10 : 1 ≡ 0 [MOD p] := hcard.symm.trans ((Nat.modEq_zero_iff_dvd).2 hdvd)
    have hp1 : p ∣ 1 := (Nat.modEq_zero_iff_dvd).1 h10
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hp1)
  obtain ⟨q, hq, hq0⟩ := hfix
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective L' q
  refine ⟨u, u.2, fun hu => hq0 ((Submodule.Quotient.mk_eq_zero L').2 hu), fun g hg => ?_⟩
  have := hq ⟨g, hg⟩
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ at this
  rw [Submodule.Quotient.eq] at this
  exact this

/-- **`thm:group-1`**, item 1, mathematical core (`thm:group-1`, proof of `thm:group-1`). For an
invariant composition flag of `H ≤ GL(V)` over a finite field of characteristic `p`, the kernel
of the action of `H` on the associated graded space is `O_p(H)`. -/
theorem thm_group_1_kernel [FiniteDimensional K V] (H : Subgroup (GLin K V)) {ℓ : ℕ}
    {F : ℕ → Submodule K V} (hF : IsCompositionFlag H ℓ F) :
    gradedKer H ℓ F = (pCore p H : Set H) := by
  apply Set.Subset.antisymm
  · intro h hh
    have hp : IsPGroup p (gradedKerSub H ℓ F hF.invariant) := fun x => by
      refine ⟨ℓ, Subtype.ext (Subtype.ext ?_)⟩
      simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
      exact gradedKer_pow_eq_one ℓ F hF.zero hF.top _ x.2
    exact le_pCore (gradedKerSub_normal H ℓ F hF.invariant) hp hh
  · intro h hh i hi v hv
    have hPn := pCore_normal p H
    let Fsub : Submodule K V :=
      { carrier := {v | v ∈ F (i + 1) ∧ ∀ g ∈ pCore p H, ((g : GLin K V) : V →ₗ[K] V) v - v ∈ F i}
        add_mem' := fun {a b} ha hb => ⟨(F (i + 1)).add_mem ha.1 hb.1, fun g hg => by
          rw [map_add, show ((g : GLin K V) : V →ₗ[K] V) a + ((g : GLin K V) : V →ₗ[K] V) b -
            (a + b) = (((g : GLin K V) : V →ₗ[K] V) a - a) +
              (((g : GLin K V) : V →ₗ[K] V) b - b) by abel]
          exact (F i).add_mem (ha.2 g hg) (hb.2 g hg)⟩
        zero_mem' := ⟨(F (i + 1)).zero_mem, fun g _ => by simp⟩
        smul_mem' := fun c a ha => ⟨(F (i + 1)).smul_mem c ha.1, fun g hg => by
          rw [map_smul, ← smul_sub]; exact (F i).smul_mem c (ha.2 g hg)⟩ }
    have hinvF : IsInvariant H Fsub := by
      intro s hs a ha
      refine ⟨hF.invariant (i + 1) hi s hs a ha.1, fun g hg => ?_⟩
      have hc : (⟨s, hs⟩ : H)⁻¹ * g * ⟨s, hs⟩ ∈ pCore p H := by
        have := hPn.conj_mem g hg (⟨s, hs⟩ : H)⁻¹
        simpa using this
      have h1 := ha.2 _ hc
      have h2 := hF.invariant i hi.le s hs _ h1
      have e : (s : V →ₗ[K] V) (((((⟨s, hs⟩ : H)⁻¹ * g * ⟨s, hs⟩ : H) : GLin K V) :
          V →ₗ[K] V) a - a) =
          ((g : GLin K V) : V →ₗ[K] V) ((s : V →ₗ[K] V) a) - (s : V →ₗ[K] V) a := by
        rw [map_sub, Subgroup.coe_mul, Subgroup.coe_mul, glin_mul_apply, glin_mul_apply,
          Subgroup.coe_inv]
        simp only
        rw [glin_apply_inv_apply]
      rwa [e] at h2
    have hle1 : F i ≤ Fsub := fun a ha =>
      ⟨(hF.irreducible i hi).1.le ha, fun g _ =>
        (F i).sub_mem (hF.invariant i hi.le g g.2 a ha) ha⟩
    have hle2 : Fsub ≤ F (i + 1) := fun a ha => ha.1
    rcases (hF.irreducible i hi).2 Fsub hinvF hle1 hle2 with heq | heq
    · exfalso
      have hP' : IsPGroup p ((pCore p H).map H.subtype) := (isPGroup_pCore p H).map _
      obtain ⟨w, hw, hwF, hfix⟩ := exists_fixed_mod (p := p) ((pCore p H).map H.subtype) hP'
        (hF.irreducible i hi).1
        (fun g hg u hu => by
          obtain ⟨x, _, rfl⟩ := hg
          exact hF.invariant (i + 1) hi x x.2 u hu)
        (fun g hg u hu => by
          obtain ⟨x, _, rfl⟩ := hg
          exact hF.invariant i hi.le x x.2 u hu)
      have : w ∈ Fsub := ⟨hw, fun g hg => hfix g ⟨g, hg, rfl⟩⟩
      rw [heq] at this
      exact hwF this
    · have : v ∈ Fsub := by rw [heq]; exact hv
      exact this.2 h hh

end Kernel

/-! ## The algorithmic statement -/

/-- The output of `thm:group-1`: spanning vectors of `V_1, …, V_ℓ`, and for each `i < ℓ` the
blocks of `V_{i+1}/V_i`, each given by spanning vectors of a lift (the block is
`V_i + span`). -/
abbrev FlagOut : Type := List (List FVec) × List (List (List FVec))

/-- The encoding of `FlagOut`. -/
noncomputable abbrev encFlagOut : FlagOut ↪ List Bool :=
  encPair (encList (encList QTMTInst.encFVec)) (encList (encList (encList QTMTInst.encFVec)))

namespace FlagOut

variable (p d : ℕ) (o : FlagOut)

/-- The length `ℓ` of the flag. -/
def len : ℕ := o.1.length

/-- The flag `V_0 = 0 < V_1 < ⋯ < V_ℓ`. -/
def flag (i : ℕ) : Submodule (ZMod p) (Vec p d) :=
  if i = 0 then ⊥ else vecSpan p d (o.1.getD (i - 1) [])

/-- The number of blocks of `V_{i+1}/V_i`. -/
def nblocks (i : ℕ) : ℕ := (o.2.getD i []).length

/-- The lift `V_i + span(⋯) ≤ V_{i+1}` of the `a`-th block of `V_{i+1}/V_i`. -/
def block (i : ℕ) (a : ℕ) : Submodule (ZMod p) (Vec p d) :=
  flag p d o i ⊔ vecSpan p d ((o.2.getD i []).getD a [])

/-- All blocks `W_1, …, W_t`, relabelled (`matrix:step-2-large-local-components-diagonal-links`), as pairs (layer, index). -/
def blockIdx : List (ℕ × ℕ) :=
  (List.range (len o)).flatMap fun i => (List.range (nblocks o i)).map fun a => (i, a)

/-- The number `t` of blocks. -/
def t : ℕ := (blockIdx o).length

/-- The block `W_s = U s / L s`: its lower subspace. -/
def L (s : ℕ) : Submodule (ZMod p) (Vec p d) := flag p d o ((blockIdx o).getD s (0, 0)).1

/-- The block `W_s = U s / L s`: its upper subspace. -/
def U (s : ℕ) : Submodule (ZMod p) (Vec p d) :=
  block p d o ((blockIdx o).getD s (0, 0)).1 ((blockIdx o).getD s (0, 0)).2

/-- The prime-field dimension `d_s` of the block `W_s`. -/
noncomputable def dim (s : ℕ) : ℕ := Module.finrank (ZMod p) (U p d o s) - Module.finrank (ZMod p) (L p d o s)

/-- **Specification of `thm:group-1`** for `H ≤ GL(d, p)`. Item 1: an
invariant composition flag whose graded kernel is `O_p(H)`. Item 2: each `V_{i+1}/V_i` is a
direct sum of blocks permuted transitively by `H` (equivalently by `G = H/O_p(H)`: `O_p(H)` acts
trivially on the graded space), each block stabiliser acting irreducibly and linearly
primitively on its block. -/
structure Spec (H : Subgroup (GLin (ZMod p) (Vec p d))) : Prop where
  wf : (∀ l ∈ o.1, ∀ v ∈ l, WellFormedVec p 1 d v) ∧
    ∀ l ∈ o.2, ∀ l' ∈ l, ∀ v ∈ l', WellFormedVec p 1 d v
  isFlag : IsCompositionFlag H (len o) (flag p d o)
  kernel : gradedKer H (len o) (flag p d o) = (pCore p H : Set H)
  blocks_len : o.2.length = len o
  decomp : ∀ i < len o, IsDecompRel (k := nblocks o i) (flag p d o i) (flag p d o (i + 1))
    (fun a => block p d o i a)
  permuted : ∀ i < len o, IsPermutedBy H (k := nblocks o i) (fun a => block p d o i a)
  transitive : ∀ i < len o, IsTransitiveOn H (k := nblocks o i) (fun a => block p d o i a)
  primitive : ∀ i < len o, ∀ a < nblocks o i,
    IsLinearlyPrimitiveRel (stabSub H (block p d o i a)) (flag p d o i) (block p d o i a)

end FlagOut

end GroupIso.MatrixGroup
