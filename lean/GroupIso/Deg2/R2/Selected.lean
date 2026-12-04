import GroupIso.Deg2.R2.Convert
import GroupIso.Deg2.R2.Classical
import GroupIso.Deg2.R2b.Nonalt
import GroupIso.Deg2.R2b.SelSplit

/-!
# The selected classical product of a prepared call

`transport:structural-guarantees-recursive-data` (the paragraph before `transport:joint-core` and its first part; proof of `transport:joint-core`), with `thm:large-component`(2)–(4) (`thm:large-component`), `lem:multiplicity-bound`
(`lem:multiplicity-bound`) and `def:explicit-classical-central-product`.

`Prepared` asks for an explicit central product `cp` of classical groups (`CentralProductPres`,
with forms and generators of each factor). This file reduces it to the same data in the
vocabulary of §5, classical matrix groups `T_t ≤ GL(n_t, K_t)` in natural coordinates
(`SelectedData`), through `classicalFactor_exists` (`Deg2/R2/Classical.lean`):

* `SelectedData R f cst`: classical matrix groups `T_t` in the stable range over valid presented
  fields of characteristic `p`, with central quotients of order above `T_cl`, and a homomorphism
  `π : ∏_t T_t → A` with the conditions of `Prepared` (normal image of index at most `p^{c d}`,
  natural or dual modules on each active factor).
* `selected_classical` (`transport:joint-core`, first part; proved from the sub-steps
  `GroupIso.Deg2.R2b.selected_structure` and `GroupIso.Deg2.R2b.selected_index` of
  `Deg2/R2b/SelSplit.lean`): a call keeping exactly the active factors moved by the selected
  product `D` has `SelectedData`.
* `classical_nonalternating` (proved, `GroupIso.Deg2.R2b.classical_nonalternating'`): the classical
  groups in the stable range are not alternating modulo their centres (`transport:structural-guarantees-recursive-data`).
* `cpOf`, `prepared_of_data` (proved): the central product with the factors of
  `classicalFactor_exists` and no central tuples; `SelectedData` gives `Prepared`.
* `prepared_of_kept` (proved from `selected_classical`).
-/

namespace GroupIso.Deg2.R2

open GroupIso.Deg2.Alg GroupIso.MatrixGroup

noncomputable section

/-! ### Classical matrix groups and their natural actions -/

/-- The natural action of `x ∈ ∏_t T_t` on the natural module of `T_t`, or on its dual. -/
def natMat {k : ℕ} {Fd : Fin k → FieldPres} {n : Fin k → ℕ}
    (T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K)) (t : Fin k) (dual : Bool)
    (x : (t : Fin k) → ↥(T t)) : Matrix (Fin (n t)) (Fin (n t)) (Fd t).K :=
  if dual then Matrix.transpose (((x t : GL (Fin (n t)) (Fd t).K)⁻¹ : GL (Fin (n t)) (Fd t).K) :
    Matrix (Fin (n t)) (Fin (n t)) (Fd t).K)
  else ((x t : GL (Fin (n t)) (Fd t).K) : Matrix (Fin (n t)) (Fin (n t)) (Fd t).K)

variable (R : RootPar)

/-- **The selected classical product in the vocabulary of §5** (`transport:structural-guarantees-recursive-data`): for every
representation of the call `f`, classical matrix groups `T_t ≤ GL(n_t, K_t)`, `t < k`, in natural
coordinates in the stable range (`IsClassicalMatrixGroup 64 32`, as in `CoordSpec`), over valid
presented fields of characteristic `p`, with `|T_t/Z(T_t)| > T_cl = p^{C_* d}`, and a homomorphism
`π` from `∏_t T_t` into the image `A` of the group on the active factors, with normal image of
index at most `p^{c d}`, acting trivially outside the active factors and on each active factor as
a direct sum of natural or dual modules. -/
def SelectedData (f : CallSt) (cst : ℕ) : Prop :=
  ∀ ρ, f.1.RepOK (decFp R.p) ρ →
    ∃ (k : ℕ) (Fd : Fin k → FieldPres) (n : Fin k → ℕ)
      (T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K))
      (π : ((t : Fin k) → ↥(T t)) →*
        ((i : Fin (nmod f)) → (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ)),
      (∀ t, (Fd t).Valid ∧ (Fd t).p = R.p ∧ IsClassicalMatrixGroup 64 32 (T t) ∧
        R.p ^ (R.Cstar * R.d) < Nat.card (↥(T t) ⧸ Subgroup.center ↥(T t))) ∧
      π.range ≤ (actImage f R ρ).range ∧
      (∀ a ∈ (actImage f R ρ).range, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range) ∧
      (π.range.subgroupOf (actImage f R ρ).range).index ≤ R.p ^ (cst * R.d) ∧
      ∀ i : Fin (nmod f), kindOf f i = 0 →
        ∃ (m : ℕ) (fac : Fin m → Fin k) (dual : Fin m → Bool)
          (e : (Fin (f.1.d i) → ZMod R.p) ≃+ ((s : Fin m) → Fin (n (fac s)) → (Fd (fac s)).K)),
          ∀ x v, e (((π x i : (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :
              Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)).mulVec v) =
            fun s => (natMat T (fac s) (dual s) x).mulVec (e v s)

/-! ### The sub-steps -/

/-- **The kept factors carry the selected classical product** (the first part of
`transport:joint-core`, `transport:structural-guarantees-recursive-data` and proof of `transport:joint-core`, with `thm:large-component`(2)–(4),
`thm:large-component`, and `lem:multiplicity-bound`). Let `f` be a call with
irreducible active factors, `o`, `comp` the outputs of `thm:group-1` and `thm:large-component`
(constants `c₀`, `C_*`) on its joint matrix image `H_J`, and `D = ⟨comp.2.2.1⟩ O_p(H_J)`. If `f'`
keeps exactly the active factors of `f` moved by `D` (`Kept`), then `f'` has `SelectedData`.

Proved from the two steps of `Deg2/R2b/SelSplit.lean`, both proved:
`GroupIso.Deg2.R2b.selected_structure` (the classical groups `T_t` and the homomorphism `π`, from
items 2–4; `Deg2/R2b/Struct*.lean`) and `GroupIso.Deg2.R2b.selected_index`
(`[A' : D'] ≤ p^{c d}`, the argument of `lem:multiplicity-bound` with `κ = 1`, through
`GroupIso.Deg2.R2bIndex.selected_index_aux`; the active dimension is at most `d` by the dimension
budget of `Pre`). -/
theorem selected_classical (c₀ : ℕ) : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ cst : ℕ,
    ∀ R : RootPar, R.Cstar = Cstar → R.Bounds → ∀ f f', Pre f R → IrredActive f R → Pre f' R →
      ∀ (o : FlagOut) (comp : LargeCompOut),
        FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H →
        LargeCompSpec (jointInst f).H o c₀ Cstar comp →
        Kept f f' (liftGroup (jointInst f).H comp.2.2.1) → SelectedData R f' cst := by
  obtain ⟨C₁, hidx⟩ := GroupIso.Deg2.R2b.selected_index
  refine ⟨C₁, fun Cstar hC => ?_⟩
  obtain ⟨cst, hcst⟩ := hidx Cstar hC
  refine ⟨cst, fun R hRC hB f f' hf hirr hf' o comp ho hcomp hk ρ hρ => ?_⟩
  obtain ⟨k, Fd, n, T, π, hT, hle, hnorm, hnat⟩ :=
    GroupIso.Deg2.R2b.selected_structure c₀ Cstar R hRC hB f f' hf hirr hf' o comp ho hcomp hk
      ρ hρ
  refine ⟨k, Fd, n, T, π, hT, hle, hnorm, ?_, hnat⟩
  have hv : vOf f' ≤ R.d := by
    have h1 := hf'.dimBudget
    have h2 : R.kap * vOf f' ≤ R.kap * R.d := le_trans (Nat.le_add_left _ _) h1
    exact Nat.le_of_mul_le_mul_left h2 (by have := hB.one_le_kap; omega)
  refine hcst R.p R.d hf'.prime (nmod f') f'.1.d (fun i => kindOf f' i = 0)
    (by unfold vOf at hv; convert hv) _ ?_ k Fd n T π (fun t => by rw [← hRC]; exact hT t) hle hnorm hnat
  rintro a ⟨h, rfl⟩ i hi
  simp [actImage, hi]

/-- **The classical groups in the stable range are not alternating** (`transport:structural-guarantees-recursive-data`: "Its
quasisimple factors have nonalternating simple central quotients"). If
`T ≤ GL(a, F_q)`, `q = p^f`, is a classical group in natural coordinates in the stable range
(`IsClassicalMatrixGroup 64 32 T`), then `T/Z(T)` is not isomorphic to an alternating group.

Proved in `Deg2/R2b/` (`GroupIso.Deg2.R2b.classical_nonalternating'`), with no cited axiom: `T`
contains an elementary abelian unipotent subgroup `E ≅ (F_q^k, +)` meeting `Z(T)` trivially, with
`10 k ≥ a² + 2` (the radical of a maximal totally singular subspace, of dimension
`w ≥ (a - 2)/2` by Chevalley–Warning, `k = w (w - 1)/2`; for `SL` the block `⌊a/2⌋ × ⌈a/2⌉`). An
elementary abelian `p`-subgroup of `Sym(n)` has order at most `p^{n/p}`, so `T/Z(T) ≅ Alt_n`
forces `n ≥ p f k`, while `n!/2 = |T/Z(T)| < q^{a²}`; these are incompatible. (This is the case
`a ≥ 64` of the known list of isomorphisms between classical and alternating groups,
[KL90, Prop 2.9.1].) -/
theorem classical_nonalternating {F : FieldPres} (hF : F.Valid) {a : ℕ}
    (T : Subgroup (GL (Fin a) F.K)) (hT : IsClassicalMatrixGroup 64 32 T) :
    GroupIso.Deg2.IsNonalternating (↥T ⧸ Subgroup.center ↥T) :=
  GroupIso.Deg2.R2b.classical_nonalternating' hF T hT

/-! ### The central product of the selected factors -/

/-- The central product with the listed factors and no central tuples. -/
def cpOf {k : ℕ} (G : Fin k → ClassicalFactor) : CentralProductPres := ⟨List.ofFn G, []⟩

/-- The index of the factor `t` in `cpOf G`. -/
def cpIdx {k : ℕ} (G : Fin k → ClassicalFactor) (t : Fin k) : (cpOf G).ι :=
  Fin.cast (List.length_ofFn (f := G)).symm t

/-- The factor of `cpOf G` with index `i`, as an index of `G`. -/
def cpInv {k : ℕ} (G : Fin k → ClassicalFactor) (i : (cpOf G).ι) : Fin k :=
  Fin.cast (List.length_ofFn (f := G)) i

theorem cpOf_get {k : ℕ} (G : Fin k → ClassicalFactor) (t : Fin k) :
    (cpOf G).factors[cpIdx G t] = G t := by
  simp [cpOf, cpIdx]

/-- The groups of equal classical factors. -/
def facEquiv {A B : ClassicalFactor} (h : A = B) : ↥A.group ≃* ↥B.group := by
  subst h; exact MulEquiv.refl _

/-- The natural modules of equal classical factors. -/
def vecEquiv {A B : ClassicalFactor} (h : A = B) : (Fin A.n → A.K) ≃+ (Fin B.n → B.K) := by
  subst h; exact AddEquiv.refl _

/-- The natural action of an element of the group of a factor, or its dual. -/
def natAct (A : ClassicalFactor) (dual : Bool) (y : ↥A.group) : Matrix (Fin A.n) (Fin A.n) A.K :=
  if dual then Matrix.transpose ((y.1⁻¹ : GL (Fin A.n) A.K) : Matrix (Fin A.n) (Fin A.n) A.K)
  else (y.1 : Matrix (Fin A.n) (Fin A.n) A.K)

theorem vecEquiv_natAct {A B : ClassicalFactor} (h : A = B) (dual : Bool) (y : ↥A.group)
    (w : Fin A.n → A.K) :
    vecEquiv h ((natAct A dual y).mulVec w) =
      (natAct B dual (facEquiv h y)).mulVec (vecEquiv h w) := by
  subst h; rfl

theorem facEquiv_symm_apply {A B : ClassicalFactor} (h : A = B) (y : ↥A.group) :
    facEquiv h.symm (facEquiv h y) = y := by
  subst h; rfl

section Assembly

variable {k : ℕ} {Fd : Fin k → FieldPres} {n : Fin k → ℕ}
  {T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K)} {ty : Fin k → ClassicalType}
  {form : Fin k → FMat} {gens : Fin k → List FMat}

/-- The classical factors with the given fields, dimensions, types, forms and generators. -/
abbrev mkG (Fd : Fin k → FieldPres) (n : Fin k → ℕ) (ty : Fin k → ClassicalType)
    (form : Fin k → FMat) (gens : Fin k → List FMat) : Fin k → ClassicalFactor :=
  fun t => ⟨Fd t, n t, ty t, form t, gens t⟩

/-- The cover of `cpOf G` maps onto `∏_t T_t` when the factor groups are the `T_t`. -/
def coverHom (hgrp : ∀ t, (mkG Fd n ty form gens t).group = T t) :
    (cpOf (mkG Fd n ty form gens)).Cover →* ((t : Fin k) → ↥(T t)) where
  toFun x t := MulEquiv.subgroupCongr (hgrp t)
    (facEquiv (cpOf_get (mkG Fd n ty form gens) t) (x (cpIdx (mkG Fd n ty form gens) t)))
  map_one' := funext fun t => by
    simp only [Pi.one_apply]
    rw [map_one, map_one]
  map_mul' x y := funext fun t => by
    simp only [Pi.mul_apply]
    rw [map_mul, map_mul]

theorem coverHom_surjective (hgrp : ∀ t, (mkG Fd n ty form gens t).group = T t) :
    Function.Surjective (coverHom hgrp) := by
  intro y
  let G := mkG Fd n ty form gens
  refine ⟨fun i => (facEquiv (cpOf_get G (cpInv G i))).symm
    ((MulEquiv.subgroupCongr (hgrp (cpInv G i))).symm (y (cpInv G i))), ?_⟩
  funext t
  show MulEquiv.subgroupCongr (hgrp t) (facEquiv (cpOf_get G t) ((facEquiv (cpOf_get G t)).symm
    ((MulEquiv.subgroupCongr (hgrp t)).symm (y t)))) = y t
  simp

theorem natMat_coverHom (hgrp : ∀ t, (mkG Fd n ty form gens t).group = T t) (t : Fin k)
    (dual : Bool) (x : (cpOf (mkG Fd n ty form gens)).Cover) :
    natMat T t dual (coverHom hgrp x) = natAct (mkG Fd n ty form gens t) dual
      (facEquiv (cpOf_get (mkG Fd n ty form gens) t) (x (cpIdx (mkG Fd n ty form gens) t))) :=
  rfl

end Assembly

/-- **`SelectedData` gives `Prepared`** (`transport:structural-guarantees-recursive-data` with
`def:explicit-classical-central-product`): each classical matrix group `T_t` is
the group of a valid stable classical factor (`classicalFactor_exists`), nonalternating modulo
its centre (`classical_nonalternating`); the central product of these factors with no central
tuples, composed with `π`, satisfies `Prepared`. -/
theorem prepared_of_data {f : CallSt} {cst : ℕ} (h : SelectedData R f cst) : Prepared f R cst := by
  intro ρ hρ
  obtain ⟨k, Fd, n, T, π, hT, hle, hnorm, hidx, hnat⟩ := h ρ hρ
  have hex := fun t => classicalFactor_exists (hT t).1 (T t) (hT t).2.2.1
  choose ty form gens hfac using hex
  let G := mkG Fd n ty form gens
  have hgrp : ∀ t, (G t).group = T t := fun t => (hfac t).2.2
  let Φ := coverHom hgrp
  have hrange : (π.comp Φ).range = π.range := by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (coverHom_surjective hgrp),
      ← MonoidHom.range_eq_map]
  refine ⟨cpOf G, π.comp Φ, ⟨fun F hF => ?_, fun l hl => by simp [cpOf] at hl,
    fun l hl => by simp [cpOf] at hl⟩, fun F hF => ?_, hrange ▸ hle, hrange ▸ hnorm,
    hrange ▸ hidx, fun i hi => ?_⟩
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hF
    exact ⟨(hfac t).1, (hT t).2.1⟩
  · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 hF
    refine ⟨(hfac t).2.1, ?_, ?_⟩
    · show GroupIso.Deg2.IsNonalternating (↥(G t).group ⧸ Subgroup.center ↥(G t).group)
      rw [hgrp t]
      exact classical_nonalternating (hT t).1 (T t) (hT t).2.2.1
    · show R.p ^ (R.Cstar * R.d) < Nat.card (↥(G t).group ⧸ Subgroup.center ↥(G t).group)
      rw [hgrp t]
      exact (hT t).2.2.2
  · obtain ⟨m, fac, dual, e, he⟩ := hnat i hi
    refine ⟨m, fun s => cpIdx G (fac s), dual,
      e.trans (AddEquiv.piCongrRight fun s => vecEquiv (cpOf_get G (fac s)).symm),
      fun x v => ?_⟩
    funext s
    simp only [AddEquiv.trans_apply, AddEquiv.piCongrRight_apply, MonoidHom.comp_apply]
    rw [he (Φ x) v]
    show vecEquiv (cpOf_get G (fac s)).symm ((natMat T (fac s) (dual s) (Φ x)).mulVec (e v s)) = _
    rw [natMat_coverHom, vecEquiv_natAct, facEquiv_symm_apply]
    rfl

/-- **The kept factors carry the selected classical product** (`transport:joint-core`, first
part, `transport:structural-guarantees-recursive-data`): a call keeping exactly the active factors moved by the selected
product `D` is `Prepared`. Proved from `selected_classical`, with the proved
`classicalFactor_exists` and `classical_nonalternating`. -/
theorem prepared_of_kept (c₀ : ℕ) : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ cst : ℕ,
    ∀ R : RootPar, R.Cstar = Cstar → R.Bounds → ∀ f f', Pre f R → IrredActive f R → Pre f' R →
      ∀ (o : FlagOut) (comp : LargeCompOut),
        FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H →
        LargeCompSpec (jointInst f).H o c₀ Cstar comp →
        Kept f f' (liftGroup (jointInst f).H comp.2.2.1) → Prepared f' R cst := by
  obtain ⟨C₁, h⟩ := selected_classical c₀
  refine ⟨C₁, fun Cstar hC => ?_⟩
  obtain ⟨cst, h'⟩ := h Cstar hC
  exact ⟨cst, fun R hRC hB f f' hf hirr hf' o comp ho hcomp hk =>
    prepared_of_data R (h' R hRC hB f f' hf hirr hf' o comp ho hcomp hk)⟩

end

end GroupIso.Deg2.R2
