import GroupIso.Deg2.R2.Convert
import GroupIso.Deg2.R2b.StructMain
import GroupIso.Deg2.R2b.IndexMain

/-!
# The selected classical product of a kept call: the two sub-steps

`transport:structural-guarantees-recursive-data` (the paragraph before `transport:joint-core` and its first part) and the proof
of `transport:joint-core`, `transport:r4-joint-classical-subgroup`. `GroupIso.Deg2.R2.selected_classical`
(`Deg2/R2/Selected.lean`) is proved from the two steps of this file, both proved:

* `selected_structure` (`thm:large-component`(2)–(4)): a call keeping exactly the active factors
  moved by the selected product `D` carries classical matrix groups `T_t` and a homomorphism
  `π : ∏_t T_t → A'` with normal image, acting on each active factor as a sum of natural and dual
  modules; proved in `Deg2/R2b/Struct*.lean` (`R2bStruct.selected_structure_main`), composing the
  diagonal links along each support and using that `H` permutes the blocks of a layer transitively
  and `D` is normal, in place of Clifford's theorem (`layer_selected`);
* `selected_index` (`lem:multiplicity-bound`, proof of `lem:multiplicity-bound`): for any such
  data, the index of the image of `π` in a group `A` of block-diagonal matrices on at most `d`
  dimensions is at most `p^{c d}`; proved in `Deg2/R2b/Index*.lean` from cited axioms.

`natMatB` is the natural action used in both statements (the same as
`GroupIso.Deg2.R2.natMat`).
-/

namespace GroupIso.Deg2.R2b

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup

noncomputable section

/-- The natural action of `x ∈ ∏_t T_t` on the natural module of `T_t`, or on its dual. -/
def natMatB {k : ℕ} {Fd : Fin k → FieldPres} {n : Fin k → ℕ}
    (T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K)) (t : Fin k) (dual : Bool)
    (x : (t : Fin k) → ↥(T t)) : Matrix (Fin (n t)) (Fin (n t)) (Fd t).K :=
  if dual then Matrix.transpose (((x t : GL (Fin (n t)) (Fd t).K)⁻¹ : GL (Fin (n t)) (Fd t).K) :
    Matrix (Fin (n t)) (Fin (n t)) (Fd t).K)
  else ((x t : GL (Fin (n t)) (Fd t).K) : Matrix (Fin (n t)) (Fin (n t)) (Fd t).K)

/-- **The selected classical product on the kept factors** (elementary: the structural part of
`transport:joint-core`, `transport:structural-guarantees-recursive-data` and proof of `transport:joint-core`, from `thm:large-component`
(2)–(4), `thm:large-component`). Let `f` be a call with irreducible active factors, `o`, `comp` the
outputs of `thm:group-1` and `thm:large-component` (constants `c₀`, `C_*`) on its joint matrix
image `H_J`, `D = ⟨comp.2.2.1⟩ O_p(H_J)`, and let `f'` keep exactly the active factors of `f`
moved by `D` (`Kept`). For every representation `ρ` of `f'` there are classical matrix groups
`T_t ≤ GL(n_t, K_t)` in natural coordinates in the stable range over valid presented fields of
characteristic `p`, with `|T_t/Z(T_t)| > T_cl = p^{C_* d}`, and a homomorphism
`π : ∏_t T_t → A'` into the image `A'` of `H` on the active factors of `f'`, with image normal
in `A'`, acting on each active factor as a direct sum of natural or dual modules (through an
additive isomorphism `e`).

Why it is true (`transport:joint-core`). `H_J` acts on `⊕_a U_a ⊕ F_p^{d - v}` semisimply
(`IrredActive`), so `O_p(H_J) = 1`. By items 2–4 the selected factors `Q_I` commute, have disjoint
block supports, stabilize every block, act on each block `W_s ≅ X_s^{m_s}`, `s ∈ I`, through the
classical group `T_s` of `CoordSpec` (a `T_s`-module `X_s ≅ K_s^{a_s}` in the coordinates `ξ_s`),
and trivially on the blocks outside `I`; and the links identify `X_{s'}` with a field twist of
`X_s` or of its dual (`LinkSpec`, a field isomorphism `σ` and an intertwiner). Take one factor
`T_t = T_{s_I}` (`s_I` the first block of `I`) per selected factor, with
`|T_t/Z(T_t)| = |Q_I/Z(Q_I)| > T_cl` (`IsSelected`, `FactorSpec.diagonal`). A kept factor `U_i` is
an irreducible `H`-module moved by the normal subgroup `D`; by Jordan–Hölder it is isomorphic to a
layer of `o`, the sum of the blocks of that layer, and by Clifford's theorem `U_i|_D` has no
trivial constituent, so all its blocks lie in selected supports; composing the links with
`v ↦ σ⁻¹(T⁻¹ v)` gives the additive isomorphism `e` (field twists are absorbed because `e` need
only be additive). For `x ∈ ∏_t T_t` choose `q_t ∈ Q_{I_t}` with image `x_t` (`CoordSpec`) and let
`π(x)` be the action of `∏_t q_t ∈ D` on the kept factors; it is determined by `x` (through the
decomposition), so `π` is a well-defined homomorphism, its image is the image of `D` (normal in
`H_J` by item 3), and `π(x)` is the image of an element of `H` because `H_J` is the image of `H`
and the kept factors carry the generator matrices of `f` (`Kept`). -/
theorem selected_structure (c₀ Cstar : ℕ) (R : RootPar) (hRC : R.Cstar = Cstar) (hB : R.Bounds)
    (f f' : CallSt) (hf : Pre f R) (hirr : IrredActive f R) (hf' : Pre f' R)
    (o : FlagOut) (comp : LargeCompOut)
    (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp)
    (hk : Kept f f' (liftGroup (jointInst f).H comp.2.2.1))
    (ρ : (i : ℕ) → f'.1.H →* Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod R.p))
    (hρ : f'.1.RepOK (decFp R.p) ρ) :
    ∃ (k : ℕ) (Fd : Fin k → FieldPres) (n : Fin k → ℕ)
      (T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K))
      (π : ((t : Fin k) → ↥(T t)) →*
        ((i : Fin (nmod f')) → (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod R.p))ˣ)),
      (∀ t, (Fd t).Valid ∧ (Fd t).p = R.p ∧ IsClassicalMatrixGroup 64 32 (T t) ∧
        R.p ^ (R.Cstar * R.d) < Nat.card (↥(T t) ⧸ Subgroup.center ↥(T t))) ∧
      π.range ≤ (actImage f' R ρ).range ∧
      (∀ a ∈ (actImage f' R ρ).range, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range) ∧
      ∀ i : Fin (nmod f'), kindOf f' i = 0 →
        ∃ (m : ℕ) (fac : Fin m → Fin k) (dual : Fin m → Bool)
          (e : (Fin (f'.1.d i) → ZMod R.p) ≃+ ((s : Fin m) → Fin (n (fac s)) → (Fd (fac s)).K)),
          ∀ x v, e (((π x i : (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod R.p))ˣ) :
              Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod R.p)).mulVec v) =
            fun s => (natMatB T (fac s) (dual s) x).mulVec (e v s) :=
  GroupIso.Deg2.R2bStruct.selected_structure_main c₀ Cstar R hRC hB f f' hf hirr hf' o comp ho
    hcomp hk ρ hρ

open Classical in
/-- **The index of a selected classical product** (`lem:multiplicity-bound`, proof of `lem:multiplicity-bound`, in the form used by `transport:joint-core`,
with `κ = 1`). There is `C₁` such that for every `C_* ≥ C₁` there is `c` with the following
property. Let `A` be a group of block-diagonal invertible matrices over `F_p` with blocks of sizes
`d_i`, `i < m`, acting trivially on the blocks outside a set `act` of total dimension at most `d`;
let `T_t ≤ GL(n_t, K_t)` be classical matrix groups in the stable range over valid presented fields
of characteristic `p` with `|T_t/Z(T_t)| > p^{C_* d}`, and `π : ∏_t T_t → A` a homomorphism with
normal image, acting on each block of `act` as a direct sum of natural or dual modules (through an
additive isomorphism). Then `[A : π(∏_t T_t)] ≤ p^{c d}`.

Proof: `GroupIso.Deg2.R2bIndex.selected_index_aux` (`Deg2/R2b/IndexMain.lean`, the same
statement with `natMatB` unfolded), with `C₁ = 1` and `c = c_Ste + 2`. `D = π(∏_t T_t)` is
generated by the commuting images `Q_t = π(T_t)`; the nontrivial ones are quasisimple with
`Q_t/Z(Q_t) ≅ T_t/Z(T_t)` (`Cited.kleidmanLiebeck90_classical_quasisimple`). So
`[A : D] ≤ r^r · ∏_t |Out(T_t/Z(T_t))| · |C_A(D)|`, over the `r` factors with nontrivial image
(`GroupIso.MatrixGroup.normaliser_index_le`). Each such factor has a natural or dual summand in an
active block, so the `F_p`-dimensions `y_t` of their natural modules add up to at most `d`; then
`|T_t/Z(T_t)| > p^{C_* d}` gives `r^r ≤ p^d`, `Cited.steinberg60_out_classical` gives
`|Out(T_t/Z(T_t))| ≤ p^{c_Ste y_t}`, and `|C_A(D)| ≤ p^d` because the active blocks are spanned by
simple `D`-submodules on each of which `D` takes more than `p^d` values (the natural modules are
irreducible, `GroupIso.Deg2.R2bIndex.classical_natural_irreducible`). -/
theorem selected_index : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ cst : ℕ,
    ∀ (p d : ℕ), p.Prime → ∀ (m : ℕ) (dm : ℕ → ℕ) (act : ℕ → Prop),
      ∑ i ∈ (Finset.range m).filter (fun i => act i), dm i ≤ d →
      ∀ A : Subgroup ((i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ),
      (∀ a ∈ A, ∀ i : Fin m, ¬ act i → a i = 1) →
      ∀ (k : ℕ) (Fd : Fin k → FieldPres) (n : Fin k → ℕ)
        (T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K))
        (π : ((t : Fin k) → ↥(T t)) →* ((i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ)),
      (∀ t, (Fd t).Valid ∧ (Fd t).p = p ∧ IsClassicalMatrixGroup 64 32 (T t) ∧
        p ^ (Cstar * d) < Nat.card (↥(T t) ⧸ Subgroup.center ↥(T t))) →
      π.range ≤ A →
      (∀ a ∈ A, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range) →
      (∀ i : Fin m, act i →
        ∃ (m' : ℕ) (fac : Fin m' → Fin k) (dual : Fin m' → Bool)
          (e : (Fin (dm i) → ZMod p) ≃+ ((s : Fin m') → Fin (n (fac s)) → (Fd (fac s)).K)),
          ∀ x v, e (((π x i : (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ) :
              Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p)).mulVec v) =
            fun s => (natMatB T (fac s) (dual s) x).mulVec (e v s)) →
      (π.range.subgroupOf A).index ≤ p ^ (cst * d) :=
  GroupIso.Deg2.R2bIndex.selected_index_aux

end

end GroupIso.Deg2.R2b
