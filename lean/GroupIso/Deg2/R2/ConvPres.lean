import GroupIso.Deg2.R2.Convert
import Mathlib.Data.List.ReduceOption

/-!
# The conversion: auxiliary presentations of the converted factors

`rewrite:conversion` (Appendix `rewrite:conversion`, paragraphs "Separate the actions on the
current factors" and "Present each alternating-dominant factor inside an auxiliary module"), with
step R2(d) of `rewrite:common-algorithm` (`rewrite:step-evaluate`) and `transport:hereditary`
(`transport:structural-guarantees-recursive-data`, proof of `transport:hereditary`).

Step R2(d) keeps the active factors on which the selected classical product `D` acts
nontrivially, and presents every other active factor `B` inside an auxiliary module: an
`H`-module `R = F_p^n` whose coordinate blocks (summands) are permuted by `H`, invariant subspaces
`K ≤ Y ≤ R`, and an equivariant surjection `q : Y ↠ B` with kernel `K` (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`).
In list form (`AuxPres`): `n`, the summand dimensions `bs`, the matrices of the generators on `R`,
the matrix `Q` of `q` (an `e × n` matrix, `e = dim B`, read on `Y`), the matrix `S` of a section
`B → Y` of `q`, spanning vectors of `Y`, and spanning vectors of the annihilator
`K^⊥ ≤ R^* = F_p^n` of `K = Y ∩ ker Q`, used for dual occurrences (`transport:transport-quotient-its-affine-equation`).

* `PresOK`: the specification of one presentation, for the module `B = F_p^e` given by the
  matrices `Bm` of the generators: well-formed lists, `n ≤ 3e`, nonzero summands, `QS = 1` with
  `S` mapping into `Y`, the annihilator, and for the representation of `B` a representation of
  `R` with the listed matrices for which `Y` is invariant, `Q` is equivariant on `Y`, the
  summands are permuted and the summand stabilizers have images of order at most `bnd`.
* `presKer`, `jointKer`, `JointOK`: the joint image of `H` on the new auxiliary modules,
  `H / ⋂ ker`, has no nonalternating nonabelian simple section of order above `T`
  (`transport:hereditary` for the new modules).
* `PresSpec`: the specification of the presentation step: a presentation exactly for the active
  factors not moved by `D`, each satisfying `PresOK`, with `JointOK` for `T_cl = p^{C_* d}`.
* `conv_present` (stated in `Deg2/R2/ConvPresMain.lean`): the presentations are computable in
  polynomial time.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Turing.MultiTapeTM Matrix

/-! ### Presentation data -/

/-- **An auxiliary presentation** in list form: `(n, bs, mats, Q, S, Yb, Wb)`. -/
abbrev AuxPres : Type := ℕ × List ℕ × List FMat × FMat × FMat × List FVec × List FVec

/-- The encoding of presentations. -/
noncomputable abbrev encAuxPres : AuxPres ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList QTMTInst.encFMat)
    (encPair QTMTInst.encFMat (encPair QTMTInst.encFMat (encPair (encList QTMTInst.encFVec)
      (encList QTMTInst.encFVec))))))

namespace AuxPres

variable (pr : AuxPres)

/-- The dimension `n` of the auxiliary module `R = F_p^n`. -/
abbrev n : ℕ := pr.1
/-- The dimensions of the summands of `R`, in coordinate order. -/
abbrev bs : List ℕ := pr.2.1
/-- The matrices of the generators on `R`. -/
abbrev mats : List FMat := pr.2.2.1
/-- The matrix of `q : Y ↠ B` (`e × n`). -/
abbrev Q : FMat := pr.2.2.2.1
/-- The matrix of a section `B → Y` of `q` (`n × e`). -/
abbrev S : FMat := pr.2.2.2.2.1
/-- Spanning vectors of `Y`. -/
abbrev Yb : List FVec := pr.2.2.2.2.2.1
/-- Spanning vectors of `K^⊥`. -/
abbrev Wb : List FVec := pr.2.2.2.2.2.2

end AuxPres

variable (p : ℕ)

/-- `Y ≤ F_p^n`. -/
def Ysp (pr : AuxPres) : Submodule (ZMod p) (Fin pr.n → ZMod p) := spanVecs (decFp p) pr.n pr.Yb

/-- The span of the listed vectors of `K^⊥`. -/
def Wsp (pr : AuxPres) : Submodule (ZMod p) (Fin pr.n → ZMod p) := spanVecs (decFp p) pr.n pr.Wb

/-- The matrix of `q`. -/
noncomputable def Qm (e : ℕ) (pr : AuxPres) : Matrix (Fin e) (Fin pr.n) (ZMod p) :=
  decMat (decFp p) e pr.n pr.Q

/-- The matrix of the section of `q`. -/
noncomputable def Sm (e : ℕ) (pr : AuxPres) : Matrix (Fin pr.n) (Fin e) (ZMod p) :=
  decMat (decFp p) pr.n e pr.S

/-- **The specification of an auxiliary presentation** (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`) of the module
`B = F_p^e` on which the generators act by the matrices `Bm`, with stabilizer bound `bnd`. -/
structure PresOK (m : ℕ) (gens : List (List ℕ)) (e : ℕ) (Bm : List FMat) (bnd : ℕ)
    (pr : AuxPres) : Prop where
  mats_len : pr.mats.length = gens.length
  mats_wf : ∀ M ∈ pr.mats, WellFormedMat p 1 pr.n pr.n M
  Q_wf : WellFormedMat p 1 e pr.n pr.Q
  S_wf : WellFormedMat p 1 pr.n e pr.S
  Y_len : pr.Yb.length = pr.n
  Y_wf : ∀ v ∈ pr.Yb, WellFormedVec p 1 pr.n v
  W_len : pr.Wb.length = pr.n
  W_wf : ∀ v ∈ pr.Wb, WellFormedVec p 1 pr.n v
  /-- `dim R ≤ 3 dim B` (`transport:present-each-alternating-dominant-factor-inside-auxiliary-module`). -/
  dim_le : pr.n ≤ 3 * e
  bs_sum : pr.bs.sum = pr.n
  bs_pos : ∀ s ∈ pr.bs, 0 < s
  /-- `q ∘ s = 1`. -/
  QS : Qm p e pr * Sm p e pr = 1
  /-- The section maps into `Y`. -/
  S_mem : ∀ v, Sm p e pr *ᵥ v ∈ Ysp p pr
  /-- The listed vectors annihilate `K = Y ∩ ker q` ... -/
  W_le : ∀ w ∈ Wsp p pr, ∀ y ∈ Ysp p pr, Qm p e pr *ᵥ y = 0 → w ⬝ᵥ y = 0
  /-- ... and span its annihilator. -/
  le_W : ∀ w, (∀ y ∈ Ysp p pr, Qm p e pr *ᵥ y = 0 → w ⬝ᵥ y = 0) → w ∈ Wsp p pr
  /-- The representation of `R`: `Y` is invariant, `q` is equivariant on `Y`, the summands are
  permuted, and the summand stabilizers have images of order at most `bnd`. -/
  rep : ∀ ρB : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p),
    HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB →
    ∃ ρR : genGroup m gens →* Matrix (Fin pr.n) (Fin pr.n) (ZMod p),
      HomOnGens gens (pr.mats.map (decMat (decFp p) pr.n pr.n)) ρR ∧
      (∀ h, (Ysp p pr).map (Matrix.toLin' (ρR h)) ≤ Ysp p pr) ∧
      (∀ h, ∀ y ∈ Ysp p pr, Qm p e pr *ᵥ (ρR h *ᵥ y) = ρB h *ᵥ (Qm p e pr *ᵥ y)) ∧
      (∀ h, ∀ α < pr.bs.length, ∃ β < pr.bs.length,
        (blockSub p pr.n pr.bs α).map (Matrix.toLin' (ρR h)) = blockSub p pr.n pr.bs β) ∧
      ∀ α < pr.bs.length,
        Nat.card {M | ∃ h, (blockSub p pr.n pr.bs α).map (Matrix.toLin' (ρR h)) =
          blockSub p pr.n pr.bs α ∧ M = blockPart pr.bs α (ρR h)} ≤ bnd

/-- The kernel of the action of `H` on the auxiliary module of a presentation. -/
def presKer (m : ℕ) (gens : List (List ℕ)) (pr : AuxPres) : Subgroup (genGroup m gens) :=
  ⨅ (ρ : genGroup m gens →* Matrix (Fin pr.n) (Fin pr.n) (ZMod p))
    (_ : HomOnGens gens (pr.mats.map (decMat (decFp p) pr.n pr.n)) ρ), ρ.ker

/-- The kernel of the joint action on the auxiliary modules of the listed presentations. -/
def jointKer (m : ℕ) (gens : List (List ℕ)) (pres : List (Option AuxPres)) :
    Subgroup (genGroup m gens) :=
  ⨅ (pr : AuxPres) (_ : pr ∈ pres.reduceOption), presKer p m gens pr

instance presKer_normal (m : ℕ) (gens : List (List ℕ)) (pr : AuxPres) :
    (presKer p m gens pr).Normal := by
  unfold presKer
  constructor
  intro n hn g
  simp only [Subgroup.mem_iInf] at hn ⊢
  intro ρ hρ
  rw [MonoidHom.mem_ker, map_mul, map_mul, MonoidHom.mem_ker.1 (hn ρ hρ), mul_one, ← map_mul,
    mul_inv_cancel, map_one]

instance jointKer_normal (m : ℕ) (gens : List (List ℕ)) (pres : List (Option AuxPres)) :
    (jointKer p m gens pres).Normal := by
  unfold jointKer
  constructor
  intro n hn g
  simp only [Subgroup.mem_iInf] at hn ⊢
  intro pr hpr
  exact (presKer_normal p m gens pr).conj_mem n (hn pr hpr) g

/-- **`transport:hereditary` for the new auxiliary modules** (`transport:structural-guarantees-recursive-data`, proof of `transport:hereditary`):
the joint image `H / ⋂ ker` of `H` on the auxiliary modules of the listed presentations has no
nonalternating nonabelian simple section of order above `T`. -/
def JointOK (m : ℕ) (gens : List (List ℕ)) (pres : List (Option AuxPres)) (T : ℕ) : Prop :=
  GroupIso.Deg2.SimpleSectionBound (genGroup m gens ⧸ jointKer p m gens pres) T

/-- The matrices of the generators on the factor module `i` of a call. -/
def colOf (f : CallSt) (i : ℕ) : List FMat := f.1.reps.map fun r => r.getD i []

/-- **The specification of the presentation step** (`rewrite:step-evaluate`, `transport:present-each-alternating-dominant-factor-inside-auxiliary-module`) for the
call `f`, the selected product `D` and the stabilizer exponent `c₁`: a presentation exactly for
the active factors of `f` not moved by `D`, each satisfying `PresOK` with stabilizer bound
`p^{c₁ d}`, and `JointOK` with the threshold `T_cl = p^{C_* d}`. -/
structure PresSpec (R : RootPar) (c₁ : ℕ) (f : CallSt)
    (D : Subgroup (GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))))
    (pres : List (Option AuxPres)) : Prop where
  some_iff : ∀ i < nmod f, (pres.getD i none).isSome ↔ (kindOf f i = 0 ∧ ¬ MovedBy D (jBlock f i))
  lt : ∀ i pr, pres.getD i none = some pr → i < nmod f
  ok : ∀ i pr, pres.getD i none = some pr →
    PresOK R.p f.1.m f.1.gens (f.1.d i) (colOf f i) (R.p ^ (c₁ * R.d)) pr
  joint : JointOK R.p f.1.m f.1.gens pres (R.p ^ (R.Cstar * R.d))

-- `conv_present` moved, unchanged, to `Deg2/R2/ConvPresMain.lean`, where it is proved from the
-- test `movedB` (`Deg2/R2/ConvMoved.lean`) and `conv_presentations`
-- (`Deg2/R2/ConvPresAt.lean`).

end GroupIso.Deg2.W3Convert
