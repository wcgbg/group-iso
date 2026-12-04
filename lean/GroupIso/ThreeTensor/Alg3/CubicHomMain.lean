import GroupIso.ThreeTensor.Alg3.CubicHomSpec
import GroupIso.ThreeTensor.Alg3.CubicHomPoly

/-!
# The detected equations: the proof

Proof of `GroupIso.ThreeTensor.W3Cubic.detected_equations` (`tensor:completing-equation-m`) from
`cubic_detection` (the targets), by the construction `detAlg` of `Alg3/CubicHomDefs.lean`:

* `bOf_gen`: the computed `b_f` solves the generator equations (`tensor:completing-equation-m`; consistent
  by `H^1(D, C_j) = 0`, the second property of `cubic_detection`);
* `mem_n2_iff`: `N₂` is the set of `v ∈ N` on which every computed map lands in `J`
  (`tensor:completing-equation-m`);
* `eqPI_valid`, `eq_trans`: each equation is a valid pairing instance over `Ĥ`, and its
  transporter is the set of `g` with `f(L_g x + ĉ_g - y) ∈ J` (`tensor:completing-equation-m`);
* `detected_equations_alg`: the statement of `detected_equations`.
-/

namespace GroupIso.ThreeTensor.W3Cubic

open Turing.MultiTapeTM GroupIso Matrix GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.ThreeTensor.Alg (FibPre quotInst NUsp)
open GroupIso.ThreeTensor.Alg3 (HeadInst LowOK)

/-- A valid pairing instance with its points replaced by well-formed vectors. -/
theorem valid_setPoints {I : PairingInst} (hI : I.Valid) (x' y' : FVec)
    (hx : WellFormedVec I.p 1 I.base.D x') (hy : WellFormedVec I.p 1 I.base.D y') :
    ({ I with base := { I.base with x := x', y := y' } } : PairingInst).Valid := by
  have hdeg : I.base.field.deg = 1 := by rw [hI.base.2.1]; rfl
  have hV := hI.base.2.2
  refine
    { base := ⟨hI.base.1, hI.base.2.1, ?_⟩
      three := hI.three
      shape := hI.shape
      whole := hI.whole
      zero_c := hI.zero_c
      forms_len := hI.forms_len
      forms_wf := hI.forms_wf
      forms_inv := hI.forms_inv
      N_le := hI.N_le
      budget := hI.budget }
  refine
    { perms := hV.perms
      reps_len := hV.reps_len
      reps_wf := hV.reps_wf
      rep := hV.rep
      factors := hV.factors
      degree := hV.degree
      vecs_wf := ?_
      P_le_N := hV.P_le_N
      invariant := hV.invariant
      cocycle := hV.cocycle
      x_mem := ?_
      y_mem := ?_
      budget := hV.budget }
  · intro v hv
    show WellFormedVec I.p I.base.field.deg I.base.D v
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with ((hv | hv) | hv) | hv | hv
    · exact hV.vecs_wf v (by simp [hv])
    · exact hV.vecs_wf v (by simp [hv])
    · exact hV.vecs_wf v (by simp [hv])
    · rw [hv, hdeg]; exact hx
    · rw [hv, hdeg]; exact hy
  · show _ ∈ I.base.Nsp (decFp I.p)
    rw [hI.whole]; exact Submodule.mem_top
  · show _ ∈ I.base.Nsp (decFp I.p)
    rw [hI.whole]; exact Submodule.mem_top

section Inst

variable {y : HeadInst} (hy : y.Valid) {T : PairingInst} (hT : (tgtOf y T).Valid)

/-- The matrix of a computed map. -/
noncomputable abbrev fMat (y : HeadInst) (T : PairingInst) (f : FVec) :
    Matrix (Fin (tgtOf y T).base.D) (Fin y.base.D) (ZMod y.p) :=
  unflatM (tgtOf y T).base.D y.base.D (decVec (decFp y.p) ((tgtOf y T).base.D * y.base.D) f)

include hy hT in
theorem bOf_eq (f : FVec) : bOf y T f =
    (FpLA.solve y.p (bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T)
        y.base.c (lts y T) f).length (tgtOf y T).base.D
      ((bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T) y.base.c
        (lts y T) f).map Prod.fst)
      ((bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T) y.base.c
        (lts y T) f).map Prod.snd)).getD (normVecP y.p (tgtOf y T).base.D []) := by
  unfold bOf bOfP
  rw [hD_eq hy, hDT_eq hT]

variable (ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p))
  (ρT : (i : ℕ) → (tgtOf y T).base.H →* Matrix (Fin ((tgtOf y T).base.d i))
    (Fin ((tgtOf y T).base.d i)) (ZMod y.p))

include hy hT in
/-- The generator equations for `b`, decoded. -/
theorem bPairs_iff (hρT : (tgtOf y T).base.RepOK (decFp y.p) ρT) (f : FVec)
    (x : Fin (tgtOf y T).base.D → ZMod y.p) :
    decMat (decFp y.p) (bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T)
        y.base.c (lts y T) f).length (tgtOf y T).base.D
        ((bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T) y.base.c
          (lts y T) f).map Prod.fst) *ᵥ x =
      decVec (decFp y.p) (bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T)
        y.base.c (lts y T) f).length
        ((bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T) y.base.c
          (lts y T) f).map Prod.snd) ↔
    ∀ (j : ℕ) (hj : j < y.base.gens.length) (σ : Equiv.Perm (Fin y.base.m))
      (hσ : PermRep y.base.m y.base.gens[j] σ),
      fMat y T f *ᵥ decVec (decFp y.p) y.base.D (y.base.c.getD j []) -
        ((tgtOf y T).base.L ρT ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ x - x) ∈
        (tgtOf y T).base.Psp (decFp y.p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  rw [pairs_mulVec_iff]
  have key : ∀ j (hj : j < y.base.gens.length) σ (hσ : PermRep y.base.m y.base.gens[j] σ),
      ∀ π : FVec, decVec (decFp y.p) (tgtOf y T).base.D
          (vecSubP y.p (tgtOf y T).base.D (tmatVecP y.p (tgtOf y T).base.D
            ((lts y T).getD j []) π) π) ⬝ᵥ x =
        decFp y.p [dotP y.p (tgtOf y T).base.D π (fMV y.p (tgtOf y T).base.D y.base.D f
          (y.base.c.getD j []))] ↔
        decVec (decFp y.p) (tgtOf y T).base.D π ⬝ᵥ (fMat y T f *ᵥ
          decVec (decFp y.p) y.base.D (y.base.c.getD j []) -
          ((tgtOf y T).base.L ρT ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ x -
            x)) = 0 := by
    intro j hj σ hσ π
    have hc : ((dotP y.p (tgtOf y T).base.D π (fMV y.p (tgtOf y T).base.D y.base.D f
        (y.base.c.getD j [])) : ℕ) : ZMod y.p) =
        decVec (decFp y.p) (tgtOf y T).base.D π ⬝ᵥ decVec (decFp y.p) (tgtOf y T).base.D
          (fMV y.p (tgtOf y T).base.D y.base.D f (y.base.c.getD j [])) := by
      rw [cast_dotP]; rfl
    rw [decVec_vecSubP, decVec_tmatVecP, lts_get hT hρT hj hσ, decFp_singleton, hc,
      sub_dotProduct, mulVec_transpose, ← dotProduct_mulVec, dotProduct_sub, dotProduct_sub,
      ← decVec_fMV]
    constructor
    · intro h
      rw [← h, sub_self]
    · intro h
      exact (sub_eq_zero.1 h).symm
  constructor
  · intro h j hj σ hσ
    rw [mem_J_iff hy hT]
    intro π hπ
    have hmem : (vecSubP y.p (tgtOf y T).base.D (tmatVecP y.p (tgtOf y T).base.D
        ((lts y T).getD j []) π) π, [dotP y.p (tgtOf y T).base.D π
          (fMV y.p (tgtOf y T).base.D y.base.D f (y.base.c.getD j []))]) ∈
        bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T) y.base.c
          (lts y T) f :=
      List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨π, hπ, rfl⟩⟩
    have h1 := h _ hmem
    dsimp only at h1
    exact (key j hj σ hσ π).1 h1
  · intro h pr hpr
    obtain ⟨j, hj, hpr⟩ := List.mem_flatMap.1 hpr
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hpr
    have hj' := List.mem_range.1 hj
    obtain ⟨σ, hσ⟩ := hy.base.2.2.perms _ (List.getElem_mem hj')
    have h2 := (key j hj' σ hσ π).2 ((mem_J_iff hy hT _).1 (h j hj' σ hσ) π hπ)
    dsimp only
    exact h2

include hy hT in
/-- **The point `b_f`** (`tensor:completing-equation-m`): if the cocycle `f ∘ ĉ` is a coboundary modulo
`J` (`H^1(D, C_j) = 0`), the computed `b_f` solves the generator equations. -/
theorem bOf_gen (hρ : y.base.RepOK (decFp y.p) ρ) (hρT : (tgtOf y T).base.RepOK (decFp y.p) ρT)
    {f : FVec} (hf : f ∈ homFs y T)
    (hH1 : ∀ ch, y.base.CocycleOK (decFp y.p) ρ ch → ∃ b, ∀ g : y.base.H,
      fMat y T f *ᵥ ch g - ((tgtOf y T).base.L ρT g *ᵥ b - b) ∈
        (tgtOf y T).base.Psp (decFp y.p)) :
    ∀ (j : ℕ) (hj : j < y.base.gens.length) (σ : Equiv.Perm (Fin y.base.m))
      (hσ : PermRep y.base.m y.base.gens[j] σ),
      fMat y T f *ᵥ decVec (decFp y.p) y.base.D (y.base.c.getD j []) -
        ((tgtOf y T).base.L ρT ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ
          decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f) -
          decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f)) ∈
        (tgtOf y T).base.Psp (decFp y.p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have hF := homFs_homOK hy hT ρ ρT hρ hρT hf
  obtain ⟨ch₀, hch₀⟩ := hy.base.2.2.cocycle ρ hρ
  obtain ⟨b₀, hb₀⟩ := hH1 ch₀ hch₀
  -- `b₀` solves the generator equations
  have hsol : ∃ x, decMat (decFp y.p) (bPairsP y.p y.base.D (tgtOf y T).base.D
      y.base.gens.length (piT y T) y.base.c (lts y T) f).length (tgtOf y T).base.D
      ((bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T) y.base.c
        (lts y T) f).map Prod.fst) *ᵥ x =
      decVec (decFp y.p) (bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length
        (piT y T) y.base.c (lts y T) f).length
        ((bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T) y.base.c
          (lts y T) f).map Prod.snd) := by
    refine ⟨b₀, (bPairs_iff hy hT ρT hρT f b₀).2 fun j hj σ hσ => ?_⟩
    have h1 : decVec (decFp y.p) y.base.D (y.base.c.getD j []) -
        ch₀ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ ∈
          y.base.Psp (decFp y.p) := by
      have := hch₀.2.2 j hj σ hσ
      rw [← neg_sub]; exact neg_mem this
    have e : fMat y T f *ᵥ decVec (decFp y.p) y.base.D (y.base.c.getD j []) -
        ((tgtOf y T).base.L ρT ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ b₀ -
          b₀) =
        fMat y T f *ᵥ (decVec (decFp y.p) y.base.D (y.base.c.getD j []) -
          ch₀ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) +
        (fMat y T f *ᵥ ch₀ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ -
          ((tgtOf y T).base.L ρT ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ b₀ -
            b₀)) := by
      rw [mulVec_sub]; abel
    rw [e]
    exact add_mem (hF.1 _ h1) (hb₀ _)
  rcases hs : FpLA.solve y.p (bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length
      (piT y T) y.base.c (lts y T) f).length (tgtOf y T).base.D
      ((bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T) y.base.c
        (lts y T) f).map Prod.fst)
      ((bPairsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T) y.base.c
        (lts y T) f).map Prod.snd) with _ | b
  · exact absurd hsol ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
  · have hb := (FpLA.solve_some hs).1
    rw [bOf_eq hy hT, hs, Option.getD_some]
    exact (bPairs_iff hy hT ρT hρT f _).1 hb

end Inst

/-! ### The functionals and `N₂` -/

section N2

variable {y : HeadInst} (hy : y.Valid) {targ : HeadInst → List PairingInst}
  (hval : ∀ T ∈ targ y, (tgtOf y T).Valid)

include hy hval in
/-- The functionals vanish on `v` iff every computed map sends `v` into `J`. -/
theorem funcs_iff (v : Fin y.base.D → ZMod y.p) :
    (∀ z ∈ (targ y).flatMap (tgtFuncs y), decVec (decFp y.p) y.base.D z ⬝ᵥ v = 0) ↔
      ∀ T ∈ targ y, ∀ f ∈ homFs y T, fMat y T f *ᵥ v ∈ (tgtOf y T).base.Psp (decFp y.p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have hfun : ∀ T ∈ targ y, tgtFuncs y T =
      funcsP y.p y.base.D (tgtOf y T).base.D (homFs y T) (piT y T) := by
    intro T hT
    rw [tgtFuncs, hD_eq hy, hDT_eq (hval T hT)]
  constructor
  · intro h T hT f hf
    rw [mem_J_iff hy (hval T hT)]
    intro π hπ
    have hz : fTV y.p (tgtOf y T).base.D y.base.D f π ∈ (targ y).flatMap (tgtFuncs y) := by
      refine List.mem_flatMap.2 ⟨T, hT, ?_⟩
      rw [hfun T hT]
      exact List.mem_flatMap.2 ⟨f, hf, List.mem_map.2 ⟨π, hπ, rfl⟩⟩
    have := h _ hz
    rwa [fTV_dot] at this
  · intro h z hz
    obtain ⟨T, hT, hz⟩ := List.mem_flatMap.1 hz
    rw [hfun T hT] at hz
    obtain ⟨f, hf, hz⟩ := List.mem_flatMap.1 hz
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.1 hz
    rw [fTV_dot]
    exact (mem_J_iff hy (hval T hT) _).1 (h T hT f hf) π hπ

include hy hval in
/-- **`N₂`** (`tensor:completing-equation-m`): the vectors of `N` that every computed map sends into `J`. -/
theorem mem_n2_iff (v : Fin y.base.D → ZMod y.p) :
    v ∈ NUsp y.base (detAlg targ y).1 ↔ v ∈ y.base.Nsp (decFp y.p) ∧
      ∀ T ∈ targ y, ∀ f ∈ homFs y T, fMat y T f *ᵥ v ∈ (tgtOf y T).base.Psp (decFp y.p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  show v ∈ spanVecs (decFp y.p) y.base.D (n2P y.p y.base.x.length y.base.N
    ((targ y).flatMap (tgtFuncs y))) ↔ _
  rw [hD_eq hy, n2P_mem, funcs_iff hy hval]
  rfl

end N2

/-! ### The equations -/

section Eqs

variable {y : HeadInst} (hy : y.Valid) {T : PairingInst} (hT : (tgtOf y T).Valid)

include hy hT in
/-- **Each equation is a valid pairing instance over `Ĥ`.** -/
theorem eqPI_valid (f : FVec) : (withGroup (Alg2.hGrp y.base) (eqPI y T f)).Valid := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have hx : WellFormedVec y.p 1 T.base.x.length (eqPI y T f).base.x :=
    wellFormed_vecAddP (p := y.p) T.base.x.length _ _
  have hy' : WellFormedVec y.p 1 T.base.x.length (eqPI y T f).base.y :=
    wellFormed_vecAddP (p := y.p) T.base.x.length _ _
  exact valid_setPoints hT _ _ (by rw [← hDT_eq hT]; exact hx) (by rw [← hDT_eq hT]; exact hy')

include hy hT in
/-- The points of an equation: `f(x) + b_f` and `f(y) + b_f`. -/
theorem eqPI_x (f : FVec) :
    decVec (decFp y.p) (tgtOf y T).base.D (eqPI y T f).base.x =
      fMat y T f *ᵥ decVec (decFp y.p) y.base.D y.base.x +
        decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  show decVec (decFp y.p) (tgtOf y T).base.D (vecAddP y.p T.base.x.length
    (fMV y.p T.base.x.length y.base.x.length f y.base.x) (bOf y T f)) = _
  rw [hDT_eq hT, hD_eq hy, decVec_vecAddP, decVec_fMV]

include hy hT in
theorem eqPI_y (f : FVec) :
    decVec (decFp y.p) (tgtOf y T).base.D (eqPI y T f).base.y =
      fMat y T f *ᵥ decVec (decFp y.p) y.base.D y.base.y +
        decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  show decVec (decFp y.p) (tgtOf y T).base.D (vecAddP y.p T.base.x.length
    (fMV y.p T.base.x.length y.base.x.length f y.base.y) (bOf y T f)) = _
  rw [hDT_eq hT, hD_eq hy, decVec_vecAddP, decVec_fMV]

end Eqs

/-! ### The proof -/

/-- **The detected equations** (`tensor:completing-equation-m`): the statement of `detected_equations`,
from `cubic_detection`, by `detAlg`. -/
theorem detected_equations_alg :
    ∃ alg : HeadInst → List FVec × List PairingInst,
      ComputableInPolyTime alg HeadInst.enc
        (encPair (encList QTMTInst.encFVec) (encList PairingInst.enc)) ∧
      ∀ y : HeadInst, y.Valid → y.NonTrivial →
        FibPre y.base (alg y).1 ∧ LowOK y (alg y).1 ∧
        (∀ I ∈ (alg y).2, (withGroup (Alg2.hGrp y.base) I).Valid) ∧
        ∀ ρ, y.base.RepOK (decFp y.p) ρ → ∀ ch,
          (quotInst y.base (alg y).1).CocycleOK (decFp y.p) ρ ch → ∀ σ ∈ y.base.H,
            (σ ∈ (quotInst y.base (alg y).1).Trans (decFp y.p) ρ ch ↔
              ∀ I ∈ (alg y).2, σ ∈ PTrG (Alg2.hGrp y.base) I) := by
  obtain ⟨targ, htargPT, htarg⟩ := cubic_detection
  refine ⟨detAlg targ, detAlg_polyTime htargPT, fun y hy hD => ?_⟩
  obtain ⟨hval, hH1, shape₂, hdeg, hidx, hlow⟩ := htarg y hy hD
  have hI := hy.base
  have : Fact y.p.Prime := ⟨hI.1⟩
  have hn2 := mem_n2_iff hy hval
  -- the representations of the targets
  have hρT : ∀ T ∈ targ y, ∃ ρT, (tgtOf y T).base.RepOK (decFp y.p) ρT :=
    fun T hT => (hval T hT).base.2.2.rep
  -- the equations
  have heqs : ∀ I, I ∈ (detAlg targ y).2 ↔ ∃ T ∈ targ y, ∃ f ∈ homFs y T, I = eqPI y T f := by
    intro I
    simp only [detAlg, tgtEqs, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨T, hT, f, hf, rfl⟩; exact ⟨T, hT, f, hf, rfl⟩
    · rintro ⟨T, hT, f, hf, rfl⟩; exact ⟨T, hT, f, hf, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `FibPre`
    refine
      { wf := ?_
        len := ?_
        P_le := ?_
        le_N := fun v hv => ((hn2 v).1 hv).1
        invariant := ?_ }
    · intro v hv
      show WellFormedVec y.p 1 y.base.D v
      rw [← hD_eq hy]
      exact n2P_wf (p := y.p) y.base.x.length y.base.N ((targ y).flatMap (tgtFuncs y)) v hv
    · show (n2P y.p y.base.x.length y.base.N ((targ y).flatMap (tgtFuncs y))).length ≤ y.base.D
      rw [← hD_eq hy]
      exact n2P_len (p := y.p) y.base.x.length y.base.N ((targ y).flatMap (tgtFuncs y))
    · intro v hv
      refine (hn2 v).2 ⟨hI.2.2.P_le_N hv, fun T hT f hf => ?_⟩
      obtain ⟨ρ, hρ⟩ := hI.2.2.rep
      obtain ⟨ρT, hρT⟩ := hρT T hT
      exact (homFs_homOK hy (hval T hT) ρ ρT hρ hρT hf).1 v hv
    · intro ρ hρ h
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hvN, hvJ⟩ := (hn2 v).1 hv
      refine (hn2 _).2 ⟨Alg2.Nsp_mulVec_mem hI hρ h hvN, fun T hT f hf => ?_⟩
      obtain ⟨ρT, hρT'⟩ := hρT T hT
      have hF := homFs_homOK hy (hval T hT) ρ ρT hρ hρT' hf
      have e : fMat y T f *ᵥ (Matrix.toLin' (y.base.L ρ h) v) =
          (fMat y T f *ᵥ (y.base.L ρ h *ᵥ v) - (tgtOf y T).base.L ρT h *ᵥ (fMat y T f *ᵥ v)) +
            (tgtOf y T).base.L ρT h *ᵥ (fMat y T f *ᵥ v) := by
        rw [Matrix.toLin'_apply]; abel
      rw [e]
      exact add_mem (hF.2 h v hvN) (Alg2.Psp_mulVec_mem (hval T hT).base hρT' h (hvJ T hT f hf))
  · -- `LowOK`
    refine ⟨shape₂, hdeg, hidx, fun ρ hρ ρN hρN c hc v hv => ?_⟩
    obtain ⟨hvN, hvJ⟩ := (hn2 v).1 hv
    refine hlow ρ hρ ρN hρN c hc v hvN fun T hT ρT hρT F hF => ?_
    exact homOK_apply_mem hy (hval T hT) ρ ρT hρ hρT hF fun f hf => hvJ T hT f hf
  · -- validity of the equations
    intro I hI'
    obtain ⟨T, hT, f, -, rfl⟩ := (heqs I).1 hI'
    exact eqPI_valid hy (hval T hT) f
  · -- the transporter
    intro ρ hρ ch₀ hch σ hσ
    set ch : y.base.H → Fin y.base.D → ZMod y.p := ch₀ with hchdef
    -- `f(ĉ_g) ≡ g b_f - b_f` modulo `J`
    have hcob : ∀ T ∈ targ y, ∀ ρT, (tgtOf y T).base.RepOK (decFp y.p) ρT → ∀ f ∈ homFs y T,
        ∀ g : y.base.H, fMat y T f *ᵥ ch g -
          ((tgtOf y T).base.L ρT g *ᵥ decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f) -
            decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f)) ∈
          (tgtOf y T).base.Psp (decFp y.p) := by
      intro T hT ρT hρT' f hf g
      have hTv := hval T hT
      have hF := homFs_homOK hy hTv ρ ρT hρ hρT' hf
      have hgen := bOf_gen hy hTv ρ ρT hρ hρT' hf (hH1 T hT ρ hρ ρT hρT' _ hF)
      have hL1 : y.base.L ρ 1 = 1 := Alg2.L_one hI
      have hLm : ∀ g h, y.base.L ρ (g * h) = y.base.L ρ g * y.base.L ρ h := Alg2.L_mul hI
      have hT1 : (tgtOf y T).base.L ρT 1 = 1 := Alg2.L_one hTv.base
      have hTm : ∀ g h, (tgtOf y T).base.L ρT (g * h) =
          (tgtOf y T).base.L ρT g * (tgtOf y T).base.L ρT h := Alg2.L_mul hTv.base
      have hJ : ∀ g, ∀ v ∈ (tgtOf y T).base.Psp (decFp y.p),
          (tgtOf y T).base.L ρT g *ᵥ v ∈ (tgtOf y T).base.Psp (decFp y.p) :=
        fun g v hv => Alg2.Psp_mulVec_mem hTv.base hρT' g hv
      have hK : ∀ v ∈ NUsp y.base (detAlg targ y).1, fMat y T f *ᵥ v ∈
          (tgtOf y T).base.Psp (decFp y.p) := fun v hv => ((hn2 v).1 hv).2 T hT f hf
      have hcoc : ∀ g h, ch (g * h) - (ch g + y.base.L ρ g *ᵥ ch h) ∈
          NUsp y.base (detAlg targ y).1 := hch.2.1
      have hchN : ∀ g, ch g ∈ y.base.Nsp (decFp y.p) := hch.1
      refine genGroup_ind (Q := fun g => CobAt (fMat y T f) ((tgtOf y T).base.L ρT)
        ((tgtOf y T).base.Psp (decFp y.p)) ch
        (decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f)) g) ?_
        (cob_one hL1 hT1 _ hK hcoc _)
        (fun a b ha hb => cob_mul hTm hJ _ hK hcoc _ hchN hF.2 ha hb)
        (fun a ha => cob_inv hL1 hT1 hTm hJ _ hK hcoc _ hchN hF.2 ha) g
      intro l hl τ hτ
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      have h1 : fMat y T f *ᵥ (ch ⟨τ, mem_genGroup_of_permRep (List.getElem_mem hj) hτ⟩ -
          decVec (decFp y.p) y.base.D (y.base.c.getD j [])) ∈
          (tgtOf y T).base.Psp (decFp y.p) := hK _ (hch.2.2 j hj τ hτ)
      have hg2 : fMat y T f *ᵥ decVec (decFp y.p) y.base.D (y.base.c.getD j []) -
          ((tgtOf y T).base.L ρT
            (⟨τ, mem_genGroup_of_permRep (List.getElem_mem hj) hτ⟩ : y.base.H) *ᵥ
            decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f) -
            decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f)) ∈
          (tgtOf y T).base.Psp (decFp y.p) := hgen j hj τ hτ
      show CobAt _ _ _ _ _ _
      unfold CobAt
      convert add_mem h1 hg2 using 1
      rw [mulVec_sub, sub_add_sub_cancel]
      exact rfl
    -- the transporter of one equation
    set X := decVec (decFp y.p) y.base.D y.base.x
    set Y := decVec (decFp y.p) y.base.D y.base.y
    let sH : y.base.H := ⟨σ, hσ⟩
    have hw : y.base.L ρ sH *ᵥ X + ch sH - Y ∈ y.base.Nsp (decFp y.p) :=
      sub_mem (add_mem (Alg2.Nsp_mulVec_mem hI hρ sH hI.2.2.x_mem) (hch.1 sH)) hI.2.2.y_mem
    have hone : ∀ T ∈ targ y, ∀ f ∈ homFs y T,
        (σ ∈ PTrG (Alg2.hGrp y.base) (eqPI y T f) ↔
          fMat y T f *ᵥ (y.base.L ρ sH *ᵥ X + ch sH - Y) ∈ (tgtOf y T).base.Psp (decFp y.p)) := by
      intro T hT f hf
      have hTv := hval T hT
      obtain ⟨ρT, hρT'⟩ := hρT T hT
      have hF := homFs_homOK hy hTv ρ ρT hρ hρT' hf
      -- the transporter of the equation, by the unique representation
      have hP : σ ∈ PTrG (Alg2.hGrp y.base) (eqPI y T f) ↔
          (tgtOf y T).base.L ρT sH *ᵥ decVec (decFp y.p) (tgtOf y T).base.D (eqPI y T f).base.x -
            decVec (decFp y.p) (tgtOf y T).base.D (eqPI y T f).base.y ∈
            (tgtOf y T).base.Psp (decFp y.p) := by
        constructor
        · rintro ⟨h, hh, hm⟩
          have : h = sH := Subtype.ext hh
          subst this
          exact hm ρT hρT'
        · intro hm
          refine ⟨sH, rfl, fun ρ' hρ' => ?_⟩
          rw [← rep_unique (J := (tgtOf y T).base) hρT' hρ']
          exact hm
      rw [hP, eqPI_x hy hTv, eqPI_y hy hTv]
      have e : fMat y T f *ᵥ (y.base.L ρ sH *ᵥ X + ch sH - Y) -
          ((tgtOf y T).base.L ρT sH *ᵥ (fMat y T f *ᵥ X +
            decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f)) -
            (fMat y T f *ᵥ Y + decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f))) =
          (fMat y T f *ᵥ (y.base.L ρ sH *ᵥ X) - (tgtOf y T).base.L ρT sH *ᵥ (fMat y T f *ᵥ X)) +
          (fMat y T f *ᵥ ch sH - ((tgtOf y T).base.L ρT sH *ᵥ
            decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f) -
            decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f))) := by
        simp only [mulVec_add, mulVec_sub]; abel
      have hdiff : fMat y T f *ᵥ (y.base.L ρ sH *ᵥ X + ch sH - Y) -
          ((tgtOf y T).base.L ρT sH *ᵥ (fMat y T f *ᵥ X +
            decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f)) -
            (fMat y T f *ᵥ Y + decVec (decFp y.p) (tgtOf y T).base.D (bOf y T f))) ∈
          (tgtOf y T).base.Psp (decFp y.p) := by
        rw [e]; exact add_mem (hF.2 sH X hI.2.2.x_mem) (hcob T hT ρT hρT' f hf sH)
      constructor
      · intro h
        have := add_mem hdiff h
        rwa [sub_add_cancel] at this
      · intro h
        have := sub_mem h hdiff
        rwa [sub_sub_cancel] at this
    constructor
    · rintro ⟨h, hh, hm⟩ I hI'
      have : h = sH := Subtype.ext hh
      subst this
      obtain ⟨T, hT, f, hf, rfl⟩ := (heqs I).1 hI'
      exact (hone T hT f hf).2 (((hn2 _).1 hm).2 T hT f hf)
    · intro h
      refine ⟨sH, rfl, (hn2 _).2 ⟨hw, fun T hT f hf => ?_⟩⟩
      exact (hone T hT f hf).1 (h _ ((heqs _).2 ⟨T, hT, f, hf, rfl⟩))

end GroupIso.ThreeTensor.W3Cubic
