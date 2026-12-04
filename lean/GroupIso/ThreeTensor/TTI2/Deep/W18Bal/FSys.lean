import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.FCands
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.ZCall
import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Poly
import GroupIso.ThreeTensor.TTI2.Deep.G6.PolyTime
import GroupIso.ThreeTensor.TTI2.Deep.W19FSys.G7

/-!
# The balanced one-pair pattern: the compatible field-value maps

The construction of `tensor:compatible-field-quotients` (`tensor:putting-field-values-one-field`, the construction
`tensor:compatible-field-quotients`) applied to the operators of `tensor:balanced-pairing-contractions`
in the balanced one-pair pattern of `tensor:affine-reduction` ("construct the
linear field-value maps. Reject unequal common field degrees; for equal degrees, use the same
deterministically constructed prime-power extensions and tensor basis in the two constructions,
embedding both sets of quotient fields in that one field"), and the candidate actions on the marks
of the unpaired argument computed from it (`TTI2/Deep/W18Bal/FCands.lean`).

* `g7_field_sys` (proved): a polynomial-time algorithm computing a field
  `K ≤ Mat_L(F_p)`, the list of the images of the elements of `𝕂 = End_D̂(V_j)` under an
  embedding `ε : 𝕂 → K`, and the listed field-value maps `λ_x`, `λ_y` (images of the unit vectors
  of `V_i^*`), forming compatible systems (`W17FMaps.CompSys`) for the operators
  `O_T(ξ) = T(ξ) N₀^{-1}` of the source and of the target when no triple of either fails.
  Proved from the generic construction `W19FSys.fsGen` (`TTI2/Deep/W19FSys/`), the list algorithm
  of `W18FMaps.fsAlg` with the operators given by lists, instantiated at the calls of Step G7
  (`W19FSys.fsG7`, `W19FSys.fsI_spec`).
* `candsI`, `injCands`: the candidate actions (`W18Bal.candsG`) for the argument `i` and for the
  unpaired argument; `injCands_eq`, `injCands_polyTime`.
-/

namespace GroupIso.W18Bal

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W17Bal
open GroupIso.W16Jz (commSub)
open GroupIso.W17FMaps (CompSys)
open GroupIso.W16T3b (lamM)
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.W9Deep (othJ othL lcC1 tCall zeroC)
open GroupIso.W12Cubic (Dh vmat)
open GroupIso.W12G7 (G7Hyp exitC)
open GroupIso.W15Alt (exitIB)
open GroupIso.W16Pair (pairB balB)
open QTMTInst (encFMat encFVec)

/-- **The compatible field-value maps of the balanced one-pair pattern**
(`tensor:compatible-field-quotients`, statement of `tensor:compatible-field-quotients`, the construction
`tensor:compatible-field-quotients`, applied to the operators of `tensor:balanced-pairing-contractions`,
as used in `tensor:affine-reduction`).

There is `C₁` such that for every threshold constant `C ≥ C₁` there is a polynomial-time
algorithm `fs` computing, on every call `g`, a size `L` and three lists `es`, `lx`, `ly` of
`L × L` matrices such that, for every root parameter `R` and every call `f` on which Step G7 runs,
at the comparison `g = W9Deep.tCall C f`, in the balanced one-pair pattern (`balB`) after the
direct tests, if neither the source nor the target has a failing triple of marks
(`tupA = false`), then for the unpaired argument `i` (`B_i ≠ 0`, paired arguments `j`, `l`) and
every representation `ρ` of the call, with `𝕂 = End_D̂(V_j)` (`commSub`, `D̂ = W12Cubic.Dh`) and
`N₀` the first listed basis vector of `B_i`, there are a subalgebra `K ≤ Mat_L(F_p)` that is a
field and a ring map `ε : 𝕂 → K` such that

* `es` lists exactly the images `ε(c)`, `c ∈ 𝕂` (each image is listed, each listed matrix is an
  image);
* for every inverse `N'` of `N₀`, the linear map `λ_x = lamM lx` (with `λ_x(e_t)` the `t`-th listed
  matrix) is a compatible field-value system (`W17FMaps.CompSys`) for the operators
  `O_x(ξ) = T_x(ξ) N'` of the source: for every triple `S` of marks with a nonzero entry, a ring
  map from the triple algebra `⟨𝕂, O_x(ξ) : ξ ∈ S⟩` to `K` extending `ε`, mapping each `O_x(S_k)`
  to `λ_x(S_k)`, whose kernel annihilates at least `needT = f (a - ⌊a/32⌋)` prime-field dimensions
  (the field quotient with the large annihilator, `tensor:compatible-field-quotients`);
* the same for the target and `λ_y = lamM ly`, in the same field `K` over the same `ε`.

In the paper (`tensor:compatible-field-quotients`): the large field quotients of the triple algebras are
compatible (their kernels are determined by the large annihilators); `K` is the tensor product
over `𝔽` of extensions of the prime-power degrees `ℓ^{v_ℓ(E)} ≤ a`, `E` the least common multiple
of the singleton degrees (found by enumeration and irreducibility tests, `|𝔽|^{O(a)}`); each
singleton quotient is embedded by a root of its defining polynomial in the enumerated subfield
`ker(Frob_𝔽^{e} - I)`, and the pair discrepancies are corrected by the Chinese remainder theorem;
for the two tensors one field of degree `lcm(E_x, E_y)` over `𝔽` serves (the comparison is empty
when the degrees differ, `tensor:affine-reduction`). The number of marks is `p^{d_i}`, within the budget, and
`[K : F_p] ≤ f · lcm(1, …, a) ≤ p^{O(d)}`.

Proved with `C₁ = lcC1` by the algorithm `W19FSys.fsG7`: the list algorithm `W19FSys.fsGen` (the
algorithm of `W18FMaps.fsAlg`, which proves `tensor:ordinary-field-maps`, with the operators read
from lists) on the instance `W19FSys.g7In` (the basis of `𝕂`, the operators `T(e_t) N₀^{-1}` of the
unit vectors of `V_i^*` for both tensors, and the threshold `needT`), followed by the enumeration
of the images of all elements of `𝕂` (`W19FSys.esL`, `p^{dim 𝕂} ≤ p^{d_j} ≤ budget`). As in
`W18FMaps.fsAlg`, the field `K` is the compositum of the selected singleton and pair quotients of
both tensors (one field for the source and the target), obtained by successive tensor products
whose first factor is found by `struct:algebra` (`Cited.ron90_quotient`), and the Frobenius
corrections are made greedily (the Chinese remainder argument, `W18FMaps.greedy_crt`); its degree
divides `lcm(1, …, d_j)`. The hypotheses of the generic construction hold at a call of Step G7
(`W19FSys.g7_FdHyp`: `𝕂` is a field, `d_j < 2 needT`, `needT ≤ d_j`; `W19FSys.g7_OpHyp`), and no
failing triple (`tupA = false`, `W17Bal.tupB_iff`) gives the large field quotients of all triple
algebras (`W19FSys.allPass_of_tupB`, with `W19FSys.tAlg_eq_bAlg`). The inverse `N'` of `N₀` is
unique. -/
theorem g7_field_sys : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∃ fs : CallSt → ℕ × List FMat × List FMat × List FMat,
    ComputableInPolyTime fs encCallSt (encPair encUnary (encPair (encList encFMat)
      (encPair (encList encFMat) (encList encFMat)))) ∧
    ∀ (R : TRoot) (f : CallSt), G7Hyp R C f →
      zeroC (tCall C f).1 = false → exitC (tCall C f) = none →
      exitIB C (tCall C f).1 = false → balB C (tCall C f).1 = true →
      tupA C (tCall C f).1 (tCall C f).1.x = false →
      tupA C (tCall C f).1 (tCall C f).1.y = false →
      ∀ i < 3, pairB C (tCall C f).1 i = true →
      ∀ [Fact (pOf (tCall C f)).Prime]
        (ρ : (i : ℕ) → (tCall C f).1.H →* Matrix (Fin ((tCall C f).1.d i))
          (Fin ((tCall C f).1.d i)) (ZMod (pOf (tCall C f)))),
        (tCall C f).1.RepOK (decFp (pOf (tCall C f))) ρ →
      ∃ (K : Subalgebra (ZMod (pOf (tCall C f)))
          (Matrix (Fin (fs (tCall C f)).1) (Fin (fs (tCall C f)).1) (ZMod (pOf (tCall C f)))))
        (_ : IsField K) (ε : commSub (Dh C (tCall C f) ρ) (ρ (othJ i)) →+* K),
        (∀ c, ∃ e ∈ (fs (tCall C f)).2.1,
          decMat (decFp (pOf (tCall C f))) (fs (tCall C f)).1 (fs (tCall C f)).1 e =
            ((ε c : K) : Matrix (Fin (fs (tCall C f)).1) (Fin (fs (tCall C f)).1)
              (ZMod (pOf (tCall C f))))) ∧
        (∀ e ∈ (fs (tCall C f)).2.1, ∃ c,
          decMat (decFp (pOf (tCall C f))) (fs (tCall C f)).1 (fs (tCall C f)).1 e =
            ((ε c : K) : Matrix (Fin (fs (tCall C f)).1) (Fin (fs (tCall C f)).1)
              (ZMod (pOf (tCall C f))))) ∧
        ∀ N' : Matrix (Fin ((tCall C f).1.d (othL i))) (Fin ((tCall C f).1.d (othJ i)))
            (ZMod (pOf (tCall C f))),
          vmat (decVec (decFp (pOf (tCall C f)))
            ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)) * N' = 1 →
          N' * vmat (decVec (decFp (pOf (tCall C f)))
            ((tCall C f).1.d (othJ i) * (tCall C f).1.d (othL i)) (eta0 C (tCall C f).1 i)) = 1 →
          CompSys (commSub (Dh C (tCall C f) ρ) (ρ (othJ i)))
            (fun ξ => con (slcN (tCall C f).1.d i
              (decVec (decFp (pOf (tCall C f))) (tCall C f).1.D (tCall C f).1.x)) ξ * N')
            (needT C (tCall C f).1 i) K ε
            (lamM (pOf (tCall C f)) (fs (tCall C f)).1 ((tCall C f).1.d i) (fs (tCall C f)).2.2.1) ∧
          CompSys (commSub (Dh C (tCall C f) ρ) (ρ (othJ i)))
            (fun ξ => con (slcN (tCall C f).1.d i
              (decVec (decFp (pOf (tCall C f))) (tCall C f).1.D (tCall C f).1.y)) ξ * N')
            (needT C (tCall C f).1 i) K ε
            (lamM (pOf (tCall C f)) (fs (tCall C f)).1 ((tCall C f).1.d i) (fs (tCall C f)).2.2.2) := by
  refine ⟨lcC1, fun C hC => ⟨GroupIso.W19FSys.fsG7 C, GroupIso.W19FSys.fsG7_polyTime hC, ?_⟩⟩
  intro R f hf _ _ _ hb htx hty i hi hpi _ ρ hρ
  obtain ⟨i', -, -, hpo'', -, -⟩ := balB_unique hb
  have hii : i = i' := by
    by_contra hne
    have := hpo'' i hi hne
    rw [hpi] at this
    exact Bool.noConfusion this
  have hpo' : ∀ k < 3, k ≠ i → pairB C (tCall C f).1 k = false := fun k hk hki =>
    hpo'' k hk (hii ▸ hki)
  rw [GroupIso.W19FSys.fsG7_eq hi hpi hpo']
  rw [GroupIso.W19FSys.tupA_eq hi hpi hpo'] at htx hty
  have hg : GroupIso.ThreeTensor.TTI2.TInv R (tCall C f) := GroupIso.W9Deep.tinv_tCall hf.inv C
  have hirr : ∀ k < 3, GroupIso.ThreeTensor.TTI2.IrredArg (tCall C f) k := fun k hk => hf.irr k hk
  have hS := setting_g hg hC hρ hirr (irrOn_g hC hf hρ) hpi
  exact GroupIso.W19FSys.fsI_spec hg hC hρ hi hirr hS htx hty

/-! ### The candidate actions at a call -/

/-- **The candidate actions on the marks of `V_i`** from the computed field-value maps. -/
noncomputable def candsI (fs : CallSt → ℕ × List FMat × List FMat × List FMat) (i : ℕ)
    (g : CallSt) : List (List FVec) :=
  candsG g.1.field.p (fs g).1 (g.1.d i) (fs g).2.1 (fs g).2.2.1 (fs g).2.2.2

/-- **The candidate actions for the unpaired argument.** -/
noncomputable def injCands (fs : CallSt → ℕ × List FMat × List FMat × List FMat) (C : ℕ)
    (g : CallSt) : List (List FVec) :=
  if pairB C g.1 0 then candsI fs 0 g else if pairB C g.1 1 then candsI fs 1 g else candsI fs 2 g

/-- In the one-pair pattern with unpaired argument `i`, `injCands` is `candsI` for `i`. -/
theorem injCands_eq {fs : CallSt → ℕ × List FMat × List FMat × List FMat} {C : ℕ} {g : CallSt}
    {i : ℕ} (hi : i < 3) (hpi : pairB C g.1 i = true)
    (hpo : ∀ i' < 3, i' ≠ i → pairB C g.1 i' = false) :
    injCands fs C g = candsI fs i g := by
  interval_cases i
  · simp [injCands, hpi]
  · simp [injCands, hpi, hpo 0 (by norm_num) (by norm_num)]
  · simp [injCands, hpo 0 (by norm_num) (by norm_num), hpo 1 (by norm_num) (by norm_num)]

/-- **The candidate actions are computed in polynomial time** when the field-value maps are. -/
theorem injCands_polyTime {C : ℕ} (hC : lcC1 ≤ C)
    {fs : CallSt → ℕ × List FMat × List FMat × List FMat}
    (hfs : ComputableInPolyTime fs encCallSt (encPair encUnary (encPair (encList encFMat)
      (encPair (encList encFMat) (encList encFMat))))) :
    ComputableInPolyTime (injCands fs C) encCallSt (encList (encList encFVec)) := by
  have hq : ComputableInPolyTime (fun g : CallSt => g.1) encCallSt QTMTInst.enc := fst _ _
  have hp : ∀ i, ComputableInPolyTime (fun g : CallSt => pairB C g.1 i) encCallSt encBool :=
    fun i => (pairBal_polyTime hC i).comp hq
  have hpp := GroupIso.W9Deep.qp_polyTime.comp hq
  have hL : ComputableInPolyTime (fun g : CallSt => (fs g).1) encCallSt encUnary :=
    (fst _ _).comp hfs
  have hes : ComputableInPolyTime (fun g : CallSt => (fs g).2.1) encCallSt (encList encFMat) :=
    (fst _ _).comp ((snd _ _).comp hfs)
  have hlx : ComputableInPolyTime (fun g : CallSt => (fs g).2.2.1) encCallSt (encList encFMat) :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hfs))
  have hly : ComputableInPolyTime (fun g : CallSt => (fs g).2.2.2) encCallSt (encList encFMat) :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp hfs))
  have hV : ∀ i, ComputableInPolyTime (candsI fs i) encCallSt (encList (encList encFVec)) := by
    intro i
    have hd := (GroupIso.W9Deep.qdk_polyTime i).comp hq
    exact candsG_polyTime.comp (g := fun g : CallSt => (g.1.field.p, (fs g).1, g.1.d i,
      (fs g).2.1, (fs g).2.2.1, (fs g).2.2.2)) (hpp.prod (hL.prod (hd.prod (hes.prod
        (hlx.prod hly)))))
  unfold injCands
  exact ComputableInPolyTime.ite (hp 0) (hV 0) (ComputableInPolyTime.ite (hp 1) (hV 1) (hV 2))

end GroupIso.W18Bal
