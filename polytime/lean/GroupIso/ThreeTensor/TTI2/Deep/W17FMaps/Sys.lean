import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Kap
import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Cands
import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Main
import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Poly

/-!
# The field-value maps of Step T3 from a computed compatible system

`tensor:ordinary-field-maps` (`tensor:T3-proof`) reduced to the construction of
`tensor:compatible-field-quotients` (`tensor:putting-field-values-one-field`).

* `field_sys_alg`: a polynomial-time algorithm computing a field `K ≤ Mat_L(F_p)` with an
  embedding `ε : 𝔽 → K`, the images under `ε` of a basis of `𝔽`, and the listed field-value maps
  `λ_T`, `λ_{T'}` (images of the unit vectors of `A₁`), forming a compatible system (`CompSys`) for
  each tensor that passes every test of Step T2. Proved from the list algorithm `W18FMaps.fsAlg`,
  its correctness `W18FMaps.fsAlg_spec` and its polynomial-time certificate
  `W18FMaps.fsAlg_polyTime` (`ThreeTensor/TTI2/Deep/W18FMaps/`).
* `fieldMaps_spec`: the three facts of `W14T23.t3_field_maps` from such data: the field and the
  scalars, `(tensor:T3-zero-rank)` (`zero_rank`) and `(tensor:T3-covariance)` (`covariance` with
  `passes_of_solution`).
-/

namespace GroupIso.W17FMaps

open Matrix Module Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W11DeepT (contr actA)
open GroupIso.W12Glue (TIn)
open GroupIso.W13T (sameType)
open GroupIso.W14T23 (endD opO Passes fDeg aDim rDef pairN dT dT')

/-- **The compatible field-value systems of Step T3** (`tensor:compatible-field-quotients`,
`tensor:putting-field-values-one-field`, the construction `tensor:compatible-field-quotients`, as used in
`tensor:ordinary-field-maps`). For every threshold constant `C ≥ lcC1` there is a
polynomial-time algorithm computing, on every call `g`, a size `L` and three lists `εs`, `lT`,
`lT'` of `L × L` matrices such that on every input of the tensor reductions with nonzero tensors,
`dim A₁` least and the same type (Step T0), for every representation `ρ` of the call: there are a
subalgebra `K ≤ Mat_L(F_p)` that is a field and a ring map `ε : 𝔽 → K` (`𝔽 = End_D(A₂)`) with

* `εs` listing the images `ε(bᵢ)` of the basis `bF` of `𝔽` (from these `kapL` lists `ε(𝔽^×)`,
  `kap_spec`);
* if every triple of vectors of `A₁` with a nonzero entry passes the test of Step T2 for `T`, the
  linear map `λ_T = lamM lT` (with `λ_T(eᵢ)` the `i`-th listed matrix) is a compatible field-value
  system for the operators `O(v)` of `T` (`CompSys`: the field quotients `𝕂_S` of the triple
  algebras `𝓑_S` with the large annihilators, embedded compatibly in `K` over `ε`, with
  `λ_T(v)` the image of `O(v)`, `tensor:ordinary-field-maps`);
* the same for `T'` and `λ_{T'} = lamM lT'`, in the same field `K` over the same `ε`.

The manuscript constructs `K` as the tensor product over `𝔽` of extensions of prime-power degrees
`ℓ^{v_ℓ(E)} ≤ a`, `E = lcm_v [𝕂_{v} : 𝔽]` (found by enumeration and irreducibility tests), embeds
each singleton quotient by finding a root of its defining polynomial in the subfield
`ker(Frob_𝔽^{e_v} - I)`, and makes the Frobenius corrections of the pair discrepancies by the
Chinese remainder theorem (`tensor:compatible-field-quotients`). The Lean algorithm `W18FMaps.fsAlg` follows the
same plan with two equivalent implementation choices: the field `K` is the compositum of `𝔽` and of
the selected singleton and pair quotients of both tensors, obtained by successive tensor products
whose first factor is found by `struct:algebra` (`Cited.ron90_quotient`), with one recorded root of
each adjoined field; and the Frobenius corrections are made greedily, choosing for each unit vector
the first Frobenius conjugate compatible with all earlier pair quotients, whose correctness is the
Chinese remainder argument (`W18FMaps.greedy_crt`). The manuscript bounds the prime-field degree
of each tensor's field by `f · lcm(1, …, a) ≤ p^{O(d)}`, where `f = [𝔽 : F_p]` and `a = dim_𝔽 A₂`
(`(tensor:T3-field-size)`, `tensor:ordinary-field-maps`). For the shared compositum used here,
`L = [K : F_p]` divides `lcm(1, …, dim_{F_p} A₂) ≤ budget⁸`
(`W18FMaps.lcmUpto_le_budget`). -/
theorem field_sys_alg : ∀ C ≥ GroupIso.W9Deep.lcC1,
    ∃ fs : CallSt → ℕ × List FMat × List FMat × List FMat,
    ComputableInPolyTime fs encCallSt (encPair encUnary (encPair (encList QTMTInst.encFMat)
      (encPair (encList QTMTInst.encFMat) (encList QTMTInst.encFMat)))) ∧
    ∀ (R : TRoot) (g : CallSt), TIn R C g → g.1.d 0 ≤ g.1.d 1 → g.1.d 0 ≤ g.1.d 2 →
      decVec (decFp (pOf g)) g.1.D g.1.x ≠ 0 → decVec (decFp (pOf g)) g.1.D g.1.y ≠ 0 →
      sameType C g.1 ≠ none →
      ∀ [Fact (pOf g).Prime] (ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i))
        (ZMod (pOf g))), g.1.RepOK (decFp (pOf g)) ρ →
      ∃ (K : Subalgebra (ZMod (pOf g)) (Matrix (Fin (fs g).1) (Fin (fs g).1) (ZMod (pOf g))))
        (_ : IsField K) (ε : endD g ρ C →+* K),
        (∀ (x : endD g ρ C) (i : ℕ), i < (bF C g.1).length →
          (x : Matrix (Fin (g.1.d 1)) (Fin (g.1.d 1)) (ZMod (pOf g))) =
            decMat (decFp (pOf g)) (g.1.d 1) (g.1.d 1) ((bF C g.1).getD i []) →
          (ε x : Matrix (Fin (fs g).1) (Fin (fs g).1) (ZMod (pOf g))) =
            decMat (decFp (pOf g)) (fs g).1 (fs g).1 ((fs g).2.1.getD i [])) ∧
        ((∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
            Passes g ρ C (pairN C g) (dT g) S) →
          CompSys (endD g ρ C) (fun v => opO (pairN C g) (contr g.1.d v (dT g)))
            (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) K ε
            (GroupIso.W16T3b.lamM (pOf g) (fs g).1 (g.1.d 0) (fs g).2.2.1)) ∧
        ((∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
            Passes g ρ C (pairN C g) (dT' g) S) →
          CompSys (endD g ρ C) (fun v => opO (pairN C g) (contr g.1.d v (dT' g)))
            (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) K ε
            (GroupIso.W16T3b.lamM (pOf g) (fs g).1 (g.1.d 0) (fs g).2.2.2)) := by
  intro C hC
  refine ⟨GroupIso.W18FMaps.fsAlg C, GroupIso.W18FMaps.fsAlg_polyTime C hC, ?_⟩
  intro R g hT _ _ _ _ hs _ ρ hρ
  exact GroupIso.W18FMaps.fsAlg_spec hC hT hs hρ

/-- **The facts of `tensor:ordinary-field-maps` from a compatible system** (`tensor:T3-proof`):
for data `(L, κs, lT, lT')` as computed by `field_sys_alg`, on an input of the tensor reductions on
which every triple passes the test of Step T2 for `T`: the values of `λ_T` and the scalars lie in
a field `K ≤ Mat_L(F_p)`, the scalars are nonzero, `(tensor:T3-zero-rank)` holds, and every tensor
solution `h` satisfies `λ_{T'}(h v) = κ λ_T(v)^{p^j}` with `κ ∈ κs`, `j < L²`
(`(tensor:T3-covariance)`). -/
theorem fieldMaps_spec {R : TRoot} {C : ℕ} {g : CallSt} (hT : TIn R C g)
    (hC : GroupIso.W9Deep.lcC1 ≤ C) (hs : sameType C g.1 ≠ none) [Fact (pOf g).Prime]
    {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod (pOf g))}
    (hρ : g.1.RepOK (decFp (pOf g)) ρ) {L : ℕ} {κs lT lT' : List FMat}
    (hsys : ∃ (K : Subalgebra (ZMod (pOf g)) (Matrix (Fin L) (Fin L) (ZMod (pOf g))))
        (_ : IsField K) (ε : endD g ρ C →+* K),
        (∀ x : endD g ρ C, x ≠ 0 → ∃ κ ∈ κs,
          decMat (decFp (pOf g)) L L κ = (ε x : Matrix (Fin L) (Fin L) (ZMod (pOf g)))) ∧
        (∀ κ ∈ κs, decMat (decFp (pOf g)) L L κ ∈ K ∧ decMat (decFp (pOf g)) L L κ ≠ 0) ∧
        ((∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
            Passes g ρ C (pairN C g) (dT g) S) →
          CompSys (endD g ρ C) (fun v => opO (pairN C g) (contr g.1.d v (dT g)))
            (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) K ε
            (GroupIso.W16T3b.lamM (pOf g) L (g.1.d 0) lT)) ∧
        ((∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
            Passes g ρ C (pairN C g) (dT' g) S) →
          CompSys (endD g ρ C) (fun v => opO (pairN C g) (contr g.1.d v (dT' g)))
            (fDeg g ρ C * (aDim g ρ C - rDef g ρ C)) K ε
            (GroupIso.W16T3b.lamM (pOf g) L (g.1.d 0) lT')))
    (hall : ∀ S : Fin 3 → Fin (g.1.d 0) → ZMod (pOf g), (∃ i, S i ≠ 0) →
      Passes g ρ C (pairN C g) (dT g) S) :
    (∃ K : Subalgebra (ZMod (pOf g)) (Matrix (Fin L) (Fin L) (ZMod (pOf g))),
        IsField K ∧
        (∀ i < g.1.d 0, decMat (decFp (pOf g)) L L (lT.getD i []) ∈ K) ∧
        ∀ κ ∈ κs, decMat (decFp (pOf g)) L L κ ∈ K ∧ decMat (decFp (pOf g)) L L κ ≠ 0) ∧
      (∀ v : Fin (g.1.d 0) → ZMod (pOf g),
        GroupIso.W16T3b.lamM (pOf g) L (g.1.d 0) lT v = 0 ↔
          32 * (contr g.1.d v (dT g)).rank ≤ g.1.d 1) ∧
      ∀ h : g.1.H, shapeMat (pOf g) g.1.d (fun i => ρ i h) rootShape *ᵥ dT g = dT' g →
        ∃ κ ∈ κs, ∃ j < L * L, ∀ v : Fin (g.1.d 0) → ZMod (pOf g),
          GroupIso.W16T3b.lamM (pOf g) L (g.1.d 0) lT' (actA ρ h v) =
            decMat (decFp (pOf g)) L L κ *
              (GroupIso.W16T3b.lamM (pOf g) L (g.1.d 0) lT v) ^ (pOf g ^ j) := by
  obtain ⟨K, hK, ε, hκ1, hκ2, hsT, hsT'⟩ := hsys
  have sysT := hsT hall
  refine ⟨⟨K, hK, fun i hi => ?_, hκ2⟩, fun v => ?_, fun h hTh => ?_⟩
  · -- the listed values lie in `K`
    set ei : Fin (g.1.d 0) → ZMod (pOf g) := Pi.single (⟨i, hi⟩ : Fin (g.1.d 0)) 1 with hei
    have hne : ei ≠ 0 := fun e => by
      have := congrFun e ⟨i, hi⟩
      rw [hei, Pi.single_eq_same] at this
      exact one_ne_zero this
    obtain ⟨ψ, -, hO, -⟩ := sysT (s1 ei) (s1_ne hne)
    have e := hO ⟨_, op_mem_bAlg (s1 ei) 0⟩ 0 rfl
    have e' : GroupIso.W16T3b.lamM (pOf g) L (g.1.d 0) lT (s1 ei 0) =
        decMat (decFp (pOf g)) L L (lT.getD i []) :=
      GroupIso.W16T3b.lamM_single _ _ _ _ ⟨i, hi⟩
    rw [← e', ← e]
    exact (ψ _).2
  · exact zero_rank hT hC hs hρ hK (GroupIso.W16T3b.lamM_zero _ _ _ _) (dT g) sysT v
  · have sysT' := hsT' (passes_of_solution hT hC hs hρ h hTh hall)
    obtain ⟨x, hx, hx0, j, hj, hcov⟩ := covariance hT hC hs hρ h hTh hK
      (GroupIso.W16T3b.lamM_zero _ _ _ _) (GroupIso.W16T3b.lamM_zero _ _ _ _) sysT sysT'
    obtain ⟨κ, hκ, hκe⟩ := hκ1 ⟨x, hx⟩ (fun e => hx0 (congrArg Subtype.val e))
    exact ⟨κ, hκ, j, hj, fun v => by rw [hcov v, hκe]⟩

end GroupIso.W17FMaps
