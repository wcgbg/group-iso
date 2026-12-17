import GroupIso.Classical.Alg.Cogen.W20.SymSpec

/-!
# The symmetric-square model `T/A` of a symplectic factor, decoded

A helper for `W21CogenSp.envCover0_spSquare` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:representation-reduction`), namespace
`GroupIso.W21CogenSp`. For the factor `a` of the block, the module of `W20CogenSpO.symOut I
(fieldData I)` is `Mat(n, L)²` in flattened coordinates (`L` the presented field of the factor,
`n = iN I a`): `sym_target` gives an additive bijection `U₂` onto `Mat(n, L)²` carrying the
numerator to the first copy, the denominator to its alternating matrices, and the listed action
matrices to `A ↦ ρ(g) A ρ(g)ᵀ` for the natural representation `ρ = natRep` of the field data (the
facts proved inside `W20CogenSpO.symOut_core`: `unflat_bijective`, `mem_symNum_iff`,
`mem_symDen_iff`, `rd_conj`, `unflat_symAct`).

All proved; no citation.
-/

namespace GroupIso.W21CogenSp

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.W4Cogen GroupIso.MatrixGroup
  GroupIso.W20CogenSpO GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

/-- **The model `T/A` in coordinates.** -/
theorem sym_target (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (a : ℕ)
    (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (hne : I.shape ≠ []) (ha : a < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I a)).toPoly)] :
    ∃ U₂ : (Fin (symOut I (fieldData I)).modE.dim → ZMod I.p) ≃+
        (Matrix (Fin (iN I a)) (Fin (iN I a)) (coordField I.p (iPoly I a)).K ×
          Matrix (Fin (iN I a)) (Fin (iN I a)) (coordField I.p (iPoly I a)).K),
      (∀ v, v ∈ I.numOf (symOut I (fieldData I)).modE ↔ (U₂ v).2 = 0) ∧
      (∀ v, v ∈ I.denOf (symOut I (fieldData I)).modE ↔
        (U₂ v).1 ∈ (altSub : Submodule (coordField I.p (iPoly I a)).K
          (Matrix (Fin (iN I a)) (Fin (iN I a)) (coordField I.p (iPoly I a)).K)) ∧
          (U₂ v).2 = 0) ∧
      (∀ j < I.gens.length, ∀ g : I.grp, (∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
          Matrix _ _ (ZMod I.p)) =
            decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) → ∀ v,
        U₂ (decMat (decFp I.p) (symOut I (fieldData I)).modE.dim
            (symOut I (fieldData I)).modE.dim ((symOut I (fieldData I)).modE.act.getD j []) *ᵥ v) =
          (((natRep I hI ha g : GL _ _) : Matrix _ _ _) * (U₂ v).1 *
              ((natRep I hI ha g : GL _ _) : Matrix _ _ _)ᵀ,
            ((natRep I hI ha g : GL _ _) : Matrix _ _ _) * (U₂ v).2 *
              ((natRep I hI ha g : GL _ _) : Matrix _ _ _)ᵀ)) := by
  classical
  -- the factor of the block
  have hfac : facOf (shapeT I.shape) = a := by
    obtain ⟨c1, rest, hsh⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨hc1ne, hc1a⟩ := (W12Cogen.blockB_iff a c1).1 (hZ c1 (hsh ▸ List.mem_cons_self))
    obtain ⟨f1, rest1, hc1⟩ := List.exists_cons_of_ne_nil hc1ne
    have := hc1a f1 (hc1 ▸ List.mem_cons_self)
    simp [facOf, shapeT, hsh, hc1, toT, this]
  have hfd : fdAt (fieldData I) a = fieldOf I.p (I.d a) I.budget (facMats I.gens a) := by
    rw [fdAt, fieldData, List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map,
      List.getElem_range]
  have hFv : (coordField I.p (iPoly I a)).Valid := field_valid I hI ha
  have hmodE : (symOut I (fieldData I)).modE =
      ⟨2 * (iN I a * iN I a * (coordField I.p (iPoly I a)).deg), I.gens.map fun r =>
        symAct I.p (iN I a) (coordField I.p (iPoly I a)).deg
          (rhoL I.p (I.d a) (iE I a) (r.getD a [])),
        symNum (iN I a) (coordField I.p (iPoly I a)).deg,
        symDen (iN I a) (coordField I.p (iPoly I a)).deg⟩ := by
    unfold symOut
    simp only [hfac, hfd]
    rfl
  set F := coordField I.p (iPoly I a) with hF
  set n := iN I a with hn
  set E := iE I a with hE
  rw [hmodE]
  obtain ⟨Fs0, Φ0, hw0⟩ := hI.classical
  have hd : I.d a = n * F.deg := by
    let _ : Algebra (ZMod I.p) (Fs0 ⟨a, ha⟩).K := ZMod.algebra (Fs0 ⟨a, ha⟩).K I.p
    obtain ⟨-, -, -, -, -, hd, -⟩ := witness_key I hI hw0 ha
    exact hd
  let N := 2 * (n * n * F.deg)
  let S := symSum I.p a (iPoly I a) n E
  have hbij := unflat_bijective S hFv n rfl rfl
  let U : (Fin N → ZMod I.p) ≃+ S.Amb := AddEquiv.ofBijective (unflatHom S N) hbij
  have hbijE := (coordOK I hI ha).bij
  refine ⟨U, fun v => mem_symNum_iff S hFv n rfl rfl v,
    fun v => mem_symDen_iff (F := F) a E hFv n v, fun j hj g hg v => ?_⟩
  have hGd : decMat (decFp I.p) (I.d a) (I.d a) ((I.gens.getD j []).getD a []) =
      ((I.natGL a g : GL (Fin (I.d a)) (ZMod I.p)) : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) := by
    rw [natGL_apply I ha]; exact (hg ⟨a, ha⟩).symm
  obtain ⟨hEu, hrel⟩ := rd_conj (F := F) n hd E
    ((I.natGL a g : GL (Fin (I.d a)) (ZMod I.p)) : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p))
    ((natRep I hI ha g : GL (Fin n) F.K) : Matrix (Fin n) (Fin n) F.K) hbijE
    (fun v => (natRep_mulVec I hI ha g v).symm)
  have hR : ∀ w, rd (F := F) n F.deg (decMat (decFp F.p) (I.d a) (I.d a)
      (rhoL I.p (I.d a) E ((I.gens.getD j []).getD a [])) *ᵥ w) =
      ((natRep I hI ha g : GL (Fin n) F.K) : Matrix (Fin n) (Fin n) F.K) *ᵥ rd n F.deg w := by
    intro w
    have e : decMat (decFp F.p) (I.d a) (I.d a) (rhoL I.p (I.d a) E ((I.gens.getD j []).getD a [])) =
        decMat (decFp F.p) (I.d a) (I.d a) E *
          ((I.natGL a g : GL (Fin (I.d a)) (ZMod I.p)) : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) *
          (decMat (decFp F.p) (I.d a) (I.d a) E)⁻¹ := by
      rw [rhoL, matMulF_dec, matMulF_dec, (invL_dec _ _ hEu).1, hGd]
    rw [e]
    exact hrel w
  have hact : (I.gens.map fun r => symAct I.p n F.deg (rhoL I.p (I.d a) E (r.getD a []))).getD j [] =
      symAct I.p n F.deg (rhoL I.p (I.d a) E ((I.gens.getD j []).getD a [])) := by
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      ← List.getD_eq_getElem _ [] hj]
  change S.unflat (decMat (decFp I.p) N N ((I.gens.map fun r =>
    symAct I.p n F.deg (rhoL I.p (I.d a) E (r.getD a []))).getD j []) *ᵥ v) 0 = _
  rw [hact]
  exact unflat_symAct (F := F) a E n hd _ _ hR v

end GroupIso.W21CogenSp
