import GroupIso.MTC.Leaves.W8.GenList
import GroupIso.MTC.Leaves.W7.SQPairAlg
import Mathlib.LinearAlgebra.Matrix.Unique

/-!
# Generators of `K^×` from `struct:algebra`

For `GroupIso.W8MTC.normal_gens` (`lem:semisimple-quotient`: "generators `t` of `K^×` from Lemma
`struct:algebra`"). `kgL ronU p poly`: for each unit generator `A` of the algebra `algI p poly 1`
(the image of `K = Mat(1, K)` under the regular representation, `SQPairUnits.lean`), computed by
the cited algorithm `ronU` (`GroupIso.Cited.ron90_unitGenerators`), the pair `(t, t⁻¹)` read back
by `gL`, `giL`. `kgL_spec`: `t t⁻¹ = 1`, and the `t` generate `K^×`.
-/

namespace GroupIso.W8MTC

open GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA Matrix

/-- The generators of `K^×` with their inverses. -/
def kgL (ronU : AlgInst → List FMat) (p : ℕ) (poly : List ℕ) : List (FElt × FElt) :=
  (ronU (W7MTC.algI p poly 1)).map fun A =>
    (entry (W7MTC.gL p poly 1 A) 0 0, entry (W7MTC.giL p poly 1 A) 0 0)

section Spec

variable {F : FieldPres} [Fact F.p.Prime] [Fact (Irreducible F.toPoly)]

omit [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] in
theorem dec_entry00 (M : FMat) : F.dec (entry M 0 0) = decMat F.dec 1 1 M 0 0 := rfl

theorem mul_one_one {R : Type*} [CommRing R] (M N : Matrix (Fin 1) (Fin 1) R) :
    (M * N) 0 0 = M 0 0 * N 0 0 := by
  simp [Matrix.mul_apply]

/-- **Generators of `K^×`** (`lem:semisimple-quotient`). -/
theorem kgL_spec {ronU : AlgInst → List FMat}
    (hronS : ∀ I : AlgInst, I.Valid → I.UnitsSpec (ronU I)) (hF : F.Valid) :
    (∀ q ∈ kgL ronU F.p F.poly, F.dec q.1 * F.dec q.2 = 1) ∧
      Subgroup.closure (kgSet F (kgL ronU F.p F.poly)) = ⊤ := by
  set I := W7MTC.algI F.p F.poly 1 with hI
  obtain ⟨us, hus, hcl⟩ := hronS I (W7MTC.algI_valid hF 1)
  rw [W7MTC.bind_pure_eq_map, List.forall₂_map_right_iff] at hus
  -- each listed generator is read back with its inverse
  have hgood : ∀ A ∈ ronU I, ∃ u ∈ us,
      regRep hF 1 (decMat F.dec 1 1 (W7MTC.gL F.p F.poly 1 A)) =
        decMat (decFp F.p) (1 * F.deg) (1 * F.deg) A ∧
      decMat F.dec 1 1 (W7MTC.gL F.p F.poly 1 A) * decMat F.dec 1 1 (W7MTC.giL F.p F.poly 1 A) = 1 ∧
      decMat F.dec 1 1 (W7MTC.giL F.p F.poly 1 A) * decMat F.dec 1 1 (W7MTC.gL F.p F.poly 1 A) = 1 := by
    intro A hA
    obtain ⟨u, hu, hAu⟩ := W7MTC.exists_of_forall₂ hus hA
    have hAu' : decMat (decFp F.p) (1 * F.deg) (1 * F.deg) A = u.val := hAu
    obtain ⟨hE1, hE2⟩ := (hcl u).1 (Subgroup.subset_closure hu)
    have hE1' : decMat (decFp F.p) (1 * F.deg) (1 * F.deg) A ∈ W7MTC.EA 1 := by
      rw [hAu']; exact hE1
    have hg := W7MTC.regRep_gL hF 1 hE1'
    have hgi := W7MTC.regRep_giL hF 1 (A := A) hE2 (by rw [hAu']; exact u.mul_inv)
    have h1 : decMat F.dec 1 1 (W7MTC.gL F.p F.poly 1 A) *
        decMat F.dec 1 1 (W7MTC.giL F.p F.poly 1 A) = 1 :=
      regRep_injective hF (by rw [regRep_mul, hg, hgi, regRep_one])
    exact ⟨u, hu, hg, h1, mul_eq_one_comm.1 h1⟩
  refine ⟨fun q hq => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hq
    obtain ⟨-, -, -, h1, -⟩ := hgood A hA
    rw [dec_entry00, dec_entry00, ← mul_one_one, h1]
    simp
  · -- the units of `Mat(1, K)` read back
    let mk1 : FMat → (Matrix (Fin 1) (Fin 1) F.K)ˣ := fun A =>
      if h : decMat F.dec 1 1 (W7MTC.gL F.p F.poly 1 A) *
            decMat F.dec 1 1 (W7MTC.giL F.p F.poly 1 A) = 1 ∧
          decMat F.dec 1 1 (W7MTC.giL F.p F.poly 1 A) *
            decMat F.dec 1 1 (W7MTC.gL F.p F.poly 1 A) = 1 then ⟨_, _, h.1, h.2⟩ else 1
    set gU := (ronU I).map mk1 with hgU
    let ψ : (Matrix (Fin 1) (Fin 1) F.K)ˣ →* (Matrix (Fin I.m) (Fin I.m) (ZMod I.p))ˣ :=
      Units.map (W7MTC.regRepHom hF 1)
    have hψinj : Function.Injective ψ := fun g g' h =>
      Units.ext (regRep_injective hF (congrArg Units.val h))
    have hus_eq : us = gU.map ψ := by
      rw [hgU, List.map_map]
      refine W7MTC.eq_map_of_forall₂ (W7MTC.forall₂_imp_mem hus fun A hA u' hAu' => ?_)
      obtain ⟨u'', -, hg, h1, h2⟩ := hgood A hA
      refine Units.ext ?_
      change regRep hF 1 (mk1 A : Matrix _ _ _) = _
      have hv : (mk1 A : Matrix (Fin 1) (Fin 1) F.K) = decMat F.dec 1 1 (W7MTC.gL F.p F.poly 1 A) := by
        simp only [mk1]; rw [dite_eq_left ⟨h1, h2⟩]
      rw [hv, hg]
      exact hAu'
    -- `Mat(1, K)^× ≃ K^×`
    let E1 : (Matrix (Fin 1) (Fin 1) F.K)ˣ ≃* F.Kˣ := Units.mapEquiv (Matrix.uniqueRingEquiv (m := Fin 1) (A := F.K)).toMulEquiv
    have hE1 : ∀ v : (Matrix (Fin 1) (Fin 1) F.K)ˣ,
        ((E1 v : F.Kˣ) : F.K) = (v : Matrix (Fin 1) (Fin 1) F.K) 0 0 := fun v => rfl
    refine eq_top_iff.2 fun a _ => ?_
    set a1 := E1.symm a
    have hc : ψ a1 ∈ Subgroup.closure {v | v ∈ us} := by
      refine (hcl _).2 ⟨(W7MTC.mem_EA hF 1).2 ⟨_, rfl⟩, (W7MTC.mem_EA hF 1).2 ⟨↑a1⁻¹, rfl⟩⟩
    have hset : {v | v ∈ us} = ψ '' {g | g ∈ gU} := by
      rw [hus_eq]; ext v; simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    rw [hset, ← MonoidHom.map_closure] at hc
    obtain ⟨g', hg', hψg'⟩ := Subgroup.mem_map.1 hc
    have ha1 : a1 ∈ Subgroup.closure {g | g ∈ gU} := by rw [← hψinj hψg']; exact hg'
    have hle : (Subgroup.closure {g | g ∈ gU}).map E1.toMonoidHom ≤
        Subgroup.closure (kgSet F (kgL ronU F.p F.poly)) := by
      rw [MonoidHom.map_closure, Subgroup.closure_le]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hv
      obtain ⟨-, -, -, h1, h2⟩ := hgood A hA
      refine Subgroup.subset_closure ⟨_, List.mem_map.2 ⟨A, hA, rfl⟩, ?_, ?_⟩
      · simp only [MulEquiv.coe_toMonoidHom, hE1, mk1, dite_eq_left (And.intro h1 h2)]
        rfl
      · simp only [MulEquiv.coe_toMonoidHom, hE1, mk1, dite_eq_left (And.intro h1 h2)]
        rw [dec_entry00]
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← mul_one_one, h1]
        simp
    have := hle (Subgroup.mem_map_of_mem _ ha1)
    simpa [a1] using this

end Spec

end GroupIso.W8MTC
