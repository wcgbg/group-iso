import GroupIso.Deg2.W4Bridge.NatRep

/-!
# The natural modules of a classical core: the listed matrices

Correctness of the lists computed by `nmAlg` (`thm:deg3`): lengths, well-formedness,
the representations of `H_D` on the natural modules that they list (`natRepOKp_N`), and the
uniqueness of such representations. Not a numbered environment; all
proved.
-/

namespace GroupIso.W4Bridge

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg GroupIso.Deg2 GroupIso.Deg2.Alg
  GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 Matrix

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {f : CallSt} {gD : List (List ℕ)}

/-- `NatRepOK` of the local call, over `F_p` with `p` the prime of the root. -/
def NatRepOKp (memb : PermGrp × List ℕ → Option SLP) (R : RootPar) (f : CallSt)
    (gD : List (List ℕ))
    (ρN : (k : ℕ) → genGroup f.1.m gD →* Matrix (Fin (ndK memb f gD k)) (Fin (ndK memb f gD k))
      (ZMod R.p)) : Prop :=
  ∀ k < (nmAlg memb (f, gD)).1.length,
    HomOnGens gD ((nmAlg memb (f, gD)).2.map fun r =>
      decMat (decFp R.p) (ndK memb f gD k) (ndK memb f gD k) (r.getD k [])) (ρN k)

theorem natReps_getD (hf : Pre f R) {j k : ℕ} (hj : j < gD.length)
    (hk : k < (natBlocks (nmData memb (f, gD))).length) :
    ((nmAlg memb (f, gD)).2.getD j []).getD k [] =
      matOn R.p (f.1.d (blkK memb f gD k).1) (blkK memb f gD k).2
        (((elemData memb f.1 gD[j]).1).getD (blkK memb f gD k).1 []) := by
  have e1 : (nmAlg memb (f, gD)).2.getD j [] =
      natRepsOf (nmData memb (f, gD)) (elemData memb f.1 gD[j]).1 := by
    have hj' : j < ((nmData memb (f, gD)).2.2.2.2).length := by simpa [nmData] using hj
    show ((nmData memb (f, gD)).2.2.2.2.map (natRepsOf (nmData memb (f, gD)))).getD j [] = _
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map]
    simp [nmData]
  rw [e1]
  simp only [natRepsOf]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  simp only [blkK]
  rw [List.getD_eq_getElem _ _ hk, show (nmData memb (f, gD)).1 = R.p from field_p hf]
  rfl

/-- **The listed matrices are those of the natural representations.** -/
theorem natRepOKp_N [Fact R.p.Prime] (hmemb : MembOK' memb) (hf : Pre f R)
    (hle : genGroup f.1.m gD ≤ f.1.H)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ)
    {N : (k : ℕ) → genGroup f.1.m gD →* Matrix (Fin (ndK memb f gD k)) (Fin (ndK memb f gD k))
        (ZMod R.p)}
    (hN : ∀ k < (natBlocks (nmData memb (f, gD))).length,
      ∀ g s, decMat (decFp R.p) (f.1.d (blkK memb f gD k).1) (f.1.d (blkK memb f gD k).1) s =
          θD hle ρ (blkK memb f gD k).1 g →
        decMat (decFp R.p) (ndK memb f gD k) (ndK memb f gD k)
          (matOn R.p (f.1.d (blkK memb f gD k).1) (blkK memb f gD k).2 s) = N k g) :
    NatRepOKp memb R f gD N := by
  intro k hk j hj σ hσ
  rw [length_natDims] at hk
  have hj' : j < (nmAlg memb (f, gD)).2.length := by simpa [nmAlg, nmCore, nmData] using hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
    ← List.getD_eq_getElem _ [] hj', natReps_getD hf hj hk]
  exact (hN k hk _ _ (decMat_elemData hmemb hf hle hρ hj hσ _)).symm

/-- Homomorphisms from a generated permutation group into a monoid that agree on the generators
are equal. -/
theorem homOnGens_eq_monoid {m : ℕ} {M : Type*} [Monoid M] {gens : List (List ℕ)} {vals : List M}
    {φ ψ : genGroup m gens →* M} (hφ : HomOnGens gens vals φ) (hψ : HomOnGens gens vals ψ) :
    φ = ψ := by
  ext1 ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    exact (hφ j hj x hxl).trans (hψ j hj x hxl).symm
  | one => exact (map_one φ).trans (map_one ψ).symm
  | mul x y hx hy ihx ihy =>
    have e := map_mul φ ⟨x, hx⟩ ⟨y, hy⟩
    have e' := map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩
    exact e.trans (ihx ▸ ihy ▸ e'.symm)
  | inv x hx ih =>
    have h1 : φ (⟨x, hx⟩ : genGroup m gens)⁻¹ * φ ⟨x, hx⟩ = 1 := by
      rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : ψ ⟨x, hx⟩ * ψ (⟨x, hx⟩ : genGroup m gens)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel, map_one]
    show φ (⟨x, hx⟩ : genGroup m gens)⁻¹ = ψ (⟨x, hx⟩ : genGroup m gens)⁻¹
    calc φ (⟨x, hx⟩ : genGroup m gens)⁻¹
        = φ (⟨x, hx⟩ : genGroup m gens)⁻¹ * (ψ ⟨x, hx⟩ * ψ (⟨x, hx⟩ : genGroup m gens)⁻¹) := by
          rw [h2, mul_one]
      _ = (φ (⟨x, hx⟩ : genGroup m gens)⁻¹ * φ ⟨x, hx⟩) * ψ (⟨x, hx⟩ : genGroup m gens)⁻¹ := by
          rw [← ih, mul_assoc]
      _ = ψ (⟨x, hx⟩ : genGroup m gens)⁻¹ := by rw [h1, one_mul]

/-- The inclusion of `⟨gs⟩` takes the listed values on its generators. -/
theorem homOnGens_subtype' {m : ℕ} (gs : List (List ℕ)) :
    HomOnGens gs (gs.map (decPerm m)) (genGroup m gs).subtype := by
  intro j hj σ hσ
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, decPerm_eq hσ]
  rfl

/-- **The natural representations are unique.** -/
theorem natRepOKp_unique {ρN ρN' : (k : ℕ) → genGroup f.1.m gD →*
      Matrix (Fin (ndK memb f gD k)) (Fin (ndK memb f gD k)) (ZMod R.p)}
    (h : NatRepOKp memb R f gD ρN) (h' : NatRepOKp memb R f gD ρN') {k : ℕ}
    (hk : k < (nmAlg memb (f, gD)).1.length) : ρN k = ρN' k :=
  homOnGens_eq_monoid (h k hk) (h' k hk)

theorem natReps_len : (nmAlg memb (f, gD)).2.length = gD.length := by
  simp only [nmAlg, nmCore, nmData, List.length_map]

/-- **The listed matrices are well formed.** -/
theorem natReps_wf (hf : Pre f R) : ∀ r ∈ (nmAlg memb (f, gD)).2,
    r.length = (nmAlg memb (f, gD)).1.length ∧
    ∀ k < (nmAlg memb (f, gD)).1.length,
      WellFormedMat f.1.field.p 1 (ndK memb f gD k) (ndK memb f gD k) (r.getD k []) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  intro r hr
  have hr' : r ∈ (nmData memb (f, gD)).2.2.2.2.map (natRepsOf (nmData memb (f, gD))) := hr
  obtain ⟨rr, -, rfl⟩ := List.mem_map.1 hr'
  refine ⟨?_, fun k hk => ?_⟩
  · rw [length_natDims]
    simp only [natRepsOf, List.length_map]
  · have hk' : k < (natBlocks (nmData memb (f, gD))).length := length_natDims ▸ hk
    have e : (natRepsOf (nmData memb (f, gD)) rr).getD k [] =
        matOn f.1.field.p (f.1.d (blkK memb f gD k).1) (blkK memb f gD k).2
          (rr.getD (blkK memb f gD k).1 []) := by
      simp only [natRepsOf]
      rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map]
      simp only [blkK]
      rw [List.getD_eq_getElem _ _ hk']
      rfl
    rw [e]
    have : Fact f.1.field.p.Prime := ⟨by rw [field_p hf]; exact hf.prime⟩
    have hw := wf_matOn (p := f.1.field.p) (Nat.Prime.pos Fact.out)
      (f.1.d (blkK memb f gD k).1) (blkK memb f gD k).2 (rr.getD (blkK memb f gD k).1 [])
    rw [ndK_eq hk'] at hw
    exact hw

end GroupIso.W4Bridge
