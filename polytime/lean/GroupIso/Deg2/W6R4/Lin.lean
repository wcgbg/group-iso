import GroupIso.Deg2.W6R4.Kernel

/-!
# Step L2: the linear part of the specification of the recognition

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`), `sec:deg2-classical`
(`def:explicit-classical-central-product`, `prop:deg2-classical`). In the setting of
`Deg2/W6R4/Setup.lean`: the cover `∏ G_j` of the recognized central product acts on the active
factors through an injective homomorphism `π` with the image of `H` (`exists_lift`, through `Ψ`),
and on the argument spaces of the labels through `λ_a` in the listed coordinates; the listed
generator matrices are the images of the factor generators, and `E_i π(x) E_i⁻¹` is block-diagonal
with the blocks `λ_a(x)` (`lin_main`, the field `lin` of `W5R4.RecSpec`). Not a numbered
environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.W3R4 GroupIso.Deg2.R2bIndex GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg
  GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.W4Bridge GroupIso.W5R4 Matrix

/-! ### Generic facts -/

theorem getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) {a : ℕ} (d : β) (d' : α)
    (ha : a < l.length) : (l.map f).getD a d = f (l.getD a d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getD_eq_getElem _ _ ha]

theorem mv_decMat_congr {K : Type*} [Zero K] (dec : FElt → K) {n n' : ℕ} (h : n = n') (A : FMat)
    (u v : ℕ) : mv (decMat dec n n A) u v = mv (decMat dec n' n' A) u v := by
  subst h; rfl

theorem blockDiag_congr {K : Type*} [Zero K] {sz : List ℕ} {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    {B B' : ℕ → ℕ → ℕ → K} (hA : BlockDiagMV sz A B)
    (h : ∀ t < sz.length, ∀ u < sz.getD t 0, ∀ v < sz.getD t 0, B t u v = B' t u v) :
    BlockDiagMV sz A B' := by
  intro t ht t' ht' u hu v hv
  rw [hA t ht t' ht' u hu v hv]
  by_cases htt : t = t'
  · subst htt; rw [ite_eq_left rfl, ite_eq_left rfl, h t ht u hu v hv]
  · rw [ite_eq_right htt, ite_eq_right htt]

/-- **The action on an argument space through the cover**, in listed coordinates. -/
theorem lam_exists {G H : Type*} [Group G] [Group H] (Ψ : H →* G) (hs : Function.Surjective Ψ)
    (F : ClassicalFactor) {P : ℕ} [Fact P.Prime]
    (χ : G →* Matrix (Fin F.n) (Fin F.n) F.K) (E : FMat) {m n : ℕ} (hnm : n = m)
    (N : H →* Matrix (Fin m) (Fin m) (ZMod P))
    (hbij : Function.Bijective (F.coordMap E : (Fin m → ZMod P) → Fin F.n → F.K))
    (hC : ∀ h v, F.coordMap E (N h *ᵥ v) = χ (Ψ h) *ᵥ F.coordMap E v) :
    Function.Bijective (F.coordMap E : (Fin n → ZMod P) → Fin F.n → F.K) ∧
      ∃ L : G →* Matrix (Fin n) (Fin n) (ZMod P),
        (∀ x v, F.coordMap E (L x *ᵥ v) = χ x *ᵥ F.coordMap E v) ∧
        ∀ h u v, mv (L (Ψ h)) u v = mv (N h) u v := by
  subst hnm
  refine ⟨hbij, ?_⟩
  have hk : Ψ.ker ≤ N.ker := by
    intro h hh
    rw [MonoidHom.mem_ker] at hh ⊢
    refine Matrix.ext_of_mulVec_single fun j => hbij.1 ?_
    rw [hC, hh, map_one, Matrix.one_mulVec, Matrix.one_mulVec]
  obtain ⟨L, hL⟩ := exists_lift Ψ hs N hk
  refine ⟨L, fun x v => ?_, fun h u v => by rw [hL]⟩
  obtain ⟨h, rfl⟩ := hs x
  rw [hL, hC]

theorem rcg_eq (ordA : PermGrp → ℕ) (memb : PermGrp × List ℕ → Option SLP) (φ : CallSt) :
    rcg ordA memb φ = recOf ordA (xOf memb φ) := rfl

section Fields

variable (ordA : PermGrp → ℕ) (memb : PermGrp × List ℕ → Option SLP) (φ : CallSt)

theorem rcg_Xs : (rcg ordA memb φ).Xs = (gensIdx ordA (xOf memb φ)).map (xsMat ordA (xOf memb φ)) := rfl
theorem rcg_Rg : (rcg ordA memb φ).Rg = (gensIdx ordA (xOf memb φ)).map fun jg =>
    (labBlks ordA (xOf memb φ)).map (rgMat ordA (xOf memb φ) jg) := rfl
theorem rcg_E : (rcg ordA memb φ).E =
    (List.range (xOf memb φ).2.1.length).map (EOf ordA (xOf memb φ)) := rfl
theorem rcg_Einv : (rcg ordA memb φ).Einv =
    (List.range (xOf memb φ).2.1.length).map (EinvOf ordA (xOf memb φ)) := rfl
theorem rcg_bl : (rcg ordA memb φ).bl = (List.range (xOf memb φ).2.1.length).map fun i =>
    (modBlks (xOf memb φ) i).map (labIdx ordA (xOf memb φ)) := rfl
theorem rcg_labs : (rcg ordA memb φ).labs = (labBlks ordA (xOf memb φ)).map (labB ordA (xOf memb φ)) :=
  rfl
theorem rcg_ldims : (rcg ordA memb φ).ldims = (labBlks ordA (xOf memb φ)).map (ndk (xOf memb φ)) := rfl
theorem rcg_lcoords : (rcg ordA memb φ).lcoords =
    (labBlks ordA (xOf memb φ)).map (lcoordOf ordA (xOf memb φ)) := rfl

end Fields

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)

omit s in
theorem facOf_gens_len (j : ℕ) : (facOf ordA (xOf memb φ) j).gens.length = ngen (xOf memb φ) := by
  unfold facOf cfMk ncOf
  rw [natCoords_eq]
  simp [gmk, ngen]

omit s in
theorem genOffset_eq (j : (cpR memb ordA φ).ι) :
    (cpR memb ordA φ).genOffset j = j.val * ngen (xOf memb φ) := by
  have hj : j.val ≤ nfac ordA (xOf memb φ) := by
    have h1 : j.val < (cpR memb ordA φ).factors.length := j.2
    have h2 := cpR_len (memb := memb) (ordA := ordA) (φ := φ)
    omega
  change (((cpOf ordA (xOf memb φ)).factors.take j.val).map fun F => F.gens.length).sum = _
  simp only [cpOf, ← List.map_take, List.map_map, List.take_range, Nat.min_eq_left hj]
  rw [show ((fun F : ClassicalFactor => F.gens.length) ∘ facOf ordA (xOf memb φ)) =
    fun _ => ngen (xOf memb φ) from funext fun j => facOf_gens_len j]
  simp

include s

/-- The action on an argument space is determined by the representation of its factor. -/
theorem N_det (ψ : (j : (cpR memb ordA φ).ι) →
      φ.1.H →* GL (Fin ((cpR memb ordA φ).factors[j]).n) ((cpR memb ordA φ).factors[j]).K)
    (hψ : ∀ j, s.PsiOK ((cpR memb ordA φ).factors[j]) (repJ ordA (xOf memb φ) j.val) (ψ j))
    {k : ℕ} (hk : k < nbk (xOf memb φ)) (hlk : lbk ordA (xOf memb φ) k = k) (j : (cpR memb ordA φ).ι)
    (hj : jOf ordA (xOf memb φ) k = j.val) {h h' : φ.1.H} (hh : ψ j h = ψ j h') :
    s.N k h = s.N k h' := by
  have := s.prime
  obtain ⟨hFv, hFs, hFp, -, -⟩ := s.cpR_fac j
  have hF : facOf ordA (xOf memb φ) (jOf ordA (xOf memb φ) k) = (cpR memb ordA φ).factors[j] := by
    rw [hj]; exact cpR_get j
  have hψ' : s.PsiOK ((cpR memb ordA φ).factors[j])
      (repJ ordA (xOf memb φ) (jOf ordA (xOf memb φ) k)) (ψ j) := by
    rw [hj]; exact hψ j
  exact s.N_eq_of_psi (s.bd (by omega)) hk hlk _ hF hFv hFs hFp (ψ j) hψ' hh

end Setup

end GroupIso.W6R4
