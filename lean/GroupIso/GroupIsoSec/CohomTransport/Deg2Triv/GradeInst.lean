import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.Grades
import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.SubHom
import GroupIso.GroupIsoSec.CohomTransport.Grade.Alg
import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.Correct

/-!
# Degree two with trivial coefficients: a grade as a degree-3 instance

`group:degree-two`, `transport:fiber`. Both grades of the recursion of
`Deg2Triv/Loop.lean` are compared by one instance of `def:QTMT-deg3` built the same way. For an
instance `I` of degree two with trivial coefficients, a subspace `X` of cochains (the cochains
inflated from `R/M`, or those also in the kernel of `κ`), and a linear map `Λ` from cochains to a
tensor module `Z'` given by a matrix `A` on flattened cochains (`lamS`), the instance `gInst` has:

* the numerator `Λ(N ∩ X)` and the denominator `Λ(P ∩ X)`, from spanning lists of `N ∩ X` and
  `P ∩ X` computed by elimination;
* the translation of the generator `g` the image `Λ(z_g)` of a representative
  `z_g ∈ N ∩ X` of `ψ_g(x) - x` modulo `P` (`repIn`), the source `0` and the target `Λ(z_y)`,
  `z_y ≡ y - x`.

If `Λ` is equivariant on `N ∩ X` and the action on `Z'` is given by representations `ρ'` taking
the listed values, then (`gInst_validOver`, `gInst_spec`):

* when every `ψ_g(x) - y` lies in `(N ∩ X) + P` (every element of `Γ` lies in the transporter
  modulo the current level), the instance satisfies `def:QTMT-deg3` up to the listed data;
* for a subspace `U ⊇ P` detected by `Λ` on `N ∩ X` (`f ∈ U ↔ Λ f ∈ Λ(P ∩ X)`, the transporter
  identities `kap_grade`, `lam_grade`), its complete answers are complete answers for
  `{g ∈ Γ : ψ_g(x) - y ∈ U}`: `Λ(z_g) - Λ(z_y) = Λ(z_g - z_y)` with `z_g - z_y ≡ ψ_g(x) - y`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg6

open Turing.MultiTapeTM GroupIso.CayleyTable Matrix GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.GroupIsoSec.CohomAlg4

/-! ### Definitions -/

/-- The zero vector of length `n`. -/
def zeroV (n : ℕ) : FVec := (List.range n).map fun _ => [0]

/-- The row of the linear form `v ↦ v_i - v_j` on `F_p^N`. -/
def dRow (p N i j : ℕ) : FVec :=
  (List.range N).map fun c => [((if c == i then 1 else 0) + (if c == j then p - 1 else 0)) % p]

/-- The flattened difference `f - x` of a listed cochain and the source point of `I`. -/
def subX (I : CohomTransInst) (f : List FVec) : FVec :=
  subF I.base.p (gL I * gD I) (flatC (gD I) (gL I) f) (flatC (gD I) (gL I) I.x)

/-- The image under the matrix `A` of a representative of `w` in `span ZN` modulo `span PG`. -/
def trA (p D' N : ℕ) (A : FMat) (ZN PG : List FVec) (w : FVec) : FVec :=
  matVecR p D' N A (repIn p N ZN PG w)

/-- **The instance of a grade.** The numerator and denominator are the images under `A` of the
spanning lists `ZN`, `ZP` (of `N ∩ X` and `P ∩ X`); the translations and the target are images of
representatives in `span ZN` modulo `P`; the source is `0`. -/
def gInst (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (ZN ZP : List FVec)
    (D' : ℕ) (A : FMat) (dims' : List ℕ) (reps' : List (List FMat)) (shape' : TensorShape)
    (bud : ℕ) : QTMTInst where
  field := FieldPres.prime I.base.p
  m := I.base.m
  gens := I.base.Γgens
  dims := dims'
  reps := reps'
  shape := shape'
  P := ZP.map (matVecR I.base.p D' (gL I * gD I) A)
  N := ZN.map (matVecR I.base.p D' (gL I * gD I) A)
  c := (genData I).map fun e =>
    trA I.base.p D' (gL I * gD I) A ZN (gPG memb I) (subX I (psiC (parOf I) e I.x))
  x := zeroV D'
  y := trA I.base.p D' (gL I * gD I) A ZN (gPG memb I) (subX I I.y)
  budget := bud

/-! ### Lists -/

section Lists

variable {p : ℕ} [hp : Fact p.Prime]

theorem decVec_matVecR' {r r' c c' : ℕ} (hr : r' = r) (hc : c' = c) (A : FMat) (v : FVec) :
    decVec (decFp p) r (matVecR p r' c' A v) =
      decMat (decFp p) r c A *ᵥ decVec (decFp p) c v := by
  subst hr hc
  exact decVec_matVecR r' c' A v

theorem decVec_zeroV (n n' : ℕ) : decVec (decFp p) n (zeroV n') = 0 := by
  funext i
  simp only [decVec, Pi.zero_apply]
  rcases lt_or_ge i.1 n' with h | h
  · rw [zeroV, getD_map_range _ _ h]
    simp [decFp]
  · rw [List.getD_eq_default _ _ (by simpa [zeroV] using h)]
    simp [decFp]

theorem dotP_lt (n : ℕ) (r v : FVec) : dotP p n r v < p := by
  rw [dotP]
  have key : ∀ (l : List ℕ) (a : ℕ), a < p → l.foldl (dotStep p r v) a < p := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons x l ih => intro a _; exact ih _ (md_lt _)
  exact key _ 0 hp.out.pos

theorem wf_matVecR (r c : ℕ) (A : FMat) (v : FVec) : WellFormedVec p 1 r (matVecR p r c A v) := by
  refine ⟨by simp [matVecR], fun e he => ?_⟩
  simp only [matVecR, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact dotP_lt _ _ _⟩

theorem wf_zeroV (n : ℕ) : WellFormedVec p 1 n (zeroV n) := by
  refine ⟨by simp [zeroV], fun e he => ?_⟩
  simp only [zeroV, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact hp.out.pos⟩

/-- The row `dRow` evaluates `v_i - v_j`. -/
theorem rowVal_dRow {N i j : ℕ} (hi : i < N) (hj : j < N) (u : Fin N → ZMod p) :
    rowVal (dRow p N i j) u = u ⟨i, hi⟩ - u ⟨j, hj⟩ := by
  have e : ∀ c : Fin N, decFp p ((dRow p N i j).getD c []) =
      (if (c : ℕ) = i then 1 else 0) + (if (c : ℕ) = j then -1 else 0) := by
    intro c
    simp only [dRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c.2,
      Option.map_some, Option.getD_some, decFp, List.headD_cons, beq_iff_eq]
    rw [ZMod.natCast_mod]
    push_cast
    rw [cast_pred]
  simp only [rowVal, e, add_mul, ite_mul, one_mul, zero_mul, neg_one_mul,
    Finset.sum_add_distrib]
  have e1 := sum_ite_val u i hi
  have e2 := sum_ite_val (fun c => -u c) j hj
  simp only [eq_comm (a := i), eq_comm (a := j)] at e1 e2
  rw [e1]
  have e3 : ∑ c : Fin N, (if (c : ℕ) = j then -u c else 0) = -u ⟨j, hj⟩ := e2
  rw [e3, sub_eq_add_neg]

end Lists

/-! ### The map to the tensor module -/

/-- The linear map `Λ` of the matrix `A`, from cochains to `F_p^{Dn}`. -/
noncomputable def lamS (I : CohomTransInst) (hI : I.Valid) (hQ : IsGroupTable I.base.Q) (Dn : ℕ)
    (A : FMat) : I.Cochain hQ →ₗ[ZMod I.base.p] (Fin Dn → ZMod I.base.p) :=
  (decMat (decFp I.base.p) Dn (I.base.Q.length ^ I.j * I.D) A).mulVecLin ∘ₗ
    (cE hI hQ).symm.toLinearMap

theorem lamS_apply (I : CohomTransInst) (hI : I.Valid) (hQ : IsGroupTable I.base.Q) (Dn : ℕ)
    (A : FMat) (f : I.Cochain hQ) :
    lamS I hI hQ Dn A f =
      decMat (decFp I.base.p) Dn (I.base.Q.length ^ I.j * I.D) A *ᵥ (cE hI hQ).symm f := rfl

/-- The coordinate `k` of `Λ f` is the value of row `k` of `A` on the flattened cochain. -/
theorem lamS_apply_k (I : CohomTransInst) (hI : I.Valid) (hQ : IsGroupTable I.base.Q) (Dn : ℕ)
    (A : FMat) (f : I.Cochain hQ) (k : Fin Dn) :
    lamS I hI hQ Dn A f k = rowVal (A.getD k []) ((cE hI hQ).symm f) := rfl

/-- The flattened cochain at the position of `(q, a)`. -/
theorem cE_symm_apply (I : CohomTransInst) (hI : I.Valid) (hQ : IsGroupTable I.base.Q)
    (f : I.Cochain hQ) (q : Fin I.j → TableGroup I.base.Q) (a : Fin I.D)
    (h : cochainIndex I.base.Q.length q * I.D + a < I.base.Q.length ^ I.j * I.D) :
    (cE hI hQ).symm f ⟨cochainIndex I.base.Q.length q * I.D + a, h⟩ = f q a := by
  have := congrFun (congrFun ((cE hI hQ).apply_symm_apply f) q) a
  rw [← this]
  rfl

/-! ### The listed data of the instance -/

section Generic

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β)
  {ZN ZP : List FVec} {D' : ℕ} {A : FMat} {dims' : List ℕ} {reps' : List (List FMat)}
  {shape' : TensorShape} {bud : ℕ}

set_option quotPrecheck false in
local notation "J" => gInst memb I ZN ZP D' A dims' reps' shape' bud

theorem gInst_H : (J).H = I.base.Γ := rfl

include hI in
theorem gL_mul_gD : gL I * gD I = I.base.Q.length ^ I.j * I.D := by
  rw [gL_eq hI, gD_eq hI]

include hI in
/-- Decoding the images under `A`. -/
theorem decVec_matVecR_A (hD' : (J).D = D') (v : FVec) :
    decVec (decFp I.base.p) (J).D (matVecR I.base.p D' (gL I * gD I) A v) =
      lamS I hI hQ (J).D A
        (cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) v)) := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [decVec_matVecR' hD'.symm (gL_mul_gD hI), lamS_apply, LinearEquiv.symm_apply_apply]

include hI in
theorem spanVecs_map_A (hD' : (J).D = D') (L : List FVec) :
    spanVecs (decFp I.base.p) (J).D (L.map (matVecR I.base.p D' (gL I * gD I) A)) =
      ((spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) L).map
        (cE hI hQ).toLinearMap).map (lamS I hI hQ (J).D A) := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  rw [← Submodule.map_comp]
  exact spanVecs_map L _ _ fun v _ => decVec_matVecR_A hI hD' v

variable (X : Submodule (ZMod I.base.p) (I.Cochain hQ))

include hI in
theorem gInst_Psp (hD' : (J).D = D')
    (hZP : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) ZP).map
      (cE hI hQ).toLinearMap = I.Psp hQ ρ ⊓ X) :
    (J).Psp (decFp I.base.p) = (I.Psp hQ ρ ⊓ X).map (lamS I hI hQ (J).D A) := by
  rw [QTMTInst.Psp, ← hZP]
  exact spanVecs_map_A hI hD' ZP

include hI in
theorem gInst_Nsp (hD' : (J).D = D')
    (hZN : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) ZN).map
      (cE hI hQ).toLinearMap = I.Nsp hQ ρ ⊓ X) :
    (J).Nsp (decFp I.base.p) = (I.Nsp hQ ρ ⊓ X).map (lamS I hI hQ (J).D A) := by
  rw [QTMTInst.Nsp, ← hZN]
  exact spanVecs_map_A hI hD' ZN

include hI in
theorem cE_subX (f : List FVec) :
    cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) (subX I f)) =
      I.decCochain hQ f - I.decCochain hQ I.x := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  simp only [subX, subF, gD_eq hI, gL_eq hI]
  rw [decVec_vecAddP, decVec_vecNegP, ← sub_eq_add_neg, map_sub, cochEquiv_flatC,
    cochEquiv_flatC]
  rfl

/-- A representative: `w ∈ S + P` gives `z ∈ S` with `z - w ∈ P`. -/
theorem exists_rep {M : Type*} [AddCommGroup M] [Module (ZMod I.base.p) M]
    {S P : Submodule (ZMod I.base.p) M}
    {w : M} (hw : w ∈ S ⊔ P) : ∃ z ∈ S, z - w ∈ P := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw
  exact ⟨a, ha, by simpa using neg_mem hb⟩

include hmemb hI hA in
/-- **The listed representatives.** If `w` decodes to an element of `(N ∩ X) + P`, the listed
image `trA … w` is `Λ z` for some `z ∈ N ∩ X` congruent to it modulo `P`. -/
theorem decVec_trA (hD' : (J).D = D')
    (hZN : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) ZN).map
      (cE hI hQ).toLinearMap = I.Nsp hQ ρ ⊓ X) {w : FVec}
    (hw : cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) w) ∈
      (I.Nsp hQ ρ ⊓ X) ⊔ I.Psp hQ ρ) :
    ∃ z ∈ I.Nsp hQ ρ ⊓ X,
      decVec (decFp I.base.p) (J).D (trA I.base.p D' (gL I * gD I) A ZN (gPG memb I) w) =
        lamS I hI hQ (J).D A z ∧
      z - cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) w) ∈ I.Psp hQ ρ := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  set N := I.base.Q.length ^ I.j * I.D
  have hPG := span_gPG hmemb hI hA
  have hw' : decVec (decFp I.base.p) N w ∈
      spanVecs (decFp I.base.p) N ZN ⊔ spanVecs (decFp I.base.p) N (gPG memb I) := by
    rw [← hZN, ← hPG, ← Submodule.map_sup] at hw
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply] at hw
    exact hw
  obtain ⟨h1, h2⟩ := repIn_spec N ZN (gPG memb I) w hw'
  refine ⟨cE hI hQ (decVec (decFp I.base.p) N (repIn I.base.p N ZN (gPG memb I) w)), ?_, ?_, ?_⟩
  · rw [← hZN]
    exact Submodule.mem_map_of_mem h1
  · rw [trA, decVec_matVecR_A hI hD', gL_mul_gD hI]
  · have h3 : cE hI hQ (decVec (decFp I.base.p) N w -
        decVec (decFp I.base.p) N (repIn I.base.p N ZN (gPG memb I) w)) ∈ I.Psp hQ ρ := by
      rw [← hPG]
      exact Submodule.mem_map_of_mem h2
    rw [map_sub] at h3
    have := neg_mem h3
    rwa [neg_sub] at this

/-! ### Correctness -/

variable {ch : I.base.Γ → I.Cochain hQ}

/-- The hypothesis that every element of `Γ` lies in the transporter modulo the current level:
`ψ_g(x) - y ∈ (N ∩ X) + P`. -/
def FullX (I : CohomTransInst) (hQ : IsGroupTable I.base.Q)
    (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)))
    (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))
    (β : I.base.Γ →* TableAut hQ) (ch : I.base.Γ → I.Cochain hQ)
    (X : Submodule (ZMod I.base.p) (I.Cochain hQ)) : Prop :=
  ∀ g : I.base.Γ, I.act hQ α β g (I.decCochain hQ I.x) + ch g - I.decCochain hQ I.y ∈
    (I.Nsp hQ ρ ⊓ X) ⊔ I.Psp hQ ρ

include hI in
theorem y_sub_x_mem (hch : I.CocycleOK hQ ρ α β ch) (hfull : FullX I hQ ρ α β ch X) :
    I.decCochain hQ I.y - I.decCochain hQ I.x ∈ (I.Nsp hQ ρ ⊓ X) ⊔ I.Psp hQ ρ := by
  have h := hfull 1
  rw [act_one hI] at h
  have h1 : ch 1 ∈ (I.Nsp hQ ρ ⊓ X) ⊔ I.Psp hQ ρ := Submodule.mem_sup_right (ch_one_mem hI hch)
  have := neg_mem (sub_mem h h1)
  convert this using 1
  abel

include hI in
theorem psi_sub_x_mem (hch : I.CocycleOK hQ ρ α β ch) (hfull : FullX I hQ ρ α β ch X)
    (g : I.base.Γ) :
    I.act hQ α β g (I.decCochain hQ I.x) + ch g - I.decCochain hQ I.x ∈
      (I.Nsp hQ ρ ⊓ X) ⊔ I.Psp hQ ρ := by
  have := add_mem (hfull g) (y_sub_x_mem hI X hch hfull)
  convert this using 1
  abel

/-- A generic form of `L_congr`: two families of representations with the listed values give the
same action on the tensor module. -/
theorem L_congr' (Jq : QTMTInst) (hfac : ∀ c ∈ Jq.shape, ∀ f ∈ c, f.idx < Jq.dims.length)
    {K : Type*} [CommRing K] {dec : FElt → K}
    {ρ1 ρ2 : (i : ℕ) → Jq.H →* Matrix (Fin (Jq.d i)) (Fin (Jq.d i)) K}
    (h1 : Jq.RepOK dec ρ1) (h2 : Jq.RepOK dec ρ2) (h : Jq.H) : Jq.L ρ1 h = Jq.L ρ2 h :=
  shapeMat_congr _ _ _ _ _ fun c hc f hf => by
    rw [H1Triv.homOnGens_unique (h1 f.idx (hfac c hc f hf)) (h2 f.idx (hfac c hc f hf))]

variable (ρ' : (i : ℕ) → (gInst memb I ZN ZP D' A dims' reps' shape' bud).H →*
  Matrix (Fin ((gInst memb I ZN ZP D' A dims' reps' shape' bud).d i))
    (Fin ((gInst memb I ZN ZP D' A dims' reps' shape' bud).d i)) (ZMod I.base.p))

/-- `Λ` is equivariant on `N ∩ X`. -/
def EquivX : Prop :=
  ∀ g : I.base.Γ, ∀ f ∈ I.Nsp hQ ρ ⊓ X,
    lamS I hI hQ (J).D A (I.act hQ α β g f) = (J).L ρ' g *ᵥ lamS I hI hQ (J).D A f

include hmemb hI hA in
/-- **The translations of the instance.** For every lift `ĉ` of the translations of `I`, the
images `Λ(z_g)` of representatives `z_g ≡ ψ_g(x) - x` form a lift of the translations of the
instance, and the transporter of the instance is `{g : ψ_g(x) - y ∈ U}` for every `U ⊇ P`
detected by `Λ` on `N ∩ X`. -/
theorem gInst_main (hD' : (J).D = D')
    (hZN : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) ZN).map
      (cE hI hQ).toLinearMap = I.Nsp hQ ρ ⊓ X)
    (hZP : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) ZP).map
      (cE hI hQ).toLinearMap = I.Psp hQ ρ ⊓ X)
    (hXact : ∀ g : I.base.Γ, ∀ f ∈ X, I.act hQ α β g f ∈ X)
    (hequiv : EquivX hI X ρ' (ρ := ρ) (α := α) (β := β))
    (hch : I.CocycleOK hQ ρ α β ch) (hfull : FullX I hQ ρ α β ch X) :
    ∃ ch' : (J).H → Fin (J).D → ZMod I.base.p, (J).CocycleOK (decFp I.base.p) ρ' ch' ∧
      ∀ U : Submodule (ZMod I.base.p) (I.Cochain hQ), I.Psp hQ ρ ≤ U →
        (∀ f ∈ I.Nsp hQ ρ ⊓ X, f ∈ U ↔
          lamS I hI hQ (J).D A f ∈ (I.Psp hQ ρ ⊓ X).map (lamS I hI hQ (J).D A)) →
        (J).Trans (decFp I.base.p) ρ' ch' = {σ | ∃ g : I.base.Γ, g.1 = σ ∧
          I.act hQ α β g (I.decCochain hQ I.x) + ch g - I.decCochain hQ I.y ∈ U} := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  set Λ := lamS I hI hQ (J).D A
  set Xc := I.decCochain hQ I.x
  set Yc := I.decCochain hQ I.y
  have hsub := hI.subquotient ρ α β hA
  have hPsp := gInst_Psp hI X hD' hZP (memb := memb) (ZN := ZN) (dims' := dims')
    (reps' := reps') (shape' := shape') (bud := bud)
  have hNsp := gInst_Nsp hI X hD' hZN (memb := memb) (ZP := ZP) (dims' := dims')
    (reps' := reps') (shape' := shape') (bud := bud)
  -- representatives of the translations
  choose z hzX hzP using fun g => exists_rep (psi_sub_x_mem hI X hch hfull g)
  refine ⟨fun g => Λ (z g), ⟨fun (g : I.base.Γ) => ?_, fun (g h : I.base.Γ) => ?_, ?_⟩,
    fun U hPU hgrade => ?_⟩
  · rw [hNsp]
    exact Submodule.mem_map_of_mem (hzX g)
  · -- the cocycle identity
    show Λ (z (g * h)) - (Λ (z g) + (J).L ρ' g *ᵥ Λ (z h)) ∈ _
    rw [← hequiv g _ (hzX h), ← map_add, ← map_sub, hPsp]
    refine Submodule.mem_map_of_mem ⟨?_, ?_⟩
    · have h1 := hzP (g * h)
      have h2 := hzP g
      have h3 := act_mem_Psp hI hA g (hzP h)
      have h4 := hch.2.1 g h
      have e : z (g * h) - (z g + I.act hQ α β g (z h)) =
          (z (g * h) - (I.act hQ α β (g * h) Xc + ch (g * h) - Xc)) -
            (z g - (I.act hQ α β g Xc + ch g - Xc)) -
            I.act hQ α β g (z h - (I.act hQ α β h Xc + ch h - Xc)) +
            (ch (g * h) - (ch g + I.act hQ α β g (ch h))) := by
        simp only [act_sub, act_add, act_mul hI]
        abel
      rw [e]
      exact add_mem (sub_mem (sub_mem h1 h2) h3) h4
    · exact sub_mem (hzX (g * h)).2 (add_mem (hzX g).2 (hXact g _ (hzX h).2))
  · -- the listed translations
    intro r hr σ hσ
    obtain ⟨gs, hgs, hrel⟩ := genData_rel hI hA hch
    have hr' : r < (genData I).length := by simp [genData]; exact hr
    have hrel' := forall₂_getElem hrel r hr'
    have hgsr : gs[r]'(hrel.length_eq ▸ hr') =
        ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩ := by
      refine Subtype.ext ?_
      have := congrArg (fun l => l[r]?) hgs
      have hr2 : r < I.base.Γgens.length := hr
      simp only [List.getElem?_map] at this
      rw [List.getElem?_eq_getElem (hrel.length_eq ▸ hr'), List.getElem?_eq_getElem hr2] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [this]
      exact decPerm_eq hσ
    rw [hgsr] at hrel'
    set g : I.base.Γ := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩
    have hc : (J).c.getD r [] = trA I.base.p D' (gL I * gD I) A ZN (gPG memb I)
        (subX I (psiC (parOf I) (genData I)[r] I.x)) := by
      show ((genData I).map _).getD r [] = _
      rw [List.getD_eq_getElem _ _ (by simpa using hr'), List.getElem_map]
    have hpsi := decCochain_psiC hI hrel' I.x
    have hw : cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D)
        (subX I (psiC (parOf I) (genData I)[r] I.x))) ∈ (I.Nsp hQ ρ ⊓ X) ⊔ I.Psp hQ ρ := by
      rw [cE_subX hI]
      have e : I.decCochain hQ (psiC (parOf I) (genData I)[r] I.x) - Xc =
          (I.decCochain hQ (psiC (parOf I) (genData I)[r] I.x) - (I.act hQ α β g Xc + ch g)) +
            (I.act hQ α β g Xc + ch g - Xc) := by abel
      rw [e]
      exact add_mem (Submodule.mem_sup_right hpsi) (psi_sub_x_mem hI X hch hfull g)
    obtain ⟨w, hwX, hwdec, hwP⟩ := decVec_trA hmemb hI hA X hD' hZN hw (D' := D')
      (A := A) (ZP := ZP) (dims' := dims') (reps' := reps') (shape' := shape') (bud := bud)
    show Λ (z g) - decVec (decFp I.base.p) (J).D ((J).c.getD r []) ∈ _
    rw [hc, hwdec, ← map_sub, hPsp]
    refine Submodule.mem_map_of_mem ⟨?_, sub_mem (hzX g).2 hwX.2⟩
    rw [cE_subX hI] at hwP
    have e : z g - w = (z g - (I.act hQ α β g Xc + ch g - Xc)) -
        (w - (I.decCochain hQ (psiC (parOf I) (genData I)[r] I.x) - Xc)) -
        (I.decCochain hQ (psiC (parOf I) (genData I)[r] I.x) - (I.act hQ α β g Xc + ch g)) := by
      abel
    rw [e]
    exact sub_mem (sub_mem (hzP g) hwP) hpsi
  · -- the transporter
    have hy : cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) (subX I I.y)) ∈
        (I.Nsp hQ ρ ⊓ X) ⊔ I.Psp hQ ρ := by
      rw [cE_subX hI]
      exact y_sub_x_mem hI X hch hfull
    obtain ⟨zy, hzyX, hzydec, hzyP⟩ := decVec_trA hmemb hI hA X hD' hZN hy (D' := D')
      (A := A) (ZP := ZP) (dims' := dims') (reps' := reps') (shape' := shape') (bud := bud)
    rw [cE_subX hI] at hzyP
    ext σ
    simp only [QTMTInst.Trans, Set.mem_ofPred_eq]
    refine exists_congr fun g => and_congr_right fun _ => ?_
    have hx0 : decVec (decFp I.base.p) (J).D (J).x = 0 := decVec_zeroV _ D'
    have hy0 : decVec (decFp I.base.p) (J).D (J).y = Λ zy := hzydec
    rw [hx0, hy0, Matrix.mulVec_zero, zero_add, ← map_sub, hPsp]
    have hmem : z g - zy ∈ I.Nsp hQ ρ ⊓ X := sub_mem (hzX g) hzyX
    rw [← hgrade _ hmem]
    have e : I.act hQ α β g Xc + ch g - Yc = (z g - zy) - (z g - (I.act hQ α β g Xc + ch g - Xc)) +
        (zy - (Yc - Xc)) := by abel
    rw [e]
    constructor
    · intro h
      exact add_mem (sub_mem h (hPU (hzP g))) (hPU hzyP)
    · intro h
      have := add_mem (sub_mem h (hPU hzyP)) (hPU (hzP g))
      convert this using 1
      abel

include hmemb hI hA in
/-- **Validity of the instance** (`def:QTMT-deg3` without the field condition), from the listed
data and one choice of action data and lift of the translations of `I`. -/
theorem gInst_validOver (hD' : (J).D = D')
    (hfac : ∀ c ∈ shape', ∀ f ∈ c, f.idx < dims'.length) (hdeg : shape'.degree ≤ 3)
    (hrl : reps'.length = I.base.Γgens.length)
    (hrwf : ∀ r ∈ reps', r.length = dims'.length ∧ ∀ i < dims'.length,
      WellFormedMat I.base.p 1 (dims'.getD i 0) (dims'.getD i 0) (r.getD i []))
    (hbud : I.base.p ^ dims'.sum ≤ bud)
    (hZN : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) ZN).map
      (cE hI hQ).toLinearMap = I.Nsp hQ ρ ⊓ X)
    (hZP : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) ZP).map
      (cE hI hQ).toLinearMap = I.Psp hQ ρ ⊓ X)
    (hXact : ∀ g : I.base.Γ, ∀ f ∈ X, I.act hQ α β g f ∈ X)
    (hρ' : (J).RepOK (decFp I.base.p) ρ')
    (hequiv : EquivX hI X ρ' (ρ := ρ) (α := α) (β := β))
    (hch : I.CocycleOK hQ ρ α β ch) (hfull : FullX I hQ ρ α β ch X) :
    (J).ValidOver (decFp I.base.p) 3 := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  set Λ := lamS I hI hQ (J).D A
  have hsub := hI.subquotient ρ α β hA
  have hPsp := gInst_Psp hI X hD' hZP (memb := memb) (ZN := ZN) (dims' := dims')
    (reps' := reps') (shape' := shape') (bud := bud)
  have hNsp := gInst_Nsp hI X hD' hZN (memb := memb) (ZP := ZP) (dims' := dims')
    (reps' := reps') (shape' := shape') (bud := bud)
  obtain ⟨ch', hch', -⟩ := gInst_main hmemb hI hA X ρ' hD' hZN hZP hXact hequiv hch hfull
  have hLc : ∀ ρ'' : (i : ℕ) → (J).H →* Matrix (Fin ((J).d i)) (Fin ((J).d i)) (ZMod I.base.p),
      (J).RepOK (decFp I.base.p) ρ'' → ∀ h, (J).L ρ'' h = (J).L ρ' h :=
    fun ρ'' h'' h => L_congr' (J) hfac h'' hρ' h
  have hinv : ∀ (S : Submodule (ZMod I.base.p) (I.Cochain hQ)), S ≤ I.Nsp hQ ρ →
      (∀ g : I.base.Γ, ∀ f ∈ S, I.act hQ α β g f ∈ S) → ∀ h : I.base.Γ,
      ((S ⊓ X).map Λ).map (Matrix.toLin' ((J).L ρ' h)) ≤ (S ⊓ X).map Λ := by
    rintro S hSN hS h _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    rw [Matrix.toLin'_apply, ← hequiv h f ⟨hSN hf.1, hf.2⟩]
    exact Submodule.mem_map_of_mem ⟨hS h f hf.1, hXact h f hf.2⟩
  have hwf : ∀ v : FVec, WellFormedVec I.base.p 1 D' (matVecR I.base.p D' (gL I * gD I) A v) :=
    fun v => wf_matVecR _ _ _ _
  have hy : cE hI hQ (decVec (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) (subX I I.y)) ∈
      (I.Nsp hQ ρ ⊓ X) ⊔ I.Psp hQ ρ := by
    rw [cE_subX hI]
    exact y_sub_x_mem hI X hch hfull
  obtain ⟨zy, hzyX, hzydec, -⟩ := decVec_trA hmemb hI hA X hD' hZN hy (D' := D')
    (A := A) (ZP := ZP) (dims' := dims') (reps' := reps') (shape' := shape') (bud := bud)
  exact
    { perms := hI.base.perms
      reps_len := hrl
      reps_wf := hrwf
      rep := ⟨ρ', hρ'⟩
      factors := hfac
      degree := hdeg
      vecs_wf := by
        intro v hv
        show WellFormedVec I.base.p 1 (J).D v
        rw [hD']
        simp only [gInst, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with (((⟨w, -, rfl⟩ | ⟨w, -, rfl⟩) | ⟨e, -, rfl⟩) | rfl | rfl)
        · exact hwf w
        · exact hwf w
        · exact hwf _
        · exact wf_zeroV D'
        · exact hwf _
      P_le_N := by
        show (J).Psp (decFp I.base.p) ≤ (J).Nsp (decFp I.base.p)
        rw [hPsp, hNsp]
        exact Submodule.map_mono (inf_le_inf_right X hsub.2.1)
      invariant := fun ρ'' h'' h => by
        rw [hLc ρ'' h'' h]
        refine ⟨?_, ?_⟩
        · show ((J).Nsp (decFp I.base.p)).map _ ≤ (J).Nsp (decFp I.base.p)
          rw [hNsp]
          exact hinv _ le_rfl hsub.2.2.1 h
        · show ((J).Psp (decFp I.base.p)).map _ ≤ (J).Psp (decFp I.base.p)
          rw [hPsp]
          exact hinv _ hsub.2.1 hsub.2.2.2.1 h
      cocycle := fun ρ'' h'' => ⟨ch', hch'.1, fun g h => by rw [hLc ρ'' h'' g]; exact hch'.2.1 g h,
        hch'.2.2⟩
      x_mem := by
        show decVec (decFp I.base.p) (J).D (zeroV D') ∈ (J).Nsp (decFp I.base.p)
        rw [decVec_zeroV]
        exact zero_mem _
      y_mem := by
        show decVec (decFp I.base.p) (J).D (trA I.base.p D' (gL I * gD I) A ZN (gPG memb I)
          (subX I I.y)) ∈ (J).Nsp (decFp I.base.p)
        rw [hzydec, hNsp]
        exact Submodule.mem_map_of_mem hzyX
      budget := by
        show I.base.p ^ (1 * dims'.sum) ≤ bud
        rw [one_mul]
        exact hbud }

include hmemb hI hA in
/-- **The answers of the instance.** A complete answer for the instance is a complete answer for
`{g ∈ Γ : ψ_g(x) - y ∈ U}`, for a subspace `U ⊇ P` detected by `Λ` on `N ∩ X`. -/
theorem gInst_spec (hD' : (J).D = D')
    (hZN : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) ZN).map
      (cE hI hQ).toLinearMap = I.Nsp hQ ρ ⊓ X)
    (hZP : (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) ZP).map
      (cE hI hQ).toLinearMap = I.Psp hQ ρ ⊓ X)
    (hXact : ∀ g : I.base.Γ, ∀ f ∈ X, I.act hQ α β g f ∈ X)
    (hρ' : (J).RepOK (decFp I.base.p) ρ')
    (hequiv : EquivX hI X ρ' (ρ := ρ) (α := α) (β := β))
    (hch : I.CocycleOK hQ ρ α β ch) (hfull : FullX I hQ ρ α β ch X)
    (U : Submodule (ZMod I.base.p) (I.Cochain hQ)) (hPU : I.Psp hQ ρ ≤ U)
    (hgrade : ∀ f ∈ I.Nsp hQ ρ ⊓ X, f ∈ U ↔
      lamS I hI hQ (J).D A f ∈ (I.Psp hQ ρ ⊓ X).map (lamS I hI hQ (J).D A))
    {out : TransOut} (hout : (J).SpecFp out) :
    TransOutSpec I.base.Γ {σ | ∃ g : I.base.Γ, g.1 = σ ∧
      I.act hQ α β g (I.decCochain hQ I.x) + ch g - I.decCochain hQ I.y ∈ U} out := by
  obtain ⟨ch', hch', htr⟩ := gInst_main hmemb hI hA X ρ' hD' hZN hZP hXact hequiv hch hfull
  have : TransOutSpec (J).H ((J).Trans (decFp I.base.p) ρ' ch') out := hout ρ' hρ' ch' hch'
  rw [htr U hPU hgrade] at this
  exact this

end Generic

end GroupIso.GroupIsoSec.CohomAlg6
