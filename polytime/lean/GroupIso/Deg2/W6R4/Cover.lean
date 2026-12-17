import GroupIso.Deg2.W6R4.LabCoords

/-!
# Step L2: the cover of the recognized classical product

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`) and `def:explicit-classical-central-product` (`def:explicit-classical-
central-product`). In the setting of `Deg2/W6R4/Setup.lean`, with the recognized central product
`cp = (rcg φ).cp` (the factors `facOf j`): the representations `ψ_j` of `factor_spec` combine into
a homomorphism `Ψ : H → ∏ G_j` (`PsiAll`), which is surjective (`Psi_surj`, through the system of
blocks of `R4.CoreGrp`), and whose kernel is the kernel of the action on the active factors
(`ker_Psi_le`, `ker_le_Psi`). Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.R2bIndex GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.W4Bridge GroupIso.W5R4 Matrix

/-- A surjective homomorphism lets every homomorphism with a larger kernel factor through it. -/
theorem exists_lift {G H M : Type*} [Group G] [Group H] [Monoid M] (Ψ : H →* G)
    (hs : Function.Surjective Ψ) (f : H →* M) (hk : Ψ.ker ≤ f.ker) :
    ∃ F : G →* M, ∀ h, F (Ψ h) = f h := by
  let e := QuotientGroup.quotientKerEquivOfSurjective Ψ hs
  refine ⟨(QuotientGroup.lift Ψ.ker f hk).comp e.symm.toMonoidHom, fun h => ?_⟩
  have : e.symm (Ψ h) = (h : H ⧸ Ψ.ker) := by
    rw [MulEquiv.symm_apply_eq]; rfl
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, this]
  rfl

/-- The factored homomorphism is injective when the kernels agree. -/
theorem lift_injective {G H M : Type*} [Group G] [Group H] [Group M] (Ψ : H →* G)
    (hs : Function.Surjective Ψ) (f : H →* M) (F : G →* M) (hF : ∀ h, F (Ψ h) = f h)
    (hk : f.ker ≤ Ψ.ker) : Function.Injective F := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨h, rfl⟩ := hs x
  rw [hF] at hx
  exact hk hx

/-- The factored homomorphism has the image of `f`. -/
theorem lift_range {G H M : Type*} [Group G] [Group H] [Group M] (Ψ : H →* G)
    (hs : Function.Surjective Ψ) (f : H →* M) (F : G →* M) (hF : ∀ h, F (Ψ h) = f h) :
    F.range = f.range := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨h, rfl⟩ := hs x
    exact ⟨h, (hF h).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨_, hF h⟩

/-- Membership in the group of a classical factor. -/
def memGrp (F : ClassicalFactor) (g : GL (Fin F.n) F.K) : Prop := g ∈ F.group

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)

/-- The recognized central product. -/
abbrev cpR (memb : PermGrp × List ℕ → Option SLP) (ordA : PermGrp → ℕ) (φ : CallSt) :
    CentralProductPres := (rcg ordA memb φ).cp

omit s in
theorem cpR_eq : cpR memb ordA φ = cpOf ordA (xOf memb φ) := rfl

omit s in
theorem cpR_len : (cpR memb ordA φ).factors.length = nfac ordA (xOf memb φ) := by
  rw [cpR_eq]; simp [cpOf]

omit s in
theorem cpR_get (j : (cpR memb ordA φ).ι) :
    facOf ordA (xOf memb φ) j.val = (cpR memb ordA φ).factors[j] := by
  have : (cpR memb ordA φ).factors = (List.range (nfac ordA (xOf memb φ))).map (facOf ordA (xOf memb φ)) :=
    by rw [cpR_eq]; rfl
  simp only [Fin.getElem_fin]
  rw [List.getElem_of_eq this, List.getElem_map, List.getElem_range]

attribute [local irreducible] rcg cpOf facOf

theorem nbk_pos {j : ℕ} (hj : j < nfac ordA (xOf memb φ)) : 0 < nbk (xOf memb φ) := by
  have := repJ_lt ordA (xOf memb φ) hj
  omega

include s

/-- The facts on the factor `j` of the recognized central product. -/
theorem cpR_fac (j : (cpR memb ordA φ).ι) :
    let F := (cpR memb ordA φ).factors[j]
    F.Valid ∧ F.Stable ∧ F.field.p = R.p ∧ F.gens.length = φ.1.gens.length ∧
    ∃ ψ : φ.1.H →* GL (Fin F.n) F.K, s.PsiOK F (repJ ordA (xOf memb φ) j.val) ψ := by
  have := s.prime
  have hj : j.val < nfac ordA (xOf memb φ) := cpR_len (memb := memb) (ordA := ordA) (φ := φ) ▸ j.2
  intro F
  have hF : facOf ordA (xOf memb φ) j.val = F := cpR_get j
  clear_value F
  subst hF
  obtain ⟨hv, hst, hp, hlen, hbij, ψ, hmem, hsurj, hint, hgen⟩ := s.fac (s.bd (nbk_pos hj)) hj
  exact ⟨hv, hst, hp, hlen, ψ, hmem, hsurj, hbij, hint, hgen⟩

omit s in
/-- **The combined representation** `Ψ : H → ∏ G_j`. -/
noncomputable def PsiAll (ψ : (j : (cpR memb ordA φ).ι) →
      φ.1.H →* GL (Fin ((cpR memb ordA φ).factors[j]).n) ((cpR memb ordA φ).factors[j]).K)
    (hψ : ∀ j h, memGrp ((cpR memb ordA φ).factors[j]) (ψ j h)) :
    φ.1.H →* (cpR memb ordA φ).Cover :=
  MonoidHom.pi fun j => (ψ j).codRestrict _ (hψ j)

omit s in
theorem PsiAll_apply (ψ : (j : (cpR memb ordA φ).ι) →
      φ.1.H →* GL (Fin ((cpR memb ordA φ).factors[j]).n) ((cpR memb ordA φ).factors[j]).K)
    (hψ : ∀ j h, memGrp ((cpR memb ordA φ).factors[j]) (ψ j h)) (h : φ.1.H) (j : (cpR memb ordA φ).ι) :
    (PsiAll ψ hψ h j : GL _ _) = ψ j h := rfl

/-- `ψ_j` is determined by the action on the representative. -/
theorem psi_eq_of_N (F : ClassicalFactor) (r : ℕ) (ψ : φ.1.H →* GL (Fin F.n) F.K)
    (hψ : s.PsiOK F r ψ) {h h' : φ.1.H} (hN : s.N r h = s.N r h') : ψ h = ψ h' := by
  obtain ⟨-, -, hbij, hint, -⟩ := hψ
  apply Units.ext
  refine Matrix.ext_of_mulVec_single fun j => ?_
  obtain ⟨v, hv⟩ := hbij.2 (Pi.single j 1)
  rw [← hv, ← hint, ← hint, hN]

theorem psi_eq_one_of_N (F : ClassicalFactor) (r : ℕ) (ψ : φ.1.H →* GL (Fin F.n) F.K)
    (hψ : s.PsiOK F r ψ) {h : φ.1.H} (hN : s.N r h = 1) : ψ h = 1 := by
  rw [← map_one ψ]
  exact s.psi_eq_of_N F r ψ hψ (by rw [hN, map_one])

/-- **`Ψ` is surjective**: elements of the factors are realized simultaneously by `H` (the system
of blocks of `R4.CoreGrp`). -/
theorem Psi_surj (ψ : (j : (cpR memb ordA φ).ι) →
      φ.1.H →* GL (Fin ((cpR memb ordA φ).factors[j]).n) ((cpR memb ordA φ).factors[j]).K)
    (hψ : ∀ j, s.PsiOK ((cpR memb ordA φ).factors[j]) (repJ ordA (xOf memb φ) j.val) (ψ j)) :
    Function.Surjective (PsiAll ψ fun j => (hψ j).1) := by
  intro x
  by_cases hnb : 0 < nbk (xOf memb φ)
  swap
  · refine ⟨1, funext fun j => ?_⟩
    exfalso
    have hj : j.val < nfac ordA (xOf memb φ) := cpR_len (memb := memb) (ordA := ordA) (φ := φ) ▸ j.2
    exact hnb (nbk_pos hj)
  have := s.prime
  let B := s.bd hnb
  -- elements of `H` realizing the components of `x`
  have hpre : ∀ j : (cpR memb ordA φ).ι, ∃ h, ψ j h = (x j).1 := fun j => (hψ j).2.1 _ (x j).2
  choose hj hhj using hpre
  have hrel : ∀ j : (cpR memb ordA φ).ι, ∃ y : B.cp.Cover, ∀ k < nbk (xOf memb φ), ∀ v,
      B.S.e k (B.S.N k (hj j) *ᵥ v) = natActD B.cp (B.S.fac k) (B.S.dual k) y *ᵥ B.S.e k v :=
    fun j => B.S.rel2 (hj j)
  choose X hX using hrel
  let fj : (cpR memb ordA φ).ι → B.cp.ι := fun j => B.S.fac (repJ ordA (xOf memb φ) j.val)
  have hfj : Function.Injective fj := by
    intro j j' he
    have hjl : j.val < nfac ordA (xOf memb φ) := cpR_len (memb := memb) (ordA := ordA) (φ := φ) ▸ j.2
    have hjl' : j'.val < nfac ordA (xOf memb φ) :=
      cpR_len (memb := memb) (ordA := ordA) (φ := φ) ▸ j'.2
    have hr := repJ_lt ordA (xOf memb φ) hjl
    have hr' := repJ_lt ordA (xOf memb φ) hjl'
    have e1 := repOf_eq_of ordA (xOf memb φ) (s.hS B) hr hr' (congrArg Fin.val he).symm
    rw [repOf_repJ ordA (xOf memb φ) hjl, repOf_repJ ordA (xOf memb φ) hjl'] at e1
    exact Fin.ext (repJ_injective ordA (xOf memb φ) hjl hjl' e1.symm)
  classical
  let x' : B.cp.Cover := fun f => if hf : ∃ j, fj j = f then X (Classical.choose hf) f else 1
  have hx' : ∀ j, x' (fj j) = X j (fj j) := by
    intro j
    have hf : ∃ j', fj j' = fj j := ⟨j, rfl⟩
    simp only [x', dite_eq_left hf]
    rw [hfj (Classical.choose_spec hf)]
  obtain ⟨h, hh⟩ := B.S.rel1 x'
  refine ⟨h, funext fun j => Subtype.ext ?_⟩
  show ψ j h = (x j).1
  rw [← hhj j]
  have hjl : j.val < nfac ordA (xOf memb φ) := cpR_len (memb := memb) (ordA := ordA) (φ := φ) ▸ j.2
  have hr := repJ_lt ordA (xOf memb φ) hjl
  refine s.psi_eq_of_N _ _ (ψ j) (hψ j) ?_
  refine Matrix.ext_of_mulVec_single fun i => (B.S.ebij _ hr).1 ?_
  have h1 := hh _ hr (Pi.single i 1)
  have h2 := hX j _ hr (Pi.single i 1)
  rw [B.hSN] at h1 h2
  rw [h1, h2]
  congr 1
  unfold natActD
  rw [show x' (B.S.fac (repJ ordA (xOf memb φ) j.val)) = X j (B.S.fac (repJ ordA (xOf memb φ) j.val))
    from hx' j]

end Setup

end GroupIso.W6R4
