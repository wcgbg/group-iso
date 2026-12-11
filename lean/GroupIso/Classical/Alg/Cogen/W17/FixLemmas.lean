import GroupIso.Classical.Alg.Cogen.W13.BlkSep
import GroupIso.Classical.Alg.Cogen.W17.FixOut

/-!
# Helpers for `W17Cogen.twoTargetFacts_fqOut`: fixed vectors and quotients

Namespace `GroupIso.W17Cogen` (`family:representation-reduction`).

* `mem_fixL_iff`: the span of `fixL` is the space of vectors fixed by the listed matrices.
* `fixed_iff_gens`: a vector fixed by the listed generator matrices is fixed by `D`.
* `isoAdd_quot`: an exact isomorphism passes to the quotients by a space of fixed vectors and its
  image.
* `binOfTwoSidedC`, `isoAdd_binOfTwoSidedC`: a direct sum of matrix summands with relations among
  fixed vectors as a characteristic-two target model.
-/

namespace GroupIso.W17Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W5Cogen
  GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.W11Cogen

/-! ### The fixed vectors -/

section Fix

variable {p : ℕ} [Fact p.Prime]

/-- The reindexing `F_p^{N·1} ≅ F_p^N`. -/
def castE (N : ℕ) : (Fin (N * 1) → ZMod p) ≃ₗ[ZMod p] (Fin N → ZMod p) :=
  LinearEquiv.funCongrLeft (ZMod p) (ZMod p) (finCongr (Nat.mul_one N)).symm

theorem castE_decVec (N : ℕ) (v : FVec) :
    castE N (decVec (decFp p) (N * 1) v) = decVec (decFp p) N v := rfl

theorem spanVecs_castE (N : ℕ) (B : List FVec) :
    (spanVecs (decFp p) (N * 1) B).map (castE (p := p) N).toLinearMap = spanVecs (decFp p) N B := by
  rw [spanVecs, spanVecs, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, castE_decVec N v⟩

theorem decVec_one_one : decVec (decFp p) 1 ([[1]] : FVec) = fun _ => 1 := by
  funext i
  simp [decVec, decFp]

theorem decMat_one_one : decMat (decFp p) 1 1 ([[[1]]] : FMat) = 1 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  simp [decMat, decFp]

theorem spanVecs_idMatL' (N : ℕ) : spanVecs (decFp p) N (idMatL N) = ⊤ := by
  refine eq_top_iff.2 fun w _ => ?_
  have hw : w = ∑ k : Fin N, w k • decVec (decFp p) N ((idMatL N).getD k []) := by
    funext i
    have hrow : ∀ k : Fin N, decVec (decFp p) N ((idMatL N).getD k []) i =
        if k = i then 1 else 0 := by
      intro k
      have hk : (k : ℕ) < N := k.2
      have hi : (i : ℕ) < N := i.2
      simp only [decVec, idMatL, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hk, List.getElem?_range hi, Option.map_some, Option.getD_some,
        Fin.ext_iff]
      split_ifs <;> simp [decFp]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hrow, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hw]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
  rw [List.getD_eq_getElem _ _ (by simp [idMatL])]
  exact List.getElem_mem _

/-- **The span of `fixL` is the space of fixed vectors** of the listed matrices. -/
theorem mem_fixL_iff (N : ℕ) (G : List FMat) (v : Fin N → ZMod p) :
    v ∈ spanVecs (decFp p) N (fixL p N G) ↔
      ∀ j < G.length, decMat (decFp p) N N (G.getD j []) *ᵥ v = v := by
  set y := (castE (p := p) N).symm v with hy
  have hvy : v = castE N y := by rw [hy, LinearEquiv.apply_symm_apply]
  have hmem : v ∈ spanVecs (decFp p) N (fixL p N G) ↔
      y ∈ spanVecs (decFp p) (N * 1) (fixL p N G) := by
    rw [← spanVecs_castE, hvy, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  rw [hmem, fixL, mem_homSols_iff, HomAdm]
  -- `F 1 = v`
  have hF : unvecF y *ᵥ decVec (decFp p) 1 [[1]] = v := by
    rw [decVec_one_one]
    funext a
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, mul_one]
    rw [hvy]
    change y (finProdFinEquiv (a, 0)) = y ((finCongr (Nat.mul_one N)).symm a)
    congr 1
    ext
    simp
  constructor
  · rintro ⟨-, -, h⟩ j hj
    have hj' : j < (G.map fun _ => ([[[1]]] : FMat)).length := by simpa using hj
    have := h j hj' [[1]] (List.mem_singleton_self _)
    rw [List.getD_eq_getElem _ _ hj', List.getElem_map, decMat_one_one, Matrix.one_mulVec, hF,
      W5Cogen.spanVecs_nil] at this
    exact (sub_eq_zero.1 ((Submodule.mem_bot _).1 this)).symm
  · intro h
    refine ⟨fun n hn => ?_, fun n hn => absurd hn List.not_mem_nil, fun j hj n hn => ?_⟩
    · rw [spanVecs_idMatL']; exact Submodule.mem_top
    · rw [List.mem_singleton] at hn
      subst hn
      have hj' : j < G.length := by simpa using hj
      rw [List.getD_eq_getElem _ _ hj, List.getElem_map, decMat_one_one, Matrix.one_mulVec, hF,
        h j hj', sub_self]
      exact zero_mem _

end Fix

/-! ### Kind-zero models with other relations -/

/-- The denominator of a kind-`0` model with relations `R` is the span of the relations. -/
theorem den_mk_of_kind (M : ModelPres) (R : List FVec)
    [∀ j, Fact ((⟨M.summands, R⟩ : ModelPres).S j).field.p.Prime]
    [∀ j, Fact (Irreducible ((⟨M.summands, R⟩ : ModelPres).S j).field.toPoly)]
    (hk : ∀ j : Fin M.s, (M.S j).kind = 0) (P : ℕ) :
    (⟨M.summands, R⟩ : ModelPres).den P = (⟨M.summands, R⟩ : ModelPres).relSub P :=
  ModelPres.den_of_kind (⟨M.summands, R⟩ : ModelPres) (fun j => hk j) P

/-! ### Fixed by the generators -/

/-- **A vector fixed by the listed generator matrices is fixed by `D`**, for a representation
agreeing with the listed matrices on the generators. -/
theorem fixed_iff_gens (I : ReprRedInst) [Fact I.p.Prime] (hI : I.Valid) (Q : QuotPres)
    (ρ : I.grp →* GL (Fin Q.dim) (ZMod I.p)) (hpres : I.PresRep Q ρ)
    (hlen : Q.act.length = I.gens.length) (v : Fin Q.dim → ZMod I.p) :
    (∀ j < Q.act.length, decMat (decFp I.p) Q.dim Q.dim (Q.act.getD j []) *ᵥ v = v) ↔
      ∀ g, ((ρ g : GL _ _) : Matrix (Fin Q.dim) (Fin Q.dim) (ZMod I.p)) *ᵥ v = v := by
  constructor
  · intro h
    refine W7Cogen.grp_induction I
      (P := fun g => ((ρ g : GL _ _) : Matrix (Fin Q.dim) (Fin Q.dim) (ZMod I.p)) *ᵥ v = v)
      ?_ ?_ ?_ ?_
    · simp
    · intro g k hg hk
      rw [map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, hk, hg]
    · intro g hg
      have e : ((ρ g⁻¹ : GL _ _) : Matrix (Fin Q.dim) (Fin Q.dim) (ZMod I.p)) *ᵥ
          (((ρ g : GL _ _) : Matrix (Fin Q.dim) (Fin Q.dim) (ZMod I.p)) *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
          Units.val_one, Matrix.one_mulVec]
      rwa [hg] at e
    · rintro g ⟨j, hj, hgj⟩
      rw [hpres j g hgj hj]
      exact h j (hlen ▸ hj)
  · intro h j hj
    obtain ⟨g, hg⟩ := W7Cogen.exists_gen I hI (hlen ▸ hj)
    rw [← hpres j g hg (hlen ▸ hj)]
    exact h g

/-! ### Quotients of exact isomorphisms -/

/-- **An exact isomorphism passes to the quotients** by a space `C` of fixed vectors and by its
image, again a space of fixed vectors. -/
theorem isoAdd_quot {D W W' : Type*} [Group D] [AddCommGroup W] [AddCommGroup W']
    {ρ : Representation ℤ D W} {ρ' : Representation ℤ D W'} (h : IsoAdd ρ ⊤ ⊥ ρ' ⊤ ⊥)
    (C : AddSubgroup W) (hC : ∀ g, ∀ x ∈ C, ρ g x = x) :
    ∃ C' : AddSubgroup W', (∀ g, ∀ x ∈ C', ρ' g x = x) ∧ IsoAdd ρ ⊤ C ρ' ⊤ C' := by
  obtain ⟨f, ⟨-, -, hfe⟩, hinj, hsurj⟩ := h
  have he : ∀ g x, f (ρ g x) = ρ' g (f x) := fun g x =>
    sub_eq_zero.1 (AddSubgroup.mem_bot.1 (hfe g x (AddSubgroup.mem_top _)))
  refine ⟨C.map f, ?_, f, ⟨fun _ _ => AddSubgroup.mem_top _, fun x hx => ⟨x, hx, rfl⟩,
    fun g x _ => ?_⟩, fun x _ hx => ?_, fun y _ => ?_⟩
  · rintro g _ ⟨x, hx, rfl⟩
    rw [← he, hC g x hx]
  · rw [he, sub_self]; exact zero_mem _
  · obtain ⟨c, hc, hcx⟩ := hx
    have h0 := hinj (x - c) (AddSubgroup.mem_top _) (by
      rw [map_sub, hcx, sub_self]; exact zero_mem _)
    rw [sub_eq_zero.1 (AddSubgroup.mem_bot.1 h0)]
    exact hc
  · obtain ⟨x, -, hx⟩ := hsurj y (AddSubgroup.mem_top _)
    exact ⟨x, AddSubgroup.mem_top _, by rw [AddSubgroup.mem_bot.1 hx]; exact zero_mem _⟩

/-! ### Matrix summands with relations -/

section Bin

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) {s : ℕ} (L : Fin s → Type)
  [∀ j, Field (L j)] [∀ j, Fintype (L j)] (a b : Fin s → ℕ)
  (r₁ : ∀ j, ClProd Fs →* GL (Fin (a j)) (L j)) (r₂ : ∀ j, ClProd Fs →* GL (Fin (b j)) (L j))
  (h₁ : ∀ j, IsBasicRep Fs (r₁ j)) (h₂ : ∀ j, IsBasicRep Fs (r₂ j))

/-- The inclusion of `⊕_j Mat(a_j × b_j, L_j)` in the ambient space of `binOfTwoSided`. -/
def binE : (∀ j, Matrix (Fin (a j)) (Fin (b j)) (L j)) →+
    (W11Cogen.binOfTwoSided Fs L a b r₁ r₂ h₁ h₂).Amb where
  toFun A := (fun j => j.elim0, A)
  map_zero' := Prod.ext (funext fun j => j.elim0) rfl
  map_add' _ _ := Prod.ext (funext fun j => j.elim0) rfl

/-- `⊕_j Mat(a_j × b_j, L_j)` with `A ↦ ρ₁(g) A ρ₂(g)ᵀ` and relations `C` as a characteristic-two
target model: matrix summands, and `C` as the relations. -/
def binOfTwoSidedC (C : AddSubgroup (∀ j, Matrix (Fin (a j)) (Fin (b j)) (L j))) :
    BinaryTargetModel Fs :=
  { W11Cogen.binOfTwoSided Fs L a b r₁ r₂ h₁ h₂ with C := C.map (binE Fs L a b r₁ r₂ h₁ h₂) }

/-- **A direct sum of matrix summands with relations among fixed vectors is a target model.** -/
theorem isoAdd_binOfTwoSidedC (C : AddSubgroup (∀ j, Matrix (Fin (a j)) (Fin (b j)) (L j)))
    (hC : ∀ g, ∀ x ∈ C, twoSidedRep r₁ r₂ g x = x) {W : Type*} [AddCommGroup W]
    (ρ : Representation ℤ (ClProd Fs) W) (N Q : AddSubgroup W)
    (h : IsoAdd ρ N Q (twoSidedRep r₁ r₂) ⊤ C) :
    (binOfTwoSidedC Fs L a b r₁ r₂ h₁ h₂ C).Valid ∧
      IsoAdd ρ N Q (binOfTwoSidedC Fs L a b r₁ r₂ h₁ h₂ C).rep
        (binOfTwoSidedC Fs L a b r₁ r₂ h₁ h₂ C).num
        (binOfTwoSidedC Fs L a b r₁ r₂ h₁ h₂ C).den := by
  set Mo := binOfTwoSidedC Fs L a b r₁ r₂ h₁ h₂ C
  set e := binE Fs L a b r₁ r₂ h₁ h₂
  have hnum : Mo.num = ⊤ := by
    refine eq_top_iff.2 fun A _ => AddSubgroup.mem_prod.2 ⟨fun j => j.elim0, fun j _ => ?_⟩
    change A.2 j ∈ (⊤ : AddSubgroup _)
    exact AddSubgroup.mem_top _
  have hden : ∀ A : Mo.Amb, A ∈ Mo.den ↔ A.2 ∈ C := by
    intro A
    unfold BinaryTargetModel.den
    rw [AddSubgroup.mem_sup]
    constructor
    · rintro ⟨y, hy, z, ⟨c, hc, hcz⟩, rfl⟩
      have hy2 : y.2 = 0 := AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 hy).2
      have hz2 : z.2 = c := by rw [← hcz]; rfl
      change y.2 + z.2 ∈ C
      rw [hy2, zero_add, hz2]
      exact hc
    · intro hA
      refine ⟨(A.1, 0), AddSubgroup.mem_prod.2 ⟨fun j => j.elim0, AddSubgroup.mem_bot.2 rfl⟩,
        e A.2, ⟨A.2, hA, rfl⟩, Prod.ext (funext fun j => j.elim0) (zero_add _)⟩
  have he : ∀ g A, Mo.rep g (e A) = e (twoSidedRep r₁ r₂ g A) := fun g A =>
    Prod.ext (funext fun j => j.elim0) rfl
  refine ⟨fun x hx => ⟨hnum ▸ AddSubgroup.mem_top _, ?_⟩, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := hx
    intro g
    change Mo.rep g (e c) = e c
    rw [he, hC g c hc]
  obtain ⟨f, ⟨hfN, hfQ, hfe⟩, hinj, hsurj⟩ := h
  refine ⟨e.comp f, ⟨fun x _ => hnum ▸ AddSubgroup.mem_top _, fun x hx => (hden _).2 (hfQ x hx),
    fun g x hx => (hden _).2 ?_⟩, fun x hx hfx => hinj x hx ((hden _).1 hfx), fun y _ => ?_⟩
  · change f (ρ g x) - twoSidedRep r₁ r₂ g (f x) ∈ C
    exact hfe g x hx
  · obtain ⟨x, hx, hxy⟩ := hsurj y.2 (AddSubgroup.mem_top _)
    exact ⟨x, hx, (hden _).2 hxy⟩

end Bin

end GroupIso.W17Cogen
