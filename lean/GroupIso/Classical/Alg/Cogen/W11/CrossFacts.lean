import GroupIso.Classical.Alg.Cogen.W11.ShapeOut
import GroupIso.Classical.Alg.Cogen.W11.BasicOf

/-!
# Products of natural modules of distinct factors are characteristic-two target models

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`), namespace
`GroupIso.W11Cogen`: "On a nonorthogonal nontrivial injective in `I_rem` use its identity map
[...] For two independent factors with nontrivial simple modules `X, Y`, their fixed spaces vanish,
so `H^1(D₁ × D₂, X ⊠_{F₂} Y) = 0` by Lemma `family:product-cocycles`. Restriction of scalars and
the input field identifications preserve this calculation." If every component of the shape is a
tensor product `V_a ⊗ V_b` of (natural or dual) modules of two distinct factors `a ≠ b`, the input
module `M`, presented by `shapeOut`, is a characteristic-two target model in explicit coordinates
with `H^1(D, M) = 0` (`twoTargetFacts_shapeOut`).

* `crossT`, `crossB`: a component with two factors of distinct indices.
* `isoAdd_twoSided_of_isoVia`: an explicit isomorphism onto a kind-`0` model without relations is
  an isomorphism onto the direct sum of its first copies, `⊕_j Mat(a_j × b_j, L_j)` with
  `A ↦ ρ₁(g) A ρ₂(g)ᵀ`.
* `binOfTwoSided`: that direct sum as a `BinaryTargetModel` (matrix summands, no relations).
* `h1Zero_cross`: its first cohomology vanishes for products of distinct factors
  (`odd_whole_hom_external`, which is `family:product-cocycles` with the basic modules).
-/

namespace GroupIso.W11Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W5Cogen
  GroupIso.Classical.W3Cogen GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

/-! ### Components with two distinct factors -/

/-- A component (as tuples) with exactly two factors, of distinct indices. -/
def crossT (c : List (ℕ × Bool × ℕ)) : Bool := c.length == 2 && !(idxL c 0 == idxL c 1)

/-- A component with exactly two factors, of distinct indices. -/
def crossB (c : Component) : Bool := crossT (c.map toT)

theorem crossB_iff (c : Component) :
    crossB c = true ↔ ∃ f₁ f₂ : Factor, c = [f₁, f₂] ∧ f₁.idx ≠ f₂.idx := by
  constructor
  · intro h
    match c, h with
    | [f₁, f₂], h =>
      refine ⟨f₁, f₂, rfl, fun he => ?_⟩
      simp [crossB, crossT, idxL, toT, he] at h
  · rintro ⟨f₁, f₂, rfl, hne⟩
    simp [crossB, crossT, idxL, toT, hne]

/-! ### Kind-zero models without relations -/

section TwoSided

variable (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
  [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

/-- The first copies of the summands. -/
def firstCopies : M.Amb →+ ∀ j, Matrix (Fin (M.S j).a) (Fin (M.S j).b) (M.S j).L where
  toFun A j := (A j).1
  map_zero' := rfl
  map_add' _ _ := rfl

/-- **An explicit isomorphism onto a kind-`0` model without relations** is an isomorphism onto the
direct sum of the first copies. -/
theorem isoAdd_twoSided_of_isoVia (hk : ∀ j, (M.S j).kind = 0) {P : ℕ} (hrel : M.relSub P = ⊥)
    {G W : Type*} [Group G] [AddCommGroup W] (ρ : Representation ℤ G W) (N Q : AddSubgroup W)
    (r₁ : ∀ j, G →* GL (Fin (M.S j).a) (M.S j).L) (r₂ : ∀ j, G →* GL (Fin (M.S j).b) (M.S j).L)
    (f : W → M.Amb) (h : IsoVia ρ N Q (M.rep r₁ r₂) M.num (M.den P) f) :
    IsoAdd ρ N Q (twoSidedRep (L := fun j => (M.S j).L) r₁ r₂) ⊤ ⊥ := by
  obtain ⟨hadd, hfN, hfQ, hfe, hinj, hsurj⟩ := h
  have hden : M.den P = ⊥ := by rw [ModelPres.den_of_kind M hk, hrel]
  have hnum : ∀ A : M.Amb, A ∈ M.num ↔ ∀ j, (A j).2 = 0 := by
    intro A
    simp only [ModelPres.num, AddSubgroup.mem_pi, Set.mem_univ, true_implies,
      sumPres_num_kind0 _ (hk _), AddSubgroup.mem_prod, AddSubgroup.mem_top, true_and,
      AddSubgroup.mem_bot]
  rw [hden] at hfQ hfe hinj hsurj
  let F : W →+ ∀ j, Matrix (Fin (M.S j).a) (Fin (M.S j).b) (M.S j).L :=
    (firstCopies M).comp (AddMonoidHom.mk' f hadd)
  have hF : ∀ x, F x = fun j => (f x j).1 := fun _ => rfl
  refine ⟨F, ⟨fun _ _ => AddSubgroup.mem_top _, fun x hx => ?_, fun g x hx => ?_⟩,
    fun x hx hFx => ?_, fun y _ => ?_⟩
  · rw [AddSubgroup.mem_bot, hF, AddSubgroup.mem_bot.1 (hfQ x hx)]
    rfl
  · have e := sub_eq_zero.1 (AddSubgroup.mem_bot.1 (hfe g x hx))
    rw [AddSubgroup.mem_bot, hF, hF, e, sub_eq_zero]
    rfl
  · have h2 := (hnum _).1 (hfN x hx)
    refine hinj x hx (AddSubgroup.mem_bot.2 (funext fun j => Prod.ext ?_ (h2 j)))
    exact congrFun (AddSubgroup.mem_bot.1 hFx) j
  · obtain ⟨x, hx, hxY⟩ := hsurj (fun j => (y j, 0)) ((hnum _).2 fun _ => rfl)
    refine ⟨x, hx, AddSubgroup.mem_bot.2 (funext fun j => ?_)⟩
    have := congrArg Prod.fst (congrFun (AddSubgroup.mem_bot.1 hxY) j)
    simpa [hF] using this

end TwoSided

/-! ### The target model of a direct sum of matrix summands -/

section Bin

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) {s : ℕ} (L : Fin s → Type)
  [∀ j, Field (L j)] [∀ j, Fintype (L j)] (a b : Fin s → ℕ)
  (r₁ : ∀ j, ClProd Fs →* GL (Fin (a j)) (L j)) (r₂ : ∀ j, ClProd Fs →* GL (Fin (b j)) (L j))
  (h₁ : ∀ j, IsBasicRep Fs (r₁ j)) (h₂ : ∀ j, IsBasicRep Fs (r₂ j))

/-- `⊕_j Mat(a_j × b_j, L_j)` with `A ↦ ρ₁(g) A ρ₂(g)ᵀ` as a characteristic-two target model: matrix
summands and no relations. -/
def binOfTwoSided : BinaryTargetModel Fs where
  s₁ := 0
  sq := Fin.elim0
  s₂ := s
  mat := fun j => ⟨L j, a j, b j, r₁ j, r₂ j, h₁ j, h₂ j, none, fun σ h => by cases h⟩
  C := ⊥

/-- **The direct sum of matrix summands is a target model.** -/
theorem isoAdd_binOfTwoSided {W : Type*} [AddCommGroup W] (ρ : Representation ℤ (ClProd Fs) W)
    (N Q : AddSubgroup W) (h : IsoAdd ρ N Q (twoSidedRep r₁ r₂) ⊤ ⊥) :
    (binOfTwoSided Fs L a b r₁ r₂ h₁ h₂).Valid ∧
      IsoAdd ρ N Q (binOfTwoSided Fs L a b r₁ r₂ h₁ h₂).rep
        (binOfTwoSided Fs L a b r₁ r₂ h₁ h₂).num (binOfTwoSided Fs L a b r₁ r₂ h₁ h₂).den := by
  set Mo := binOfTwoSided Fs L a b r₁ r₂ h₁ h₂
  refine ⟨bot_le, ?_⟩
  obtain ⟨f, ⟨hfN, hfQ, hfe⟩, hinj, hsurj⟩ := h
  let e : (∀ j, Matrix (Fin (a j)) (Fin (b j)) (L j)) →+ Mo.Amb :=
    { toFun := fun A => (fun j => j.elim0, A)
      map_zero' := Prod.ext (funext fun j => j.elim0) rfl
      map_add' := fun _ _ => Prod.ext (funext fun j => j.elim0) rfl }
  have hnum : Mo.num = ⊤ := by
    refine eq_top_iff.2 fun A _ => AddSubgroup.mem_prod.2 ⟨fun j => j.elim0, fun j _ => ?_⟩
    change A.2 j ∈ (⊤ : AddSubgroup _)
    exact AddSubgroup.mem_top _
  have hden : ∀ A : Mo.Amb, A ∈ Mo.den ↔ A.2 = 0 := by
    intro A
    have h0 : Mo.den = (AddSubgroup.pi Set.univ fun j => (Mo.sq j).den).prod ⊥ := by
      change _ ⊔ ⊥ = _
      exact sup_bot_eq _
    rw [h0, AddSubgroup.mem_prod, AddSubgroup.mem_bot]
    exact ⟨fun h => h.2, fun h => ⟨fun j => j.elim0, h⟩⟩
  have he : ∀ g A, Mo.rep g (e A) = e (twoSidedRep r₁ r₂ g A) := fun g A =>
    Prod.ext (funext fun j => j.elim0) rfl
  refine ⟨e.comp f, ⟨fun x _ => hnum ▸ AddSubgroup.mem_top _, fun x hx => (hden _).2 ?_,
    fun g x hx => (hden _).2 ?_⟩, fun x hx hfx => hinj x hx ?_, fun y _ => ?_⟩
  · exact AddSubgroup.mem_bot.1 (hfQ x hx)
  · change f (ρ g x) - twoSidedRep r₁ r₂ g (f x) = 0
    exact AddSubgroup.mem_bot.1 (hfe g x hx)
  · exact AddSubgroup.mem_bot.2 ((hden _).1 hfx)
  · obtain ⟨x, hx, hxy⟩ := hsurj y.2 (AddSubgroup.mem_top _)
    exact ⟨x, hx, (hden _).2 (AddSubgroup.mem_bot.1 hxy)⟩

end Bin

/-! ### First cohomology of products of distinct factors -/

section Cross

variable (I : ReprRedInst) [Fact I.p.Prime]

theorem isBasicOf_canon₁ {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (f : Factor) (c' : Component) (hcf : ∀ g ∈ f :: c', g.idx < I.t)
    (hf : f.idx < I.t) :
    IsBasicOf Fs ⟨f.idx, hf⟩
      ((canonRep I (FieldPres.prime I.p) (cAL I.dims ((f :: c').map toT)) (src1L ((f :: c').map toT))
        (idMatL (cAL I.dims ((f :: c').map toT)))).comp Φ) := by
  rw [cAL_toT, canonRep_eq I (basicOK_shape1 I (f :: c') hcf)]
  exact isBasicOf_shapeRho1 I hw f c' _

theorem isBasicOf_canon₂ {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (f f' : Factor) (c' : Component)
    (hcf : ∀ g ∈ f :: f' :: c', g.idx < I.t) (hf : f'.idx < I.t) :
    IsBasicOf Fs ⟨f'.idx, hf⟩
      ((canonRep I (FieldPres.prime I.p) (cBL I.dims ((f :: f' :: c').map toT))
        (src2L ((f :: f' :: c').map toT)) (idMatL (cBL I.dims ((f :: f' :: c').map toT)))).comp
        Φ) := by
  rw [cBL_toT, canonRep_eq I (basicOK_shape2 I (f :: f' :: c') hcf)]
  exact isBasicOf_shapeRho2 I hw f f' c' _

end Cross

end GroupIso.W11Cogen
