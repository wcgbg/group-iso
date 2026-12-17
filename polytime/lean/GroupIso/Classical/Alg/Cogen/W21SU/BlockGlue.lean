import GroupIso.Classical.Alg.Cogen.W21SU.Sub
import GroupIso.Classical.Alg.Cogen.W20SU.Blocks

/-!
# Injectivity of a sum of slots, block by block

A helper for `W21CogenSU.su_std_models` (`family:binary-images`: composition-disjoint blocks
separate by the two-sided Chinese remainder argument; the injective modules of the joint algebra
are the sums of the block injectives), namespace `GroupIso.W21CogenSU`.

Let `G` act on `W = V^e` slot by slot (`IsSlotwise`: the slot `j` of `g · w` only depends on the
slot `j` of `w`), as on the standard model `⊕_{j < e} V ⊗ V^{[j]}`. If some `x ∈ ℤ[G]` acts as the
projection onto a set `S` of slots (`IsSlotIdem`), then injectivity of `W/W^G` over the enveloping
algebra splits into the parts on `S` and off `S` (`isAInjective_slot_split`); on a single slot
`j₀` it is injectivity of the slot module over its own enveloping algebra
(`isAInjective_slot_single`).

* `isAInjective_of_isoAdd`: injectivity passes along subquotient isomorphisms over `F_p`.
* `projS`, `slotSub`, `IsSlotwise`, `IsSlotIdem`.
* `isAInjective_slot_split`, `isAInjective_slot_single`.

All proved; no citation.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical

section IsoInj

variable {G W W' WA : Type*} [Group G] [AddCommGroup W] [AddCommGroup W'] [AddCommGroup WA]

/-- **Injectivity passes along subquotient isomorphisms of `F_p`-spaces.** -/
theorem isAInjective_of_isoAdd (p : ℕ) [Fact p.Prime] [Module (ZMod p) W] [Module (ZMod p) W']
    {ρA : Representation ℤ G WA} {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'}
    {N P : AddSubgroup W} {N' P' : AddSubgroup W'} (hP : IsInv ρ P) (hN' : IsInv ρ' N')
    (hiso : IsoAdd ρ' N' P' ρ N P) (h : IsAInjective ρA ρ' N' P') : IsAInjective ρA ρ N P := by
  obtain ⟨φ, ⟨hφN, hφP, hφeq⟩, hφinj, hφsurj⟩ := hiso
  -- a section `k` of `φ` modulo `P`
  set PL : Submodule (ZMod p) W := AddSubgroup.toZModSubmodule p P with hPL
  let ψ : W' →+ W ⧸ PL := PL.mkQ.toAddMonoidHom.comp φ
  obtain ⟨s, hs⟩ := W20CogenSU.exists_section (p := p) ψ N'
  have hmk : ∀ y y' : W, PL.mkQ y = PL.mkQ y' ↔ y - y' ∈ P := fun y y' =>
    Submodule.Quotient.eq PL
  let k : W →+ W' := s.comp PL.mkQ.toAddMonoidHom
  have hk : ∀ y ∈ N, k y ∈ N' ∧ φ (k y) - y ∈ P := by
    intro y hy
    obtain ⟨x, hxN, hxy⟩ := hφsurj y hy
    have hmem : PL.mkQ y ∈ N'.map ψ := ⟨x, hxN, (hmk _ _).2 hxy⟩
    obtain ⟨h1, h2⟩ := hs _ hmem
    exact ⟨h1, (hmk _ _).1 h2⟩
  intro U _ σ hrel U₀ hU₀ f hfN hfeq
  have hkeq : ∀ g, ∀ u ∈ U₀, k (f (σ g u)) - ρ' g (k (f u)) ∈ P' := by
    intro g u hu
    obtain ⟨h1, h2⟩ := hk _ (hfN _ (hU₀ g u hu))
    obtain ⟨h3, h4⟩ := hk _ (hfN u hu)
    refine hφinj _ (N'.sub_mem h1 (hN' g _ h3)) ?_
    have a1 := hφeq g _ h3
    have a2 := hP g _ h4
    rw [map_sub] at a2
    have := P.sub_mem (P.sub_mem (P.add_mem h2 (hfeq g u hu)) a2) a1
    rw [map_sub]
    convert this using 1
    abel
  obtain ⟨f'', h1, h2, h3⟩ := h U σ hrel U₀ hU₀ (k.comp f) (fun u hu => (hk _ (hfN u hu)).1)
    hkeq
  refine ⟨φ.comp f'', fun u => hφN _ (h1 u), fun g u => ?_, fun u hu => ?_⟩
  · have e : φ (f'' (σ g u)) - ρ g (φ (f'' u)) =
        φ (f'' (σ g u) - ρ' g (f'' u)) + (φ (ρ' g (f'' u)) - ρ g (φ (f'' u))) := by
      rw [map_sub]; abel
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [e]
    exact P.add_mem (hφP _ (h2 g u)) (hφeq g _ (h1 u))
  · have e : φ (f'' u) - f u = φ (f'' u - k (f u)) + (φ (k (f u)) - f u) := by
      rw [map_sub]; abel
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [e]
    exact P.add_mem (hφP _ (h3 u hu)) (hk _ (hfN u hu)).2

end IsoInj

section Slots

variable {G V : Type*} [Group G] [AddCommGroup V] {e : ℕ}

/-- The projection of `V^e` onto the slots in `S`. -/
def projS (S : Fin e → Prop) [DecidablePred S] : (Fin e → V) →+ (Fin e → V) where
  toFun w j := if S j then w j else 0
  map_zero' := by funext j; simp
  map_add' w w' := by funext j; by_cases h : S j <;> simp [h]

theorem projS_apply (S : Fin e → Prop) [DecidablePred S] (w : Fin e → V) (j : Fin e) :
    projS S w j = if S j then w j else 0 := rfl

/-- The vectors of `V^e` supported on the slots in `S`. -/
def slotSub (S : Fin e → Prop) : AddSubgroup (Fin e → V) where
  carrier := {w | ∀ j, ¬S j → w j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb j hj => by simp [ha j hj, hb j hj]
  neg_mem' := fun {a} ha j hj => by simp [ha j hj]

theorem projS_mem (S : Fin e → Prop) [DecidablePred S] (w : Fin e → V) :
    projS S w ∈ slotSub (V := V) S := fun j hj => by simp [projS_apply, hj]

theorem projS_of_mem {S : Fin e → Prop} [DecidablePred S] {w : Fin e → V}
    (hw : w ∈ slotSub (V := V) S) : projS S w = w := by
  funext j
  by_cases h : S j
  · simp [projS_apply, h]
  · simp [projS_apply, h, hw j h]

/-- `G` acts slot by slot: the slot `j` of `g · w` only depends on the slot `j` of `w`. -/
def IsSlotwise (R : Representation ℤ G (Fin e → V)) : Prop :=
  ∀ g (w w' : Fin e → V) j, w j = w' j → R g w j = R g w' j

/-- `x ∈ ℤ[G]` acts as the projection onto the slots in `S`. -/
def IsSlotIdem (R : Representation ℤ G (Fin e → V)) (x : MonoidAlgebra ℤ G) (S : Fin e → Prop)
    [DecidablePred S] : Prop :=
  ∀ w, R.asAlgebraHom x w = projS S w

variable {R : Representation ℤ G (Fin e → V)}

theorem IsSlotwise.asAlg (hR : IsSlotwise R) (x : MonoidAlgebra ℤ G) (w w' : Fin e → V)
    (j : Fin e) (h : w j = w' j) : R.asAlgebraHom x w j = R.asAlgebraHom x w' j := by
  induction x using MonoidAlgebra.induction_on generalizing w w' with
  | of g => rw [Representation.asAlgebraHom_of]; exact hR g w w' j h
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply]
    rw [hx w w' h, hy w w' h]
  | smul r x hx =>
    simp only [map_zsmul, LinearMap.smul_apply, Pi.smul_apply]
    rw [hx w w' h]

theorem IsSlotwise.asAlg_zero (hR : IsSlotwise R) (x : MonoidAlgebra ℤ G) (w : Fin e → V)
    (j : Fin e) (h : w j = 0) : R.asAlgebraHom x w j = 0 := by
  rw [hR.asAlg x w 0 j h, map_zero, Pi.zero_apply]

theorem IsSlotwise.projS_comm (hR : IsSlotwise R) (S : Fin e → Prop) [DecidablePred S]
    (x : MonoidAlgebra ℤ G) (w : Fin e → V) :
    R.asAlgebraHom x (projS S w) = projS S (R.asAlgebraHom x w) := by
  funext j
  by_cases h : S j
  · rw [projS_apply, ite_eq_left h]
    exact hR.asAlg x _ _ j (by simp [projS_apply, h])
  · rw [projS_apply, ite_eq_right h]
    exact hR.asAlg_zero x _ j (by simp [projS_apply, h])

theorem IsSlotwise.projS_fixed (hR : IsSlotwise R) (S : Fin e → Prop) [DecidablePred S]
    {w : Fin e → V} (hw : w ∈ fixedSub R) : projS S w ∈ fixedSub R := by
  intro g
  have := hR.projS_comm S (MonoidAlgebra.of ℤ G g) w
  simp only [Representation.asAlgebraHom_of] at this
  rw [this, hw g]

theorem isInv_slotSub (hR : IsSlotwise R) (S : Fin e → Prop) : IsInv R (slotSub (V := V) S) :=
  fun g w hw j hj => by
    rw [hR g w 0 j (hw j hj), map_zero, Pi.zero_apply]

theorem isInv_fixedSub (R : Representation ℤ G (Fin e → V)) : IsInv R (fixedSub R) :=
  fun g w hw h => by
    change R h (R g w) = R g w
    rw [hw g, hw h]

/-- **Splitting injectivity along a slot idempotent.** -/
theorem isAInjective_slot_split (hR : IsSlotwise R) (S₀ S : Fin e → Prop) [DecidablePred S]
    (x : MonoidAlgebra ℤ G) (hx : IsSlotIdem R x S)
    (h₁ : IsAInjective R R (slotSub (fun j => S₀ j ∧ S j) ⊔ fixedSub R) (fixedSub R))
    (h₂ : IsAInjective R R (slotSub (fun j => S₀ j ∧ ¬S j) ⊔ fixedSub R) (fixedSub R)) :
    IsAInjective R R (slotSub S₀ ⊔ fixedSub R) (fixedSub R) := by
  set P := fixedSub R with hPdef
  have hPinv : IsInv R P := isInv_fixedSub R
  have he : R.asAlgebraHom (x * x) = R.asAlgebraHom x := by
    refine LinearMap.ext fun w => ?_
    rw [map_mul, mul_apply_eq_comp, hx, hx, projS_of_mem (projS_mem S w)]
  have hec : ∀ g, R.asAlgebraHom (x * MonoidAlgebra.of ℤ G g) =
      R.asAlgebraHom (MonoidAlgebra.of ℤ G g * x) := by
    intro g
    refine LinearMap.ext fun w => ?_
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hx, hx,
      hR.projS_comm S]
  -- decomposition of an element of `slotSub S₀ ⊔ P`
  have hdec : ∀ w ∈ slotSub S₀ ⊔ P, projS S w ∈ slotSub (fun j => S₀ j ∧ S j) ⊔ P ∧
      w - projS S w ∈ slotSub (fun j => S₀ j ∧ ¬S j) ⊔ P := by
    intro w hw
    obtain ⟨s, hs, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hw
    refine ⟨?_, ?_⟩
    · rw [map_add]
      refine AddSubgroup.add_mem_sup (fun j hj => ?_) (hR.projS_fixed S hq)
      by_cases h : S j
      · simp only [projS_apply, ite_eq_left h]
        exact hs j fun h0 => hj ⟨h0, h⟩
      · simp [projS_apply, h]
    · have e : s + q - projS S (s + q) = (s - projS S s) + (q - projS S q) := by
        rw [map_add]; abel
      rw [e]
      refine AddSubgroup.add_mem_sup (fun j hj => ?_) (P.sub_mem hq (hR.projS_fixed S hq))
      by_cases h : S j
      · simp [projS_apply, h]
      · simp only [Pi.sub_apply, projS_apply, ite_eq_right h, sub_zero]
        exact hs j fun h0 => hj ⟨h0, h⟩
  refine W20CogenSU.isAInjective_of_idem R R _ P (isInv_sup (isInv_slotSub hR S₀) hPinv) hPinv
    (fun x' hx' w _ => by rw [hx']; exact P.zero_mem) x he hec _ _
    (fun w hw hw' => ?_) (fun w hw hw' => ?_) ?_ ?_ h₁ h₂
  · rw [hx] at hw'
    have := (slotSub (fun j => S₀ j ∧ S j) ⊔ P).sub_mem (hdec w hw).1
      (AddSubgroup.mem_sup_right hw')
    simpa using this
  · rw [hx] at hw'
    have := (slotSub (fun j => S₀ j ∧ ¬S j) ⊔ P).add_mem (hdec w hw).2
      (AddSubgroup.mem_sup_right hw')
    simpa using this
  · exact sup_le_sup_right (fun w hw j hj => hw j fun h => hj h.1) _
  · exact sup_le_sup_right (fun w hw j hj => hw j fun h => hj h.1) _

/-- **Injectivity on a single slot**: if `x` projects onto the slot `j₀` and the slot module is
injective over its own enveloping algebra, the part of `W/W^G` on that slot is injective over the
enveloping algebra of `W`. -/
theorem isAInjective_slot_single (p : ℕ) [Fact p.Prime] [Module (ZMod p) V] (hR : IsSlotwise R)
    (S : Fin e → Prop) [DecidablePred S] (j₀ : Fin e) (hS : ∀ j, S j ↔ j = j₀)
    (x : MonoidAlgebra ℤ G) (hx : IsSlotIdem R x S) (Rj : Representation ℤ G V)
    (hRj : ∀ g w, R g w j₀ = Rj g (w j₀)) (h : IsAInjective Rj Rj ⊤ (fixedSub Rj)) :
    IsAInjective R R (slotSub S ⊔ fixedSub R) (fixedSub R) := by
  classical
  set P := fixedSub R with hPdef
  have hPinv : IsInv R P := isInv_fixedSub R
  have hsingle : ∀ g y, R g (Pi.single j₀ y) = Pi.single j₀ (Rj g y) := by
    intro g y
    funext j
    by_cases hj : j = j₀
    · subst hj
      rw [hRj, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hj, hR g _ 0 j (Pi.single_eq_of_ne hj y), map_zero, Pi.zero_apply]
  have hsS : ∀ y : V, (Pi.single j₀ y : Fin e → V) ∈ slotSub S := fun y j hj => by
    rw [Pi.single_eq_of_ne fun h => hj ((hS j).2 h)]
  have hiso : IsoAdd Rj ⊤ (fixedSub Rj) R (slotSub S ⊔ P) P := by
    refine ⟨AddMonoidHom.single (fun _ : Fin e => V) j₀, ⟨fun y _ =>
      AddSubgroup.mem_sup_left (hsS y), fun y hy g => ?_, fun g y _ => ?_⟩, fun y _ hy => ?_,
      fun w hw => ?_⟩
    · change R g (Pi.single j₀ y) = Pi.single j₀ y
      rw [hsingle, hy g]
    · change Pi.single j₀ (Rj g y) - R g (Pi.single j₀ y) ∈ P
      rw [hsingle, sub_self]
      exact P.zero_mem
    · intro g
      have := congrFun (hy g) j₀
      change R g (Pi.single j₀ y : Fin e → V) j₀ = (Pi.single j₀ y : Fin e → V) j₀ at this
      rwa [hsingle, Pi.single_eq_same, Pi.single_eq_same] at this
    · obtain ⟨s, hs, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hw
      refine ⟨s j₀, AddSubgroup.mem_top _, ?_⟩
      have hs' : (Pi.single j₀ (s j₀) : Fin e → V) = s := by
        funext j
        by_cases hj : j = j₀
        · subst hj; rw [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hj, hs j fun h => hj ((hS j).1 h)]
      change Pi.single j₀ (s j₀) - (s + q) ∈ P
      rw [hs']
      simpa using P.neg_mem hq
  have h₁ := isAInjective_of_isoAdd p hPinv (fun _ _ _ => AddSubgroup.mem_top _) hiso h
  have he : R.asAlgebraHom (x * x) = R.asAlgebraHom x := by
    refine LinearMap.ext fun w => ?_
    rw [map_mul, mul_apply_eq_comp, hx, hx, projS_of_mem (projS_mem S w)]
  have hec : ∀ g, R.asAlgebraHom (x * MonoidAlgebra.of ℤ G g) =
      R.asAlgebraHom (MonoidAlgebra.of ℤ G g * x) := by
    intro g
    refine LinearMap.ext fun w => ?_
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hx, hx,
      hR.projS_comm S]
  -- the slot `j₀` of `x' · w`
  have hslot : ∀ x' w, R.asAlgebraHom x' w j₀ = Rj.asAlgebraHom x' (w j₀) := by
    intro x' w
    induction x' using MonoidAlgebra.induction_on generalizing w with
    | of g => rw [Representation.asAlgebraHom_of, Representation.asAlgebraHom_of, hRj]
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, Pi.add_apply]
      rw [ha, hb]
    | smul r a ha =>
      simp only [map_zsmul, LinearMap.smul_apply, Pi.smul_apply]
      rw [ha]
  refine W20CogenSU.isAInjective_of_block R Rj R _ P x he hec (fun x' hx' => ?_)
    (fun w hw => ?_) h₁
  · refine LinearMap.ext fun w => ?_
    rw [map_mul, mul_apply_eq_comp, hx, LinearMap.zero_apply]
    funext j
    by_cases hj : j = j₀
    · subst hj
      rw [hslot, hx', LinearMap.zero_apply, Pi.zero_apply]
    · exact hR.asAlg_zero x' _ j (by rw [projS_apply, ite_eq_right fun h => hj ((hS j).1 h)])
  · obtain ⟨s, hs, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hw
    rw [hx, map_add, projS_of_mem hs]
    have := P.sub_mem (hR.projS_fixed S hq) hq
    convert this using 1
    abel

end Slots

end GroupIso.W21CogenSU
