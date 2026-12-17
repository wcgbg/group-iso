import GroupIso.Classical.Alg.Cogen.W21SU.SlotIdem
import GroupIso.Classical.Alg.Cogen.W21SU.SemiInj
import GroupIso.Classical.Alg.Cogen.W20SU.ResSS

/-!
# The twisted block of the standard model is injective, and the assembly of the injectivity

A helper for `W21CogenSU.su_std_models` (`family:combined-characteristic-two-action`: the distinct-twist products are
absolutely irreducible and scalar restriction preserves semisimplicity; `family:binary-images`: the
block decomposition of the enveloping algebra), namespace `GroupIso.W21CogenSU`.

The slot `j` of the standard model is `V ⊗ V^{[j]}` (`slotRep`). For `j ≢ 0 (mod f)` it is
absolutely irreducible over `K`, hence semisimple over `F_2` (`isSSRep_of_full`, from
`W20CogenSU.exists_relCompl`), and the twisted slots together form a semisimple module
(`famRep`, `isSSRep_pi`). With the slot projection of `exists_slotIdem_Tw` this makes the twisted
part of `E/E^G` injective over the enveloping algebra (`tw_isAInjective`). With the square slot
(`sqG_isAInjective`) and the projections of `SlotIdem.lean`, the injectivity of `E/E^G` follows from
that of the adjoint slot `j = f` (`std_isAInjective_of_adj`).

All proved; the cited inputs are those of `SlotIdem.lean` and `family_su_square`.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

section Fam

variable {G V : Type*} [Group G] [AddCommGroup V]

/-- The coordinatewise representation on `ι → V` of a family of representations on `V`. -/
noncomputable def famRep {ι : Type*} (R : ι → Representation ℤ G V) :
    Representation ℤ G (ι → V) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun w i => R i g (w i)
      map_zero' := by funext i; simp
      map_add' := fun w w' => by funext i; simp }
  map_one' := by refine LinearMap.ext fun w => ?_; funext i; simp
  map_mul' g h := by refine LinearMap.ext fun w => ?_; funext i; simp

theorem famRep_apply {ι : Type*} (R : ι → Representation ℤ G V) (g : G) (w : ι → V) (i : ι) :
    famRep R g w i = R i g (w i) := rfl

/-- **The restriction of scalars of an absolutely irreducible representation is semisimple.** -/
theorem isSSRep_of_full {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [Finite W]
    (ρK : Representation K G W) (hfull : envAlg ρK = ⊤) (hne : (⊥ : Submodule K W) ≠ ⊤) :
    IsSSRep (toIntRep ρK) := by
  have hs : IsSimpleSubquot ρK ⊤ ⊥ := ⟨bot_lt_iff_ne_bot.2 hne.symm, fun _ _ _ => trivial,
    fun g x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero],
    fun X _ _ hX => W20CogenSL.inv_eq_bot_or_top hfull X hX⟩
  intro X hX
  obtain ⟨C, hC, -, -, h1, h2⟩ := W20CogenSU.exists_relCompl ρK hs X hX
    (by rw [Submodule.bot_toAddSubgroup]; exact bot_le) (by rw [Submodule.top_toAddSubgroup]; exact le_top)
  refine ⟨C, hC, ?_, ?_⟩
  · rw [h1, Submodule.bot_toAddSubgroup]
  · rw [h2, Submodule.top_toAddSubgroup]

end Fam

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} {σ : K ≃+* K}
  {H : Matrix (Fin n) (Fin n) K} {G : Type} [Group G]

local notation "UF" => ClForm.unitary σ H

variable (ρ : G →* GL (Fin n) K)

/-- The slot `j` of the standard model, `V ⊗ V^{[j]}`, over `K`. -/
noncomputable abbrev slotRepK (j : ℕ) : Representation K G (Matrix (Fin n) (Fin n) K) :=
  Cited.matPairRep ρ ((twistHom 2 n j).comp ρ)

/-- The slot `j` of the standard model, `V ⊗ V^{[j]}`, over `ℤ`. -/
noncomputable abbrev slotRep (j : ℕ) : Representation ℤ G (Matrix (Fin n) (Fin n) K) :=
  toIntRep (slotRepK ρ j)

omit [Fintype K] in
theorem stdRep_slot {e : ℕ} (g : G) (w : Fin e → Matrix (Fin n) (Fin n) K) (j : Fin e) :
    stdRep 2 ρ e g w j = slotRep ρ j g (w j) := rfl

omit [Fintype K] in
theorem stdRep_slotwise {e : ℕ} : IsSlotwise (stdRep 2 ρ e) := by
  intro g w w' j h
  rw [stdRep_slot, stdRep_slot, h]

/-- The twisted slots are absolutely irreducible. -/
theorem slotRepK_full (hV : (UF).Valid) (hS : (UF).Stable) (hρ : ∀ g, ρ g ∈ suG σ H)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) {e f : ℕ} (he : Fintype.card K = 2 ^ e)
    (hef : e = 2 * f) {j : ℕ} (hj : j % f ≠ 0) : envAlg (slotRepK ρ j) = ⊤ := by
  have hlog : Nat.log 2 (Fintype.card K) = 2 * f := by rw [he, Nat.log_pow (by norm_num), hef]
  let ρ' : G →* (UF).derived := ρ.codRestrict _ hρ
  have hρ' : Function.Surjective ρ' := by
    rintro ⟨h, hh⟩
    obtain ⟨g, hg⟩ := hρs h hh
    exact ⟨g, Subtype.ext hg⟩
  have hfull := pairD_full hV hS hlog (i := 0) (k := j) (σ := σ) (H := H)
    (by intro h; apply hj; have : 0 % f = j % f := h; rw [← this, Nat.zero_mod])
  have heq : slotRepK ρ j = (pairD σ H 0 j).comp ρ' := by
    refine MonoidHom.ext fun g => LinearMap.ext fun Y => ?_
    change (ρ g : Matrix (Fin n) (Fin n) K) * Y * ((twistHom 2 n j (ρ g) : GL (Fin n) K) :
        Matrix (Fin n) (Fin n) K)ᵀ = ((twistHom 2 n 0 (ρ g) : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K) * Y * ((twistHom 2 n j (ρ g) : GL (Fin n) K) :
            Matrix (Fin n) (Fin n) K)ᵀ
    rw [W20CogenSL.twistHom_zero]
  rw [heq, ← hfull, envAlg, envAlg, MonoidHom.coe_comp, hρ'.range_comp]

/-- **The twisted part of `E/E^G` is injective over the enveloping algebra.** -/
theorem tw_isAInjective (hV : (UF).Valid) (hS : (UF).Stable) (hρ : ∀ g, ρ g ∈ suG σ H)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) {e : ℕ} (he : Fintype.card K = 2 ^ e)
    (T : Fin e → Prop) (hT : ∀ j, T j → (j : ℕ) % (e / 2) ≠ 0) :
    IsAInjective (stdRep 2 ρ e) (stdRep 2 ρ e) (slotSub T ⊔ fixedSub (stdRep 2 ρ e))
      (fixedSub (stdRep 2 ρ e)) := by
  classical
  obtain ⟨f, hef, hf1, -, -⟩ := unitary_data hV he
  have hfe : e / 2 = f := by omega
  have hn : 64 ≤ n := hS.1
  set R := stdRep 2 ρ e with hRdef
  set P := fixedSub R with hPdef
  set tw : Fin e → Prop := fun j => (j : ℕ) % (e / 2) ≠ 0 with htwdef
  obtain ⟨x, hx⟩ := exists_slotIdem_Tw hV hS he ρ hρs
  have hR : IsSlotwise R := stdRep_slotwise ρ
  have he' : R.asAlgebraHom (x * x) = R.asAlgebraHom x := by
    refine LinearMap.ext fun w => ?_
    rw [map_mul, mul_apply_eq_comp, hx, hx, projS_of_mem (projS_mem tw w)]
  have hec : ∀ g, R.asAlgebraHom (x * MonoidAlgebra.of ℤ G g) =
      R.asAlgebraHom (MonoidAlgebra.of ℤ G g * x) := by
    intro g
    refine LinearMap.ext fun w => ?_
    rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hx, hx, hR.projS_comm tw]
  let Rt : Representation ℤ G ({j : Fin e // tw j} → Matrix (Fin n) (Fin n) K) :=
    famRep fun j => slotRep ρ (j.1 : ℕ)
  have hss : IsSSRep Rt := isSSRep_pi Rt _ (fun _ _ _ => rfl) fun j =>
    isSSRep_of_full (slotRepK ρ (j.1 : ℕ))
      (slotRepK_full ρ hV hS hρ hρs he hef (hfe ▸ j.2))
      (fun h => by
        have : (1 : Matrix (Fin n) (Fin n) K) ∈ (⊥ : Submodule K _) := h ▸ Submodule.mem_top
        rw [Submodule.mem_bot] at this
        exact one_ne_zero (congrFun (congrFun this ⟨0, by omega⟩) ⟨0, by omega⟩))
  refine W20CogenSU.isAInjective_of_block R Rt R _ P x he' hec (fun x' hx' => ?_)
    (fun w hw => ?_) (isAInjective_of_ss Rt hss R _ P)
  · refine LinearMap.ext fun w => ?_
    rw [map_mul, mul_apply_eq_comp, hx, LinearMap.zero_apply]
    funext j
    by_cases hj : tw j
    · have h1 := asAlg_pi R (fun j : Fin e => slotRep ρ (j : ℕ)) (fun _ _ _ => rfl) x'
        (projS tw w) j
      have h2 := asAlg_pi Rt (fun j : {j : Fin e // tw j} => slotRep ρ (j.1 : ℕ))
        (fun _ _ _ => rfl) x' (fun i => projS tw w i.1) ⟨j, hj⟩
      rw [hx', LinearMap.zero_apply] at h2
      rw [h1, Pi.zero_apply]
      exact h2.symm.trans rfl
    · exact hR.asAlg_zero x' _ j (by rw [projS_apply, ite_eq_right hj])
  · obtain ⟨s, hs, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hw
    rw [hx, map_add]
    have hs' : projS tw s = s := by
      funext j
      by_cases hj : tw j
      · rw [projS_apply, ite_eq_left hj]
      · rw [projS_apply, ite_eq_right hj, hs j fun h => hj (hT j h)]
    rw [hs']
    have := P.sub_mem (hR.projS_fixed tw hq) hq
    convert this using 1
    abel

/-- **Injectivity of `E/E^G` from the injectivity of the adjoint slot.** -/
theorem std_isAInjective_of_adj (hV : (UF).Valid) (hS : (UF).Stable) (hρ : ∀ g, ρ g ∈ suG σ H)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) {e : ℕ} (he : Fintype.card K = 2 ^ e)
    (hadj : IsAInjective (slotRep ρ (e / 2)) (slotRep ρ (e / 2)) ⊤
      (fixedSub (slotRep ρ (e / 2)))) :
    IsAInjective (stdRep 2 ρ e) (stdRep 2 ρ e) ⊤ (fixedSub (stdRep 2 ρ e)) := by
  classical
  obtain ⟨f, hef, hf1, -, -⟩ := unitary_data hV he
  have hfe : e / 2 = f := by omega
  have he0 : 0 < e := by omega
  set R := stdRep 2 ρ e with hRdef
  set P := fixedSub R with hPdef
  have hR : IsSlotwise R := stdRep_slotwise ρ
  let _ : Module (ZMod 2) K := (ZMod.algebra K 2).toModule
  obtain ⟨x₀, hx₀⟩ := exists_slotIdem_T hV hS he ρ hρs
  obtain ⟨x₁, hx₁⟩ := exists_slotIdem_Tw hV hS he ρ hρs
  obtain ⟨x₂, hx₂⟩ := exists_slotIdem_A hV hS he ρ hρs
  have htop : slotSub (V := Matrix (Fin n) (Fin n) K) (fun _ : Fin e => True) ⊔ P = ⊤ :=
    eq_top_iff.2 fun w _ => AddSubgroup.mem_sup_left fun j hj => absurd trivial hj
  have hsl : ∀ (A B : Fin e → Prop), (∀ j, A j ↔ B j) →
      slotSub (V := Matrix (Fin n) (Fin n) K) A = slotSub B := by
    intro A B hAB
    ext w
    exact ⟨fun h j hj => h j fun h' => hj ((hAB j).1 h'),
      fun h j hj => h j fun h' => hj ((hAB j).2 h')⟩
  -- the square slot
  have hsq : IsAInjective R R (slotSub (fun j => True ∧ (j : ℕ) = 0) ⊔ P) P := by
    rw [hsl _ (fun j : Fin e => (j : ℕ) = 0) (fun j => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)]
    refine isAInjective_slot_single 2 hR _ ⟨0, he0⟩
      (fun j => (Fin.ext_iff (a := j) (b := ⟨0, he0⟩)).symm) x₀ hx₀ (sqG ρ)
      (fun g w => ?_) (sqG_isAInjective hV hS ρ hρ hρs)
    rw [stdRep_slot]
    change (ρ g : Matrix (Fin n) (Fin n) K) * w ⟨0, he0⟩ *
        ((twistHom 2 n 0 (ρ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [W20CogenSL.twistHom_zero]
    rfl
  -- the adjoint slot
  have hA : IsAInjective R R
      (slotSub (fun j => (True ∧ ¬(j : ℕ) = 0) ∧ ¬(j : ℕ) % (e / 2) ≠ 0) ⊔ P) P := by
    have hiff : ∀ j : Fin e, ((True ∧ ¬(j : ℕ) = 0) ∧ ¬(j : ℕ) % (e / 2) ≠ 0) ↔
        (j : ℕ) = e / 2 := by
      intro j
      rw [hfe]
      have hj := j.2
      constructor
      · rintro ⟨⟨-, hj0⟩, hjf⟩
        push Not at hjf
        have h2 := Nat.mod_add_div (j : ℕ) f
        have h3 : (j : ℕ) / f < 2 := Nat.div_lt_of_lt_mul (by omega)
        generalize (j : ℕ) / f = c at *
        rw [hjf] at h2
        interval_cases c <;> omega
      · intro h
        refine ⟨⟨trivial, by omega⟩, ?_⟩
        rw [h, Nat.mod_self]
        exact fun h' => h' rfl
    rw [hsl _ (fun j : Fin e => (j : ℕ) = e / 2) hiff]
    exact isAInjective_slot_single 2 hR _ ⟨e / 2, by omega⟩
      (fun j => (Fin.ext_iff (a := j) (b := ⟨e / 2, by omega⟩)).symm) x₂ hx₂
      (slotRep ρ (e / 2)) (fun g w => rfl) hadj
  -- the twisted slots
  have htw : IsAInjective R R
      (slotSub (fun j => (True ∧ ¬(j : ℕ) = 0) ∧ (j : ℕ) % (e / 2) ≠ 0) ⊔ P) P :=
    tw_isAInjective ρ hV hS hρ hρs he _ fun j h => h.2
  have hrest := isAInjective_slot_split hR (fun j => True ∧ ¬(j : ℕ) = 0)
    (fun j => (j : ℕ) % (e / 2) ≠ 0) x₁ hx₁ htw hA
  have hall := isAInjective_slot_split hR (fun _ => True) (fun j => (j : ℕ) = 0) x₀ hx₀ hsq hrest
  rwa [htop] at hall

end GroupIso.W21CogenSU
