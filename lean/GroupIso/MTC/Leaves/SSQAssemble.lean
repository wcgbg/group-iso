import GroupIso.MTC.Leaves.SSQGlueSpec

/-!
# The semisimple step of `lem:semisimple-quotient`: assembly

`lem:semisimple-quotient`. `ssqStep_spec`: if the computation in coordinates (`StarQInst`) is correct,
then `ssqStep` solves the semisimple step: the involution `τ` induced on `F/J` takes the listed
values (`toStarQ`), the instance in coordinates is valid, and the answers lift to `F`
(`lem:semisimple-quotient`), where units of `F/J` lift to units of `F` because `J` is nilpotent.
-/

namespace GroupIso.MTC.Leaves

open Matrix GroupIso.FqLA

theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hR⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hR⟩

theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hR⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

/-- **The semisimple step from the computation in coordinates.** -/
theorem ssqStep_spec_g {core : StarQInst → StarQOut} (x : SSQInst) (Q : AlgInst.QuotOut)
    (hF : x.field.Valid) (hv : x.ValidOver x.field.dec x.field.p x.field.deg)
    (hQ : QuotOK x Q)
    (hcore : W8ClOdd.SValid (toStarQ x Q) → (toStarQ x Q).Spec (core (toStarQ x Q))) :
    x.SpecFq (ssqStep core (x, Q)) := by
  classical
  obtain ⟨hQ1, hQa, hQfield, hQlen, hQwf, π, himg, hπ1, hπmul, hπsurj, hπker⟩ := hQ
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  -- the entries of the images
  have hwf : ∀ img ∈ Q.2.2, ∀ j : Fin Q.t, ∀ row ∈ img.getD j [], ∀ e ∈ row,
      e.length ≤ (Q.field x.field.p j).deg := by
    intro img himg' j row hrow e he
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem himg'
    have := hQwf b hb j
    rw [List.getD_eq_getElem _ _ hb] at this
    exact ((this.2 row hrow).2 e he).1.le
  have hL := length_restrictBasis x.field x.n x.basis
  -- the images span the algebra additively
  have hspan : ∀ z : Q.Target x.field.p, ∃ c : Fin Q.2.2.length → ℕ,
      ∑ l, c l • Q.image x.field.p l = z := by
    intro z
    obtain ⟨w, hwF, rfl⟩ := hπsurj z
    obtain ⟨c, hc⟩ := exists_sum_cE hF hv hwF
    let c' : ℕ → ℕ := fun s => if h : s < (restrictBasis x.field x.n x.basis).length then
      (c ⟨s, h⟩).val else 0
    refine ⟨fun l => c' l, ?_⟩
    rw [← pi_sum_cE himg hQlen c', sum_fin_eq_sum_range (hQlen.trans hL.symm)
      (fun s => c' s • cE x s), ← hc]
    refine congrArg π (Finset.sum_congr rfl fun s _ => ?_)
    simp only [c', dite_eq_left s.isLt]
    rw [← Nat.cast_smul_eq_nsmul (ZMod x.field.p), ZMod.natCast_zmod_val]
  -- the involution induced on `F/J`
  obtain ⟨τ, hτ1, hτmul, hτinv, hτπ⟩ := exists_tau hπ1 hπmul hπsurj hπker
  set y := toStarQ x Q with hy
  have hdecT : ∀ Z : List FMat, y.decT Z = QO.decT Q x.field.p Z := fun _ => rfl
  have hInv : y.InvOK τ := by
    refine ⟨fun l hl => ?_, hτ1, hτmul, hτinv⟩
    have hl' : l < x.basis.length * x.field.deg := hQlen ▸ hl
    obtain ⟨h1, h2⟩ := div_mod_lt hl'
    have hst := getD_flatMap_range x.field.deg
      (fun b k => piOf x.field x.n x.basis Q (starPairL x.n b) k) ([], []) [] x.basis _ _ h1 h2
    rw [Nat.div_add_mod'] at hst
    have hsF : decPair x.field.dec x.n (starPairL x.n (x.basis.getD (l / x.field.deg) ([], []))) ∈
        x.F x.field.dec := by
      rw [decPair_starPairL]
      exact estar_mem_FAlg (decPair_basis_mem hv _)
    show τ (Q.image x.field.p l) = y.decT ((starsOf x.field x.n x.basis Q).getD l [])
    rw [starsOf, hst, hdecT, decT_piOf hF hv hQfield hQlen hwf himg hsF, ← pi_cE himg hl',
      hτπ _ (cE_mem hv l), decPair_starPairL]
    exact congrArg π ((estar x.n x.field.K).toLin.map_smul _ _)
  -- `h̄ = π(h)`
  have hhE : y.decT y.h = π (x.hE x.field.dec) := by
    rw [hdecT]
    show QO.decT Q x.field.p (piOf x.field x.n x.basis Q x.h 0) = _
    rw [decT_piOf hF hv hQfield hQlen hwf himg hv.h_mem, pow_zero, one_smul]
    rfl
  obtain ⟨hU, hUeq⟩ := hv.h_unit
  have hyv : W8ClOdd.SValid y := by
    refine ⟨hF.prime, hQ1, hQa, hQfield, fun z => hspan z, τ, hInv, ?_, ?_⟩
    · rw [hhE, ← hUeq]
      exact isUnit_pi hπ1 hπmul hF (hUeq ▸ hv.h_mem)
    · rw [hhE]
      exact (hτπ _ hv.h_mem).trans (congrArg π hv.h_sym)
  obtain ⟨hsol, us₀, hus₀, husU₀, husGen₀⟩ := hcore hyv τ hInv
  -- the same, typed in `∏_j Mat(a_j, K_j)` of `Q`
  let us : List (Q.Target x.field.p)ˣ := us₀
  have hus : List.Forall₂ (fun (l : List FMat) (u : (Q.Target x.field.p)ˣ) =>
      QO.decT Q x.field.p l = u) (core y).2 us := hus₀
  have husU : ∀ u ∈ us, τ u * u = 1 := husU₀
  have husGen : ∀ u : (Q.Target x.field.p)ˣ, τ u * u = 1 →
      u ∈ Subgroup.closure {v | v ∈ us} := husGen₀
  have hlift := liftT_spec hF hv hQfield hQlen himg hspan
  have hJ : ∀ a ∈ x.F x.field.dec, ∀ b ∈ x.F x.field.dec, π a = π b → a - b ∈ x.J x.field.dec :=
    fun a ha b hb hab => (hπker _ (sub_mem ha hb)).1 (by rw [map_sub, hab, sub_self])
  have hstarF : ∀ a ∈ x.F x.field.dec, estar x.n x.field.K a * a ∈ x.F x.field.dec :=
    fun a ha => (x.F x.field.dec).mul_mem (estar_mem_FAlg ha) ha
  have hπstar : ∀ a ∈ x.F x.field.dec,
      π (estar x.n x.field.K a * a) = τ (π a) * π a := fun a ha => by
    rw [hπmul _ (estar_mem_FAlg ha) _ ha, hτπ _ ha]
  refine ⟨?_, ?_⟩
  · -- the solution
    show (match ((core y).1.map (liftT x.field x.n x.basis Q)) with
      | none => _ | some w => _)
    cases hout : (core y).1 with
    | none =>
      rw [hout] at hsol
      rintro ⟨u, huF, huJ⟩
      obtain ⟨v, hv'⟩ := isUnit_pi hπ1 hπmul hF huF
      refine hsol ⟨v, ?_⟩
      rw [hv', hhE]
      refine (hπstar _ huF).symm.trans ?_
      have := (hπker _ (sub_mem (hstarF _ huF) hv.h_mem)).2 huJ
      rwa [map_sub, sub_eq_zero] at this
    | some w =>
      rw [hout] at hsol
      obtain ⟨hwU, hweq⟩ := hsol
      obtain ⟨hlF, hlπ⟩ := hlift w
      obtain ⟨u, hu, -⟩ := unit_of_pi hπ1 hπmul hπsurj hπker hlF (by rw [hlπ]; exact hwU)
      refine ⟨u, hu, hu ▸ hlF, ?_⟩
      rw [hu]
      refine hJ _ (hstarF _ hlF) _ hv.h_mem ?_
      rw [hπstar _ hlF, hlπ, ← hhE]
      exact hweq
  · -- the generators
    have hmemU : ∀ l ∈ (core y).2, IsUnit (π (decPair x.field.dec x.n
        (liftT x.field x.n x.basis Q l))) := by
      intro l hl
      obtain ⟨u, hu, hlu⟩ := forall₂_exists_left hus hl
      rw [(hlift l).2, hlu]
      exact u.isUnit
    let liftU : List FMat → (E x.n x.field.K)ˣ := fun l =>
      if h : IsUnit (π (decPair x.field.dec x.n (liftT x.field x.n x.basis Q l))) then
        Classical.choose (unit_of_pi hπ1 hπmul hπsurj hπker (hlift l).1 h) else 1
    have hliftU : ∀ l ∈ (core y).2,
        ((liftU l : (E x.n x.field.K)ˣ) : E x.n x.field.K) =
          decPair x.field.dec x.n (liftT x.field x.n x.basis Q l) ∧
        (((liftU l)⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ x.F x.field.dec := by
      intro l hl
      simp only [liftU, dite_eq_left (hmemU l hl)]
      exact Classical.choose_spec (unit_of_pi hπ1 hπmul hπsurj hπker (hlift l).1 (hmemU l hl))
    refine ⟨(core y).2.map liftU, ?_, ?_, ?_⟩
    · show List.Forall₂ _ ((core y).2.map (liftT x.field x.n x.basis Q)) _
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun l hl => (hliftU l hl).1.symm
    · intro u hu
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
      obtain ⟨huval, -⟩ := hliftU l hl
      have hlF := (hlift l).1
      rw [huval]
      refine ⟨hlF, ?_⟩
      obtain ⟨v, hv'', hlv⟩ := forall₂_exists_left hus hl
      refine (hπker _ (sub_mem (hstarF _ hlF) (x.F x.field.dec).one_mem)).1 ?_
      rw [map_sub, hπstar _ hlF, (hlift l).2, hlv, husU v hv'', hπ1, sub_self]
    · intro g hgF hgJ
      obtain ⟨v, hv'⟩ := isUnit_pi hπ1 hπmul hF hgF
      have hvU : τ v * v = 1 := by
        rw [hv', ← hπstar _ hgF, ← hπ1]
        have := (hπker _ (sub_mem (hstarF _ hgF) (x.F x.field.dec).one_mem)).2 hgJ
        rwa [map_sub, sub_eq_zero] at this
      -- every element of the closure of the `us` lifts to the closure of the lifts
      have key : ∀ v ∈ Subgroup.closure {v | v ∈ us}, ∃ w ∈ Subgroup.closure
          {u | u ∈ (core y).2.map liftU},
          ((w : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ x.F x.field.dec ∧
          ((w⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ x.F x.field.dec ∧
          π w = (v : Q.Target x.field.p) := by
        intro v hv
        induction hv using Subgroup.closure_induction with
        | mem v hv =>
          obtain ⟨l, hl, hlv⟩ := forall₂_exists_right hus hv
          obtain ⟨h1, h2⟩ := hliftU l hl
          refine ⟨liftU l, Subgroup.subset_closure (List.mem_map_of_mem hl), h1 ▸ (hlift l).1,
            h2, ?_⟩
          rw [h1, (hlift l).2, hlv]
        | one => exact ⟨1, Subgroup.one_mem _, (x.F x.field.dec).one_mem,
            by simp [(x.F x.field.dec).one_mem], by simp [hπ1]⟩
        | mul a b _ _ iha ihb =>
          obtain ⟨wa, hwa, hwaF, hwaI, hπa⟩ := iha
          obtain ⟨wb, hwb, hwbF, hwbI, hπb⟩ := ihb
          refine ⟨wa * wb, Subgroup.mul_mem _ hwa hwb, ?_, ?_, ?_⟩
          · rw [Units.val_mul]; exact (x.F x.field.dec).mul_mem hwaF hwbF
          · rw [_root_.mul_inv_rev, Units.val_mul]; exact (x.F x.field.dec).mul_mem hwbI hwaI
          · rw [Units.val_mul, hπmul _ hwaF _ hwbF, hπa, hπb, Units.val_mul]
        | inv a _ iha =>
          obtain ⟨wa, hwa, hwaF, hwaI, hπa⟩ := iha
          refine ⟨wa⁻¹, Subgroup.inv_mem _ hwa, hwaI, by simpa using hwaF, ?_⟩
          have h1 : π ((wa⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) *
              (a : Q.Target x.field.p) = 1 := by
            rw [← hπa, ← hπmul _ hwaI _ hwaF, Units.inv_mul, hπ1]
          calc π ((wa⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K)
              = π ((wa⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) * (a : Q.Target x.field.p) *
                  ((a⁻¹ : (Q.Target x.field.p)ˣ) : Q.Target x.field.p) := by
                rw [mul_assoc, Units.mul_inv, mul_one]
            _ = ((a⁻¹ : (Q.Target x.field.p)ˣ) : Q.Target x.field.p) := by rw [h1, one_mul]
      obtain ⟨w, hw, hwF, -, hπw⟩ := key v (husGen v hvU)
      exact ⟨w, hw, hJ _ hgF _ hwF (by rw [hπw, hv'])⟩

/-- **The semisimple step from the computation in coordinates** (characteristic two). -/
theorem ssqStep_spec {core : StarQInst → StarQOut}
    (hcore : ∀ y : StarQInst, y.Valid → y.Spec (core y)) (x : SSQInst) (Q : AlgInst.QuotOut)
    (hx : x.ValidFq) (hQ : QuotOK x Q) : x.SpecFq (ssqStep core (x, Q)) :=
  ssqStep_spec_g x Q hx.1 hx.2.2 hQ fun hy => hcore _ ⟨hx.2.1, hy.2⟩

end GroupIso.MTC.Leaves
