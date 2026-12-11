import GroupIso.Classical.Alg.Cogen.W21SU.KSep

/-!
# Slot projections of the standard model in the group algebra

A helper for `W21CogenSU.su_std_models` (`family:binary-images`: the square, adjoint and twisted
blocks separate in the prime-field enveloping algebra), namespace `GroupIso.W21CogenSU`.

For `G` mapping onto a stable `SU(σ, H)` in characteristic two, `|K| = 2^e = 2^{2f}`, some
elements of `ℤ[G]` act on the standard model `⊕_{j < e} V ⊗ V^{[j]}` as the projections onto
the square slot `j = 0` (`exists_slotIdem_T`), onto the twisted slots `j ≢ 0 (mod f)`
(`exists_slotIdem_Tw`), and onto the adjoint slot `j = f` (`exists_slotIdem_A`). They come from
the separating elements of `KSep.lean` by the trace descent `exists_slotIdem_of_sep`.

All proved; the cited inputs are those of `KSep.lean`.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} {σ : K ≃+* K}
  {H : Matrix (Fin n) (Fin n) K}

local notation "UF" => ClForm.unitary σ H

omit [CharP K 2] in
theorem frM_mod {e : ℕ} (he : Fintype.card K = 2 ^ e) [CharP K 2] (i : ℕ)
    (M : Matrix (Fin n) (Fin n) K) :
    M.map (W20CogenSL.fr (p := 2) i) = M.map (W20CogenSL.fr (p := 2) (i % e)) := by
  ext a b
  simp only [map_apply]
  exact W20CogenSL.fr_mod he i _

theorem asAlg_pairD_mod {e : ℕ} (he : Fintype.card K = 2 ^ e) (z : MonoidAlgebra K (UF).derived)
    (i k : ℕ) (Y : Matrix (Fin n) (Fin n) K) :
    (pairD σ H i k).asAlgebraHom z Y = (pairD σ H (i % e) (k % e)).asAlgebraHom z Y := by
  rw [asAlg_pairD, asAlg_pairD]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [frM_mod he i, frM_mod he k]

/-- **The projection onto the square slot.** -/
theorem exists_slotIdem_T (hV : (UF).Valid) (hS : (UF).Stable) {e : ℕ}
    (he : Fintype.card K = 2 ^ e) {G : Type} [Group G] (ρ : G →* GL (Fin n) K)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) :
    ∃ x : MonoidAlgebra ℤ G, IsSlotIdem (stdRep 2 ρ e) x (fun j => (j : ℕ) = 0) := by
  classical
  obtain ⟨f, hef, hf1, hlog, hσf⟩ := unitary_data hV he
  have he0 : 0 < e := by omega
  obtain ⟨z, hz1, hz0⟩ := W20CogenSL.exists_sep_family (k := K) (G := (UF).derived)
    (fun _ : Unit => pairD σ H 0 0)
    (fun x : {x : Fin e × Fin e // ¬((x.1 : ℕ) = 0 ∧ (x.2 : ℕ) = 0)} => pairD σ H x.1.1 x.1.2)
    (fun _ x => cd_T hV hS he hef hlog hσf x.1.1.2 x.1.2.2 x.2)
  let κ : ℕ → ℕ → K := fun i k => if i % e = 0 ∧ k % e = 0 then 1 else 0
  have hz : ∀ i k : ℕ, ∀ Y, (pairD σ H i k).asAlgebraHom z Y = κ i k • Y := by
    intro i k Y
    rw [asAlg_pairD_mod he]
    by_cases h : i % e = 0 ∧ k % e = 0
    · simp only [κ, h, and_self, ite_true, one_smul]
      rw [hz1 ()]
      rfl
    · simp only [κ, h, ite_false, zero_smul]
      rw [hz0 ⟨(⟨i % e, Nat.mod_lt _ he0⟩, ⟨k % e, Nat.mod_lt _ he0⟩), h⟩]
      rfl
  refine exists_slotIdem_of_sep ρ hρs he z κ hz 1 _ fun j => ?_
  rw [Finset.sum_eq_single 0]
  · have hj : ((j : ℕ) + (e - 0)) % e = j := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    simp only [κ, one_mul, Nat.sub_zero, Nat.mod_self, true_and]
    rw [show ((j : ℕ) + e) % e = j by rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.2]]
    split_ifs <;> simp
  · intro l hl hl0
    have hle : l < e := Finset.mem_range.1 hl
    have hm : (e - l) % e ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
    simp [κ, hm]
  · intro h
    exact absurd (Finset.mem_range.2 he0) h

/-- `(j + m) ≡ m (mod f)` exactly when `f ∣ j`. -/
theorem add_mod_eq_iff (f j m : ℕ) : (j + m) % f = m % f ↔ j % f = 0 := by
  constructor
  · intro h
    have h1 : j + m ≡ 0 + m [MOD f] := by rw [zero_add]; exact h
    exact Nat.ModEq.add_right_cancel' m h1
  · intro h
    have h1 : j ≡ 0 [MOD f] := h
    have := Nat.ModEq.add_right m h1
    rwa [zero_add] at this

/-- **The projection onto the twisted slots.** -/
theorem exists_slotIdem_Tw (hV : (UF).Valid) (hS : (UF).Stable) {e : ℕ}
    (he : Fintype.card K = 2 ^ e) {G : Type} [Group G] (ρ : G →* GL (Fin n) K)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) :
    ∃ x : MonoidAlgebra ℤ G, IsSlotIdem (stdRep 2 ρ e) x
      (fun j => (j : ℕ) % (e / 2) ≠ 0) := by
  classical
  obtain ⟨f, hef, hf1, hlog, hσf⟩ := unitary_data hV he
  have he0 : 0 < e := by omega
  have hfe : e / 2 = f := by omega
  rw [hfe]
  obtain ⟨z, hz1, hz0⟩ := W20CogenSL.exists_sep_family (k := K) (G := (UF).derived)
    (fun x : {x : Fin e × Fin e // ¬((x.1 : ℕ) % f = (x.2 : ℕ) % f)} => pairD σ H x.1.1 x.1.2)
    (fun x : {x : Fin e × Fin e // (x.1 : ℕ) % f = (x.2 : ℕ) % f} => pairD σ H x.1.1 x.1.2)
    (fun x y => cd_Tw hV hS he hef hlog hσf x.2 y.1.1.2 y.1.2.2 y.2)
  let κ : ℕ → ℕ → K := fun i k => if i % f = k % f then 0 else 1
  have hdvd : f ∣ e := ⟨2, by omega⟩
  have hz : ∀ i k : ℕ, ∀ Y, (pairD σ H i k).asAlgebraHom z Y = κ i k • Y := by
    intro i k Y
    rw [asAlg_pairD_mod he]
    have hi : i % e % f = i % f := Nat.mod_mod_of_dvd i hdvd
    have hk : k % e % f = k % f := Nat.mod_mod_of_dvd k hdvd
    by_cases h : i % f = k % f
    · simp only [κ, h, ite_true, zero_smul]
      rw [hz0 ⟨(⟨i % e, Nat.mod_lt _ he0⟩, ⟨k % e, Nat.mod_lt _ he0⟩), by
        change i % e % f = k % e % f; rw [hi, hk, h]⟩]
      rfl
    · simp only [κ, h, ite_false, one_smul]
      rw [hz1 ⟨(⟨i % e, Nat.mod_lt _ he0⟩, ⟨k % e, Nat.mod_lt _ he0⟩), by
        change ¬i % e % f = k % e % f; rw [hi, hk]; exact h⟩]
      rfl
  let _ := ZMod.algebra K 2
  obtain ⟨μ, hμ⟩ := W20CogenSL.exists_trace_one (p := 2) he he0
  refine exists_slotIdem_of_sep ρ hρs he z κ hz μ _ fun j => ?_
  have hκ : ∀ l, κ (e - l) (j + (e - l)) = if (j : ℕ) % f = 0 then 0 else 1 := by
    intro l
    simp only [κ]
    by_cases hj : (j : ℕ) % f = 0
    · simp only [((add_mod_eq_iff f j (e - l)).2 hj).symm, hj, ite_true]
    · simp only [show ¬(e - l) % f = ((j : ℕ) + (e - l)) % f from
        fun h => hj ((add_mod_eq_iff f j (e - l)).1 h.symm), hj, ite_false]
  simp only [hκ]
  by_cases hj : (j : ℕ) % f = 0
  · simp [hj]
  · simp only [hj, ite_false, mul_one, ne_eq, not_false_eq_true, ite_true]
    rw [← W20CogenSL.cL_trace (p := 2) he, hμ, map_one]

/-- **The projection onto the adjoint slot** `j = f`. -/
theorem exists_slotIdem_A (hV : (UF).Valid) (hS : (UF).Stable) {e : ℕ}
    (he : Fintype.card K = 2 ^ e) {G : Type} [Group G] (ρ : G →* GL (Fin n) K)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) :
    ∃ x : MonoidAlgebra ℤ G, IsSlotIdem (stdRep 2 ρ e) x (fun j => (j : ℕ) = e / 2) := by
  classical
  obtain ⟨f, hef, hf1, hlog, hσf⟩ := unitary_data hV he
  obtain ⟨x₀, hx₀⟩ := exists_slotIdem_T hV hS he ρ hρs
  obtain ⟨x₁, hx₁⟩ := exists_slotIdem_Tw hV hS he ρ hρs
  refine ⟨1 - x₀ - x₁, fun w => ?_⟩
  funext j
  have h0 := congrFun (hx₀ w) j
  have h1 := congrFun (hx₁ w) j
  have e1 : (stdRep 2 ρ e).asAlgebraHom (1 - x₀ - x₁) w j =
      w j - (stdRep 2 ρ e).asAlgebraHom x₀ w j - (stdRep 2 ρ e).asAlgebraHom x₁ w j := by
    simp only [map_sub, map_one, LinearMap.sub_apply, Pi.sub_apply]
    rfl
  rw [e1, h0, h1, projS_apply, projS_apply, projS_apply]
  have hfe : e / 2 = f := by omega
  simp only [hfe]
  have hj := j.2
  by_cases hj0 : (j : ℕ) = 0
  · have : (j : ℕ) ≠ f := by omega
    have hf0 : (0 : ℕ) ≠ f := by omega
    simp [hj0, hf0]
  · by_cases hjf : (j : ℕ) % f = 0
    · have : (j : ℕ) = f := by
        have h2 := Nat.mod_add_div (j : ℕ) f
        have h3 : (j : ℕ) / f < 2 := Nat.div_lt_of_lt_mul (by omega)
        generalize (j : ℕ) / f = c at *
        rw [hjf] at h2
        interval_cases c <;> omega
      rw [this] at hj0 ⊢
      simp [hj0, Nat.mod_self]
    · have : (j : ℕ) ≠ f := by
        intro h; apply hjf; rw [h, Nat.mod_self]
      simp [hj0, hjf, this]

end GroupIso.W21CogenSU
