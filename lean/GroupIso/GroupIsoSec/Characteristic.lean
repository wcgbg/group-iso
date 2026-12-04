import Mathlib

/-!
# Characteristic kernels: the solvable radical and `E(G)`

`group:characteristic-selection` (§9.2, "Characteristic kernels and extension coordinates"; not a numbered
environment) and the terminal case of the proof of `group:main`.

* `srad G`: the solvable radical, the supremum of the normal solvable subgroups. Mathlib has no
  solvable radical. The paper computes it as the product of the solvable normal closures `N_x`
  (`group:characteristic-selection`). For finite `G`: `srad_normal`, `srad_isSolvable`, `le_srad`,
  `srad_characteristic`, and `map_srad` (isomorphisms carry radicals to radicals).
* `dser H n`: the derived series of a subgroup `H`, as subgroups of `G`.
* `lastDer G`: the last nonidentity term `D` of the derived series of `srad G`.
* `eachar G`: `E(G) = {x ∈ D : x^p = 1}`, `p` the least prime dividing `|D|` (`group:characteristic-selection`).

Main results:

* `map_eachar`: isomorphisms carry `E` to `E`; hence `eachar_characteristic`;
* `eachar_ne_bot`, `eachar_elementary`: `E(G)` is nontrivial and elementary abelian when
  `srad G ≠ 1`;
* `srad_eq_bot_iff`: `srad G = 1` exactly when `G` has no nontrivial abelian normal subgroup.
  This is the hypothesis of `GroupIso.Cited.bcq12_isoCoset`.
-/

namespace GroupIso.GroupIsoSec

open Subgroup

variable {G H : Type*} [Group G] [Group H]

/-! ## The solvable radical -/

/-- The join of two normal solvable subgroups is solvable. -/
theorem isSolvable_sup {N M : Subgroup G} [hN : N.Normal] (hNs : Group.IsSolvable N)
    (hMs : Group.IsSolvable M) : Group.IsSolvable ↥(N ⊔ M) := by
  let g : ↥(N ⊔ M) →* G ⧸ N := (QuotientGroup.mk' N).comp (N ⊔ M).subtype
  have hrange : g.range = ((QuotientGroup.mk' N).comp M.subtype).range := by
    ext y
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_left.1 hx
      refine ⟨⟨b, hb⟩, ?_⟩
      simp only [g, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        QuotientGroup.mk'_apply]
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).2 ha, one_mul]
    · rintro ⟨⟨b, hb⟩, rfl⟩
      exact ⟨⟨b, mem_sup_right hb⟩, rfl⟩
  have hQ : Group.IsSolvable g.range := by
    rw [hrange]
    exact Group.isSolvable_of_surjective
      ((QuotientGroup.mk' N).comp M.subtype).rangeRestrict_surjective
  have hker : g.rangeRestrict.ker ≤ (inclusion (le_sup_left : N ≤ N ⊔ M)).range := by
    intro x hx
    rw [MonoidHom.mem_ker, MonoidHom.rangeRestrict] at hx
    have hx' : g x = 1 := congrArg Subtype.val hx
    simp only [g, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx'
    exact ⟨⟨x, hx'⟩, rfl⟩
  exact Group.isSolvable_of_ker_le_range (inclusion (le_sup_left : N ≤ N ⊔ M)) g.rangeRestrict hker

variable (G) in
/-- The solvable radical `srad(G)`: the supremum of the normal solvable subgroups. -/
def srad : Subgroup G := sSup {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}

/-- Every normal solvable subgroup lies in the solvable radical. -/
theorem le_srad {N : Subgroup G} (hN : N.Normal) (hs : Group.IsSolvable N) : N ≤ srad G :=
  le_sSup ⟨hN, hs⟩

instance finite_subgroup [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun K : Subgroup G => (K : Set G)) SetLike.coe_injective

/-- For finite `G`, the solvable radical is itself normal and solvable. -/
theorem srad_mem [Finite G] : (srad G).Normal ∧ Group.IsSolvable (srad G) := by
  set S := {N : Subgroup G | N.Normal ∧ Group.IsSolvable N}
  have hne : S.Nonempty := ⟨⊥, inferInstance, inferInstance⟩
  obtain ⟨N, hN, hmax⟩ := S.toFinite.exists_maximal hne
  have hsup : srad G = N := by
    apply le_antisymm _ (le_sSup hN)
    refine sSup_le fun M hM => ?_
    have := hN.1
    have := hM.1
    have hNM : N ⊔ M ∈ S := ⟨inferInstance, isSolvable_sup hN.2 hM.2⟩
    have := hmax hNM le_sup_left
    exact le_sup_right.trans this
  rw [hsup]; exact hN

theorem srad_normal [Finite G] : (srad G).Normal := srad_mem.1

theorem srad_isSolvable [Finite G] : Group.IsSolvable (srad G) := srad_mem.2

theorem map_srad_le (e : G ≃* H) : (srad G).map e.toMonoidHom ≤ srad H := by
  rw [Subgroup.map_le_iff_le_comap]
  refine sSup_le fun N hN => ?_
  rw [← Subgroup.map_le_iff_le_comap]
  refine le_srad (hN.1.map _ e.surjective) ?_
  have := hN.2
  exact Group.isSolvable_of_surjective
    (f := (N.equivMapOfInjective e.toMonoidHom e.injective).toMonoidHom) (MulEquiv.surjective _)

/-- Isomorphisms carry solvable radicals to solvable radicals. -/
theorem map_srad (e : G ≃* H) : (srad G).map e.toMonoidHom = srad H := by
  refine le_antisymm (map_srad_le e) ?_
  have h2 := map_srad_le e.symm
  intro x hx
  refine ⟨e.symm x, h2 ⟨x, hx, rfl⟩, by simp⟩

theorem srad_characteristic : (srad G).Characteristic :=
  characteristic_iff_map_eq.2 fun φ => map_srad φ

/-! ## Derived series of a subgroup -/

/-- The derived series of a subgroup `K`, as subgroups of `G`. -/
def dser (K : Subgroup G) : ℕ → Subgroup G
  | 0 => K
  | n + 1 => ⁅dser K n, dser K n⁆

theorem map_subtype_derivedSeries (K : Subgroup G) (n : ℕ) :
    (Subgroup.derivedSeries K n).map K.subtype = dser K n := by
  induction n with
  | zero =>
    show (Subgroup.derivedSeries K 0).map K.subtype = K
    rw [Subgroup.derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  | succ n ih => rw [Subgroup.derivedSeries_succ, map_commutator, ih]; rfl

theorem map_dser (e : G ≃* H) (K : Subgroup G) (n : ℕ) :
    (dser K n).map e.toMonoidHom = dser (K.map e.toMonoidHom) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [dser, map_commutator, ih]; rfl

theorem exists_dser_eq_bot (K : Subgroup G) [hK : Group.IsSolvable K] : ∃ n, dser K n = ⊥ := by
  obtain ⟨n, hn⟩ := hK.solvable
  exact ⟨n, by rw [← map_subtype_derivedSeries, hn, Subgroup.map_bot]⟩

/-! ## The subgroup `E(G)` -/

open Classical in
/-- The index of the last nonidentity term of the derived series of `srad G` (or `0`). -/
noncomputable def lastIdx (G : Type*) [Group G] : ℕ :=
  if h : ∃ n, dser (srad G) n = ⊥ then Nat.find h - 1 else 0

variable (G) in
/-- `D`: the last nonidentity term of the derived series of `srad G` (`⊥` if `srad G = ⊥`). -/
noncomputable def lastDer : Subgroup G := dser (srad G) (lastIdx G)

theorem lastDer_comm [Finite G] : ⁅lastDer G, lastDer G⁆ = ⊥ := by
  have := srad_isSolvable (G := G)
  have h : ∃ n, dser (srad G) n = ⊥ := exists_dser_eq_bot _
  classical
  simp only [lastDer, lastIdx, h, ↓reduceDIte]
  rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | hpos
  · have := Nat.find_spec h
    rw [h0] at this
    rw [h0, Nat.zero_sub, this, commutator_bot_left]
  · have := Nat.find_spec h
    rw [show Nat.find h = Nat.find h - 1 + 1 by omega] at this
    exact this

theorem lastDer_ne_bot [Finite G] (hs : srad G ≠ ⊥) : lastDer G ≠ ⊥ := by
  have := srad_isSolvable (G := G)
  have h : ∃ n, dser (srad G) n = ⊥ := exists_dser_eq_bot _
  classical
  simp only [lastDer, lastIdx, h, ↓reduceDIte]
  have hpos : 0 < Nat.find h := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    have := Nat.find_spec h
    rw [h0] at this
    exact hs this
  exact Nat.find_min h (by omega)

theorem lastDer_le_srad : lastDer G ≤ srad G := by
  have : ∀ n, dser (srad G) n ≤ srad G := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      refine le_trans ?_ ih
      rw [dser, commutator_le]
      intro a ha b hb
      rw [commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb)
  exact this _

theorem map_lastDer (e : G ≃* H) : (lastDer G).map e.toMonoidHom = lastDer H := by
  have hd : ∀ n, dser (srad H) n = (dser (srad G) n).map e.toMonoidHom := fun n => by
    rw [map_dser, map_srad]
  have hiff : ∀ n, dser (srad G) n = ⊥ ↔ dser (srad H) n = ⊥ := fun n => by
    rw [hd, ← Subgroup.map_bot e.toMonoidHom, (Subgroup.map_injective e.injective).eq_iff]
  have hidx : lastIdx G = lastIdx H := by
    classical
    unfold lastIdx
    by_cases h : ∃ n, dser (srad G) n = ⊥
    · have h' : ∃ n, dser (srad H) n = ⊥ := let ⟨n, hn⟩ := h; ⟨n, (hiff n).1 hn⟩
      simp only [h, h', ↓reduceDIte]
      congr 1
      exact Nat.find_congr' (fun {n} => hiff n)
    · have h' : ¬ ∃ n, dser (srad H) n = ⊥ := fun ⟨n, hn⟩ => h ⟨n, (hiff n).2 hn⟩
      simp only [h, h', ↓reduceDIte]
  rw [lastDer, lastDer, hidx, hd]

theorem lastDer_characteristic : (lastDer G).Characteristic :=
  characteristic_iff_map_eq.2 fun φ => map_lastDer φ

variable (G) in
/-- The prime `p` of `E(G)`: the least prime factor of `|D|` (`group:characteristic-selection`). -/
noncomputable def eacharPrime : ℕ := (Nat.card (lastDer G)).minFac

variable (G) in
/-- `E(G) = {x ∈ D : x^p = 1}` (`group:characteristic-selection`). A subgroup because `D` is abelian. -/
noncomputable def eachar [Finite G] : Subgroup G where
  carrier := {x | x ∈ lastDer G ∧ x ^ eacharPrime G = 1}
  mul_mem' := fun {x y} hx hy => by
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    have hc : Commute x y := by
      have := commutator_eq_bot_iff_le_centralizer.1 (lastDer_comm (G := G)) hx.1
      exact (mem_centralizer_iff.1 this y hy.1).symm
    rw [hc.mul_pow, hx.2, hy.2, one_mul]
  one_mem' := ⟨one_mem _, one_pow _⟩
  inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by rw [inv_pow, hx.2, inv_one]⟩

theorem eachar_le_lastDer [Finite G] : eachar G ≤ lastDer G := fun _ hx => hx.1

theorem eachar_le_srad [Finite G] : eachar G ≤ srad G :=
  eachar_le_lastDer.trans lastDer_le_srad

/-- **Isomorphisms carry `E` to `E`** (`group:characteristic-selection`, `group:main`). -/
theorem map_eachar [Finite G] [Finite H] (e : G ≃* H) :
    (eachar G).map e.toMonoidHom = eachar H := by
  have hr : eacharPrime G = eacharPrime H := by
    rw [eacharPrime, eacharPrime, ← map_lastDer e,
      Subgroup.card_map_of_injective e.injective]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← map_lastDer e]; exact ⟨x, hx.1, rfl⟩
    · rw [← hr]; simp [← map_pow, hx.2]
  · intro hy
    refine ⟨e.symm y, ⟨?_, ?_⟩, by simp⟩
    · have := hy.1
      rw [← map_lastDer e] at this
      obtain ⟨x, hx, rfl⟩ := this
      simpa using hx
    · rw [hr, ← map_pow, hy.2, map_one]

/-- `E(G)` is characteristic (`group:characteristic-selection`). -/
theorem eachar_characteristic [Finite G] : (eachar G).Characteristic :=
  characteristic_iff_map_eq.2 fun φ => map_eachar φ

/-- `E(G) ≠ 1` when `srad G ≠ 1`. -/
theorem eachar_ne_bot [Finite G] (hs : srad G ≠ ⊥) : eachar G ≠ ⊥ := by
  have hD := lastDer_ne_bot hs
  have h1 : Nat.card (lastDer G) ≠ 1 := fun h => hD (card_eq_one.1 h)
  have hr : (eacharPrime G).Prime := Nat.minFac_prime h1
  have : Fact (eacharPrime G).Prime := ⟨hr⟩
  have := Fintype.ofFinite (lastDer G)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card (G := lastDer G) (eacharPrime G)
    (by rw [← Nat.card_eq_fintype_card]; exact Nat.minFac_dvd _)
  intro hE
  have hmem : (x : G) ∈ eachar G := ⟨x.2, by
    rw [← Subgroup.coe_pow, ← hx, pow_orderOf_eq_one, Subgroup.coe_one]⟩
  rw [hE, mem_bot] at hmem
  have : x = 1 := Subtype.ext hmem
  rw [this, orderOf_one] at hx
  exact hr.one_lt.ne hx

/-- `E(G)` is elementary abelian of exponent the prime `p` when `srad G ≠ 1` (`group:characteristic-selection`). -/
theorem eachar_elementary [Finite G] (hs : srad G ≠ ⊥) :
    (eacharPrime G).Prime ∧ (∀ x ∈ eachar G, ∀ y ∈ eachar G, x * y = y * x) ∧
      ∀ x ∈ eachar G, x ^ eacharPrime G = 1 := by
  refine ⟨Nat.minFac_prime fun h => lastDer_ne_bot hs (card_eq_one.1 h), fun x hx y hy => ?_,
    fun x hx => hx.2⟩
  have := commutator_eq_bot_iff_le_centralizer.1 (lastDer_comm (G := G)) hx.1
  exact (mem_centralizer_iff.1 this y hy.1).symm

/-- **The terminal condition of `group:main`**: `srad G = 1` exactly when
`G` has no nontrivial abelian normal subgroup. -/
theorem srad_eq_bot_iff [Finite G] :
    srad G = ⊥ ↔ ∀ N : Subgroup G, N.Normal → IsMulCommutative N → N = ⊥ := by
  constructor
  · intro h N hN hc
    exact eq_bot_iff.2 (h ▸ le_srad hN inferInstance)
  · intro h
    by_contra hs
    have := lastDer_characteristic (G := G)
    have hc : IsMulCommutative (lastDer G) := ⟨⟨fun a b => Subtype.ext <| by
      have := commutator_eq_bot_iff_le_centralizer.1 (lastDer_comm (G := G)) a.2
      show (a : G) * b = b * a
      exact (mem_centralizer_iff.1 this b b.2).symm⟩⟩
    exact lastDer_ne_bot hs (h _ inferInstance hc)

end GroupIso.GroupIsoSec
