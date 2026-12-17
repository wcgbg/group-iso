import GroupIso.GroupIsoSec.Layer.TablePolyTime

/-!
# Degree two: the central subgroups of the recursion

`group:degree-two` (the paragraph "Degree two" of the proof of
`group:h2-transport`). For a nontrivial current quotient `R/M` of a `p`-group `R`, the paper puts
`C = {c ∈ Z(R/M) : c^p = 1}` and recurses on `(R/M)/C = R/M'`, where `M'` is the preimage of `C`
in `R`. Starting from `M_0 = 1`, the subgroups `M_0 < M_1 < …` reach `R` after at most
`log_p |R|` steps.

* `omegaZ p H`: the subgroup `Ω_1(Z(H)) = {z ∈ Z(H) : z^p = 1}`.
* `nextSub p K`: the preimage of `Ω_1(Z(G/K))`; `mem_nextSub`: it consists of the `r` with
  `⁅r, s⁆ ∈ K` for all `s` and `r^p ∈ K`. It contains `K`, is normal, is mapped onto itself by
  every automorphism that maps `K` onto itself (`nextSub_char`), and is strictly larger than `K`
  when `G` is a finite `p`-group and `K ≠ G` (`exists_mem_nextSub_not_mem`, by
  `IsPGroup.center_nontrivial` and Cauchy's theorem).
* `nextL T p M`, `initL T`: the same on a Cayley table, with subgroups listed by their element
  indices (`Layer.subList`); `nextL_eq`, `initL_eq`: they compute `nextSub` and `⊥`.
* `CharL T M`: `M` lists a normal subgroup that every automorphism maps onto itself; it holds for
  `initL T` and is preserved by `nextL` (`charL_initL`, `charL_nextL`).
* `nextL_polyTime`, `initL_polyTime`: both are polynomial-time.
-/

namespace GroupIso.GroupIsoSec.CohomAlg4

open Turing.MultiTapeTM GroupIso.CayleyTable GroupIso.Layer
open scoped commutatorElement

/-! ### Groups -/

section Group

variable {G : Type*} [Group G]

/-- `Ω_1(Z(H)) = {z ∈ Z(H) : z^p = 1}`. -/
def omegaZ (p : ℕ) (H : Type*) [Group H] : Subgroup H where
  carrier := {z | (∀ w, z * w = w * z) ∧ z ^ p = 1}
  mul_mem' := by
    rintro a b ⟨ha, hap⟩ ⟨hb, hbp⟩
    refine ⟨fun w => by rw [mul_assoc, hb w, ← mul_assoc, ha w, mul_assoc], ?_⟩
    rw [(show Commute a b from ha b).mul_pow, hap, hbp, one_mul]
  one_mem' := ⟨fun w => by rw [one_mul, mul_one], one_pow p⟩
  inv_mem' := by
    rintro a ⟨ha, hap⟩
    exact ⟨fun w => (show Commute a w from ha w).inv_left.eq, by rw [inv_pow, hap, inv_one]⟩

instance (p : ℕ) (H : Type*) [Group H] : (omegaZ p H).Normal where
  conj_mem n hn g := by
    rw [← hn.1 g, mul_assoc, mul_inv_cancel, mul_one]
    exact hn

/-- The preimage of `Ω_1(Z(G/K))` in `G`. -/
def nextSub (p : ℕ) (K : Subgroup G) [K.Normal] : Subgroup G :=
  (omegaZ p (G ⧸ K)).comap (QuotientGroup.mk' K)

instance (p : ℕ) (K : Subgroup G) [K.Normal] : (nextSub p K).Normal :=
  Subgroup.Normal.comap inferInstance _

variable {p : ℕ} {K : Subgroup G} [K.Normal]

theorem mk_commutatorElement (r s : G) :
    ((⁅r, s⁆ : G) : G ⧸ K) = ⁅(r : G ⧸ K), (s : G ⧸ K)⁆ :=
  map_commutatorElement (QuotientGroup.mk' K) r s

theorem mem_nextSub {r : G} : r ∈ nextSub p K ↔ (∀ s, ⁅r, s⁆ ∈ K) ∧ r ^ p ∈ K := by
  show (∀ w, (r : G ⧸ K) * w = w * (r : G ⧸ K)) ∧ (r : G ⧸ K) ^ p = 1 ↔ _
  refine and_congr ⟨fun h s => ?_, fun h w => ?_⟩ ?_
  · rw [← QuotientGroup.eq_one_iff, mk_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact h s
  · obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective w
    have := (QuotientGroup.eq_one_iff _).2 (h s)
    rwa [mk_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at this
  · rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]

/-- `K ≤ nextSub p K`. -/
theorem le_nextSub : K ≤ nextSub p K := by
  intro r hr
  refine mem_nextSub.2 ⟨fun s => ?_, K.pow_mem hr p⟩
  rw [commutatorElement_def, mul_assoc, mul_assoc]
  refine K.mul_mem hr ?_
  rw [← mul_assoc]
  exact ‹K.Normal›.conj_mem _ (K.inv_mem hr) s

/-- **`nextSub` is characteristic relative to `K`**: an automorphism mapping `K` onto itself maps
`nextSub p K` onto itself. -/
theorem nextSub_char (φ : G ≃* G) (hφ : ∀ x, φ x ∈ K ↔ x ∈ K) (x : G) :
    φ x ∈ nextSub p K ↔ x ∈ nextSub p K := by
  rw [mem_nextSub, mem_nextSub, ← map_pow, hφ]
  refine and_congr_left' ⟨fun h s => ?_, fun h s => ?_⟩
  · have := h (φ s)
    rwa [← map_commutatorElement, hφ] at this
  · have : ⁅φ x, s⁆ = φ ⁅x, φ.symm s⁆ := by
      rw [map_commutatorElement, MulEquiv.apply_symm_apply]
    rw [this, hφ]
    exact h _

/-- **The series grows** (`group:degree-two`: `C` is nonzero): for a finite `p`-group `G` and
`K ≠ G`, the group `G/K` is a nontrivial `p`-group, so its centre is nontrivial and contains an
element of order `p` (Cauchy), whose preimages lie in `nextSub p K` but not in `K`. -/
theorem exists_mem_nextSub_not_mem [Finite G] [hp : Fact p.Prime] (hG : IsPGroup p G)
    (hK : K ≠ ⊤) : ∃ r ∈ nextSub p K, r ∉ K := by
  obtain ⟨g, hg⟩ : ∃ g, g ∉ K := by
    by_contra h
    push Not at h
    exact hK (eq_top_iff.2 fun g _ => h g)
  have hH : IsPGroup p (G ⧸ K) := hG.to_quotient K
  have : Nontrivial (G ⧸ K) := ⟨⟨(g : G ⧸ K), 1, fun h => hg ((QuotientGroup.eq_one_iff _).1 h)⟩⟩
  have : Nontrivial (Subgroup.center (G ⧸ K)) := hH.center_nontrivial
  have hZ : IsPGroup p (Subgroup.center (G ⧸ K)) := hH.to_subgroup _
  have hdvd : p ∣ Nat.card (Subgroup.center (G ⧸ K)) :=
    hZ.card_eq_or_dvd.resolve_left (Finite.one_lt_card).ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p hdvd
  obtain ⟨r, hr⟩ := QuotientGroup.mk_surjective (z : G ⧸ K)
  have hzp : (z : G ⧸ K) ^ p = 1 := by
    rw [← Subgroup.coe_pow, ← hz, pow_orderOf_eq_one, Subgroup.coe_one]
  have hzne : (z : G ⧸ K) ≠ 1 := by
    intro h
    have : z = 1 := Subtype.ext h
    rw [this, orderOf_one] at hz
    exact hp.out.one_lt.ne hz
  refine ⟨r, ?_, fun hrK => hzne ?_⟩
  · show (r : G ⧸ K) ∈ omegaZ p (G ⧸ K)
    rw [hr]
    exact ⟨fun w => (Subgroup.mem_center_iff.1 z.2 w).symm, hzp⟩
  · rw [← hr]
    exact (QuotientGroup.eq_one_iff _).2 hrK

end Group

/-! ### Cayley tables -/

section Table

/-- The elements `r` with `⁅r, s⁆ ∈ M` for all `s` and `r^p ∈ M`, for a listed subset `M`: the
preimage of `Ω_1(Z(R/M))` when `M` lists a normal subgroup. -/
def nextL (T : CayleyTable) (p : ℕ) (M : List ℕ) : List ℕ :=
  (List.range T.length).filter fun r =>
    (List.range T.length).all (fun s => M.any (· == commElt T r s)) && M.any (· == powL T r p)

/-- The trivial subgroup, as a list. -/
def initL (T : CayleyTable) : List ℕ := (List.range T.length).filter (· == idElt T)

/-- `M` lists a normal subgroup of the table group that every automorphism maps onto itself. -/
def CharL (T : CayleyTable) (M : List ℕ) : Prop :=
  ∀ hT : IsGroupTable T, letI := hT.group; ∃ K : Subgroup (TableGroup T), K.Normal ∧
    (∀ φ : MulAut (TableGroup T), ∀ x, φ x ∈ K ↔ x ∈ K) ∧ M = subList (K : Set (TableGroup T))

theorem isFilt_nextL (T : CayleyTable) (p : ℕ) (M : List ℕ) : IsFilt T.length (nextL T p M) :=
  isFilt_filter _ _

theorem isFilt_initL (T : CayleyTable) : IsFilt T.length (initL T) := isFilt_filter _ _

theorem any_beq_iff {M : List ℕ} {z : ℕ} : (M.any (· == z)) = true ↔ z ∈ M := by
  simp only [List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun h => ⟨z, h, rfl⟩⟩

variable {T : CayleyTable} (hT : IsGroupTable T)
include hT

/-- `initL` lists the trivial subgroup. -/
theorem initL_eq : letI := hT.group;
    initL T = subList ((⊥ : Subgroup (TableGroup T)) : Set (TableGroup T)) := by
  let _ := hT.group
  refine eq_subList (isFilt_initL T) fun x => ?_
  rw [initL, List.mem_filter, beq_iff_eq, idElt_eq (fun _ _ => rfl), SetLike.mem_coe,
    Subgroup.mem_bot]
  exact ⟨fun h => ext_val h.2, fun h => ⟨List.mem_range.2 x.2, by rw [h]⟩⟩

/-- `nextL` computes `nextSub`. -/
theorem nextL_eq (p : ℕ) {M : List ℕ} : letI := hT.group; ∀ (K : Subgroup (TableGroup T))
    [K.Normal], M = subList (K : Set (TableGroup T)) →
      nextL T p M = subList (nextSub p K : Set (TableGroup T)) := by
  let _ := hT.group
  intro K _ hM
  have hmul : ∀ a b : TableGroup T, (a * b).1 = T.mulD a.1 b.1 := fun _ _ => rfl
  refine eq_subList (isFilt_nextL T p M) fun x => ?_
  rw [nextL, List.mem_filter, Bool.and_eq_true, List.all_eq_true, any_beq_iff,
    SetLike.mem_coe, mem_nextSub, hM, powL_eq hmul, val_mem_subList]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨fun s => ?_, h2⟩
    have := (any_beq_iff).1 (h1 s.1 (List.mem_range.2 s.2))
    rwa [commElt_eq hmul, val_mem_subList] at this
  · rintro ⟨h1, h2⟩
    refine ⟨List.mem_range.2 x.2, fun s hs => ?_, h2⟩
    rw [any_beq_iff]
    have := val_mem_subList.2 (h1 (elt T s (List.mem_range.1 hs)))
    rwa [← commElt_eq hmul, elt_val] at this

omit hT in
theorem charL_initL : CharL T (initL T) := by
  intro hT'
  let _ := hT'.group
  exact ⟨⊥, inferInstance, fun φ x => by simp, initL_eq hT'⟩

omit hT in
theorem charL_nextL (p : ℕ) {M : List ℕ} (hM : CharL T M) : CharL T (nextL T p M) := by
  intro hT'
  let _ := hT'.group
  obtain ⟨K, hK, hKφ, rfl⟩ := hM hT'
  exact ⟨nextSub p K, inferInstance, fun φ x => nextSub_char φ (hKφ φ) x, nextL_eq hT' p K rfl⟩

/-- The list `M ⊆ nextL T p M`. -/
theorem mem_nextL_of_mem (p : ℕ) {M : List ℕ} (hM : CharL T M) {z : ℕ} (hz : z ∈ M) :
    z ∈ nextL T p M := by
  let _ := hT.group
  obtain ⟨K, hK, -, rfl⟩ := hM hT
  rw [nextL_eq hT p K rfl]
  obtain ⟨hz', hzK⟩ := mem_subList.1 hz
  exact mem_subList.2 ⟨hz', le_nextSub hzK⟩

/-- A characteristic list of full length lists every element. -/
theorem mem_of_length_eq {M : List ℕ} (hM : CharL T M) (hlen : M.length = T.length)
    (x : TableGroup T) : x.1 ∈ M := by
  let _ := hT.group
  obtain ⟨K, -, -, rfl⟩ := hM hT
  rw [length_subList_subgroup] at hlen
  have hK : K = ⊤ := (Subgroup.card_eq_iff_eq_top K).1 (by
    rw [hlen, Nat.card_eq_fintype_card]
    exact (Fintype.card_fin _).symm)
  rw [hK, val_mem_subList]
  exact Subgroup.mem_top x

/-- **The series grows** on a table of `p`-power order: if `M` does not list every element, then
`nextL T p M` is strictly longer. -/
theorem length_lt_nextL {p : ℕ} (hp : p.Prime) (hP : ∃ k, T.length = p ^ k) {M : List ℕ}
    (hM : CharL T M) (hlen : M.length ≠ T.length) : M.length < (nextL T p M).length := by
  let _ := hT.group
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, hK, -, rfl⟩ := hM hT
  obtain ⟨k, hk⟩ := hP
  have hG : IsPGroup p (TableGroup T) := IsPGroup.of_card (n := k) (by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_fin _).trans hk)
  have hKtop : K ≠ ⊤ := by
    rintro rfl
    refine hlen ?_
    rw [length_subList_subgroup, Subgroup.card_top, Nat.card_eq_fintype_card]
    exact Fintype.card_fin _
  obtain ⟨r, hr, hrK⟩ := exists_mem_nextSub_not_mem hG hKtop
  rw [nextL_eq hT p K rfl, length_subList_subgroup, length_subList_subgroup]
  exact Subgroup.card_lt_of_lt (lt_of_le_of_ne le_nextSub fun h => hrK (h ▸ hr))

end Table

/-! ### Polynomial time -/

theorem nextL_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ × List ℕ =>
    nextL x.1 x.2.1 x.2.2) (encPair encTable (encPair encUnary encL)) encL := by
  unfold nextL commElt
  polytime

theorem initL_polyTime : ComputableInPolyTime initL encTable encL := by
  unfold initL
  polytime

end GroupIso.GroupIsoSec.CohomAlg4
