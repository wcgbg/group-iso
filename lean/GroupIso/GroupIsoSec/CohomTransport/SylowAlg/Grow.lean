import GroupIso.GroupIsoSec.CohomTransport.SylowDefs
import GroupIso.GroupIsoSec.CohomTransport.Grade.Main

/-!
# A Sylow subgroup of a table group

`group:restriction-sylow-subgroup`: "Grow a `p`-subgroup `U` from `1` until `p ∤ [Q : U]`. If `p ∣ [Q : U]`, the
`U`-action on `Q/U` has a multiple of `p` fixed points … Its fixed points are precisely
`N_Q(U)/U` … By Cauchy's theorem this quotient has an element of order `p`. Find one by scanning
the table and adjoin a representative to `U`."

Subsets of `Q` are lists of booleans indexed by the elements.

* `goodB`: `q ∉ U`, `q` normalizes `U` and `q^p ∈ U`; `extB`: the subgroup
  `⋃_{i < p} q^i U = ⟨U, q⟩`.
* `growStep`, `growL`: one step, and `|Q|` steps from `{1}`; `sylowL`: the listed Sylow subgroup.
* `exists_good` (the paragraph above): a good element exists while `p ∣ [Q : U]`.
* `sylowL_spec`: the result is a Sylow `p`-subgroup.
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable

/-! ### Definitions -/

section Defs

variable (T : CayleyTable) (p : ℕ)

/-- The identity: the first idempotent. -/
def eT : ℕ := ((List.range T.length).filter fun a => T.mulD a a == a).headD 0

/-- Membership in a listed subset. -/
def memB (U : List Bool) (x : ℕ) : Bool := U.getD x false

/-- The inverse: the first `b` with `a b = 1`. -/
def invT (a : ℕ) : ℕ := ((List.range T.length).filter fun b => T.mulD a b == eT T).headD 0

/-- The power `a^k`. -/
def powT (a k : ℕ) : ℕ := (List.range k).foldl (fun acc _ => T.mulD acc a % (T.length + 1)) (eT T)

/-- `q ∉ U`, `q` normalizes `U`, and `q^p ∈ U`. -/
def goodB (U : List Bool) (q : ℕ) : Bool :=
  !memB U q && (List.range T.length).all (fun u => memB U u == memB U (T.mulD (T.mulD q u) (invT T q)))
    && memB U (powT T q p)

/-- The subset `⋃_{i < p} q^i U`. -/
def extB (U : List Bool) (q : ℕ) : List Bool :=
  (List.range T.length).map fun x =>
    (List.range p).any fun i => memB U (T.mulD (invT T (powT T q i)) x)

/-- One step: adjoin the first good element, if there is one (there is one exactly while `p`
divides `[Q : U]`). -/
def growStep (U : List Bool) : List Bool :=
  if ((List.range T.length).filter (goodB T p U)).length == 0 then U
  else extB T p U (((List.range T.length).filter (goodB T p U)).headD 0)

/-- The subgroup `{1}`. -/
def initB : List Bool := (List.range T.length).map fun x => x == eT T

/-- `|Q|` steps from `{1}`. -/
def growL : List Bool := (List.range T.length).foldl (fun U _ => growStep T p U) (initB T)

/-- **The listed Sylow subgroup.** -/
def sylowL : List ℕ := (List.range T.length).filter (memB (growL T p))

end Defs

/-! ### Group theory -/

section Group

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- **A good element exists while `p ∣ [G : H]`** (`group:restriction-sylow-subgroup`). -/
theorem exists_good {H : Subgroup G} (hH : IsPGroup p H) (hd : p ∣ H.index) :
    ∃ q : G, q ∉ H ∧ q ∈ Subgroup.normalizer (H : Set G) ∧ q ^ p ∈ H := by
  obtain ⟨n, hn⟩ := hH.exists_card_eq
  have hdvd : p ^ (n + 1) ∣ Nat.card G := by
    rw [← H.card_mul_index, hn, pow_succ]
    exact Nat.mul_dvd_mul_left _ hd
  have h := Sylow.prime_dvd_card_quotient_normalizer hdvd hn
  have : (H.comap (Subgroup.normalizer (H : Set G)).subtype).Normal :=
    Subgroup.normal_in_normalizer
  obtain ⟨x, hx⟩ := @exists_prime_orderOf_dvd_card' _ (QuotientGroup.Quotient.group _) _ _ hp h
  obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨q, fun hq => ?_, q.2, ?_⟩
  · have h1 : (QuotientGroup.mk q : Subgroup.normalizer (H : Set G) ⧸
        H.comap (Subgroup.normalizer (H : Set G)).subtype) = 1 :=
      (QuotientGroup.eq_one_iff q).2 hq
    rw [h1, orderOf_one] at hx
    exact hp.out.one_lt.ne hx
  · have h1 := pow_orderOf_eq_one (QuotientGroup.mk q : Subgroup.normalizer (H : Set G) ⧸
      H.comap (Subgroup.normalizer (H : Set G)).subtype)
    rw [hx, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h1
    exact h1

variable {U : Subgroup G} {q : G} (hqU : q ∉ U) (hqN : q ∈ Subgroup.normalizer (U : Set G))
  (hqp : q ^ p ∈ U)

omit [Finite G] in
include hqN in
theorem pow_mem_normalizer (k : ℕ) : q ^ k ∈ Subgroup.normalizer (U : Set G) :=
  (Subgroup.normalizer (U : Set G)).pow_mem hqN k

include hqN hqp in
/-- The subgroup `⋃_{i < p} q^i U`. -/
def extSub : Subgroup G where
  carrier := {x | ∃ i < p, (q ^ i)⁻¹ * x ∈ U}
  one_mem' := ⟨0, hp.out.pos, by simp⟩
  mul_mem' := by
    rintro x y ⟨i, hi, hx⟩ ⟨j, hj, hy⟩
    have hconj : (q ^ j)⁻¹ * ((q ^ i)⁻¹ * x) * q ^ j ∈ U := by
      have := (Subgroup.mem_normalizer_iff.1 ((Subgroup.normalizer (U : Set G)).inv_mem
        (pow_mem_normalizer hqN j))
        ((q ^ i)⁻¹ * x)).1 hx
      simpa using this
    by_cases hij : i + j < p
    · refine ⟨i + j, hij, ?_⟩
      have := U.mul_mem hconj hy
      convert this using 1
      simp only [pow_add, mul_inv_rev]
      group
    · refine ⟨i + j - p, by omega, ?_⟩
      have := U.mul_mem hqp (U.mul_mem hconj hy)
      convert this using 1
      have e : q ^ (i + j) = q ^ (i + j - p) * q ^ p := by rw [← pow_add]; congr 1; omega
      have e2 : (q ^ (i + j - p))⁻¹ = q ^ p * (q ^ (i + j))⁻¹ := by
        rw [e, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      rw [e2]
      simp only [pow_add, mul_inv_rev]
      group
  inv_mem' := by
    rintro x ⟨i, hi, hx⟩
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨0, hp.out.pos, ?_⟩
      simp only [pow_zero, inv_one, one_mul] at hx ⊢
      exact U.inv_mem hx
    · refine ⟨p - i, by omega, ?_⟩
      have hconj : q ^ i * ((q ^ i)⁻¹ * x)⁻¹ * (q ^ i)⁻¹ ∈ U :=
        (Subgroup.mem_normalizer_iff.1 (pow_mem_normalizer hqN i) _).1 (U.inv_mem hx)
      have := U.mul_mem (U.inv_mem hqp) hconj
      convert this using 1
      have e : q ^ p = q ^ (p - i) * q ^ i := by rw [← pow_add]; congr 1; omega
      have e2 : (q ^ (p - i))⁻¹ = q ^ i * (q ^ p)⁻¹ := by
        rw [e, mul_inv_rev, mul_inv_cancel_left]
      rw [e2]
      group

omit [Finite G] in
theorem mem_extSub {x : G} : x ∈ extSub hqN hqp ↔ ∃ i < p, (q ^ i)⁻¹ * x ∈ U := Iff.rfl

include hqU in
omit [Finite G] in
theorem lt_extSub : U < extSub hqN hqp := by
  refine lt_of_le_of_ne (fun x hx => ⟨0, hp.out.pos, by simpa using hx⟩) fun h => hqU ?_
  have : q ∈ extSub hqN hqp := ⟨1, hp.out.one_lt, by simp⟩
  rwa [← h] at this

include hqp in
omit [Finite G] in
theorem extSub_isPGroup (hU : IsPGroup p U) : IsPGroup p (extSub hqN hqp) := by
  have hz : IsPGroup p (Subgroup.zpowers q) := by
    obtain ⟨k, hk⟩ := hU ⟨q ^ p, hqp⟩
    have h1 : q ^ p ^ (k + 1) = 1 := by
      have := congrArg Subtype.val hk
      simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one] at this
      rw [pow_succ', pow_mul, this]
    obtain ⟨j, -, hj'⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one h1)
    refine IsPGroup.of_card (n := j) ?_
    rw [Nat.card_zpowers, hj']
  have hle : Subgroup.zpowers q ≤ Subgroup.normalizer (U : Set G) :=
    (Subgroup.zpowers_le).2 hqN
  have hsup := hz.to_sup_of_normal_right' hU hle
  have heq : Subgroup.zpowers q ⊔ U = extSub hqN hqp := by
    refine le_antisymm (sup_le ((Subgroup.zpowers_le).2 ⟨1, hp.out.one_lt, by simp⟩)
      (fun x hx => ⟨0, hp.out.pos, by simpa using hx⟩)) ?_
    rintro x ⟨i, -, hx⟩
    have : x = q ^ i * ((q ^ i)⁻¹ * x) := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.pow_mem _
      (Subgroup.mem_zpowers q) i)) (Subgroup.mem_sup_right hx)
  rwa [heq] at hsup

end Group

/-! ### The listed subsets -/

section Table

variable {T : CayleyTable} (hT : IsGroupTable T)

open Classical in
/-- The listed form of a subgroup of the table group. -/
noncomputable def cvS (U : (letI := hT.group; Subgroup (TableGroup T))) : List Bool :=
  (List.range T.length).map fun x => if h : x < T.length then
    decide ((⟨x, h⟩ : TableGroup T) ∈ U) else false

theorem memB_cvS (U : (letI := hT.group; Subgroup (TableGroup T))) (q : TableGroup T) :
    memB (cvS hT U) (Fin.val (n := T.length) q) = true ↔ q ∈ U := by
  simp only [memB, cvS]
  rw [getD_map_range _ _ q.2, dite_eq_left q.2]
  simp only [decide_eq_true_eq]
  exact Iff.rfl

theorem eT_eq : eT T = Fin.val (n := T.length) (letI := hT.group; (1 : TableGroup T)) := by
  let _ := hT.group
  have h1 : (1 : TableGroup T).1 ∈ (List.range T.length).filter fun a => T.mulD a a == a := by
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨(1 : TableGroup T).2, congrArg Fin.val (mul_one (1 : TableGroup T))⟩
  have huniq : ∀ a ∈ (List.range T.length).filter (fun a => T.mulD a a == a),
      a = (1 : TableGroup T).1 := by
    intro a ha
    simp only [List.mem_filter, List.mem_range, beq_iff_eq] at ha
    let a' : TableGroup T := ⟨a, ha.1⟩
    have : a' * a' = a' := Fin.ext ha.2
    have := mul_left_cancel (a := a') (this.trans (mul_one a').symm)
    exact congrArg Fin.val this
  rw [eT]
  rcases hl : (List.range T.length).filter (fun a => T.mulD a a == a) with _ | ⟨b, l⟩
  · rw [hl] at h1; simp at h1
  · exact huniq b (hl ▸ List.mem_cons_self ..)

theorem invT_eq (a : TableGroup T) :
    invT T (Fin.val (n := T.length) a) =
      Fin.val (n := T.length) (letI := hT.group; (a⁻¹ : TableGroup T)) := by
  let _ := hT.group
  have huniq : ∀ b ∈ (List.range T.length).filter (fun b => T.mulD a.1 b == eT T),
      b = (a⁻¹ : TableGroup T).1 := by
    intro b hb
    simp only [List.mem_filter, List.mem_range, beq_iff_eq, eT_eq hT] at hb
    let b' : TableGroup T := ⟨b, hb.1⟩
    have : a * b' = 1 := Fin.ext hb.2
    have h2 : b' = a⁻¹ := eq_inv_of_mul_eq_one_right this
    exact congrArg Fin.val h2
  have h1 : (a⁻¹ : TableGroup T).1 ∈ (List.range T.length).filter
      (fun b => T.mulD a.1 b == eT T) := by
    simp only [List.mem_filter, List.mem_range, beq_iff_eq, eT_eq hT]
    exact ⟨(a⁻¹ : TableGroup T).2, congrArg Fin.val (mul_inv_cancel a)⟩
  rw [invT]
  rcases hl : (List.range T.length).filter (fun b => T.mulD a.1 b == eT T) with _ | ⟨b, l⟩
  · rw [hl] at h1; simp at h1
  · exact huniq b (hl ▸ List.mem_cons_self ..)

theorem powT_eq (a : TableGroup T) (k : ℕ) :
    powT T (Fin.val (n := T.length) a) k =
      Fin.val (n := T.length) (letI := hT.group; (a ^ k : TableGroup T)) := by
  let _ := hT.group
  induction k with
  | zero => simp [powT, eT_eq hT]
  | succ k ih =>
    rw [powT, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← powT, ih,
      pow_succ]
    have h := (a ^ k * a : TableGroup T).2
    have e : T.mulD (Fin.val (n := T.length) (a ^ k)) (Fin.val (n := T.length) a) =
        Fin.val (n := T.length) (a ^ k * a : TableGroup T) := rfl
    rw [e]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_lt h)

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem goodB_iff (U : (letI := hT.group; Subgroup (TableGroup T))) (q : TableGroup T) :
    goodB T p (cvS hT U) (Fin.val (n := T.length) q) = true ↔
      (letI := hT.group; q ∉ U ∧ q ∈ Subgroup.normalizer (U : Set (TableGroup T)) ∧ q ^ p ∈ U) := by
  let _ := hT.group
  have hpow := powT_eq hT q p
  have hinv := invT_eq hT q
  have hm := memB_cvS hT U
  have hN : (∀ x < T.length, memB (cvS hT U) x =
      memB (cvS hT U) (T.mulD (T.mulD (Fin.val (n := T.length) q) x) (invT T (Fin.val (n := T.length) q))))
      ↔ q ∈ Subgroup.normalizer (U : Set (TableGroup T)) := by
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro h k
      have := h k.1 k.2
      rw [hinv] at this
      have e : T.mulD (T.mulD (Fin.val (n := T.length) q) k.1) (q⁻¹).1 = (q * k * q⁻¹).1 := rfl
      rw [e, Bool.eq_iff_iff, hm k, hm (q * k * q⁻¹)] at this
      exact this
    · intro h x hx
      let k : TableGroup T := ⟨x, hx⟩
      have e : T.mulD (T.mulD (Fin.val (n := T.length) q) x) (invT T (Fin.val (n := T.length) q)) =
          (q * k * q⁻¹).1 := by rw [hinv]; rfl
      rw [e, show x = Fin.val (n := T.length) k from rfl, Bool.eq_iff_iff, hm k, hm (q * k * q⁻¹)]
      exact h k
  simp only [goodB, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true,
    List.mem_range, beq_iff_eq]
  rw [hpow, hm, hN]
  have hq : memB (cvS hT U) (Fin.val (n := T.length) q) = false ↔ q ∉ U := by
    rw [← hm q]; simp
  rw [hq]
  tauto

theorem extB_eq {U : (letI := hT.group; Subgroup (TableGroup T))} {q : TableGroup T}
    (hqN : (letI := hT.group; q ∈ Subgroup.normalizer (U : Set (TableGroup T))))
    (hqp : (letI := hT.group; q ^ p ∈ U)) :
    extB T p (cvS hT U) (Fin.val (n := T.length) q) =
      cvS hT (letI := hT.group; extSub hqN hqp) := by
  let _ := hT.group
  refine List.map_congr_left fun x hx => ?_
  have hx' : x < T.length := List.mem_range.1 hx
  let k : TableGroup T := ⟨x, hx'⟩
  rw [dite_eq_left hx']
  refine Bool.eq_iff_iff.2 ?_
  simp only [decide_eq_true_eq]
  rw [List.any_eq_true]
  have e : ∀ i, T.mulD (invT T (powT T (Fin.val (n := T.length) q) i)) x = ((q ^ i)⁻¹ * k).1 := by
    intro i
    rw [powT_eq hT, invT_eq hT]
    rfl
  constructor
  · rintro ⟨i, hi, h⟩
    rw [e, memB_cvS] at h
    exact ⟨i, List.mem_range.1 hi, h⟩
  · rintro ⟨i, hi, h⟩
    refine ⟨i, List.mem_range.2 hi, ?_⟩
    rw [e, memB_cvS]
    exact h

theorem initB_eq : initB T = cvS hT (letI := hT.group; ⊥) := by
  let _ := hT.group
  refine List.map_congr_left fun x hx => ?_
  have hx' : x < T.length := List.mem_range.1 hx
  rw [dite_eq_left hx', eT_eq hT]
  refine Bool.eq_iff_iff.2 ?_
  simp only [decide_eq_true_eq, beq_iff_eq]
  constructor
  · intro h; exact Fin.ext h
  · intro h; exact congrArg (Fin.val (n := T.length)) h

/-- One step of the growth. -/
theorem growStep_spec {V : (letI := hT.group; Subgroup (TableGroup T))}
    (hV : (letI := hT.group; IsPGroup p V)) :
    ∃ V' : (letI := hT.group; Subgroup (TableGroup T)), (letI := hT.group; IsPGroup p V') ∧
      growStep T p (cvS hT V) = cvS hT V' ∧
      ((V' = V ∧ ¬ p ∣ (letI := hT.group; V.index)) ∨ (letI := hT.group; V < V')) := by
  let _ := hT.group
  unfold growStep
  split_ifs with h
  · refine ⟨V, hV, rfl, Or.inl ⟨rfl, fun hd => ?_⟩⟩
    obtain ⟨q, hq, hqN, hqp⟩ := exists_good hV hd
    have : Fin.val (n := T.length) q ∈ (List.range T.length).filter (goodB T p (cvS hT V)) := by
      rw [List.mem_filter, List.mem_range, goodB_iff hT]
      exact ⟨q.2, hq, hqN, hqp⟩
    rw [beq_iff_eq, List.length_eq_zero_iff] at h
    rw [h] at this
    simp at this
  · obtain ⟨q0, l, hl⟩ := List.exists_cons_of_ne_nil
      (l := (List.range T.length).filter (goodB T p (cvS hT V))) (fun h' => h (by rw [h']; rfl))
    have hmem : q0 ∈ (List.range T.length).filter (goodB T p (cvS hT V)) := hl ▸
      List.mem_cons_self ..
    rw [List.mem_filter, List.mem_range] at hmem
    let q : TableGroup T := ⟨q0, hmem.1⟩
    obtain ⟨hq, hqN, hqp⟩ := (goodB_iff hT V q).1 hmem.2
    rw [hl, List.headD_cons]
    exact ⟨extSub hqN hqp, extSub_isPGroup hqN hqp hV, extB_eq hT hqN hqp,
      Or.inr (lt_extSub hq hqN hqp)⟩

/-- **The growth reaches a Sylow subgroup.** -/
theorem growL_spec : ∃ V : (letI := hT.group; Subgroup (TableGroup T)),
    (letI := hT.group; IsPGroup p V) ∧ growL T p = cvS hT V ∧
      ¬ p ∣ (letI := hT.group; V.index) := by
  let _ := hT.group
  have key : ∀ t, ∃ V : Subgroup (TableGroup T), IsPGroup p V ∧
      (List.range t).foldl (fun U _ => growStep T p U) (initB T) = cvS hT V ∧
        (¬ p ∣ V.index ∨ t + 1 ≤ Nat.card V) := by
    intro t
    induction t with
    | zero =>
      refine ⟨⊥, IsPGroup.of_bot, by simp [initB_eq hT], Or.inr ?_⟩
      simp
    | succ t ih =>
      obtain ⟨V, hV, he, hd⟩ := ih
      obtain ⟨V', hV', he', hcase⟩ := growStep_spec hT hV
      refine ⟨V', hV', by rw [List.range_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, he, he'], ?_⟩
      rcases hcase with ⟨rfl, hnd⟩ | hlt
      · exact Or.inl hnd
      · rcases hd with hnd | hle
        · exfalso
          have := (hV.toSylow hnd).maximal_isPGroup.eq_of_ge hV'
            (by rw [IsPGroup.toSylow_coe]; exact le_of_lt hlt)
          rw [IsPGroup.toSylow_coe] at this
          exact (ne_of_lt hlt) this.symm
        · right
          have := Subgroup.card_lt_of_lt hlt
          omega
  obtain ⟨V, hV, he, hd⟩ := key T.length
  refine ⟨V, hV, he, hd.resolve_right fun h => ?_⟩
  have h1 := V.card_le_card_group
  have h2 : Nat.card (TableGroup T) = T.length := Nat.card_fin _
  omega

/-- **The listed Sylow subgroup.** -/
theorem sylowL_spec : ∃ P : (letI := hT.group; Sylow p (TableGroup T)),
    ∀ q : TableGroup T, (letI := hT.group; q ∈ P) ↔ Fin.val (n := T.length) q ∈ sylowL T p := by
  let _ := hT.group
  obtain ⟨V, hV, he, hd⟩ := growL_spec hT (p := p)
  refine ⟨hV.toSylow hd, fun q => ?_⟩
  rw [IsPGroup.mem_toSylow, sylowL, List.mem_filter, he, memB_cvS]
  simp [q.2]

end Table

/-! ### Polynomial time -/

section PolyTime

open Turing.MultiTapeTM ComputableInPolyTime

theorem eT_polyTime : ComputableInPolyTime eT encTable encUnary := by
  unfold eT
  polytime

theorem invT_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ => invT x.1 x.2)
    (encPair encTable encUnary) encUnary := by
  have := eT_polyTime
  unfold invT
  polytime

theorem powT_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ => powT x.1 x.2.1 x.2.2)
    (encPair encTable (encPair encUnary encUnary)) encUnary := by
  have hpar : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ => (x.1, x.2.1))
      (encPair encTable (encPair encUnary encUnary)) (encPair encTable encUnary) := by polytime
  have hstep : ComputableInPolyTime (fun z : ((CayleyTable × ℕ) × ℕ) × ℕ =>
      z.1.1.1.mulD z.1.2 z.1.1.2 % (z.1.1.1.length + 1))
      (encPair (encPair (encPair encTable encUnary) encUnary) encUnary) encUnary := by polytime
  have hgrowth : PolyBounded (fun x : CayleyTable × ℕ × ℕ =>
      (encPair encTable (encPair encUnary encUnary) x).length) (fun x => x.1.length + 1) := by
    have h1 : ComputableInPolyTime (fun x : CayleyTable × ℕ × ℕ => x.1.length + 1)
        (encPair encTable (encPair encUnary encUnary)) encUnary := by polytime
    exact h1.polyBounded
  have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encUnary) (encP := encPair encTable encUnary)
    (par := fun x : CayleyTable × ℕ × ℕ => (x.1, x.2.1)) (list := fun x => List.range x.2.2)
    (init := fun x => eT x.1) (step := fun par acc (_ : ℕ) => par.1.mulD acc par.2 % (par.1.length + 1))
    hpar (by polytime) (eT_polyTime.comp (fst _ _)) hstep hgrowth fun x state _ _ => by
      simp only [encUnary_apply, List.length_replicate]
      have := Nat.mod_lt (x.1.mulD state x.2.1) (show 0 < x.1.length + 1 by omega)
      omega
  exact h

@[fun_prop]
theorem invT_polyTime' {γ : Type} {enc : γ ↪ List Bool} {T : γ → CayleyTable} {a : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (ha : ComputableInPolyTime a enc encUnary) :
    ComputableInPolyTime (fun x => invT (T x) (a x)) enc encUnary :=
  invT_polyTime.comp (g := fun x => (T x, a x)) (hT.prod ha)

@[fun_prop]
theorem powT_polyTime' {γ : Type} {enc : γ ↪ List Bool} {T : γ → CayleyTable} {a k : γ → ℕ}
    (hT : ComputableInPolyTime T enc encTable) (ha : ComputableInPolyTime a enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => powT (T x) (a x) (k x)) enc encUnary :=
  powT_polyTime.comp (g := fun x => (T x, a x, k x)) (hT.prod (ha.prod hk))

theorem goodB_polyTime : ComputableInPolyTime
    (fun x : (CayleyTable × ℕ × List Bool) × ℕ => goodB x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encTable (encPair encUnary (encList encBool))) encUnary) encBool := by
  unfold goodB memB
  polytime

theorem extB_polyTime : ComputableInPolyTime
    (fun x : (CayleyTable × ℕ × List Bool) × ℕ => extB x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encTable (encPair encUnary (encList encBool))) encUnary)
    (encList encBool) := by
  unfold extB memB
  polytime

theorem growStep_polyTime : ComputableInPolyTime
    (fun x : (CayleyTable × ℕ) × List Bool => growStep x.1.1 x.1.2 x.2)
    (encPair (encPair encTable encUnary) (encList encBool)) (encList encBool) := by
  have hg : ComputableInPolyTime (fun z : ((CayleyTable × ℕ) × List Bool) × ℕ =>
      goodB z.1.1.1 z.1.1.2 z.1.2 z.2)
      (encPair (encPair (encPair encTable encUnary) (encList encBool)) encUnary) encBool :=
    goodB_polyTime.comp (g := fun z : ((CayleyTable × ℕ) × List Bool) × ℕ =>
      ((z.1.1.1, z.1.1.2, z.1.2), z.2)) (by polytime)
  have hfilter : ComputableInPolyTime (fun x : (CayleyTable × ℕ) × List Bool =>
      (List.range x.1.1.length).filter (goodB x.1.1 x.1.2 x.2))
      (encPair (encPair encTable encUnary) (encList encBool)) (encList encUnary) := by
    polytime
  have he : ComputableInPolyTime (fun x : (CayleyTable × ℕ) × List Bool =>
      extB x.1.1 x.1.2 x.2 (((List.range x.1.1.length).filter (goodB x.1.1 x.1.2 x.2)).headD 0))
      (encPair (encPair encTable encUnary) (encList encBool)) (encList encBool) :=
    extB_polyTime.comp (g := fun x : (CayleyTable × ℕ) × List Bool =>
      ((x.1.1, x.1.2, x.2), ((List.range x.1.1.length).filter (goodB x.1.1 x.1.2 x.2)).headD 0))
      (by polytime)
  have hc : ComputableInPolyTime (fun x : (CayleyTable × ℕ) × List Bool =>
      ((List.range x.1.1.length).filter (goodB x.1.1 x.1.2 x.2)).length == 0)
      (encPair (encPair encTable encUnary) (encList encBool)) encBool := by
    clear he hg
    have := hfilter
    polytime
  exact ite hc (snd _ _) he

theorem growL_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ => growL x.1 x.2)
    (encPair encTable encUnary) (encList encBool) := by
  have hgrowth : PolyBounded (fun x : CayleyTable × ℕ => (encPair encTable encUnary x).length)
      (fun x => x.1.length * 3) := by
    have h1 : ComputableInPolyTime (fun x : CayleyTable × ℕ => x.1.length * 3)
        (encPair encTable encUnary) encUnary := by polytime
    exact h1.polyBounded
  have h := foldlWith_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (encB := encList encBool) (encP := encPair encTable encUnary)
    (par := fun x : CayleyTable × ℕ => x) (list := fun x => List.range x.1.length)
    (init := fun x => initB x.1)
    (step := fun par U (_ : ℕ) => growStep par.1 par.2 U)
    ComputableInPolyTime.id' (by polytime) (by unfold initB; have := eT_polyTime; polytime)
    (growStep_polyTime.comp (fst _ _)) hgrowth fun x U _ _ => by
      unfold growStep
      split_ifs
      · omega
      · have hlen : ∀ q, (extB x.1 x.2 U q).length = x.1.length := fun q => by simp [extB]
        refine le_trans ?_ (Nat.le_add_left _ _)
        refine (length_encList_le encBool _ (b := 1) fun b _ => by cases b <;> rfl).trans ?_
        rw [hlen]
  exact h

theorem sylowL_polyTime : ComputableInPolyTime (fun x : CayleyTable × ℕ => sylowL x.1 x.2)
    (encPair encTable encUnary) (encList encUnary) := by
  have hgrow := growL_polyTime
  unfold sylowL memB
  polytime

end PolyTime

end GroupIso.GroupIsoSec.CohomAlg3
