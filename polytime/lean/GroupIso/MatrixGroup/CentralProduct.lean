import GroupIso.MatrixGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.NoncommPiCoprod
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Central products of quasisimple groups and subdirect products of simple groups

Abstract group theory for Appendix B: the proof of `app:matrix-links` and
the index bound of `lem:multiplicity-bound`. Everything here is the
paper's own argument or standard group theory; nothing is cited.

Vocabulary (moved unchanged from `Components.lean`):

* `CentralMod A N q`: `q` is central in `A` modulo `N`.
* `IsQuasisimpleMod A N`: `N ⊴ A` and `A/N` is quasisimple.
* `centralQuotCard A N = |(A/N)/Z(A/N)|`, `centerCard A N = |Z(A/N)|`.
* `outCard S = |Out(S)|`, the index of the inner automorphisms in `Aut(S)`.

`lem:multiplicity-bound`, all proved:

* `lem_multiplicity_bound_perfect_aut`: an automorphism of a perfect group trivial on its central
  quotient is trivial (`lem:multiplicity-bound`).
* `factor_conj_eq`: conjugation normalising a central product of quasisimple groups permutes the
  factors.
* `normaliser_index_le`: if `D = ∏ Q_i` is a central product of `r` quasisimple groups and
  `D ≤ A₀ ≤ N(D)`, then `[A₀ : D] ≤ r^r · ∏_i |Out(Q_i/Z(Q_i))| · |C(D)|`.

`app:matrix-links`, in a group `G` of full preimages: `O` plays `O_p(H)`,
`M` the kernel `M_blk`, and for each block `s` the subgroups `Ks s ≤ Ls s` the block kernel and
the preimage of the local component `S_s` (equal for a bounded block). `LinksSetting` collects
the hypotheses.

* `links_dichotomy` (`app:matrix-links`, proved): the image of `M` in `S_s` is `S_s` or central.
* `links_subdirect_perfect` (`app:matrix-links`), `links_index` (`app:matrix-links`) and `links_factors`
  (`app:matrix-links`) moved unchanged to `GroupIso.MatrixGroup.LinksAbstract`, where they are proved.
* `links_diagonal` (`app:matrix-links`, proved): within a factor, the kernels of the projections to the
  simple central quotients agree.
-/

namespace GroupIso.MatrixGroup

open Subgroup commutatorElement

section Vocabulary

variable {G : Type*} [Group G]

/-- `q` is central modulo `N` in `A`: all its commutators with `A` lie in `N`. -/
def CentralMod (A N : Subgroup G) (q : G) : Prop := ∀ g ∈ A, q * g * q⁻¹ * g⁻¹ ∈ N

/-- `N ≤ A` is normal in `A` and `A/N` is quasisimple. -/
def IsQuasisimpleMod (A N : Subgroup G) : Prop :=
  N ≤ A ∧ ∃ _ : (N.subgroupOf A).Normal, IsQuasisimple (A ⧸ N.subgroupOf A)

/-- The order `|(A/N)/Z(A/N)|` of the central quotient of `A/N` (`0` if `N` is not normal in
`A`). -/
noncomputable def centralQuotCard (A N : Subgroup G) : ℕ := by
  classical
  exact if h : (N.subgroupOf A).Normal then
    Nat.card ((A ⧸ N.subgroupOf A) ⧸ Subgroup.center (A ⧸ N.subgroupOf A)) else 0

/-- The order `|Z(A/N)|` of the centre of `A/N` (`1` if `N` is not normal in `A`). -/
noncomputable def centerCard (A N : Subgroup G) : ℕ := by
  classical
  exact if h : (N.subgroupOf A).Normal then
    Nat.card (Subgroup.center (A ⧸ N.subgroupOf A)) else 1

/-- The elements of `Q` central in `Q` modulo `O`: the full preimage of `Z(Q/O)`, a subgroup when
`Q` normalises `O`. -/
def centralModSub (Q O : Subgroup G) (hO : ∀ q ∈ Q, ∀ o ∈ O, q * o * q⁻¹ ∈ O) : Subgroup G where
  carrier := {q | q ∈ Q ∧ CentralMod Q O q}
  one_mem' := ⟨Q.one_mem, fun g _ => by simp [O.one_mem]⟩
  mul_mem' := fun {a b} ha hb => ⟨Q.mul_mem ha.1 hb.1, fun g hg => by
    have h1 := hO a ha.1 _ (hb.2 g hg)
    have h2 := ha.2 g hg
    have e : a * b * g * (a * b)⁻¹ * g⁻¹ =
        (a * (b * g * b⁻¹ * g⁻¹) * a⁻¹) * (a * g * a⁻¹ * g⁻¹) := by group
    rw [e]; exact O.mul_mem h1 h2⟩
  inv_mem' := fun {a} ha => ⟨Q.inv_mem ha.1, fun g hg => by
    have h1 := hO a⁻¹ (Q.inv_mem ha.1) _ (O.inv_mem (ha.2 g hg))
    have e : a⁻¹ * g * a⁻¹⁻¹ * g⁻¹ = a⁻¹ * (a * g * a⁻¹ * g⁻¹)⁻¹ * a⁻¹⁻¹ := by group
    rw [e]; exact h1⟩

/-- `|Out(S)|`: the index of the inner automorphisms `MulAut.conj` in `Aut(S)`. -/
noncomputable def outCard (S : Type*) [Group S] : ℕ :=
  (MulAut.conj : S →* MulAut S).range.index

/-- Central modulo `N` in `A` is membership of the image in the centre of `A/N`. -/
theorem centralMod_iff {A N : Subgroup G} (hN : (N.subgroupOf A).Normal) {q : G} (hq : q ∈ A) :
    CentralMod A N q ↔ (QuotientGroup.mk (⟨q, hq⟩ : A) : A ⧸ N.subgroupOf A) ∈
      Subgroup.center (A ⧸ N.subgroupOf A) := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h y
    induction y using QuotientGroup.induction_on with
    | H g =>
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      have h1 : (⟨q * g * q⁻¹ * (g : G)⁻¹, by
          exact A.mul_mem (A.mul_mem (A.mul_mem hq g.2) (A.inv_mem hq)) (A.inv_mem g.2)⟩ : A) ∈
          N.subgroupOf A := by
        rw [Subgroup.mem_subgroupOf]
        exact h g g.2
      have h2 := hN.conj_mem _ h1 (g * ⟨q, hq⟩)⁻¹
      convert h2 using 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
      group
  · intro h g hg
    have := h (QuotientGroup.mk (⟨g, hg⟩ : A))
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at this
    have h2 := hN.conj_mem _ this (⟨g, hg⟩ * ⟨q, hq⟩)
    rw [Subgroup.mem_subgroupOf] at h2
    convert h2 using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev]
    group

/-- Elements of `N` are central modulo `N` in `A` when `A` normalises `N`. -/
theorem centralMod_of_mem {A N : Subgroup G} (hN : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) {q : G}
    (hq : q ∈ N) : CentralMod A N q := fun g hg => by
  have := hN g hg q⁻¹ (N.inv_mem hq)
  have e : q * g * q⁻¹ * g⁻¹ = q * (g * q⁻¹ * g⁻¹) := by group
  rw [e]; exact N.mul_mem hq this

/-- A subgroup normal in `A` (as `N.subgroupOf A`) is normalised by `A`. -/
theorem normalizes_of_subgroupOf {A N : Subgroup G} (hNA : N ≤ A) (hN : (N.subgroupOf A).Normal) :
    ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N := fun a ha n hn => by
  have := hN.conj_mem ⟨n, hNA hn⟩ (Subgroup.mem_subgroupOf.2 hn) ⟨a, ha⟩
  rwa [Subgroup.mem_subgroupOf] at this

/-- If the image of `S ≤ A` in `A/N` is central and `S ⊔ N ⊇ A`, then `A/N` is commutative,
so its central quotient is trivial. -/
theorem center_eq_top_of_sup {A N S : Subgroup G} (hN : (N.subgroupOf A).Normal) (hNA : N ≤ A)
    (hSA : S ≤ A) (hle : A ≤ S ⊔ N)
    (hS : ∀ x (hx : x ∈ S), (QuotientGroup.mk (⟨x, hSA hx⟩ : A) : A ⧸ N.subgroupOf A) ∈
      Subgroup.center (A ⧸ N.subgroupOf A)) :
    Subgroup.center (A ⧸ N.subgroupOf A) = ⊤ := by
  let Z : Subgroup A := (Subgroup.center (A ⧸ N.subgroupOf A)).comap (QuotientGroup.mk' _)
  have h1 : S ≤ Z.map A.subtype := fun x hx => ⟨⟨x, hSA hx⟩, hS x hx, rfl⟩
  have h2 : N ≤ Z.map A.subtype := fun x hx => ⟨⟨x, hNA hx⟩, by
    show (QuotientGroup.mk (⟨x, hNA hx⟩ : A) : A ⧸ N.subgroupOf A) ∈
      Subgroup.center (A ⧸ N.subgroupOf A)
    rw [(QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 hx)]
    exact Subgroup.one_mem _, rfl⟩
  have h3 := hle.trans (sup_le h1 h2)
  rw [eq_top_iff]
  intro y _
  induction y using QuotientGroup.induction_on with
  | H a =>
    obtain ⟨z, hz, hza⟩ := h3 a.2
    have : z = a := Subtype.ext hza
    rw [← this]; exact hz

end Vocabulary

/-! ## Quasisimple subgroups -/

section QuasisimpleSub

variable {G : Type*} [Group G]

/-- A quasisimple subgroup is perfect: `[Q, Q] = Q`. -/
theorem IsQuasisimple.commutator_self {Q : Subgroup G} (h : IsQuasisimple Q) : ⁅Q, Q⁆ = Q := by
  have := congrArg (Subgroup.map Q.subtype) h.1
  rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
    Subgroup.range_subtype] at this
  exact this

/-- A quasisimple group is not commutative. -/
theorem IsQuasisimple.exists_ne_comm {Q : Subgroup G} (h : IsQuasisimple Q) :
    ∃ x ∈ Q, ∃ y ∈ Q, x * y ≠ y * x := by
  by_contra hc
  simp only [not_exists, not_and, not_not] at hc
  have hcen : Subgroup.center Q = ⊤ := eq_top_iff.2 fun x _ =>
    Subgroup.mem_center_iff.2 fun y => Subtype.ext (hc _ y.2 _ x.2)
  obtain ⟨a, b, hab⟩ := h.2.toNontrivial.exists_pair_ne
  apply hab
  induction a using QuotientGroup.induction_on with
  | H a =>
  induction b using QuotientGroup.induction_on with
  | H b =>
    rw [(QuotientGroup.eq_one_iff a).2 (hcen ▸ Subgroup.mem_top a),
      (QuotientGroup.eq_one_iff b).2 (hcen ▸ Subgroup.mem_top b)]

/-- A subgroup of a quasisimple `Q` normalised by `Q` is `Q` or centralises `Q`. -/
theorem IsQuasisimple.eq_or_commute {Q P : Subgroup G} (h : IsQuasisimple Q) (hPQ : P ≤ Q)
    (hP : ∀ q ∈ Q, ∀ x ∈ P, q * x * q⁻¹ ∈ P) :
    P = Q ∨ ∀ x ∈ P, ∀ q ∈ Q, x * q = q * x := by
  have hN : (P.subgroupOf Q).Normal := ⟨fun x hx q => by
    rw [Subgroup.mem_subgroupOf] at hx ⊢
    exact hP q q.2 x hx⟩
  by_cases htop : P.subgroupOf Q = ⊤
  · left
    refine le_antisymm hPQ fun q hq => ?_
    have := htop ▸ Subgroup.mem_top (⟨q, hq⟩ : Q)
    exact Subgroup.mem_subgroupOf.1 this
  · right
    have hc := h.le_center_of_normal hN htop
    intro x hx q hq
    have := Subgroup.mem_center_iff.1 (hc (Subgroup.mem_subgroupOf.2 hx :
      (⟨x, hPQ hx⟩ : Q) ∈ P.subgroupOf Q)) ⟨q, hq⟩
    exact (congrArg Subtype.val this).symm

end QuasisimpleSub

/-! ## Central products of quasisimple groups -/

section CentralProd

variable {G : Type*} [Group G] {r : ℕ} (Q : Fin r → Subgroup G)

/-- In a central product, every factor is normalised by the product. -/
theorem factor_normalized (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y = y * x)
    {d : G} (hd : d ∈ ⨆ i, Q i) (i : Fin r) : ∀ y ∈ Q i, d * y * d⁻¹ ∈ Q i := by
  have hle : (⨆ k, Q k) ≤ Subgroup.normalizer (Q i : Set G) := iSup_le fun k => by
    by_cases hki : k = i
    · subst hki; exact Subgroup.le_normalizer
    · refine le_trans ?_ (Subgroup.centralizer_le_normalizer _)
      intro g hg
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      exact hcomm i k (Ne.symm hki) h hh g hg
  intro y hy
  exact (Subgroup.mem_normalizer_iff.1 (hle hd) y).1 hy

/-- In a central product `D = ⨆ Q_i` of quasisimple groups, a noncommutative subgroup
normalised by `D` contains one of the factors (three-subgroup lemma). -/
theorem exists_factor_le (hQ : ∀ i, IsQuasisimple (Q i))
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y = y * x)
    {N : Subgroup G} (hND : N ≤ ⨆ i, Q i) (hN : ∀ d ∈ ⨆ i, Q i, ∀ n ∈ N, d * n * d⁻¹ ∈ N)
    (hnc : ∃ x ∈ N, ∃ y ∈ N, x * y ≠ y * x) : ∃ k, Q k ≤ N := by
  by_contra hno
  simp only [not_exists] at hno
  apply absurd hnc
  simp only [not_exists, not_and, not_not]
  have hcen : ∀ k, Q k ≤ Subgroup.centralizer (N : Set G) := by
    intro k
    have hQkD : Q k ≤ ⨆ i, Q i := le_iSup Q k
    have hP : ∀ q ∈ Q k, ∀ x ∈ N ⊓ Q k, q * x * q⁻¹ ∈ N ⊓ Q k := fun q hq x hx =>
      ⟨hN q (hQkD hq) x hx.1, (Q k).mul_mem ((Q k).mul_mem hq hx.2) ((Q k).inv_mem hq)⟩
    rcases (hQ k).eq_or_commute inf_le_right hP with h | h
    · exact absurd (h ▸ inf_le_left) (hno k)
    · have h1 : ⁅⁅N, Q k⁆, Q k⁆ = ⊥ := by
        rw [Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.commutator_le]
        intro n hn q hq
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        have hmem : ⁅n, q⁆ ∈ N ⊓ Q k := by
          rw [commutatorElement_def]
          refine ⟨?_, ?_⟩
          · have := hN q (hQkD hq) n⁻¹ (N.inv_mem hn)
            rw [show n * q * n⁻¹ * q⁻¹ = n * (q * n⁻¹ * q⁻¹) by group]
            exact N.mul_mem hn this
          · have := factor_normalized Q hcomm (hND hn) k q hq
            exact (Q k).mul_mem this ((Q k).inv_mem hq)
        exact (h _ hmem y hy).symm
      have h2 : ⁅⁅Q k, N⁆, Q k⁆ = ⊥ := by rw [Subgroup.commutator_comm (Q k) N]; exact h1
      have h3 := Subgroup.commutator_commutator_eq_bot_of_rotate h2 h1
      rwa [(hQ k).commutator_self, Subgroup.commutator_eq_bot_iff_le_centralizer] at h3
  intro x hx y hy
  have hy' := (iSup_le hcen : (⨆ i, Q i) ≤ _) (hND hy)
  exact Subgroup.mem_centralizer_iff.1 hy' x hx

/-- Distinct factors of a central product of quasisimple groups are not contained in each
other. -/
theorem factor_eq_of_le (hQ : ∀ i, IsQuasisimple (Q i))
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y = y * x) {l i : Fin r}
    (hle : Q l ≤ Q i) : l = i := by
  by_contra hne
  obtain ⟨x, hx, y, hy, hxy⟩ := (hQ l).exists_ne_comm
  exact hxy (hcomm l i hne x hx y (hle hy))

theorem map_conj_map_conj_inv (a : G) (X : Subgroup G) :
    (X.map (MulAut.conj a).toMonoidHom).map (MulAut.conj a⁻¹).toMonoidHom = X := by
  rw [Subgroup.map_map]
  conv_rhs => rw [← Subgroup.map_id X]
  congr 1
  ext x
  simp [MulAut.conj_apply]
  group

/-- Conjugation by an element normalising `D = ⨆ Q_i` maps a factor into a subgroup containing
a factor. -/
theorem factor_le_conj (hQ : ∀ i, IsQuasisimple (Q i))
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y = y * x) {a : G}
    (ha : ∀ g ∈ ⨆ i, Q i, a * g * a⁻¹ ∈ ⨆ i, Q i)
    (ha' : ∀ g ∈ ⨆ i, Q i, a⁻¹ * g * a⁻¹⁻¹ ∈ ⨆ i, Q i) (i : Fin r) :
    ∃ k, Q k ≤ (Q i).map (MulAut.conj a).toMonoidHom := by
  refine exists_factor_le Q hQ hcomm ?_ ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    simpa [MulAut.conj_apply] using ha y (le_iSup Q i hy)
  · rintro d hd _ ⟨y, hy, rfl⟩
    have he := ha' d hd
    have := factor_normalized Q hcomm he i y hy
    refine ⟨_, this, ?_⟩
    simp [MulAut.conj_apply]
    group
  · obtain ⟨x, hx, y, hy, hxy⟩ := (hQ i).exists_ne_comm
    refine ⟨a * x * a⁻¹, ⟨x, hx, by simp [MulAut.conj_apply]⟩, a * y * a⁻¹,
      ⟨y, hy, by simp [MulAut.conj_apply]⟩, fun h => hxy ?_⟩
    have h' : a * (x * y) * a⁻¹ = a * (y * x) * a⁻¹ := by
      calc a * (x * y) * a⁻¹ = a * x * a⁻¹ * (a * y * a⁻¹) := by group
        _ = a * y * a⁻¹ * (a * x * a⁻¹) := h
        _ = a * (y * x) * a⁻¹ := by group
    simpa using h'

/-- Conjugation by an element normalising `D = ⨆ Q_i` permutes the factors. -/
theorem factor_conj_eq (hQ : ∀ i, IsQuasisimple (Q i))
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y = y * x) {a : G}
    (ha : ∀ g ∈ ⨆ i, Q i, a * g * a⁻¹ ∈ ⨆ i, Q i)
    (ha' : ∀ g ∈ ⨆ i, Q i, a⁻¹ * g * a⁻¹⁻¹ ∈ ⨆ i, Q i) (i : Fin r) :
    ∃ k, (Q i).map (MulAut.conj a).toMonoidHom = Q k := by
  obtain ⟨k, hk⟩ := factor_le_conj Q hQ hcomm ha ha' i
  have ha'' : ∀ g ∈ ⨆ i, Q i, a⁻¹⁻¹ * g * a⁻¹⁻¹⁻¹ ∈ ⨆ i, Q i := by simpa using ha
  obtain ⟨l, hl⟩ := factor_le_conj Q hQ hcomm ha' ha'' k
  have h1 : (Q k).map (MulAut.conj a⁻¹).toMonoidHom ≤ Q i := by
    have := Subgroup.map_mono (f := (MulAut.conj a⁻¹).toMonoidHom) hk
    rwa [map_conj_map_conj_inv] at this
  have hli := factor_eq_of_le Q hQ hcomm (hl.trans h1)
  subst hli
  refine ⟨k, le_antisymm ?_ hk⟩
  have := Subgroup.map_mono (f := (MulAut.conj a).toMonoidHom) hl
  have e := map_conj_map_conj_inv a⁻¹ (Q k)
  rw [inv_inv] at e
  rwa [e] at this

end CentralProd

/-- **`lem:multiplicity-bound`**, rigidity of perfect groups (`lem:multiplicity-bound`): an
automorphism of a perfect group `D` acting trivially on `D/Z(D)` is the identity. -/
theorem lem_multiplicity_bound_perfect_aut {D : Type*} [Group D] (hperf : commutator D = ⊤)
    (φ : D ≃* D) (hφ : ∀ g : D, g⁻¹ * φ g ∈ Subgroup.center D) : φ = MulEquiv.refl D := by
  -- `g ↦ g⁻¹ φ(g)` is a homomorphism into the abelian group `Z(D)`
  let z : D →* Subgroup.center D :=
    { toFun := fun g => ⟨g⁻¹ * φ g, hφ g⟩
      map_one' := by ext; simp
      map_mul' := fun g h => by
        ext
        simp only [map_mul, _root_.mul_inv_rev, Subgroup.coe_mul]
        have hc := Subgroup.mem_center_iff.1 (hφ g) (h⁻¹)
        calc h⁻¹ * g⁻¹ * (φ g * φ h) = h⁻¹ * (g⁻¹ * φ g) * φ h := by group
          _ = (g⁻¹ * φ g) * h⁻¹ * φ h := by rw [← hc]
          _ = g⁻¹ * φ g * (h⁻¹ * φ h) := by group }
  have hker : commutator D ≤ z.ker := Group.Abelianization.commutator_le_ker z
  rw [hperf] at hker
  ext g
  have : z g = 1 := hker (Subgroup.mem_top g)
  have h2 : g⁻¹ * φ g = 1 := congrArg Subtype.val this
  exact (inv_mul_eq_one.1 h2).symm

/-! ## The index bound of `lem:multiplicity-bound` -/

section Normaliser

variable {G : Type*} [Group G]

/-- Bounding an index by the fibres of a map: if `f x = f y` forces `x⁻¹ y ∈ B` on `A`, then
`[A : B ∩ A] ≤ |Y|`. -/
theorem relIndex_le_of_fiber {A B : Subgroup G} {Y : Type*} [Finite Y] (f : G → Y)
    (hf : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x⁻¹ * y ∈ B) : B.relIndex A ≤ Nat.card Y := by
  rw [Subgroup.relIndex, Subgroup.index]
  let g : A ⧸ B.subgroupOf A → Y := fun c => f (c.out : A)
  refine Nat.card_le_card_of_injective g fun c c' h => ?_
  rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq,
    Subgroup.mem_subgroupOf]
  simpa using hf _ c.out.2 _ c'.out.2 h

/-- The index of a product of subgroups of a product of groups. -/
theorem index_pi_dep {ι : Type*} [Fintype ι] {M : ι → Type*} [∀ i, Group (M i)]
    (H : ∀ i, Subgroup (M i)) : (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  classical
  simp_rw [Subgroup.index, ← Nat.card_pi]
  refine Nat.card_congr
    ((Quotient.congrRight (fun x y ↦ ?_)).trans (Setoid.piQuotientEquiv _).symm)
  rw [QuotientGroup.leftRel_pi]

/-- Conjugation by the elements of a subgroup `A` normalising `Q`, as automorphisms of `Q`. -/
def conjAut (Q A : Subgroup G) (hA : A ≤ Subgroup.normalizer (Q : Set G)) : A →* MulAut Q where
  toFun a :=
    { toFun := fun x => ⟨a * x * a⁻¹, (Subgroup.mem_normalizer_iff.1 (hA a.2) x).1 x.2⟩
      invFun := fun x => ⟨a⁻¹ * x * a, by
        have := (Subgroup.mem_normalizer_iff.1 (hA (A.inv_mem a.2)) x).1 x.2
        simpa using this⟩
      left_inv := fun x => by ext; simp [mul_assoc]
      right_inv := fun x => by ext; simp [mul_assoc]
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  map_one' := by ext; simp
  map_mul' := fun a b => by ext; simp [MulAut.mul_def, mul_assoc]

theorem conjAut_apply (Q A : Subgroup G) (hA : A ≤ Subgroup.normalizer (Q : Set G)) (a : A)
    (x : Q) : ((conjAut Q A hA a x : Q) : G) = a * x * a⁻¹ := rfl

/-- An automorphism maps the centre onto the centre. -/
theorem map_center_mulAut {S : Type*} [Group S] (φ : MulAut S) :
    (Subgroup.center S).map (φ : S →* S) = Subgroup.center S := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_center_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩ g
    obtain ⟨g', rfl⟩ := φ.surjective g
    show φ g' * φ y = φ y * φ g'
    rw [← map_mul, hy, map_mul]
  · intro hx
    refine ⟨φ.symm x, fun g => ?_, by simp⟩
    apply φ.injective
    simp [map_mul, hx]

/-- The automorphism of `S/Z(S)` induced by an automorphism of `S`. -/
noncomputable def autQuotCenter (S : Type*) [Group S] :
    MulAut S →* MulAut (S ⧸ Subgroup.center S) where
  toFun φ := QuotientGroup.congr _ _ φ (map_center_mulAut φ)
  map_one' := by
    ext x
    induction x using QuotientGroup.induction_on
    rfl
  map_mul' φ ψ := by
    ext x
    induction x using QuotientGroup.induction_on
    rfl

/-- `X ↦ a X a⁻¹` on subgroups is multiplicative. -/
theorem map_conj_mul (a b : G) (X : Subgroup G) :
    X.map (MulAut.conj (a * b)).toMonoidHom =
      (X.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext x
  simp [MulAut.conj_apply, mul_assoc]

/-- An element mapping `Q` onto itself by conjugation normalises `Q`. -/
theorem mem_normalizer_of_map_conj {g : G} {X : Subgroup G}
    (h : X.map (MulAut.conj g).toMonoidHom = X) : g ∈ Subgroup.normalizer (X : Set G) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · intro hx
    rw [← h]
    exact ⟨x, hx, by simp [MulAut.conj_apply]⟩
  · intro hx
    rw [← h] at hx
    obtain ⟨w, hw, hwx⟩ := hx
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hwx
    have : w = x := by simpa using hwx
    rwa [← this]

/-- In a central product, the image of a family under `noncommPiCoprod` is its `i`-th entry
times an element commuting with `Q i`. -/
theorem noncommPiCoprod_split {r : ℕ} {Q : Fin r → Subgroup G}
    (hc : Pairwise fun i j : Fin r => ∀ x y : G, x ∈ Q i → y ∈ Q j → Commute x y)
    (q : ∀ i, Q i) (i : Fin r) :
    ∃ w : G, (∀ x ∈ Q i, Commute x w) ∧ Subgroup.noncommPiCoprod hc q = (q i : G) * w := by
  classical
  refine ⟨Subgroup.noncommPiCoprod hc (Function.update q i 1), fun x hx => ?_, ?_⟩
  · rw [Subgroup.noncommPiCoprod_apply]
    refine Finset.noncommProd_commute _ _ _ _ fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp
    · rw [Function.update_of_ne hk]
      exact hc (Ne.symm hk) x _ hx (q k).2
  · have e : q = Pi.mulSingle i (q i) * Function.update q i 1 := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.mulSingle_eq_of_ne hk, Function.update_of_ne hk]
    conv_lhs => rw [e]
    rw [map_mul, Subgroup.noncommPiCoprod_mulSingle]

/-- **`lem:multiplicity-bound`**, the outer-automorphism count (`lem:multiplicity-bound`). Let
`D = ⨆ Q_i` be a central product of `r` quasisimple subgroups of a finite group and let
`D ≤ A₀ ≤ N(D)`. Then `[A₀ : D] ≤ r^r · ∏_i |Out(Q_i/Z(Q_i))| · |C_G(D)|`. Proof: conjugation by
`a ∈ A₀` permutes the factors `Q_i` (`factor_conj_eq`: a noncommutative normal subgroup of `D`
contains a factor, by the three-subgroup lemma); the elements fixing every factor form a
subgroup `A₁` of index at most `r^r`; and two elements of `A₁` inducing the same outer
automorphisms on every `Q_i/Z(Q_i)` differ by an element of `D·C_{A₀}(D)`, because an
automorphism of a perfect group trivial on its central quotient is trivial (`lem:multiplicity-bound`,
`lem_multiplicity_bound_perfect_aut`). This is the paper's count "permutations of the factors
times outer automorphisms of the factors" (`lem:multiplicity-bound`), with `r^r` in place of the
number of permutations. -/
theorem normaliser_index_le [Finite G] {r : ℕ} (Q : Fin r → Subgroup G)
    (hQ : ∀ i, IsQuasisimple (Q i))
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y = y * x)
    (D A₀ : Subgroup G) (hD : D = ⨆ i, Q i) (hDA : D ≤ A₀)
    (hnorm : ∀ a ∈ A₀, ∀ g ∈ D, a * g * a⁻¹ ∈ D) :
    D.relIndex A₀ ≤ r ^ r * (∏ i, outCard (Q i ⧸ Subgroup.center (Q i))) *
      Nat.card {c : G // ∀ g ∈ D, c * g = g * c} := by
  classical
  subst hD
  have ha : ∀ a ∈ A₀, ∀ g ∈ ⨆ i, Q i, a * g * a⁻¹ ∈ ⨆ i, Q i := hnorm
  have ha' : ∀ a ∈ A₀, ∀ g ∈ ⨆ i, Q i, a⁻¹ * g * a⁻¹⁻¹ ∈ ⨆ i, Q i :=
    fun a h => hnorm a⁻¹ (A₀.inv_mem h)
  let A₁ : Subgroup G := A₀ ⊓ ⨅ i, Subgroup.normalizer (Q i : Set G)
  have hA₁N : ∀ i, A₁ ≤ Subgroup.normalizer (Q i : Set G) := fun i =>
    inf_le_right.trans (iInf_le _ i)
  have hDN : ∀ i, (⨆ i, Q i) ≤ Subgroup.normalizer (Q i : Set G) := fun i d hd =>
    Subgroup.mem_normalizer_iff.2 fun y => ⟨fun hy => factor_normalized Q hcomm hd i y hy,
      fun hy => by
        have := factor_normalized Q hcomm ((⨆ i, Q i).inv_mem hd) i _ hy
        simpa [mul_assoc] using this⟩
  have hDA₁ : (⨆ i, Q i) ≤ A₁ := le_inf hDA (le_iInf hDN)
  have hA₁A₀ : A₁ ≤ A₀ := inf_le_left
  -- stage 1: the permutation of the factors
  have hstage1 : A₁.relIndex A₀ ≤ r ^ r := by
    have hσ : ∀ a ∈ A₀, ∀ i, ∃ k, (Q i).map (MulAut.conj a).toMonoidHom = Q k := fun a h i =>
      factor_conj_eq Q hQ hcomm (ha a h) (ha' a h) i
    let σ : G → Fin r → Fin r := fun a i =>
      if h : a ∈ A₀ then Classical.choose (hσ a h i) else i
    have := relIndex_le_of_fiber (A := A₀) (B := A₁) σ fun x hx y hy hxy => by
      refine ⟨A₀.mul_mem (A₀.inv_mem hx) hy, Subgroup.mem_iInf.2 fun i => ?_⟩
      have h1 := Classical.choose_spec (hσ x hx i)
      have h2 := Classical.choose_spec (hσ y hy i)
      have heq : (Q i).map (MulAut.conj y).toMonoidHom = (Q i).map (MulAut.conj x).toMonoidHom := by
        have := congrFun hxy i
        simp only [σ, hx, hy, dite_true] at this
        rw [h1, h2, this]
      apply mem_normalizer_of_map_conj
      rw [map_conj_mul, heq, map_conj_map_conj_inv]
    simpa [Nat.card_fun] using this
  -- stage 2: outer automorphisms of the factors, and the centraliser
  let S := fun i => Q i ⧸ Subgroup.center (Q i)
  let α : A₁ →* ∀ i, MulAut (S i) :=
    MonoidHom.pi fun i => (autQuotCenter (Q i)).comp (conjAut (Q i) A₁ (hA₁N i))
  let Inn : Subgroup (∀ i, MulAut (S i)) :=
    Subgroup.pi Set.univ fun i => (MulAut.conj : S i →* MulAut (S i)).range
  let C' := {c : G // ∀ g ∈ ⨆ i, Q i, c * g = g * c}
  have hc' : Pairwise fun i j : Fin r => ∀ x y : G, x ∈ Q i → y ∈ Q j → Commute x y :=
    fun i j hij x y hx hy => hcomm i j hij x hx y hy
  -- the key step: inner on every factor means inner on `D` up to the centraliser
  have key : ∀ c (hc : c ∈ A₁), α ⟨c, hc⟩ ∈ Inn → ∃ c₀ : C', ∃ u ∈ ⨆ i, Q i, c = u * c₀ := by
    intro c hc hinn
    have hinn' : ∀ i, ∃ q : Q i, ∀ x : Q i,
        ((⟨c * x * c⁻¹, (Subgroup.mem_normalizer_iff.1 (hA₁N i hc) x).1 x.2⟩ : Q i) :
          S i) = ((q * x * q⁻¹ : Q i) : S i) := by
      intro i
      obtain ⟨s, hs⟩ := (Subgroup.mem_pi Set.univ).1 hinn i (Set.mem_univ _)
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective s
      refine ⟨q, fun x => ?_⟩
      have := congrArg (fun φ : MulAut (S i) => φ (x : S i)) hs
      simp only [MulAut.conj_apply] at this
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at this
      rw [this]
      rfl
    choose q hq using hinn'
    set u := Subgroup.noncommPiCoprod hc' q with hu
    have huD : u ∈ ⨆ i, Q i := by
      rw [← Subgroup.noncommPiCoprod_range (hcomm := hc')]
      exact ⟨q, rfl⟩
    have hc₀A : u⁻¹ * c ∈ A₁ := A₁.mul_mem (A₁.inv_mem (hDA₁ huD)) hc
    have hcen : ∀ i, ∀ x ∈ Q i, (u⁻¹ * c) * x = x * (u⁻¹ * c) := by
      intro i
      obtain ⟨w, hw, hsplit⟩ := noncommPiCoprod_split hc' q i
      let φ := conjAut (Q i) A₁ (hA₁N i) ⟨u⁻¹ * c, hc₀A⟩
      have hφ : ∀ g : Q i, g⁻¹ * φ g ∈ Subgroup.center (Q i) := by
        intro g
        rw [← QuotientGroup.eq]
        have hcg := hq i g
        have hmem : c * g * c⁻¹ ∈ Q i := (Subgroup.mem_normalizer_iff.1 (hA₁N i hc) g).1 g.2
        -- `φ g = q⁻¹ (c g c⁻¹) q`
        have e : ((φ g : Q i) : G) = ((q i)⁻¹ * ⟨c * g * c⁻¹, hmem⟩ * q i : Q i) := by
          rw [conjAut_apply]
          show u⁻¹ * c * g * (u⁻¹ * c)⁻¹ = _
          have hcomm' : Commute ((q i : G)⁻¹ * (c * g * c⁻¹) * q i) w :=
            hw _ (by
              have := SetLike.coe_mem ((q i)⁻¹ * ⟨c * g * c⁻¹, hmem⟩ * q i)
              simpa using this)
          rw [hu, hsplit]
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          calc ((q i : G) * w)⁻¹ * c * ↑g * (((q i : G) * w)⁻¹ * c)⁻¹ =
              w⁻¹ * (((q i : G))⁻¹ * (c * ↑g * c⁻¹) * ↑(q i) * w) := by group
            _ = (↑(q i))⁻¹ * (c * ↑g * c⁻¹) * ↑(q i) := by
              rw [hcomm'.eq, inv_mul_cancel_left]
        have e' : φ g = (q i)⁻¹ * ⟨c * g * c⁻¹, hmem⟩ * q i := Subtype.ext e
        rw [e', QuotientGroup.mk_mul, QuotientGroup.mk_mul, hcg, QuotientGroup.mk_inv,
          QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
        group
      have hrefl := lem_multiplicity_bound_perfect_aut (hQ i).1 φ hφ
      intro x hx
      have := congrArg (fun ψ : MulAut (Q i) => ((ψ ⟨x, hx⟩ : Q i) : G)) hrefl
      simp only [MulEquiv.refl_apply] at this
      replace this : u⁻¹ * c * x * (u⁻¹ * c)⁻¹ = x := this
      calc u⁻¹ * c * x = (u⁻¹ * c) * x * (u⁻¹ * c)⁻¹ * (u⁻¹ * c) := by group
        _ = x * (u⁻¹ * c) := by rw [this]
    refine ⟨⟨u⁻¹ * c, fun g hg => ?_⟩, u, huD, by group⟩
    have hle : (⨆ i, Q i) ≤ Subgroup.centralizer ({u⁻¹ * c} : Set G) := iSup_le fun i x hx => by
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]; exact hcen i x hx
    have := Subgroup.mem_centralizer_iff.1 (hle hg) _ (Set.mem_singleton _)
    exact this
  -- the fibre map
  have : ∀ i, Finite (MulAut (S i)) := fun i =>
    Finite.of_injective (fun φ : MulAut (S i) => (φ : S i → S i))
      (fun _ _ h => MulEquiv.ext (congrFun h))
  let Y₁ := (∀ i, MulAut (S i)) ⧸ Inn
  let α' : G → ∀ i, MulAut (S i) := fun a => if ha : a ∈ A₁ then α ⟨a, ha⟩ else 1
  let tf : G → Y₁ := fun a => (α' a : Y₁)
  let rep : Y₁ → G := fun t => if h : ∃ a, a ∈ A₁ ∧ tf a = t then Classical.choose h else 1
  have hrep : ∀ a ∈ A₁, rep (tf a) ∈ A₁ ∧ tf (rep (tf a)) = tf a := by
    intro a ha
    have h : ∃ a', a' ∈ A₁ ∧ tf a' = tf a := ⟨a, ha, rfl⟩
    simp only [rep, h, dite_true]
    exact Classical.choose_spec h
  let g₂ : G → C' := fun a =>
    if h : ∃ c₀ : C', ∃ u ∈ ⨆ i, Q i, (rep (tf a))⁻¹ * a = u * c₀ then Classical.choose h
    else ⟨1, fun g _ => by simp⟩
  have hg₂ : ∀ a ∈ A₁, ∃ u ∈ ⨆ i, Q i, (rep (tf a))⁻¹ * a = u * (g₂ a : G) := by
    intro a ha
    obtain ⟨hb, hbt⟩ := hrep a ha
    have hex : ∃ c₀ : C', ∃ u ∈ ⨆ i, Q i, (rep (tf a))⁻¹ * a = u * c₀ := by
      apply key _ (A₁.mul_mem (A₁.inv_mem hb) ha)
      have htf : ∀ z (hz : z ∈ A₁), tf z = (α ⟨z, hz⟩ : Y₁) := fun z hz => by
        simp only [tf, α']
        rw [dite_eq_left_of_eq_true (eq_true hz)]
      have h1 : ((α ⟨rep (tf a), hb⟩ : ∀ i, MulAut (S i)) : Y₁) = (α ⟨a, ha⟩ : Y₁) := by
        rw [← htf _ hb, ← htf _ ha]; exact hbt
      rw [QuotientGroup.eq] at h1
      have e : α ⟨(rep (tf a))⁻¹ * a, A₁.mul_mem (A₁.inv_mem hb) ha⟩ =
          (α ⟨rep (tf a), hb⟩)⁻¹ * α ⟨a, ha⟩ := by
        rw [← map_inv, ← map_mul]; rfl
      rw [e]; exact h1
    simp only [g₂, hex, dite_true]
    exact Classical.choose_spec hex
  have hstage2 : (⨆ i, Q i).relIndex A₁ ≤ Nat.card (Y₁ × C') := by
    refine relIndex_le_of_fiber (fun a => (tf a, g₂ a)) fun x hx y hy hxy => ?_
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨ht, hg⟩ := hxy
    obtain ⟨u, hu, hxu⟩ := hg₂ x hx
    obtain ⟨u', hu', hyu⟩ := hg₂ y hy
    rw [ht, hg] at hxu
    have hmem : u⁻¹ * u' ∈ ⨆ i, Q i := Subgroup.mul_mem _ (Subgroup.inv_mem _ hu) hu'
    have e : x⁻¹ * y = ((rep (tf y))⁻¹ * x)⁻¹ * ((rep (tf y))⁻¹ * y) := by group
    rw [e, hxu, hyu]
    have e : (u * (g₂ y : G))⁻¹ * (u' * (g₂ y : G)) =
        (g₂ y : G)⁻¹ * ((u⁻¹ * u') * (g₂ y : G)) := by group
    rw [e, ← (g₂ y).2 _ hmem, inv_mul_cancel_left]
    exact hmem
  have hcardY : Nat.card (Y₁ × C') =
      (∏ i, outCard (Q i ⧸ Subgroup.center (Q i))) * Nat.card C' := by
    rw [Nat.card_prod]
    congr 1
    show (Subgroup.pi Set.univ fun i => (MulAut.conj : S i →* MulAut (S i)).range).index = _
    rw [index_pi_dep]
    rfl
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ hDA₁ hA₁A₀]
  calc (⨆ i, Q i).relIndex A₁ * A₁.relIndex A₀ ≤
      ((∏ i, outCard (Q i ⧸ Subgroup.center (Q i))) * Nat.card C') * r ^ r :=
        Nat.mul_le_mul (hstage2.trans hcardY.le) hstage1
    _ = r ^ r * (∏ i, outCard (Q i ⧸ Subgroup.center (Q i))) * Nat.card C' := by ring

/-- `|Out|` is an isomorphism invariant. -/
theorem outCard_congr {S T : Type*} [Group S] [Group T] (e : S ≃* T) : outCard S = outCard T := by
  let Φ : MulAut S ≃* MulAut T :=
    { toFun := fun φ => (e.symm.trans φ).trans e
      invFun := fun ψ => (e.trans ψ).trans e.symm
      left_inv := fun φ => by ext x; simp
      right_inv := fun ψ => by ext x; simp
      map_mul' := fun φ ψ => by ext x; simp [MulAut.mul_def] }
  have h : (MulAut.conj : T →* MulAut T).range =
      (MulAut.conj : S →* MulAut S).range.map (Φ : MulAut S →* MulAut T) := by
    ext ψ
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨MulAut.conj (e.symm t), ⟨_, rfl⟩, ?_⟩
      ext x; simp [Φ]
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      refine ⟨e s, ?_⟩
      ext x; simp [Φ]
  unfold outCard
  rw [h, Subgroup.index_map_equiv]

end Normaliser

/-! ## The subdirect-product argument of `app:matrix-links` -/

section Links

variable {G : Type*} [Group G] {ι : Type*}

/-- The setting of the proof of `app:matrix-links`, in a group of full
preimages: `O ≤ M`; for each block `s`, `O ≤ Ks s ⊴ Ls s` and `M ≤ Ls s`; `Ls s` normalises `M`
and `M` normalises `O`; `M ∩ ⋂_s Ks s ≤ O` (the block actions are faithful modulo `O`); and every
block is bounded (`Ks s = Ls s`) or has a quasisimple local component `Ls s / Ks s`. -/
structure LinksSetting (O M : Subgroup G) (Ls Ks : ι → Subgroup G) : Prop where
  O_le_M : O ≤ M
  O_le_K : ∀ s, O ≤ Ks s
  K_le_L : ∀ s, Ks s ≤ Ls s
  M_le_L : ∀ s, M ≤ Ls s
  K_normal : ∀ s, ∀ l ∈ Ls s, ∀ k ∈ Ks s, l * k * l⁻¹ ∈ Ks s
  O_normal : ∀ m ∈ M, ∀ o ∈ O, m * o * m⁻¹ ∈ O
  M_normal : ∀ s, ∀ l ∈ Ls s, ∀ m ∈ M, l * m * l⁻¹ ∈ M
  faithful : ∀ m ∈ M, (∀ s, m ∈ Ks s) → m ∈ O
  local_dich : ∀ s, Ks s = Ls s ∨ IsQuasisimpleMod (Ls s) (Ks s)

/-- **`app:matrix-links`**, the dichotomy (`app:matrix-links`). The image of `M` in a quasisimple
local component `Ls s / Ks s` is normal, hence is the whole component or central.

elementary: the paper's argument, from `IsQuasisimple.le_center_of_normal`. -/
theorem links_dichotomy {O M : Subgroup G} {Ls Ks : ι → Subgroup G}
    (hS : LinksSetting O M Ls Ks) (s : ι) (hq : IsQuasisimpleMod (Ls s) (Ks s)) :
    Ls s ≤ M ⊔ Ks s ∨ ∀ m ∈ M, CentralMod (Ls s) (Ks s) m := by
  obtain ⟨-, hN, hqs⟩ := hq
  let φ := QuotientGroup.mk' ((Ks s).subgroupOf (Ls s))
  let X := (M.subgroupOf (Ls s)).map φ
  have hMn : (M.subgroupOf (Ls s)).Normal := ⟨fun m hm l => by
    rw [Subgroup.mem_subgroupOf] at hm ⊢
    exact hS.M_normal s l l.2 m hm⟩
  have hXn : X.Normal := hMn.map φ (QuotientGroup.mk'_surjective _)
  by_cases htop : X = ⊤
  · left
    intro l hl
    have hx : φ ⟨l, hl⟩ ∈ X := htop ▸ Subgroup.mem_top _
    obtain ⟨m, hm, hmeq⟩ := hx
    replace hm : (m : G) ∈ M := hm
    have hk := (QuotientGroup.eq).1 hmeq
    rw [Subgroup.mem_subgroupOf] at hk
    have e : l = (m : G) * ((m⁻¹ * ⟨l, hl⟩ : Ls s) : G) := by simp
    rw [e]
    exact Subgroup.mul_mem_sup hm hk
  · right
    have hc := hqs.le_center_of_normal hXn htop
    intro m hm
    rw [centralMod_iff hN (hS.M_le_L s hm)]
    exact hc ⟨⟨m, hS.M_le_L s hm⟩, Subgroup.mem_subgroupOf.2 hm, rfl⟩

/-- **`app:matrix-links`**, the diagonal identifications (`app:matrix-links`). If `Q` is
quasisimple modulo `O`, `O ≤ K ⊴ L`, `L/K` quasisimple and `Q·K = L`, then the kernel of
`Q → (L/K)/Z(L/K)` is the full preimage of `Z(Q/O)`: `q ∈ Q` is central in `L` modulo `K` iff it
is central in `Q` modulo `O`. Hence the kernels of the projections of a factor to its blocks
agree.

elementary: a normal subgroup of a quasisimple group is central or everything. -/
theorem links_diagonal {O Q K L : Subgroup G} (hQ : IsQuasisimpleMod Q O) (hOK : O ≤ K)
    (hL : IsQuasisimpleMod L K) (hQK : Q ⊔ K = L) {q : G} (hq : q ∈ Q) :
    CentralMod L K q ↔ CentralMod Q O q := by
  obtain ⟨hOQ, hON, hQqs⟩ := hQ
  obtain ⟨hKL, hKN, hLqs⟩ := hL
  have hQL : Q ≤ L := hQK ▸ le_sup_left
  have hqL : q ∈ L := hQL hq
  have hKn := normalizes_of_subgroupOf hKL hKN
  constructor
  · intro hc
    -- the elements of `Q` central modulo `K` in `L` form a normal subgroup of `Q`
    let ψ : Q →* L ⧸ K.subgroupOf L :=
      (QuotientGroup.mk' (K.subgroupOf L)).comp (Subgroup.inclusion hQL)
    let Nq : Subgroup Q := (Subgroup.center (L ⧸ K.subgroupOf L)).comap ψ
    have hNq : Nq.Normal := Subgroup.Normal.comap inferInstance ψ
    let X := Nq.map (QuotientGroup.mk' (O.subgroupOf Q))
    have hXn : X.Normal := hNq.map _ (QuotientGroup.mk'_surjective _)
    have hqN : (⟨q, hq⟩ : Q) ∈ Nq := (centralMod_iff hKN hqL).1 hc
    by_cases htop : X = ⊤
    · exfalso
      have hcen : Subgroup.center (L ⧸ K.subgroupOf L) = ⊤ := by
        refine center_eq_top_of_sup hKN hKL hQL hQK.ge fun x hx => ?_
        have hx' : QuotientGroup.mk' (O.subgroupOf Q) ⟨x, hx⟩ ∈ X := htop ▸ Subgroup.mem_top _
        obtain ⟨n, hn, hneq⟩ := hx'
        have ho := (QuotientGroup.eq).1 hneq
        rw [Subgroup.mem_subgroupOf] at ho
        have e : (⟨x, hx⟩ : Q) = n * (n⁻¹ * ⟨x, hx⟩) := by group
        have hk : ψ (n⁻¹ * ⟨x, hx⟩) = 1 := by
          show (QuotientGroup.mk _ : L ⧸ K.subgroupOf L) = 1
          rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
          exact hOK ho
        have : ψ ⟨x, hx⟩ ∈ Subgroup.center (L ⧸ K.subgroupOf L) := by
          rw [e, map_mul, hk, mul_one]; exact hn
        exact this
      obtain ⟨a, b, hab⟩ := hLqs.2.toNontrivial.exists_pair_ne
      apply hab
      induction a using QuotientGroup.induction_on with
      | H a =>
      induction b using QuotientGroup.induction_on with
      | H b =>
        rw [(QuotientGroup.eq_one_iff a).2 (hcen ▸ Subgroup.mem_top a),
          (QuotientGroup.eq_one_iff b).2 (hcen ▸ Subgroup.mem_top b)]
    · have hcen := hQqs.le_center_of_normal hXn htop
      rw [centralMod_iff hON hq]
      exact hcen ⟨_, hqN, rfl⟩
  · intro hc
    let Zq : Subgroup G :=
      { carrier := {g | g ∈ L ∧ q * g * q⁻¹ * g⁻¹ ∈ K}
        one_mem' := ⟨L.one_mem, by simp [K.one_mem]⟩
        mul_mem' := fun {a b} ha hb => ⟨L.mul_mem ha.1 hb.1, by
          have h1 := hKn a ha.1 _ hb.2
          have e : q * (a * b) * q⁻¹ * (a * b)⁻¹ =
              (q * a * q⁻¹ * a⁻¹) * (a * (q * b * q⁻¹ * b⁻¹) * a⁻¹) := by group
          rw [e]; exact K.mul_mem ha.2 h1⟩
        inv_mem' := fun {a} ha => ⟨L.inv_mem ha.1, by
          have h1 := hKn a⁻¹ (L.inv_mem ha.1) _ (K.inv_mem ha.2)
          have e : q * a⁻¹ * q⁻¹ * a⁻¹⁻¹ = a⁻¹ * (q * a * q⁻¹ * a⁻¹)⁻¹ * a⁻¹⁻¹ := by group
          rw [e]; exact h1⟩ }
    have h1 : Q ≤ Zq := fun g hg => ⟨hQL hg, hOK (hc g hg)⟩
    have h2 : K ≤ Zq := fun k hk => ⟨hKL hk, by
      have := hKn q hqL k hk
      have e : q * k * q⁻¹ * k⁻¹ = (q * k * q⁻¹) * k⁻¹ := rfl
      rw [e]; exact K.mul_mem this (K.inv_mem hk)⟩
    intro g hg
    exact ((hQK ▸ sup_le h1 h2 : L ≤ Zq) hg).2

end Links

end GroupIso.MatrixGroup
