import GroupIso.MatrixGroup.LC.Standard
import GroupIso.MatrixGroup.Alternating
import GroupIso.MatrixGroup.Nonalt.Defs

/-!
# `thm:large-component`, item 3: group theory

Abstract group theory for the proof of item 3 of `thm:large-component` (proof `thm:large-component`). Everything here is proved; the only cited axiom used is
`Cited.gmp17_simpleSection_bound` (through `perm_simpleSection_lt`, `thm:large-component`).

* `CQ A N` is the central quotient `(A/N)/Z(A/N)` of `A/N` (for `N ⊴ A`), and `CQIso A N A' N'`
  says that the central quotients of `A/N` and `A'/N'` are isomorphic; `CQNonalt A N` says that
  `(A/N)/Z(A/N)` is not isomorphic to any alternating group. `CQIso` transports
  `centralQuotCard` (`CQIso.card_eq`) and `CQNonalt` (`CQIso.nonalt`).
* `nonempty_centerQuot_equiv`: a surjection with central kernel from a quasisimple group
  identifies the central quotients (`thm:large-component`).
* `cqIso_of_sup`: if `Q/O` and `A/K` are quasisimple, `O ≤ K` and `Q K = A`, the central
  quotients of `Q/O` and `A/K` are isomorphic (a factor and its block image, `thm:large-component`).
* `cqIso_map_conj`: conjugation preserves the central quotient (`thm:large-component`).
* `cqNonalt_of_mulEquiv`: `A/N ≅ T` with `T/Z(T)` nonalternating.
* `not_cqNonalt_of_alt`: a quasisimple `A/N ≅ Alt_m` has `(A/N)/Z(A/N) ≅ Alt_m`
  (`Z(Alt_m) = 1` for `m ≥ 4`).
* `card_lt_three_pow_of_perm`: a nonalternating simple section of a group acting on `n` points,
  through a quotient map whose kernel contains the kernel of the action, has order `< 3^n`
  ([GMP17, Prop 6.1], `thm:large-component`).
* `factor_conj_eq_mod`: conjugation by an element normalising a central product
  `O·∏ Q_i` of groups quasisimple modulo `O` permutes the factors (`thm:large-component`), from
  `factor_conj_eq` applied in the quotient by `O`.
-/

namespace GroupIso.MatrixGroup.LCSel

open Subgroup GroupIso.MatrixGroup

section CQ

variable {G : Type*} [Group G]

/-- The central quotient `(A/N)/Z(A/N)` of `A/N`. -/
abbrev CQ (A N : Subgroup G) [(N.subgroupOf A).Normal] : Type _ :=
  (A ⧸ N.subgroupOf A) ⧸ Subgroup.center (A ⧸ N.subgroupOf A)

/-- The central quotients of `A/N` and `A'/N'` are isomorphic (`N ⊴ A`, `N' ⊴ A'`). -/
def CQIso (A N A' N' : Subgroup G) : Prop :=
  ∃ (_ : (N.subgroupOf A).Normal) (_ : (N'.subgroupOf A').Normal), Nonempty (CQ A N ≃* CQ A' N')

/-- The central quotient `(A/N)/Z(A/N)` is not isomorphic to any alternating group. -/
def CQNonalt (A N : Subgroup G) : Prop :=
  ∃ _ : (N.subgroupOf A).Normal, GroupIso.Deg2.IsNonalternating (CQ A N)

theorem CQIso.symm {A N A' N' : Subgroup G} (h : CQIso A N A' N') : CQIso A' N' A N := by
  obtain ⟨h1, h2, ⟨e⟩⟩ := h
  exact ⟨h2, h1, ⟨e.symm⟩⟩

theorem CQIso.trans {A N A' N' A'' N'' : Subgroup G} (h : CQIso A N A' N')
    (h' : CQIso A' N' A'' N'') : CQIso A N A'' N'' := by
  obtain ⟨h1, h2, ⟨e⟩⟩ := h
  obtain ⟨h2', h3, ⟨e'⟩⟩ := h'
  exact ⟨h1, h3, ⟨e.trans e'⟩⟩

theorem centralQuotCard_eq_card (A N : Subgroup G) [h : (N.subgroupOf A).Normal] :
    centralQuotCard A N = Nat.card (CQ A N) := by
  unfold centralQuotCard
  rw [dite_eq_left_of_eq_true (eq_true h)]

theorem CQIso.card_eq {A N A' N' : Subgroup G} (h : CQIso A N A' N') :
    centralQuotCard A N = centralQuotCard A' N' := by
  obtain ⟨h1, h2, ⟨e⟩⟩ := h
  rw [centralQuotCard_eq_card, centralQuotCard_eq_card]
  exact Nat.card_congr e.toEquiv

theorem CQIso.nonalt {A N A' N' : Subgroup G} (h : CQIso A N A' N') (hn : CQNonalt A N) :
    CQNonalt A' N' := by
  obtain ⟨h1, h2, ⟨e⟩⟩ := h
  obtain ⟨h1', hna⟩ := hn
  exact ⟨h2, fun n => ⟨fun e' => (hna n).false (e.trans e')⟩⟩

/-- Isomorphic groups have isomorphic central quotients. -/
theorem nonempty_centerQuot_congr {X Y : Type*} [Group X] [Group Y] (e : X ≃* Y) :
    Nonempty (X ⧸ Subgroup.center X ≃* Y ⧸ Subgroup.center Y) := by
  have hc : (Subgroup.center X).map e.toMonoidHom = Subgroup.center Y := Subgroup.map_center_eq e
  exact ⟨QuotientGroup.congr _ _ e hc⟩

/-- **Central quotients under central surjections** (`thm:large-component`): a surjection with
central kernel from a quasisimple group identifies the central quotients. An element whose
image is central has central commutators, and the commutator map with it is a homomorphism
from the perfect group into the centre, hence trivial. -/
theorem nonempty_centerQuot_equiv {X Y : Type*} [Group X] [Group Y] (f : X →* Y)
    (hf : Function.Surjective f) (hX : IsQuasisimple X) (hker : f.ker ≤ Subgroup.center X) :
    Nonempty (X ⧸ Subgroup.center X ≃* Y ⧸ Subgroup.center Y) := by
  set ψ := (QuotientGroup.mk' (Subgroup.center Y)).comp f with hψ
  have hψs : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hf
  have hkerψ : ψ.ker = Subgroup.center X := by
    apply le_antisymm
    · intro x hx
      have hx' : f x ∈ Subgroup.center Y := by
        rw [MonoidHom.mem_ker, hψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff] at hx
        exact hx
      have hc : ∀ y, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center X := fun y => hker (by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
          ← Subgroup.mem_center_iff.1 hx' (f y)]
        group)
      let c : X →* Subgroup.center X :=
        { toFun := fun y => ⟨x * y * x⁻¹ * y⁻¹, hc y⟩
          map_one' := by ext; simp
          map_mul' := fun y z => by
            ext
            have hw := Subgroup.mem_center_iff.1 (hc z) y⁻¹
            simp only [Subgroup.coe_mul]
            calc x * (y * z) * x⁻¹ * (y * z)⁻¹ =
                x * y * x⁻¹ * ((x * z * x⁻¹ * z⁻¹) * y⁻¹) := by group
              _ = x * y * x⁻¹ * (y⁻¹ * (x * z * x⁻¹ * z⁻¹)) := by rw [hw]
              _ = x * y * x⁻¹ * y⁻¹ * (x * z * x⁻¹ * z⁻¹) := by group }
      have hle : commutator X ≤ c.ker := Group.Abelianization.commutator_le_ker c
      rw [hX.1] at hle
      rw [Subgroup.mem_center_iff]
      intro y
      have h1 : c y = 1 := hle (Subgroup.mem_top y)
      have h2 : x * y * x⁻¹ * y⁻¹ = 1 := congrArg Subtype.val h1
      have h3 : x * y = y * x := by
        calc x * y = x * y * x⁻¹ * y⁻¹ * (y * x) := by group
          _ = y * x := by rw [h2, one_mul]
      exact h3.symm
    · intro z hz
      rw [MonoidHom.mem_ker, hψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Subgroup.map_center_le_center hf ⟨z, hz, rfl⟩
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hkerψ.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective ψ hψs)⟩

/-- **A factor and its block image have isomorphic central quotients** (`app:matrix-links`, `thm:large-component`). If `Q/O` and `A/K` are quasisimple, `O ≤ K ≤ A` and `Q K = A`, then
`(Q/O)/Z(Q/O) ≅ (A/K)/Z(A/K)`: the map `Q/O → A/K` is onto, and its kernel is a proper normal
subgroup of the quasisimple `Q/O`, hence central. -/
theorem cqIso_of_sup {Q O A K : Subgroup G} (hQA : Q ≤ A) (hOK : O ≤ K) (hKA : K ≤ A)
    (himg : Q ⊔ K = A) (hQ : IsQuasisimpleMod Q O) (hA : IsQuasisimpleMod A K) :
    CQIso Q O A K := by
  obtain ⟨-, hNO, hqQ⟩ := hQ
  obtain ⟨-, hNK, hqA⟩ := hA
  refine ⟨hNO, hNK, ?_⟩
  let f : Q ⧸ O.subgroupOf Q →* A ⧸ K.subgroupOf A :=
    QuotientGroup.map _ _ (Subgroup.inclusion hQA) (fun x hx => by
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      exact hOK (Subgroup.mem_subgroupOf.1 hx))
  have hsurj : Function.Surjective f := by
    intro a
    induction a using QuotientGroup.induction_on with
    | H a =>
      have htop : Q.subgroupOf A ⊔ K.subgroupOf A = ⊤ := by
        rw [← Subgroup.subgroupOf_sup hQA hKA, himg, Subgroup.subgroupOf_self]
      have ha : a ∈ Q.subgroupOf A ⊔ K.subgroupOf A := htop ▸ Subgroup.mem_top a
      obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 ha
      refine ⟨QuotientGroup.mk ⟨y, Subgroup.mem_subgroupOf.1 hy⟩, ?_⟩
      show QuotientGroup.mk (Subgroup.inclusion hQA ⟨y, _⟩) = _
      rw [QuotientGroup.eq]
      have : (Subgroup.inclusion hQA ⟨(y : G), Subgroup.mem_subgroupOf.1 hy⟩)⁻¹ * (y * z) = z := by
        apply Subtype.ext; simp
      rw [this]; exact hz
  have hker : f.ker ≤ Subgroup.center (Q ⧸ O.subgroupOf Q) := by
    apply hqQ.le_center_of_normal (MonoidHom.normal_ker f)
    intro htop
    have hall : ∀ a : A ⧸ K.subgroupOf A, a = 1 := by
      intro a
      obtain ⟨x, rfl⟩ := hsurj a
      exact (MonoidHom.mem_ker).1 (htop ▸ Subgroup.mem_top x)
    obtain ⟨a, b, hab⟩ := hqA.2.toNontrivial.exists_pair_ne
    apply hab
    induction a using QuotientGroup.induction_on with
    | H a =>
    induction b using QuotientGroup.induction_on with
    | H b => rw [hall a, hall b]
  exact nonempty_centerQuot_equiv f hsurj hqQ hker

/-- **Conjugation preserves the central quotient** (`thm:large-component`). -/
theorem cqIso_map_conj (c : G) (A N : Subgroup G) [hN : (N.subgroupOf A).Normal] :
    CQIso A N (A.map (MulAut.conj c).toMonoidHom) (N.map (MulAut.conj c).toMonoidHom) := by
  set φ : G →* G := (MulAut.conj c).toMonoidHom with hφ
  have hφi : Function.Injective φ := (MulAut.conj c).injective
  let e : A ≃* A.map φ := A.equivMapOfInjective φ hφi
  have he : (N.subgroupOf A).map e.toMonoidHom = (N.map φ).subgroupOf (A.map φ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Subgroup.mem_subgroupOf]
      exact ⟨y, Subgroup.mem_subgroupOf.1 hy, rfl⟩
    · intro hx
      rw [Subgroup.mem_subgroupOf] at hx
      obtain ⟨n, hn, hnx⟩ := hx
      obtain ⟨y, hy, hyx⟩ := x.2
      have hny : n = y := hφi (hnx.trans hyx.symm)
      subst hny
      refine ⟨⟨n, hy⟩, Subgroup.mem_subgroupOf.2 hn, ?_⟩
      apply Subtype.ext
      exact hyx
  have hN' : ((N.map φ).subgroupOf (A.map φ)).Normal := by
    rw [← he]; exact hN.map _ e.surjective
  refine ⟨hN, hN', ?_⟩
  exact nonempty_centerQuot_congr (QuotientGroup.congr _ _ e he)

/-- A quotient `A/N` isomorphic to `T` with `T/Z(T)` nonalternating has a nonalternating central
quotient. -/
theorem cqNonalt_of_mulEquiv {A N : Subgroup G} [hN : (N.subgroupOf A).Normal] {T : Type*}
    [Group T] (e : A ⧸ N.subgroupOf A ≃* T)
    (hT : GroupIso.Deg2.IsNonalternating (T ⧸ Subgroup.center T)) : CQNonalt A N := by
  obtain ⟨e'⟩ := nonempty_centerQuot_congr e
  exact ⟨hN, fun n => ⟨fun e'' => (hT n).false (e'.symm.trans e'')⟩⟩

/-- **A quasisimple alternating quotient has an alternating central quotient**: if `A/N` is
quasisimple and isomorphic to `Alt_m`, then `m ≥ 4`, `Z(Alt_m) = 1` and
`(A/N)/Z(A/N) ≅ Alt_m`. -/
theorem not_cqNonalt_of_alt {A N : Subgroup G} [(N.subgroupOf A).Normal] {m : ℕ}
    (hq : IsQuasisimple (A ⧸ N.subgroupOf A)) (ι : A ⧸ N.subgroupOf A ≃* alternatingGroup (Fin m)) :
    ¬ CQNonalt A N := by
  rintro ⟨_, hna⟩
  have hqa : IsQuasisimple (alternatingGroup (Fin m)) := LC.isQuasisimple_of_mulEquiv ι hq
  have hm : 4 ≤ m := by
    by_contra hm
    have hcomm : IsMulCommutative (alternatingGroup (Fin m)) :=
      (alternatingGroup.isMulCommutative_iff_card_le_three).2 (by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    have htop : Subgroup.center (alternatingGroup (Fin m)) = ⊤ :=
      Subgroup.center_eq_top_iff.2 hcomm
    obtain ⟨a, b, hab⟩ := hqa.2.toNontrivial.exists_pair_ne
    apply hab
    induction a using QuotientGroup.induction_on with
    | H a =>
    induction b using QuotientGroup.induction_on with
    | H b =>
      rw [(QuotientGroup.eq_one_iff a).2 (htop ▸ Subgroup.mem_top a),
        (QuotientGroup.eq_one_iff b).2 (htop ▸ Subgroup.mem_top b)]
  have hc : Subgroup.center (alternatingGroup (Fin m)) = ⊥ :=
    alternatingGroup.center_eq_bot (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hm)
  obtain ⟨e⟩ := nonempty_centerQuot_congr ι
  exact (hna m).false (e.trans ((QuotientGroup.quotientMulEquivOfEq hc).trans
    QuotientGroup.quotientBot))

end CQ

/-! ### Simple sections of permutation groups -/

/-- **Simple sections of a group acting on `n` points** ([GMP17, Prop 6.1] through
`perm_simpleSection_lt`, `thm:large-component`). Let `φ : A → Sym(X)` be an action on a finite set,
and `ψ : A ↠ B` a surjection onto a nonalternating simple group whose kernel contains the kernel
of the action. Then `B` is a simple quotient of the permutation group `φ(A) ≤ Sym(X)`, so
`|B| < 3^{|X|}`. -/
theorem card_lt_three_pow_of_perm {A B X : Type*} [Group A] [Group B] [Fintype X]
    (φ : A →* Equiv.Perm X) (ψ : A →* B) (hψ : Function.Surjective ψ) (hker : φ.ker ≤ ψ.ker)
    (hs : IsSimpleGroup B) (hna : GroupIso.MatrixGroup.IsNonalternating B) :
    Nat.card B < 3 ^ Fintype.card X := by
  set n := Fintype.card X
  let φ' : A →* Equiv.Perm (Fin n) :=
    (Equiv.permCongrHom (Fintype.equivFin X)).toMonoidHom.comp φ
  have hker' : φ'.ker ≤ ψ.ker := by
    intro x hx
    apply hker
    rw [MonoidHom.mem_ker] at hx ⊢
    exact (Equiv.permCongrHom (Fintype.equivFin X)).injective (hx.trans (map_one _).symm)
  let J : Subgroup (Equiv.Perm (Fin n)) := φ'.range
  let χ : J →* B := (QuotientGroup.lift φ'.ker ψ hker').comp
    (QuotientGroup.quotientKerEquivRange φ').symm.toMonoidHom
  have hχ : Function.Surjective χ := by
    intro b
    obtain ⟨a, rfl⟩ := hψ b
    refine ⟨QuotientGroup.quotientKerEquivRange φ' (QuotientGroup.mk a), ?_⟩
    simp [χ]
  let eB : J ⧸ χ.ker ≃* B := QuotientGroup.quotientKerEquivOfSurjective χ hχ
  have hs' : IsSimpleGroup (J ⧸ χ.ker) := by
    exact eB.isSimpleGroup
  have hna' : GroupIso.MatrixGroup.IsNonalternating (J ⧸ χ.ker) := hna.congr eB.symm
  have := perm_simpleSection_lt n J χ.ker hs' hna'
  rwa [Nat.card_congr eB.toEquiv] at this

/-! ### Conjugation permutes the factors of a central product modulo `O` -/

section FactorPerm

variable {G : Type*} [Group G] {r : ℕ}

/-- **Conjugation permutes the factors** of a central product modulo `O` (`thm:large-component`:
"Conjugation by `G` permutes the factors"). Let `O ⊴ Hh`, and let `Q_i` (`O ≤ Q_i ≤ Hh`) be
quasisimple modulo `O`, commuting modulo `O`, with `O·∏ Q_i` normalised by `Hh`. Then for
`a ∈ Hh`, `a Q_i a⁻¹` is one of the `Q_k`. This is `factor_conj_eq` in `Hh/O`. -/
theorem factor_conj_eq_mod (O Hh : Subgroup G) (Q : Fin r → Subgroup G)
    [hON : (O.subgroupOf Hh).Normal] (hOH : O ≤ Hh) (hQO : ∀ i, O ≤ Q i) (hQH : ∀ i, Q i ≤ Hh)
    (hQ : ∀ i, IsQuasisimpleMod (Q i) O)
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y * x⁻¹ * y⁻¹ ∈ O)
    (hnorm : ∀ b ∈ Hh, ∀ c ∈ O ⊔ ⨆ i, Q i, b * c * b⁻¹ ∈ O ⊔ ⨆ i, Q i)
    {a : G} (ha : a ∈ Hh) (i : Fin r) :
    ∃ k, (Q i).map (MulAut.conj a).toMonoidHom = Q k := by
  classical
  have hOn := normalizes_of_subgroupOf hOH hON
  set π : Hh →* Hh ⧸ O.subgroupOf Hh := QuotientGroup.mk' (O.subgroupOf Hh) with hπ
  let bar : Subgroup G → Subgroup (Hh ⧸ O.subgroupOf Hh) := fun A => (A.subgroupOf Hh).map π
  have hbar_mem : ∀ (A : Subgroup G) (x : Hh), (x : G) ∈ A → π x ∈ bar A := fun A x hx =>
    ⟨x, Subgroup.mem_subgroupOf.2 hx, rfl⟩
  -- the correspondence between subgroups containing `O` and subgroups of the quotient
  have hcomap : ∀ A : Subgroup G, O ≤ A → (bar A).comap π = A.subgroupOf Hh := by
    intro A hA
    simp only [bar, hπ]
    rw [QuotientGroup.comap_map_mk']
    exact sup_eq_right.2 fun x hx => Subgroup.mem_subgroupOf.2 (hA (Subgroup.mem_subgroupOf.1 hx))
  have hinj : ∀ A B : Subgroup G, O ≤ A → A ≤ Hh → O ≤ B → B ≤ Hh → bar A = bar B → A = B := by
    intro A B hA hAH hB hBH h
    have h1 : A.subgroupOf Hh = B.subgroupOf Hh := by rw [← hcomap A hA, ← hcomap B hB, h]
    have h2 := Subgroup.subgroupOf_inj.1 h1
    rwa [inf_eq_left.2 hAH, inf_eq_left.2 hBH] at h2
  -- the images of the factors are quasisimple
  have hqs : ∀ j, IsQuasisimple (bar (Q j)) := by
    intro j
    obtain ⟨-, hNj, hqj⟩ := hQ j
    let ψ : Q j →* bar (Q j) :=
      MonoidHom.codRestrict (π.comp (Subgroup.inclusion (hQH j))) (bar (Q j))
        (fun x => hbar_mem (Q j) _ x.2)
    have hψs : Function.Surjective ψ := by
      rintro ⟨_, z, hz, rfl⟩
      refine ⟨⟨z, Subgroup.mem_subgroupOf.1 hz⟩, ?_⟩
      apply Subtype.ext
      rfl
    have hψk : ψ.ker = O.subgroupOf (Q j) := by
      ext x
      rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      constructor
      · intro hx
        have hx' : π (Subgroup.inclusion (hQH j) x) = 1 := congrArg Subtype.val hx
        rw [hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
          Subgroup.mem_subgroupOf] at hx'
        exact hx'
      · intro hx
        apply Subtype.ext
        show π (Subgroup.inclusion (hQH j) x) = 1
        rw [hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
        exact hx
    let e : (Q j ⧸ O.subgroupOf (Q j)) ≃* bar (Q j) :=
      (QuotientGroup.quotientMulEquivOfEq hψk.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ hψs)
    exact LC.isQuasisimple_of_mulEquiv e hqj
  -- the images commute
  have hcomm' : ∀ j k, j ≠ k → ∀ x ∈ bar (Q j), ∀ y ∈ bar (Q k), x * y = y * x := by
    rintro j k hjk _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hπ, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have := hcomm k j (Ne.symm hjk) _ ((Q k).inv_mem (Subgroup.mem_subgroupOf.1 hy)) _
      ((Q j).inv_mem (Subgroup.mem_subgroupOf.1 hx))
    convert this using 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv]
    group
  -- the product of the images is the image of the product
  set C : Subgroup G := O ⊔ ⨆ j, Q j with hC
  have hCH : C ≤ Hh := sup_le hOH (iSup_le hQH)
  have hsup : (⨆ j, bar (Q j)) = bar C := by
    apply le_antisymm
    · exact iSup_le fun j => Subgroup.map_mono fun x hx =>
        Subgroup.mem_subgroupOf.2 ((le_iSup Q j).trans le_sup_right (Subgroup.mem_subgroupOf.1 hx))
    · rw [Subgroup.map_le_iff_le_comap]
      let M : Subgroup G := ((⨆ j, bar (Q j)).comap π).map Hh.subtype
      have hCM : C ≤ M := by
        refine sup_le (fun o ho => ⟨⟨o, hOH ho⟩, ?_, rfl⟩) (iSup_le fun j q hq =>
          ⟨⟨q, hQH j hq⟩, ?_, rfl⟩)
        · show π ⟨o, hOH ho⟩ ∈ ⨆ j, bar (Q j)
          rw [hπ, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 ho)]
          exact Subgroup.one_mem _
        · exact le_iSup (fun j => bar (Q j)) j (hbar_mem (Q j) ⟨q, hQH j hq⟩ hq)
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hCM (Subgroup.mem_subgroupOf.1 hx)
      have : y = x := Subtype.ext hyx
      rwa [← this]
  have hconjC : ∀ b : Hh, ∀ g ∈ bar C, π b * g * (π b)⁻¹ ∈ bar C := by
    rintro b _ ⟨z, hz, rfl⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    refine hbar_mem C _ ?_
    exact hnorm b b.2 z (Subgroup.mem_subgroupOf.1 hz)
  have ha1 : ∀ g ∈ ⨆ j, bar (Q j), π ⟨a, ha⟩ * g * (π ⟨a, ha⟩)⁻¹ ∈ ⨆ j, bar (Q j) := by
    rw [hsup]; exact hconjC ⟨a, ha⟩
  have ha2 : ∀ g ∈ ⨆ j, bar (Q j), (π ⟨a, ha⟩)⁻¹ * g * (π ⟨a, ha⟩)⁻¹⁻¹ ∈ ⨆ j, bar (Q j) := by
    rw [hsup]
    intro g hg
    have := hconjC (⟨a, ha⟩⁻¹) g hg
    rwa [map_inv] at this
  obtain ⟨k, hk⟩ := factor_conj_eq (fun j => bar (Q j)) hqs hcomm' ha1 ha2 i
  refine ⟨k, hinj _ _ ?_ ?_ (hQO k) (hQH k) ?_⟩
  · intro o ho
    refine ⟨a⁻¹ * o * a, hQO i ?_, ?_⟩
    · have := hOn a⁻¹ (Hh.inv_mem ha) o ho
      rwa [inv_inv] at this
    · simp [MulAut.conj_apply]; group
  · rintro _ ⟨q, hq, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact Hh.mul_mem (Hh.mul_mem ha (hQH i hq)) (Hh.inv_mem ha)
  · rw [← hk]
    simp only [bar]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hy' : (y : G) ∈ (Q i).map (MulAut.conj a).toMonoidHom := hy
      obtain ⟨q, hq, hqy⟩ := hy'
      refine ⟨π ⟨q, hQH i hq⟩, hbar_mem (Q i) _ hq, ?_⟩
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hqy ⊢
      rw [← map_inv, ← map_mul, ← map_mul]
      congr 1
      apply Subtype.ext
      simpa using hqy
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨⟨a, ha⟩ * w * ⟨a, ha⟩⁻¹, ?_, ?_⟩
      · show ((⟨a, ha⟩ * w * ⟨a, ha⟩⁻¹ : Hh) : G) ∈ (Q i).map (MulAut.conj a).toMonoidHom
        exact ⟨w, Subgroup.mem_subgroupOf.1 hw, by simp [MulAut.conj_apply]⟩
      · simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        rw [map_mul, map_mul, map_inv]

end FactorPerm

end GroupIso.MatrixGroup.LCSel
