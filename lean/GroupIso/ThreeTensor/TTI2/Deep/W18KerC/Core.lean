import GroupIso.MatrixGroup.LC.SelGroup

/-!
# Components centralise the normal subgroups they do not lie in

Abstract group theory for `W16RunFacts.kerComm_mod_R`: the passage from the kernel `R` of the
action on the original composition factors to the kernel `K` of the action on the arguments in
the proof of `tensor:affine-normalization` (`tensor:restriction-c-r`), which the paper does not write
out. Everything here is proved; the only cited axiom used is `Cited.gmp17_simpleSection_bound`
(through `LCSel.card_lt_three_pow_of_perm`, as in the proof of `thm:large-component`).

* `comm_factor_mem`: in a group `G`, let `Q_1, …, Q_r` be quasisimple subgroups commuting
  pairwise, whose product is normal in `G`, and let `K ⊴ G`. Then `[Q_i, K] ≤ [K, K]`: either
  `Q_i ≤ K`, or `K` normalises `Q_i` (conjugation permutes the factors, and a factor moved by `K`
  would be congruent modulo `K` to a factor commuting with it, hence lie in `K`), `Q_i ∩ K` is a
  proper normal subgroup of `Q_i`, hence central, and the three-subgroup lemma gives
  `[Q_i, K] = [[Q_i, Q_i], K] = 1`.
* `comm_sup_mem`: hence `[Q K, K] ≤ [K, K]` for `Q = ∏ Q_i`.
* `comm_sup_mem_mod`: the same modulo a normal subgroup `O`, for factors quasisimple modulo `O`
  and commuting modulo `O`: `[(O ∏ Q_i) K, K] ≤ O [K, K]` (in `G/O`).
* `le_sup_of_large` (`thm:large-component`, the argument of `LCSel.localS_le_nblk_sup` and
  `LCSel.centralC_not_le_blockKer`): let `K ≤ A` with `A/K` quasisimple, its central quotient
  nonalternating of order `> B`; let `C, N` be normal subgroups with `[N : C] ≤ B`, and let
  `G/N` act faithfully on a set `X` with `3^{|X|} ≤ B`. Then `A ≤ C K`: the image of `A ∩ N` in
  `A/K` is normal, and if it were central, the central quotient of `A/K` would be a simple
  nonalternating section of a permutation group of degree `|X|`, of order `< 3^{|X|}`
  ([GMP17, Prop 6.1]); so `A ≤ N K`, and then the image of `A ∩ C` is all of `A/K`, since
  otherwise the central quotient would be a quotient of `(A ∩ N)/(A ∩ C)`, of order `≤ [N : C]`.
* `core_comm`: the combination: if `D̂ ≤ K ⨆_j A_j` for such `A_j`, then `[D̂, K] ≤ O [K, K]`.
-/

namespace GroupIso.W18KerC

open Subgroup commutatorElement GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel

section Exact

variable {G : Type*} [Group G]

/-- **A quasisimple factor of a normal central product and a normal subgroup `K`**:
`[Q_i, K] ≤ [K, K]`. -/
theorem comm_factor_mem {K : Subgroup G} [hK : K.Normal] {r : ℕ} (Q : Fin r → Subgroup G)
    (hQ : ∀ i, IsQuasisimple (Q i))
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y = y * x)
    (hnorm : ∀ a : G, ∀ g ∈ ⨆ i, Q i, a * g * a⁻¹ ∈ ⨆ i, Q i) (i : Fin r) :
    ∀ q ∈ Q i, ∀ k ∈ K, q * k * q⁻¹ * k⁻¹ ∈ ⁅K, K⁆ := by
  by_cases hle : Q i ≤ K
  · intro q hq k hk
    exact Subgroup.commutator_mem_commutator (hle hq) hk
  -- `K` normalises `Q i`
  have hstab : ∀ k ∈ K, ∀ x ∈ Q i, k * x * k⁻¹ ∈ Q i := by
    intro k hk x hx
    obtain ⟨j, hj⟩ := factor_conj_eq Q hQ hcomm (a := k) (fun g hg => hnorm k g hg)
      (fun g hg => hnorm k⁻¹ g hg) i
    by_cases hji : j = i
    · subst hji
      rw [← hj]
      exact ⟨x, hx, by simp [MulAut.conj_apply]⟩
    exfalso
    apply hle
    -- otherwise `Q i` is perfect modulo `K` and commutative modulo `K`
    have hc : ⁅Q i, Q i⁆ ≤ K := by
      rw [Subgroup.commutator_le]
      intro x hx y hy
      have hx' : k * x * k⁻¹ ∈ Q j := by
        rw [← hj]; exact ⟨x, hx, by simp [MulAut.conj_apply]⟩
      have hxy := hcomm j i hji _ hx' y hy
      refine (QuotientGroup.eq_one_iff (⁅x, y⁆ : G)).1 ?_
      have hkx : (QuotientGroup.mk (k * x * k⁻¹) : G ⧸ K) = QuotientGroup.mk x := by
        rw [QuotientGroup.eq]
        have : (k * x * k⁻¹)⁻¹ * x = k * (x⁻¹ * k⁻¹ * x) := by group
        rw [this]
        exact K.mul_mem hk (hK.conj_mem _ (K.inv_mem hk) x⁻¹ |> fun h => by simpa using h)
      have e1 : (QuotientGroup.mk (k * x * k⁻¹) : G ⧸ K) * QuotientGroup.mk y =
          QuotientGroup.mk y * QuotientGroup.mk (k * x * k⁻¹) := by
        rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, hxy]
      rw [hkx] at e1
      rw [commutatorElement_def, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
        QuotientGroup.mk_inv, QuotientGroup.mk_inv, e1]
      group
    rw [← (hQ i).commutator_self]
    exact hc
  -- `Q i ∩ K` is central in `Q i`
  have hPn : ∀ q ∈ Q i, ∀ x ∈ Q i ⊓ K, q * x * q⁻¹ ∈ Q i ⊓ K := fun q hq x hx =>
    ⟨(Q i).mul_mem ((Q i).mul_mem hq hx.1) ((Q i).inv_mem hq), hK.conj_mem x hx.2 q⟩
  rcases (hQ i).eq_or_commute inf_le_left hPn with heq | hcen
  · exact absurd (heq ▸ inf_le_right) hle
  -- `[Q i, K] ≤ Q i ∩ K`
  have hQK : ⁅Q i, K⁆ ≤ Q i ⊓ K := by
    rw [Subgroup.commutator_le]
    intro q hq k hk
    refine ⟨?_, ?_⟩
    · have e : ⁅q, k⁆ = q * (k * q⁻¹ * k⁻¹) := by rw [commutatorElement_def]; group
      rw [e]
      exact (Q i).mul_mem hq (hstab k hk _ ((Q i).inv_mem hq))
    · rw [commutatorElement_def]
      exact K.mul_mem (hK.conj_mem k hk q) (K.inv_mem hk)
  have h1 : (⁅⁅Q i, K⁆, Q i⁆ : Subgroup G) = ⊥ := by
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro q hq
    exact (hcen x (hQK hx) q hq).symm
  have h2 : (⁅⁅K, Q i⁆, Q i⁆ : Subgroup G) = ⊥ := by rw [Subgroup.commutator_comm K]; exact h1
  have h3 : (⁅⁅Q i, Q i⁆, K⁆ : Subgroup G) = ⊥ :=
    Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
  rw [(hQ i).commutator_self] at h3
  intro q hq k hk
  have : ⁅q, k⁆ ∈ ⁅Q i, K⁆ := Subgroup.commutator_mem_commutator hq hk
  rw [h3, Subgroup.mem_bot] at this
  change ⁅q, k⁆ ∈ ⁅K, K⁆
  rw [this]
  exact Subgroup.one_mem _

/-- The elements `c` with `[c, K] ≤ M`, for `M ⊴ G` and `K ⊴ G`, form a subgroup. -/
def commSub (K M : Subgroup G) [K.Normal] [M.Normal] : Subgroup G where
  carrier := {c | ∀ k ∈ K, c * k * c⁻¹ * k⁻¹ ∈ M}
  one_mem' := fun k _ => by simp [M.one_mem]
  mul_mem' := fun {a b} ha hb k hk => by
    have e : a * b * k * (a * b)⁻¹ * k⁻¹ =
        a * (b * k * b⁻¹ * k⁻¹) * a⁻¹ * (a * k * a⁻¹ * k⁻¹) := by group
    rw [e]
    exact M.mul_mem (‹M.Normal›.conj_mem _ (hb k hk) a) (ha k hk)
  inv_mem' := fun {a} ha k hk => by
    have hk' : a⁻¹ * k * a ∈ K := by simpa using ‹K.Normal›.conj_mem k hk a⁻¹
    have e : a⁻¹ * k * a⁻¹⁻¹ * k⁻¹ = (a * (a⁻¹ * k * a) * a⁻¹ * (a⁻¹ * k * a)⁻¹)⁻¹ := by group
    rw [e]
    exact M.inv_mem (ha _ hk')

/-- **`[Q K, K] ≤ [K, K]`** for a normal central product `Q = ∏ Q_i` of quasisimple groups. -/
theorem comm_sup_mem {K : Subgroup G} [K.Normal] {r : ℕ} (Q : Fin r → Subgroup G)
    (hQ : ∀ i, IsQuasisimple (Q i))
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y = y * x)
    (hnorm : ∀ a : G, ∀ g ∈ ⨆ i, Q i, a * g * a⁻¹ ∈ ⨆ i, Q i) :
    ∀ c ∈ (⨆ i, Q i) ⊔ K, ∀ k ∈ K, c * k * c⁻¹ * k⁻¹ ∈ ⁅K, K⁆ := by
  have hle : (⨆ i, Q i) ⊔ K ≤ commSub K ⁅K, K⁆ := by
    refine sup_le (iSup_le fun i q hq => comm_factor_mem Q hQ hcomm hnorm i q hq) ?_
    intro c hc k hk
    exact Subgroup.commutator_mem_commutator hc hk
  exact fun c hc => hle hc

end Exact

section Mod

variable {G : Type*} [Group G]

/-- A subgroup quasisimple modulo `O` has quasisimple image in `G/O`. -/
theorem isQuasisimple_map_mk {O Q : Subgroup G} [O.Normal] (hQ : IsQuasisimpleMod Q O) :
    IsQuasisimple (Q.map (QuotientGroup.mk' O)) := by
  obtain ⟨hOQ, hN, hq⟩ := hQ
  let φ : Q →* G ⧸ O := (QuotientGroup.mk' O).comp Q.subtype
  have hker : φ.ker = O.subgroupOf Q := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    simp [φ, QuotientGroup.eq_one_iff]
  have hrange : φ.range = Q.map (QuotientGroup.mk' O) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  exact LC.isQuasisimple_of_mulEquiv
    (((QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivRange φ)).trans (MulEquiv.subgroupCongr hrange)) hq

/-- **`[(O ∏ Q_i) K, K] ≤ O [K, K]`** for factors quasisimple modulo a normal subgroup `O` and
commuting modulo `O`, with `O ∏ Q_i ⊴ G` (`comm_sup_mem` in `G/O`). -/
theorem comm_sup_mem_mod {O K : Subgroup G} [O.Normal] [K.Normal] {r : ℕ}
    (Q : Fin r → Subgroup G) (hQ : ∀ i, IsQuasisimpleMod (Q i) O)
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y * x⁻¹ * y⁻¹ ∈ O)
    (hnorm : ∀ a : G, ∀ g ∈ O ⊔ ⨆ i, Q i, a * g * a⁻¹ ∈ O ⊔ ⨆ i, Q i) :
    ∀ c ∈ (O ⊔ ⨆ i, Q i) ⊔ K, ∀ k ∈ K, c * k * c⁻¹ * k⁻¹ ∈ O ⊔ ⁅K, K⁆ := by
  set π := QuotientGroup.mk' O with hπ
  have hπs : Function.Surjective π := QuotientGroup.mk'_surjective O
  have hKb : (K.map π).Normal := ‹K.Normal›.map π hπs
  have hOb : O.map π = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, hπ, QuotientGroup.ker_mk']
  have hsup : (O ⊔ ⨆ i, Q i).map π = ⨆ i, (Q i).map π := by
    rw [Subgroup.map_sup, hOb, bot_sup_eq, Subgroup.map_iSup]
  have hQb : ∀ i, IsQuasisimple ((Q i).map π) := fun i => isQuasisimple_map_mk (hQ i)
  have hcommb : ∀ i k, i ≠ k → ∀ x ∈ (Q i).map π, ∀ y ∈ (Q k).map π, x * y = y * x := by
    rintro i k hik _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have h := hcomm i k hik x hx y hy
    have h1 : π (x * y * x⁻¹ * y⁻¹) = 1 := by
      rw [hπ, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact h
    simp only [map_mul, map_inv] at h1
    have := congrArg (· * π y * π x) h1
    simpa [mul_assoc] using this
  have hnormb : ∀ a : G ⧸ O, ∀ g ∈ ⨆ i, (Q i).map π, a * g * a⁻¹ ∈ ⨆ i, (Q i).map π := by
    intro a g hg
    obtain ⟨a, rfl⟩ := hπs a
    rw [← hsup] at hg ⊢
    obtain ⟨g, hg, rfl⟩ := hg
    exact ⟨a * g * a⁻¹, hnorm a g hg, by simp⟩
  intro c hc k hk
  have hcb : π c ∈ (⨆ i, (Q i).map π) ⊔ K.map π := by
    rw [← hsup, ← Subgroup.map_sup]; exact ⟨c, hc, rfl⟩
  have h := comm_sup_mem (K := K.map π) (fun i => (Q i).map π) hQb hcommb hnormb (π c) hcb (π k)
    ⟨k, hk, rfl⟩
  rw [← Subgroup.map_commutator] at h
  have h' : c * k * c⁻¹ * k⁻¹ ∈ (⁅K, K⁆.map π).comap π := by
    rw [Subgroup.mem_comap]
    simpa using h
  rwa [hπ, QuotientGroup.comap_map_mk'] at h'

end Mod

section Large

variable {G : Type*} [Group G] [Finite G]

/-- **A large quasisimple section above `K` lies in `C K`** (`thm:large-component`, the argument of
`LCSel.localS_le_nblk_sup` and `LCSel.centralC_not_le_blockKer`). -/
theorem le_sup_of_large {A K N C : Subgroup G} [K.Normal] [N.Normal] [C.Normal]
    (hq : IsQuasisimpleMod A K) (hna : CQNonalt A K)
    {X : Type*} [Fintype X] (φ : G →* Equiv.Perm X) (hφ : φ.ker ≤ N) {B : ℕ}
    (hB1 : 3 ^ Fintype.card X ≤ B) (hB2 : C.relIndex N ≤ B) (hbig : B < centralQuotCard A K) :
    A ≤ C ⊔ K := by
  obtain ⟨hKA, hKn, hqs⟩ := hq
  have hnorm : ∀ M : Subgroup G, M.Normal →
      ((M.subgroupOf A).map (QuotientGroup.mk' (K.subgroupOf A))).Normal := fun M hM =>
    (Subgroup.Normal.subgroupOf hM A).map _ (QuotientGroup.mk'_surjective _)
  -- the image of `A ∩ M` is everything or central
  have hdich : ∀ M : Subgroup G, M.Normal → A ≤ M ⊔ K ∨
      (M.subgroupOf A).map (QuotientGroup.mk' (K.subgroupOf A)) ≤
        Subgroup.center (A ⧸ K.subgroupOf A) := by
    intro M hM
    by_cases htop : (M.subgroupOf A).map (QuotientGroup.mk' (K.subgroupOf A)) = ⊤
    · left
      intro y hy
      have hmem : (QuotientGroup.mk' (K.subgroupOf A) ⟨y, hy⟩) ∈
          (M.subgroupOf A).map (QuotientGroup.mk' (K.subgroupOf A)) :=
        htop ▸ Subgroup.mem_top _
      obtain ⟨n, hn, hny⟩ := hmem
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mem_subgroupOf] at hny
      have e : y = (n : G) * ((n⁻¹ * ⟨y, hy⟩ : A) : G) := by simp
      rw [e]
      exact Subgroup.mul_mem_sup (Subgroup.mem_subgroupOf.1 hn) hny
    · exact Or.inr (hqs.le_center_of_normal (hnorm M hM) htop)
  set ψ : A →* CQ A K := (QuotientGroup.mk' (Subgroup.center (A ⧸ K.subgroupOf A))).comp
    (QuotientGroup.mk' (K.subgroupOf A)) with hψ
  have hψs : Function.Surjective ψ :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have hcard : centralQuotCard A K = Nat.card (CQ A K) := centralQuotCard_eq_card A K
  -- step 1: `A ≤ N K`
  have hAN : A ≤ N ⊔ K := by
    rcases hdich N inferInstance with h | hc
    · exact h
    exfalso
    let φ' : A →* Equiv.Perm X := φ.comp A.subtype
    have hker : φ'.ker ≤ ψ.ker := by
      intro x hx
      have hxn : (x : G) ∈ N := hφ hx
      have : QuotientGroup.mk' (K.subgroupOf A) x ∈ Subgroup.center (A ⧸ K.subgroupOf A) :=
        hc ⟨x, Subgroup.mem_subgroupOf.2 hxn, rfl⟩
      rw [MonoidHom.mem_ker, hψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact this
    obtain ⟨_, hna'⟩ := hna
    have hlt := card_lt_three_pow_of_perm φ' ψ hψs hker hqs.2 (fun n _ => hna' n)
    omega
  -- step 2: `A ≤ C K`
  rcases hdich C inferInstance with h | hc
  · exact h
  exfalso
  set A' := N ⊓ A with hA'
  have hA'A : A' ≤ A := inf_le_right
  let θ : A' →* CQ A K := ψ.comp (Subgroup.inclusion hA'A)
  have hθ : Function.Surjective θ := by
    intro z
    obtain ⟨y, rfl⟩ := hψs z
    have hy : (y : G) ∈ N ⊔ K := hAN y.2
    obtain ⟨n, hn, k, hk, hnk⟩ := Subgroup.mem_sup_of_normal_right.1 hy
    have hnA : n ∈ A := by
      have : n = y * k⁻¹ := by rw [← hnk]; group
      rw [this]; exact A.mul_mem y.2 (A.inv_mem (hKA hk))
    refine ⟨⟨n, hn, hnA⟩, ?_⟩
    show ψ ⟨n, hnA⟩ = ψ y
    have heq : QuotientGroup.mk' (K.subgroupOf A) ⟨n, hnA⟩ =
        QuotientGroup.mk' (K.subgroupOf A) y := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq,
        Subgroup.mem_subgroupOf]
      have : ((⟨n, hnA⟩ : A)⁻¹ * y : A) = (k : G) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [← hnk]; group
      rw [this]; exact hk
    simp only [hψ, MonoidHom.comp_apply, heq]
  have hker : C.subgroupOf A' ≤ θ.ker := by
    intro a ha
    have haC : ((a : G)) ∈ C := Subgroup.mem_subgroupOf.1 ha
    have : QuotientGroup.mk' (K.subgroupOf A) (Subgroup.inclusion hA'A a) ∈
        Subgroup.center (A ⧸ K.subgroupOf A) :=
      hc ⟨Subgroup.inclusion hA'A a, Subgroup.mem_subgroupOf.2 haC, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, hψ, MonoidHom.comp_apply,
      QuotientGroup.mk'_apply (Subgroup.center _), QuotientGroup.eq_one_iff]
    exact this
  have h1 : Nat.card (CQ A K) ≤ C.relIndex N := by
    rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective θ hθ).toEquiv,
      ← Subgroup.index_eq_card]
    calc θ.ker.index ≤ (C.subgroupOf A').index :=
          Nat.le_of_dvd (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite)
            (Subgroup.index_dvd_of_le hker)
      _ = C.relIndex A' := rfl
      _ ≤ C.relIndex N :=
          Subgroup.relIndex_le_of_le_right inf_le_left Subgroup.index_ne_zero_of_finite
  omega

/-- **The commutators of `D̂` with `K` lie in `O [K, K]`**: let `O ⊴ G` and let
`Q_1, …, Q_r ≥ O` be quasisimple modulo `O`, commuting modulo `O`, with `C = O ∏ Q_i ⊴ G`; let
`C ≤ N ⊴ G` with `[N : C] ≤ B`, and let `G/N` act faithfully on a set `X` with `3^{|X|} ≤ B`.
If `D̂ ≤ K ⨆_j A_j` where each `A_j ≥ K` is quasisimple modulo `K` with nonalternating central
quotient of order `> B`, then `[d, k] ∈ O [K, K]` for `d ∈ D̂`, `k ∈ K` (`le_sup_of_large`,
`comm_sup_mem_mod`). -/
theorem core_comm {O K N : Subgroup G} [O.Normal] [K.Normal] [N.Normal] {r : ℕ}
    (Q : Fin r → Subgroup G) (hQ : ∀ i, IsQuasisimpleMod (Q i) O)
    (hcomm : ∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y * x⁻¹ * y⁻¹ ∈ O)
    (hnorm : ∀ a : G, ∀ g ∈ O ⊔ ⨆ i, Q i, a * g * a⁻¹ ∈ O ⊔ ⨆ i, Q i)
    {X : Type*} [Fintype X] (φ : G →* Equiv.Perm X)
    (hφ : φ.ker ≤ N) {B : ℕ} (hB1 : 3 ^ Fintype.card X ≤ B)
    (hB2 : (O ⊔ ⨆ i, Q i).relIndex N ≤ B) (As : List (Subgroup G))
    (hA : ∀ A ∈ As, IsQuasisimpleMod A K ∧ CQNonalt A K ∧ B < centralQuotCard A K)
    {d k : G} (hd : d ∈ K ⊔ ⨆ A ∈ As, A) (hk : k ∈ K) :
    d * k * d⁻¹ * k⁻¹ ∈ O ⊔ ⁅K, K⁆ := by
  have hCn : (O ⊔ ⨆ i, Q i).Normal := ⟨fun n hn g => hnorm g n hn⟩
  have hle : K ⊔ ⨆ A ∈ As, A ≤ (O ⊔ ⨆ i, Q i) ⊔ K :=
    sup_le le_sup_right (iSup₂_le fun A hA' => by
      obtain ⟨hq, hna, hbig⟩ := hA A hA'
      exact le_sup_of_large hq hna φ hφ hB1 hB2 hbig)
  exact comm_sup_mem_mod Q hQ hcomm hnorm d (hle hd) k hk

end Large

end GroupIso.W18KerC
