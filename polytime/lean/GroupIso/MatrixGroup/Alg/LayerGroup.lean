import GroupIso.MatrixGroup.CentralProduct
import GroupIso.Repr.PermSLP
import Mathlib.GroupTheory.IsSubnormal

/-!
# `app:matrix-layer`: the group theory of the components

`app:matrix-layer` (the proof of `app:matrix-layer`). Abstract group theory, in an ambient group
`Γ`, for the components algorithm of `GroupIso.MatrixGroup.Alg.LayerComp`. Everything is proved;
nothing is cited.

* `SubnIn H X`: `X` is subnormal in `H` (a chain of subgroups, each normalized by the next),
  with the bridge `subnIn_iff_isSubnormal` to Mathlib's `IsSubnormal` of `X.subgroupOf H`.
* `isQuasisimple_of_ambient`: quasisimplicity of a subgroup from ambient conditions.
* `le_or_commutator_eq_bot`: a component `Q` (a subnormal quasisimple subgroup) of `H` lies in
  every normal subgroup `N` of `H` that it does not centralise (`app:matrix-layer`).
* For a composition step `P ▷ L` (`MaxNormal P L`, `P/L` simple) and the centraliser
  `C = C_P(L)` (`cent P L`): `C ∩ L` is central in `C`, and every subgroup between `C ∩ L` and `C`
  that is normal (or subnormal) in `C` is one of the two (`step_eq_or_eq`, `step_subn_eq_or_eq`),
  so `C/(C ∩ L)` is trivial or simple (it embeds in `P/L`). Hence `[C, C]` is trivial or
  quasisimple (`step_quasisimple`), and a component of `P` not contained in `L` equals `[C, C]`
  (`step_eq_of_comp`).
* For a composition series `A = P_0 ▷ P_1 ▷ ⋯ ▷ P_{t-1} = 1`: the nontrivial groups
  `[C_{P_i}(P_{i+1}), C_{P_i}(P_{i+1})]` are exactly the components of `A`, each listed once
  (`series_comp`, `series_complete`, `series_ne`).

-/

namespace GroupIso.MatrixGroup.W3Layer

open Subgroup

variable {Γ : Type*} [Group Γ]

/-! ### Normalizing -/

section Normal

theorem normalIn_iff_le_normalizer {G L : Subgroup Γ} :
    NormalIn G L ↔ G ≤ normalizer (L : Set Γ) := by
  constructor
  · intro h g hg
    rw [mem_normalizer_iff]
    intro n
    refine ⟨fun hn => h g hg n hn, fun hn => ?_⟩
    have := h g⁻¹ (G.inv_mem hg) _ hn
    simpa [mul_assoc] using this
  · intro h g hg x hx
    exact (mem_normalizer_iff.1 (h hg) x).1 hx

theorem normalIn_sup_left {G G' L : Subgroup Γ} (h : NormalIn G L) (h' : NormalIn G' L) :
    NormalIn (G ⊔ G') L := by
  rw [normalIn_iff_le_normalizer] at *
  exact sup_le h h'

theorem normalIn_sup_right {G L L' : Subgroup Γ} (h : NormalIn G L) (h' : NormalIn G L') :
    NormalIn G (L ⊔ L') := by
  intro g hg x hx
  have hg' : g ∈ normalizer (L : Set Γ) ⊓ normalizer (L' : Set Γ) :=
    ⟨normalIn_iff_le_normalizer.1 h hg, normalIn_iff_le_normalizer.1 h' hg⟩
  exact conj_mem_sup_of_mem_inf_normalizer_of_mem_inf hg' x hx

theorem normalIn_self (G : Subgroup Γ) : NormalIn G G := fun _ hg _ hx =>
  G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg)

theorem normalIn_inf {G L L' : Subgroup Γ} (h : NormalIn G L) (h' : NormalIn G L') :
    NormalIn G (L ⊓ L') := fun g hg x hx => ⟨h g hg x hx.1, h' g hg x hx.2⟩

theorem normalIn_mono {G G' L : Subgroup Γ} (h : NormalIn G L) (hG : G' ≤ G) : NormalIn G' L :=
  fun g hg x hx => h g (hG hg) x hx

theorem normalIn_comm (K : Subgroup Γ) : NormalIn K ⁅K, K⁆ := by
  intro g hg x hx
  have hmap : ⁅K, K⁆.map (MulAut.conj g).toMonoidHom = ⁅K, K⁆ := by
    rw [Subgroup.map_commutator]
    have hK : K.map (MulAut.conj g).toMonoidHom = K := by
      apply le_antisymm
      · rintro _ ⟨y, hy, rfl⟩
        exact K.mul_mem (K.mul_mem hg hy) (K.inv_mem hg)
      · intro y hy
        refine ⟨g⁻¹ * y * g, K.mul_mem (K.mul_mem (K.inv_mem hg) hy) hg, ?_⟩
        simp [mul_assoc]
    rw [hK]
  rw [← hmap]
  exact ⟨x, hx, rfl⟩

theorem comm_le_self (A : Subgroup Γ) : ⁅A, A⁆ ≤ A :=
  Subgroup.commutator_le.2 fun g hg k hk => by
    rw [commutatorElement_def]
    exact A.mul_mem (A.mul_mem (A.mul_mem hg hk) (A.inv_mem hg)) (A.inv_mem hk)

/-- A subgroup whose elements commute pairwise has trivial derived subgroup. -/
theorem commutator_eq_bot_of_comm {A : Subgroup Γ} (h : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) :
    ⁅A, A⁆ = ⊥ := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def, h a ha b hb, Subgroup.mem_bot]
  group

/-- The derived subgroup of `⟨S⟩` lies in every subgroup `N` normalized by `⟨S⟩` that contains
the commutators of the elements of `S`. -/
theorem comm_closure_le {S : Set Γ} {N : Subgroup Γ} (hN : NormalIn (Subgroup.closure S) N)
    (h : ∀ a ∈ S, ∀ b ∈ S, a * b * a⁻¹ * b⁻¹ ∈ N) :
    ⁅Subgroup.closure S, Subgroup.closure S⁆ ≤ N := by
  have step1 : ∀ t ∈ S, ∀ g ∈ Subgroup.closure S, g * t * g⁻¹ * t⁻¹ ∈ N := by
    intro t ht g hg
    induction hg using Subgroup.closure_induction with
    | mem a ha => exact h a ha t ht
    | one => simp [N.one_mem]
    | mul a b ha hb iha ihb =>
      have e : a * b * t * (a * b)⁻¹ * t⁻¹ =
          a * (b * t * b⁻¹ * t⁻¹) * a⁻¹ * (a * t * a⁻¹ * t⁻¹) := by group
      rw [e]
      exact N.mul_mem (hN a ha _ ihb) iha
    | inv a ha iha =>
      have e : a⁻¹ * t * a⁻¹⁻¹ * t⁻¹ = a⁻¹ * (a * t * a⁻¹ * t⁻¹)⁻¹ * a⁻¹⁻¹ := by group
      rw [e]
      exact hN a⁻¹ (Subgroup.inv_mem _ ha) _ (N.inv_mem iha)
  have step2 : ∀ g ∈ Subgroup.closure S, ∀ k ∈ Subgroup.closure S, g * k * g⁻¹ * k⁻¹ ∈ N := by
    intro g hg k hk
    induction hk using Subgroup.closure_induction with
    | mem t ht => exact step1 t ht g hg
    | one => simp [N.one_mem]
    | mul a b ha hb iha ihb =>
      have e : g * (a * b) * g⁻¹ * (a * b)⁻¹ =
          (g * a * g⁻¹ * a⁻¹) * (a * (g * b * g⁻¹ * b⁻¹) * a⁻¹) := by group
      rw [e]
      exact N.mul_mem iha (hN a ha _ ihb)
    | inv a ha iha =>
      have e : g * a⁻¹ * g⁻¹ * a⁻¹⁻¹ = a⁻¹ * (g * a * g⁻¹ * a⁻¹)⁻¹ * a⁻¹⁻¹ := by group
      rw [e]
      exact hN a⁻¹ (Subgroup.inv_mem _ ha) _ (N.inv_mem iha)
  rw [Subgroup.commutator_le]
  intro g hg k hk
  rw [commutatorElement_def]
  exact step2 g hg k hk

/-- **Adjoining a central subgroup does not change the derived subgroup**: if `Z` commutes
elementwise with `X` and with itself, then `[X ⊔ Z, X ⊔ Z] = [X, X]`. -/
theorem commutator_sup_central {X Z : Subgroup Γ} (hc : ∀ z ∈ Z, ∀ x ∈ X, z * x = x * z)
    (hZ : ∀ z ∈ Z, ∀ z' ∈ Z, z * z' = z' * z) : ⁅X ⊔ Z, X ⊔ Z⁆ = ⁅X, X⁆ := by
  refine le_antisymm ?_ (Subgroup.commutator_mono le_sup_left le_sup_left)
  have hcl : X ⊔ Z = Subgroup.closure ((X : Set Γ) ∪ Z) := by
    rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
  rw [hcl]
  have hZn : NormalIn Z ⁅X, X⁆ := by
    intro z hz y hy
    have hyX := comm_le_self X hy
    rw [hc z hz y hyX, mul_assoc, mul_inv_cancel, mul_one]
    exact hy
  have hnorm : NormalIn (Subgroup.closure ((X : Set Γ) ∪ Z)) ⁅X, X⁆ := by
    rw [← hcl]
    exact normalIn_sup_left (normalIn_comm X) hZn
  refine comm_closure_le hnorm ?_
  rintro a (ha | ha) b (hb | hb)
  · exact Subgroup.commutator_mem_commutator ha hb
  · rw [← hc b hb a ha]; simp [mul_assoc]
  · rw [hc a ha b hb]; simp [mul_assoc]
  · rw [hZ a ha b hb]; simp [mul_assoc]

/-- A cyclic subgroup is commutative. -/
theorem closure_singleton_comm (c : Γ) :
    ∀ a ∈ Subgroup.closure {c}, ∀ b ∈ Subgroup.closure {c}, a * b = b * a := by
  intro a ha b hb
  rw [Subgroup.mem_closure_singleton] at ha hb
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨l, rfl⟩ := hb
  exact (Commute.zpow_zpow_self c k l).eq

end Normal

/-! ### Subnormality -/

section Subnormal

/-- `X` is subnormal in `H`: a chain `X = X_n ≤ ⋯ ≤ X_0 = H` with each `X_{k+1}` normalized by
`X_k`. -/
def SubnIn (H X : Subgroup Γ) : Prop :=
  Relation.ReflTransGen (fun Y X : Subgroup Γ => X ≤ Y ∧ NormalIn Y X) H X

namespace SubnIn

theorem refl (H : Subgroup Γ) : SubnIn H H := Relation.ReflTransGen.refl

theorem tail {H Y X : Subgroup Γ} (h : SubnIn H Y) (hXY : X ≤ Y) (hn : NormalIn Y X) :
    SubnIn H X := Relation.ReflTransGen.tail h ⟨hXY, hn⟩

theorem head {H Y X : Subgroup Γ} (hYH : Y ≤ H) (hn : NormalIn H Y) (h : SubnIn Y X) :
    SubnIn H X := Relation.ReflTransGen.head ⟨hYH, hn⟩ h

theorem trans {H Y X : Subgroup Γ} (h : SubnIn H Y) (h' : SubnIn Y X) : SubnIn H X :=
  Relation.ReflTransGen.trans h h'

theorem le {H X : Subgroup Γ} (h : SubnIn H X) : X ≤ H := by
  induction h with
  | refl => exact le_rfl
  | tail _ hr ih => exact hr.1.trans ih

theorem inf_right {H X H₀ : Subgroup Γ} (h : SubnIn H X) (hH₀ : H₀ ≤ H) :
    SubnIn H₀ (X ⊓ H₀) := by
  induction h with
  | refl =>
    rw [inf_eq_right.2 hH₀]
    exact refl _
  | tail _ hr ih =>
    exact ih.tail (inf_le_inf_right _ hr.1)
      (normalIn_inf (normalIn_mono hr.2 inf_le_left) (normalIn_mono (normalIn_self H₀) inf_le_right))

/-- A subnormal subgroup of `H` lying in `H₀ ≤ H` is subnormal in `H₀`. -/
theorem of_le {H X H₀ : Subgroup Γ} (h : SubnIn H X) (hX : X ≤ H₀) (hH₀ : H₀ ≤ H) :
    SubnIn H₀ X := by
  have := h.inf_right hH₀
  rwa [inf_eq_left.2 hX] at this

/-- Adjoining a subgroup of `H` central in `H` preserves subnormality. -/
theorem sup_central {H X Z : Subgroup Γ} (h : SubnIn H X) (hZ : Z ≤ H)
    (hc : ∀ z ∈ Z, ∀ g ∈ H, z * g = g * z) : SubnIn H (X ⊔ Z) := by
  induction h with
  | refl =>
    rw [sup_eq_left.2 hZ]
    exact refl _
  | @tail Y X hY hr ih =>
    have hYH : Y ≤ H := SubnIn.le hY
    have hZn : NormalIn Z X := by
      intro z hz x hx
      rw [hc z hz x (hYH (hr.1 hx)), mul_assoc, mul_inv_cancel, mul_one]
      exact hx
    have hZZ : NormalIn (Y ⊔ Z) Z := by
      intro g hg z hz
      rw [← hc z hz g ((sup_le hYH hZ) hg), mul_assoc, mul_inv_cancel, mul_one]
      exact hz
    refine ih.tail (sup_le_sup_right hr.1 _) ?_
    exact normalIn_sup_right (normalIn_sup_left hr.2 hZn) hZZ

/-- Subnormality in `H` (ambient) is subnormality of `X.subgroupOf H` in `H`. -/
theorem isSubnormal {H X : Subgroup Γ} (h : SubnIn H X) : (X.subgroupOf H).IsSubnormal := by
  induction h with
  | refl => rw [subgroupOf_self]; exact IsSubnormal.top
  | @tail Y X hY hr ih =>
    have hYH : Y ≤ H := SubnIn.le hY
    refine IsSubnormal.step _ _ ?_ ih ?_
    · intro x hx
      rw [mem_subgroupOf] at hx ⊢
      exact hr.1 hx
    · refine ⟨fun x hx g => ?_⟩
      rw [mem_subgroupOf, mem_subgroupOf] at hx ⊢
      have hg := g.2
      rw [mem_subgroupOf] at hg
      simpa using hr.2 _ hg _ hx

end SubnIn

theorem subnIn_of_isSubnormal {H : Subgroup Γ} {X' : Subgroup H} (h : X'.IsSubnormal) :
    SubnIn H (X'.map H.subtype) := by
  induction h with
  | top =>
    rw [← MonoidHom.range_eq_map, range_subtype]
    exact SubnIn.refl _
  | step A B hAB _ hN ih =>
    refine ih.tail (map_mono hAB) ?_
    rintro _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
    have := hN.conj_mem ⟨x, hAB hx⟩ (mem_subgroupOf.2 hx) ⟨g, hg⟩
    rw [mem_subgroupOf] at this
    exact ⟨_, this, by simp⟩

/-- The bridge to Mathlib: for `X ≤ H`, `X` is subnormal in `H` exactly when
`X.subgroupOf H` is subnormal. -/
theorem subnIn_iff_isSubnormal {H X : Subgroup Γ} (hX : X ≤ H) :
    SubnIn H X ↔ (X.subgroupOf H).IsSubnormal := by
  refine ⟨SubnIn.isSubnormal, fun h => ?_⟩
  have := subnIn_of_isSubnormal h
  rwa [subgroupOf_map_subtype, inf_eq_left.2 hX] at this

end Subnormal

/-! ### Quasisimple subgroups -/

section Quasisimple

/-- **Quasisimplicity from ambient conditions.** A perfect, noncommutative subgroup `Q` in which
every subgroup normalized by `Q` is `Q` or centralises `Q` is quasisimple. -/
theorem isQuasisimple_of_ambient {Q : Subgroup Γ} (hperf : ⁅Q, Q⁆ = Q)
    (hnc : ∃ x ∈ Q, ∃ y ∈ Q, x * y ≠ y * x)
    (hnorm : ∀ N : Subgroup Γ, N ≤ Q → NormalIn Q N → N = Q ∨ ∀ n ∈ N, ∀ q ∈ Q, n * q = q * n) :
    IsQuasisimple Q := by
  refine ⟨?_, ?_⟩
  · apply Subgroup.map_injective Q.subtype_injective
    rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, range_subtype,
      hperf]
  · have hcen : Subgroup.center Q ≠ ⊤ := by
      intro htop
      obtain ⟨x, hx, y, hy, hxy⟩ := hnc
      have := Subgroup.mem_center_iff.1 (htop ▸ Subgroup.mem_top (⟨x, hx⟩ : Q)) ⟨y, hy⟩
      exact hxy (congrArg Subtype.val this).symm
    have : Nontrivial (Q ⧸ Subgroup.center Q) := by
      rw [QuotientGroup.nontrivial_iff]
      exact hcen
    refine ⟨fun N hN => ?_⟩
    set N' : Subgroup Q := N.comap (QuotientGroup.mk' (Subgroup.center Q)) with hN'
    have hN'n : N'.Normal := hN.comap _
    rcases hnorm (N'.map Q.subtype) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
        (by
          rintro g hg _ ⟨x, hx, rfl⟩
          have := hN'n.conj_mem x hx ⟨g, hg⟩
          exact ⟨_, this, by simp⟩) with h | h
    · right
      rw [eq_top_iff]
      intro y _
      induction y using QuotientGroup.induction_on with
      | H q =>
        have hq : (q : Γ) ∈ N'.map Q.subtype := by rw [h]; exact q.2
        obtain ⟨q', hq', hqq'⟩ := hq
        have : q' = q := Subtype.ext hqq'
        rw [← this]
        exact hq'
    · left
      rw [eq_bot_iff]
      intro y hy
      induction y using QuotientGroup.induction_on with
      | H q =>
        have hq : q ∈ N' := hy
        rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
        intro q'
        exact Subtype.ext (h q ⟨q, hq, rfl⟩ q' q'.2).symm

/-- In a quasisimple `Q`, a subgroup normalized by `Q` is `Q` or has trivial commutator with
`Q`. -/
theorem quasisimple_eq_or_commutator_eq_bot {Q N : Subgroup Γ} (hQ : IsQuasisimple Q)
    (hNQ : N ≤ Q) (hN : NormalIn Q N) : Q ≤ N ∨ ⁅Q, N⁆ = ⊥ := by
  rcases hQ.eq_or_commute hNQ hN with h | h
  · exact Or.inl h.ge
  · right
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro q hq n hn
    rw [commutatorElement_def, Subgroup.mem_bot, ← h n hn q hq]
    group

/-- **A component lies in, or centralises, a normal subgroup** (`app:matrix-layer`). If `Q` is quasisimple and subnormal in `H`, and `N ≤ H` is normalized by `H`, then
`Q ≤ N` or `[Q, N] = 1`. The proof goes down the subnormal chain with the three-subgroup lemma. -/
theorem le_or_commutator_eq_bot {H Q : Subgroup Γ} (hQ : IsQuasisimple Q) (hsub : SubnIn H Q) :
    ∀ N : Subgroup Γ, N ≤ H → NormalIn H N → Q ≤ N ∨ ⁅Q, N⁆ = ⊥ := by
  induction hsub using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun N hNQ hN => quasisimple_eq_or_commutator_eq_bot hQ hNQ hN
  | @head H H' hr hrest ih =>
    intro N hNH hN
    have hQH' : Q ≤ H' := SubnIn.le hrest
    have hN' : NormalIn H' (N ⊓ H') :=
      normalIn_inf (normalIn_mono hN hr.1) (normalIn_self H')
    rcases ih (N ⊓ H') inf_le_right hN' with h | h
    · exact Or.inl (h.trans inf_le_left)
    · right
      have hle : ⁅Q, N⁆ ≤ N ⊓ H' := by
        rw [Subgroup.commutator_le]
        intro q hq n hn
        rw [commutatorElement_def]
        refine ⟨N.mul_mem (hN q (hr.1 (hQH' hq)) n hn) (N.inv_mem hn), ?_⟩
        have h1 : n * q⁻¹ * n⁻¹ ∈ H' := hr.2 n (hNH hn) _ (H'.inv_mem (hQH' hq))
        have e : q * n * q⁻¹ * n⁻¹ = q * (n * q⁻¹ * n⁻¹) := by group
        rw [e]
        exact H'.mul_mem (hQH' hq) h1
      have h1 : ⁅⁅Q, N⁆, Q⁆ = ⊥ := by
        have := Subgroup.commutator_mono hle (le_refl Q)
        rw [Subgroup.commutator_comm (N ⊓ H') Q, h] at this
        exact le_bot_iff.1 this
      have h2 : ⁅⁅N, Q⁆, Q⁆ = ⊥ := by rw [Subgroup.commutator_comm N]; exact h1
      have := Subgroup.commutator_commutator_eq_bot_of_rotate h1 h2
      rwa [hQ.commutator_self] at this

end Quasisimple

/-! ### One composition step -/

section Step

/-- `L` is a maximal proper subgroup of `P` normalized by `P`: a composition step `P ▷ L`, with
`P/L` simple. -/
structure MaxNormal (P L : Subgroup Γ) : Prop where
  le : L ≤ P
  ne : L ≠ P
  normal : NormalIn P L
  max : ∀ L', L ≤ L' → L' ≤ P → NormalIn P L' → L' = L ∨ L' = P

/-- The centraliser `C_P(L)` of `L` in `P`. -/
def cent (P L : Subgroup Γ) : Subgroup Γ := P ⊓ Subgroup.centralizer (L : Set Γ)

theorem mem_cent {P L : Subgroup Γ} {g : Γ} : g ∈ cent P L ↔ g ∈ P ∧ ∀ n ∈ L, n * g = g * n := by
  rw [cent, mem_inf, mem_centralizer_iff]
  rfl

theorem cent_le (P L : Subgroup Γ) : cent P L ≤ P := inf_le_left

/-- The centraliser of a normal subgroup is normal. -/
theorem normalIn_cent {P L : Subgroup Γ} (hLn : NormalIn P L) : NormalIn P (cent P L) := by
  intro g hg c hc
  rw [mem_cent] at hc ⊢
  refine ⟨P.mul_mem (P.mul_mem hg hc.1) (P.inv_mem hg), fun n hn => ?_⟩
  have h1 : g⁻¹ * n * g ∈ L := by simpa using hLn g⁻¹ (P.inv_mem hg) n hn
  have h2 := hc.2 _ h1
  calc n * (g * c * g⁻¹) = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by group
    _ = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by rw [h2]
    _ = g * c * g⁻¹ * n := by group

/-- `C ∩ L` is central in `C = C_P(L)`. -/
theorem cent_inf_comm {P L : Subgroup Γ} :
    ∀ z ∈ cent P L ⊓ L, ∀ c ∈ cent P L, z * c = c * z :=
  fun z hz _ hc => (mem_cent.1 hc).2 z hz.2

theorem normalIn_cent_inf {P L : Subgroup Γ} : NormalIn (cent P L) (cent P L ⊓ L) := by
  intro g hg z hz
  rw [← cent_inf_comm z hz g hg, mul_assoc, mul_inv_cancel, mul_one]
  exact hz

variable {P L : Subgroup Γ}

/-- **`C/(C ∩ L)` is simple** (when `C ⊄ L`): a subgroup between `C ∩ L` and `C = C_P(L)`
normalized by `C` is one of the two (`app:matrix-layer`). -/
theorem step_eq_or_eq (hPL : MaxNormal P L) (hCL : ¬ cent P L ≤ L) {X : Subgroup Γ}
    (hZX : cent P L ⊓ L ≤ X) (hXC : X ≤ cent P L) (hX : NormalIn (cent P L) X) :
    X = cent P L ⊓ L ∨ X = cent P L := by
  have hCLP : cent P L ⊔ L = P := by
    rcases hPL.max (cent P L ⊔ L) le_sup_right (sup_le (cent_le P L) hPL.le)
        (normalIn_sup_right (normalIn_cent hPL.normal) hPL.normal) with h | h
    · exact absurd (le_sup_left.trans h.le) hCL
    · exact h
  have hLX : NormalIn L X := by
    intro n hn x hx
    rw [(mem_cent.1 (hXC hx)).2 n hn, mul_assoc, mul_inv_cancel, mul_one]
    exact hx
  have hPX : NormalIn P X := by
    rw [← hCLP]
    exact normalIn_sup_left hX hLX
  rcases hPL.max (X ⊔ L) le_sup_right (sup_le (hXC.trans (cent_le P L)) hPL.le)
      (normalIn_sup_right hPX hPL.normal) with h | h
  · left
    exact le_antisymm (le_inf hXC (le_sup_left.trans h.le)) hZX
  · right
    refine le_antisymm hXC fun g hg => ?_
    have hgP : g ∈ X ⊔ L := by rw [h]; exact cent_le P L hg
    have hXN : X ≤ normalizer (L : Set Γ) :=
      normalIn_iff_le_normalizer.1 (normalIn_mono hPL.normal (hXC.trans (cent_le P L)))
    rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right X L hXN] at hgP
    obtain ⟨x, hx, n, hn, rfl⟩ := hgP
    have hnC : n ∈ cent P L := by
      have e : n = x⁻¹ * (x * n) := by group
      rw [e]
      exact (cent P L).mul_mem ((cent P L).inv_mem (hXC hx)) hg
    exact X.mul_mem hx (hZX ⟨hnC, hn⟩)

/-- The same for subgroups subnormal in `C`. -/
theorem step_subn_eq_or_eq (hPL : MaxNormal P L) (hCL : ¬ cent P L ≤ L) {X : Subgroup Γ}
    (hsub : SubnIn (cent P L) X) (hZX : cent P L ⊓ L ≤ X) :
    X = cent P L ⊓ L ∨ X = cent P L := by
  revert hZX
  induction hsub with
  | refl => exact fun _ => Or.inr rfl
  | @tail Y X _ hr ih =>
    intro hZX
    rcases ih (hZX.trans hr.1) with h | h
    · left
      exact le_antisymm (h ▸ hr.1) hZX
    · subst h
      exact step_eq_or_eq hPL hCL hZX hr.1 hr.2

/-- **The derived subgroup of `C_P(L)` is trivial or quasisimple** (`app:matrix-layer`). -/
theorem step_quasisimple (hPL : MaxNormal P L) (hne : ⁅cent P L, cent P L⁆ ≠ ⊥) :
    IsQuasisimple (⁅cent P L, cent P L⁆ : Subgroup Γ) := by
  have hZc : ∀ z ∈ cent P L ⊓ L, ∀ c ∈ cent P L, z * c = c * z := cent_inf_comm
  have hCL : ¬ cent P L ≤ L := by
    intro h
    apply hne
    exact commutator_eq_bot_of_comm fun a ha b hb => ((mem_cent.1 ha).2 b (h hb)).symm
  obtain ⟨c, hcC, hcL⟩ : ∃ c ∈ cent P L, c ∉ L := by
    by_contra hh
    push Not at hh
    exact hCL hh
  have hDC : ⁅cent P L, cent P L⁆ ≤ cent P L := comm_le_self _
  have hDZ : ⁅cent P L, cent P L⁆ ⊔ (cent P L ⊓ L) = cent P L := by
    rcases step_eq_or_eq hPL hCL le_sup_right (sup_le hDC inf_le_left)
        (normalIn_sup_right (normalIn_comm _) normalIn_cent_inf) with h | h
    · exfalso
      have hDle : ⁅cent P L, cent P L⁆ ≤ cent P L ⊓ L := le_sup_left.trans h.le
      have hcl : Subgroup.closure {c} ≤ cent P L := (closure_le _).2 (by simpa using hcC)
      have hXC : Subgroup.closure {c} ⊔ (cent P L ⊓ L) ≤ cent P L := sup_le hcl inf_le_left
      have hXn : NormalIn (cent P L) (Subgroup.closure {c} ⊔ (cent P L ⊓ L)) := by
        intro g hg x hx
        have hcomm : g * x * g⁻¹ * x⁻¹ ∈ ⁅cent P L, cent P L⁆ := by
          have := Subgroup.commutator_mem_commutator hg (hXC hx)
          rwa [commutatorElement_def] at this
        have e : g * x * g⁻¹ = (g * x * g⁻¹ * x⁻¹) * x := by group
        rw [e]
        exact Subgroup.mul_mem _ (mem_sup_right (hDle hcomm)) hx
      rcases step_eq_or_eq hPL hCL le_sup_right hXC hXn with h' | h'
      · have : c ∈ cent P L ⊓ L := by
          rw [← h']
          exact mem_sup_left (subset_closure rfl)
        exact hcL this.2
      · apply hne
        rw [← h', commutator_sup_central (fun z hz x hx => hZc z hz x (hcl hx))
          (fun z hz z' hz' => hZc z hz z' hz'.1)]
        exact commutator_eq_bot_of_comm (closure_singleton_comm c)
    · exact h
  have hperf : ⁅⁅cent P L, cent P L⁆, ⁅cent P L, cent P L⁆⁆ = ⁅cent P L, cent P L⁆ := by
    conv_rhs => rw [← hDZ]
    rw [commutator_sup_central (fun z hz x hx => hZc z hz x (hDC hx))
      (fun z hz z' hz' => hZc z hz z' hz'.1)]
  refine isQuasisimple_of_ambient hperf ?_ ?_
  · by_contra hc
    push Not at hc
    apply hne
    rw [← hperf]
    exact commutator_eq_bot_of_comm hc
  · intro N hND hN
    have hZN : NormalIn (cent P L ⊓ L) N := by
      intro z hz n hn
      rw [hZc z hz n (hDC (hND hn)), mul_assoc, mul_inv_cancel, mul_one]
      exact hn
    have hNZ : NormalIn (cent P L) (N ⊔ (cent P L ⊓ L)) := by
      have := normalIn_sup_left (normalIn_sup_right hN (normalIn_mono normalIn_cent_inf hDC))
        (normalIn_sup_right hZN (normalIn_self (cent P L ⊓ L)))
      rwa [hDZ] at this
    rcases step_eq_or_eq hPL hCL le_sup_right (sup_le (hND.trans hDC) inf_le_left) hNZ with h | h
    · right
      intro n hn q hq
      exact hZc n ((le_sup_left.trans h.le) hn) q (hDC hq)
    · left
      refine le_antisymm hND ?_
      conv_lhs => rw [← h]
      rw [commutator_sup_central (fun z hz x hx => hZc z hz x (hDC (hND hx)))
        (fun z hz z' hz' => hZc z hz z' hz'.1)]
      exact comm_le_self N

/-- If `[C, C] ≤ L` for `C = C_P(L)`, then `[C, C] = 1`. -/
theorem step_eq_bot_of_le (hPL : MaxNormal P L) (h : ⁅cent P L, cent P L⁆ ≤ L) :
    ⁅cent P L, cent P L⁆ = ⊥ := by
  by_contra hne
  obtain ⟨x, hx, y, hy, hxy⟩ := (step_quasisimple hPL hne).exists_ne_comm
  exact hxy (cent_inf_comm x ⟨comm_le_self _ hx, h hx⟩ y (comm_le_self _ hy))

/-- **A component not contained in `L` is the derived subgroup of `C_P(L)`** (`app:matrix-layer`). -/
theorem step_eq_of_comp (hPL : MaxNormal P L) {Q : Subgroup Γ} (hQ : IsQuasisimple Q)
    (hsub : SubnIn P Q) (hQL : ¬ Q ≤ L) : ⁅cent P L, cent P L⁆ = Q := by
  rcases le_or_commutator_eq_bot hQ hsub L hPL.le hPL.normal with h | h
  · exact absurd h hQL
  have hQC : Q ≤ cent P L := fun q hq => by
    refine mem_cent.2 ⟨hsub.le hq, fun n hn => ?_⟩
    have := Subgroup.commutator_mem_commutator hq hn
    rw [h, Subgroup.mem_bot, commutatorElement_def] at this
    calc n * q = (q * n * q⁻¹ * n⁻¹)⁻¹ * (q * n) := by group
      _ = q * n := by rw [this, inv_one, one_mul]
  have hCL : ¬ cent P L ≤ L := fun h' => hQL (hQC.trans h')
  have hsubC : SubnIn (cent P L) Q := hsub.of_le hQC (cent_le P L)
  have hsubZ : SubnIn (cent P L) (Q ⊔ (cent P L ⊓ L)) :=
    hsubC.sup_central inf_le_left fun z hz g hg => cent_inf_comm z hz g hg
  rcases step_subn_eq_or_eq hPL hCL hsubZ le_sup_right with h' | h'
  · exact absurd ((le_sup_left.trans h'.le).trans inf_le_right) hQL
  · rw [← h', commutator_sup_central (fun z hz x hx => cent_inf_comm z hz x (hQC hx))
      (fun z hz z' hz' => cent_inf_comm z hz z' hz'.1), hQ.commutator_self]

end Step

/-! ### A composition series -/

section Series

/-- A composition series `A = P_0 ▷ P_1 ▷ ⋯ ▷ P_{t-1} = 1`. -/
structure IsCompSeries (A : Subgroup Γ) (P : ℕ → Subgroup Γ) (t : ℕ) : Prop where
  pos : 0 < t
  first : P 0 = A
  last : P (t - 1) = ⊥
  step : ∀ i, i + 1 < t → MaxNormal (P i) (P (i + 1))

/-- The derived subgroup of `C_{P_i}(P_{i+1})`. -/
def compD (P : ℕ → Subgroup Γ) (i : ℕ) : Subgroup Γ :=
  ⁅cent (P i) (P (i + 1)), cent (P i) (P (i + 1))⁆

variable {A : Subgroup Γ} {P : ℕ → Subgroup Γ} {t : ℕ}

theorem IsCompSeries.subn (h : IsCompSeries A P t) : ∀ i, i < t → SubnIn A (P i) := by
  intro i
  induction i with
  | zero => intro _; rw [h.first]; exact SubnIn.refl _
  | succ i ih =>
    intro hi
    exact (ih (by omega)).tail (h.step i hi).le (h.step i hi).normal

theorem IsCompSeries.anti (h : IsCompSeries A P t) {i j : ℕ} (hij : i ≤ j) (hj : j < t) :
    P j ≤ P i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (h.step j hj).le.trans (ih (by omega))

/-- **Every nontrivial `[C_{P_i}(P_{i+1}), C_{P_i}(P_{i+1})]` is a component** of `A`. -/
theorem series_comp (h : IsCompSeries A P t) {i : ℕ} (hi : i + 1 < t) (hne : compD P i ≠ ⊥) :
    SubnIn A (compD P i) ∧ IsQuasisimple (compD P i) :=
  ⟨((h.subn i (by omega)).tail (cent_le _ _) (normalIn_cent (h.step i hi).normal)).tail
    (comm_le_self _) (normalIn_comm _), step_quasisimple (h.step i hi) hne⟩

/-- **Every component of `A` is one of them** (`app:matrix-layer`). -/
theorem series_complete (h : IsCompSeries A P t) {Q : Subgroup Γ} (hQ : IsQuasisimple Q)
    (hsub : SubnIn A Q) : ∃ i, i + 1 < t ∧ compD P i = Q := by
  classical
  have hQbot : ¬ Q ≤ ⊥ := by
    intro hle
    obtain ⟨x, hx, y, hy, hxy⟩ := hQ.exists_ne_comm
    rw [(Subgroup.mem_bot.1 (hle hx)), (Subgroup.mem_bot.1 (hle hy))] at hxy
    exact hxy rfl
  set i := Nat.findGreatest (fun j => Q ≤ P j) (t - 1) with hi
  have hQi : Q ≤ P i := Nat.findGreatest_spec (P := fun j => Q ≤ P j) (Nat.zero_le _)
    (by rw [h.first]; exact hsub.le)
  have hit : i ≤ t - 1 := Nat.findGreatest_le _
  have hit' : i ≠ t - 1 := fun he => hQbot (by rw [← h.last, ← he]; exact hQi)
  have hlt : i + 1 < t := by have := h.pos; omega
  have hnot : ¬ Q ≤ P (i + 1) :=
    Nat.findGreatest_is_greatest (P := fun j => Q ≤ P j) (Nat.lt_succ_self i) (by omega)
  refine ⟨i, hlt, step_eq_of_comp (h.step i hlt) hQ ?_ hnot⟩
  exact hsub.of_le hQi ((h.anti (Nat.zero_le i) (by omega)).trans h.first.le)

/-- **Each component is listed once**: for `i < j`, a nontrivial `[C_i, C_i]` differs from
`[C_j, C_j]`. -/
theorem series_ne (h : IsCompSeries A P t) {i j : ℕ} (hij : i < j) (hj : j + 1 < t)
    (hi : compD P i ≠ ⊥) : compD P i ≠ compD P j := by
  intro heq
  apply hi
  refine step_eq_bot_of_le (h.step i (by omega)) ?_
  change compD P i ≤ P (i + 1)
  rw [heq]
  exact (comm_le_self _).trans ((cent_le _ _).trans (h.anti (by omega) (by omega)))

end Series

end GroupIso.MatrixGroup.W3Layer
