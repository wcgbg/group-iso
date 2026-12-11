import GroupIso.ThreeTensor.TTI2.Deep.W20KerR.Match
import GroupIso.MatrixGroup.LC.SelNonalt
import GroupIso.MatrixGroup.LC.SelGroup
import GroupIso.Cited.Textbook.KleidmanLiebeck90

/-!
# Layers of the original spaces over the components inside the selected classical product

Generic lemmas for the first step of "The restriction of `c` to `R`" in the proof of
`tensor:affine-normalization` (`tensor:restriction-c-r`). A group `G` acts on `F_p^{d_U}` (an original
space) and on `F_p^{d}` (an argument); `E = ⨆_j Q_j` for subgroups `Q_j` quasisimple modulo `O`.

* `iSup_induction'`, `layer_triv_iSup`, `layer_inter_iSup`: properties of the generators of
  `⨆ S_i` (invariance, trivial action on a layer, an intertwining map into a layer) pass to the
  whole group.
* `cq_equiv_range`: for `Q/O` quasisimple and `π : Q → X` nontrivial and trivial on `O`, the
  central quotient of `Q/O` is that of `π(Q)`; `card_cq_range_le`: `|π(Q)/Z| ≤ |K|^{m²}` for
  `π : Q → GL(m, K)`.
* `cqNonalt_of_classical`: a classical image in dimension at least `64` makes the central quotient
  of `Q/O` nonalternating.
* `arg_factor`: if `π : D̂ → GL(n, K)` is a natural action on the argument with quasisimple
  classical image, `D̂ = E K` with `K` acting trivially, and the `Q_j` commute modulo `O ≤ K`,
  then a `Q_j` moving the argument acts on it through all of `π(D̂)` and the others act
  trivially (`single_comp`).
* `layer_nat`: a layer on which only `Q_{j₀}` acts, through a natural module `ψ : K₁^{m₁}`, is
  trivial for `E` or isomorphic to the argument or its contragredient (`nat_iso`), when `Q_{j₀}`
  acts on the argument by a large classical group and the other `Q_j` act trivially there.

Not a numbered environment; all proved.
-/

namespace GroupIso.W20KerR

open Matrix GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel

section Induct

variable {G : Type*} [Group G]

theorem iSup_induction' {ι : Sort*} (S : ι → Subgroup G) (P : G → Prop)
    (hS : ∀ i, ∀ x ∈ S i, P x) (h1 : P 1)
    (hmul : ∀ x y, x ∈ ⨆ i, S i → y ∈ ⨆ i, S i → P x → P y → P (x * y)) {x : G}
    (hx : x ∈ ⨆ i, S i) : P x :=
  (Subgroup.iSup_induction S (C := fun x => x ∈ ⨆ i, S i ∧ P x) hx
    (fun i x hx => ⟨Subgroup.mem_iSup_of_mem i hx, hS i x hx⟩) ⟨Subgroup.one_mem _, h1⟩
    (fun x y hx hy => ⟨Subgroup.mul_mem _ hx.1 hy.1, hmul x y hx.1 hy.1 hx.2 hy.2⟩)).2

end Induct

section Layer

variable {G : Type*} [Group G] {F : Type*} [Field F] {n : ℕ}

/-- Trivial action on a layer `B/A` passes from the generators of `⨆ S_i` to the group. -/
theorem layer_triv_iSup {ι : Sort*} (S : ι → Subgroup G) (ρ : G →* Matrix (Fin n) (Fin n) F)
    (A B : Submodule F (Fin n → F)) (hinv : ∀ g ∈ ⨆ i, S i, ∀ v ∈ A, ρ g *ᵥ v ∈ A)
    (htr : ∀ i, ∀ g ∈ S i, ∀ v ∈ B, ρ g *ᵥ v - v ∈ A) :
    ∀ g ∈ ⨆ i, S i, ∀ v ∈ B, ρ g *ᵥ v - v ∈ A := by
  intro g hg
  refine iSup_induction' S (fun g => ∀ v ∈ B, ρ g *ᵥ v - v ∈ A) htr
    (fun v _ => by simp) (fun x y hx _ h₁ h₂ v hv => ?_) hg
  have e : ρ (x * y) *ᵥ v - v = ρ x *ᵥ (ρ y *ᵥ v - v) + (ρ x *ᵥ v - v) := by
    rw [map_mul, ← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  exact A.add_mem (hinv x hx _ (h₂ v hv)) (h₁ v hv)

/-- An intertwining map into a layer modulo `A` passes from the generators of `⨆ S_i` to the
group. -/
theorem layer_inter_iSup {ι : Sort*} (S : ι → Subgroup G) (ρ : G →* Matrix (Fin n) (Fin n) F)
    {m : ℕ} (σ : G →* Matrix (Fin m) (Fin m) F) (φ : (Fin m → F) →ₗ[F] (Fin n → F))
    (A : Submodule F (Fin n → F)) (hinv : ∀ g ∈ ⨆ i, S i, ∀ v ∈ A, ρ g *ᵥ v ∈ A)
    (hint : ∀ i, ∀ g ∈ S i, ∀ v, ρ g *ᵥ φ v - φ (σ g *ᵥ v) ∈ A) :
    ∀ g ∈ ⨆ i, S i, ∀ v, ρ g *ᵥ φ v - φ (σ g *ᵥ v) ∈ A := by
  intro g hg
  refine iSup_induction' S (fun g => ∀ v, ρ g *ᵥ φ v - φ (σ g *ᵥ v) ∈ A) hint
    (fun v => by simp) (fun x y hx _ h₁ h₂ v => ?_) hg
  have e : ρ (x * y) *ᵥ φ v - φ (σ (x * y) *ᵥ v) =
      ρ x *ᵥ (ρ y *ᵥ φ v - φ (σ y *ᵥ v)) + (ρ x *ᵥ φ (σ y *ᵥ v) - φ (σ x *ᵥ (σ y *ᵥ v))) := by
    rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  exact A.add_mem (hinv x hx _ (h₂ v)) (h₁ (σ y *ᵥ v))

/-- A matrix fixing every vector is the identity. -/
theorem mat_eq_one_of {R : Type*} [CommRing R] {A : Matrix (Fin n) (Fin n) R}
    (h : ∀ y, A *ᵥ y = y) : A = 1 := by
  ext a b
  have := congrFun (h (Pi.single b 1)) a
  rw [mulVec_single_one] at this
  rw [Matrix.one_apply]
  simpa [Pi.single_apply, eq_comm] using this

end Layer

section NatMat

variable {K : Type*} [Field K] {m : ℕ}

theorem natMat_one (b : Bool) : natMat b (1 : GL (Fin m) K) = 1 := by
  cases b <;> simp [natMat]

theorem eq_one_of_natMat {b : Bool} {u : GL (Fin m) K} (h : natMat b u = 1) : u = 1 := by
  cases b
  · exact Units.ext h
  · simp only [natMat, ↓reduceIte] at h
    have h1 : ((u⁻¹ : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) = 1 := by
      rw [Matrix.coe_units_inv, ← Matrix.transpose_transpose ((u : Matrix (Fin m) (Fin m) K))⁻¹, h,
        Matrix.transpose_one]
    have h2 : u⁻¹ = 1 := Units.ext h1
    exact inv_eq_one.1 h2

end NatMat

section CQ

variable {G X : Type*} [Group G] [Group X]

/-- **The central quotient of a quasisimple quotient is that of a nontrivial image.** -/
theorem cq_equiv_range {Q O : Subgroup G} (hQ : IsQuasisimpleMod Q O) (π : ↥Q →* X)
    (hO : ∀ q ∈ O.subgroupOf Q, π q = 1) (hne : ∃ q, π q ≠ 1) :
    ∃ _ : (O.subgroupOf Q).Normal,
      Nonempty (CQ Q O ≃* (↥π.range ⧸ Subgroup.center ↥π.range)) := by
  obtain ⟨-, hN, hqs⟩ := hQ
  refine ⟨hN, ?_⟩
  have hle : O.subgroupOf Q ≤ π.rangeRestrict.ker := fun q hq =>
    (MonoidHom.mem_ker).2 (Subtype.ext (hO q hq))
  let f := QuotientGroup.lift (O.subgroupOf Q) π.rangeRestrict hle
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨q, rfl⟩ := π.rangeRestrict_surjective y
    exact ⟨QuotientGroup.mk q, rfl⟩
  have hker : f.ker ≤ Subgroup.center (Q ⧸ O.subgroupOf Q) := by
    refine hqs.le_center_of_normal (MonoidHom.normal_ker f) fun htop => ?_
    obtain ⟨q, hq⟩ := hne
    apply hq
    have h1 : f (QuotientGroup.mk q) = 1 := (MonoidHom.mem_ker).1 (htop ▸ Subgroup.mem_top _)
    exact congrArg Subtype.val h1
  exact nonempty_centerQuot_equiv f hf hqs hker

/-- `|π(G)/Z(π(G))| ≤ |K|^{m²}`. -/
theorem card_cq_range_le {K : Type*} [Field K] [Fintype K] {m : ℕ} (π : G →* GL (Fin m) K) :
    Nat.card (↥π.range ⧸ Subgroup.center ↥π.range) ≤ Fintype.card K ^ (m * m) := by
  classical
  have h1 : Nat.card (↥π.range ⧸ Subgroup.center ↥π.range) ≤ Nat.card π.range :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.index_dvd_card _)
  have h2 : Nat.card π.range ≤ Nat.card (GL (Fin m) K) := Subgroup.card_le_card_group _
  have h3 : Nat.card (GL (Fin m) K) ≤ Nat.card (Matrix (Fin m) (Fin m) K) :=
    Nat.card_le_card_of_injective _ Units.val_injective
  have h4 : Nat.card (Matrix (Fin m) (Fin m) K) = Fintype.card K ^ (m * m) := by
    rw [show Nat.card (Matrix (Fin m) (Fin m) K) = Nat.card (Fin m → Fin m → K) from rfl,
      Nat.card_fun, Nat.card_fun, Nat.card_eq_fintype_card (α := K),
      Nat.card_eq_fintype_card (α := Fin m),
      Fintype.card_fin, ← pow_mul]
  omega

/-- **A classical image makes the central quotient nonalternating.** -/
theorem cqNonalt_of_classical {p : ℕ} [Fact p.Prime] {Q O : Subgroup G}
    (hQ : IsQuasisimpleMod Q O) {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}
    (π : ↥Q →* GL (Fin n) K) (hcl : IsClassicalMatrixGroup 64 0 π.range)
    (hO : ∀ q ∈ O.subgroupOf Q, π q = 1) (hne : ∃ q, π q ≠ 1) : CQNonalt Q O := by
  obtain ⟨hN, ⟨e⟩⟩ := cq_equiv_range hQ π hO hne
  let _inst : Algebra (ZMod p) K := ZMod.algebra K p
  have h := classical_nonalt_of_ge (p := p) hcl.1 π.range hcl
  exact ⟨hN, fun k => ⟨fun e' => (h k).false (e.symm.trans e')⟩⟩

end CQ

section Arg

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {d : ℕ}

/-- **The component moving an argument acts there through the whole classical image; the others
act trivially** (`single_comp`). Here `π : D̂ → GL(n, K)` is the natural action on the argument
`F_p^d` (`e`, natural or dual), its image is a classical group in dimension at least `64`,
`D̂ = E K` with `E = ⨆_j Q_j`, `K` acts trivially on the argument and contains `O`, and the `Q_j`
commute modulo `O` and are quasisimple modulo `O`. -/
theorem arg_factor (ρk : G →* Matrix (Fin d) (Fin d) (ZMod p)) (Dh Kk O : Subgroup G) [O.Normal]
    {ι : Type*} (Q : ι → Subgroup G) (hQ : ∀ j, IsQuasisimpleMod (Q j) O)
    (hcomm : ∀ j j', j ≠ j' → ∀ x ∈ Q j, ∀ y ∈ Q j', x * y * x⁻¹ * y⁻¹ ∈ O)
    (hQD : ∀ j, Q j ≤ Dh) (hOK : O ≤ Kk) (hKtriv : ∀ κ ∈ Kk, ρk κ = 1)
    (hcov : ∀ x ∈ Dh, ∃ e ∈ ⨆ j, Q j, e⁻¹ * x ∈ Kk)
    {K : Type} [Field K] [Fintype K] {n : ℕ} (e : (Fin d → ZMod p) ≃+ (Fin n → K))
    (π : ↥Dh →* GL (Fin n) K) (b : Bool) (hcl : IsClassicalMatrixGroup 64 0 π.range)
    (he : ∀ (h : ↥Dh) v, e (ρk h *ᵥ v) = natMat b (π h) *ᵥ e v) (j : ι)
    (hnt : ∃ q ∈ Q j, ρk q ≠ 1) :
    (π.comp (Subgroup.inclusion (hQD j))).range = π.range ∧
      (∀ o ∈ O.subgroupOf (Q j), π.comp (Subgroup.inclusion (hQD j)) o = 1) ∧
      (∃ q, π.comp (Subgroup.inclusion (hQD j)) q ≠ 1) ∧
      (∀ (q : ↥(Q j)) v,
        e (ρk q *ᵥ v) = natMat b (π.comp (Subgroup.inclusion (hQD j)) q) *ᵥ e v) ∧
      ∀ j', j' ≠ j → ∀ q ∈ Q j', ρk q = 1 := by
  -- `π` detects the action on the argument
  have hπ1 : ∀ h : ↥Dh, π h = 1 ↔ ρk h = 1 := by
    intro h
    constructor
    · intro hh
      refine mat_eq_one_of fun v => e.injective ?_
      rw [he, hh, natMat_one, one_mulVec]
    · intro hh
      refine eq_one_of_natMat (b := b) (mat_eq_one_of fun y => ?_)
      obtain ⟨v, rfl⟩ := e.surjective y
      rw [← he, hh, one_mulVec]
  have hπK : ∀ h : ↥Dh, (h : G) ∈ Kk → π h = 1 := fun h hh => (hπ1 h).2 (hKtriv _ hh)
  have hT : IsQuasisimple π.range := Cited.kleidmanLiebeck90_classical_quasisimple K n _ hcl
  let S : ι → Subgroup ↥Dh := fun j => (Q j).subgroupOf Dh
  -- generation
  have hgen : π.range ≤ ⨆ j, (S j).map π := by
    rintro _ ⟨h, rfl⟩
    obtain ⟨x, hx, hκ⟩ := hcov h h.2
    have hxD : x ∈ Dh := iSup_le (fun j => hQD j) hx
    have e1 : h = ⟨x, hxD⟩ * ⟨x⁻¹ * h, Dh.mul_mem (Dh.inv_mem hxD) h.2⟩ := by
      apply Subtype.ext; simp
    rw [e1, map_mul, hπK ⟨x⁻¹ * h, Dh.mul_mem (Dh.inv_mem hxD) h.2⟩ hκ, mul_one]
    refine iSup_induction' Q (fun x => ∀ hx : x ∈ Dh, π ⟨x, hx⟩ ∈ ⨆ j, (S j).map π)
      (fun j y hy hyD => Subgroup.mem_iSup_of_mem j ⟨⟨y, hyD⟩, hy, rfl⟩)
      (fun h1 => by
        have e0 : (⟨1, h1⟩ : ↥Dh) = 1 := rfl
        rw [e0, map_one]; exact Subgroup.one_mem _) (fun x y hx hy h₁ h₂ hxy => ?_) hx hxD
    have hxD' := iSup_le (fun j => hQD j) hx
    have hyD' := iSup_le (fun j => hQD j) hy
    have e2 : (⟨x * y, hxy⟩ : ↥Dh) = ⟨x, hxD'⟩ * ⟨y, hyD'⟩ := rfl
    rw [e2, map_mul]
    exact Subgroup.mul_mem _ (h₁ hxD') (h₂ hyD')
  -- perfectness
  have hperf : ∀ j, (S j).map π ≤ ⁅(S j).map π, (S j).map π⁆ := by
    intro j
    rintro _ ⟨q, hq, rfl⟩
    have hq' : (q : G) ∈ Q j := hq
    obtain ⟨c, hc, o, ho, hco⟩ := Subgroup.mem_sup_of_normal_right.1 (le_comm_sup (hQ j) hq')
    have hmap : ⁅Q j, Q j⁆ = (⁅S j, S j⁆).map Dh.subtype := by
      rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype, inf_eq_left.2 (hQD j)]
    rw [hmap] at hc
    obtain ⟨s, hs, hsc⟩ := hc
    have hoD : o ∈ Dh := by
      have : o = (s : G)⁻¹ * q := by rw [← hco, ← hsc]; simp
      rw [this]; exact Dh.mul_mem (Dh.inv_mem s.2) q.2
    have e1 : q = s * ⟨o, hoD⟩ := Subtype.ext (by rw [← hco, ← hsc]; rfl)
    rw [e1, map_mul, hπK ⟨o, hoD⟩ (hOK ho), mul_one, ← Subgroup.map_commutator]
    exact ⟨s, hs, rfl⟩
  have hcommS : ∀ j j', j ≠ j' → ∀ x ∈ S j, ∀ y ∈ S j', π x * π y = π y * π x := by
    intro j j' hjj x hx y hy
    have h1 : π (x * y * x⁻¹ * y⁻¹) = 1 := hπK _ (hOK (hcomm j j' hjj _ hx _ hy))
    simp only [map_mul, map_inv] at h1
    calc π x * π y = π x * π y * (π x)⁻¹ * (π y)⁻¹ * (π y * π x) := by group
      _ = π y * π x := by rw [h1, one_mul]
  obtain ⟨q₀, hq₀, hρq₀⟩ := hnt
  have hj : (S j).map π ≠ ⊥ := by
    intro hbot
    apply hρq₀
    have hmem : π ⟨q₀, hQD j hq₀⟩ ∈ (S j).map π := ⟨_, hq₀, rfl⟩
    rw [hbot] at hmem
    exact (hπ1 _).1 hmem
  obtain ⟨hrange, hoth⟩ := single_comp π S hT hgen hperf hcommS j hj
  refine ⟨?_, fun o ho => hπK _ (hOK ho), ⟨⟨q₀, hq₀⟩, fun h => hρq₀ ((hπ1 _).1 h)⟩,
    fun q v => he (Subgroup.inclusion (hQD j) q) v, fun j' hj' q hq => ?_⟩
  · apply le_antisymm
    · rintro _ ⟨q, rfl⟩; exact ⟨_, rfl⟩
    · intro t ht
      rw [← hrange] at ht
      obtain ⟨s, hs, rfl⟩ := ht
      exact ⟨⟨s, hs⟩, rfl⟩
  · have hmem : π ⟨q, hQD j' hq⟩ ∈ (S j').map π := ⟨_, hq, rfl⟩
    rw [hoth j' hj'] at hmem
    exact (hπ1 _).1 hmem

end Arg

section LayerNat

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime] {dU d : ℕ}

/-- **A layer moved by one component is trivial or isomorphic to an argument or its dual**
(`tensor:restriction-c-r`, with `nat_iso`). On the layer `B/A` of `F_p^{d_U}`, `O` and the `Q_j`,
`j ≠ j₀`, act trivially, and `Q_{j₀}` acts through the natural module `ψ : K₁^{m₁} → B` of a
homomorphism `π₁` onto a classical group; on the argument `F_p^d`, `Q_{j₀}` acts through the natural
or dual module of `π₂` (classical image of dimension at least `64`, central quotient of order
`> p^N`, `N ≥ 63 d_U`), and the `Q_j`, `j ≠ j₀`, act trivially. Then `⨆_j Q_j` acts trivially on
the layer, or the layer is isomorphic to the argument or to its contragredient.

Proof: if `π₁` is trivial, so is the layer. Otherwise the central quotients of `π₁(Q_{j₀})` and
`π₂(Q_{j₀})` are both that of `Q_{j₀}/O` (`cq_equiv_range`), so `|K₁|^{m₁²} > p^N`, while
`|K₁|^{m₁} ≤ p^{d_U}` (`ψ` is injective); hence `m₁ ≥ 64`, and `nat_iso` gives the isomorphism. -/
theorem layer_nat (ρU : G →* Matrix (Fin dU) (Fin dU) (ZMod p))
    (ρk : G →* Matrix (Fin d) (Fin d) (ZMod p)) (O : Subgroup G) {ι : Type*}
    (Q : ι → Subgroup G) (hQ : ∀ j, IsQuasisimpleMod (Q j) O)
    (A B : Submodule (ZMod p) (Fin dU → ZMod p))
    (hinvA : ∀ g ∈ ⨆ j, Q j, ∀ v ∈ A, ρU g *ᵥ v ∈ A)
    (hOtr : ∀ o ∈ O, ∀ v ∈ B, ρU o *ᵥ v - v ∈ A) (j₀ : ι)
    (hother : ∀ j, j ≠ j₀ → ∀ q ∈ Q j, ∀ v ∈ B, ρU q *ᵥ v - v ∈ A)
    (hotherk : ∀ j, j ≠ j₀ → ∀ q ∈ Q j, ρk q = 1)
    {K₁ : Type} [Field K₁] [Fintype K₁] {m₁ : ℕ} (π₁ : ↥(Q j₀) →* GL (Fin m₁) K₁)
    (ψ : (Fin m₁ → K₁) →+ (Fin dU → ZMod p)) (hcl₁ : IsClassicalMatrixGroup 0 0 π₁.range)
    (hψ1 : ∀ y, ψ y ∈ B) (hψ2 : ∀ y, ψ y ∈ A → y = 0) (hψ3 : ∀ u ∈ B, ∃ y, u - ψ y ∈ A)
    (hψ4 : ∀ (q : ↥(Q j₀)) y,
      ρU q *ᵥ ψ y - ψ (((π₁ q : GL (Fin m₁) K₁) : Matrix (Fin m₁) (Fin m₁) K₁) *ᵥ y) ∈ A)
    {K₂ : Type} [Field K₂] [Fintype K₂] [CharP K₂ p] {n₂ : ℕ}
    (e₂ : (Fin d → ZMod p) ≃+ (Fin n₂ → K₂)) (π₂ : ↥(Q j₀) →* GL (Fin n₂) K₂) (b₂ : Bool)
    (hcl₂ : IsClassicalMatrixGroup 64 0 π₂.range) (hO₂ : ∀ o ∈ O.subgroupOf (Q j₀), π₂ o = 1)
    (hn₂ : ∃ q, π₂ q ≠ 1)
    (he₂ : ∀ (q : ↥(Q j₀)) v, e₂ (ρk q *ᵥ v) = natMat b₂ (π₂ q) *ᵥ e₂ v)
    {N : ℕ} (hbig : p ^ N < Nat.card (↥π₂.range ⧸ Subgroup.center ↥π₂.range))
    (hNd : dU * 63 ≤ N) :
    (∀ g ∈ ⨆ j, Q j, ∀ v ∈ B, ρU g *ᵥ v - v ∈ A) ∨
    ∃ (b : Bool) (φ : (Fin d → ZMod p) →ₗ[ZMod p] (Fin dU → ZMod p)),
      (∀ v, φ v ∈ B) ∧ (∀ v, φ v ∈ A → v = 0) ∧ (∀ u ∈ B, ∃ v, u - φ v ∈ A) ∧
      ∀ g ∈ ⨆ j, Q j, ∀ v,
        ρU g *ᵥ φ v - φ ((if b then GroupIso.W19KerR.dualMat ρk else ρk) g *ᵥ v) ∈ A := by
  classical
  obtain ⟨-, hNQ, hqs⟩ := hQ j₀
  by_cases htriv : ∀ q, π₁ q = 1
  · left
    refine layer_triv_iSup Q ρU A B hinvA (fun j q hq v hv => ?_)
    by_cases hj : j = j₀
    · subst hj
      obtain ⟨y, hy⟩ := hψ3 v hv
      have h1 := hψ4 ⟨q, hq⟩ y
      rw [htriv, Units.val_one, one_mulVec] at h1
      have hqQ : q ∈ ⨆ j, Q j := Subgroup.mem_iSup_of_mem j hq
      have e : ρU q *ᵥ v - v = (ρU q *ᵥ (v - ψ y) - (v - ψ y)) + (ρU q *ᵥ ψ y - ψ y) := by
        rw [mulVec_sub]; abel
      rw [e]
      exact A.add_mem (A.sub_mem (hinvA q hqQ _ hy) hy) h1
    · exact hother j hj q hq v hv
  right
  push Not at htriv
  obtain ⟨q₁, hq₁⟩ := htriv
  have hO₁ : ∀ o ∈ O.subgroupOf (Q j₀), π₁ o = 1 := by
    intro o ho
    apply Units.ext
    rw [Units.val_one]
    refine mat_eq_one_of fun y => ?_
    have h1 := hOtr o ho (ψ y) (hψ1 y)
    have h2 := hψ4 o y
    have h3 : ψ (((π₁ o : GL (Fin m₁) K₁) : Matrix (Fin m₁) (Fin m₁) K₁) *ᵥ y - y) ∈ A := by
      have : ψ (((π₁ o : GL (Fin m₁) K₁) : Matrix (Fin m₁) (Fin m₁) K₁) *ᵥ y - y) =
          (ρU o *ᵥ ψ y - ψ y) -
            (ρU o *ᵥ ψ y - ψ (((π₁ o : GL (Fin m₁) K₁) : Matrix (Fin m₁) (Fin m₁) K₁) *ᵥ y)) := by
        rw [map_sub]; abel
      rw [this]
      exact A.sub_mem h1 h2
    exact sub_eq_zero.1 (hψ2 _ h3)
  -- the dimension of the natural module of `π₁`
  obtain ⟨_, ⟨e1⟩⟩ := cq_equiv_range (hQ j₀) π₁ hO₁ ⟨q₁, hq₁⟩
  obtain ⟨_, ⟨e2⟩⟩ := cq_equiv_range (hQ j₀) π₂ hO₂ hn₂
  have hcard : Nat.card (↥π₁.range ⧸ Subgroup.center ↥π₁.range) =
      Nat.card (↥π₂.range ⧸ Subgroup.center ↥π₂.range) := Nat.card_congr (e1.symm.trans e2).toEquiv
  have hm : 64 ≤ m₁ := by
    by_contra hm
    push Not at hm
    have hinj : Function.Injective ψ := fun y y' h => by
      have := hψ2 (y - y') (by rw [map_sub, h, sub_self]; exact A.zero_mem)
      exact sub_eq_zero.1 this
    have hK : Fintype.card K₁ ^ m₁ ≤ p ^ dU := by
      have := Fintype.card_le_of_injective ψ hinj
      simpa [Fintype.card_fun, Fintype.card_fin, ZMod.card] using this
    have hle := card_cq_range_le π₁
    have h1 : Fintype.card K₁ ^ (m₁ * m₁) ≤ p ^ N := by
      calc Fintype.card K₁ ^ (m₁ * m₁) = (Fintype.card K₁ ^ m₁) ^ m₁ := by rw [pow_mul]
        _ ≤ (p ^ dU) ^ m₁ := Nat.pow_le_pow_left hK _
        _ = p ^ (dU * m₁) := by rw [← pow_mul]
        _ ≤ p ^ N := Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by nlinarith)
    omega
  have h₁ : IsClassicalMatrixGroup 64 0 π₁.range := ⟨hm, hcl₁.2⟩
  obtain ⟨b, Φ, hΦb, hΦ⟩ := nat_iso (O.subgroupOf (Q j₀)) hqs π₁ π₂ h₁ hcl₂ hO₁ hO₂
    ⟨q₁, hq₁⟩ hn₂ (ρk.comp (Q j₀).subtype) e₂ b₂ he₂
  refine ⟨b, (ψ.comp Φ).toZModLinearMap p, fun v => hψ1 _, fun v hv => ?_, fun u hu => ?_, ?_⟩
  · have h0 : Φ v = 0 := hψ2 _ hv
    exact hΦb.1 (h0.trans (map_zero Φ).symm)
  · obtain ⟨y, hy⟩ := hψ3 u hu
    obtain ⟨v, rfl⟩ := hΦb.2 y
    exact ⟨v, hy⟩
  · refine layer_inter_iSup Q ρU (if b then GroupIso.W19KerR.dualMat ρk else ρk)
      ((ψ.comp Φ).toZModLinearMap p) A hinvA (fun j q hq v => ?_)
    by_cases hj : j = j₀
    · subst hj
      have hs : (if b then GroupIso.W19KerR.dualMat ρk else ρk) q =
          (if b then GroupIso.W19KerR.dualMat (ρk.comp (Q j).subtype)
            else ρk.comp (Q j).subtype) ⟨q, hq⟩ := by
        cases b <;> rfl
      rw [hs]
      show ρU q *ᵥ ψ (Φ v) - ψ (Φ (_ *ᵥ v)) ∈ A
      rw [hΦ ⟨q, hq⟩ v]
      exact hψ4 ⟨q, hq⟩ (Φ v)
    · have hs : (if b then GroupIso.W19KerR.dualMat ρk else ρk) q = 1 := by
        cases b
        · exact hotherk j hj q hq
        · show (ρk q⁻¹)ᵀ = 1
          rw [hotherk j hj _ ((Q j).inv_mem hq), transpose_one]
      rw [hs, one_mulVec]
      exact hother j hj q hq _ (hψ1 _)

end LayerNat

end GroupIso.W20KerR
