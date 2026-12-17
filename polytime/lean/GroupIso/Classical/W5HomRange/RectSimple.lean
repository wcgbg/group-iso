import GroupIso.Classical.W4OddR.Assemble

/-!
# Semisimplicity of outer tensor products with an absolutely irreducible factor

Helpers for `GroupIso.Classical.W4OddR.crossFactor_semisimple` (`family:odd-image`),
namespace `GroupIso.W5HomRange`. No citation is used.

* `iSup_simpleK_eq_top`: if `K^b` (`K` a finite field of characteristic `p`) is semisimple over
  `F_p` under a matrix group `N`, it is the sum of its simple `N`-invariant `K`-subspaces. An
  additive equivariant projection onto an invariant `K`-subspace is averaged over `Kˣ`, whose order
  `|K| - 1` is prime to `p`, to a `K`-linear one.
* `rowSub_simple`: for an irreducible family `G(g)` with scalar centralizer (over the elements
  with `N(g) = 1`) and a simple `N`-invariant `K`-subspace `Z ≤ K^b`, the matrices with rows in `Z`
  form a simple `K`-module under `C ↦ G(g) C N(g)ᵀ`: an invariant subspace contains a matrix
  `v wᵀ` of rank one (a matrix of minimal column support has proportional columns, by Schur's
  lemma for `G`), hence all `x zᵀ`, `z ∈ Z`.
* `sumSimple_rect`: hence `Mat(n × b, K)` is semisimple over `F_p` (`sumSimple_of_irred`).
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical GroupIso.Classical.W4OddR

/-! ## Images of sums of simple modules -/

section Map

variable {D : Type*} [Group D] {W W' : Type*} [AddCommGroup W] [AddCommGroup W']

/-- The image of a sum of simple invariant subgroups under an injective equivariant map. -/
theorem sumSimple_map {ρ : Representation ℤ D W} {ρ' : Representation ℤ D W'} (f : W →+ W')
    (hf : Function.Injective f) (heq : ∀ g x, f (ρ g x) = ρ' g (f x)) {N : AddSubgroup W}
    (h : SumSimple ρ N) : SumSimple ρ' (N.map f) := by
  obtain ⟨𝒯, h𝒯, rfl⟩ := h
  refine ⟨(fun T => T.map f) '' 𝒯, ?_, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩
    obtain ⟨hTi, hTs⟩ := h𝒯 T hT
    refine ⟨?_, fun X hX hXi => ?_⟩
    · rintro g _ ⟨x, hx, rfl⟩
      exact ⟨ρ g x, hTi g x hx, heq g x⟩
    · have hXc : X.comap f ≤ T := fun x hx => by
        obtain ⟨y, hy, hyx⟩ := hX hx
        rwa [← hf hyx]
      have hXci : IsInv ρ (X.comap f) := fun g x hx => by
        change f (ρ g x) ∈ X
        rw [heq]
        exact hXi g _ hx
      have hXmap : (X.comap f).map f = X := by
        refine le_antisymm (AddSubgroup.map_comap_le _ _) fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := hX hx
        exact ⟨y, hx, rfl⟩
      rcases hTs _ hXc hXci with h0 | h0
      · left
        rw [← hXmap, h0, AddSubgroup.map_bot]
      · right
        rw [← hXmap, h0]
  · rw [sSup_image, ← (AddSubgroup.gc_map_comap f).l_sSup]

end Map

/-! ## Simple invariant subspaces -/

section SimpleK

variable {K : Type*} [Field K] {D : Type*} [Group D] {b : ℕ}

/-- `Z` is a simple `N`-invariant `K`-subspace of `K^b`. -/
def IsSimpleK (N : D →* GL (Fin b) K) (Z : Submodule K (Fin b → K)) : Prop :=
  Z ≠ ⊥ ∧ (∀ g, ∀ v ∈ Z, (N g : Matrix (Fin b) (Fin b) K) *ᵥ v ∈ Z) ∧
    ∀ Z' : Submodule K (Fin b → K), Z' ≤ Z →
      (∀ g, ∀ v ∈ Z', (N g : Matrix (Fin b) (Fin b) K) *ᵥ v ∈ Z') → Z' = ⊥ ∨ Z' = Z

variable [Fintype K]

/-- A nonzero invariant subspace contains a simple one. -/
theorem exists_simpleK_le (N : D →* GL (Fin b) K) {C : Submodule K (Fin b → K)}
    (hC : ∀ g, ∀ v ∈ C, (N g : Matrix (Fin b) (Fin b) K) *ᵥ v ∈ C) (hne : C ≠ ⊥) :
    ∃ Z ≤ C, IsSimpleK N Z := by
  classical
  obtain ⟨Z, ⟨hZC, hZi, hZ0⟩, hmin⟩ := Set.Finite.exists_minimal
    (s := {Z : Submodule K (Fin b → K) | Z ≤ C ∧
      (∀ g, ∀ v ∈ Z, (N g : Matrix (Fin b) (Fin b) K) *ᵥ v ∈ Z) ∧ Z ≠ ⊥})
    (Set.toFinite _) ⟨C, le_rfl, hC, hne⟩
  refine ⟨Z, hZC, hZ0, hZi, fun Z' hZ' hZ'i => ?_⟩
  by_cases h0 : Z' = ⊥
  · exact Or.inl h0
  · exact Or.inr (le_antisymm hZ' (hmin ⟨hZ'.trans hZC, hZ'i, h0⟩ hZ'))

/-- `|Kˣ| = |K| - 1 = -1` in `K`. -/
theorem card_units_cast [DecidableEq K] : ((Fintype.card Kˣ : ℕ) : K) = -1 := by
  have h1 : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [Fintype.card_units, Nat.cast_sub h1, FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]

/-- **Averaging an additive equivariant projection** over `Kˣ`: an `N`-invariant `K`-subspace `S`
with an invariant additive complement has an invariant `K`-linear complement. -/
theorem exists_complK (N : D →* GL (Fin b) K) (S : Submodule K (Fin b → K))
    (hS : ∀ g, ∀ v ∈ S, (N g : Matrix (Fin b) (Fin b) K) *ᵥ v ∈ S) (X : AddSubgroup (Fin b → K))
    (hX : ∀ g, ∀ v ∈ X, (N g : Matrix (Fin b) (Fin b) K) *ᵥ v ∈ X)
    (hXS : X ⊓ S.toAddSubgroup = ⊥) (hXS' : X ⊔ S.toAddSubgroup = ⊤) :
    ∃ C : Submodule K (Fin b → K), (∀ g, ∀ v ∈ C, (N g : Matrix (Fin b) (Fin b) K) *ᵥ v ∈ C) ∧
      C ⊓ S = ⊥ ∧ C ⊔ S = ⊤ := by
  classical
  -- the additive projection onto `S` along `X`
  have hdec : ∀ x : Fin b → K, ∃ s ∈ S, x - s ∈ X := fun x => by
    have hx : x ∈ X ⊔ S.toAddSubgroup := hXS' ▸ AddSubgroup.mem_top x
    obtain ⟨y, hy, s, hs, hys⟩ := AddSubgroup.mem_sup.1 hx
    exact ⟨s, hs, by rw [← hys, add_sub_cancel_right]; exact hy⟩
  have huniq : ∀ x s s', s ∈ S → x - s ∈ X → s' ∈ S → x - s' ∈ X → s = s' := by
    intro x s s' hs hsx hs' hs'x
    have h1 : s' - s ∈ X := by
      have : s' - s = (x - s) - (x - s') := by abel
      rw [this]; exact sub_mem hsx hs'x
    have h2 : s' - s ∈ S.toAddSubgroup := sub_mem hs' hs
    have : s' - s ∈ X ⊓ S.toAddSubgroup := ⟨h1, h2⟩
    rw [hXS, AddSubgroup.mem_bot, sub_eq_zero] at this
    exact this.symm
  choose π hπS hπX using hdec
  have hπeq : ∀ x s, s ∈ S → x - s ∈ X → π x = s := fun x s hs hsx =>
    huniq x _ _ (hπS x) (hπX x) hs hsx
  have hπadd : ∀ x y, π (x + y) = π x + π y := fun x y =>
    hπeq _ _ (S.add_mem (hπS x) (hπS y)) (by
      have : x + y - (π x + π y) = (x - π x) + (y - π y) := by abel
      rw [this]; exact add_mem (hπX x) (hπX y))
  have hπS' : ∀ x ∈ S, π x = x := fun x hx => hπeq x x hx (by rw [sub_self]; exact zero_mem _)
  have hπN : ∀ g x, π ((N g : Matrix (Fin b) (Fin b) K) *ᵥ x) =
      (N g : Matrix (Fin b) (Fin b) K) *ᵥ π x := fun g x =>
    hπeq _ _ (hS g _ (hπS x)) (by rw [← Matrix.mulVec_sub]; exact hX g _ (hπX x))
  -- the average `π' x = -Σ_λ λ⁻¹ π(λ x)`
  let π' : (Fin b → K) → (Fin b → K) := fun x =>
    -∑ l : Kˣ, ((l⁻¹ : Kˣ) : K) • π ((l : K) • x)
  have hπ'S : ∀ x, π' x ∈ S := fun x =>
    S.neg_mem (S.sum_mem fun l _ => S.smul_mem _ (hπS _))
  have hπ'id : ∀ x ∈ S, π' x = x := by
    intro x hx
    have : ∀ l : Kˣ, ((l⁻¹ : Kˣ) : K) • π ((l : K) • x) = x := fun l => by
      rw [hπS' _ (S.smul_mem _ hx), smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_smul]
    simp only [π', this, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K,
      card_units_cast, neg_smul, one_smul, neg_neg]
  have hπ'add : ∀ x y, π' (x + y) = π' x + π' y := fun x y => by
    simp only [π', smul_add, hπadd, Finset.sum_add_distrib, neg_add]
  have hπ'smul : ∀ (c : K) x, π' (c • x) = c • π' x := by
    intro c x
    by_cases hc : c = 0
    · subst hc
      have h0 : π 0 = 0 := hπeq 0 0 S.zero_mem (by rw [sub_self]; exact zero_mem _)
      simp [π', h0]
    set u : Kˣ := Units.mk0 c hc
    simp only [π', smul_neg, Finset.smul_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun l => ?_
    simp only [Equiv.coe_mulRight, Units.val_mul, smul_smul, _root_.mul_inv_rev, u,
      Units.val_mk0, Units.val_inv_eq_inv_val]
    congr 1
    field_simp
  have hπ'N : ∀ g x, π' ((N g : Matrix (Fin b) (Fin b) K) *ᵥ x) =
      (N g : Matrix (Fin b) (Fin b) K) *ᵥ π' x := by
    intro g x
    simp only [π', Matrix.mulVec_neg, Matrix.mulVec_sum, Matrix.mulVec_smul, ← hπN]
  let C : Submodule K (Fin b → K) :=
    { carrier := {x | π' x = 0}
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at *
        rw [hπ'add, hx, hy, add_zero]
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        simpa using hπ'smul 0 0
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [hπ'smul, hx, smul_zero] }
  refine ⟨C, fun g v hv => ?_, ?_, ?_⟩
  · change π' _ = 0
    rw [hπ'N]
    have : π' v = 0 := hv
    rw [this, Matrix.mulVec_zero]
  · rw [eq_bot_iff]
    rintro x ⟨hxC, hxS⟩
    have : π' x = 0 := hxC
    rw [hπ'id x hxS] at this
    rw [this]
    exact Submodule.zero_mem _
  · rw [eq_top_iff]
    intro x _
    have hxC : x - π' x ∈ C := by
      change π' (x - π' x) = 0
      rw [sub_eq_add_neg, hπ'add, ← neg_one_smul K (π' x), hπ'smul, hπ'id _ (hπ'S x),
        neg_one_smul, add_neg_cancel]
    have : x = (x - π' x) + π' x := by abel
    rw [this]
    exact Submodule.add_mem_sup hxC (hπ'S x)

/-- **Semisimplicity over `F_p` gives a decomposition into simple `K`-subspaces.** -/
theorem iSup_simpleK_eq_top (N : D →* GL (Fin b) K) (hss : IsSemisimpleAdd (natZ N) ⊤) :
    sSup {Z : Submodule K (Fin b → K) | IsSimpleK N Z} = ⊤ := by
  classical
  set S := sSup {Z : Submodule K (Fin b → K) | IsSimpleK N Z} with hSdef
  have hSi : ∀ g, ∀ v ∈ S, (N g : Matrix (Fin b) (Fin b) K) *ᵥ v ∈ S := by
    intro g
    have : S ≤ S.comap (Matrix.toLin' (N g : Matrix (Fin b) (Fin b) K)) := by
      refine sSup_le fun Z hZ v hv => ?_
      change Matrix.toLin' _ v ∈ S
      rw [Matrix.toLin'_apply]
      exact le_sSup hZ (hZ.2.1 g v hv)
    exact fun v hv => this hv
  by_contra hne
  obtain ⟨X, hXi, -, hXS, hXS'⟩ := hss S.toAddSubgroup le_top (fun g v hv => hSi g v hv)
  obtain ⟨C, hCi, hCS, hCS'⟩ := exists_complK N S hSi X (fun g v hv => hXi g v hv) hXS hXS'
  have hC0 : C ≠ ⊥ := fun h => hne (by rw [h, bot_sup_eq] at hCS'; exact hCS')
  obtain ⟨Z, hZC, hZ⟩ := exists_simpleK_le N hCi hC0
  apply hZ.1
  rw [eq_bot_iff, ← hCS]
  exact le_inf hZC (le_sSup hZ)

end SimpleK

/-! ## Matrices with rows in a simple subspace -/

section Rows

variable {K : Type*} [Field K] {D : Type*} [Group D] {n b : ℕ}

/-- The matrices whose rows lie in `Z`. -/
def rowSub (n : ℕ) (Z : Submodule K (Fin b → K)) : Submodule K (Matrix (Fin n) (Fin b) K) where
  carrier := {C | ∀ j, C j ∈ Z}
  add_mem' := fun hC hC' j => Z.add_mem (hC j) (hC' j)
  zero_mem' := fun _ => Z.zero_mem
  smul_mem' := fun c _ hC j => Z.smul_mem c (hC j)

/-- The rows of `C Nᵀ` are the images of the rows of `C`. -/
theorem mul_transpose_row (C : Matrix (Fin n) (Fin b) K) (M : Matrix (Fin b) (Fin b) K)
    (j : Fin n) : (C * Mᵀ) j = M *ᵥ C j := by
  funext l
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

theorem vecMulVec_row (x : Fin n → K) (z : Fin b → K) (j : Fin n) :
    vecMulVec x z j = x j • z := by
  funext l
  simp [vecMulVec_apply]

theorem mul_vecMulVec' (E : Matrix (Fin n) (Fin n) K) (x : Fin n → K) (z : Fin b → K) :
    E * vecMulVec x z = vecMulVec (E *ᵥ x) z := by
  ext j l
  simp [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

theorem vecMulVec_mul_transpose (x : Fin n → K) (z : Fin b → K) (M : Matrix (Fin b) (Fin b) K) :
    vecMulVec x z * Mᵀ = vecMulVec x (M *ᵥ z) := by
  ext j l
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, transpose_apply]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Every matrix is the sum of its rows. -/
theorem eq_sum_rows (C : Matrix (Fin n) (Fin b) K) :
    C = ∑ j, vecMulVec (Pi.single j 1) (C j) := by
  ext j' l
  simp [vecMulVec_apply, Matrix.sum_apply, Pi.single_apply]

theorem rowSub_inv (G : D →* GL (Fin n) K) (N : D →* GL (Fin b) K) {Z : Submodule K (Fin b → K)}
    (hZ : ∀ g, ∀ v ∈ Z, (N g : Matrix (Fin b) (Fin b) K) *ᵥ v ∈ Z) (g : D) :
    ∀ C ∈ rowSub n Z, rectZ G N g C ∈ rowSub n Z := by
  intro C hC j
  rw [rectZ_apply, Matrix.mul_assoc]
  have : ((G g : Matrix (Fin n) (Fin n) K) * (C * (N g : Matrix (Fin b) (Fin b) K)ᵀ)) j =
      ∑ k, (G g : Matrix (Fin n) (Fin n) K) j k • (C * (N g : Matrix (Fin b) (Fin b) K)ᵀ) k := by
    funext l
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [this]
  exact Z.sum_mem fun k _ => Z.smul_mem _ (by rw [mul_transpose_row]; exact hZ g _ (hC k))

variable [Fintype K]

/-- **The matrices with rows in a simple subspace form a simple module** (an irreducible family
with scalar centralizer on the left). -/
theorem rowSub_simple (G : D →* GL (Fin n) K) (N : D →* GL (Fin b) K)
    (hG1 : ∀ U : Submodule K (Fin n → K),
      (∀ g, N g = 1 → ∀ v ∈ U, (G g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hG2 : ∀ C : Matrix (Fin n) (Fin n) K,
      (∀ g, N g = 1 → (G g : Matrix (Fin n) (Fin n) K) * C = C * G g) → ∃ c : K, C = c • 1)
    {Z : Submodule K (Fin b → K)} (hZ : IsSimpleK N Z) (U : Submodule K (Matrix (Fin n) (Fin b) K))
    (hUZ : U ≤ rowSub n Z) (hU : ∀ g, ∀ C ∈ U, rectZ G N g C ∈ U) : U = ⊥ ∨ U = rowSub n Z := by
  classical
  by_cases hU0 : U = ⊥
  · exact Or.inl hU0
  right
  -- the enveloping subspace of the elements with trivial right action
  set 𝒜 : Submodule K (Matrix (Fin n) (Fin n) K) :=
    Submodule.span K (Set.range fun g : {g : D // N g = 1} => (G g : Matrix (Fin n) (Fin n) K))
    with h𝒜
  have hGU : ∀ g, N g = 1 → ∀ C ∈ U, (G g : Matrix (Fin n) (Fin n) K) * C ∈ U := by
    intro g hg C hC
    have := hU g C hC
    rwa [rectZ_apply, hg, Units.val_one, Matrix.transpose_one, Matrix.mul_one] at this
  have hA1 : ∀ E ∈ 𝒜, ∀ C ∈ U, E * C ∈ U := by
    intro E hE
    induction hE using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨g, hg⟩, rfl⟩ := hx
      exact hGU g hg
    | zero => intro C _; rw [Matrix.zero_mul]; exact U.zero_mem
    | add x y _ _ hx hy => intro C hC; rw [Matrix.add_mul]; exact U.add_mem (hx C hC) (hy C hC)
    | smul c x _ hx => intro C hC; rw [Matrix.smul_mul]; exact U.smul_mem c (hx C hC)
  have hA2 : ∀ g, N g = 1 → ∀ E ∈ 𝒜, (G g : Matrix (Fin n) (Fin n) K) * E ∈ 𝒜 := by
    intro g hg E hE
    induction hE using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨h, hh⟩, rfl⟩ := hx
      refine Submodule.subset_span ⟨⟨g * h, by rw [map_mul, hg, hh, one_mul]⟩, ?_⟩
      simp
    | zero => rw [Matrix.mul_zero]; exact 𝒜.zero_mem
    | add x y _ _ hx hy => rw [Matrix.mul_add]; exact 𝒜.add_mem hx hy
    | smul c x _ hx => rw [Matrix.mul_smul]; exact 𝒜.smul_mem c hx
  have hA3 : (1 : Matrix (Fin n) (Fin n) K) ∈ 𝒜 :=
    Submodule.subset_span ⟨⟨1, map_one N⟩, by simp⟩
  have hA4 : ∀ v : Fin n → K, v ≠ 0 → ∀ x, ∃ E ∈ 𝒜, E *ᵥ v = x := by
    intro v hv x
    let ev : Matrix (Fin n) (Fin n) K →ₗ[K] (Fin n → K) :=
      { toFun := fun E => E *ᵥ v
        map_add' := fun E E' => Matrix.add_mulVec E E' v
        map_smul' := fun c E => Matrix.smul_mulVec c E v }
    have htop : 𝒜.map ev = ⊤ := by
      rcases hG1 (𝒜.map ev) (fun g hg w hw => by
        obtain ⟨E, hE, rfl⟩ := hw
        exact ⟨_, hA2 g hg E hE, by simp [ev, Matrix.mulVec_mulVec]⟩) with h | h
      · exfalso
        have : v ∈ 𝒜.map ev := ⟨1, hA3, by simp [ev]⟩
        rw [h, Submodule.mem_bot] at this
        exact hv this
      · exact h
    have : x ∈ 𝒜.map ev := htop ▸ Submodule.mem_top
    obtain ⟨E, hE, hEx⟩ := this
    exact ⟨E, hE, hEx⟩
  -- a nonzero matrix of minimal column support
  let supp : Matrix (Fin n) (Fin b) K → Finset (Fin b) := fun C =>
    Finset.univ.filter fun l => (fun j => C j l) ≠ 0
  have hex : ∃ k, ∃ C ∈ U, C ≠ 0 ∧ (supp C).card = k := by
    obtain ⟨C, hC, hC0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU0
    exact ⟨_, C, hC, hC0, rfl⟩
  obtain ⟨C, hCU, hC0, hCk⟩ := Nat.find_spec hex
  have hmin : ∀ C' ∈ U, C' ≠ 0 → Nat.find hex ≤ (supp C').card := fun C' hC' hC'0 =>
    Nat.find_min' hex ⟨C', hC', hC'0, rfl⟩
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, (fun j => C j l₀) ≠ 0 := by
    by_contra h
    push Not at h
    exact hC0 (by ext j l; exact congrFun (h l) j)
  set v : Fin n → K := fun j => C j l₀ with hv
  have hcol : ∀ (E : Matrix (Fin n) (Fin n) K) l, (fun j => (E * C) j l) = E *ᵥ fun j => C j l :=
    fun E l => by funext j; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  -- maps from `𝒜` that kill `v` kill every column
  have hker : ∀ E ∈ 𝒜, E *ᵥ v = 0 → ∀ l, E *ᵥ (fun j => C j l) = 0 := by
    intro E hE hEv l
    by_contra hne
    have hEC0 : E * C ≠ 0 := fun h => hne (by rw [← hcol, h]; rfl)
    have hsub : supp (E * C) ⊂ supp C := by
      refine Finset.ssubset_iff_of_subset (fun m hm => ?_) |>.2 ⟨l₀, ?_, ?_⟩
      · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        intro h0
        apply hm
        rw [hcol, h0, Matrix.mulVec_zero]
      · simpa [supp] using hl₀
      · simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [hcol]
        exact hEv
    have := hmin _ (hA1 E hE C hCU) hEC0
    have := Finset.card_lt_card hsub
    omega
  -- each column is a multiple of `v`
  have hprop : ∀ l, ∃ c : K, (fun j => C j l) = c • v := by
    intro l
    choose E hE hEx using hA4 v hl₀
    have hwd : ∀ x (E' : Matrix (Fin n) (Fin n) K), E' ∈ 𝒜 → E' *ᵥ v = x →
        E x *ᵥ (fun j => C j l) = E' *ᵥ (fun j => C j l) := by
      intro x E' hE' hE'x
      have := hker (E x - E') (𝒜.sub_mem (hE x) hE')
        (by rw [Matrix.sub_mulVec, hEx, hE'x, sub_self]) l
      rwa [Matrix.sub_mulVec, sub_eq_zero] at this
    let θ : (Fin n → K) →ₗ[K] (Fin n → K) :=
      { toFun := fun x => E x *ᵥ (fun j => C j l)
        map_add' := fun x y => by
          rw [hwd (x + y) (E x + E y) (𝒜.add_mem (hE x) (hE y))
            (by rw [Matrix.add_mulVec, hEx, hEx]), Matrix.add_mulVec]
        map_smul' := fun c x => by
          rw [hwd (c • x) (c • E x) (𝒜.smul_mem c (hE x))
            (by rw [Matrix.smul_mulVec, hEx]), Matrix.smul_mulVec]
          rfl }
    have hθ : ∀ x, θ x = E x *ᵥ (fun j => C j l) := fun _ => rfl
    obtain ⟨c, hc⟩ := hG2 (LinearMap.toMatrix' θ) fun g hg => by
      refine Matrix.toLin'.injective (LinearMap.ext fun x => ?_)
      simp only [Matrix.toLin'_mul, Matrix.toLin'_toMatrix', LinearMap.comp_apply,
        Matrix.toLin'_apply]
      rw [hθ, hθ, hwd ((G g : Matrix (Fin n) (Fin n) K) *ᵥ x) _ (hA2 g hg _ (hE x))
        (by rw [← Matrix.mulVec_mulVec, hEx]), Matrix.mulVec_mulVec]
    refine ⟨c, ?_⟩
    have h1 : θ v = fun j => C j l := by
      rw [hθ, hwd v 1 hA3 (Matrix.one_mulVec v), Matrix.one_mulVec]
    rw [← h1, ← Matrix.toLin'_toMatrix' θ, Matrix.toLin'_apply, hc, Matrix.smul_mulVec,
      Matrix.one_mulVec]
  choose c hc using hprop
  have hCvw : C = vecMulVec v c := by
    ext j l
    have := congrFun (hc l) j
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [vecMulVec_apply, this, mul_comm]
  -- the row vector lies in `Z`
  obtain ⟨j₀, hj₀⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hl₀ (funext h)
  have hcZ : c ∈ Z := by
    have := hUZ hCU j₀
    rw [hCvw, vecMulVec_row] at this
    have h' := Z.smul_mem (v j₀)⁻¹ this
    rwa [smul_smul, inv_mul_cancel₀ hj₀, one_smul] at h'
  have hc0 : c ≠ 0 := fun h => hC0 (by rw [hCvw, h]; ext j l; simp [vecMulVec_apply])
  -- all `x zᵀ` with `z ∈ Z` lie in `U`
  let Z' : Submodule K (Fin b → K) :=
    { carrier := {z | ∀ x : Fin n → K, vecMulVec x z ∈ U}
      add_mem' := fun {z z'} hz hz' x => by
        have : vecMulVec x (z + z') = vecMulVec x z + vecMulVec x z' := by
          ext j l; simp [vecMulVec_apply, mul_add]
        rw [this]; exact U.add_mem (hz x) (hz' x)
      zero_mem' := fun x => by
        have : vecMulVec x (0 : Fin b → K) = 0 := by ext j l; simp [vecMulVec_apply]
        rw [this]; exact U.zero_mem
      smul_mem' := fun a z hz x => by
        have : vecMulVec x (a • z) = a • vecMulVec x z := by
          ext j l; simp [vecMulVec_apply]; ring
        rw [this]; exact U.smul_mem a (hz x) }
  have hcZ' : c ∈ Z' := by
    intro x
    obtain ⟨E, hE, hEx⟩ := hA4 v hl₀ x
    rw [← hEx, ← mul_vecMulVec', ← hCvw]
    exact hA1 E hE C hCU
  have hZ'i : ∀ g, ∀ z ∈ Z', (N g : Matrix (Fin b) (Fin b) K) *ᵥ z ∈ Z' := by
    intro g z hz x
    have := hU g _ (hz (((G g)⁻¹ : GL (Fin n) K) *ᵥ x))
    rwa [rectZ_apply, mul_vecMulVec', vecMulVec_mul_transpose, Matrix.mulVec_mulVec,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec] at this
  have hZZ' : Z ≤ Z' := by
    rcases hZ.2.2 (Z ⊓ Z') inf_le_left (fun g z hz => ⟨hZ.2.1 g z hz.1, hZ'i g z hz.2⟩) with h | h
    · exfalso
      have : c ∈ Z ⊓ Z' := ⟨hcZ, hcZ'⟩
      rw [h, Submodule.mem_bot] at this
      exact hc0 this
    · rw [← h]; exact inf_le_right
  refine le_antisymm hUZ fun C' hC' => ?_
  rw [eq_sum_rows C']
  exact U.sum_mem fun j _ => hZZ' (hC' j) _

variable {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **Outer tensor products with an absolutely irreducible left factor are semisimple.** If the
left family `G` is irreducible with scalar centralizer on the elements acting trivially on the
right, and `K^b` is semisimple over `F_p` under `N`, then `Mat(n × b, K)` under
`C ↦ G(g) C N(g)ᵀ` is a sum of simple invariant subgroups. -/
theorem sumSimple_rect (G : D →* GL (Fin n) K) (N : D →* GL (Fin b) K)
    (hG1 : ∀ U : Submodule K (Fin n → K),
      (∀ g, N g = 1 → ∀ v ∈ U, (G g : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ U) → U = ⊥ ∨ U = ⊤)
    (hG2 : ∀ C : Matrix (Fin n) (Fin n) K,
      (∀ g, N g = 1 → (G g : Matrix (Fin n) (Fin n) K) * C = C * G g) → ∃ c : K, C = c • 1)
    (hN : IsSemisimpleAdd (natZ N) ⊤) : SumSimple (rectZ G N) ⊤ := by
  classical
  set 𝒵 := {Z : Submodule K (Fin b → K) | IsSimpleK N Z}
  have hrow : ∀ Z : 𝒵, SumSimple (rectZ G N) (rowSub n (Z : Submodule K (Fin b → K))).toAddSubgroup :=
    fun Z => sumSimple_of_irred (rectZ G N) (fun g c x => by simp) _
      (rowSub_inv G N Z.2.2.1 ) (fun U' hU' hU'i => rowSub_simple G N hG1 hG2 Z.2 U' hU' hU'i)
  have htop : (⨆ Z : 𝒵, (rowSub n (Z : Submodule K (Fin b → K))).toAddSubgroup) = ⊤ := by
    rw [eq_top_iff]
    intro C _
    rw [eq_sum_rows C]
    refine sum_mem fun j _ => ?_
    have hz : C j ∈ sSup 𝒵 := by rw [iSup_simpleK_eq_top N hN]; exact Submodule.mem_top
    rw [sSup_eq_iSup'] at hz
    generalize C j = z at hz ⊢
    induction hz using Submodule.iSup_induction' with
    | mem Z z hz =>
      refine AddSubgroup.mem_iSup_of_mem Z fun j' => ?_
      rw [vecMulVec_row]
      exact Z.1.smul_mem _ hz
    | zero =>
      have : vecMulVec (Pi.single j (1 : K)) (0 : Fin b → K) = 0 := by
        ext j' l; simp [vecMulVec_apply]
      rw [this]; exact zero_mem _
    | add z z' _ _ hz hz' =>
      have : vecMulVec (Pi.single j (1 : K)) (z + z') =
          vecMulVec (Pi.single j 1) z + vecMulVec (Pi.single j 1) z' := by
        ext j' l; simp [vecMulVec_apply, mul_add]
      rw [this]; exact add_mem hz hz'
  rw [← htop]
  exact sumSimple_iSup hrow

end Rows

end GroupIso.W5HomRange
