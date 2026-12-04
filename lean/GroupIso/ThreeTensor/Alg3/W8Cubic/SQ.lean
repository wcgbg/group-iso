import GroupIso.ThreeTensor.Alg3.W7Cubic.Subquot
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Simple subquotients: intervals, scalar restriction and the socle argument

Generic helpers for `GroupIso.W4Cubic.target_simple_detect` (`cubic:detection`), in the language of `GroupIso.W7Cubic.SQ` (families `A : G → V →ₗ[F] V`).

* `sq_inf`, `sq_sup`: a simple subquotient `N/P` is isomorphic to `(N ⊓ B)/(P ⊓ B)` when
  `N ≤ B ⊔ P`, and to `(N ⊔ B)/(P ⊔ B)` when `N ⊓ (B ⊔ P) = P`, for an invariant `B`.
* `sq_of_iSup`: a nonzero simple subquotient lying above `L` and below `L ⊔ ⨆_{i ∈ s} W_i`
  (all `W_i ≥ L` invariant) is isomorphic to one lying above `L` and below some `W_i`.
* `sq_restrict`: for a field `K ⊇ F` (`K` finite) and `K`-linear maps, a nonzero `F`-simple
  subquotient of a finite-dimensional `K`-space is isomorphic to an `F`-simple subquotient `Y/P'`
  inside a `K`-simple subquotient `N'/P'` (the descent step of `cubic:field-descent`, in the form
  "a simple `F`-subquotient of a `K`-module is a constituent of a `K`-simple subquotient
  restricted to `F`"; the restriction of a `K`-simple module is `F`-isotypic, being the sum of
  the `λ Y₀` for one simple `F`-submodule `Y₀`).
* `socle_argument`: the socle argument of `cubic:socle-witness`: if `J` has only composition
  factors with a property `Deg`, the socle of `V/J` has none, and an invariant `Q` has exactly
  one isomorphism type of composition factor outside `Deg`, that of `N₀/P₀`, which occurs in `Q`,
  then `N₀/P₀` embeds in `V/J`.
-/

namespace GroupIso.W8Cubic

open GroupIso.W7Cubic

section Generic

variable {F G V : Type*} [Field F] [AddCommGroup V] [Module F V] {A : G → V →ₗ[F] V}

/-- **Intersecting with an invariant subspace.** If `N ≤ B ⊔ P`, then `(N ⊓ B)/(P ⊓ B)` is a
simple subquotient isomorphic to `N/P`. -/
theorem sq_inf {N P B : Submodule F V} (hs : SQ A N P) (hB : Inv A B) (hN : N ≤ B ⊔ P) :
    SQ A (N ⊓ B) (P ⊓ B) ∧ SQIso A N P A (N ⊓ B) (P ⊓ B) := by
  have hle : P ⊓ B ≤ N ⊓ B := inf_le_inf_right _ hs.le
  have hs₁ : SQ A (N ⊓ B) (P ⊓ B) := by
    refine ⟨hle, hs.invN.inf hB, hs.invP.inf hB, fun X hPX hXN hX => ?_⟩
    rcases hs.simple (P ⊔ X) le_sup_left (sup_le hs.le (hXN.trans inf_le_left))
      (hs.invP.sup hX) with h | h
    · left
      exact le_antisymm (le_inf (h ▸ le_sup_right) (hXN.trans inf_le_right)) hPX
    · right
      refine le_antisymm hXN (fun x hx => ?_)
      have hxs : x ∈ P ⊔ X := h ▸ hx.1
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxs
      have hbB : b ∈ B := (hXN hb).2
      have haB : a ∈ B := by
        have := B.sub_mem hx.2 hbB
        simpa using this
      exact X.add_mem (hPX ⟨ha, haB⟩) hb
  have hinc : SQIso A (N ⊓ B) (P ⊓ B) A N P := by
    refine ⟨LinearMap.id, fun x hx => hx.1, fun x hx => ⟨fun h => ⟨h, hx.2⟩, fun h => h.1⟩,
      fun y hy => ?_, fun g x _ => by simp⟩
    obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 (hN hy)
    have hbN : b ∈ N := by
      have := N.sub_mem hy (hs.le ha)
      simpa using this
    exact ⟨b, ⟨hbN, hb⟩, by simp [P.neg_mem ha]⟩
  exact ⟨hs₁, sqIso_symm hs₁ hs hinc⟩

/-- **Adding an invariant subspace.** If `N ⊓ (B ⊔ P) ≤ P`, then `(N ⊔ B)/(P ⊔ B)` is a simple
subquotient isomorphic to `N/P`. -/
theorem sq_sup {N P B : Submodule F V} (hs : SQ A N P) (hB : Inv A B) (hN : N ⊓ (B ⊔ P) ≤ P) :
    SQ A (N ⊔ B) (P ⊔ B) ∧ SQIso A N P A (N ⊔ B) (P ⊔ B) := by
  have hiso : SQIso A N P A (N ⊔ B) (P ⊔ B) := by
    refine ⟨LinearMap.id, fun x hx => Submodule.mem_sup_left hx, fun x hx => ⟨fun h => ?_,
      fun h => Submodule.mem_sup_left h⟩, fun y hy => ?_, fun g x _ => by simp⟩
    · exact hN ⟨hx, by rw [sup_comm]; exact h⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
      exact ⟨a, ha, by simp [(P ⊔ B).neg_mem (Submodule.mem_sup_right hb)]⟩
  exact ⟨hs.of_sqIso hiso (sup_le_sup_right hs.le _) (hs.invN.sup hB) (hs.invP.sup hB), hiso⟩

/-- A nonzero simple subquotient stays nonzero along an isomorphism. -/
theorem ne_of_sqIso {V' : Type*} [AddCommGroup V'] [Module F V'] {B : G → V' →ₗ[F] V'}
    {N P : Submodule F V} {N' P' : Submodule F V'} (hs : SQ A N P) (hne : N ≠ P)
    (h : SQIso A N P B N' P') : N' ≠ P' := by
  intro he
  obtain ⟨f, hfN, hfP, -, -⟩ := h
  apply hne
  refine le_antisymm (fun x hx => ?_) hs.le
  exact (hfP x hx).1 (he ▸ hfN x hx)

/-- **A nonzero simple subquotient below a finite sum.** If `L ≤ P`, `N ≤ L ⊔ ⨆_{i ∈ s} W_i`
with `L ≤ W_i` invariant, then `N/P` is isomorphic to a nonzero simple subquotient `N₁/P₁` with
`L ≤ P₁` and `N₁ ≤ W_i` for some `i ∈ s`. -/
theorem sq_of_iSup {ι : Type*} [DecidableEq ι] (W : ι → Submodule F V) (hW : ∀ i, Inv A (W i))
    {L : Submodule F V} (hL : Inv A L) (s : Finset ι) :
    (∀ i ∈ s, L ≤ W i) → ∀ (N P : Submodule F V), SQ A N P → N ≠ P → L ≤ P →
      N ≤ L ⊔ ⨆ i ∈ s, W i →
      ∃ i ∈ s, ∃ N₁ P₁ : Submodule F V, L ≤ P₁ ∧ N₁ ≤ W i ∧ SQ A N₁ P₁ ∧ N₁ ≠ P₁ ∧
        SQIso A N P A N₁ P₁ := by
  induction s using Finset.induction_on with
  | empty =>
    intro _ N P hs hne hLP hN
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, sup_bot_eq] at hN
    exact absurd (le_antisymm (hN.trans hLP) hs.le) hne
  | insert a s ha ih =>
    intro hLW N P hs hne hLP hN
    set B := L ⊔ ⨆ i ∈ s, W i with hBdef
    have hBinv : Inv A B := by
      refine hL.sup ?_
      intro g x hx
      induction hx using Submodule.iSup_induction' with
      | mem i x hx =>
        induction hx using Submodule.iSup_induction' with
        | mem hi x hx => exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (hW i g x hx))
        | zero => simp
        | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    by_cases hNB : N ≤ B ⊔ P
    · obtain ⟨hs₁, hiso₁⟩ := sq_inf hs hBinv hNB
      obtain ⟨i, hi, N₁, P₁, h1, h2, h3, h4, h5⟩ := ih (fun i hi => hLW i (Finset.mem_insert_of_mem hi))
        _ _ hs₁ (ne_of_sqIso hs hne hiso₁) (le_inf hLP le_sup_left) inf_le_right
      exact ⟨i, Finset.mem_insert_of_mem hi, N₁, P₁, h1, h2, h3, h4,
        sqIso_trans (inf_le_inf_right _ hs.le) hiso₁ h5⟩
    · have hint : N ⊓ (B ⊔ P) ≤ P := by
        rcases hs.simple (N ⊓ (B ⊔ P)) (le_inf hs.le le_sup_right) inf_le_left
          (hs.invN.inf (hBinv.sup hs.invP)) with h | h
        · exact h.le
        · exact absurd (h ▸ inf_le_right) hNB
      obtain ⟨hs₂, hiso₂⟩ := sq_sup hs hBinv hint
      have hle : N ⊔ B ≤ W a ⊔ (P ⊔ B) := by
        refine sup_le (hN.trans (sup_le ?_ ?_)) le_sup_of_le_right_right
        · exact (le_sup_left.trans le_sup_right).trans le_sup_right
        · refine iSup₂_le fun i hi => ?_
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact le_sup_left
          · exact le_sup_of_le_right (le_sup_of_le_right
              (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)))
      obtain ⟨hs₃, hiso₃⟩ := sq_inf hs₂ (hW a) hle
      refine ⟨a, Finset.mem_insert_self _ _, _, _, le_inf (le_sup_left.trans le_sup_right)
        (hLW a (Finset.mem_insert_self _ _)), inf_le_right, hs₃,
        ne_of_sqIso hs₂ (ne_of_sqIso hs hne hiso₂) hiso₃, ?_⟩
      exact sqIso_trans (sup_le_sup_right hs.le _) hiso₂ hiso₃
  where
    le_sup_of_le_right_right {B P : Submodule F V} {W : Submodule F V} :
        B ≤ W ⊔ (P ⊔ B) := le_sup_of_le_right le_sup_right

/-- An invariant subspace strictly between two invariant subspaces of minimal dimension gives a
simple subquotient: if `L < M` are invariant (finite-dimensional), there is an invariant `Z` with
`L < Z ≤ M` and `Z/L` simple. -/
theorem exists_sq_above [FiniteDimensional F V] {L M : Submodule F V} (hL : Inv A L)
    (hM : Inv A M) (hLM : L < M) : ∃ Z, L < Z ∧ Z ≤ M ∧ SQ A Z L := by
  classical
  have hex : ∃ d, ∃ Z : Submodule F V, L < Z ∧ Z ≤ M ∧ Inv A Z ∧ Module.finrank F Z = d :=
    ⟨_, M, hLM, le_rfl, hM, rfl⟩
  let d := Nat.find hex
  obtain ⟨Z, hLZ, hZM, hZ, hd⟩ := Nat.find_spec hex
  refine ⟨Z, hLZ, hZM, ⟨hLZ.le, hZ, hL, fun X hLX hXZ hX => ?_⟩⟩
  by_contra hne
  push Not at hne
  have hlt : X < Z := lt_of_le_of_ne hXZ hne.2
  have hLX' : L < X := lt_of_le_of_ne hLX (Ne.symm hne.1)
  have h1 := Nat.find_min' hex ⟨X, hLX', hXZ.trans hZM, hX, rfl⟩
  have h2 := Submodule.finrank_lt_finrank_of_lt hlt
  omega

end Generic

section Restrict

variable {F K G V : Type*} [Field F] [Field K] [Algebra F K] [AddCommGroup V] [Module K V]
  [Module F V] [IsScalarTower F K V] (A : G → V →ₗ[K] V)

/-- The `F`-linear maps underlying a family of `K`-linear maps. -/
def resA : G → V →ₗ[F] V := fun g => (A g).restrictScalars F

@[simp] theorem resA_apply (g : G) (x : V) : resA (F := F) A g x = A g x := rfl

variable {A}

theorem inv_res {X : Submodule K V} (hX : Inv A X) : Inv (resA (F := F) A) (X.restrictScalars F) :=
  fun g x hx => hX g x hx

/-- Multiplication by `λ`, as an `F`-linear map. -/
def smulF (c : K) : V →ₗ[F] V := (LinearMap.lsmul K V c).restrictScalars F

@[simp] theorem smulF_apply (c : K) (x : V) : smulF (F := F) c x = c • x := rfl

theorem inv_smulF {Y : Submodule F V} (hY : Inv (resA (F := F) A) Y) (c : K) :
    Inv (resA (F := F) A) (Y.map (smulF c)) := by
  rintro g _ ⟨y, hy, rfl⟩
  exact ⟨_, hY g y hy, by simp only [smulF_apply, resA_apply, map_smul]⟩

/-- The `K`-span of an `F`-subspace is the sum of its multiples. -/
theorem span_le_iSup [Fintype K] (Y : Submodule F V) :
    (Submodule.span K (Y : Set V)).restrictScalars F ≤ ⨆ c ∈ (Finset.univ : Finset K),
      Y.map (smulF c) := by
  intro x hx
  simp only [Submodule.restrictScalars_mem] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    exact Submodule.mem_iSup_of_mem (1 : K) (Submodule.mem_iSup_of_mem (Finset.mem_univ _)
      ⟨y, hy, by simp⟩)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul c x hxs hx =>
    clear hxs
    induction hx using Submodule.iSup_induction' with
    | mem i x hx =>
      induction hx using Submodule.iSup_induction' with
      | mem _ x hx =>
        obtain ⟨y, hy, rfl⟩ := hx
        exact Submodule.mem_iSup_of_mem (c * i) (Submodule.mem_iSup_of_mem (Finset.mem_univ _)
          ⟨y, hy, by simp [mul_smul]⟩)
      | zero => simp
      | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy

/-- The `K`-span of an invariant `F`-subspace is invariant. -/
theorem inv_span {Y : Submodule F V} (hY : Inv (resA (F := F) A) Y) :
    Inv A (Submodule.span K (Y : Set V)) := by
  intro g x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (hY g y hy)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- **The isotypic step.** Inside a `K`-simple subquotient `N'/P'`, a nonzero `F`-simple
subquotient `N/P` (with `P' ≤ P`, `N ≤ N'`) is isomorphic to `Y₀/P'` for an `F`-simple
`Y₀/P'` with `P' < Y₀ ≤ N'`. -/
theorem sq_isotypic [Fintype K] [FiniteDimensional F V] {N' P' : Submodule K V}
    (hs' : SQ A N' P') {N P : Submodule F V} (hs : SQ (resA (F := F) A) N P) (hne : N ≠ P)
    (hP : P'.restrictScalars F ≤ P) (hN : N ≤ N'.restrictScalars F) :
    ∃ Y : Submodule F V, P'.restrictScalars F < Y ∧ Y ≤ N'.restrictScalars F ∧
      SQ (resA (F := F) A) Y (P'.restrictScalars F) ∧
      SQIso (resA (F := F) A) N P (resA (F := F) A) Y (P'.restrictScalars F) := by
  classical
  set L := P'.restrictScalars F
  have hLinv : Inv (resA (F := F) A) L := inv_res hs'.invP
  have hLN : L < N'.restrictScalars F := by
    refine lt_of_le_of_ne (Submodule.restrictScalars_mono F hs'.le) fun he => hne ?_
    exact le_antisymm (hN.trans (he ▸ hP)) hs.le
  obtain ⟨Y, hLY, hYN, hsY⟩ := exists_sq_above hLinv (inv_res hs'.invN) hLN
  refine ⟨Y, hLY, hYN, hsY, ?_⟩
  -- the `K`-span of `Y` is `N'`
  have hspan : Submodule.span K (Y : Set V) = N' := by
    have hle : Submodule.span K (Y : Set V) ≤ N' := Submodule.span_le.2 hYN
    have hP'le : P' ≤ Submodule.span K (Y : Set V) := fun x hx =>
      Submodule.subset_span (hLY.le hx)
    rcases hs'.simple _ hP'le hle (inv_span hsY.invN) with h | h
    · exfalso
      obtain ⟨y, hy, hyL⟩ := IsConcreteLE.exists_of_lt hLY
      exact hyL (show y ∈ P' from h ▸ Submodule.subset_span hy)
    · exact h
  -- the multiples `λ Y ⊔ L`
  let W : K → Submodule F V := fun c => Y.map (smulF c) ⊔ L
  have hW : ∀ c, Inv (resA (F := F) A) (W c) := fun c => (inv_smulF hsY.invN c).sup hLinv
  have hNle : N ≤ L ⊔ ⨆ c ∈ (Finset.univ : Finset K), W c := by
    refine hN.trans ?_
    rw [← hspan]
    refine (span_le_iSup Y).trans (le_sup_of_le_right (iSup₂_mono fun c _ => le_sup_left))
  obtain ⟨c, -, N₁, P₁, hLP₁, hN₁W, hs₁, hne₁, hiso₁⟩ :=
    sq_of_iSup W hW hLinv Finset.univ (fun c _ => le_sup_right) _ _ hs hne hP hNle
  have hc : c ≠ 0 := by
    rintro rfl
    have hW0 : W 0 = L := by
      refine le_antisymm (sup_le ?_ le_rfl) le_sup_right
      rintro _ ⟨y, -, rfl⟩
      simp
    exact hne₁ (le_antisymm (hN₁W.trans (hW0.trans_le hLP₁)) hs₁.le)
  -- `W c = λ Y`, and multiplication by `λ` is an isomorphism `Y/L ≅ W c/L`
  have hLc : L ≤ Y.map (smulF c) := by
    intro x hx
    refine ⟨c⁻¹ • x, hLY.le (show c⁻¹ • x ∈ P' from P'.smul_mem _ hx), ?_⟩
    simp [smul_smul, mul_inv_cancel₀ hc]
  have hWc : W c = Y.map (smulF c) := sup_eq_left.2 hLc
  have hisoc : SQIso (resA (F := F) A) Y L (resA (F := F) A) (W c) L := by
    refine ⟨smulF c, fun x hx => le_sup_left (α := Submodule F V) ⟨x, hx, rfl⟩,
      fun x _ => ⟨fun h => ?_, fun h => ?_⟩, fun y hy => ?_, fun g x _ => ?_⟩
    · show x ∈ P'
      have : c⁻¹ • (c • x) ∈ P' := P'.smul_mem _ h
      simpa [smul_smul, inv_mul_cancel₀ hc] using this
    · exact P'.smul_mem c h
    · rw [hWc] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, by simp⟩
    · rw [smulF_apply, resA_apply, resA_apply, smulF_apply, map_smul, sub_self]
      exact L.zero_mem
  have hsc : SQ (resA (F := F) A) (W c) L :=
    hsY.of_sqIso hisoc le_sup_right (hW c) hLinv
  -- `N₁/P₁ = W c / L`
  have hP₁ : P₁ = L := by
    rcases hsc.simple P₁ hLP₁ (hs₁.le.trans hN₁W) hs₁.invP with h | h
    · exact h
    · exact absurd (le_antisymm (hN₁W.trans h.ge) hs₁.le) hne₁
  subst hP₁
  have hN₁ : N₁ = W c := by
    rcases hsc.simple N₁ hs₁.le hN₁W hs₁.invN with h | h
    · exact absurd h hne₁
    · exact h
  subst hN₁
  exact sqIso_trans hs₁.le hiso₁ (sqIso_symm hsY hsc hisoc)

/-- **Restriction of scalars of simple subquotients** (`cubic:field-descent`). For `K ⊇ F` finite
and `K`-linear `A g` on a finite-dimensional `K`-space, a nonzero `F`-simple subquotient `N/P`
is isomorphic to an `F`-simple subquotient `Y/P'` with `P' < Y ≤ N'` for a nonzero `K`-simple
subquotient `N'/P'`. -/
theorem sq_restrict [Fintype K] [FiniteDimensional K V] [FiniteDimensional F V]
    {N P : Submodule F V} (hs : SQ (resA (F := F) A) N P) (hne : N ≠ P) :
    ∃ (N' P' : Submodule K V) (Y : Submodule F V), SQ A N' P' ∧ N' ≠ P' ∧
      P'.restrictScalars F < Y ∧ Y ≤ N'.restrictScalars F ∧
      SQ (resA (F := F) A) Y (P'.restrictScalars F) ∧
      SQIso (resA (F := F) A) N P (resA (F := F) A) Y (P'.restrictScalars F) := by
  classical
  -- induction on the dimension of an interval `[P', N']` of invariant `K`-subspaces
  suffices H : ∀ m : ℕ, ∀ N' P' : Submodule K V, Inv A N' → Inv A P' → P' ≤ N' →
      Module.finrank K N' - Module.finrank K P' ≤ m →
      ∀ N P : Submodule F V, SQ (resA (F := F) A) N P → N ≠ P → P'.restrictScalars F ≤ P →
        N ≤ N'.restrictScalars F →
      ∃ (N' P' : Submodule K V) (Y : Submodule F V), SQ A N' P' ∧ N' ≠ P' ∧
        P'.restrictScalars F < Y ∧ Y ≤ N'.restrictScalars F ∧
        SQ (resA (F := F) A) Y (P'.restrictScalars F) ∧
        SQIso (resA (F := F) A) N P (resA (F := F) A) Y (P'.restrictScalars F) from
    H _ ⊤ ⊥ (fun _ _ _ => trivial) (fun g x hx => by simp [(Submodule.mem_bot K).1 hx])
      bot_le le_rfl N P hs hne (by simp [Submodule.restrictScalars_bot]) (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro N' P' hN' hP' hle hm N P hs hne hP hN
  by_cases hsimp : ∀ X : Submodule K V, P' ≤ X → X ≤ N' → Inv A X → X = P' ∨ X = N'
  · have hs' : SQ A N' P' := ⟨hle, hN', hP', hsimp⟩
    have hne' : N' ≠ P' := by
      intro he
      subst he
      exact hne (le_antisymm (hN.trans hP) hs.le)
    obtain ⟨Y, h1, h2, h3, h4⟩ := sq_isotypic hs' hs hne hP hN
    exact ⟨N', P', Y, hs', hne', h1, h2, h3, h4⟩
  · push Not at hsimp
    obtain ⟨B, hPB, hBN, hB, hBP, hBN'⟩ := hsimp
    have hPB' : P' < B := lt_of_le_of_ne hPB (Ne.symm hBP)
    have hBN'' : B < N' := lt_of_le_of_ne hBN hBN'
    have h1 := Submodule.finrank_lt_finrank_of_lt hPB'
    have h2 := Submodule.finrank_lt_finrank_of_lt hBN''
    have hBinv : Inv (resA (F := F) A) (B.restrictScalars F) := inv_res hB
    by_cases hNB : N ≤ B.restrictScalars F ⊔ P
    · obtain ⟨hs₁, hiso₁⟩ := sq_inf hs hBinv hNB
      obtain ⟨N₂, P₂, Y, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih (Module.finrank K B - Module.finrank K P')
        (by omega) B P' hB hP' hPB le_rfl _ _ hs₁ (ne_of_sqIso hs hne hiso₁)
        (le_inf hP (Submodule.restrictScalars_mono F hPB)) inf_le_right
      exact ⟨N₂, P₂, Y, h₁, h₂, h₃, h₄, h₅, sqIso_trans (inf_le_inf_right _ hs.le) hiso₁ h₆⟩
    · have hint : N ⊓ (B.restrictScalars F ⊔ P) ≤ P := by
        rcases hs.simple (N ⊓ (B.restrictScalars F ⊔ P)) (le_inf hs.le le_sup_right) inf_le_left
          (hs.invN.inf (hBinv.sup hs.invP)) with h | h
        · exact h.le
        · exact absurd (h ▸ inf_le_right) hNB
      obtain ⟨hs₂, hiso₂⟩ := sq_sup hs hBinv hint
      obtain ⟨N₂, P₂, Y, h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih (Module.finrank K N' - Module.finrank K B)
        (by omega) N' B hN' hB hBN le_rfl _ _ hs₂ (ne_of_sqIso hs hne hiso₂) le_sup_right
        (sup_le hN (Submodule.restrictScalars_mono F hBN))
      exact ⟨N₂, P₂, Y, h₁, h₂, h₃, h₄, h₅, sqIso_trans (sup_le_sup_right hs.le _) hiso₂ h₆⟩

end Restrict

section Socle

variable {F G V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {A : G → V →ₗ[F] V}

/-- **The socle argument** (`cubic:socle-witness`). Let `J` be invariant and `Deg` a property of
simple subquotients that is invariant under isomorphism. Suppose every nonzero simple
subquotient below `J` has `Deg`, no simple submodule `Z/J` of `V/J` has `Deg`, and an invariant
`Q` contains a simple subquotient isomorphic to `N₀/P₀` (which does not have `Deg`), every other
nonzero simple subquotient of `Q` having `Deg` or being isomorphic to `N₀/P₀`. Then a linear map
`φ` induces a nonzero equivariant map `N₀/P₀ → V/J`. -/
theorem socle_argument (Deg : Submodule F V → Submodule F V → Prop)
    (hDeg : ∀ N P N' P', SQ A N P → SQ A N' P' → SQIso A N P A N' P' → Deg N' P' → Deg N P)
    {J : Submodule F V} (hJ : Inv A J) (hJdeg : ∀ N P, N ≤ J → SQ A N P → N ≠ P → Deg N P)
    (hsoc : ∀ Z, SQ A Z J → Z ≠ J → ¬Deg Z J)
    {N₀ P₀ : Submodule F V} (hs₀ : SQ A N₀ P₀) (hne₀ : N₀ ≠ P₀) (hnd : ¬Deg N₀ P₀)
    {Q : Submodule F V} (hQ : Inv A Q)
    (hocc : ∃ N P, N ≤ Q ∧ SQ A N P ∧ N ≠ P ∧ SQIso A N P A N₀ P₀)
    (hone : ∀ N P, N ≤ Q → SQ A N P → N ≠ P → Deg N P ∨ SQIso A N P A N₀ P₀) :
    ∃ φ : V →ₗ[F] V, (∀ x ∈ P₀, φ x ∈ J) ∧ (∀ g, ∀ x ∈ N₀, φ (A g x) - A g (φ x) ∈ J) ∧
      ∃ x ∈ N₀, φ x ∉ J := by
  -- `Q ⊄ J`
  have hQJ : J < Q ⊔ J := by
    refine lt_of_le_of_ne le_sup_right fun he => ?_
    obtain ⟨N, P, hNQ, hs, hne, hiso⟩ := hocc
    have hNJ : N ≤ J := hNQ.trans (he ▸ le_sup_left)
    exact hnd (hDeg _ _ _ _ hs₀ hs (sqIso_symm hs hs₀ hiso) (hJdeg N P hNJ hs hne))
  obtain ⟨Z, hJZ, hZ, hsZ⟩ := exists_sq_above hJ (hQ.sup hJ) hQJ
  have hZne : Z ≠ J := ne_of_gt hJZ
  have hZle : Z ≤ Q ⊔ J := hZ
  obtain ⟨hs₁, hiso₁⟩ := sq_inf hsZ hQ hZle
  have hne₁ : Z ⊓ Q ≠ J ⊓ Q := ne_of_sqIso hsZ hZne hiso₁
  rcases hone _ _ inf_le_right hs₁ hne₁ with hd | hiso
  · exact absurd (hDeg _ _ _ _ hsZ hs₁ hiso₁ hd) (hsoc Z hsZ hZne)
  · obtain ⟨f, hfN, hfP, -, hfe⟩ := sqIso_trans (inf_le_inf_right _ hsZ.le)
      (sqIso_symm hs₁ hs₀ hiso) (sqIso_symm hsZ hs₁ hiso₁)
    refine ⟨f, fun x hx => (hfP x (hs₀.le hx)).2 hx, hfe, ?_⟩
    obtain ⟨x, hx, hxP⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hs₀.le (Ne.symm hne₀))
    exact ⟨x, hx, fun h => hxP ((hfP x hx).1 h)⟩

end Socle

section Emb

variable {F G V V' W W' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']

/-- `φ : V → W` induces a nonzero equivariant map from the subquotient `N/P` to `W/J`: it maps
`P` into `J`, it is equivariant on `N` modulo `J`, and it maps some element of `N` outside `J`. -/
def Emb (A : G → V →ₗ[F] V) (B : G → W →ₗ[F] W) (N P : Submodule F V) (J : Submodule F W)
    (φ : V →ₗ[F] W) : Prop :=
  (∀ x ∈ P, φ x ∈ J) ∧ (∀ g, ∀ x ∈ N, φ (A g x) - B g (φ x) ∈ J) ∧ ∃ x ∈ N, φ x ∉ J

/-- An embedding of an isomorphic subquotient gives an embedding. -/
theorem emb_of_sqIso {A : G → V →ₗ[F] V} {A' : G → V' →ₗ[F] V'} {B : G → W →ₗ[F] W}
    {N P : Submodule F V} {N' P' : Submodule F V'} {J : Submodule F W} {φ : V' →ₗ[F] W}
    (hPN : P ≤ N) (h : SQIso A N P A' N' P') (hE : Emb A' B N' P' J φ) :
    ∃ φ' : V →ₗ[F] W, Emb A B N P J φ' := by
  obtain ⟨f, hfN, hfP, hfs, hfe⟩ := h
  obtain ⟨h1, h2, x', hx', hx'J⟩ := hE
  refine ⟨φ ∘ₗ f, fun x hx => h1 _ ((hfP x (hPN hx)).2 hx), fun g x hx => ?_, ?_⟩
  · have e : (φ ∘ₗ f) (A g x) - B g ((φ ∘ₗ f) x) =
        φ (f (A g x) - A' g (f x)) + (φ (A' g (f x)) - B g (φ (f x))) := by
      simp only [LinearMap.comp_apply, map_sub]; abel
    rw [e]
    exact J.add_mem (h1 _ (hfe g x hx)) (h2 g _ (hfN x hx))
  · obtain ⟨x, hx, hxe⟩ := hfs x' hx'
    refine ⟨x, hx, fun hxJ => hx'J ?_⟩
    have e : φ x' = φ (f x) - φ (f x - x') := by rw [map_sub]; abel
    rw [e]
    exact J.sub_mem hxJ (h1 _ hxe)

/-- An embedding composed with an equivariant map reflecting the targets is an embedding. -/
theorem emb_post {A : G → V →ₗ[F] V} {B : G → W →ₗ[F] W} {B' : G → W' →ₗ[F] W'}
    {N P : Submodule F V} {J : Submodule F W} {J' : Submodule F W'} {φ : V →ₗ[F] W}
    (ψ : W →ₗ[F] W') (hψ : ∀ g w, ψ (B g w) = B' g (ψ w)) (hJ : ∀ w, ψ w ∈ J' ↔ w ∈ J)
    (hE : Emb A B N P J φ) : Emb A B' N P J' (ψ ∘ₗ φ) := by
  obtain ⟨h1, h2, x, hx, hxJ⟩ := hE
  refine ⟨fun x hx => (hJ _).2 (h1 x hx), fun g x hx => ?_, x, hx, fun h => hxJ ((hJ _).1 h)⟩
  have := (hJ _).2 (h2 g x hx)
  simpa [map_sub, hψ] using this

end Emb

end GroupIso.W8Cubic
