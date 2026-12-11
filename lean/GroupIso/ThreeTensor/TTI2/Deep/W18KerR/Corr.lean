import GroupIso.Classical.Basic

/-!
# Simple subquotients through correspondences

Linear algebra for the composition-factor part of `struct:flag-translations` (proof of `struct:flag-translations`): "Each `τ(R_k)/τ(R_{k+1})` is a quotient of `R_k/R_{k+1}` ... Since `R_1 = R` and the
filtration terminates at `1`, the composition factors of `E` occur in the displayed Hom spaces".
Composition factors are simple subquotients (`Classical.IsSimpleSubquot`) and their isomorphisms
are `Classical.SubquotIso` (induced by a linear map of the whole spaces).

* `subquotIso_trans`: isomorphisms of subquotients compose.
* `isSimpleSubquot_of_subquotIso`: an invariant subquotient isomorphic to a simple one is simple.
* `simple_of_corr`: a simple subquotient `N/P` of `W` with `E' ≤ P < N ≤ E` is isomorphic to a
  simple subquotient of `M`, for an invariant subspace `Γ ≤ M × W` (a correspondence) whose
  projection to `W` contains `E` and whose kernel `{y | (0, y) ∈ Γ}` lies in `E'`. This covers
  both "a quotient of" (the graph of a surjection read backwards) and "a subquotient of".
* `exists_layer`: a simple subquotient of `W` contained in the top of a finite invariant filtration
  `E 0 ≥ E 1 ≥ ⋯ ≥ E m = 0` is isomorphic to a simple subquotient of one layer `E i / E (i+1)`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18KerR

open GroupIso.Classical

section Generic

variable {k G : Type*} [Field k] [Group G]
  {W : Type*} [AddCommGroup W] [Module k W] {M : Type*} [AddCommGroup M] [Module k M]
  {X : Type*} [AddCommGroup X] [Module k X]

/-- **Isomorphisms of subquotients compose.** -/
theorem subquotIso_trans {ρ : Representation k G W} {ρ' : Representation k G M}
    {ρ'' : Representation k G X} {N P : Submodule k W} {N' P' : Submodule k M}
    {N'' P'' : Submodule k X} (hinv : ∀ g, ∀ x ∈ N, ρ g x ∈ N)
    (hinv' : ∀ g, ∀ y ∈ N', ρ' g y ∈ N') (h₁ : SubquotIso ρ N P ρ' N' P')
    (h₂ : SubquotIso ρ' N' P' ρ'' N'' P'') : SubquotIso ρ N P ρ'' N'' P'' := by
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := h₁
  obtain ⟨f', hf'1, hf'2, hf'3, hf'4⟩ := h₂
  refine ⟨f'.comp f, fun x hx => hf'1 _ (hf1 x hx), fun x hx => ?_, fun z hz => ?_,
    fun g x hx => ?_⟩
  · rw [LinearMap.comp_apply, hf'2 _ (hf1 x hx), hf2 x hx]
  · obtain ⟨y, hy, hyz⟩ := hf'3 z hz
    obtain ⟨x, hx, hxy⟩ := hf3 y hy
    refine ⟨x, hx, ?_⟩
    have hd : f x - y ∈ N' := N'.sub_mem (hf1 x hx) hy
    have : f' (f x - y) ∈ P'' := (hf'2 _ hd).2 hxy
    rw [map_sub] at this
    have e : (f'.comp f) x - z = (f' (f x) - f' y) + (f' y - z) := by
      rw [LinearMap.comp_apply]; abel
    rw [e]
    exact P''.add_mem this hyz
  · have hd : f (ρ g x) - ρ' g (f x) ∈ N' :=
      N'.sub_mem (hf1 _ (hinv g x hx)) (hinv' g _ (hf1 x hx))
    have h1 : f' (f (ρ g x) - ρ' g (f x)) ∈ P'' := (hf'2 _ hd).2 (hf4 g x hx)
    have h2 := hf'4 g (f x) (hf1 x hx)
    rw [map_sub] at h1
    have e : (f'.comp f) (ρ g x) - ρ'' g ((f'.comp f) x) =
        (f' (f (ρ g x)) - f' (ρ' g (f x))) + (f' (ρ' g (f x)) - ρ'' g (f' (f x))) := by
      simp only [LinearMap.comp_apply]; abel
    rw [e]
    exact P''.add_mem h1 h2

/-- **An invariant subquotient isomorphic to a simple subquotient is simple.** -/
theorem isSimpleSubquot_of_subquotIso {ρ : Representation k G W} {ρ' : Representation k G M}
    {N P : Submodule k W} {N' P' : Submodule k M} (hs : IsSimpleSubquot ρ N P)
    (hN' : ∀ g, ∀ y ∈ N', ρ' g y ∈ N') (hP' : ∀ g, ∀ y ∈ P', ρ' g y ∈ P') (hle : P' ≤ N')
    (hi : SubquotIso ρ N P ρ' N' P') : IsSimpleSubquot ρ' N' P' := by
  obtain ⟨f, hf1, hf2, hf3, hf4⟩ := hi
  refine ⟨lt_of_le_of_ne hle fun heq => ?_, hN', hP', fun Xs hPX hXN hXinv => ?_⟩
  · obtain ⟨x, hxN, hxP⟩ := IsConcreteLE.exists_of_lt hs.le
    exact hxP ((hf2 x hxN).1 (heq ▸ hf1 x hxN))
  let Y : Submodule k W := N ⊓ Xs.comap f
  have hYinv : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y := by
    rintro g x ⟨hxN, hxX⟩
    refine ⟨hs.invN g x hxN, ?_⟩
    have e : f (ρ g x) = (f (ρ g x) - ρ' g (f x)) + ρ' g (f x) := by abel
    change f (ρ g x) ∈ Xs
    rw [e]
    exact Xs.add_mem (hPX (hf4 g x hxN)) (hXinv g _ hxX)
  have hPY : P ≤ Y := fun x hx =>
    ⟨hs.le.le hx, hPX ((hf2 x (hs.le.le hx)).2 hx)⟩
  rcases hs.simple Y hPY inf_le_left hYinv with hY | hY
  · left
    refine le_antisymm (fun y hy => ?_) hPX
    obtain ⟨x, hx, hxy⟩ := hf3 y (hXN hy)
    have hfx : f x ∈ Xs := by
      have e : f x = (f x - y) + y := by abel
      rw [e]; exact Xs.add_mem (hPX hxy) hy
    have hxP : x ∈ P := hY ▸ (⟨hx, hfx⟩ : x ∈ Y)
    have e : y = f x - (f x - y) := by abel
    rw [e]
    exact P'.sub_mem ((hf2 x hx).2 hxP) hxy
  · right
    refine le_antisymm hXN (fun y hy => ?_)
    obtain ⟨x, hx, hxy⟩ := hf3 y hy
    have hxY : x ∈ Y := hY ▸ hx
    have e : y = f x - (f x - y) := by abel
    rw [e]
    exact Xs.sub_mem hxY.2 (hPX hxy)

/-- The image in `M` of the part of a correspondence `Γ ≤ M × W` lying over `Y ≤ W`. -/
def corrImg (Γ : Submodule k (M × W)) (Y : Submodule k W) : Submodule k M :=
  (Γ ⊓ Y.comap (LinearMap.snd k M W)).map (LinearMap.fst k M W)

theorem mem_corrImg {Γ : Submodule k (M × W)} {Y : Submodule k W} {m : M} :
    m ∈ corrImg Γ Y ↔ ∃ y ∈ Y, (m, y) ∈ Γ := by
  constructor
  · rintro ⟨⟨m', y⟩, ⟨hΓ, hy⟩, rfl⟩
    exact ⟨y, hy, hΓ⟩
  · rintro ⟨y, hy, hΓ⟩
    exact ⟨(m, y), ⟨hΓ, hy⟩, rfl⟩

theorem corrImg_mono {Γ : Submodule k (M × W)} {Y Y' : Submodule k W} (h : Y ≤ Y') :
    corrImg Γ Y ≤ corrImg Γ Y' := fun _ hm => by
  obtain ⟨y, hy, hΓ⟩ := mem_corrImg.1 hm
  exact mem_corrImg.2 ⟨y, h hy, hΓ⟩

/-- A linear section of a correspondence over a subspace `E` contained in its projection. -/
theorem exists_section (Γ : Submodule k (M × W)) {E : Submodule k W}
    (hsurj : ∀ y ∈ E, ∃ m, (m, y) ∈ Γ) : ∃ s : W →ₗ[k] M, ∀ y ∈ E, (s y, y) ∈ Γ := by
  let Γ' : Submodule k (M × W) := Γ ⊓ E.comap (LinearMap.snd k M W)
  let π : Γ' →ₗ[k] E :=
    ((LinearMap.snd k M W).comp Γ'.subtype).codRestrict E (fun v => v.2.2)
  have hπ : LinearMap.range π = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨y, hy⟩
    obtain ⟨m, hm⟩ := hsurj y hy
    exact ⟨⟨(m, y), hm, hy⟩, rfl⟩
  obtain ⟨g, hg⟩ := π.exists_rightInverse_of_surjective hπ
  obtain ⟨s, hs⟩ := LinearMap.exists_extend ((LinearMap.fst k M W).comp (Γ'.subtype.comp g))
  refine ⟨s, fun y hy => ?_⟩
  have h1 : s y = (g ⟨y, hy⟩ : M × W).1 := by
    have := LinearMap.congr_fun hs ⟨y, hy⟩
    simpa using this
  have h2 : (g ⟨y, hy⟩ : M × W).2 = y := by
    have := congrArg Subtype.val (LinearMap.congr_fun hg ⟨y, hy⟩)
    exact this
  have h3 : (g ⟨y, hy⟩ : M × W) ∈ Γ := (g ⟨y, hy⟩).2.1
  have e : (s y, y) = (g ⟨y, hy⟩ : M × W) := Prod.ext h1 h2.symm
  rw [e]; exact h3

/-- **A simple subquotient through a correspondence.** Let `Γ ≤ M × W` be invariant, let its
projection to `W` contain `E`, and let its kernel `{y | (0, y) ∈ Γ}` lie in `E'`. Then every
simple subquotient `N/P` of `W` with `E' ≤ P < N ≤ E` is isomorphic to the simple subquotient of
`M` cut out by `Γ` over `N` and `P`. -/
theorem simple_of_corr {ρ : Representation k G W} {ρ' : Representation k G M}
    (Γ : Submodule k (M × W)) (hΓ : ∀ g, ∀ v ∈ Γ, (ρ' g v.1, ρ g v.2) ∈ Γ)
    {E E' : Submodule k W} (hsurj : ∀ y ∈ E, ∃ m, (m, y) ∈ Γ)
    (hker : ∀ y, ((0 : M), y) ∈ Γ → y ∈ E') {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P)
    (hN : N ≤ E) (hP : E' ≤ P) :
    IsSimpleSubquot ρ' (corrImg Γ N) (corrImg Γ P) ∧
      SubquotIso ρ N P ρ' (corrImg Γ N) (corrImg Γ P) := by
  obtain ⟨s, hsΓ⟩ := exists_section Γ hsurj
  have hdiff : ∀ m m' y, (m, y) ∈ Γ → (m', y) ∈ Γ → ((m - m' : M), (0 : W)) ∈ Γ :=
    fun m m' y h h' => by simpa using Γ.sub_mem h h'
  have hiso : SubquotIso ρ N P ρ' (corrImg Γ N) (corrImg Γ P) := by
    refine ⟨s, fun y hy => mem_corrImg.2 ⟨y, hy, hsΓ y (hN hy)⟩, fun y hy => ⟨fun h => ?_,
      fun h => mem_corrImg.2 ⟨y, h, hsΓ y (hN hy)⟩⟩, fun m hm => ?_, fun g y hy => ?_⟩
    · obtain ⟨y', hy', hΓ'⟩ := mem_corrImg.1 h
      have h0 : ((0 : M), y - y') ∈ Γ := by
        simpa using Γ.sub_mem (hsΓ y (hN hy)) hΓ'
      have e : y = (y - y') + y' := by abel
      rw [e]
      exact P.add_mem (hP (hker _ h0)) hy'
    · obtain ⟨y, hy, hΓ'⟩ := mem_corrImg.1 hm
      exact ⟨y, hy, mem_corrImg.2 ⟨0, P.zero_mem, hdiff _ _ _ (hsΓ y (hN hy)) hΓ'⟩⟩
    · have h1 := hsΓ (ρ g y) (hN (hs.invN g y hy))
      have h2 : (ρ' g (s y), ρ g y) ∈ Γ := hΓ g _ (hsΓ y (hN hy))
      exact mem_corrImg.2 ⟨0, P.zero_mem, hdiff _ _ _ h1 h2⟩
  have hinv : ∀ Y : Submodule k W, (∀ g, ∀ y ∈ Y, ρ g y ∈ Y) →
      ∀ g, ∀ m ∈ corrImg Γ Y, ρ' g m ∈ corrImg Γ Y := fun Y hY g m hm => by
    obtain ⟨y, hy, hΓ'⟩ := mem_corrImg.1 hm
    exact mem_corrImg.2 ⟨ρ g y, hY g y hy, hΓ g _ hΓ'⟩
  exact ⟨isSimpleSubquot_of_subquotIso hs (hinv N hs.invN) (hinv P hs.invP)
    (corrImg_mono hs.le.le) hiso, hiso⟩

/-- **A simple subquotient inside a finite filtration lies in one layer.** For an antitone
sequence `E` of invariant subspaces with `E m = 0`, every simple subquotient `N/P` with
`N ≤ E 0` is isomorphic to a simple subquotient `N'/P'` with `E (i+1) ≤ P' < N' ≤ E i`. -/
theorem exists_layer {ρ : Representation k G W} (E : ℕ → Submodule k W)
    (hEinv : ∀ i g, ∀ x ∈ E i, ρ g x ∈ E i) (hanti : ∀ i, E (i + 1) ≤ E i) {m : ℕ}
    (hm : E m = ⊥) {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hN : N ≤ E 0) :
    ∃ i, ∃ N' P' : Submodule k W, IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N P ρ N' P' ∧
      E (i + 1) ≤ P' ∧ N' ≤ E i := by
  let S : ℕ → Submodule k W := fun i => (N ⊓ E i) ⊔ P
  have hSinv : ∀ i g, ∀ x ∈ S i, ρ g x ∈ S i := by
    intro i g x hx
    obtain ⟨u, hu, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup ⟨hs.invN g u hu.1, hEinv i g u hu.2⟩ (hs.invP g q hq)
  have hS : ∀ i, S i = P ∨ S i = N := fun i =>
    hs.simple (S i) le_sup_right (sup_le inf_le_left hs.le.le) (hSinv i)
  have hS0 : S 0 = N := by
    change (N ⊓ E 0) ⊔ P = N
    rw [inf_eq_left.2 hN]; exact sup_eq_left.2 hs.le.le
  have hSm : S m = P := by
    change (N ⊓ E m) ⊔ P = P
    rw [hm]; simp
  have hNP : N ≠ P := ne_of_gt hs.le
  have hex : ∃ i, S (i + 1) ≠ N := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact absurd (hS0.symm.trans (h0 ▸ hSm)) hNP
    · exact ⟨m - 1, by rw [Nat.sub_add_cancel hpos, hSm]; exact hNP.symm⟩
  classical
  let i := Nat.find hex
  have hi1 : S (i + 1) = P := (hS (i + 1)).resolve_right (Nat.find_spec hex)
  have hi : S i = N := by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · rw [h0]; exact hS0
    · have := Nat.find_min hex (show i - 1 < i by omega)
      rw [Nat.sub_add_cancel hpos] at this
      exact not_not.1 this
  -- the correspondence `{(u + e, u + q) : u ∈ N ⊓ E i, e ∈ E (i+1), q ∈ P}`
  let Γ : Submodule k (W × W) :=
    (N ⊓ E i).map (LinearMap.prod LinearMap.id LinearMap.id) ⊔ (E (i + 1)).prod P
  have hmemΓ : ∀ v : W × W, v ∈ Γ ↔
      ∃ u ∈ N ⊓ E i, ∃ e ∈ E (i + 1), ∃ q ∈ P, v = (u + e, u + q) := by
    intro v
    constructor
    · intro hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
      obtain ⟨u, hu, rfl⟩ := ha
      exact ⟨u, hu, b.1, hb.1, b.2, hb.2, rfl⟩
    · rintro ⟨u, hu, e, he, q, hq, rfl⟩
      exact Submodule.mem_sup.2 ⟨(u, u), ⟨u, hu, rfl⟩, (e, q), ⟨he, hq⟩, rfl⟩
  have hΓ : ∀ g, ∀ v ∈ Γ, (ρ g v.1, ρ g v.2) ∈ Γ := by
    intro g v hv
    obtain ⟨u, hu, e, he, q, hq, rfl⟩ := (hmemΓ v).1 hv
    refine (hmemΓ _).2 ⟨ρ g u, ⟨hs.invN g u hu.1, hEinv i g u hu.2⟩, ρ g e,
      hEinv (i + 1) g e he, ρ g q, hs.invP g q hq, ?_⟩
    simp [map_add]
  have hsurj : ∀ y ∈ N, ∃ w, (w, y) ∈ Γ := by
    intro y hy
    rw [← hi] at hy
    obtain ⟨u, hu, q, hq, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨u, (hmemΓ _).2 ⟨u, hu, 0, (E (i + 1)).zero_mem, q, hq, by simp⟩⟩
  have hker : ∀ y, ((0 : W), y) ∈ Γ → y ∈ P := by
    intro y hy
    obtain ⟨u, hu, e, he, q, hq, h⟩ := (hmemΓ _).1 hy
    have h1 : u = -e := by
      have := congrArg Prod.fst h
      simp only at this
      rw [eq_neg_iff_add_eq_zero]; exact this.symm
    have huP : u ∈ P := by
      rw [← hi1]
      refine Submodule.mem_sup_left ⟨hu.1, ?_⟩
      rw [h1]; exact (E (i + 1)).neg_mem he
    have h2 : y = u + q := congrArg Prod.snd h
    rw [h2]; exact P.add_mem huP hq
  obtain ⟨hs', hiso⟩ := simple_of_corr (ρ' := ρ) Γ hΓ hsurj hker hs le_rfl le_rfl
  refine ⟨i, corrImg Γ N, corrImg Γ P, hs', hiso, fun e he => ?_, fun w hw => ?_⟩
  · exact mem_corrImg.2 ⟨0, P.zero_mem,
      (hmemΓ _).2 ⟨0, (N ⊓ E i).zero_mem, e, he, 0, P.zero_mem, by simp⟩⟩
  · obtain ⟨y, -, hΓ'⟩ := mem_corrImg.1 hw
    obtain ⟨u, hu, e, he, q, -, h⟩ := (hmemΓ _).1 hΓ'
    have := congrArg Prod.fst h
    simp only at this
    rw [this]
    exact (E i).add_mem hu.2 (hanti i he)

end Generic

end GroupIso.W18KerR
