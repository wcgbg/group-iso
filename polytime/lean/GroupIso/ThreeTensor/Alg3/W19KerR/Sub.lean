import GroupIso.ThreeTensor.Alg3.W19KerR.Dual
import GroupIso.ThreeTensor.Alg3.W9Cubic.TwoOne

/-!
# Simple subquotients under restriction, transport and change of group

Generic helpers for "The restriction of `c` to `R`" in the proof of
`tensor:affine-normalization` (`tensor:restriction-c-r`), in the language of `W7Cubic.SQ` (families
`A : G → V →ₗ[F] V`).

* `sq_refine`: a simple subquotient for a subfamily `B` of `A` (the restriction to a subgroup)
  of an `A`-invariant `E` is isomorphic to a `B`-simple subquotient of an `A`-simple subquotient of
  `E` (the refinement step of the Jordan–Hölder theorem, `tensor:restriction-c-r`: "The same is true of
  every composition factor of `E`").
* `sub_transport`: an isomorphism of subquotients carries a simple subquotient lying inside it
  (for a subfamily) to one lying inside the target.
* `sq_of_rel`, `sqIso_of_rel`: simple subquotients and their isomorphisms depend only on the set of
  transformations.
* `Deg2M`: occurrence in degree at most two for three matrix representations (a trivial action,
  a constituent of one of them or of its contragredient, or of a tensor product of two such);
  `deg2M_of_rel`: transfer along related groups; `occursDeg2Fp_of_deg2M`: for the cover of an
  explicit central product, this is `Cited.OccursDeg2Fp`.
-/

namespace GroupIso.W19KerR

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W9Cubic Matrix
open scoped TensorProduct

section Generic

variable {F G G' V V' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V']

/-- **Refinement of a simple subquotient for a subfamily** (Jordan–Hölder; `tensor:restriction-c-r`).
Let `B` be a subfamily of `A` (every `B g'` is some `A g`). For `A`-invariant `L ≤ E`, a nonzero
`B`-simple subquotient `X/Y` with `L ≤ Y` and `X ≤ E` is isomorphic to a nonzero `B`-simple
subquotient `X'/Y'` with `M' ≤ Y' ≤ X' ≤ M` for a nonzero `A`-simple subquotient `M/M'` with
`L ≤ M'` and `M ≤ E`. -/
theorem sq_refine [FiniteDimensional F V] {A : G → V →ₗ[F] V} {B : G' → V →ₗ[F] V}
    (hBA : ∀ g', ∃ g, B g' = A g) :
    ∀ L E : Submodule F V, Inv A L → Inv A E → ∀ X Y : Submodule F V, SQ B X Y → X ≠ Y →
      L ≤ Y → X ≤ E →
      ∃ M M' : Submodule F V, SQ A M M' ∧ M ≠ M' ∧ L ≤ M' ∧ M ≤ E ∧
        ∃ X' Y' : Submodule F V, M' ≤ Y' ∧ X' ≤ M ∧ SQ B X' Y' ∧ X' ≠ Y' ∧
          SQIso B X Y B X' Y' := by
  have hinv : ∀ {W : Submodule F V}, Inv A W → Inv B W := fun hW g' x hx => by
    obtain ⟨g, hg⟩ := hBA g'
    rw [hg]; exact hW g x hx
  suffices H : ∀ m : ℕ, ∀ L E : Submodule F V,
      Module.finrank F E - Module.finrank F L ≤ m → Inv A L → Inv A E →
      ∀ X Y : Submodule F V, SQ B X Y → X ≠ Y → L ≤ Y → X ≤ E →
      ∃ M M' : Submodule F V, SQ A M M' ∧ M ≠ M' ∧ L ≤ M' ∧ M ≤ E ∧
        ∃ X' Y' : Submodule F V, M' ≤ Y' ∧ X' ≤ M ∧ SQ B X' Y' ∧ X' ≠ Y' ∧
          SQIso B X Y B X' Y' from
    fun L E hL hE X Y hs hne hLY hXE => H _ L E le_rfl hL hE X Y hs hne hLY hXE
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro L E hm hL hE X Y hs hne hLY hXE
  have hLE : L < E := by
    refine lt_of_le_of_ne (hLY.trans (hs.le.trans hXE)) fun h => hne ?_
    exact le_antisymm (hXE.trans (h ▸ hLY)) hs.le
  obtain ⟨Z, hLZ, hZE, hsZ⟩ := exists_sq_above hL hE hLE
  have hZB : Inv B Z := hinv hsZ.invN
  have hW : Inv B ((X ⊓ Z) ⊔ Y) := (hs.invN.inf hZB).sup hs.invP
  rcases hs.simple _ le_sup_right (sup_le inf_le_left hs.le) hW with h | h
  · -- `X ⊓ Z ≤ Y`: pass to `(X ⊔ Z)/(Y ⊔ Z)`
    have hXZ : X ⊓ Z ≤ Y := h ▸ le_sup_left
    have hint : X ⊓ (Z ⊔ Y) ≤ Y := by
      intro v hv
      obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 hv.2
      have hzX : z ∈ X := by
        have := X.sub_mem hv.1 (hs.le hy)
        simpa using this
      exact Y.add_mem (hXZ ⟨hzX, hz⟩) hy
    obtain ⟨hs₂, hiso₂⟩ := sq_sup hs hZB hint
    have hne₂ : X ⊔ Z ≠ Y ⊔ Z := ne_of_sqIso hs hne hiso₂
    have h1 := Submodule.finrank_lt_finrank_of_lt hLZ
    have h2 := Submodule.finrank_mono hZE
    obtain ⟨M, M', hsM, hneM, hZM', hME, X', Y', hM'Y', hX'M, hs', hne', hiso'⟩ :=
      ih (Module.finrank F E - Module.finrank F Z) (by omega) Z E le_rfl hsZ.invN hE _ _
        hs₂ hne₂ le_sup_right (sup_le hXE hZE)
    exact ⟨M, M', hsM, hneM, hLZ.le.trans hZM', hME, X', Y', hM'Y', hX'M, hs', hne',
      sqIso_trans (sup_le_sup_right hs.le _) hiso₂ hiso'⟩
  · -- `X ≤ Z ⊔ Y`: pass to `(X ⊓ Z)/(Y ⊓ Z)` inside `Z/L`
    have hXZY : X ≤ Z ⊔ Y := h ▸ sup_le_sup_right inf_le_right Y
    obtain ⟨hs₁, hiso₁⟩ := sq_inf hs hZB hXZY
    refine ⟨Z, L, hsZ, ne_of_gt hLZ, le_rfl, hZE, X ⊓ Z, Y ⊓ Z, le_inf hLY hLZ.le, inf_le_right,
      hs₁, ne_of_sqIso hs hne hiso₁, hiso₁⟩

/-- **Transport of a simple subquotient inside an isomorphism of subquotients.** Let `f` induce
`M/M' ≅ N'/P'` (for `A`, `A'`), and let `X/Y` be a simple subquotient for the subfamily
`g ↦ A (ι g)` with `M' ≤ Y ≤ X ≤ M`. Then `(f X + P')/(f Y + P')` is a simple subquotient for
`g ↦ A' (ι g)` lying between `P'` and `N'`, isomorphic to `X/Y`. -/
theorem sub_transport {A : G → V →ₗ[F] V} {A' : G → V' →ₗ[F] V'} (ι : G' → G)
    {M M' : Submodule F V} {N' P' : Submodule F V'} (hiso : SQIso A M M' A' N' P')
    (hP' : Inv A' P') (hP'N' : P' ≤ N') {X Y : Submodule F V} (hs : SQ (fun g => A (ι g)) X Y)
    (hMY : M' ≤ Y)
    (hXM : X ≤ M) :
    ∃ X'' Y'' : Submodule F V', P' ≤ Y'' ∧ X'' ≤ N' ∧ SQ (fun g => A' (ι g)) X'' Y'' ∧
      SQIso (fun g => A (ι g)) X Y (fun g => A' (ι g)) X'' Y'' := by
  obtain ⟨f, hfN, hfP, hfs, hfe⟩ := hiso
  have hP'ι : Inv (fun g => A' (ι g)) P' := fun g => hP' (ι g)
  have hinv : ∀ {W : Submodule F V}, W ≤ M → Inv (fun g => A (ι g)) W →
      Inv (fun g => A' (ι g)) (W.map f ⊔ P') := by
    intro W hWM hW g z hz
    obtain ⟨_, ⟨w, hw, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 hz
    rw [map_add]
    have e : A' (ι g) (f w) = f (A (ι g) w) - (f (A (ι g) w) - A' (ι g) (f w)) := by abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.mem_sup_left ⟨_, hW g w hw, rfl⟩)
      (Submodule.mem_sup_right (hfe (ι g) w (hWM hw)))) (Submodule.mem_sup_right (hP'ι g q hq))
  have hiso' : SQIso (fun g => A (ι g)) X Y (fun g => A' (ι g)) (X.map f ⊔ P') (Y.map f ⊔ P') := by
    refine ⟨f, fun x hx => Submodule.mem_sup_left ⟨x, hx, rfl⟩, fun x hx => ⟨fun h => ?_,
      fun h => Submodule.mem_sup_left ⟨x, h, rfl⟩⟩, fun z hz => ?_, fun g x hx => ?_⟩
    · obtain ⟨_, ⟨y, hy, rfl⟩, q, hq, hfq⟩ := Submodule.mem_sup.1 h
      have hxy : f (x - y) ∈ P' := by
        rw [map_sub, ← hfq]; simpa using hq
      have := (hfP _ (M.sub_mem (hXM hx) (hXM (hs.le hy)))).1 hxy
      have e : x = (x - y) + y := by abel
      rw [e]
      exact Y.add_mem (hMY this) hy
    · obtain ⟨_, ⟨x, hx, rfl⟩, q, hq, rfl⟩ := Submodule.mem_sup.1 hz
      refine ⟨x, hx, ?_⟩
      rw [show f x - (f x + q) = -q by abel]
      exact Submodule.mem_sup_right (Submodule.neg_mem _ hq)
    · exact Submodule.mem_sup_right (hfe (ι g) x (hXM hx))
  refine ⟨_, _, le_sup_right, sup_le ?_ hP'N', ?_, hiso'⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hfN x (hXM hx)
  · exact hs.of_sqIso hiso' (sup_le_sup_right (Submodule.map_mono hs.le) _)
      (hinv hXM hs.invN) (hinv ((hs.le).trans hXM) hs.invP)

/-- Invariance depends only on the set of transformations. -/
theorem inv_of_rel {A : G → V →ₗ[F] V} {B : G' → V →ₗ[F] V} (h : ∀ x, ∃ g, B x = A g)
    {X : Submodule F V} (hX : Inv A X) : Inv B X := fun x v hv => by
  obtain ⟨g, hg⟩ := h x
  rw [hg]; exact hX g v hv

/-- **Simple subquotients depend only on the set of transformations.** -/
theorem sq_of_rel {A : G → V →ₗ[F] V} {B : G' → V →ₗ[F] V} (h₁ : ∀ x, ∃ g, B x = A g)
    (h₂ : ∀ g, ∃ x, A g = B x) {N P : Submodule F V} (hs : SQ A N P) : SQ B N P :=
  ⟨hs.le, inv_of_rel h₁ hs.invN, inv_of_rel h₁ hs.invP,
    fun X h1 h2 hX => hs.simple X h1 h2 (inv_of_rel h₂ hX)⟩

/-- **Isomorphisms of subquotients depend only on the joint transformations.** -/
theorem sqIso_of_rel {A : G → V →ₗ[F] V} {C : G → V' →ₗ[F] V'} {B : G' → V →ₗ[F] V}
    {D : G' → V' →ₗ[F] V'} (h : ∀ x, ∃ g, B x = A g ∧ D x = C g) {N P : Submodule F V}
    {N' P' : Submodule F V'} (hiso : SQIso A N P C N' P') : SQIso B N P D N' P' := by
  obtain ⟨f, h1, h2, h3, h4⟩ := hiso
  refine ⟨f, h1, h2, h3, fun x v hv => ?_⟩
  obtain ⟨g, hB, hD⟩ := h x
  rw [hB, hD]; exact h4 g v hv

end Generic

/-! ### Occurrence in degree at most two for three matrix representations -/

section Deg2

variable {F G : Type} [Field F] [Group G] {d : Fin 3 → ℕ}

/-- **Occurrence in degree at most two** for three matrix representations `M_k` on `F^{d_k}`
(`family:classical-groups-over-finite-fields`, as used at `tensor:restriction-c-r`): the simple subquotient `N/P` of `σ` has
trivial action (degree zero), or is isomorphic to a simple subquotient of one `M_k` or of its
contragredient (`slotM`), or of the tensor product of two such. -/
def Deg2M (M : (k : Fin 3) → G →* Matrix (Fin (d k)) (Fin (d k)) F) {W : Type}
    [AddCommGroup W] [Module F W] (σ : Representation F G W) (N P : Submodule F W) : Prop :=
  (∀ g, ∀ x ∈ N, σ g x - x ∈ P) ∨
  (∃ (k : Fin 3) (b : Bool) (N' P' : Submodule F (Fin (d k) → F)),
    IsSimpleSubquot (slotM (M k) b) N' P' ∧ SubquotIso σ N P (slotM (M k) b) N' P') ∨
  (∃ (k : Fin 3) (b : Bool) (k' : Fin 3) (b' : Bool)
    (N' P' : Submodule F ((Fin (d k) → F) ⊗[F] (Fin (d k') → F))),
    IsSimpleSubquot ((slotM (M k) b).tprod (slotM (M k') b')) N' P' ∧
      SubquotIso σ N P ((slotM (M k) b).tprod (slotM (M k') b')) N' P')

/-- Occurrence in degree at most two passes along an isomorphism of simple subquotients. -/
theorem deg2M_of_sqIso {M : (k : Fin 3) → G →* Matrix (Fin (d k)) (Fin (d k)) F} {W W' : Type}
    [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W'] {σ : Representation F G W}
    {σ' : Representation F G W'} {N₀ P₀ : Submodule F W} {N P : Submodule F W'}
    (hs₀ : SQ (fun g => σ g) N₀ P₀) (hiso : SQIso (fun g => σ g) N₀ P₀ (fun g => σ' g) N P)
    (hle : P ≤ N) (hd : Deg2M M σ' N P) : Deg2M M σ N₀ P₀ := by
  rcases hd with htriv | ⟨k, b, N', P', hsq, hiso'⟩ | ⟨k, b, k', b', N', P', hsq, hiso'⟩
  · exact Or.inl fun g => fix_of_sqIso hs₀.invN hiso (htriv g)
  · exact Or.inr (Or.inl ⟨k, b, N', P', hsq, sqIso_trans hle hiso hiso'⟩)
  · exact Or.inr (Or.inr ⟨k, b, k', b', N', P', hsq, sqIso_trans hle hiso hiso'⟩)

/-- **Occurrence in degree at most two passes to related groups.** If every `x ∈ G'` is related to
some `g ∈ G` and conversely, and related elements act in the same way on `W` and on the three
spaces `F^{d_k}`, occurrence in degree at most two passes from `G` to `G'`. -/
theorem deg2M_of_rel {G' : Type} [Group G']
    {M : (k : Fin 3) → G →* Matrix (Fin (d k)) (Fin (d k)) F}
    {M' : (k : Fin 3) → G' →* Matrix (Fin (d k)) (Fin (d k)) F} {W : Type} [AddCommGroup W]
    [Module F W] {σ : Representation F G W} {σ' : Representation F G' W} (R : G' → G → Prop)
    (h₁ : ∀ x, ∃ g, R x g) (h₂ : ∀ g, ∃ x, R x g)
    (hR : ∀ x g, R x g → σ' x = σ g ∧ ∀ k, M' k x = M k g) {N P : Submodule F W}
    (hd : Deg2M M σ N P) : Deg2M M' σ' N P := by
  have hslot : ∀ x g, R x g → ∀ k b, slotM (M' k) b x = slotM (M k) b g := fun x g h k b =>
    (slotM_eq_of (M k) (M' k) ((hR x g h).2 k).symm b).symm
  rcases hd with htriv | ⟨k, b, N', P', hsq, hiso'⟩ | ⟨k, b, k', b', N', P', hsq, hiso'⟩
  · refine Or.inl fun x v hv => ?_
    obtain ⟨g, hg⟩ := h₁ x
    rw [(hR x g hg).1]
    exact htriv g v hv
  · refine Or.inr (Or.inl ⟨k, b, N', P', ?_, ?_⟩)
    · obtain ⟨hs, hne⟩ := (isq_iff _ _ _).1 hsq
      refine (isq_iff _ _ _).2 ⟨sq_of_rel (A := fun g => slotM (M k) b g) (fun x => ?_)
        (fun g => ?_) hs, hne⟩
      · obtain ⟨g, hg⟩ := h₁ x
        exact ⟨g, hslot x g hg k b⟩
      · obtain ⟨x, hx⟩ := h₂ g
        exact ⟨x, (hslot x g hx k b).symm⟩
    · refine sqIso_of_rel (A := fun g => σ g) (C := fun g => slotM (M k) b g)
        (fun x => ?_) hiso'
      obtain ⟨g, hg⟩ := h₁ x
      exact ⟨g, (hR x g hg).1, hslot x g hg k b⟩
  · have htp : ∀ x g, R x g → ((slotM (M' k) b).tprod (slotM (M' k') b')) x =
        ((slotM (M k) b).tprod (slotM (M k') b')) g := fun x g h => by
      rw [Representation.tprod_apply, Representation.tprod_apply, hslot x g h, hslot x g h]
    refine Or.inr (Or.inr ⟨k, b, k', b', N', P', ?_, ?_⟩)
    · obtain ⟨hs, hne⟩ := (isq_iff _ _ _).1 hsq
      refine (isq_iff _ _ _).2 ⟨sq_of_rel
        (A := fun g => ((slotM (M k) b).tprod (slotM (M k') b')) g) (fun x => ?_)
        (fun g => ?_) hs, hne⟩
      · obtain ⟨g, hg⟩ := h₁ x
        exact ⟨g, htp x g hg⟩
      · obtain ⟨x, hx⟩ := h₂ g
        exact ⟨x, (htp x g hx).symm⟩
    · refine sqIso_of_rel (A := fun g => σ g)
        (C := fun g => ((slotM (M k) b).tprod (slotM (M k') b')) g) (fun x => ?_) hiso'
      obtain ⟨g, hg⟩ := h₁ x
      exact ⟨g, (hR x g hg).1, htp x g hg⟩

/-- **For the cover of an explicit central product, occurrence in degree at most two for the
slot modules is `Cited.OccursDeg2Fp`**, when each slot module `slotM (M k) b` is a natural or
dual module (`Cited.IsNatFp`) of a factor in `js`. -/
theorem occursDeg2Fp_of_deg2M {p : ℕ} [Fact p.Prime] {cp : Deg2.CentralProductPres}
    {js : List cp.ι} {M : (k : Fin 3) → cp.Cover →* Matrix (Fin (d k)) (Fin (d k)) (ZMod p)}
    (hM : ∀ k b, ∃ j ∈ js, ∃ c, Cited.IsNatFp cp j c (slotM (M k) b)) {W : Type}
    [AddCommGroup W] [Module (ZMod p) W] {σ : Representation (ZMod p) cp.Cover W}
    {N P : Submodule (ZMod p) W} (hd : Deg2M M σ N P) : Cited.OccursDeg2Fp cp js σ N P := by
  rcases hd with htriv | ⟨k, b, N', P', hsq, hiso'⟩ | ⟨k, b, k', b', N', P', hsq, hiso'⟩
  · exact Or.inl htriv
  · obtain ⟨j, hj, c, hc⟩ := hM k b
    exact Or.inr (Or.inl ⟨j, hj, c, _, _, _, slotM (M k) b, hc, N', P', hsq, hiso'⟩)
  · obtain ⟨j, hj, c, hc⟩ := hM k b
    obtain ⟨j', hj', c', hc'⟩ := hM k' b'
    exact Or.inr (Or.inr ⟨j, hj, j', hj', c, c', _, _, _, _, _, _, slotM (M k) b,
      slotM (M k') b', hc, hc', N', P', hsq, hiso'⟩)

end Deg2

end GroupIso.W19KerR
