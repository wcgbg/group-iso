import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Elementary abelian kernels with additive coordinates

The mathematics behind `prelim:group-encoding`, `transport:local-size` (an elementary abelian normal subgroup
`N` of a group `G` with an injective homomorphism `η : N → F_p^a`; normal closures inside `N` are
computed as closures of linear spans under conjugation).

* `ηv g`: the coordinates of `g ∈ N` (`0` outside `N`).
* `spanOf s`: the span of the coordinates of `s`.
* `ηv_mem_spanOf_closure`, `mem_closure_of_spanOf`: for `s ⊆ N`, an element of `N` lies in
  `⟨s⟩` exactly when its coordinates lie in `spanOf s`.
* `phi gs W`: the span `W` enlarged by the coordinates of the conjugates `g k g⁻¹`, `g ∈ gs`, of the
  elements `k ∈ N` with coordinates in `W`; `spanOf_round`: one enlargement of a generating set
  computes `phi`.
* `phi_iterate_fixed`: after `a` enlargements a fixed point is reached.
* `kerSub W`: the subgroup of the elements of `N` with coordinates in `W`; `kerSub_normal`: it is
  normalized by `G` when `W` is a fixed point of `phi` for a list `gs` closed under inverses and
  generating `G`.
-/

namespace GroupIso.F2Enc

open Submodule

variable {G : Type*} [Group G] (N : Subgroup G) {p : ℕ} {a : ℕ}
  (η : N →* Multiplicative (Fin a → ZMod p))

/-- The coordinates of an element of `N` (`0` outside `N`). -/
noncomputable def ηv (g : G) : Fin a → ZMod p :=
  open Classical in if h : g ∈ N then Multiplicative.toAdd (η ⟨g, h⟩) else 0

/-- The span of the coordinates of a set. -/
noncomputable def spanOf (s : Set G) : Submodule (ZMod p) (Fin a → ZMod p) :=
  span (ZMod p) (ηv N η '' s)

variable {N η}

theorem ηv_of_mem {g : G} (h : g ∈ N) : ηv N η g = Multiplicative.toAdd (η ⟨g, h⟩) := by
  simp [ηv, h]

theorem ηv_mul {g h : G} (hg : g ∈ N) (hh : h ∈ N) :
    ηv N η (g * h) = ηv N η g + ηv N η h := by
  rw [ηv_of_mem (N.mul_mem hg hh), ηv_of_mem hg, ηv_of_mem hh]
  rw [show (⟨g * h, N.mul_mem hg hh⟩ : N) = ⟨g, hg⟩ * ⟨h, hh⟩ from rfl, map_mul, toAdd_mul]

theorem ηv_one : ηv N η 1 = 0 := by
  rw [ηv_of_mem N.one_mem, show (⟨1, N.one_mem⟩ : N) = 1 from rfl, map_one, toAdd_one]

theorem ηv_inv {g : G} (hg : g ∈ N) : ηv N η g⁻¹ = -ηv N η g := by
  rw [ηv_of_mem (N.inv_mem hg), ηv_of_mem hg,
    show (⟨g⁻¹, N.inv_mem hg⟩ : N) = (⟨g, hg⟩ : N)⁻¹ from rfl, map_inv, toAdd_inv]

theorem ηv_pow {g : G} (hg : g ∈ N) (n : ℕ) : ηv N η (g ^ n) = n • ηv N η g := by
  induction n with
  | zero => simp [ηv_one]
  | succ n ih => rw [pow_succ, ηv_mul (N.pow_mem hg n) hg, ih, succ_nsmul]

theorem ηv_injOn (hinj : Function.Injective η) {g h : G} (hg : g ∈ N) (hh : h ∈ N)
    (e : ηv N η g = ηv N η h) : g = h := by
  rw [ηv_of_mem hg, ηv_of_mem hh] at e
  have := hinj (Multiplicative.toAdd.injective e)
  exact congrArg Subtype.val this

/-- Coordinates of the closure lie in the span. -/
theorem ηv_mem_spanOf_closure {s : Set G} (hs : s ⊆ N) :
    ∀ g ∈ Subgroup.closure s, ηv N η g ∈ spanOf N η s ∧ g ∈ N := by
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact ⟨subset_span ⟨x, hx, rfl⟩, hs hx⟩
  | one => exact ⟨by rw [ηv_one]; exact zero_mem _, N.one_mem⟩
  | mul x y _ _ hx hy =>
    exact ⟨by rw [ηv_mul hx.2 hy.2]; exact add_mem hx.1 hy.1, N.mul_mem hx.2 hy.2⟩
  | inv x _ hx => exact ⟨by rw [ηv_inv hx.2]; exact neg_mem hx.1, N.inv_mem hx.2⟩

/-- Every vector of the span is the coordinate vector of an element of the closure. -/
theorem exists_closure_of_spanOf [Fact p.Prime] {s : Set G} (hs : s ⊆ N) {v : Fin a → ZMod p}
    (hv : v ∈ spanOf N η s) : ∃ g ∈ Subgroup.closure s, ηv N η g = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    exact ⟨g, Subgroup.subset_closure hg, rfl⟩
  | zero => exact ⟨1, Subgroup.one_mem _, ηv_one⟩
  | add x y _ _ hx hy =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨h, hh, rfl⟩ := hy
    have hgN := (ηv_mem_spanOf_closure (η := η) hs g hg).2
    have hhN := (ηv_mem_spanOf_closure (η := η) hs h hh).2
    exact ⟨g * h, Subgroup.mul_mem _ hg hh, ηv_mul hgN hhN⟩
  | smul c x _ hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    have hgN := (ηv_mem_spanOf_closure (η := η) hs g hg).2
    refine ⟨g ^ c.val, Subgroup.pow_mem _ hg _, ?_⟩
    rw [ηv_pow hgN, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

/-- **An element of `N` lies in `⟨s⟩` when its coordinates lie in `spanOf s`.** -/
theorem mem_closure_of_spanOf [Fact p.Prime] (hinj : Function.Injective η) {s : Set G} (hs : s ⊆ N) {k : G}
    (hk : k ∈ N) (hkW : ηv N η k ∈ spanOf N η s) : k ∈ Subgroup.closure s := by
  obtain ⟨g, hg, e⟩ := exists_closure_of_spanOf hs hkW
  rw [ηv_injOn hinj hk (ηv_mem_spanOf_closure (η := η) hs g hg).2 e.symm]
  exact hg

/-! ### Enlargements -/

variable (N η)

/-- The elements of `N` with coordinates in `W`. -/
def kerSet (W : Submodule (ZMod p) (Fin a → ZMod p)) : Set G := {k | k ∈ N ∧ ηv N η k ∈ W}

/-- One enlargement: `W` plus the coordinates of the conjugates by `gs` of `kerSet W`. -/
noncomputable def phi (gs : List G) (W : Submodule (ZMod p) (Fin a → ZMod p)) :
    Submodule (ZMod p) (Fin a → ZMod p) :=
  W ⊔ ⨆ g ∈ gs, spanOf N η ((fun k => g * k * g⁻¹) '' kerSet N η W)

variable {N η}

theorem le_phi (gs : List G) (W : Submodule (ZMod p) (Fin a → ZMod p)) : W ≤ phi N η gs W :=
  le_sup_left

theorem spanOf_union (s t : Set G) : spanOf N η (s ∪ t) = spanOf N η s ⊔ spanOf N η t := by
  rw [spanOf, spanOf, spanOf, Set.image_union, span_union]

theorem spanOf_biUnion (gs : List G) (f : G → Set G) :
    spanOf N η (⋃ g ∈ gs, f g) = ⨆ g ∈ gs, spanOf N η (f g) := by
  rw [spanOf, Set.image_iUnion₂, span_iUnion₂]
  rfl

/-- **One enlargement of a generating set computes `phi`.** -/
theorem spanOf_round [Fact p.Prime] [N.Normal] (hinj : Function.Injective η) {s : Set G} (hs : s ⊆ N)
    (gs : List G) :
    spanOf N η (s ∪ ⋃ g ∈ gs, (fun k => g * k * g⁻¹) '' s) = phi N η gs (spanOf N η s) := by
  rw [spanOf_union, spanOf_biUnion, phi]
  congr 1
  refine iSup_congr fun g => iSup_congr fun _ => le_antisymm ?_ ?_
  · refine span_mono (Set.image_mono (Set.image_mono fun k hk => ⟨hs hk, subset_span ⟨k, hk, rfl⟩⟩))
  · refine span_le.2 ?_
    rintro _ ⟨_, ⟨k, ⟨hkN, hkW⟩, rfl⟩, rfl⟩
    have hk := mem_closure_of_spanOf hinj hs hkN hkW
    have hconj : g * k * g⁻¹ ∈ Subgroup.closure ((fun k => g * k * g⁻¹) '' s) := by
      have : (Subgroup.closure s).map (MulAut.conj g).toMonoidHom =
          Subgroup.closure ((fun k => g * k * g⁻¹) '' s) := by
        rw [MonoidHom.map_closure]; rfl
      rw [← this]
      exact ⟨k, hk, rfl⟩
    have hsub : (fun k => g * k * g⁻¹) '' s ⊆ N := by
      rintro _ ⟨x, hx, rfl⟩
      exact (inferInstance : N.Normal).conj_mem x (hs hx) g
    exact (ηv_mem_spanOf_closure (η := η) hsub _ hconj).1

/-- **A fixed point is reached after `a` enlargements.** -/
theorem phi_iterate_fixed [Fact p.Prime] (gs : List G) (W : Submodule (ZMod p) (Fin a → ZMod p)) :
    phi N η gs ((phi N η gs)^[a] W) = (phi N η gs)^[a] W := by
  set Φ := phi N η gs
  by_contra hne
  have hstrict : ∀ k ≤ a, Φ^[k] W < Φ^[k + 1] W := by
    intro k hk
    refine lt_of_le_of_ne ?_ fun heq => hne ?_
    · rw [Function.iterate_succ_apply']; exact le_phi _ _
    · have hfix : ∀ j, Φ^[k + j] W = Φ^[k] W := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          rw [← add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' (f :=
            Φ), heq]
      have h1 := hfix (a - k)
      have h2 := hfix (a - k + 1)
      rw [show k + (a - k) = a by omega] at h1
      rw [show k + (a - k + 1) = a + 1 by omega, Function.iterate_succ_apply'] at h2
      rw [h2, h1]
  have hdim : ∀ k ≤ a + 1, k ≤ Module.finrank (ZMod p) (Φ^[k] W) := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have := Submodule.finrank_lt_finrank_of_lt (K := ZMod p) (V := Fin a → ZMod p)
        (hstrict k (by omega))
      have := ih (by omega)
      omega
  have h1 := hdim (a + 1) le_rfl
  have h2 := Submodule.finrank_le (Φ^[a + 1] W)
  simp only [Module.finrank_fin_fun] at h2
  omega

/-! ### The kernel subgroup -/

variable (N η) in
/-- The subgroup of the elements of `N` with coordinates in `W`. -/
noncomputable def kerSub (W : Submodule (ZMod p) (Fin a → ZMod p)) : Subgroup G where
  carrier := kerSet N η W
  one_mem' := ⟨N.one_mem, by rw [ηv_one]; exact zero_mem _⟩
  mul_mem' := fun hx hy => ⟨N.mul_mem hx.1 hy.1, by rw [ηv_mul hx.1 hy.1]; exact add_mem hx.2 hy.2⟩
  inv_mem' := fun hx => ⟨N.inv_mem hx.1, by rw [ηv_inv hx.1]; exact neg_mem hx.2⟩

/-- **`kerSub W` is normalized by `G`** when `W` is a fixed point of `phi gs`, `gs` generates `G`
and contains the inverses of its elements. -/
theorem kerSub_normal [N.Normal] {gs : List G} {W : Submodule (ZMod p) (Fin a → ZMod p)}
    (hfix : phi N η gs W = W) (hinv : ∀ g ∈ gs, g⁻¹ ∈ gs)
    (hgen : Subgroup.closure {g | g ∈ gs} = ⊤) :
    ∀ s : G, ∀ k ∈ kerSub N η W, s * k * s⁻¹ ∈ kerSub N η W := by
  have hgs : ∀ g ∈ gs, ∀ k ∈ kerSub N η W, g * k * g⁻¹ ∈ kerSub N η W := by
    intro g hg k hk
    refine ⟨(inferInstance : N.Normal).conj_mem k hk.1 g, ?_⟩
    have h1 : ηv N η (g * k * g⁻¹) ∈ spanOf N η ((fun k => g * k * g⁻¹) '' kerSet N η W) :=
      subset_span ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    have h2 := (le_iSup₂ (f := fun g (_ : g ∈ gs) =>
      spanOf N η ((fun k => g * k * g⁻¹) '' kerSet N η W)) g hg) h1
    have this : ηv N η (g * k * g⁻¹) ∈ phi N η gs W := (le_sup_right : _ ≤ W ⊔ _) h2
    rwa [hfix] at this
  let M : Subgroup G :=
    { carrier := {s | (∀ k ∈ kerSub N η W, s * k * s⁻¹ ∈ kerSub N η W) ∧
        ∀ k ∈ kerSub N η W, s⁻¹ * k * s ∈ kerSub N η W}
      one_mem' := ⟨fun k hk => by simpa using hk, fun k hk => by simpa using hk⟩
      mul_mem' := fun {x y} hx hy => ⟨fun k hk => by
          have := hx.1 _ (hy.1 k hk)
          simpa [mul_assoc] using this,
        fun k hk => by
          have := hy.2 _ (hx.2 k hk)
          simpa [mul_assoc] using this⟩
      inv_mem' := fun {x} hx => ⟨fun k hk => by simpa using hx.2 k hk,
        fun k hk => by simpa using hx.1 k hk⟩ }
  have hle : Subgroup.closure {g | g ∈ gs} ≤ M := by
    rw [Subgroup.closure_le]
    intro g hg
    refine ⟨hgs g hg, fun k hk => ?_⟩
    have := hgs g⁻¹ (hinv g hg) k hk
    simpa using this
  intro s k hk
  have hs : s ∈ M := hle (hgen ▸ Subgroup.mem_top s)
  exact hs.1 k hk

end GroupIso.F2Enc
