import GroupIso.Classical.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Isomorphisms of simple subquotients

Helpers for `GroupIso.Classical.augIdeal_le_ann_sup` (`family:augmentation-descent`), step P6 (key `DerTr`):
the calculus of `SubquotIso` over a field.

* `subquotIso_trans`, `subquotIso_symm`: isomorphisms of subquotients compose and invert (over a
  field, an inverse is a linear lift of the inverse map on the quotients).
* `isSimpleSubquot_of_iso`, `trivial_of_iso`: simplicity transfers forward along an isomorphism,
  and a trivial action transfers backward.
* `exists_simple_of_family`: a simple subquotient of `W`, where equivariant maps
  `π_l : W → V` (`l < m`) are jointly injective (for example `W = V^m`), is isomorphic to a
  simple subquotient of `V`: take the least `k` such that the vectors of `N` killed by every
  `π_l`, `l ≥ k`, are not all in `P`; then `π_{k-1}` maps them onto a copy of `N/P`.
-/

namespace GroupIso.Classical.P6bDerTr

variable {k G : Type*} [Field k] [Group G]

section Calculus

variable {W W' W'' : Type*} [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
  [AddCommGroup W''] [Module k W''] {σ : Representation k G W} {σ' : Representation k G W'}
  {σ'' : Representation k G W''}

/-- Isomorphisms of subquotients compose. -/
theorem subquotIso_trans {N P : Submodule k W} {N' P' : Submodule k W'}
    {N'' P'' : Submodule k W''} (hN : ∀ g, ∀ x ∈ N, σ g x ∈ N)
    (hN' : ∀ g, ∀ x ∈ N', σ' g x ∈ N') (h₁ : SubquotIso σ N P σ' N' P')
    (h₂ : SubquotIso σ' N' P' σ'' N'' P'') : SubquotIso σ N P σ'' N'' P'' := by
  obtain ⟨f, hfN, hfP, hfs, hfe⟩ := h₁
  obtain ⟨f', hfN', hfP', hfs', hfe'⟩ := h₂
  refine ⟨f' ∘ₗ f, fun x hx => hfN' _ (hfN x hx), fun x hx => ?_, fun y hy => ?_,
    fun g x hx => ?_⟩
  · rw [LinearMap.comp_apply, hfP' _ (hfN x hx), hfP x hx]
  · obtain ⟨x', hx', hx'y⟩ := hfs' y hy
    obtain ⟨x, hx, hxx'⟩ := hfs x' hx'
    refine ⟨x, hx, ?_⟩
    have h1 : f' (f x - x') ∈ P'' :=
      (hfP' _ (N'.sub_mem (hfN x hx) hx')).2 hxx'
    rw [LinearMap.comp_apply, show f' (f x) - y = f' (f x - x') + (f' x' - y) by
      rw [map_sub]; abel]
    exact P''.add_mem h1 hx'y
  · have h1 : f' (f (σ g x) - σ' g (f x)) ∈ P'' :=
      (hfP' _ (N'.sub_mem (hfN _ (hN g x hx)) (hN' g _ (hfN x hx)))).2 (hfe g x hx)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, show f' (f (σ g x)) - σ'' g (f' (f x)) =
      f' (f (σ g x) - σ' g (f x)) + (f' (σ' g (f x)) - σ'' g (f' (f x))) by rw [map_sub]; abel]
    exact P''.add_mem h1 (hfe' g _ (hfN x hx))

/-- Isomorphisms of subquotients invert: if `f` induces `N/P ≅ N'/P'`, a linear lift of the
inverse induces `N'/P' ≅ N/P`. -/
theorem subquotIso_symm {N P : Submodule k W} {N' P' : Submodule k W'}
    (hN : ∀ g, ∀ x ∈ N, σ g x ∈ N) (hN' : ∀ g, ∀ x ∈ N', σ' g x ∈ N')
    (hP' : ∀ g, ∀ x ∈ P', σ' g x ∈ P') (h : SubquotIso σ N P σ' N' P') :
    SubquotIso σ' N' P' σ N P := by
  obtain ⟨f, hfN, hfP, hfs, hfe⟩ := h
  -- `(x, q) ↦ f x + q` maps `N × (N' ⊓ P')` onto `N'`
  let Φ : (N × ↥(N' ⊓ P')) →ₗ[k] N' :=
    (((f ∘ₗ N.subtype).coprod (N' ⊓ P').subtype).codRestrict N' fun z =>
      N'.add_mem (hfN _ z.1.2) z.2.2.1)
  have hΦ : ∀ z, (Φ z : W') = f z.1 + z.2 := fun _ => rfl
  have hsurj : LinearMap.range Φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun y => ?_
    obtain ⟨x, hx, hxy⟩ := hfs y y.2
    have hq : y - f x ∈ N' ⊓ P' :=
      ⟨N'.sub_mem y.2 (hfN x hx), by rw [← neg_sub]; exact P'.neg_mem hxy⟩
    exact ⟨(⟨x, hx⟩, ⟨_, hq⟩), Subtype.ext (by rw [hΦ]; show f x + ((y : W') - f x) = y; abel)⟩
  obtain ⟨s, hs⟩ := Φ.exists_rightInverse_of_surjective hsurj
  have hs' : ∀ y : N', f (s y).1 + ((s y).2 : W') = y := fun y => by
    rw [← hΦ]; exact congrArg Subtype.val (LinearMap.congr_fun hs y)
  obtain ⟨g₀, hg₀⟩ := (N.subtype ∘ₗ LinearMap.fst k N ↥(N' ⊓ P') ∘ₗ s).exists_extend
  have hg : ∀ y (hy : y ∈ N'), g₀ y = ((s ⟨y, hy⟩).1 : W) := fun y hy =>
    LinearMap.congr_fun hg₀ ⟨y, hy⟩
  have hgN : ∀ y ∈ N', g₀ y ∈ N := fun y hy => by rw [hg y hy]; exact (s ⟨y, hy⟩).1.2
  have hgf : ∀ y ∈ N', f (g₀ y) - y ∈ P' := fun y hy => by
    have : f (s ⟨y, hy⟩).1 + ((s ⟨y, hy⟩).2 : W') = y := hs' ⟨y, hy⟩
    rw [hg y hy]
    set z := s ⟨y, hy⟩
    rw [show f z.1 - y = -(z.2 : W') by rw [← this]; abel]
    exact P'.neg_mem z.2.2.2
  have hgP : ∀ y ∈ N', g₀ y ∈ P ↔ y ∈ P' := fun y hy => by
    constructor
    · intro h
      have h1 : f (g₀ y) ∈ P' := (hfP _ (hgN y hy)).2 h
      have := P'.sub_mem h1 (hgf y hy)
      rwa [sub_sub_cancel] at this
    · intro h
      refine (hfP _ (hgN y hy)).1 ?_
      have := P'.add_mem (hgf y hy) h
      rwa [sub_add_cancel] at this
  refine ⟨g₀, hgN, hgP, fun x hx => ⟨f x, hfN x hx, ?_⟩, fun g y hy => ?_⟩
  · refine (hfP _ (N.sub_mem (hgN _ (hfN x hx)) hx)).1 ?_
    rw [map_sub]
    exact hgf _ (hfN x hx)
  · have hz : g₀ (σ' g y) - σ g (g₀ y) ∈ N :=
      N.sub_mem (hgN _ (hN' g y hy)) (hN g _ (hgN y hy))
    refine (hfP _ hz).1 ?_
    have h1 := hgf _ (hN' g y hy)
    have h2 := hfe g _ (hgN y hy)
    have h3 : σ' g (f (g₀ y) - y) ∈ P' := hP' g _ (hgf y hy)
    rw [map_sub] at h3 ⊢
    have : f (g₀ (σ' g y)) - f (σ g (g₀ y)) =
        (f (g₀ (σ' g y)) - σ' g y) - (f (σ g (g₀ y)) - σ' g (f (g₀ y))) -
          (σ' g (f (g₀ y)) - σ' g y) := by abel
    rw [this]
    exact P'.sub_mem (P'.sub_mem h1 h2) h3

/-- **Simplicity transfers** along an isomorphism of subquotients onto invariant `P' ≤ N'`. -/
theorem isSimpleSubquot_of_iso {N P : Submodule k W} {N' P' : Submodule k W'}
    (hs : IsSimpleSubquot σ N P) (hN' : ∀ g, ∀ x ∈ N', σ' g x ∈ N')
    (hP' : ∀ g, ∀ x ∈ P', σ' g x ∈ P') (hle : P' ≤ N') (h : SubquotIso σ N P σ' N' P') :
    IsSimpleSubquot σ' N' P' := by
  obtain ⟨f, hfN, hfP, hfs, hfe⟩ := h
  refine ⟨lt_of_le_of_ne hle fun heq => ?_, hN', hP', fun X hPX hXN hX => ?_⟩
  · obtain ⟨x, hxN, hxP⟩ := IsConcreteLE.exists_of_lt hs.le
    exact hxP ((hfP x hxN).1 (heq ▸ hfN x hxN))
  · let Y : Submodule k W := (N ⊓ X.comap f) ⊔ P
    have hPN : P ≤ N := hs.le.le
    have hYinv : ∀ g, ∀ x ∈ Y, σ g x ∈ Y := fun g x hx => by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      refine Y.add_mem (Submodule.mem_sup_left ⟨hs.invN g y hy.1, ?_⟩)
        (Submodule.mem_sup_right (hs.invP g z hz))
      have h1 : f (σ g y) - σ' g (f y) ∈ X := hPX (hfe g y hy.1)
      have h2 : σ' g (f y) ∈ X := hX g _ hy.2
      have := X.add_mem h1 h2
      rwa [sub_add_cancel] at this
    rcases hs.simple Y le_sup_right (sup_le inf_le_left hPN) hYinv with hY | hY
    · left
      refine le_antisymm (fun y hy => ?_) hPX
      obtain ⟨x, hx, hxy⟩ := hfs y (hXN hy)
      have hfx : f x ∈ X := by
        have := X.add_mem (hPX hxy) hy
        rwa [sub_add_cancel] at this
      have hxY : x ∈ Y := Submodule.mem_sup_left ⟨hx, hfx⟩
      rw [hY] at hxY
      have := P'.sub_mem ((hfP x hx).2 hxY) hxy
      rwa [sub_sub_cancel] at this
    · right
      refine le_antisymm hXN fun y hy => ?_
      obtain ⟨x, hx, hxy⟩ := hfs y hy
      have hxY : x ∈ Y := hY ▸ hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hxY
      have hfb : f b ∈ X := hPX ((hfP b (hPN hb)).2 hb)
      have hfx : f (a + b) ∈ X := by rw [map_add]; exact X.add_mem ha.2 hfb
      have := X.sub_mem hfx (hPX hxy)
      rwa [sub_sub_cancel] at this

/-- **A trivial action transfers backward** along an isomorphism of subquotients. -/
theorem trivial_of_iso {N P : Submodule k W} {N' P' : Submodule k W'}
    (hN : ∀ g, ∀ x ∈ N, σ g x ∈ N) (h : SubquotIso σ N P σ' N' P')
    (htriv : ∀ g, ∀ y ∈ N', σ' g y - y ∈ P') : ∀ g, ∀ x ∈ N, σ g x - x ∈ P := by
  obtain ⟨f, hfN, hfP, -, hfe⟩ := h
  intro g x hx
  refine (hfP _ (N.sub_mem (hN g x hx) hx)).1 ?_
  rw [map_sub, show f (σ g x) - f x = (f (σ g x) - σ' g (f x)) + (σ' g (f x) - f x) by abel]
  exact P'.add_mem (hfe g x hx) (htriv g _ (hfN x hx))

end Calculus

/-! ## Simple subquotients of `V^m` -/

section Family

variable {W V : Type*} [AddCommGroup W] [Module k W] [AddCommGroup V] [Module k V]
  {σ : Representation k G W} {τ : Representation k G V}

/-- **A simple subquotient of `V^m` is a simple subquotient of `V`**: if equivariant maps
`π_l : W → V`, `l < m`, are jointly injective, every simple subquotient `N/P` of `W` is isomorphic
to a simple subquotient of `V`. With `N_j` the vectors of `N` killed by every `π_l`, `l ≥ j`, and
`j` least with `N_j ⊄ P`: `N_j + P = N` by simplicity, and `π_{j-1}` induces
`N_j / (N_j ∩ P) ≅ π_{j-1}(N_j) / π_{j-1}(N_j ∩ P)` because `N_j ∩ ker π_{j-1} = N_{j-1} ⊆ P`. -/
theorem exists_simple_of_family {m : ℕ} (π : Fin m → W →ₗ[k] V)
    (hπ : ∀ l g x, π l (σ g x) = τ g (π l x)) (hinj : ∀ x, (∀ l, π l x = 0) → x = 0)
    {N P : Submodule k W} (hs : IsSimpleSubquot σ N P) :
    ∃ N' P' : Submodule k V, IsSimpleSubquot τ N' P' ∧ SubquotIso σ N P τ N' P' := by
  classical
  let Nk : ℕ → Submodule k W := fun j =>
    N ⊓ ⨅ (l : Fin m) (_ : j ≤ l.val), LinearMap.ker (π l)
  have hmem : ∀ j x, x ∈ Nk j ↔ x ∈ N ∧ ∀ l : Fin m, j ≤ l.val → π l x = 0 := by
    intro j x
    simp [Nk, Submodule.mem_iInf]
  have hwit : ¬Nk m ≤ P := fun h => by
    obtain ⟨x, hxN, hxP⟩ := IsConcreteLE.exists_of_lt hs.le
    exact hxP (h ((hmem m x).2 ⟨hxN, fun l hl => absurd l.2 (by omega)⟩))
  have hex : ∃ j, ¬Nk j ≤ P := ⟨m, hwit⟩
  set j₀ := Nat.find hex
  have hj₀ : ¬Nk j₀ ≤ P := Nat.find_spec hex
  have hj₀m : j₀ ≤ m := Nat.find_min' hex hwit
  have hj₀pos : j₀ ≠ 0 := fun h0 => hj₀ (by
    rw [h0]
    intro x hx
    rw [hinj x fun l => ((hmem 0 x).1 hx).2 l (Nat.zero_le _)]
    exact P.zero_mem)
  have hprev : Nk (j₀ - 1) ≤ P := not_not.1 (Nat.find_min hex (by omega))
  set l₀ : Fin m := ⟨j₀ - 1, by omega⟩
  set N₁ := Nk j₀
  have hN₁N : N₁ ≤ N := inf_le_left
  have hker : ∀ x ∈ N₁, π l₀ x = 0 → x ∈ P := fun x hx h0 => by
    refine hprev ((hmem _ x).2 ⟨((hmem _ x).1 hx).1, fun l hl => ?_⟩)
    rcases Nat.lt_or_ge l.val j₀ with hlt | hge
    · have : l = l₀ := Fin.ext (by simp only [l₀]; omega)
      rw [this]; exact h0
    · exact ((hmem _ x).1 hx).2 l hge
  have hN₁ : ∀ g, ∀ x ∈ N₁, σ g x ∈ N₁ := fun g x hx => by
    obtain ⟨hxN, hxl⟩ := (hmem _ x).1 hx
    exact (hmem _ _).2 ⟨hs.invN g x hxN, fun l hl => by rw [hπ, hxl l hl, map_zero]⟩
  have hN₁P : ∀ g, ∀ x ∈ N₁ ⊓ P, σ g x ∈ N₁ ⊓ P := fun g x hx =>
    ⟨hN₁ g x hx.1, hs.invP g x hx.2⟩
  have hsup : N₁ ⊔ P = N := by
    have hinv : ∀ g, ∀ x ∈ N₁ ⊔ P, σ g x ∈ N₁ ⊔ P := fun g x hx => by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup (hN₁ g y hy) (hs.invP g z hz)
    rcases hs.simple _ le_sup_right (sup_le hN₁N hs.le.le) hinv with h | h
    · exact absurd (le_sup_left.trans h.le) hj₀
    · exact h
  -- `N₁ / (N₁ ∩ P) ≅ N / P` by the identity
  have hid : SubquotIso σ N₁ (N₁ ⊓ P) σ N P := by
    refine ⟨LinearMap.id, fun x hx => hN₁N hx, fun x hx => ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩,
      fun y hy => ?_, fun g x _ => by simp⟩
    rw [← hsup] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨a, ha, by simpa using P.neg_mem hb⟩
  -- `N₁ / (N₁ ∩ P) ≅ π(N₁) / π(N₁ ∩ P)` by `π_{j-1}`
  set N' := N₁.map (π l₀)
  set P' := (N₁ ⊓ P).map (π l₀)
  have hπiso : SubquotIso σ N₁ (N₁ ⊓ P) τ N' P' := by
    refine ⟨π l₀, fun x hx => Submodule.mem_map_of_mem hx, fun x hx => ⟨fun h => ?_,
      fun h => Submodule.mem_map_of_mem h⟩, fun y hy => ?_, fun g x _ => ?_⟩
    · obtain ⟨z, hz, hzx⟩ := h
      have hxz : x - z ∈ P := hker _ (N₁.sub_mem hx hz.1) (by rw [map_sub, hzx, sub_self])
      have := P.add_mem hxz hz.2
      rw [sub_add_cancel] at this
      exact ⟨hx, this⟩
    · obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, hx, by rw [sub_self]; exact P'.zero_mem⟩
    · rw [hπ, sub_self]
      exact P'.zero_mem
  have hcomp : SubquotIso σ N P τ N' P' :=
    subquotIso_trans hs.invN hN₁ (subquotIso_symm hN₁ hs.invN hs.invP hid) hπiso
  have hN' : ∀ g, ∀ y ∈ N', τ g y ∈ N' := fun g y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← hπ]; exact Submodule.mem_map_of_mem (hN₁ g x hx)
  have hP' : ∀ g, ∀ y ∈ P', τ g y ∈ P' := fun g y hy => by
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← hπ]; exact Submodule.mem_map_of_mem (hN₁P g x hx)
  exact ⟨N', P', isSimpleSubquot_of_iso hs hN' hP' (Submodule.map_mono inf_le_left) hcomp, hcomp⟩

end Family

/-! ## Descent of linear combinations -/

/-- **Linear descent**: a vector of `K^ι` that is an `F`-linear combination of vectors of `K^ι`
is a `K`-linear combination of them (a `K`-linear functional separating it from their span stays
separating after extension of scalars). -/
theorem exists_finsupp_of_algebraMap {K F : Type*} [Field K] [Field F] [Algebra K F]
    {ι J : Type*} [Fintype ι] (v : J → ι → K) (x : ι → K) (b : J →₀ F)
    (hb : ∀ i, algebraMap K F (x i) = b.sum fun g c => c * algebraMap K F (v g i)) :
    ∃ c : J →₀ K, ∀ i, x i = c.sum fun g a => a * v g i := by
  classical
  by_cases hx : x ∈ Submodule.span K (Set.range v)
  · obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
    refine ⟨c, fun i => ?_⟩
    rw [← hc]
    simp [Finsupp.sum, Finset.sum_apply]
  · exfalso
    obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    have hfv : ∀ g, f (v g) = 0 := fun g => by
      have : f (v g) ∈ (Submodule.span K (Set.range v)).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, rfl⟩)
      rwa [hf, Submodule.mem_bot] at this
    have hfsum : ∀ y : ι → K, f y = ∑ i, y i * f (fun j => if i = j then 1 else 0) := fun y => by
      conv_lhs => rw [pi_eq_sum_univ y]
      simp only [map_sum, map_smul, smul_eq_mul]
    apply hfx
    apply (algebraMap K F).injective
    rw [hfsum, map_sum, map_zero]
    simp only [map_mul, hb, Finsupp.sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun g _ => ?_
    have h1 : ∑ i, b g * algebraMap K F (v g i) *
        algebraMap K F (f (fun j => if i = j then 1 else 0)) =
        b g * algebraMap K F (f (v g)) := by
      rw [hfsum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, mul_assoc]
    rw [h1, hfv, map_zero, mul_zero]

/-! ## Separation by annihilators -/

section Core

variable {d : ℕ}

/-- `G` acting on `End_k(k^d)` by left multiplication through `ρ`. -/
noncomputable def lmulRep (ρ : G →* GL (Fin d) k) :
    Representation k G (Module.End k (Fin d → k)) :=
  (Algebra.lmul k (Module.End k (Fin d → k))).toMonoidHom.comp (matRep ρ)

theorem lmulRep_apply (ρ : G →* GL (Fin d) k) (g : G) (X : Module.End k (Fin d → k)) :
    lmulRep ρ g X = Representation.asAlgebraHom (matRep ρ) (MonoidAlgebra.single g 1) * X := by
  rw [Representation.asAlgebraHom_single_one]
  rfl

/-- **`End(V) ≅ V^d`**: a simple subquotient of `End_k(k^d)` under left multiplication is
isomorphic to a simple subquotient of `k^d` (the columns `X ↦ X e_l`). -/
theorem exists_simple_of_lmul (ρ : G →* GL (Fin d) k)
    {M C : Submodule k (Module.End k (Fin d → k))} (hs : IsSimpleSubquot (lmulRep ρ) M C) :
    ∃ N P, IsSimpleSubquot (matRep ρ) N P ∧ SubquotIso (lmulRep ρ) M C (matRep ρ) N P :=
  exists_simple_of_family (fun l => LinearMap.applyₗ (Pi.single l 1)) (fun _ _ _ => rfl)
    (fun X hX => (Pi.basisFun k (Fin d)).ext fun l => by
      rw [Pi.basisFun_apply, LinearMap.zero_apply]
      exact hX l) hs

/-- **Transport from `End(V)` to `End(V')`** (`family:augmentation-descent`: `R/J ≅ End`-image). Let
`A, A' : k[G] → End` be the actions on `V = k^d` through `ρ₁` and on `V' = k^d` through `ρ₂`, with
kernels `J, J'`. A simple subquotient `M/C` of `End(V)` (left multiplication) inside `A(k[G])`,
with `A(J') ≤ C`, is isomorphic to a simple subquotient of `End(V')`: a linear `Θ` with
`Θ(A a) ≡ A'(a)` modulo `A'(J)` induces `A(k[G])/A(J') ≅ A'(k[G])/A'(J)`. -/
theorem exists_iso_lmul (ρ₁ ρ₂ : G →* GL (Fin d) k)
    {M C : Submodule k (Module.End k (Fin d → k))} (hs : IsSimpleSubquot (lmulRep ρ₁) M C)
    (hM : M ≤ LinearMap.range (Representation.asAlgebraHom (matRep ρ₁)).toLinearMap)
    (hLC : (LinearMap.ker (Representation.asAlgebraHom (matRep ρ₂)).toLinearMap).map
      (Representation.asAlgebraHom (matRep ρ₁)).toLinearMap ≤ C) :
    ∃ M' C', IsSimpleSubquot (lmulRep ρ₂) M' C' ∧
      SubquotIso (lmulRep ρ₁) M C (lmulRep ρ₂) M' C' := by
  set A := Representation.asAlgebraHom (matRep ρ₁)
  set A' := Representation.asAlgebraHom (matRep ρ₂)
  set L' := (LinearMap.ker A.toLinearMap).map A'.toLinearMap
  have hL' : ∀ g, ∀ X ∈ L', A' (MonoidAlgebra.single g 1) * X ∈ L' := fun g X hX => by
    obtain ⟨b, hb, rfl⟩ := hX
    refine ⟨MonoidAlgebra.single g 1 * b, ?_, ?_⟩
    · simp only [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul] at hb ⊢
      rw [hb, mul_zero]
    · exact map_mul A' _ _
  -- `Θ(A a) ≡ A'(a)` modulo `A'(J)`
  -- (instance search misses `Module.Free` for submodules of `Module.End`; give it explicitly)
  have : Module.Free k (LinearMap.range A.toLinearMap) :=
    @Module.Free.of_divisionRing k (LinearMap.range A.toLinearMap) _ _ _
  obtain ⟨s, hs'⟩ := A.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  obtain ⟨Θ, hΘ⟩ := (A'.toLinearMap ∘ₗ s).exists_extend
  have hΘA : ∀ a, Θ (A a) - A' a ∈ L' := fun a => by
    set y : LinearMap.range A.toLinearMap := ⟨A a, a, rfl⟩
    have h1 : Θ (A a) = A' (s y) := LinearMap.congr_fun hΘ y
    have h2 : A (s y) = A a := congrArg Subtype.val (LinearMap.congr_fun hs' y)
    rw [h1, ← map_sub]
    refine ⟨s y - a, ?_, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub, h2, sub_self]
  have hσ₁ := lmulRep_apply ρ₁
  have hσ₂ := lmulRep_apply ρ₂
  -- equivariance modulo `L'`
  have heq : ∀ g, ∀ X ∈ M, Θ (lmulRep ρ₁ g X) - lmulRep ρ₂ g (Θ X) ∈ L' := fun g X hX => by
    obtain ⟨a, rfl⟩ := hM hX
    rw [hσ₁, hσ₂, AlgHom.toLinearMap_apply, ← map_mul]
    have : Θ (A (MonoidAlgebra.single g 1 * a)) - A' (MonoidAlgebra.single g 1) * Θ (A a) =
        (Θ (A (MonoidAlgebra.single g 1 * a)) - A' (MonoidAlgebra.single g 1 * a)) -
          A' (MonoidAlgebra.single g 1) * (Θ (A a) - A' a) := by
      rw [map_mul A', mul_sub]; abel
    rw [this]
    exact L'.sub_mem (hΘA _) (hL' g _ (hΘA a))
  set M' := M.map Θ ⊔ L'
  set C' := C.map Θ ⊔ L'
  have hinv : ∀ Y ≤ M, (∀ g, ∀ X ∈ Y, lmulRep ρ₁ g X ∈ Y) →
      ∀ g, ∀ Z ∈ Y.map Θ ⊔ L', lmulRep ρ₂ g Z ∈ Y.map Θ ⊔ L' := fun Y hYM hY g Z hZ => by
    obtain ⟨_, ⟨X, hX, rfl⟩, l, hl, rfl⟩ := Submodule.mem_sup.1 hZ
    rw [map_add]
    refine Submodule.add_mem _ ?_ (Submodule.mem_sup_right (by rw [hσ₂]; exact hL' g l hl))
    have : lmulRep ρ₂ g (Θ X) = Θ (lmulRep ρ₁ g X) - (Θ (lmulRep ρ₁ g X) -
        lmulRep ρ₂ g (Θ X)) := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem (hY g X hX)))
      (Submodule.mem_sup_right (heq g X (hYM hX)))
  have hiso : SubquotIso (lmulRep ρ₁) M C (lmulRep ρ₂) M' C' := by
    refine ⟨Θ, fun X hX => Submodule.mem_sup_left (Submodule.mem_map_of_mem hX),
      fun X hX => ⟨fun h => ?_, fun h => Submodule.mem_sup_left (Submodule.mem_map_of_mem h)⟩,
      fun Z hZ => ?_, fun g X hX => Submodule.mem_sup_right (heq g X hX)⟩
    · obtain ⟨_, ⟨Y, hY, rfl⟩, l, hl, hYl⟩ := Submodule.mem_sup.1 h
      obtain ⟨a, ha⟩ := hM (M.sub_mem hX (hs.le.le hY))
      have hl' : Θ (A a) = l := by
        rw [AlgHom.toLinearMap_apply] at ha
        rw [ha, map_sub, ← hYl]; abel
      have hA'a : A' a ∈ L' := by
        have := L'.sub_mem hl (hΘA a)
        rwa [hl', sub_sub_cancel] at this
      obtain ⟨b, hb, hba⟩ := hA'a
      have hab : a - b ∈ LinearMap.ker A'.toLinearMap := by
        simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub] at hba ⊢
        rw [hba, sub_self]
      have hXY : X - Y ∈ C := by
        refine hLC ⟨a - b, hab, ?_⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, AlgHom.toLinearMap_apply] at hb ⊢
        rw [map_sub, hb, sub_zero, ← AlgHom.toLinearMap_apply, ha]
      have := C.add_mem hXY hY
      rwa [sub_add_cancel] at this
    · obtain ⟨_, ⟨X, hX, rfl⟩, l, hl, rfl⟩ := Submodule.mem_sup.1 hZ
      exact ⟨X, hX, by rw [sub_add_cancel_left]; exact Submodule.mem_sup_right (L'.neg_mem hl)⟩
  exact ⟨M', C', isSimpleSubquot_of_iso hs (hinv M le_rfl hs.invN)
    (hinv C hs.le.le hs.invP) (sup_le_sup_right (Submodule.map_mono hs.le.le) _) hiso, hiso⟩

/-- **Separation by annihilators** (`family:augmentation-descent`), over one field. Let `Δ ≤ k[G]` be a
left ideal spanned by elements `g - 1`, with `Δ ≤ Δ²`, and let `ρ₁, ρ₂` be representations on `k^d`
with no common nontrivial simple subquotient. Then `Δ ≤ J₁ + J₂` for the annihilators `J_i`.
Otherwise `D = A₁(Δ) ⊄ L = A₁(J₂)`; a maximal invariant `C` with `L ≤ C < M = D + L` gives a
simple subquotient `M/C` of `End(k^d)`, on which `Δ` acts nontrivially (as `D ≤ D²`), and which is
isomorphic to simple subquotients of `k^d` under `ρ₁` (`exists_simple_of_lmul`) and under `ρ₂`
(`exists_iso_lmul`, then `exists_simple_of_lmul`). -/
theorem le_ker_sup_ker (ρ₁ ρ₂ : G →* GL (Fin d) k) (Δ : Submodule k (MonoidAlgebra k G))
    (hΔ : Δ ≤ Δ * Δ) (hΔl : ∀ g, ∀ w ∈ Δ, MonoidAlgebra.single g 1 * w ∈ Δ)
    (hΔs : Δ ≤ Submodule.span k (Set.range fun g => MonoidAlgebra.single g (1 : k) - 1))
    (h : ∀ N P N' P', IsSimpleSubquot (matRep ρ₁) N P → IsSimpleSubquot (matRep ρ₂) N' P' →
      SubquotIso (matRep ρ₁) N P (matRep ρ₂) N' P' → ∀ g, ∀ x ∈ N, matRep ρ₁ g x - x ∈ P) :
    Δ ≤ LinearMap.ker (Representation.asAlgebraHom (matRep ρ₁)).toLinearMap ⊔
      LinearMap.ker (Representation.asAlgebraHom (matRep ρ₂)).toLinearMap := by
  classical
  set A := Representation.asAlgebraHom (matRep ρ₁)
  set A' := Representation.asAlgebraHom (matRep ρ₂)
  set D := Δ.map A.toLinearMap
  set L := (LinearMap.ker A'.toLinearMap).map A.toLinearMap
  suffices hDL : D ≤ L by
    intro w hw
    obtain ⟨b, hb, hbw⟩ := hDL (Submodule.mem_map_of_mem hw)
    refine Submodule.mem_sup.2 ⟨w - b, ?_, b, hb, sub_add_cancel w b⟩
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_sub] at hbw ⊢
    rw [hbw, sub_self]
  by_contra hDL
  have hσ := lmulRep_apply ρ₁
  have hleft : ∀ (Y : Submodule k (MonoidAlgebra k G)), (∀ g, ∀ w ∈ Y,
      MonoidAlgebra.single g 1 * w ∈ Y) → ∀ g, ∀ X ∈ Y.map A.toLinearMap,
        lmulRep ρ₁ g X ∈ Y.map A.toLinearMap := fun Y hY g X hX => by
    obtain ⟨w, hw, rfl⟩ := hX
    rw [hσ, AlgHom.toLinearMap_apply, ← map_mul]
    exact Submodule.mem_map_of_mem (hY g w hw)
  have hLinv : ∀ g, ∀ X ∈ L, lmulRep ρ₁ g X ∈ L := hleft _ fun g w hw => by
    simp only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, map_mul] at hw ⊢
    rw [hw, mul_zero]
  have hDinv : ∀ g, ∀ X ∈ D, lmulRep ρ₁ g X ∈ D := hleft _ hΔl
  set M := D ⊔ L
  have hMinv : ∀ g, ∀ X ∈ M, lmulRep ρ₁ g X ∈ M := fun g X hX => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hX
    rw [map_add]
    exact Submodule.add_mem_sup (hDinv g y hy) (hLinv g z hz)
  -- a maximal invariant `C` with `L ≤ C < M`
  have hLM : L < M := lt_of_le_of_ne le_sup_right fun h => hDL (le_sup_left.trans h.symm.le)
  obtain ⟨C, ⟨hLC, hCM, hCinv⟩, hCmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance
    {C : Submodule k (Module.End k (Fin d → k)) | L ≤ C ∧ C < M ∧
      ∀ g, ∀ X ∈ C, lmulRep ρ₁ g X ∈ C} ⟨L, le_rfl, hLM, hLinv⟩
  have hs : IsSimpleSubquot (lmulRep ρ₁) M C := by
    refine ⟨hCM, hMinv, hCinv, fun X hCX hXM hX => ?_⟩
    by_cases hXM' : X = M
    · exact Or.inr hXM'
    · left
      by_contra hne
      exact hCmax X ⟨hLC.trans hCX, lt_of_le_of_ne hXM hXM', hX⟩
        (lt_of_le_of_ne hCX (Ne.symm hne))
  -- `Δ` acts nontrivially on `M/C`
  have hnt : ¬∀ g, ∀ X ∈ M, lmulRep ρ₁ g X - X ∈ C := by
    intro htriv
    have h1 : ∀ w ∈ Submodule.span k (Set.range fun g => MonoidAlgebra.single g (1 : k) - 1),
        ∀ Y ∈ M, A w * Y ∈ C := by
      intro w hw Y hY
      induction hw using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨g, rfl⟩ := hx
        rw [map_sub, map_one, sub_mul, one_mul, ← hσ]
        exact htriv g Y hY
      | zero => rw [map_zero, zero_mul]; exact C.zero_mem
      | add x y _ _ hx hy => rw [map_add, add_mul]; exact C.add_mem hx hy
      | smul a x _ hx => rw [map_smul, smul_mul_assoc]; exact C.smul_mem a hx
    have hDD : D ≤ D * D := by
      rw [← Submodule.map_mul]
      exact Submodule.map_mono hΔ
    have hDC : D ≤ C := hDD.trans (Submodule.mul_le.2 fun X hX Y hY => by
      obtain ⟨w, hw, rfl⟩ := hX
      exact h1 w (hΔs hw) Y (le_sup_left (a := D) hY))
    exact hCM.not_ge (sup_le hDC hLC)
  -- the two simple subquotients of `k^d`
  have hMA : M ≤ LinearMap.range A.toLinearMap :=
    sup_le LinearMap.map_le_range LinearMap.map_le_range
  obtain ⟨N, P, hNP, hiso₁⟩ := exists_simple_of_lmul ρ₁ hs
  obtain ⟨M', C', hs', hisoΘ⟩ := exists_iso_lmul ρ₁ ρ₂ hs hMA hLC
  obtain ⟨N', P', hNP', hiso₂⟩ := exists_simple_of_lmul ρ₂ hs'
  have hVV' : SubquotIso (matRep ρ₁) N P (matRep ρ₂) N' P' :=
    subquotIso_trans hNP.invN hs.invN (subquotIso_symm hs.invN hNP.invN hNP.invP hiso₁)
      (subquotIso_trans hs.invN hs'.invN hisoΘ hiso₂)
  exact hnt (trivial_of_iso hs.invN hiso₁ (h N P N' P' hNP hNP' hVV'))

end Core

end GroupIso.Classical.P6bDerTr
