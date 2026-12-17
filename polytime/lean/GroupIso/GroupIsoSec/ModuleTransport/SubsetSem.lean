import GroupIso.GroupIsoSec.ModuleTransport.KrullSchmidt
import GroupIso.GroupIsoSec.ModuleTransport.TypeBound

/-!
# The action on the types and the matching of multiplicities

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`, without lists. A group `H` acts on
`G` by automorphisms `τ`, and on representations of `G` by the twist `g[S] = [S ∘ τ_g⁻¹]`
(`twistHom`). Given pairwise non-isomorphic simple summands `S_1, …, S_N` (`ψ k`, `E k`) whose
set of types is closed under the twists, `H` permutes them (`actPerm`), and acts on
`Λ = {1, …, N} × {1, …, b}` on the first coordinate (`lamAct`).

`compat_iff_mult`: for two sums of simple modules `θ, θ'` whose summand types of `θ` occur among
the `S_k`, a twist of `θ` by `h` is isomorphic to `θ'` (`α θ(q) = θ'(τ_h q) α`) exactly when the
multiplicity of every `S_k` in `θ` equals that of `h S_k` in `θ'` (`group:matching-sums-simple-modules`). The
direction "⇒" is the intrinsic multiplicity (`card_isoSum_eq`), "⇐" is Krull–Schmidt
(`exists_iso_of_card_le`).
-/

namespace GroupIso.GroupIsoSec.ModAlg2

open GroupIso.GroupIsoSec.ModAlg Matrix Module

section Twist

variable {K : Type*} [Field K] {G : Type*} [Group G] {a : ℕ} {H : Type*} [Group H]
  (τ : H →* MulAut G)

/-- The twist `g[S] = [S ∘ τ_g⁻¹]` of a representation (`group:matching-sums-simple-modules`). -/
def twistHom (ψ : G →* Matrix (Fin a) (Fin a) K) (h : H) : G →* Matrix (Fin a) (Fin a) K :=
  ψ.comp ((τ h)⁻¹ : MulAut G).toMonoidHom

@[simp]
theorem twistHom_apply (ψ : G →* Matrix (Fin a) (Fin a) K) (h : H) (q : G) :
    twistHom τ ψ h q = ψ ((τ h)⁻¹ q) := rfl

theorem twistHom_one (ψ : G →* Matrix (Fin a) (Fin a) K) : twistHom τ ψ 1 = ψ := by
  ext1 q
  simp

theorem twistHom_mul (ψ : G →* Matrix (Fin a) (Fin a) K) (h₁ h₂ : H) :
    twistHom τ ψ (h₁ * h₂) = twistHom τ (twistHom τ ψ h₂) h₁ := by
  ext1 q
  simp [_root_.mul_inv_rev, MulAut.mul_apply]

theorem twistHom_twist_inv (ψ : G →* Matrix (Fin a) (Fin a) K) (h : H) :
    twistHom τ (twistHom τ ψ h) h⁻¹ = ψ := by
  rw [← twistHom_mul, inv_mul_cancel, twistHom_one]

theorem simpleProj_twist {ψ : G →* Matrix (Fin a) (Fin a) K} {E : Matrix (Fin a) (Fin a) K}
    (hE : SimpleProj ψ E) (h : H) : SimpleProj (twistHom τ ψ h) E :=
  simpleProj_comp hE _ (MulEquiv.surjective _)

theorem isoSum_twist_iff {ψ₁ ψ₂ : G →* Matrix (Fin a) (Fin a) K} {E F : Matrix (Fin a) (Fin a) K}
    (h : H) : IsoSum (twistHom τ ψ₁ h) (twistHom τ ψ₂ h) E F ↔ IsoSum ψ₁ ψ₂ E F :=
  isoSum_comp_iff _ (MulEquiv.surjective _)

/-- A map from `S` to `θ' ∘ τ_h` is a map from `S ∘ τ_h⁻¹` to `θ'`. -/
theorem isoSum_comp_twist_iff {ψ θ' : G →* Matrix (Fin a) (Fin a) K}
    {E F : Matrix (Fin a) (Fin a) K} (h : H) :
    IsoSum ψ (θ'.comp (τ h).toMonoidHom) E F ↔ IsoSum (twistHom τ ψ h) θ' E F := by
  have h1 := isoSum_comp_iff (θ₁ := twistHom τ ψ h) (θ₂ := θ') (E := E) (F := F)
    (τ h).toMonoidHom (MulEquiv.surjective _)
  have h2 : (twistHom τ ψ h).comp (τ h).toMonoidHom = ψ := by
    ext1 q
    simp
  rwa [h2] at h1

end Twist

/-! ### The action on the representatives -/

section Act

variable {K : Type*} [Field K] {G : Type*} [Group G] {a : ℕ} {H : Type*} [Group H]
  {τ : H →* MulAut G} {N : ℕ} {ψ : Fin N → G →* Matrix (Fin a) (Fin a) K}
  {E : Fin N → Matrix (Fin a) (Fin a) K}
  (hE : ∀ k, SimpleProj (ψ k) (E k)) (hne : ∀ k l, k ≠ l → ¬ IsoSum (ψ k) (ψ l) (E k) (E l))
  (hcl : ∀ h k, ∃ k', IsoSum (twistHom τ (ψ k) h) (ψ k') (E k) (E k'))

/-- The representative of the twist `h S_k`. -/
noncomputable def actFn (h : H) (k : Fin N) : Fin N := Classical.choose (hcl h k)

theorem actFn_spec (h : H) (k : Fin N) :
    IsoSum (twistHom τ (ψ k) h) (ψ (actFn hcl h k)) (E k) (E (actFn hcl h k)) :=
  Classical.choose_spec (hcl h k)

include hE hne

theorem actFn_unique {h : H} {k k' : Fin N}
    (hk : IsoSum (twistHom τ (ψ k) h) (ψ k') (E k) (E k')) : k' = actFn hcl h k := by
  by_contra hne'
  exact hne _ _ hne' (isoSum_trans3 (hE k') (simpleProj_twist τ (hE k) h) (hE _)
    (isoSum_symm (simpleProj_twist τ (hE k) h) (hE k') hk) (actFn_spec hcl h k))

theorem actFn_one (k : Fin N) : actFn hcl 1 k = k :=
  (actFn_unique hE hne hcl (by rw [twistHom_one]; exact isoSum_refl (hE k))).symm

theorem actFn_mul (h₁ h₂ : H) (k : Fin N) :
    actFn hcl (h₁ * h₂) k = actFn hcl h₁ (actFn hcl h₂ k) := by
  refine (actFn_unique hE hne hcl ?_).symm
  rw [twistHom_mul]
  exact isoSum_trans3 (simpleProj_twist τ (simpleProj_twist τ (hE k) h₂) h₁)
    (simpleProj_twist τ (hE _) h₁) (hE _) ((isoSum_twist_iff τ h₁).2 (actFn_spec hcl h₂ k))
    (actFn_spec hcl h₁ _)

/-- **`H` permutes the representatives.** -/
noncomputable def actPerm : H →* Equiv.Perm (Fin N) where
  toFun h :=
    { toFun := actFn hcl h
      invFun := actFn hcl h⁻¹
      left_inv := fun k => by rw [← actFn_mul hE hne hcl, inv_mul_cancel, actFn_one hE hne hcl]
      right_inv := fun k => by rw [← actFn_mul hE hne hcl, mul_inv_cancel, actFn_one hE hne hcl] }
  map_one' := Equiv.ext fun k => actFn_one hE hne hcl k
  map_mul' h₁ h₂ := Equiv.ext fun k => actFn_mul hE hne hcl h₁ h₂ k

theorem actPerm_apply (h : H) (k : Fin N) : actPerm hE hne hcl h k = actFn hcl h k := rfl

/-- The permutation of `Λ = {1, …, N} × {1, …, b}` induced by `h`. -/
noncomputable def lamFun (b : ℕ) (h : H) : Equiv.Perm (Fin (N * b)) :=
  (finProdFinEquiv.symm.trans ((actPerm hE hne hcl h).prodCongr
    (Equiv.refl (Fin b)))).trans finProdFinEquiv

theorem lamFun_apply (b : ℕ) (h : H) (k : Fin N) (j : Fin b) :
    lamFun hE hne hcl b h (finProdFinEquiv (k, j)) = finProdFinEquiv (actFn hcl h k, j) := by
  simp [lamFun, actPerm_apply]

/-- **`H` acts on `Λ = {1, …, N} × {1, …, b}`** on the first coordinate, with `(k, j)` numbered
`k b + j`. -/
noncomputable def lamAct (b : ℕ) : H →* Equiv.Perm (Fin (N * b)) where
  toFun h := lamFun hE hne hcl b h
  map_one' := Equiv.ext fun i => by
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [lamFun_apply, actFn_one hE hne hcl]
    rfl
  map_mul' h₁ h₂ := Equiv.ext fun i => by
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [Equiv.Perm.mul_apply, lamFun_apply, lamFun_apply, lamFun_apply, actFn_mul hE hne hcl]

theorem lamAct_apply (b : ℕ) (h : H) (k : Fin N) (j : Fin b) :
    lamAct hE hne hcl b h (finProdFinEquiv (k, j)) = finProdFinEquiv (actFn hcl h k, j) :=
  lamFun_apply hE hne hcl b h k j

omit hE hne in
/-- **Closure under a generating set is closure under the group.** If the twists of the
representatives by the elements of `s` are represented and `s` generates `H`, the twists by all
of `H` are represented. -/
theorem closed_of_closure {s : Set H} (hs : Subgroup.closure s = ⊤)
    (hE : ∀ k, SimpleProj (ψ k) (E k)) (hne : ∀ k l, k ≠ l → ¬ IsoSum (ψ k) (ψ l) (E k) (E l))
    (hgen : ∀ h ∈ s, ∀ k, ∃ k', IsoSum (twistHom τ (ψ k) h) (ψ k') (E k) (E k')) :
    ∀ h k, ∃ k', IsoSum (twistHom τ (ψ k) h) (ψ k') (E k) (E k') := by
  intro h
  have hmem : h ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top h
  induction hmem using Subgroup.closure_induction with
  | mem h hh => exact hgen h hh
  | one => exact fun k => ⟨k, by rw [twistHom_one]; exact isoSum_refl (hE k)⟩
  | mul h₁ h₂ _ _ ih₁ ih₂ =>
    intro k
    obtain ⟨k₂, hk₂⟩ := ih₂ k
    obtain ⟨k₃, hk₃⟩ := ih₁ k₂
    refine ⟨k₃, ?_⟩
    rw [twistHom_mul]
    exact isoSum_trans3 (simpleProj_twist τ (simpleProj_twist τ (hE k) h₂) h₁)
      (simpleProj_twist τ (hE _) h₁) (hE _) ((isoSum_twist_iff τ h₁).2 hk₂) hk₃
  | inv h _ ih =>
    choose f hf using ih
    have hinj : Function.Injective f := by
      intro k₁ k₂ heq
      by_contra hne'
      apply hne _ _ hne'
      have h12 : IsoSum (twistHom τ (ψ k₁) h) (twistHom τ (ψ k₂) h) (E k₁) (E k₂) := by
        have := hf k₂
        rw [← heq] at this
        exact isoSum_trans3 (simpleProj_twist τ (hE k₁) h) (hE _) (simpleProj_twist τ (hE k₂) h)
          (hf k₁) (isoSum_symm (simpleProj_twist τ (hE k₂) h) (hE _) this)
      exact (isoSum_twist_iff τ h).1 h12
    intro k
    obtain ⟨k₀, hk₀⟩ := (Finite.injective_iff_surjective.1 hinj) k
    refine ⟨k₀, ?_⟩
    have h1 := (isoSum_twist_iff τ h⁻¹).2 (hf k₀)
    rw [hk₀, twistHom_twist_inv] at h1
    exact isoSum_symm (hE k₀) (simpleProj_twist τ (hE k) h⁻¹) h1

end Act

/-! ### Multiplicities -/

section Mult

variable {K : Type*} [Field K] {G : Type*} [Group G] {a : ℕ}

open Classical in
/-- The multiplicity of the type of `(ψ, E)` among the summands `e` of `θ`. -/
noncomputable def multF (ψ θ : G →* Matrix (Fin a) (Fin a) K) (E : Matrix (Fin a) (Fin a) K)
    {n : ℕ} (e : Fin n → Matrix (Fin a) (Fin a) K) : ℕ :=
  (Finset.univ.filter fun i => IsoSum ψ θ E (e i)).card

theorem multF_le (ψ θ : G →* Matrix (Fin a) (Fin a) K) (E : Matrix (Fin a) (Fin a) K) {n : ℕ}
    (e : Fin n → Matrix (Fin a) (Fin a) K) : multF ψ θ E e ≤ n := by
  classical
  exact (Finset.card_filter_le _ _).trans (by simp)

variable {H : Type*} [Group H] {τ : H →* MulAut G} {N : ℕ}
  {ψ : Fin N → G →* Matrix (Fin a) (Fin a) K} {E : Fin N → Matrix (Fin a) (Fin a) K}
  (hE : ∀ k, SimpleProj (ψ k) (E k)) (hne : ∀ k l, k ≠ l → ¬ IsoSum (ψ k) (ψ l) (E k) (E l))
  (hcl : ∀ h k, ∃ k', IsoSum (twistHom τ (ψ k) h) (ψ k') (E k) (E k'))
include hE hne

omit hne in
open Classical in
/-- The multiplicity of `S_k` in `θ' ∘ τ_h` is that of `h S_k` in `θ'`. -/
theorem multF_comp (θ' : G →* Matrix (Fin a) (Fin a) K) {n : ℕ}
    {f : Fin n → Matrix (Fin a) (Fin a) K} (hf : Idem θ' f) (h : H) (k : Fin N) :
    multF (ψ k) (θ'.comp (τ h).toMonoidHom) (E k) f =
      multF (ψ (actFn hcl h k)) θ' (E (actFn hcl h k)) f := by
  unfold multF
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [isoSum_comp_twist_iff]
  have hS := simpleProj_twist τ (hE k) h
  have hsp := actFn_spec hcl h k
  exact ⟨fun hj => isoSum_trans3 (hE _) hS (hf.simpleProj j) (isoSum_symm hS (hE _) hsp) hj,
    fun hj => isoSum_trans3 hS (hE _) (hf.simpleProj j) hsp hj⟩

omit hne in
open Classical in
/-- **Matching multiplicities** (`group:matching-sums-simple-modules`). If every summand type of `θ` is among the
representatives, a twist of `θ` by `h` is isomorphic to `θ'` exactly when the multiplicities of
`S_k` in `θ` and of `h S_k` in `θ'` agree for all `k`. -/
theorem compat_iff_mult (θ θ' : G →* Matrix (Fin a) (Fin a) K) {n₁ n₂ : ℕ}
    {e : Fin n₁ → Matrix (Fin a) (Fin a) K} {f : Fin n₂ → Matrix (Fin a) (Fin a) K}
    (he : Idem θ e) (hf : Idem θ' f) (hcov : ∀ i, ∃ k, IsoSum (ψ k) θ (E k) (e i)) (h : H) :
    (∃ α : GL (Fin a) K, ∀ q, α.val * θ q = θ' (τ h q) * α.val) ↔
      ∀ k, multF (ψ k) θ (E k) e = multF (ψ (actFn hcl h k)) θ' (E (actFn hcl h k)) f := by
  have hf₂ : Idem (θ'.comp (τ h).toMonoidHom) f := idem_comp hf _ (MulEquiv.surjective _)
  constructor
  · rintro ⟨α, hα⟩ k
    rw [← multF_comp hE hcl θ' hf h k]
    exact card_isoSum_eq (hE k) he hf₂ α hα
  · intro hm
    obtain ⟨α, hα⟩ := exists_iso_of_card_le he hf₂ (fun i => by
      obtain ⟨k, hk⟩ := hcov i
      have h1 : (Finset.univ.filter fun l => IsoSum θ θ (e i) (e l)).card =
          multF (ψ k) θ (E k) e := by
        unfold multF
        congr 1
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hl => isoSum_trans3 (hE k) (he.simpleProj i) (he.simpleProj l) hk hl,
          fun hl => isoSum_trans3 (he.simpleProj i) (hE k) (he.simpleProj l)
            (isoSum_symm (hE k) (he.simpleProj i) hk) hl⟩
      have h2 : (Finset.univ.filter fun j => IsoSum θ (θ'.comp (τ h).toMonoidHom) (e i)
          (f j)).card = multF (ψ k) (θ'.comp (τ h).toMonoidHom) (E k) f := by
        unfold multF
        congr 1
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hj => isoSum_trans3 (hE k) (he.simpleProj i) (hf₂.simpleProj j) hk hj,
          fun hj => isoSum_trans3 (he.simpleProj i) (hE k) (hf₂.simpleProj j)
            (isoSum_symm (hE k) (he.simpleProj i) hk) hj⟩
      rw [h1, h2, multF_comp hE hcl θ' hf h k, hm k])
    exact ⟨α, hα⟩

open Classical in
/-- The types occurring in `θ` number at most its summands. -/
theorem card_mult_pos_le (θ : G →* Matrix (Fin a) (Fin a) K) {n : ℕ}
    {e : Fin n → Matrix (Fin a) (Fin a) K} (he : Idem θ e) :
    (Finset.univ.filter fun k => 0 < multF (ψ k) θ (E k) e).card ≤ n := by
  have hex : ∀ k, 0 < multF (ψ k) θ (E k) e → ∃ i, IsoSum (ψ k) θ (E k) (e i) := by
    intro k hk
    obtain ⟨i, hi⟩ := Finset.card_pos.1 hk
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  refine (Finset.card_le_card_of_injOn (fun k => if hk : 0 < multF (ψ k) θ (E k) e then
      ((Classical.choose (hex k hk) : Fin n) : ℕ) else 0) (t := Finset.range n) ?_ ?_).trans
    (by simp)
  · intro k hk
    have hk' : 0 < multF (ψ k) θ (E k) e := (Finset.mem_filter.1 hk).2
    simp only [hk', dite_true, Finset.coe_range, Set.mem_Iio]
    exact (Classical.choose (hex k hk')).2
  · intro k₁ hk₁ k₂ hk₂ heq
    have h₁ : 0 < multF (ψ k₁) θ (E k₁) e := (Finset.mem_filter.1 hk₁).2
    have h₂ : 0 < multF (ψ k₂) θ (E k₂) e := (Finset.mem_filter.1 hk₂).2
    simp only [h₁, h₂, dite_true] at heq
    have hi := Fin.ext heq
    have s₁ := Classical.choose_spec (hex k₁ h₁)
    have s₂ := Classical.choose_spec (hex k₂ h₂)
    rw [hi] at s₁
    by_contra hk
    exact hne _ _ hk (isoSum_trans3 (hE k₁) (he.simpleProj _) (hE k₂) s₁
      (isoSum_symm (hE k₂) (he.simpleProj _) s₂))

open Classical in
/-- If the multiplicities match along `h`, the two modules have equally many types. -/
theorem card_mult_pos_eq (θ θ' : G →* Matrix (Fin a) (Fin a) K) {n₁ n₂ : ℕ}
    (e : Fin n₁ → Matrix (Fin a) (Fin a) K) (f : Fin n₂ → Matrix (Fin a) (Fin a) K) (h : H)
    (hm : ∀ k, multF (ψ k) θ (E k) e = multF (ψ (actFn hcl h k)) θ' (E (actFn hcl h k)) f) :
    (Finset.univ.filter fun k => 0 < multF (ψ k) θ (E k) e).card =
      (Finset.univ.filter fun k => 0 < multF (ψ k) θ' (E k) f).card := by
  refine Finset.card_bij (fun k _ => actFn hcl h k) (fun k hk => ?_) (fun k₁ _ k₂ _ heq => ?_)
    (fun k' hk' => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rwa [← hm k]
  · exact (actPerm hE hne hcl h).injective heq
  · refine ⟨actFn hcl h⁻¹ k', ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk' ⊢
      rw [hm, ← actFn_mul hE hne hcl, mul_inv_cancel, actFn_one hE hne hcl]
      exact hk'
    · rw [← actFn_mul hE hne hcl, mul_inv_cancel, actFn_one hE hne hcl]

end Mult

end GroupIso.GroupIsoSec.ModAlg2
