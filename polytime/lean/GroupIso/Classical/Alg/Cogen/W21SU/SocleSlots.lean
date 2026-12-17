import GroupIso.Classical.Alg.Cogen.W21SU.SocleChain
import GroupIso.Classical.Alg.Cogen.W21SU.SqNontriv
import GroupIso.Classical.Alg.Cogen.W21SU.AdjSlot
import GroupIso.Classical.C2BA.SpSymLevi

/-!
# The composition factors of the slots of the standard model, for `SU`

A helper for `W21CogenSU.su_std_socle` (`family:combined-characteristic-two-action`, `family:binary-images`; `family:gl-square`, `family:general-linear-symplectic-unitary-tensor-squares`, the socles `Λ² V` and `Γ/A ≅ V^{[1]}` of `family:su-square`; `family:adjoint-modules`, the simple socle of the adjoint chain, `family:binary-adjoint`; `family:binary-images`, the
twisted products and the relative twist `f`), namespace `GroupIso.W21CogenSU`.

Let `ρ : G → GL_n(K)` map onto a stable special unitary group `SU(σ, H)` in characteristic two,
`|K| = 2^e`, `e = 2f`. Each slot of the standard model has a `K`-filtration all of whose factors are
good (`SocleGen.lean`):

* the square slot `0`, `T = V ⊗ V` (`X ↦ g X gᵀ`): `0 ⊂ A ⊂ Γ ⊂ T` with `A = im(1 + τ) = Λ² V`,
  `Γ = ker(1 + τ)`. The factors are `K`-simple (`family_su_square`, `sqX_injective_models`: every
  nonzero invariant subspace contains `A`, every one above `A` contains `Γ`); `A` is a submodule,
  `T/Γ` embeds into `A` through `1 + τ`, and `Γ/A ≅ V^{[1]}` is an image of the natural module
  through `v ↦ diag(v_a²)` (`goodFac_slot0`);
* the twisted slots `j ≢ 0 (mod f)`: absolutely irreducible (`slotRepK_full`), so simple
  submodules (`goodFac_slotTw`);
* the adjoint slot `f`, the conjugation module `End_K(V)` (`slotRep_conj`): `0 ⊂ M₀ ∩ K I ⊂ M₀ ⊂
  End_K(V)` with `M₀` the trace-zero matrices; the outer factors are trivial and `M₀/(M₀ ∩ K I)` is
  absolutely irreducible (`Cited.guralnickTiep05_adjoint_absIrred`), with denominator fixed
  (`goodFac_slotAdj`).

`goodFac_std_su` assembles the slots: every simple subquotient of the standard model without type
images embeds into `E/E^G`.

All proved; the cited inputs are those of `family_su_square` and
`Cited.guralnickTiep05_adjoint_absIrred`.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

section Gen

variable {k G W W' : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] [AddCommGroup W']
  [Module k W']

/-- **An absolutely irreducible subquotient is simple.** -/
theorem isSimpleSubquot_of_absIrred {ρ : Representation k G W} {N P : Submodule k W}
    (h : Cited.IsAbsIrredSubquot ρ N P) : IsSimpleSubquot ρ N P := by
  obtain ⟨hlt, hN, hP, hφ⟩ := h
  refine ⟨hlt, hN, hP, fun X hPX hXN hX => ?_⟩
  by_cases hXP : X ≤ P
  · exact Or.inl (le_antisymm hXP hPX)
  · right
    obtain ⟨x, hxX, hxP⟩ := IsConcreteLE.not_le_iff_exists.1 hXP
    refine le_antisymm hXN fun y hy => ?_
    obtain ⟨ℓ, hℓx, hℓP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hxP inferInstance
    have hℓ0 : ∀ z ∈ P, ℓ z = 0 := fun z hz => by
      have : ℓ z ∈ P.map ℓ := ⟨z, hz, rfl⟩
      rw [hℓP] at this
      exact (Submodule.mem_bot k).1 this
    set φ : Module.End k W := (ℓ x)⁻¹ • LinearMap.smulRight ℓ y
    have hφ' : ∀ z, φ z = ((ℓ x)⁻¹ * ℓ z) • y := fun z => by
      simp [φ, mul_smul]
    have hφx : φ x = y := by rw [hφ', inv_mul_cancel₀ hℓx, one_smul]
    obtain ⟨a, ha, hax⟩ := hφ φ (fun z _ => by rw [hφ']; exact N.smul_mem _ hy)
      (fun z hz => by rw [hφ', hℓ0 z hz, mul_zero, zero_smul]; exact P.zero_mem)
    have key : ∀ ψ ∈ envAlg ρ, ψ x ∈ X := by
      intro ψ hψ
      induction hψ using Submodule.span_induction with
      | mem ψ hψ => obtain ⟨g, rfl⟩ := hψ; exact hX g x hxX
      | zero => simp
      | add a b _ _ ha hb => rw [LinearMap.add_apply]; exact X.add_mem ha hb
      | smul r a _ ha => rw [LinearMap.smul_apply]; exact X.smul_mem r ha
    have h1 := hax x (hXN hxX)
    rw [hφx] at h1
    have := X.sub_mem (key a ha) (hPX h1)
    rwa [sub_sub_cancel] at this

/-- **Simple subquotients are carried along equivariant linear isomorphisms.** -/
theorem isSimpleSubquot_map_equiv {ρ : Representation k G W} {ρ' : Representation k G W'}
    (Φ : W ≃ₗ[k] W') (hΦ : ∀ g x, Φ (ρ g x) = ρ' g (Φ x)) {N P : Submodule k W}
    (hs : IsSimpleSubquot ρ N P) :
    IsSimpleSubquot ρ' (N.map (Φ : W →ₗ[k] W')) (P.map (Φ : W →ₗ[k] W')) := by
  refine ⟨(Submodule.orderIsoMapComap Φ).strictMono hs.le, ?_, ?_, fun X hPX hXN hX => ?_⟩
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨ρ g x, hs.invN g x hx, hΦ g x⟩
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨ρ g x, hs.invP g x hx, hΦ g x⟩
  · have hmc : (X.comap (Φ : W →ₗ[k] W')).map (Φ : W →ₗ[k] W') = X :=
      Submodule.map_comap_eq_of_surjective Φ.surjective X
    have h1 : P ≤ X.comap (Φ : W →ₗ[k] W') := fun x hx => hPX ⟨x, hx, rfl⟩
    have h2 : X.comap (Φ : W →ₗ[k] W') ≤ N := by
      intro x hx
      obtain ⟨y, hy, hyx⟩ := hXN hx
      rw [Φ.injective hyx] at hy
      exact hy
    have h3 : ∀ g, ∀ x ∈ X.comap (Φ : W →ₗ[k] W'), ρ g x ∈ X.comap (Φ : W →ₗ[k] W') := by
      intro g x hx
      change Φ (ρ g x) ∈ X
      rw [hΦ]
      exact hX g _ hx
    rcases hs.simple _ h1 h2 h3 with h | h
    · left
      rw [← hmc, h]
    · right
      rw [← hmc, h]

end Gen

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} {σ : K ≃+* K}
  {H : Matrix (Fin n) (Fin n) K} {G : Type} [Group G]

local notation "UF" => ClForm.unitary σ H

variable (ρ : G →* GL (Fin n) K)

/-! ### The square slot -/

omit [Fintype K] in
theorem slotRepK_zero_apply (g : G) (Y : Matrix (Fin n) (Fin n) K) :
    slotRepK ρ 0 g Y =
      (ρ g : Matrix (Fin n) (Fin n) K) * Y * (ρ g : Matrix (Fin n) (Fin n) K)ᵀ := by
  change (ρ g : Matrix (Fin n) (Fin n) K) * Y *
      ((twistHom 2 n 0 (ρ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
  rw [W20CogenSL.twistHom_zero]

omit [Fintype K] in
theorem sqX_slot0 (g : G) (Y : Matrix (Fin n) (Fin n) K) :
    sqX (slotRepK ρ 0 g Y) = slotRepK ρ 0 g (sqX Y) := by
  rw [slotRepK_zero_apply, slotRepK_zero_apply]
  change _ + _ = _ * (Y + Yᵀ) * _
  simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- The socles of the square slot (`family_su_square`, `sqX_injective_models`). -/
theorem slot0_socles (hV : (UF).Valid) (hS : (UF).Stable) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) :
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, slotRepK ρ 0 g x ∈ X) →
      X ≠ ⊥ → altSub ≤ X) ∧
    (∀ X : Submodule K (Matrix (Fin n) (Fin n) K), (∀ g, ∀ x ∈ X, slotRepK ρ 0 g x ∈ X) →
      altSub < X → symSub ≤ X) := by
  have hn : 64 ≤ n := hS.1
  have hU : ∀ X : Submodule K (Matrix (Fin n) (Fin n) K),
      (∀ g, ∀ x ∈ X, slotRepK ρ 0 g x ∈ X) → ∀ u : uG σ H, ∀ x ∈ X, sqRep (uG σ H) u x ∈ X := by
    intro X hX
    refine uInv_of_suInv hV hS X fun g x hx => ?_
    obtain ⟨g', hg'⟩ := hρs g g.2
    have := hX g' x hx
    rw [slotRepK_zero_apply, hg'] at this
    rw [clPairRep_sq_apply]
    exact this
  have henv := (family_su_square σ H hV hS).1
  obtain ⟨-, -, -, -, h5, h6⟩ := sqX_injective_models (sqRep (uG σ H)) (by omega) henv
  exact ⟨fun X hX hX0 => h5 X (hU X hX) hX0, fun X hX hlt => h6 X (hU X hX) hlt⟩

omit [Fintype K] in
theorem altSub_inv : ∀ g, ∀ x ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)),
    slotRepK ρ 0 g x ∈ altSub := by
  rintro g _ ⟨y, rfl⟩
  exact ⟨slotRepK ρ 0 g y, sqX_slot0 ρ g y⟩

omit [Fintype K] in
theorem symSub_inv : ∀ g, ∀ x ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)),
    slotRepK ρ 0 g x ∈ symSub := by
  intro g x hx
  change sqX (slotRepK ρ 0 g x) = 0
  rw [sqX_slot0, show sqX x = 0 from hx, map_zero]

omit [Fintype K] in
theorem altSub_le_symSub : (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) ≤ symSub := by
  rintro _ ⟨y, rfl⟩
  change sqX (sqX y) = 0
  change (y + yᵀ) + (y + yᵀ)ᵀ = 0
  ext i j
  simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply]
  rw [add_comm (y j i) (y i j), CharTwo.add_self_eq_zero]

omit [Fintype K] in
theorem mem_symSub_iff {Y : Matrix (Fin n) (Fin n) K} : Y ∈ (symSub : Submodule K _) ↔ Yᵀ = Y := by
  change Y + Yᵀ = 0 ↔ _
  constructor
  · intro h
    ext i j
    have := congrFun (congrFun h i) j
    rw [Matrix.add_apply, Matrix.zero_apply, CharTwo.add_eq_zero] at this
    exact this.symm
  · intro h
    rw [h]
    ext i j
    rw [Matrix.add_apply, Matrix.zero_apply, CharTwo.add_self_eq_zero]

omit [Fintype K] in
theorem single_not_mem_symSub (hn : 2 ≤ n) :
    Matrix.single (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (1 : K) ∉ (symSub : Submodule K _) := by
  rw [mem_symSub_iff]
  intro h
  have := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
  simp [Matrix.transpose_apply] at this

/-- The three factors of the square slot are `K`-simple. -/
theorem slot0_simple (hV : (UF).Valid) (hS : (UF).Stable) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) :
    IsSimpleSubquot (slotRepK ρ 0) altSub ⊥ ∧ IsSimpleSubquot (slotRepK ρ 0) symSub altSub ∧
      IsSimpleSubquot (slotRepK ρ 0) ⊤ symSub := by
  have hn : 64 ≤ n := hS.1
  obtain ⟨h5, h6⟩ := slot0_socles ρ hV hS hρs
  have hbot : ∀ g, ∀ x ∈ (⊥ : Submodule K (Matrix (Fin n) (Fin n) K)),
      slotRepK ρ 0 g x ∈ (⊥ : Submodule K (Matrix (Fin n) (Fin n) K)) :=
    fun g x hx => by rw [(Submodule.mem_bot K).1 hx, map_zero]; exact Submodule.zero_mem _
  set E01 : Matrix (Fin n) (Fin n) K :=
    Matrix.single (⟨0, by omega⟩ : Fin n) (⟨1, by omega⟩ : Fin n) (1 : K)
  have hE01 := single_not_mem_symSub (K := K) (n := n) (by omega)
  refine ⟨⟨bot_lt_iff_ne_bot.2 fun h => ?_, altSub_inv ρ, hbot, fun X _ hX2 hX => ?_⟩,
    ⟨lt_of_le_of_ne altSub_le_symSub fun h => ?_, symSub_inv ρ, altSub_inv ρ,
      fun X hX1 hX2 hX => ?_⟩,
    ⟨lt_of_le_of_ne le_top fun h => hE01 (h ▸ Submodule.mem_top), fun _ _ _ => Submodule.mem_top,
      symSub_inv ρ, fun X hX1 _ hX => ?_⟩⟩
  · -- `A ≠ 0`
    have h1 : sqX E01 ∈ (altSub : Submodule K _) := LinearMap.mem_range_self _ _
    rw [h, Submodule.mem_bot] at h1
    exact hE01 h1
  · by_cases h0 : X = ⊥
    · exact Or.inl h0
    · exact Or.inr (le_antisymm hX2 (h5 X hX h0))
  · -- `A ≠ Γ`: the identity is symmetric with nonzero diagonal
    have h1 : (1 : Matrix (Fin n) (Fin n) K) ∈ (symSub : Submodule K _) := by
      rw [mem_symSub_iff, Matrix.transpose_one]
    rw [← h] at h1
    have := altSub_diag h1 ⟨0, by omega⟩
    simp at this
  · rcases eq_or_lt_of_le hX1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (le_antisymm hX2 (h6 X hX h))
  · -- above `Γ`, through `1 + τ`
    have hXi : ∀ g, ∀ y ∈ X.map sqX, slotRepK ρ 0 g y ∈ X.map sqX := by
      rintro g _ ⟨y, hy, rfl⟩
      exact ⟨slotRepK ρ 0 g y, hX g y hy, sqX_slot0 ρ g y⟩
    by_cases h0 : X.map sqX = ⊥
    · left
      refine le_antisymm (fun x hx => ?_) hX1
      have : sqX x ∈ X.map sqX := ⟨x, hx, rfl⟩
      rw [h0, Submodule.mem_bot] at this
      exact this
    · right
      refine eq_top_iff.2 fun Y _ => ?_
      obtain ⟨x, hx, hxY⟩ := h5 _ hXi h0 (LinearMap.mem_range_self sqX Y)
      have hk : Y - x ∈ (symSub : Submodule K _) := by
        change sqX (Y - x) = 0
        rw [map_sub, hxY, sub_self]
      have := X.add_mem (hX1 hk) hx
      rwa [sub_add_cancel] at this

/-- `v ↦ diag(v_a²)`, the natural module onto `Γ/A ≅ V^{[1]}`. -/
noncomputable def diagSq : (Fin n → K) →+ Matrix (Fin n) (Fin n) K where
  toFun v := Matrix.diagonal fun a => v a ^ 2
  map_zero' := by simp
  map_add' v w := by
    rw [Matrix.diagonal_add]
    congr 1
    funext a
    exact add_pow_char (v a) (w a) 2

omit [Fintype K] in
theorem diagSq_apply (v : Fin n → K) : diagSq v = Matrix.diagonal fun a => v a ^ 2 := rfl

omit [Fintype K] in
theorem mem_altSub_of {Y : Matrix (Fin n) (Fin n) K} (h1 : Yᵀ = Y) (h2 : ∀ a, Y a a = 0) :
    Y ∈ (altSub : Submodule K _) :=
  (P6bC2BA.mem_altSub_iff Y).2 ⟨h1, h2⟩

omit [Fintype K] in
theorem diagSq_eq (g : G) (v : Fin n → K) :
    diagSq ((ρ g : Matrix (Fin n) (Fin n) K) *ᵥ v) - slotRepK ρ 0 g (diagSq v) ∈
      (altSub : Submodule K _) := by
  rw [slotRepK_zero_apply, diagSq_apply, diagSq_apply]
  refine mem_altSub_of ?_ fun a => ?_
  · rw [Matrix.transpose_sub, Matrix.diagonal_transpose, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · rw [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      sum_pow_char, sub_eq_zero]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring

omit [Fintype K] in
theorem diagSq_mem (v : Fin n → K) :
    diagSq v ∈ (symSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  rw [mem_symSub_iff, diagSq_apply, Matrix.diagonal_transpose]

theorem diagSq_surj (c : Matrix (Fin n) (Fin n) K) (hc : c ∈ (symSub : Submodule K _)) :
    ∃ v, diagSq v - c ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  have hs := surjective_frobenius K 2
  choose r hr using fun a : Fin n => hs (c a a)
  refine ⟨r, mem_altSub_of ?_ fun a => ?_⟩
  · rw [Matrix.transpose_sub, diagSq_apply, Matrix.diagonal_transpose, (mem_symSub_iff.1 hc)]
  · rw [Matrix.sub_apply, diagSq_apply, Matrix.diagonal_apply_eq, ← frobenius_def, hr, sub_self]

/-- **The square slot is good.** -/
theorem goodFac_slot0 (hV : (UF).Valid) (hS : (UF).Stable) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x)
    {e : ℕ} (he : 0 < e) :
    GoodFac ρ (stdRep 2 ρ e) (blk 0 ⊤).toAddSubgroup (blk 0 ⊥).toAddSubgroup := by
  obtain ⟨hA, hΓ, hT⟩ := slot0_simple ρ hV hS hρs
  have hbotQ : (⊥ : AddSubgroup (Matrix (Fin n) (Fin n) K)) ≤ fixedSub (slotRep ρ 0) :=
    fun x hx g => by rw [(AddSubgroup.mem_bot).1 hx, map_zero]
  -- `T/Γ` embeds into `A` through `1 + τ`
  have hembT : EmbedsAdd (slotRep ρ 0) (⊤ : Submodule K (Matrix (Fin n) (Fin n) K)).toAddSubgroup
      (symSub : Submodule K _).toAddSubgroup (slotRep ρ 0) ⊤ ⊥ := by
    refine ⟨sqX.toAddMonoidHom, fun _ _ => AddSubgroup.mem_top _, fun x _ hx => ?_,
      fun x hx => ?_, fun g x _ => ?_⟩
    · exact (AddSubgroup.mem_bot).1 hx
    · exact (AddSubgroup.mem_bot).2 hx
    · rw [AddSubgroup.mem_bot]
      change sqX (slotRepK ρ 0 g x) - slotRepK ρ 0 g (sqX x) = 0
      rw [sqX_slot0, sub_self]
  have h1 : GoodFac ρ (stdRep 2 ρ e) (blk 0 ⊤).toAddSubgroup (blk 0 symSub).toAddSubgroup :=
    goodFac_blk_embed ρ he hT hembT hbotQ
  have h2 : GoodFac ρ (stdRep 2 ρ e) (blk 0 symSub).toAddSubgroup (blk 0 altSub).toAddSubgroup :=
    goodFac_blk_nat ρ he hΓ diagSq diagSq_mem (diagSq_eq ρ) diagSq_surj
  have h3 : GoodFac ρ (stdRep 2 ρ e) (blk 0 altSub).toAddSubgroup (blk 0 ⊥).toAddSubgroup :=
    goodFac_blk_embed ρ he hA (embedsAdd_self _ _ _) (fun x hx g => by
      rw [(Submodule.mem_bot K).1 hx, map_zero])
  exact goodFac_trans ρ (blk_isInv ρ (symSub_inv ρ)) h1
    (goodFac_trans ρ (blk_isInv ρ (altSub_inv ρ)) h2 h3)

/-! ### The twisted slots -/

/-- **A twisted slot is good.** -/
theorem goodFac_slotTw (hV : (UF).Valid) (hS : (UF).Stable) (hρ : ∀ g, ρ g ∈ suG σ H)
    (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x) {e f : ℕ} (he : Fintype.card K = 2 ^ e)
    (hef : e = 2 * f) {j : ℕ} (hj : j < e) (hjf : j % f ≠ 0) :
    GoodFac ρ (stdRep 2 ρ e) (blk j ⊤).toAddSubgroup (blk j ⊥).toAddSubgroup := by
  have hn : 64 ≤ n := hS.1
  have hfull := slotRepK_full ρ hV hS hρ hρs he hef hjf
  have hs : IsSimpleSubquot (slotRepK ρ j) ⊤ ⊥ := ⟨bot_lt_iff_ne_bot.2 fun h => by
      have : (1 : Matrix (Fin n) (Fin n) K) ∈ (⊥ : Submodule K _) := h ▸ Submodule.mem_top
      rw [Submodule.mem_bot] at this
      exact one_ne_zero (congrFun (congrFun this ⟨0, by omega⟩) ⟨0, by omega⟩),
    fun _ _ _ => Submodule.mem_top,
    fun g x hx => by rw [(Submodule.mem_bot K).1 hx, map_zero]; exact Submodule.zero_mem _,
    fun X _ _ hX => W20CogenSL.inv_eq_bot_or_top hfull X hX⟩
  exact goodFac_blk_embed ρ hj hs (embedsAdd_self _ _ _) (fun x hx g => by
    rw [(Submodule.mem_bot K).1 hx, map_zero])

/-! ### The adjoint slot -/

variable (hρ : ∀ g, ρ g ∈ suG σ H)

omit [Fintype K] in
theorem conjK_scalar (g : G) (c : K) :
    conjK ρ hρ g (c • (1 : Matrix (Fin n) (Fin n) K)) = c • 1 := by
  rw [conjK_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    ← Units.val_mul, mul_inv_cancel, Units.val_one]

omit [Fintype K] in
theorem conjK_trace (g : G) (X : Matrix (Fin n) (Fin n) K) :
    Matrix.trace (conjK ρ hρ g X) = Matrix.trace X := by
  rw [conjK_apply, Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

include hρ in
/-- **The adjoint slot is good.** -/
theorem goodFac_slotAdj (hV : (UF).Valid) (hS : (UF).Stable) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x)
    {e : ℕ} (he : Fintype.card K = 2 ^ e) :
    GoodFac ρ (stdRep 2 ρ e) (blk (e / 2) ⊤).toAddSubgroup (blk (e / 2) ⊥).toAddSubgroup := by
  obtain ⟨f, hef, hf1, -, hσf⟩ := unitary_data hV he
  have hfe : e / 2 < e := by omega
  have hHu : IsUnit H.det := hV.2.2.2
  -- the conjugation model `X ↦ X H⁻¹`
  let Φ : Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K :=
    { toFun := fun X => X * H⁻¹
      invFun := fun Y => Y * H
      left_inv := fun X => by
        simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHu, Matrix.mul_one]
      right_inv := fun Y => by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHu, Matrix.mul_one]
      map_add' := fun X Y => Matrix.add_mul _ _ _
      map_smul' := fun c X => Matrix.smul_mul _ _ _ }
  have hΦ : ∀ g X, Φ (conjK ρ hρ g X) = slotRepK ρ (e / 2) g (Φ X) := fun g X =>
    (slotRep_conj ρ hρ hV hef hσf g X).symm
  have hΦs : ∀ g Y, slotRepK ρ (e / 2) g Y = Φ (conjK ρ hρ g (Φ.symm Y)) := fun g Y => by
    rw [hΦ, LinearEquiv.apply_symm_apply]
  -- the simple middle factor
  have hGT := isSimpleSubquot_comp (toD ρ hρ) (toD_surj ρ hρ hρs)
    (isSimpleSubquot_of_absIrred
      (Cited.guralnickTiep05_adjoint_absIrred (p := 2) (UF) hV hS (Or.inr ⟨σ, H, rfl⟩) 0 false))
  have hs := isSimpleSubquot_map_equiv Φ hΦ hGT
  set S₁ := (Cited.traceZeroSub : Submodule K (Matrix (Fin n) (Fin n) K)).map
    (Φ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K) with hS₁
  set S₀ := (Cited.traceZeroSub ⊓ Cited.scalarLine :
    Submodule K (Matrix (Fin n) (Fin n) K)).map
    (Φ : Matrix (Fin n) (Fin n) K →ₗ[K] Matrix (Fin n) (Fin n) K) with hS₀
  have hS₀fix : ∀ y ∈ S₀, ∀ g, slotRepK ρ (e / 2) g y = y := by
    rintro _ ⟨x, ⟨-, hx⟩, rfl⟩ g
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    change slotRepK ρ (e / 2) g (Φ (c • 1)) = Φ (c • 1)
    rw [← hΦ, conjK_scalar]
  have h1 : GoodFac ρ (stdRep 2 ρ e) (blk (e / 2) ⊤).toAddSubgroup
      (blk (e / 2) S₁).toAddSubgroup := by
    refine goodFac_blk_triv ρ fun Y _ g => ?_
    refine ⟨conjK ρ hρ g (Φ.symm Y) - Φ.symm Y, ?_, ?_⟩
    · change Matrix.trace (conjK ρ hρ g (Φ.symm Y) - Φ.symm Y) = 0
      rw [Matrix.trace_sub, conjK_trace, sub_self]
    · change Φ (conjK ρ hρ g (Φ.symm Y) - Φ.symm Y) = _
      rw [map_sub, LinearEquiv.apply_symm_apply, ← hΦs]
  have h2 : GoodFac ρ (stdRep 2 ρ e) (blk (e / 2) S₁).toAddSubgroup
      (blk (e / 2) S₀).toAddSubgroup :=
    goodFac_blk_embed ρ hfe hs (embedsAdd_self _ _ _) fun y hy g => hS₀fix y hy g
  have h3 : GoodFac ρ (stdRep 2 ρ e) (blk (e / 2) S₀).toAddSubgroup
      (blk (e / 2) ⊥).toAddSubgroup := by
    refine goodFac_blk_triv ρ fun y hy g => ?_
    rw [hS₀fix y hy g, sub_self]
    exact Submodule.zero_mem _
  exact goodFac_trans ρ (blk_isInv ρ hs.invN) h1 (goodFac_trans ρ (blk_isInv ρ hs.invP) h2 h3)

/-! ### Assembly -/

include hρ in
/-- **Every simple subquotient of the standard model without type images embeds into `E/E^G`**,
for `SU` in characteristic two. -/
theorem goodFac_std_su (hV : (UF).Valid) (hS : (UF).Stable) (hρs : ∀ x ∈ suG σ H, ∃ g, ρ g = x)
    {e : ℕ} (he : Fintype.card K = 2 ^ e) :
    ∀ X₁ X₀ : AddSubgroup (Fin e → Matrix (Fin n) (Fin n) K),
      IsSimpleAdd (stdRep 2 ρ e) X₁ X₀ → StdNoType ρ (stdRep 2 ρ e) X₁ X₀ →
        EmbedsAdd (stdRep 2 ρ e) X₁ X₀ (stdRep 2 ρ e) ⊤ (fixedSub (stdRep 2 ρ e)) := by
  obtain ⟨f, hef, hf1, -, -⟩ := unitary_data hV he
  refine goodFac_std ρ fun m hm => ?_
  rcases Nat.eq_zero_or_pos m with h0 | hpos
  · subst h0
    exact goodFac_slot0 ρ hV hS hρs hm
  · by_cases hmf : m = e / 2
    · subst hmf
      exact goodFac_slotAdj ρ hρ hV hS hρs he
    · refine goodFac_slotTw ρ hV hS hρ hρs he hef hm fun hmod => ?_
      have h2 := Nat.mod_add_div m f
      have h3 : m / f < 2 := Nat.div_lt_of_lt_mul (by omega)
      rw [hmod] at h2
      interval_cases h : m / f <;> omega

end GroupIso.W21CogenSU
