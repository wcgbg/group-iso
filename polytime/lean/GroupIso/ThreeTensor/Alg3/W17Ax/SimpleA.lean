import GroupIso.ThreeTensor.Alg3.W17Ax.LowerM

/-!
# The alternating half `Λ²V ⊗ V^*` in every characteristic

For `SL_n(K)` (`n ≥ 8`, any field `K`, `F_2` and `F_3` included) acting on the mixed product
`V ⊗ V ⊗ V^*` in coordinates (`GroupIso.W12Ax.actM`): the tensors alternating in the two natural
positions (`Alt`, the image of `1 - (12)`: antisymmetric with zero diagonal), the kernel `KA` of
the contraction on `Alt` and its intersection `AA` with the insertion of the natural module. Then
`KA / AA` is simple (`simpleA`): the composition type `ω₂ + ω_{n-1}` of `(**)` (`cubic:highest-weight-setup`), which is "the entire mixed product ... at most one type outside the quadratic
list" for `p = 2` (`cubic:mixed-powers`) and the alternating summand of `cubic:mixed-powers` for
odd `p`. In characteristic `≠ 2`, `Alt` is the antisymmetric half `Tm` of `GroupIso.W12Ax`, and
`KA`, `AA` are `Km`, `Am` (`alt_eq_Tm`).

The proof uses no weights: a nonzero value at three distinct letters gives every basic alternating
tensor with distinct letters (`GroupIso.W17Ax.bm_all`), and these generate `KA` with one root
element more (`genA`); otherwise a root element `1 + E_{m'm}` shows that the values `y(i, m, m)`
do not depend on `m`, so `y` is an insertion of the natural module.
-/

namespace GroupIso.W17Ax

open Matrix GroupIso.W11Ax GroupIso.W12Ax

variable {K : Type} [Field K] {n : ℕ}

/-! ## Decomposable tensors -/

theorem act3_tens (A B C : Matrix (Fin n) (Fin n) K) (u v w : Fin n → K) :
    act3 A B C (W16Ax.tens u v w) = W16Ax.tens (A *ᵥ u) (B *ᵥ v) (C *ᵥ w) := by
  funext ⟨i, j, k⟩
  rw [act3_apply]
  simp only [W16Ax.tens_apply, mulVec, dotProduct]
  have e3 : ∀ a b, ∑ c, C k c * (u a * v b * w c) = u a * v b * ∑ c, C k c * w c := fun a b => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
  simp_rw [e3]
  have e2 : ∀ a, ∑ b, B j b * (u a * v b * ∑ c, C k c * w c) =
      u a * (∑ c, C k c * w c) * ∑ b, B j b * v b := fun a => by
    rw [Finset.mul_sum Finset.univ (fun b => B j b * v b)]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [e2]
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem bv_eq_tens (κ : Idx n) :
    (bv κ : Idx n → K) = W16Ax.tens (W16Ax.ev κ.1) (W16Ax.ev κ.2.1) (W16Ax.ev κ.2.2) := by
  obtain ⟨a, b, c⟩ := κ
  funext ⟨i, j, k⟩
  simp only [bv, W16Ax.tens_apply, W16Ax.ev_apply, Prod.mk.injEq]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> by_cases h3 : k = c <;> simp [h1, h2, h3]

theorem nopM_tens {c a : Fin n} (hca : c ≠ a) (u v w : Fin n → K) :
    nopM c a (W16Ax.tens u v w) = W16Ax.tens (transvection c a 1 *ᵥ u)
      (transvection c a 1 *ᵥ v) (transvection a c (-1) *ᵥ w) - W16Ax.tens u v w := by
  rw [nopM, actM, act3_tens, inv_transvection_transpose hca]

theorem bm_eq_tens (s : K) (a b c : Fin n) :
    bm s (a, b, c) = W16Ax.tens (W16Ax.ev a) (W16Ax.ev b) (W16Ax.ev c) +
      s • W16Ax.tens (W16Ax.ev b) (W16Ax.ev a) (W16Ax.ev c) := by
  rw [bm, bv_eq_tens, bv_eq_tens]

theorem nopM_add {c a : Fin n} (f g : Idx n → K) : nopM c a (f + g) = nopM c a f + nopM c a g := by
  simp only [nopM, map_add]; abel

theorem nopM_smul {c a : Fin n} (t : K) (f : Idx n → K) : nopM c a (t • f) = t • nopM c a f := by
  simp only [nopM, map_smul, smul_sub]

/-! ## Sums of basic tensors -/

theorem sum_smul_bv_apply (c : Idx n → K) (ι₀ : Idx n) : (∑ ι, c ι • bv ι) ι₀ = c ι₀ := by
  rw [Finset.sum_apply, Finset.sum_eq_single ι₀]
  · simp [bv]
  · intro ι _ hι
    simp [bv, Ne.symm hι]
  · simp

theorem sum_smul_bm_apply (c : Idx n → K) (s : K) (ι₀ : Idx n) :
    (∑ ι, c ι • bm s ι) ι₀ = c ι₀ + s * c (ι₀.2.1, ι₀.1, ι₀.2.2) := by
  obtain ⟨x, y, z⟩ := ι₀
  simp only [bm, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  rw [sum_smul_bv_apply]
  congr 1
  rw [Finset.sum_apply, Finset.sum_eq_single (y, x, z)]
  · simp [bv, mul_comm]
  · rintro ⟨a, b, d⟩ _ hne
    simp only [Pi.smul_apply, bv, Prod.mk.injEq, smul_eq_mul]
    split_ifs with h
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact absurd rfl hne
    · simp
  · simp

theorem sum2_bm_apply (d : Fin n → Fin n → K) (s : K) (x y z : Fin n) :
    (∑ i, ∑ m, d i m • bm s (i, m, m)) (x, y, z) =
      (if y = z then d x y else 0) + s * (if x = z then d y x else 0) := by
  simp only [bm, smul_add, Finset.sum_add_distrib, Pi.add_apply]
  congr 1
  · rw [Finset.sum_apply, Finset.sum_eq_single x]
    · rw [Finset.sum_apply, Finset.sum_eq_single y]
      · by_cases h : y = z
        · subst h; simp [bv]
        · simp [bv, h, Ne.symm h]
      · intro m _ hm
        simp [bv, Ne.symm hm]
      · simp
    · intro i _ hi
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun m _ => by simp [bv, Ne.symm hi]
    · simp
  · rw [Finset.sum_apply, Finset.sum_eq_single y]
    · rw [Finset.sum_apply, Finset.sum_eq_single x]
      · by_cases h : x = z
        · subst h; simp [bv, mul_comm]
        · simp [bv, h, Ne.symm h]
      · intro m _ hm
        simp [bv, Ne.symm hm]
      · simp
    · intro i _ hi
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun m _ => by simp [bv, Ne.symm hi]
    · simp

theorem sum2_bv_diag_apply (d : Fin n → Fin n → K) (x y z : Fin n) :
    (∑ i, ∑ m, d i m • bv (i, i, i)) (x, y, z) = if x = y ∧ y = z then ∑ m, d x m else 0 := by
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · rw [Finset.sum_apply]
    by_cases h : x = y ∧ y = z
    · obtain ⟨rfl, rfl⟩ := h
      simp [bv]
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ => ?_
      simp only [Pi.smul_apply, bv, Prod.mk.injEq, smul_eq_mul]
      split_ifs with h'
      · obtain ⟨-, rfl, rfl⟩ := h'
        exact absurd ⟨rfl, rfl⟩ h
      · simp
  · intro i _ hi
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun m _ => by simp [bv, Ne.symm hi]
  · simp

/-! ## The alternating half -/

/-- **The tensors alternating in the natural positions**: the image of `1 - (12)`. -/
def Alt : Submodule K (Idx n → K) := LinearMap.range (LinearMap.id - swp)

theorem mem_Alt {f : Idx n → K} :
    f ∈ Alt ↔ (∀ i j k, f (j, i, k) = -f (i, j, k)) ∧ ∀ i k, f (i, i, k) = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨fun i j k => ?_, fun i k => ?_⟩
    · simp [swp_apply]
    · simp [swp_apply]
  · rintro ⟨h1, h2⟩
    refine ⟨fun ι => if ι.1 < ι.2.1 then f ι else 0, ?_⟩
    funext ⟨i, j, k⟩
    simp only [LinearMap.sub_apply, LinearMap.id_apply, Pi.sub_apply, swp_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [h2]
    · simp [h, not_lt_of_gt h, h1 j i k]

theorem slInv_Alt : SLInvM (Alt : Submodule K (Idx n → K)) := fun h _ f hf => by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨actM h g, ?_⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply, map_sub, swp_actM]

/-- In characteristic `≠ 2` the alternating tensors are the antisymmetric ones. -/
theorem alt_eq_Tm (h2 : (2 : K) ≠ 0) : (Alt : Submodule K (Idx n → K)) = Tm := by
  ext f
  rw [mem_Alt, mem_Tm']
  refine ⟨fun h => h.1, fun h => ⟨h, fun i k => ?_⟩⟩
  have := h i i k
  have h' : (2 : K) * f (i, i, k) = 0 := by linear_combination this
  exact (mul_eq_zero.1 h').resolve_left h2

/-- `KA = Alt ∩ ker con`, the kernel of the contraction on `Λ²V ⊗ V^*`. -/
def KA : Submodule K (Idx n → K) := Alt ⊓ LinearMap.ker con

/-- `AA = KA ∩ im insM` (zero unless `n ≡ 1 (mod p)`). -/
def AA : Submodule K (Idx n → K) := KA ⊓ LinearMap.range insM

theorem slInv_KA : SLInvM (KA : Submodule K (Idx n → K)) := slInv_Alt.inf slInv_ker
theorem slInv_AA : SLInvM (AA : Submodule K (Idx n → K)) := slInv_KA.inf (slInv_range (-1))

theorem KA_eq_Km (h2 : (2 : K) ≠ 0) : (KA : Submodule K (Idx n → K)) = Km := by
  rw [KA, Km, alt_eq_Tm h2]

theorem AA_eq_Am (h2 : (2 : K) ≠ 0) : (AA : Submodule K (Idx n → K)) = Am := by
  rw [AA, Am, KA_eq_Km h2]

theorem bm_mem_KA {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    bm (-1 : K) (i, j, k) ∈ KA := by
  refine ⟨mem_Alt.2 ⟨fun a b c => ?_, fun a c => ?_⟩, LinearMap.mem_ker.2 ?_⟩
  · simp only [bm_apply, Prod.mk.injEq]
    by_cases h1 : b = i ∧ a = j ∧ c = k
    · obtain ⟨rfl, rfl, rfl⟩ := h1; simp [hij, Ne.symm hij]
    · by_cases h2 : b = j ∧ a = i ∧ c = k
      · obtain ⟨rfl, rfl, rfl⟩ := h2; simp [hij, Ne.symm hij]
      · simp [h1, h2, show ¬(a = i ∧ b = j ∧ c = k) from fun h => h2 ⟨h.2.1, h.1, h.2.2⟩,
          show ¬(a = j ∧ b = i ∧ c = k) from fun h => h1 ⟨h.2.1, h.1, h.2.2⟩]
  · simp only [bm_apply, Prod.mk.injEq]
    by_cases h1 : a = i
    · subst h1; simp [hij]
    · by_cases h2 : a = j
      · subst h2; simp [Ne.symm hij]
      · simp [h1, h2]
  · funext l
    rw [con_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    simp only [bm_apply, Prod.mk.injEq]
    by_cases h1 : m = k
    · subst h1; simp [Ne.symm hik, Ne.symm hjk]
    · simp [h1]

/-! ## Generation -/

/-- The root element `1 + E_{kj}` on the basic tensor `e_i ∧ e_j ⊗ e_k^*` gives the difference
`e_i ∧ e_k ⊗ e_k^* - e_i ∧ e_j ⊗ e_j^*` modulo a basic tensor with distinct letters. -/
theorem diffA_eq {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) :
    bm (-1 : K) (i, k, k) - bm (-1) (i, j, j) =
      nopM k j (bm (-1) (i, j, k)) + bm (-1) (i, k, j) := by
  simp only [bm_eq_tens, nopM_add, nopM_smul, nopM_tens (Ne.symm hjk),
    W16Ax.transvection_mulVec_ev, hij, ↓reduceIte, add_zero]
  funext ⟨x, y, z⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, W16Ax.tens_apply, smul_eq_mul]
  ring

theorem diffA_mem {M : Submodule K (Idx n → K)} (hM : SLInvM M)
    (hb : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → bm (-1 : K) (i, j, k) ∈ M) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : bm (-1 : K) (i, k, k) - bm (-1) (i, j, j) ∈ M := by
  rw [diffA_eq hij hjk]
  exact M.add_mem (nopM_mem hM (Ne.symm hjk) (hb i j k hij hik hjk)) (hb i k j hik hij (Ne.symm hjk))

/-- **`KA` is generated by the basic alternating tensors with distinct letters.** -/
theorem genA (hn : 8 ≤ n) {M : Submodule K (Idx n → K)} (hM : SLInvM M)
    (hb : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → bm (-1 : K) (i, j, k) ∈ M) : KA ≤ M := by
  classical
  intro f hf
  obtain ⟨hA, hcon⟩ := hf
  obtain ⟨hanti, hdiag⟩ := mem_Alt.1 hA
  have hcon' : ∀ i, ∑ m, f (i, m, m) = 0 := fun i => congrFun (LinearMap.mem_ker.1 hcon) i
  set c : Idx n → K := fun ι => if ι.1 < ι.2.1 ∧ ι.2.2 ≠ ι.1 ∧ ι.2.2 ≠ ι.2.1 then f ι else 0
    with hc
  have h1 : ∑ ι, c ι • bm (-1) ι ∈ M := M.sum_mem fun ι _ => by
    by_cases hι : ι.1 < ι.2.1 ∧ ι.2.2 ≠ ι.1 ∧ ι.2.2 ≠ ι.2.1
    · simp only [c, hι]
      exact M.smul_mem _ (hb _ _ _ (ne_of_lt hι.1) (Ne.symm hι.2.1) (Ne.symm hι.2.2))
    · simp only [c, hι, ↓reduceIte, zero_smul]
      exact M.zero_mem
  choose m₀ hm₀ using fun i : Fin n => exists_not_mem [i] (by simp; omega)
  have hm₀' : ∀ i, m₀ i ≠ i := fun i h => hm₀ i (by simp [h])
  have h2 : ∑ i, ∑ m, f (i, m, m) • (bm (-1) (i, m, m) - bm (-1) (i, m₀ i, m₀ i)) ∈ M :=
    M.sum_mem fun i _ => M.sum_mem fun m _ => by
      by_cases hmi : m = i
      · subst hmi; rw [hdiag, zero_smul]; exact M.zero_mem
      by_cases hm : m = m₀ i
      · subst hm; rw [sub_self, smul_zero]; exact M.zero_mem
      exact M.smul_mem _ (diffA_mem hM hb (Ne.symm (hm₀' i)) (Ne.symm hmi) (Ne.symm hm))
  have h2' : ∑ i, ∑ m, f (i, m, m) • (bm (-1) (i, m, m) - bm (-1) (i, m₀ i, m₀ i)) =
      ∑ i, ∑ m, f (i, m, m) • bm (-1 : K) (i, m, m) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcon', zero_smul, sub_zero]
  have key : f = ∑ ι, c ι • bm (-1) ι +
      ∑ i, ∑ m, f (i, m, m) • (bm (-1) (i, m, m) - bm (-1) (i, m₀ i, m₀ i)) := by
    rw [h2']
    funext ⟨x, y, z⟩
    rw [Pi.add_apply, sum_smul_bm_apply, sum2_bm_apply]
    simp only [c]
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp [hdiag]
      · simp [hdiag, hxz]
    by_cases hyz : y = z
    · subst hyz
      simp [hxy, Ne.symm hxy]
    by_cases hxz : x = z
    · subst hxz
      simp [hxy, Ne.symm hxy, hanti x y x]
    rcases lt_trichotomy x y with h | h | h
    · simp [h, not_lt_of_gt h, hyz, hxz, Ne.symm hxz, Ne.symm hyz]
    · exact absurd h hxy
    · simp [h, not_lt_of_gt h, hyz, hxz, Ne.symm hxz, Ne.symm hyz, hanti y x z]
  rw [key]
  exact M.add_mem h1 h2

/-! ## Simplicity -/

/-- **`KA / AA` is simple** for `SL_n(K)`, `n ≥ 8`, over any field. -/
theorem simpleA (hn : 8 ≤ n) {X : Submodule K (Idx n → K)} (hX : SLInvM X) (hA : AA ≤ X)
    (hK : X ≤ KA) : X = AA ∨ X = KA := by
  classical
  by_cases hd : ∃ y ∈ X, ∃ a₁ a₂ a₃ : Fin n, a₁ ≠ a₂ ∧ a₁ ≠ a₃ ∧ a₂ ≠ a₃ ∧ y (a₁, a₂, a₃) ≠ 0
  · right
    obtain ⟨y, hy, a₁, a₂, a₃, h₁₂, h₁₃, h₂₃, hne⟩ := hd
    have hs : ∀ y ∈ X, ∀ i j k, y (j, i, k) = (-1 : K) * y (i, j, k) := fun y hy i j k => by
      rw [(mem_Alt.1 (hK hy).1).1 i j k]; ring
    exact le_antisymm hK (genA hn hX (bm_all hn hX hs hy h₁₂ h₁₃ h₂₃ hne))
  · left
    push Not at hd
    refine le_antisymm (fun y hy => ⟨hK hy, ?_⟩) hA
    obtain ⟨hanti, hdiag⟩ := mem_Alt.1 (hK hy).1
    -- the values `y(i, m, m)` do not depend on `m ≠ i`
    have hconst : ∀ i m m', m ≠ i → m' ≠ i → y (i, m, m) = y (i, m', m') := by
      intro i m m' hmi hm'i
      by_cases hmm : m = m'
      · rw [hmm]
      have h0 := hd _ (nopM_mem hX (Ne.symm hmm) hy) i m' m (Ne.symm hm'i) (Ne.symm hmi)
        (Ne.symm hmm)
      rw [nopM_eval23 (Ne.symm hmm) (Ne.symm hm'i), hd y hy i m m' (Ne.symm hmi) (Ne.symm hm'i) hmm]
        at h0
      linear_combination h0
    choose m₀ hm₀ using fun i : Fin n => exists_not_mem [i] (by simp; omega)
    have hm₀' : ∀ i, m₀ i ≠ i := fun i h => hm₀ i (by simp [h])
    refine ⟨fun i => y (i, m₀ i, m₀ i), ?_⟩
    funext ⟨x, w, z⟩
    rw [insS_apply]
    simp only
    by_cases hxw : x = w
    · subst hxw
      rw [hdiag]
      by_cases hxz : x = z <;> simp [hxz]
    by_cases hwz : w = z
    · subst hwz
      simp [hxw, hconst x (m₀ x) w (hm₀' x) (Ne.symm hxw)]
    by_cases hxz : x = z
    · subst hxz
      simp [hwz, hanti x w x, hconst w (m₀ w) x (hm₀' w) hxw]
    simp [hwz, hxz, hd y hy x w z hxw hxz hwz]

end GroupIso.W17Ax
