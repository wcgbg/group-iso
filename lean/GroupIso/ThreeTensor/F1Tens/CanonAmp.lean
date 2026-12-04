import GroupIso.ThreeTensor.ZeroBlock

/-!
# The amplified matrix space of `tensor:g7-canonical-boundary` (running-time part of `tensor:g7-canonical-boundary`). For a space
`𝓑 = span S ≤ Hom(V, W)` with `V = K^n`, `W = K^m`, set `k = 1 + n` and form the space of maps
`V^k → W^{k+1}` with an independent copy of `𝓑` in every block, padded to square size `N`.
Here the padded domain is `X = K^N` with blocks `projB N n i` (`i < k`, coordinates
`i n, …, i n + n - 1`) and the padded codomain is `X` with blocks `embB N m i'` (`i' < k + 1`).
The amplified maps are `embB i' ∘ B ∘ projB i` for `B ∈ S`.

For `T ≤ X` put `U(T) = Σ_i projB i (T)` (`Uof`). Then (`tensor:g7-canonical-boundary`)

* `dim T ≤ k dim U(T) + (N - k n)` (`finrank_le_Uof`);
* the image span of `T` under the amplified maps is `𝓑(U(T))^{k+1}`, of dimension
  `(k + 1) dim 𝓑(U(T))` (`finrank_ampImg`);
* for every `U ≤ V` some `T` with `U(T) ≤ U` has `dim T = k dim U + (N - k n)`
  (`exists_T_of_U`).

Consequently (`Uof_eq_of_max`), when `k + 1 > dim V`, every `T` of maximum deficiency
`dim T - dim (amplified image)` has `U(T)` equal to the smallest minimizer of
`codim U + dim 𝓑(U)`.
-/

namespace GroupIso.ThreeTensor.F1Tens

open Module

variable {K : Type*} [Field K]

/-- The block `i` (length `n`, coordinates `i n + c`) of a vector of length `N`. -/
def projB (N n i : ℕ) : (Fin N → K) →ₗ[K] (Fin n → K) where
  toFun y c := if h : i * n + c.1 < N then y ⟨i * n + c.1, h⟩ else 0
  map_add' y z := by
    ext c
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a y := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem projB_apply (N n i : ℕ) (y : Fin N → K) (c : Fin n) :
    projB N n i y c = if h : i * n + c.1 < N then y ⟨i * n + c.1, h⟩ else 0 := rfl

/-- The vector of length `N` with `w` in block `i` (coordinates `i m + r`) and zero elsewhere. -/
def embB (N m i : ℕ) : (Fin m → K) →ₗ[K] (Fin N → K) where
  toFun w r := if h : i * m ≤ r.1 ∧ r.1 < i * m + m then w ⟨r.1 - i * m, by omega⟩ else 0
  map_add' y z := by
    ext c
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' a y := by
    ext c
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

theorem embB_apply (N m i : ℕ) (w : Fin m → K) (r : Fin N) :
    embB N m i w r =
      if h : i * m ≤ r.1 ∧ r.1 < i * m + m then w ⟨r.1 - i * m, by omega⟩ else 0 := rfl

theorem block_eq_iff {m i i' c : ℕ} (hc : c < m) :
    (i' * m ≤ i * m + c ∧ i * m + c < i' * m + m) ↔ i' = i := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy i' i with h | h | h
    · exfalso
      have : (i' + 1) * m ≤ i * m := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this
      omega
    · exact h
    · exfalso
      have : (i + 1) * m ≤ i' * m := Nat.mul_le_mul_right _ h
      rw [add_mul, one_mul] at this
      omega
  · rintro rfl
    omega

/-- `projB i (embB i w) = w`. -/
theorem projB_embB_self {N m i : ℕ} (hi : i * m + m ≤ N) (w : Fin m → K) :
    projB N m i (embB N m i w) = w := by
  ext c
  have hc : i * m + c.1 < N := by have := c.2; omega
  rw [projB_apply]
  simp only [hc, ↓reduceDIte]
  rw [embB_apply]
  have h2 : i * m ≤ i * m + c.1 ∧ i * m + c.1 < i * m + m := ⟨by omega, by omega⟩
  simp [h2]

/-- Blocks are disjoint: `projB i (embB i' w) = 0` for `i' ≠ i`. -/
theorem projB_embB_ne {N m i i' : ℕ} (hi : i * m + m ≤ N) (h : i' ≠ i) (w : Fin m → K) :
    projB N m i (embB N m i' w) = 0 := by
  ext c
  have hc : i * m + c.1 < N := by have := c.2; omega
  rw [projB_apply]
  simp only [hc, ↓reduceDIte]
  rw [embB_apply]
  have h2 : ¬ (i' * m ≤ i * m + c.1 ∧ i * m + c.1 < i' * m + m) :=
    fun h' => h ((block_eq_iff c.2).1 h')
  simp only [h2, ↓reduceDIte]
  rfl

variable {n m : ℕ} (S : Set ((Fin n → K) →ₗ[K] (Fin m → K)))

/-- `Φ y = (projB i y)_{i < k}`. -/
def bigProj (N n k : ℕ) : (Fin N → K) →ₗ[K] (Fin k → Fin n → K) :=
  LinearMap.pi fun i : Fin k => projB N n i

/-- `Ψ z = Σ_{i'} embB i' (z i')`. -/
def bigEmb (N m k : ℕ) : (Fin (k + 1) → Fin m → K) →ₗ[K] (Fin N → K) where
  toFun z := ∑ i : Fin (k + 1), embB N m i (z i)
  map_add' z z' := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' a z := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem bigEmb_apply (N m k : ℕ) (z : Fin (k + 1) → Fin m → K) :
    bigEmb N m k z = ∑ i : Fin (k + 1), embB N m i (z i) := rfl

theorem projB_bigEmb {N m k : ℕ} (hN : (k + 1) * m ≤ N) (z : Fin (k + 1) → Fin m → K)
    (i : Fin (k + 1)) : projB N m i (bigEmb N m k z) = z i := by
  have hi : (i : ℕ) * m + m ≤ N := by
    have : ((i : ℕ) + 1) * m ≤ (k + 1) * m := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul, one_mul] at this
    omega
  rw [bigEmb_apply, map_sum, Finset.sum_eq_single i]
  · exact projB_embB_self hi _
  · intro j _ hj
    exact projB_embB_ne hi (fun h => hj (Fin.ext h)) _
  · simp

theorem bigEmb_injective {N m k : ℕ} (hN : (k + 1) * m ≤ N) :
    Function.Injective (bigEmb (K := K) N m k) := by
  intro z z' h
  funext i
  rw [← projB_bigEmb hN z i, ← projB_bigEmb hN z' i, h]

theorem bigProj_surjective {N n k : ℕ} (hN : k * n ≤ N) :
    Function.Surjective (bigProj (K := K) N n k) := by
  intro z
  refine ⟨fun c => if h : c.1 < k * n then z ⟨c.1 / n, ?_⟩ ⟨c.1 % n, ?_⟩ else 0, ?_⟩
  · exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
  · exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by simp [h0] at h)
  · funext i c
    have hlt : (i : ℕ) * n + c < k * n := by
      have : ((i : ℕ) + 1) * n ≤ k * n := Nat.mul_le_mul_right _ i.2
      rw [add_mul, one_mul] at this
      have := c.2
      omega
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by have := c.2; omega
    simp only [bigProj, LinearMap.pi_apply, projB_apply]
    have hlt' : (i : ℕ) * n + c < N := by omega
    simp only [hlt', hlt, ↓reduceDIte]
    have h1 : ((i : ℕ) * n + c) / n = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt c.2, zero_add]
    have h2 : ((i : ℕ) * n + c) % n = c := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2]
    congr 1 <;> ext <;> simp [h1, h2]

theorem finrank_ker_bigProj {N n k : ℕ} (hN : k * n ≤ N) :
    finrank K (LinearMap.ker (bigProj (K := K) N n k)) = N - k * n := by
  have h := LinearMap.finrank_range_add_finrank_ker (bigProj (K := K) N n k)
  rw [LinearMap.range_eq_top.2 (bigProj_surjective hN), finrank_top,
    Module.finrank_pi_fintype, Module.finrank_fin_fun] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Module.finrank_fintype_fun_eq_card] at h
  omega

/-- `U(T) = Σ_{i < k} projB i (T)`. -/
def Uof (N n k : ℕ) (T : Submodule K (Fin N → K)) : Submodule K (Fin n → K) :=
  ⨆ i : Fin k, T.map (projB N n i)

/-- The image span of `T` under the amplified maps `embB i' ∘ B ∘ projB i`, `B ∈ S`. -/
def ampImg (N k : ℕ) (T : Submodule K (Fin N → K)) : Submodule K (Fin N → K) :=
  Submodule.span K {x | ∃ B ∈ S, ∃ i : Fin k, ∃ i' : Fin (k + 1), ∃ t ∈ T,
    embB N m i' (B (projB N n i t)) = x}

/-- The pieces `Fin k → U`. -/
def piSub {k : ℕ} {M : Type*} [AddCommGroup M] [Module K M] (U : Submodule K M) :
    (Fin k → U) →ₗ[K] (Fin k → M) :=
  LinearMap.pi fun i => U.subtype.comp (LinearMap.proj i)

theorem piSub_injective {k : ℕ} {M : Type*} [AddCommGroup M] [Module K M] (U : Submodule K M) :
    Function.Injective (piSub (k := k) U) := by
  intro z z' h
  funext i
  exact Subtype.ext (congrFun h i)

theorem finrank_range_piSub {k : ℕ} {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] (U : Submodule K M) :
    finrank K (LinearMap.range (piSub (k := k) U)) = k * finrank K U := by
  rw [LinearMap.finrank_range_of_inj (piSub_injective U), Module.finrank_pi_fintype]
  simp

theorem mem_range_piSub {k : ℕ} {M : Type*} [AddCommGroup M] [Module K M] (U : Submodule K M)
    (z : Fin k → M) : z ∈ LinearMap.range (piSub U) ↔ ∀ i, z i ∈ U := by
  constructor
  · rintro ⟨w, rfl⟩ i
    exact (w i).2
  · intro h
    exact ⟨fun i => ⟨z i, h i⟩, rfl⟩

/-- **`dim T ≤ k dim U(T) + (N - k n)`** (`tensor:g7-canonical-boundary`). -/
theorem finrank_le_Uof {N n k : ℕ} (hN : k * n ≤ N) (T : Submodule K (Fin N → K)) :
    finrank K T ≤ k * finrank K (Uof N n k T) + (N - k * n) := by
  set Φ := bigProj (K := K) N n k
  have h := LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict T)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have h1 : T.map Φ ≤ LinearMap.range (piSub (k := k) (Uof N n k T)) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_range_piSub]
    intro i
    exact (le_iSup (fun i : Fin k => T.map (projB N n i)) i) ⟨t, ht, rfl⟩
  have h2 := Submodule.finrank_mono h1
  rw [finrank_range_piSub] at h2
  have h3 : finrank K ((LinearMap.ker Φ).comap T.subtype) ≤ finrank K (LinearMap.ker Φ) := by
    rw [← Submodule.finrank_map_subtype_eq T ((LinearMap.ker Φ).comap T.subtype)]
    exact Submodule.finrank_mono (Submodule.map_comap_le _ _)
  rw [finrank_ker_bigProj hN] at h3
  omega

/-- **For every `U`, a `T` with `U(T) ≤ U` and `dim T = k dim U + (N - k n)`** (`tensor:g7-canonical-boundary`: `T = U^k`, with all padding coordinates). -/
theorem exists_T_of_U {N n k : ℕ} (hN : k * n ≤ N) (U : Submodule K (Fin n → K)) :
    ∃ T : Submodule K (Fin N → K), Uof N n k T ≤ U ∧
      finrank K T = k * finrank K U + (N - k * n) := by
  set Φ := bigProj (K := K) N n k
  set P := LinearMap.range (piSub (k := k) U)
  refine ⟨P.comap Φ, iSup_le fun i => ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (mem_range_piSub U _).1 ht i
  · have h := LinearMap.finrank_range_add_finrank_ker (Φ.domRestrict (P.comap Φ))
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      Submodule.map_comap_eq_of_surjective (bigProj_surjective hN), finrank_range_piSub] at h
    have hk : LinearMap.ker Φ ≤ P.comap Φ := fun x hx => by
      simp only [Submodule.mem_comap, LinearMap.mem_ker.1 hx, Submodule.zero_mem]
    have e := Submodule.finrank_map_subtype_eq (P.comap Φ) ((LinearMap.ker Φ).comap (P.comap Φ).subtype)
    rw [Submodule.map_comap_subtype, inf_eq_right.2 hk, finrank_ker_bigProj hN] at e
    omega

/-- The amplified image: `ampImg T = Ψ (𝓑(U(T))^{k+1})` (`tensor:g7-canonical-boundary`). -/
theorem ampImg_eq {N k : ℕ} (T : Submodule K (Fin N → K)) :
    ampImg S N k T = LinearMap.range ((bigEmb N m k).comp
      (piSub (k := k + 1) (img (Submodule.span K S) (Uof N n k T)))) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨B, hB, i, i', t, ht, rfl⟩
    have hU : projB N n i t ∈ Uof N n k T :=
      Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem ht)
    have hmem : B (projB N n i t) ∈ img (Submodule.span K S) (Uof N n k T) :=
      Submodule.mem_iSup_of_mem (p := fun A : Submodule.span K S =>
        (Uof N n k T).map (A : (Fin n → K) →ₗ[K] (Fin m → K)))
        ⟨B, Submodule.subset_span hB⟩ (Submodule.mem_map_of_mem hU)
    refine ⟨Pi.single i' ⟨_, hmem⟩, ?_⟩
    rw [LinearMap.comp_apply, bigEmb_apply, Finset.sum_eq_single i']
    · simp [piSub]
    · intro j _ hj
      simp [piSub, hj]
    · simp
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.comp_apply, bigEmb_apply]
    refine Submodule.sum_mem _ fun i' _ => ?_
    -- `embB i' (𝓑(U(T))) ≤ ampImg T`
    suffices h : img (Submodule.span K S) (Uof N n k T) ≤
        (ampImg S N k T).comap (embB N m i') from h (z i').2
    refine iSup_le fun A => ?_
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨A, hA⟩ := A
    simp only [Submodule.mem_comap]
    induction hA using Submodule.span_induction with
    | mem B hB =>
      -- `u ∈ U(T)`
      have key : ∀ u ∈ Uof N n k T, embB N m i' (B u) ∈ ampImg S N k T := fun u hu =>
        Submodule.iSup_induction (fun i : Fin k => T.map (projB N n i))
          (motive := fun u => embB N m i' (B u) ∈ ampImg S N k T) hu
          (fun i u hu => by
            obtain ⟨t, ht, rfl⟩ := hu
            exact Submodule.subset_span ⟨B, hB, i, i', t, ht, rfl⟩)
          (by simp)
          (fun x y hx hy => by rw [map_add, map_add]; exact Submodule.add_mem _ hx hy)
      exact key u hu
    | zero => simp
    | add A A' _ _ hA hA' =>
      rw [LinearMap.add_apply, map_add]; exact Submodule.add_mem _ hA hA'
    | smul a A _ hA =>
      rw [LinearMap.smul_apply, map_smul]; exact Submodule.smul_mem _ a hA

/-- **`dim (amplified image of T) = (k + 1) dim 𝓑(U(T))`** (`tensor:g7-canonical-boundary`). -/
theorem finrank_ampImg {N k : ℕ} (hN : (k + 1) * m ≤ N) (T : Submodule K (Fin N → K)) :
    finrank K (ampImg S N k T) =
      (k + 1) * finrank K (img (Submodule.span K S) (Uof N n k T)) := by
  have hinj : Function.Injective ((bigEmb N m k).comp
      (piSub (k := k + 1) (img (Submodule.span K S) (Uof N n k T)))) := by
    rw [LinearMap.coe_comp]
    exact (bigEmb_injective hN).comp (piSub_injective _)
  rw [ampImg_eq S, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype]
  simp

/-- **Maximizers of the amplified deficiency** (`tensor:g7-canonical-boundary`). Let `k + 1 > n`,
`k n ≤ N` and `(k + 1) m ≤ N`. If `T ≤ K^N` maximizes `dim T - dim (amplified image)`, then
`U(T)` is the smallest minimizer of `b(U) = codim U + dim 𝓑(U)`. -/
theorem isSmallestMin_Uof_of_max {N k : ℕ} (hk : n < k + 1) (hNn : k * n ≤ N)
    (hNm : (k + 1) * m ≤ N) (T : Submodule K (Fin N → K))
    (hT : ∀ T' : Submodule K (Fin N → K),
      (finrank K T' : ℤ) - finrank K (ampImg S N k T') ≤
        (finrank K T : ℤ) - finrank K (ampImg S N k T)) :
    IsSmallestMin (Submodule.span K S) (Uof N n k T) := by
  obtain ⟨U₀, hU₀⟩ := exists_isSmallestMin (Submodule.span K S)
  obtain ⟨T', hT'U, hT'd⟩ := exists_T_of_U (K := K) hNn U₀
  have h1 := hT T'
  rw [finrank_ampImg S hNm, finrank_ampImg S hNm, hT'd] at h1
  have h2 := finrank_le_Uof hNn T
  have h3 : finrank K (img (Submodule.span K S) (Uof N n k T')) ≤
      finrank K (img (Submodule.span K S) U₀) := Submodule.finrank_mono (img_mono _ hT'U)
  set U := Uof N n k T
  have hmin := hU₀.1 U
  have hU₀n := Submodule.finrank_le U₀
  have hUn := Submodule.finrank_le U
  simp only [bnum, Module.finrank_fin_fun] at hmin hU₀n hUn
  -- the integer inequality
  set a := finrank K U
  set a0 := finrank K U₀
  set b := finrank K (img (Submodule.span K S) U)
  set b0 := finrank K (img (Submodule.span K S) U₀)
  have key : ((k : ℤ) + 1) * (((b : ℤ) - a) - ((b0 : ℤ) - a0)) ≤ (a0 : ℤ) - a := by
    push_cast at h1 h2 h3 ⊢
    nlinarith
  have hX : 0 ≤ ((b : ℤ) - a) - ((b0 : ℤ) - a0) := by omega
  have hX0 : ((b : ℤ) - a) - ((b0 : ℤ) - a0) = 0 := by
    by_contra hne
    have : 1 ≤ ((b : ℤ) - a) - ((b0 : ℤ) - a0) := by omega
    have : ((k : ℤ) + 1) * 1 ≤ ((k : ℤ) + 1) * (((b : ℤ) - a) - ((b0 : ℤ) - a0)) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    omega
  have hUmin : ∀ U', bnum (Submodule.span K S) U ≤ bnum (Submodule.span K S) U' := by
    intro U'
    have := hU₀.1 U'
    simp only [bnum, Module.finrank_fin_fun] at this ⊢
    omega
  have hle : U₀ ≤ U := hU₀.2 U hUmin
  have hdim : a ≤ a0 := by
    have : (k : ℤ) + 1 > 0 := by positivity
    rw [hX0, mul_zero] at key
    omega
  have hEq : U₀ = U := Submodule.eq_of_le_of_finrank_le hle hdim
  rw [← hEq]
  exact hU₀

end GroupIso.ThreeTensor.F1Tens
