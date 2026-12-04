import GroupIso.MatrixGroup.AltDom.ActBlock

/-!
# `thm:alternating-dominant-actions`, item 2: matrices on the assembled auxiliary space

`thm:alternating-dominant-actions`. The auxiliary copies `A_s = F_p^{a_s} ⊗ F_p^{m_s}` of the alternating blocks sit
in `⊕_s A_s` at the offsets `offA` (`offA_eq`). The matrix with entries `entF τ σ μe` maps the copy
of block `s` to the copy of block `τ s` by `perm(σ_s) ⊗ μ_s` (`entF_mulVec`), and the listed
matrices `rMatL` decode to it (`decMat_rMatL`). Matrices agreeing on all copies are equal
(`matrix_ext_alt`).
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup
open Matrix

section Offsets

variable (alt : List (Option AltBlockOut))

theorem offA_succ (s : ℕ) : offA alt (s + 1) = offA alt s + szA alt s := by
  simp [offA, List.range_succ, List.foldl_append]

theorem offA_eq (s : ℕ) : offA alt s = altOffset alt s := by
  induction s with
  | zero => simp [offA, altOffset]
  | succ s ih =>
    rw [offA_succ, ih]
    unfold altOffset
    by_cases hs : s < alt.length
    · rw [List.take_add_one, List.getElem?_eq_getElem hs, List.map_append, List.sum_append]
      unfold szA
      rw [List.getD_eq_getElem _ _ hs]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Option.toList_some]
      rfl
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
      unfold szA
      rw [List.getD_eq_default _ _ (by omega : alt.length ≤ s)]
      simp

theorem altTotal_eq : altTotal alt = offA alt alt.length := (offA_eq alt _).symm

theorem offA_le_of_lt {s s' : ℕ} (h : s < s') : offA alt s + szA alt s ≤ offA alt s' := by
  induction h with
  | refl => rw [offA_succ]
  | step _ ih => rw [offA_succ]; omega

theorem inBlk_iff (s i : ℕ) :
    inBlk alt s i = true ↔ offA alt s ≤ i ∧ i < offA alt s + szA alt s := by
  simp [inBlk]

theorem inBlk_unique {s s' i : ℕ} (h : inBlk alt s i = true) (h' : inBlk alt s' i = true) :
    s = s' := by
  rw [inBlk_iff] at h h'
  rcases lt_trichotomy s s' with hl | hl | hl
  · have := offA_le_of_lt alt hl; omega
  · exact hl
  · have := offA_le_of_lt alt hl; omega

theorem ownerA_eq {t s i : ℕ} (hs : s < t) (h : inBlk alt s i = true) :
    ownerA alt t i = some s :=
  W3Local.find?_eq_some_of_unique (List.mem_range.2 hs) fun _ _ =>
    ⟨fun hx => inBlk_unique alt hx h, by rintro rfl; exact h⟩

theorem ownerA_cover {t i : ℕ} (hi : i < offA alt t) : ∃ s < t, inBlk alt s i = true := by
  induction t with
  | zero => simp [offA] at hi
  | succ t ih =>
    rw [offA_succ] at hi
    by_cases h : i < offA alt t
    · obtain ⟨s, hs, hsi⟩ := ih h
      exact ⟨s, by omega, hsi⟩
    · exact ⟨t, by omega, (inBlk_iff alt t i).2 ⟨by omega, hi⟩⟩

theorem szA_of_some {s : ℕ} {b : AltBlockOut} (hb : alt.getD s none = some b) :
    szA alt s = b.1 * b.2.1 := by unfold szA; rw [hb]

theorem mA_of_some {s : ℕ} {b : AltBlockOut} (hb : alt.getD s none = some b) :
    mA alt s = b.2.1 := by unfold mA; rw [hb]

theorem aA_of_some {s : ℕ} {b : AltBlockOut} (hb : alt.getD s none = some b) :
    aA alt s = b.1 := by unfold aA; rw [hb]

theorem some_of_szA_pos {s : ℕ} (h : 0 < szA alt s) : ∃ b, alt.getD s none = some b := by
  unfold szA at h
  cases hs : alt.getD s none with
  | none => rw [hs] at h; simp at h
  | some b => exact ⟨b, rfl⟩

theorem lt_length_of_some {s : ℕ} {b : AltBlockOut} (hb : alt.getD s none = some b) :
    s < alt.length := by
  by_contra h
  rw [List.getD_eq_default _ _ (by omega)] at hb
  exact absurd hb (by simp)

theorem off_add_le_total {s : ℕ} {b : AltBlockOut} (hb : alt.getD s none = some b) :
    altOffset alt s + b.1 * b.2.1 ≤ altTotal alt := by
  rw [← offA_eq, ← szA_of_some alt hb, altTotal_eq]
  exact offA_le_of_lt alt (lt_length_of_some alt hb)

end Offsets

section Entries

variable {p : ℕ} [Fact p.Prime]

/-- The entries of the matrix mapping the copy of block `s` to that of `τ s` by
`perm(σ_s) ⊗ μ_s`, with `σ_s` and `μ_s` given by functions on indices. -/
def entF (p : ℕ) (alt : List (Option AltBlockOut)) (t : ℕ) (τ : ℕ → ℕ) (σ : ℕ → ℕ → ℕ)
    (μe : ℕ → ℕ → ℕ → ZMod p) (i i' : ℕ) : ZMod p :=
  match ownerA alt t i' with
  | none => 0
  | some s =>
    if inBlk alt (τ s) i = true ∧
        (i - offA alt (τ s)) / mA alt s = σ s ((i' - offA alt s) / mA alt s) then
      μe s ((i - offA alt (τ s)) % mA alt s) ((i' - offA alt s) % mA alt s)
    else 0

/-- **The listed matrices decode to `entF`.** -/
theorem decMat_rMatL (alt : List (Option AltBlockOut)) (t T : ℕ) (τ : ℕ → ℕ)
    (pis : ℕ → List ℕ) (mus : ℕ → FMat) (i i' : Fin T) :
    decMat (decFp p) T T (rMatL p alt t T τ pis mus) i i' =
      entF p alt t τ (fun s l => (fixPerm (aA alt s) (pis s)).getD l 0)
        (fun s k k' => (velt ((mus s).getD k []) k' : ZMod p)) i i' := by
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  simp only [decMat, rMatL]
  rw [FqLA.getD_map_range _ _ _ i.2, FqLA.getD_map_range _ _ _ i'.2]
  unfold entryL entF
  cases ownerA alt t i' with
  | none => simp [decFp]
  | some s =>
    simp only
    split_ifs <;> simp [decFp, hp, ZMod.natCast_mod]

/-- **The matrix `entF` on the copy of a block** (`thm:alternating-dominant-actions`): it maps
`A_s ∋ Y ↦ perm(π) ⊗ μ Y ∈ A_{τ s}` when `σ_s` and `μ_s` list `π` and `μ`. -/
theorem entF_mulVec (alt : List (Option AltBlockOut)) {t : ℕ}
    {τ : ℕ → ℕ} {σ : ℕ → ℕ → ℕ} {μe : ℕ → ℕ → ℕ → ZMod p} {s : ℕ} (hs : s < t)
    {a m : ℕ} {rest rest' : FMat × List FMat × List (List ℕ) × List FMat}
    (hb : alt.getD s none = some (a, m, rest))
    (hb' : alt.getD (τ s) none = some (a, m, rest')) (π : Equiv.Perm (Fin a))
    (μ : Matrix (Fin m) (Fin m) (ZMod p)) (hσ : ∀ l (hl : l < a), σ s l = (π ⟨l, hl⟩ : ℕ))
    (hμ : ∀ k k' (hk : k < m) (hk' : k' < m), μe s k k' = μ ⟨k, hk⟩ ⟨k', hk'⟩)
    (Y : Tens p a m) :
    (Matrix.of fun i i' : Fin (altTotal alt) => entF p alt t τ σ μe i i') *ᵥ altEmbed alt s Y =
      altEmbed alt (τ s) (permTens π μ Y) := by
  classical
  have hsz := szA_of_some alt hb
  have hsz' := szA_of_some alt hb'
  have hmA := mA_of_some alt hb
  have hO := off_add_le_total alt hb
  simp only at hsz hsz' hmA hO
  rw [← offA_eq] at hO
  -- the entries in the columns of the copy of `s`
  have hcol : ∀ (i : ℕ) (jl : Fin a) (k : Fin m),
      entF p alt t τ σ μe i (offA alt s + (k + m * jl)) =
        if inBlk alt (τ s) i = true ∧ (i - offA alt (τ s)) / m = σ s jl then
          μe s ((i - offA alt (τ s)) % m) k else 0 := by
    intro i jl k
    have hq : (k : ℕ) + m * jl < a * m := by
      have := jl.2; have := k.2
      calc (k : ℕ) + m * jl < m + m * jl := by omega
        _ = m * (jl + 1) := by ring
        _ ≤ m * a := Nat.mul_le_mul_left _ (by omega)
        _ = a * m := by ring
    have hin : inBlk alt s (offA alt s + (k + m * jl)) = true := by
      rw [inBlk_iff, hsz]; omega
    have hm0 : 0 < m := by have := k.2; omega
    have hdiv : (k + m * jl) / m = jl := by
      rw [Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt k.2, zero_add]
    have hmod : (k + m * jl) % m = k := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt k.2]
    unfold entF
    rw [ownerA_eq alt hs hin]
    simp only [hmA, Nat.add_sub_cancel_left, hdiv, hmod]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  -- reindex the sum over the copy of `s`
  let e : Fin (a * m) ↪ Fin (altTotal alt) :=
    ⟨fun q => ⟨offA alt s + q, by have := q.2; omega⟩, fun q q' h => by
      have := congrArg Fin.val h; simp at this; exact Fin.ext this⟩
  have hsum : ∑ i' : Fin (altTotal alt), entF p alt t τ σ μe i i' * altEmbed alt s Y i' =
      ∑ q : Fin (a * m), entF p alt t τ σ μe i (offA alt s + q) * flattenT Y q := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map]
    · refine Finset.sum_congr rfl fun q _ => ?_
      congr 1
      have hq := q.2
      have h1 : altOffset alt s ≤ ((e q : Fin (altTotal alt)) : ℕ) ∧
          ((e q : Fin (altTotal alt)) : ℕ) < altOffset alt s + a * m := by
        show altOffset alt s ≤ offA alt s + q ∧ offA alt s + q < altOffset alt s + a * m
        rw [offA_eq]; omega
      simp only [altEmbed, h1, and_self, ↓reduceDIte]
      congr 1
      apply Fin.ext
      show offA alt s + q - altOffset alt s = q
      rw [offA_eq]; omega
    · intro i' _ hi'
      have hne : ¬ (altOffset alt s ≤ (i' : ℕ) ∧ (i' : ℕ) < altOffset alt s + a * m) := by
        rintro ⟨h1, h2⟩
        apply hi'
        refine Finset.mem_map.2 ⟨⟨i' - altOffset alt s, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        simp only [e, Function.Embedding.coeFn_mk, offA_eq]
        omega
      simp only [altEmbed, hne, ↓reduceDIte, mul_zero]
  rw [hsum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [finProdFinEquiv_apply_val]
  have hflat : ∀ (jl : Fin a) (k : Fin m), flattenT Y (finProdFinEquiv (jl, k)) = Y jl k := by
    intro jl k
    simp [flattenT]
  simp only [hflat, hcol]
  -- the target copy
  by_cases hi : inBlk alt (τ s) i = true
  · have hi' := (inBlk_iff alt _ _).1 hi
    rw [hsz'] at hi'
    set q := (i : ℕ) - offA alt (τ s) with hqdef
    have hqlt : q < a * m := by omega
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · rw [h0] at hqlt; simp at hqlt
      · exact h0
    have hjl : q / m < a := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hqlt)
    have hk : q % m < m := Nat.mod_lt _ hm0
    have hrhs : altEmbed alt (τ s) (permTens π μ Y) i = permTens π μ Y ⟨q / m, hjl⟩ ⟨q % m, hk⟩ := by
      simp only [altEmbed]
      have hc : altOffset alt (τ s) ≤ (i : ℕ) ∧ (i : ℕ) < altOffset alt (τ s) + a * m := by
        rw [← offA_eq]; omega
      simp only [hc, and_self, ↓reduceDIte, flattenT]
      congr 1 <;> apply Fin.ext <;>
        simp [finProdFinEquiv_symm_apply, Fin.divNat, Fin.modNat, hqdef, offA_eq]
    rw [hrhs]
    simp only [hi, true_and, permTens, Matrix.mulVec, dotProduct]
    have hσ' : ∀ jl : Fin a, (q / m = σ s jl) ↔ jl = π.symm ⟨q / m, hjl⟩ := by
      intro jl
      rw [hσ jl jl.2, Equiv.eq_symm_apply]
      constructor
      · intro h; exact Fin.ext h.symm
      · intro h; rw [h]
    simp_rw [hσ', ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hμ _ _ hk k.2]
  · have hi' : ¬ (altOffset alt (τ s) ≤ (i : ℕ) ∧ (i : ℕ) < altOffset alt (τ s) + a * m) := by
      rintro ⟨h1, h2⟩
      apply hi
      rw [inBlk_iff, hsz', offA_eq]
      exact ⟨h1, h2⟩
    simp only [altEmbed, hi', ↓reduceDIte]
    simp [hi]

/-- **Matrices agreeing on every copy are equal.** -/
theorem matrix_ext_alt (alt : List (Option AltBlockOut)) {t : ℕ} (hlen : alt.length = t)
    {A B : Matrix (Fin (altTotal alt)) (Fin (altTotal alt)) (ZMod p)}
    (h : ∀ s < t, ∀ b : AltBlockOut, alt.getD s none = some b →
      ∀ Y : Tens p b.1 b.2.1, A *ᵥ altEmbed alt s Y = B *ᵥ altEmbed alt s Y) : A = B := by
  classical
  ext i i'
  have hi'T : (i' : ℕ) < offA alt t := by rw [← hlen, ← altTotal_eq]; exact i'.2
  obtain ⟨s, hs, hin⟩ := ownerA_cover alt hi'T
  have hin' := (inBlk_iff alt _ _).1 hin
  obtain ⟨b, hb⟩ := some_of_szA_pos alt (by omega : 0 < szA alt s)
  rw [szA_of_some alt hb] at hin'
  set q := (i' : ℕ) - offA alt s with hqdef
  have hqlt : q < b.1 * b.2.1 := by omega
  have hm0 : 0 < b.2.1 := by
    rcases Nat.eq_zero_or_pos b.2.1 with h0 | h0
    · rw [h0] at hqlt; simp at hqlt
    · exact h0
  let v : Fin (b.1 * b.2.1) → ZMod p := Pi.single ⟨q, hqlt⟩ 1
  let Y : Tens p b.1 b.2.1 := fun jl k => v (finProdFinEquiv (jl, k))
  have hflat : flattenT Y = v := by
    funext x
    simp only [flattenT, Y, Prod.mk.eta, Equiv.apply_symm_apply]
  have hY : altEmbed alt s Y = Pi.single i' 1 := by
    funext j
    by_cases hj : altOffset alt s ≤ (j : ℕ) ∧ (j : ℕ) < altOffset alt s + b.1 * b.2.1
    · simp only [altEmbed, hj, and_self, ↓reduceDIte, hflat, v]
      by_cases hji : j = i'
      · subst hji
        rw [Pi.single_eq_same]
        have : (⟨(j : ℕ) - altOffset alt s, by omega⟩ : Fin (b.1 * b.2.1)) = ⟨q, hqlt⟩ :=
          Fin.ext (by simp [hqdef, offA_eq])
        rw [this, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne]
        intro hjq
        apply hji
        apply Fin.ext
        have := congrArg Fin.val hjq
        have hoe := offA_eq alt s
        simp only [hqdef] at this
        omega
    · simp only [altEmbed, hj, ↓reduceDIte]
      rw [Pi.single_eq_of_ne]
      rintro rfl
      exact hj ⟨by rw [← offA_eq]; exact hin'.1, by rw [← offA_eq]; exact hin'.2⟩
  have := congrFun (h s hs b hb Y) i
  rw [hY, mulVec_single_one, mulVec_single_one] at this
  exact this

end Entries

end GroupIso.W4AltDom
