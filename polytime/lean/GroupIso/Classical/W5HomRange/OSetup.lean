import GroupIso.Classical.W5HomRange.OEta

/-!
# The orthogonal frame and the reflection equations of an intertwiner

Helpers for the orthogonal case of `GroupIso.Classical.odd_same_factor_hom_range`
(`tensor:insertion-support`), namespace `GroupIso.W5HomRange`.

* `orth_frame_R`: an orthogonal frame of `Q` with more than sixteen weights equal to `1` (from
  `orthogonal_frame`, rescaling the vectors of square value).
* `orthEqs_of_equiv`: the coordinates of an intertwiner, written in the module frames, satisfy the
  reflection equations `OrthEqs` (`reflPair_mem_omega`, `twFrame_mul`, `conjF_coefAt`,
  `coefAt_mul_restrict`).
* `testMats_refl`: the reflection in `e_z - s e_x - t e_y` has the frame actions required by
  `o_induct`.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical QuadraticMap
open scoped TensorProduct

section FrameR

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

/-- **An orthogonal frame with many unit weights.** -/
theorem orth_frame_R {p : ℕ} [CharP K p] (hp : p ≠ 2) (Q : QuadraticForm K (Fin n → K))
    (hQ : (ClForm.orthogonal Q).Valid) (hn : 35 ≤ n) :
    ∃ P : GL (Fin n) K, (∀ i j, i ≠ j → polar Q (colv P i) (colv P j) = 0) ∧
      ∃ R : Finset (Fin n), 16 < R.card ∧ ∀ i ∈ R, wts Q P i = 1 := by
  classical
  obtain ⟨P₀, hP₀, hsq, -⟩ := orthogonal_frame (r := 8) hp Q hQ (by omega)
  have hne : ∀ i, Q (colv P₀ i) ≠ 0 := P6bDerTr.map_col_ne_zero hQ P₀ hP₀
  let sc : Fin n → K := fun i =>
    if h : IsSquare (Q (colv P₀ i)) then (Classical.choose h)⁻¹ else 1
  have hsc : ∀ i, sc i ≠ 0 := fun i => by
    simp only [sc]
    split_ifs with h
    · refine inv_ne_zero fun h0 => hne i ?_
      rw [Classical.choose_spec h, h0, mul_zero]
    · exact one_ne_zero
  set P := P₀ * dGL sc hsc
  have hcol : ∀ i, colv P i = sc i • colv P₀ i := fun i => by
    simp only [colv, P, Units.val_mul, ← Matrix.mulVec_mulVec]
    rw [← Matrix.mulVec_smul]
    congr 1
    ext j
    by_cases h : j = i
    · subst h; simp [dGL, Matrix.mulVec_diagonal]
    · simp [dGL, Matrix.mulVec_diagonal, h]
  refine ⟨P, fun i j hij => ?_, Finset.univ.filter fun i => IsSquare (Q (colv P₀ i)),
    by omega, fun i hi => ?_⟩
  · rw [hcol, hcol, polar_smul_left, polar_smul_right, hP₀ i j hij, smul_zero, smul_zero]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [wts, hcol, QuadraticMap.map_smul, smul_eq_mul, sc, hi,
      dite_eq_left]
    have h := Classical.choose_spec hi
    generalize Classical.choose hi = r at h ⊢
    have h0 : r ≠ 0 := fun h0 => hne i (by rw [h, h0, mul_zero])
    rw [h]
    field_simp

end FrameR

section Eqs

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {t : ℕ}
  {ns : Fin t → ℕ} {Fm : ∀ i, ClForm K (ns i)}

omit [Fintype K] in
/-- The frame action of an element of `D` on the module `V_d^{[r]}`. -/
theorem twFrame_act (h2 : (2 : K) ≠ 0) (k : Fin t) (Q : QuadraticForm K (Fin (ns k) → K))
    (hk : Fm k = .orthogonal Q) (P : GL (Fin (ns k)) K)
    (hP : ∀ i j, i ≠ j → polar Q (colv P i) (colv P j) = 0) (hw : ∀ i, wts Q P i ≠ 0)
    (r : ℕ) (d : Bool) (g : KProd K ns Fm) :
    tw p r d ((g k : (Fm k).derived) : GL (Fin (ns k)) K) *
        (twFrame p P (wts Q P) hw r d : Matrix (Fin (ns k)) (Fin (ns k)) K) =
      (twFrame p P (wts Q P) hw r d : Matrix (Fin (ns k)) (Fin (ns k)) K) *
        ((P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P : GL (Fin (ns k)) K) :
          Matrix (Fin (ns k)) (Fin (ns k)) K).map (iterateFrobenius K p r) := by
  have hfull : ∀ x : GL (Fin (ns k)) K, x ∈ (Fm k).full → x ∈ oG Q := by
    rw [hk]; exact fun x hx => hx
  have hO : ((g k : (Fm k).derived) : GL (Fin (ns k)) K) ∈ oG Q :=
    hfull _ ((Fm k).derived_le_full (g k).2)
  exact twFrame_mul P (wts Q P) hw r d _ (frame_orth h2 P hP hO)

/-- The intertwining property in matrix form. -/
def MatEquiv (k : Fin t) (r₀ r₁ r₂ r₃ : ℕ) (d₀ d₁ d₂ d₃ : Bool)
    (Ψ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K)))) : Prop :=
  ∀ g : KProd K ns Fm, Ψ ∘ₗ Matrix.toLin' (tw p r₀ d₀ ((g k : (Fm k).derived) : GL _ K)) =
    map3 (tw p r₁ d₁ ((g k : (Fm k).derived) : GL _ K))
      (tw p r₂ d₂ ((g k : (Fm k).derived) : GL _ K))
      (tw p r₃ d₃ ((g k : (Fm k).derived) : GL _ K)) ∘ₗ Ψ

/-- **The reflection equations of an intertwiner.** -/
theorem orthEqs_of_equiv (hp : p ≠ 2) (k : Fin t) (Q : QuadraticForm K (Fin (ns k) → K))
    (hk : Fm k = .orthogonal Q) (P : GL (Fin (ns k)) K)
    (hP : ∀ i j, i ≠ j → polar Q (colv P i) (colv P j) = 0) (hw : ∀ i, wts Q P i ≠ 0)
    (R : Finset (Fin (ns k))) (hR : ∀ i ∈ R, wts Q P i = 1) (r₀ r₁ r₂ r₃ : ℕ)
    (d₀ d₁ d₂ d₃ : Bool)
    (Ψ : (Fin (ns k) → K) →ₗ[K]
      ((Fin (ns k) → K) ⊗[K] ((Fin (ns k) → K) ⊗[K] (Fin (ns k) → K))))
    (hΨ : MatEquiv (p := p) (Fm := Fm) k r₀ r₁ r₂ r₃ d₀ d₁ d₂ d₃ Ψ) :
    OrthEqs (wts Q P) R (iterateFrobenius K p r₀) (iterateFrobenius K p r₁)
      (iterateFrobenius K p r₂) (iterateFrobenius K p r₃)
      (fun a i j l => cf i j l (conjMapF (twFrame p P (wts Q P) hw r₀ d₀)
        (twFrame p P (wts Q P) hw r₁ d₁) (twFrame p P (wts Q P) hw r₂ d₂)
        (twFrame p P (wts Q P) hw r₃ d₃) Ψ (ev a))) := by
  classical
  have h2 := two_ne_zero_of_ne (K := K) hp
  have hK : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hp
  intro u p' q' hu hp' hq' hpq hup huq a i j l ha ha' hi hi' hj hj' hl hl'
  obtain ⟨s, s', hss⟩ := P6bDerTr.exists_sq_add_sq hK (Qw (wts Q P) u)
  set u' : Fin (ns k) → K := Pi.single p' s + Pi.single q' s'
  have hQu' : Qw (wts Q P) u = Qw (wts Q P) u' := by
    rw [Qw_two _ hpq (hR p' hp') (hR q' hq'), hss]
  obtain ⟨M, hMΩ, hMv⟩ := reflPair_mem_omega hp P hP hu hQu'
  have hMk : P * M * P⁻¹ ∈ (Fm k).derived := by rw [hk]; exact hMΩ
  set g : KProd K ns Fm := Pi.mulSingle k ⟨P * M * P⁻¹, hMk⟩
  have hgk : ((g k : (Fm k).derived) : GL (Fin (ns k)) K) = P * M * P⁻¹ := by simp [g]
  have hM' : P⁻¹ * ((g k : (Fm k).derived) : GL (Fin (ns k)) K) * P = M := by
    rw [hgk]; group
  have hact := fun r d => twFrame_act (p := p) h2 k Q hk P hP hw r d g
  simp only [hM'] at hact
  have e := conjF_coefAt _ _ _ _ Ψ (hΨ g) (hact r₀ d₀) (hact r₁ d₁) (hact r₂ d₂) (hact r₃ d₃)
    a i j l
  simp only [hMv, Matrix.map_mul, reflM_map] at e
  set S : Finset (Fin (ns k)) := Finset.univ.filter fun i => u i ≠ 0
  set S' : Finset (Fin (ns k)) := {p', q'}
  have hd : Disjoint S S' := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hc hc'
    rcases hc' with rfl | rfl
    · exact hc hup
    · exact hc huq
  have hsuppA : ∀ f : K →+* K, Supp S (reflM (fun c => f (wts Q P c)) (fun c => f (u c))) :=
    fun f => supp_reflM _ _ S fun c hc => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
      rw [hc, map_zero]
  have hsuppB : ∀ f : K →+* K, Supp S' (reflM (fun c => f (wts Q P c)) (fun c => f (u' c))) :=
    fun f => supp_reflM _ _ S' fun c hc => by
      simp only [S', Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      simp [u', hc.1, hc.2]
  have hnot : ∀ c, c ≠ p' → c ≠ q' → c ∉ S' := fun c h1 h2 => by
    simp [S', h1, h2]
  exact coefAt_mul_restrict hd (hsuppA _) (hsuppA _) (hsuppA _) (hsuppB _) (hsuppB _)
    (hsuppB _) (hsuppB _) (hnot a ha ha') (hnot i hi hi') (hnot j hj hj') (hnot l hl hl') e

end Eqs

section Test

variable {K : Type} [Field K] {n : ℕ}

/-- The vector `e_z - s e_x - t e_y`. -/
def uz (z x y : Fin n) (s t : K) : Fin n → K :=
  Pi.single z 1 + Pi.single x (-s) + Pi.single y (-t)

theorem uz_apply (z x y : Fin n) (s t : K) (i : Fin n) :
    uz z x y s t i = (if i = z then 1 else 0) + (if i = x then -s else 0) +
      (if i = y then -t else 0) := by
  simp [uz, Pi.single_apply]

theorem comp_uz (f : K →+* K) (z x y : Fin n) (s t : K) :
    (fun k => f (uz z x y s t k)) = uz z x y (f s) (f t) := by
  ext k; simp only [uz_apply]; split_ifs <;> simp

theorem Qw_uz (w' : Fin n → K) {z x y : Fin n} (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y)
    (hx : w' x = 1) (hy : w' y = 1) (s t : K) :
    Qw w' (uz z x y s t) = w' z + s * s + t * t := by
  have hx' : x ∈ Finset.univ.erase z := by simp [Ne.symm hzx]
  have hy' : y ∈ (Finset.univ.erase z).erase x := by simp [Ne.symm hzy, Ne.symm hxy]
  rw [Qw, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), ← Finset.add_sum_erase _ _ hx',
    ← Finset.add_sum_erase _ _ hy', Finset.sum_eq_zero fun c hc => ?_]
  · simp [uz_apply, hzx, hzy, hxy, Ne.symm hzx, Ne.symm hzy, Ne.symm hxy, hx, hy]; ring
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
    simp [uz_apply, hc.1, hc.2.1, hc.2.2]

/-- **The test matrices of `o_induct`.** -/
theorem testMats_refl (R : Finset (Fin n)) (w : Fin n → K) (f₀ f₁ f₂ f₃ : K →+* K)
    {z x y : Fin n} (hxR : x ∈ R) (hyR : y ∈ R) (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y)
    (hwx : w x = 1) (hwy : w y = 1) (hwz : w z ≠ 0) (h2 : (2 : K) ≠ 0) {s t : K}
    (hs : s ≠ 0) (hst : s * s + t * t = w z) :
    TestMats R z x y
      (reflM (fun c => f₀ (w c)) (fun c => f₀ (uz z x y s t c)))
      (reflM (fun c => f₁ (w c)) (fun c => f₁ (uz z x y s t c)))
      (reflM (fun c => f₂ (w c)) (fun c => f₂ (uz z x y s t c)))
      (reflM (fun c => f₃ (w c)) (fun c => f₃ (uz z x y s t c))) := by
  have hQ : ∀ f : K →+* K, Qw (fun c => f (w c)) (uz z x y (f s) (f t)) = 2 * f (w z) := by
    intro f
    rw [Qw_uz _ hzx hzy hxy (by simp [hwx]) (by simp [hwy])]
    have := congrArg f hst
    simp only [map_add, map_mul] at this
    linear_combination this
  have hfz : ∀ f : K →+* K, f (w z) ≠ 0 := fun f => (map_ne_zero f).2 hwz
  have entry : ∀ (f : K →+* K) (i j : Fin n),
      reflM (fun c => f (w c)) (fun c => f (uz z x y s t c)) i j =
        (1 : Matrix (Fin n) (Fin n) K) i j -
          2 / (2 * f (w z)) * uz z x y (f s) (f t) i * (f (w j) * uz z x y (f s) (f t) j) := by
    intro f i j
    rw [comp_uz, reflM, of_apply, hQ]
  have mem3 : ∀ N ∈ [reflM (fun c => f₁ (w c)) (fun c => f₁ (uz z x y s t c)),
      reflM (fun c => f₂ (w c)) (fun c => f₂ (uz z x y s t c)),
      reflM (fun c => f₃ (w c)) (fun c => f₃ (uz z x y s t c))],
      ∃ f : K →+* K, N = reflM (fun c => f (w c)) (fun c => f (uz z x y s t c)) := by
    intro N hN
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hN
    rcases hN with rfl | rfl | rfl
    exacts [⟨f₁, rfl⟩, ⟨f₂, rfl⟩, ⟨f₃, rfl⟩]
  refine ⟨hxR, hyR, hxy, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN b hbx hby hbz i''
    obtain ⟨f, rfl⟩ := mem3 N hN
    rw [entry]; simp [uz_apply, hbx, hby, hbz]
  · intro N hN i'' hne
    obtain ⟨f, rfl⟩ := mem3 N hN
    by_contra hc
    simp only [not_or] at hc
    rw [entry] at hne
    apply hne
    simp [uz_apply, hc.1, hc.2.1, hc.2.2, Ne.symm hc.1]
  · intro N hN
    obtain ⟨f, rfl⟩ := mem3 N hN
    rw [entry]
    have hfs : f s ≠ 0 := (map_ne_zero f).2 hs
    have := hfz f
    have hv : (1 : Matrix (Fin n) (Fin n) K) x z -
        2 / (2 * f (w z)) * uz z x y (f s) (f t) x * (f (w z) * uz z x y (f s) (f t) z) =
        f s := by
      simp only [uz_apply, hzx, hzy, hxy, Ne.symm hzx, ↓reduceIte,
        Matrix.one_apply_ne (Ne.symm hzx)]
      field_simp
      ring
    rw [hv]; exact hfs
  · intro b hbx hby hbz a'
    rw [entry]; simp [uz_apply, hbx, hby, hbz]
  · intro a' hne
    rw [entry] at hne
    by_contra hc
    simp only [not_or] at hc
    apply hne
    have := hfz f₀
    by_cases haz : a' = z
    · subst haz
      simp only [uz_apply, hzx, hzy, ↓reduceIte, Matrix.one_apply_eq]
      field_simp; ring
    · simp [uz_apply, haz, hc.1, hc.2, Matrix.one_apply_ne haz]

end Test

end GroupIso.W5HomRange
