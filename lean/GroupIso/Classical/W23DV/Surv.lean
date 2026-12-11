import GroupIso.Classical.W23DV.Retract

/-!
# The survivors on the product category (wave 23, key DV)

Proof of display (tensor:sp-functor), `tensor:sp-cubic-cohomology`, fourth part (`tensor:sp-cubic-cohomology`). For
a slot choice `τ` that is an involution, the chosen slots form three variables; after
`GroupIso/Classical/W23DV/Retract.lean` the `τ`-part of a derivation becomes a derivation on the
product category `𝓔 × (Fin 2 → 𝓔)` from `K[Scp]` (the blocks of `S9` on the chosen slots) to the
twisted tensor product `Ycp`. The active variable `U` is the one in the fixed slot `(r, r)`
(`r = σ.symm none`, `τ r = r`), so it only enters `Scp` through `K[Λ²U]`.

* `hhom_cp`: natural maps `K[Scp](-, W) → Ycp(-, W')` in `U` vanish (`Hom(K[Λ²], I_a ⊗ N) = 0`,
  `tensor:sp-cubic-cohomology`: test with `U → K` and the zero scalar on `K`);
* `slice_cp`: every slice is inner as soon as the slice at `p₀ = (K, K)` is inner (coordinate
  functionals `W_k → K` determine everything, `tensor:sp-cubic-cohomology`).
-/

namespace GroupIso.W23DV

open CategoryTheory

variable {K : Type} [Field K]

section Basic

/-- The one-dimensional coordinate space `K¹`. -/
abbrev O1 : FinV K := ⟨Fin 1⟩

/-- The zero endomorphism of `K¹`. -/
abbrev z0 : (O1 : FinV K) ⟶ O1 := FinV.hom (0 : Matrix (Fin 1) (Fin 1) K)

/-- The parameter object `p₀ = (K¹, K¹)`. -/
abbrev p0 : Fin 2 → FinV K := fun _ => O1

theorem alt_eq_zero_of_subsingleton {α : Type} [Subsingleton α] {M : Matrix α α K}
    (hM : IsAltMat K M) : M = 0 := by
  ext i j
  rw [Subsingleton.elim i j, hM.2 j]
  rfl

/-- `S9(F) = id` if every component of `F` is the identity or lives on a degenerate space. -/
theorem S9_map_eq_self {V : Fin 3 → Fin 3 → FinV K} (F : V ⟶ V)
    (hd : ∀ a, F a a = 𝟙 _ ∨ Subsingleton (V a a).α)
    (he : ∀ e : Edge, (F e.1.1 e.1.2 = 𝟙 _ ∧ F e.1.2 e.1.1 = 𝟙 _) ∨
      IsEmpty (V e.1.1 e.1.2).α ∨ IsEmpty (V e.1.2 e.1.1).α)
    (M : (S9 K).obj V) : (S9 K).map F M = M := by
  refine Prod.ext (funext fun a => Subtype.ext ?_) (funext fun e => ?_)
  · rw [S9_map_fst]
    rcases hd a with h | h
    · rw [h, FinV.id_mat, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    · rw [alt_eq_zero_of_subsingleton (M.1 a).2]
      simp
  · rw [S9_map_snd]
    rcases he e with ⟨h1, h2⟩ | h | h
    · rw [h1, h2, FinV.id_mat, FinV.id_mat, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
    · ext i j
      exact isEmptyElim i
    · ext i j
      exact isEmptyElim j

end Basic

section CP

variable [CharP K 2] (τ : Fin 3 → Fin 3) (σ : Fin 3 ≃ Option (Fin 2)) (tw : Fin 3 → ℕ)

/-- The blocks of `S9` on the chosen slots, on `𝓔 × (Fin 2 → 𝓔)`. -/
abbrev Scp : SFun (FinV K × (Fin 2 → FinV K)) := ((S9 K).comp (G3 τ)).comp (Ecp σ)

/-- The twisted tensor product in the three variables, on `𝓔 × (Fin 2 → 𝓔)`. -/
noncomputable abbrev Ycp : KFun K (FinV K × (Fin 2 → FinV K)) := (twO (tw ∘ σ.symm)).comp E'

theorem Ycp_map_apply {d d' : FinV K × (Fin 2 → FinV K)} (m : d ⟶ d')
    (v : (Ycp (K := K) σ tw).obj d) (y : ∀ o, (Zof d'.1 d'.2 o).α) :
    (Ycp σ tw).map m v y =
      ∑ x, (∏ o, FinV.mat (Zmap m o) (y o) (x o) ^ 2 ^ (tw ∘ σ.symm) o) * v x := rfl

/-- The zero scalar on the active variable kills the target. -/
theorem Ycp_z0 (p' : Fin 2 → FinV K) (v : (Ycp (K := K) σ tw).obj (O1, p')) :
    (Ycp σ tw).map (prodHom z0 (𝟙 p')) v = 0 := by
  funext y
  refine (Ycp_map_apply σ tw _ v y).trans (Finset.sum_eq_zero fun x _ => ?_)
  have h0 : (∏ o, FinV.mat (Zmap (prodHom (z0 (K := K)) (𝟙 p')) o) (y o) (x o) ^
      2 ^ (tw ∘ σ.symm) o) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
    show (0 : K) ^ _ = 0
    exact zero_pow (by positivity)
  simp only [h0, zero_mul]

omit [CharP K 2] in
theorem ite_pow_two_pow (P : Prop) [Decidable P] (t : ℕ) :
    (if P then (1 : K) else 0) ^ 2 ^ t = if P then 1 else 0 := by
  split_ifs <;> simp

/-- The coordinate functional `U → K¹` at `u₀`. -/
def rowSel {U : FinV K} (u₀ : U.α) : U ⟶ O1 :=
  FinV.hom (Matrix.of fun (_ : Fin 1) (u : U.α) => if u = u₀ then (1 : K) else 0)

/-- Replace the active coordinate by the point of `K¹`. -/
def ySel {U : FinV K} {p' : Fin 2 → FinV K} (y : ∀ o, (Zof U p' o).α) :
    ∀ o, (Zof (O1 : FinV K) p' o).α := fun o =>
  Option.rec (motive := fun o => (Zof (O1 : FinV K) p' o).α) (0 : Fin 1) (fun k => y (some k)) o

/-- Maps to `K¹` separate the target. -/
theorem Ycp_sep (U : FinV K) (p' : Fin 2 → FinV K) (v : (Ycp (K := K) σ tw).obj (U, p'))
    (h : ∀ ℓ : U ⟶ O1, (Ycp σ tw).map (prodHom ℓ (𝟙 p')) v = 0) : v = 0 := by
  funext y
  have e : (Ycp σ tw).map (prodHom (rowSel (y none)) (𝟙 p')) v (ySel y) = 0 := by
    rw [h (rowSel (y none))]
    rfl
  show v y = 0
  have key : v y = (Ycp σ tw).map (prodHom (rowSel (y none)) (𝟙 p')) v (ySel y) := by
    rw [Ycp_map_apply]
    symm
    rw [Finset.sum_eq_single y]
    · have h1 : (∏ o, FinV.mat (Zmap (prodHom (rowSel (y none)) (𝟙 p')) o) (ySel y o) (y o) ^
          2 ^ (tw ∘ σ.symm) o) = 1 := by
        refine Finset.prod_eq_one fun o _ => ?_
        cases o with
        | none =>
          show (if y none = y none then (1 : K) else 0) ^ _ = 1
          simp
        | some k =>
          show (1 : Matrix (p' k).α (p' k).α K) (y (some k)) (y (some k)) ^ _ = 1
          simp
      rw [h1, one_mul]
    · intro x _ hx
      obtain ⟨o, ho⟩ : ∃ o, x o ≠ y o := by
        by_contra hc
        push Not at hc
        exact hx (funext hc)
      have h0 : (∏ o, FinV.mat (Zmap (prodHom (rowSel (y none)) (𝟙 p')) o) (ySel y o) (x o) ^
          2 ^ (tw ∘ σ.symm) o) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ o) ?_
        cases o with
        | none =>
          show (if x none = y none then (1 : K) else 0) ^ _ = 0
          simp [ho]
        | some k =>
          show (1 : Matrix (p' k).α (p' k).α K) (y (some k)) (x (some k)) ^ _ = 0
          simp [Ne.symm ho]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact key.trans e

omit [CharP K 2] in
theorem Zmap_fst_id {U : FinV K} {W : Fin 2 → FinV K} (f : U ⟶ U) :
    ∀ o : Option (Fin 2), o ≠ none →
      Zmap (d := (U, W)) (d' := (U, W)) (prodHom f (𝟙 W)) o = 𝟙 (Zof U W o) := by
  rintro (_ | k) h
  · exact absurd rfl h
  · rfl

omit [CharP K 2] in
theorem G3_map_id {Z : Fin 3 → FinV K} (f : Z ⟶ Z) (i s : Fin 3) (h : f i = 𝟙 _) :
    (G3 τ).map f i s = 𝟙 _ := by
  refine FinV.hom_ext fun x y => ?_
  show FinV.mat (f i) x.1 y.1 = (1 : Matrix {_x : (Z i).α // s = τ i} _ K) x y
  simp only [h, FinV.id_mat, Matrix.one_apply, Subtype.ext_iff]

omit [Field K] [CharP K 2] in
theorem Zof_none_subsingleton (W : Fin 2 → FinV K) :
    ∀ o : Option (Fin 2), o = none → Subsingleton (Zof (O1 : FinV K) W o).α := by
  rintro _ rfl
  exact inferInstanceAs (Subsingleton (Fin 1))

omit [Field K] [CharP K 2] in
theorem Zof_some_subsingleton (U : FinV K) :
    ∀ o : Option (Fin 2), o ≠ none → Subsingleton (Zof U (p0 (K := K)) o).α := by
  rintro (_ | k) h
  · exact absurd rfl h
  · exact inferInstanceAs (Subsingleton (Fin 1))

omit [CharP K 2] in
/-- The zero scalar on the active variable fixes the source on `K¹` (its only block there is
`Λ²K = 0`). -/
theorem Scp_z0 (hτr : τ (σ.symm none) = σ.symm none) (p : Fin 2 → FinV K)
    (s : (Scp (K := K) τ σ).obj (O1, p)) :
    (Scp τ σ).map (prodHom z0 (𝟙 p)) s = s := by
  refine S9_map_eq_self _ (fun a => ?_) (fun e => ?_) s
  · by_cases ha : σ a = none
    · right
      have := Zof_none_subsingleton (K := K) p (σ a) ha
      exact inferInstanceAs (Subsingleton {_x : (Zof (O1 : FinV K) p (σ a)).α // a = τ a})
    · left
      exact G3_map_id τ _ a a (Zmap_fst_id _ _ ha)
  · obtain ⟨⟨a, b⟩, hab⟩ := e
    by_cases ha : σ a = none
    · right; left
      have hra : a = σ.symm none := (Equiv.eq_symm_apply σ).2 ha
      refine ⟨fun x => ?_⟩
      have hx : b = τ a := x.2
      rw [hra, hτr, ← hra] at hx
      exact absurd hab (by rw [hx]; exact lt_irrefl a)
    by_cases hb : σ b = none
    · right; right
      have hrb : b = σ.symm none := (Equiv.eq_symm_apply σ).2 hb
      refine ⟨fun x => ?_⟩
      have hx : a = τ b := x.2
      rw [hrb, hτr, ← hrb] at hx
      exact absurd hab (by rw [hx]; exact lt_irrefl b)
    · left
      exact ⟨G3_map_id τ _ a b (Zmap_fst_id _ _ ha), G3_map_id τ _ b a (Zmap_fst_id _ _ hb)⟩

/-- **Natural maps in the active variable vanish** (`tensor:sp-cubic-cohomology`). -/
theorem hhom_cp (hτr : τ (σ.symm none) = σ.symm none) (p p' : Fin 2 → FinV K)
    (φ : ∀ U : FinV K, ((Scp τ σ).lin K).obj (U, p) →ₗ[K] (Ycp σ tw).obj (U, p'))
    (hφ : ∀ (U U' : FinV K) (f : U ⟶ U'), (Ycp σ tw).map (prodHom f (𝟙 p')) ∘ₗ φ U =
      φ U' ∘ₗ ((Scp τ σ).lin K).map (prodHom f (𝟙 p))) (U : FinV K) : φ U = 0 :=
  hom_vanish_lin (Scp τ σ) (Ycp σ tw) O1 z0 p p' (Scp_z0 τ σ hτr p) (Ycp_z0 σ tw p')
    (fun U y => Ycp_sep σ tw U p' y) φ hφ U

/-- The test morphisms `W ⟶ p₀` (coordinate functionals). -/
def tG (W : Fin 2 → FinV K) (n : ∀ k, (W k).α) : W ⟶ p0 := fun k =>
  FinV.hom (Matrix.of fun (_ : Fin 1) (w : (W k).α) => if w = n k then (1 : K) else 0)

/-- The sections `p₀ ⟶ W` (coordinate vectors). -/
def tH (W : Fin 2 → FinV K) (n : ∀ k, (W k).α) : p0 ⟶ W := fun k =>
  FinV.hom (Matrix.of fun (w : (W k).α) (_ : Fin 1) => if w = n k then (1 : K) else 0)

omit [CharP K 2] in
theorem tGH_apply (W : Fin 2 → FinV K) (n : ∀ k, (W k).α) (k : Fin 2) (w w' : (W k).α) :
    FinV.mat ((tG W n ≫ tH W n) k) w w' = if w = n k ∧ w' = n k then 1 else 0 := by
  show (∑ j : Fin 1, (if w = n k then (1 : K) else 0) * if w' = n k then 1 else 0) = _
  rw [Fin.sum_univ_one]
  split_ifs <;> simp_all

/-- The tests detect the target: `Σ_n Ycp(1, g_n ≫ h_n) = id`. -/
theorem Ycp_tests (U : FinV K) (W : Fin 2 → FinV K) (v : (Ycp (K := K) σ tw).obj (U, W)) :
    ∑ n, (Ycp σ tw).map (prodHom (𝟙 U) (tG W n ≫ tH W n)) v = v := by
  classical
  funext y
  refine (Finset.sum_apply y _ _).trans ?_
  have key : ∀ n, (Ycp σ tw).map (prodHom (𝟙 U) (tG W n ≫ tH W n)) v y =
      if (fun k => y (some k)) = n then v y else 0 := by
    intro n
    refine (Ycp_map_apply σ tw _ v y).trans ?_
    refine (Finset.sum_eq_single y (fun x _ hx => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · obtain ⟨o, ho⟩ : ∃ o, x o ≠ y o := by
        by_contra hc
        push Not at hc
        exact hx (funext hc)
      have h0 : (∏ o, FinV.mat (Zmap (prodHom (𝟙 U) (tG W n ≫ tH W n)) o) (y o) (x o) ^
          2 ^ (tw ∘ σ.symm) o) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ o) ?_
        cases o with
        | none =>
          show (1 : Matrix U.α U.α K) (y none) (x none) ^ _ = 0
          simp [Ne.symm ho]
        | some k =>
          show FinV.mat ((tG W n ≫ tH W n) k) (y (some k)) (x (some k)) ^ _ = 0
          simp only [tGH_apply]
          split_ifs with hh
          · exact absurd (hh.2.trans hh.1.symm) ho
          · simp
      simp only [h0, zero_mul]
    · rw [Fintype.prod_option]
      show ((1 : Matrix U.α U.α K) (y none) (y none) ^ _ *
        ∏ k, FinV.mat ((tG W n ≫ tH W n) k) (y (some k)) (y (some k)) ^ _) * v y = _
      simp only [tGH_apply, and_self, ite_pow_two_pow, Matrix.one_apply_eq, one_pow, one_mul]
      by_cases hn : (fun k => y (some k)) = n
      · rw [ite_eq_left hn, Finset.prod_eq_one fun k _ => ite_eq_left (congrFun hn k), one_mul]
      · rw [ite_eq_right hn]
        obtain ⟨k, hk⟩ : ∃ k, y (some k) ≠ n k := by
          by_contra hc
          push Not at hc
          exact hn (funext hc)
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk), zero_mul]
  simp only [key]
  rw [Finset.sum_ite_eq]
  simp

/-- **Slices are detected at `p₀`** (`tensor:sp-cubic-cohomology`): on `𝓔 × (Fin 2 → 𝓔)`, a derivation whose
slice at `p₀` is inner has all slices inner. -/
theorem slice_cp {c : Cochain ((Scp (K := K) τ σ).lin K) (Ycp σ tw)}
    (hc : c ∈ Der ((Scp τ σ).lin K) (Ycp σ tw))
    (h0 : restr (insC p0) _ _ c ∈ LinearMap.range
      (cob (((Scp τ σ).lin K).comp (insC p0)) ((Ycp σ tw).comp (insC p0))))
    (W : Fin 2 → FinV K) :
    restr (insC W) _ _ c ∈ LinearMap.range
      (cob (((Scp τ σ).lin K).comp (insC W)) ((Ycp σ tw).comp (insC W))) :=
  slice_of_tests hc (tG W) (tH W) (fun U y => Ycp_tests σ tw U W y) h0

/-- **Survivors on the product category**: a derivation is inner as soon as its slice at `p₀` is
inner (`tensor:sp-cubic-cohomology`). -/
theorem cob_cp (hτr : τ (σ.symm none) = σ.symm none)
    {c : Cochain ((Scp (K := K) τ σ).lin K) (Ycp σ tw)}
    (hc : c ∈ Der ((Scp τ σ).lin K) (Ycp σ tw))
    (h0 : restr (insC p0) _ _ c ∈ LinearMap.range
      (cob (((Scp τ σ).lin K).comp (insC p0)) ((Ycp σ tw).comp (insC p0)))) :
    c ∈ LinearMap.range (cob ((Scp τ σ).lin K) (Ycp σ tw)) := by
  refine cob_of_prod hc (fun p p' φ hφ U => hhom_cp τ σ tw hτr p p' φ hφ U) (fun W => ?_)
  obtain ⟨h, hh⟩ := slice_cp τ σ tw hc h0 W
  exact ⟨h, fun U U' f => (congrFun (congrFun (congrFun hh U) U') f).symm⟩

/-- The zero scalar on both parameter variables. -/
abbrev zP : (p0 : Fin 2 → FinV K) ⟶ p0 := fun _ => z0

theorem Ycp_zP (U : FinV K) (v : (Ycp (K := K) σ tw).obj (U, p0)) :
    (Ycp σ tw).map (prodHom (𝟙 U) zP) v = 0 := by
  funext y
  refine (Ycp_map_apply σ tw _ v y).trans (Finset.sum_eq_zero fun x _ => ?_)
  have h0 : (∏ o, FinV.mat (Zmap (prodHom (𝟙 U) (zP (K := K))) o) (y o) (x o) ^
      2 ^ (tw ∘ σ.symm) o) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (some 0)) ?_
    show (0 : K) ^ _ = 0
    exact zero_pow (by positivity)
  simp only [h0, zero_mul]

omit [CharP K 2] in
/-- For `τ = id`, the zero scalar on the parameters fixes the source at `p₀` (its parameter
blocks there are `Λ²K = 0`). -/
theorem Scp_zP_triple (hτ : ∀ i, τ i = i) (U : FinV K) (s : (Scp (K := K) τ σ).obj (U, p0)) :
    (Scp τ σ).map (prodHom (𝟙 U) zP) s = s := by
  refine S9_map_eq_self _ (fun a => ?_) (fun e => ?_) s
  · by_cases ha : σ a = none
    · left
      refine G3_map_id τ _ a a ?_
      show Zmap (prodHom (𝟙 U) zP) (σ a) = 𝟙 _
      rw [ha]
      rfl
    · right
      have := Zof_some_subsingleton (K := K) U (σ a) ha
      exact inferInstanceAs (Subsingleton {_x : (Zof U (p0 (K := K)) (σ a)).α // a = τ a})
  · obtain ⟨⟨a, b⟩, hab⟩ := e
    right; left
    refine ⟨fun x => ?_⟩
    have hx : b = τ a := x.2
    rw [hτ] at hx
    exact absurd hab (by rw [hx]; exact lt_irrefl a)

/-- **The triple-singleton term vanishes** (`tensor:sp-cubic-cohomology`): for `τ = id`, every derivation
on the product category is inner. -/
theorem cob_triple (hτ : ∀ i, τ i = i) {c : Cochain ((Scp (K := K) τ σ).lin K) (Ycp σ tw)}
    (hc : c ∈ Der ((Scp τ σ).lin K) (Ycp σ tw)) :
    c ∈ LinearMap.range (cob ((Scp τ σ).lin K) (Ycp σ tw)) := by
  refine cob_cp τ σ tw (hτ _) hc ?_
  have e := slice_rel hc (zP (K := K))
  have e1 : push (((Scp τ σ).lin K).comp (insC p0)) ((Ycp σ tw).pmap zP)
      (restr (insC p0) _ _ c) = 0 := by
    funext U U' f
    refine LinearMap.ext fun x => ?_
    exact Ycp_zP σ tw U' _
  have e2 : pull (((Scp τ σ).lin K).pmap zP) ((Ycp σ tw).comp (insC p0))
      (restr (insC p0) _ _ c) = restr (insC p0) _ _ c := by
    funext U U' f
    refine LinearMap.ext fun x => ?_
    show c _ _ _ (Finsupp.lmapDomain K K ((Scp τ σ).map (prodHom (𝟙 U) zP)) x) = c _ _ _ x
    congr 1
    rw [show (Scp τ σ).map (prodHom (𝟙 U) zP) = id from funext (Scp_zP_triple τ σ hτ U),
      Finsupp.lmapDomain_id]
    rfl
  rw [e1, e2] at e
  exact coh_zero_iff.1 e.symm

end CP

end GroupIso.W23DV
