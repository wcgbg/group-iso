import GroupIso.Classical.W23DV.Surv

/-!
# The pair survivors (wave 23, key DV)

Proof of display (tensor:sp-functor), `tensor:sp-cubic-cohomology`, fifth part (`tensor:sp-cubic-cohomology`).
For the slot choice `τ` swapping two variables `p < q` and fixing `r`, the source on the product
category is `K[Λ²U × (W₀ ⊗ W₁)]` (the diagonal block of `r` and the off-diagonal block of
`(p, q)`). At `p₀ = (K, K)` it splits by the value `t ∈ K` of the off-diagonal entry
(`cob_of_cover` with `ιP t`). Scalars `(s, s')` on `p₀` move the piece `t` to `s s' t` and act on
the target by `s^{2^{a_p}} s'^{2^{a_q}}` (`tensor:sp-cubic-cohomology`: "scalar multiplication by `s` in
either variable"). Hence every piece is determined by the piece `t = 1` (`A₁`), which is a class in
`Ext¹(K[Λ²], I_{a_r})` (`tensor:sp-cubic-cohomology`), and it vanishes if `a_p ≢ a_q`.
-/

namespace GroupIso.W23DV

open CategoryTheory

variable {K : Type} [Field K]

section Transport

/-- The active coordinate inside `Zof`. -/
def zofNone {U : FinV K} {W : Fin 2 → FinV K} :
    ∀ {o : Option (Fin 2)}, o = none → ((Zof U W o).α ≃ U.α)
  | none, _ => Equiv.refl _

/-- A parameter coordinate inside `Zof`. -/
def zofSome {U : FinV K} {W : Fin 2 → FinV K} {k : Fin 2} :
    ∀ {o : Option (Fin 2)}, o = some k → ((Zof U W o).α ≃ (W k).α)
  | some _, rfl => Equiv.refl _

theorem Zmap_none_apply {d d' : FinV K × (Fin 2 → FinV K)} (m : d ⟶ d') {o : Option (Fin 2)}
    (h : o = none) (a : (Zof d'.1 d'.2 o).α) (b : (Zof d.1 d.2 o).α) :
    FinV.mat (Zmap m o) a b = FinV.mat m.1 (zofNone h a) (zofNone h b) := by
  subst h
  rfl

theorem conj_transport {T T' α β : Type} [Fintype T] [Fintype T'] [Fintype α] [Fintype β]
    (e : T ≃ α) (e' : T' ≃ β) (f : Matrix β α K) (M : Matrix α α K) (g : Matrix T' T K)
    (N : Matrix T T K) (hg : ∀ x y, g x y = f (e' x) (e y)) (hN : ∀ x y, N x y = M (e x) (e y))
    (x y : T') : (g * N * g.transpose) x y = (f * M * f.transpose) (e' x) (e' y) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hg, hN]
  refine Fintype.sum_equiv e _ _ (fun z => ?_)
  congr 1
  exact Fintype.sum_equiv e _ _ (fun w => rfl)

/-- The coordinates of the diagonal block of the active variable. -/
def eAct {U : FinV K} {W : Fin 2 → FinV K} {o : Option (Fin 2)} (h : o = none) (P : Prop)
    [Decidable P] (hP : P) : {_x : (Zof U W o).α // P} ≃ U.α :=
  (Equiv.subtypeUnivEquiv (fun _ => hP)).trans (zofNone h)

theorem sum_subsingleton_two {T T' : Type} [Fintype T] [Fintype T'] [Subsingleton T]
    [Subsingleton T'] (F : T → T' → K) (x : T) (y : T') : ∑ x', ∑ y', F x' y' = F x y := by
  rw [Fintype.sum_subsingleton _ x, Fintype.sum_subsingleton _ y]

end Transport

section Pair

variable [CharP K 2] (τ : Fin 3 → Fin 3) (σ : Fin 3 ≃ Option (Fin 2)) (tw : Fin 3 → ℕ)
variable (hτr : τ (σ.symm none) = σ.symm none) (hτp : τ (σ.symm (some 0)) = σ.symm (some 1))
  (hτq : τ (σ.symm (some 1)) = σ.symm (some 0)) (hpq : σ.symm (some 0) < σ.symm (some 1))

include hτp hτq in
theorem fix_none {a : Fin 3} (ha : a = τ a) : σ a = none := by
  rcases h : σ a with _ | k
  · rfl
  · exfalso
    have hk : a = σ.symm (some k) := (Equiv.eq_symm_apply σ).2 h
    rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
    · rw [hk, hτp] at ha
      exact absurd (σ.symm.injective ha) (by simp)
    · rw [hk, hτq] at ha
      exact absurd (σ.symm.injective ha) (by simp)

include hτr hτp hτq hpq in
theorem edge_eq (e : Edge) (he : e.1.2 = τ e.1.1) :
    e.1 = (σ.symm (some 0), σ.symm (some 1)) := by
  obtain ⟨⟨a, b⟩, hab⟩ := e
  simp only at he hab ⊢
  rcases h : σ a with _ | k
  · have ha : a = σ.symm none := (Equiv.eq_symm_apply σ).2 h
    rw [ha, hτr, ← ha] at he
    exact absurd hab (by rw [he]; exact lt_irrefl a)
  · have hk : a = σ.symm (some k) := (Equiv.eq_symm_apply σ).2 h
    rcases (show k = 0 ∨ k = 1 by fin_cases k <;> simp) with rfl | rfl
    · rw [hk, hτp] at he
      rw [hk, he]
    · rw [hk, hτq] at he
      rw [hk, he] at hab
      exact absurd hpq (not_lt.2 hab.le)

/-- The piece `t` of the source at `p₀`: `M ↦ (M, t)`. -/
def ιP (t : K) (U : FinV K) (M : (altS K).obj U) : (Scp (K := K) τ σ).obj (U, p0) :=
  (fun a => ⟨Matrix.of fun x y => if h : σ a = none then M.1 (zofNone h x.1) (zofNone h y.1) else 0,
    ⟨fun i j => by
      simp only [Matrix.of_apply]
      split_ifs with h
      · exact M.2.1 _ _
      · simp,
    fun i => by
      simp only [Matrix.of_apply]
      split_ifs with h
      · exact M.2.2 _
      · rfl⟩⟩,
   fun e => Matrix.of fun _ _ => if e.1 = (σ.symm (some 0), σ.symm (some 1)) then t else 0)

/-- The off-diagonal entry `t` of a source element at `p₀`. -/
def κP (U : FinV K) (s : (Scp (K := K) τ σ).obj (U, p0)) : K :=
  ∑ x, ∑ y, s.2 ⟨(σ.symm (some 0), σ.symm (some 1)), hpq⟩ x y

/-- The diagonal block `M ∈ Λ²U` of a source element at `p₀`. -/
def μP (U : FinV K) (s : (Scp (K := K) τ σ).obj (U, p0)) : (altS K).obj U :=
  ⟨Matrix.of fun i j => (s.1 (σ.symm none)).1
      ((eAct (σ.apply_symm_apply none) _ hτr.symm).symm i)
      ((eAct (σ.apply_symm_apply none) _ hτr.symm).symm j),
    ⟨fun _ _ => (s.1 (σ.symm none)).2.1 _ _, fun _ => (s.1 (σ.symm none)).2.2 _⟩⟩

omit [CharP K 2] in
theorem Zmap_p0_fst_apply {U U' : FinV K} (f : U ⟶ U') :
    ∀ (o : Option (Fin 2)) (_ : o ≠ none) (a : (Zof U' (p0 (K := K)) o).α)
      (b : (Zof U (p0 (K := K)) o).α),
      FinV.mat (Zmap (d := (U, p0)) (d' := (U', p0)) (prodHom f (𝟙 p0)) o) a b = 1 := by
  rintro (_ | k) h a b
  · exact absurd rfl h
  · show (1 : Matrix (Fin 1) (Fin 1) K) a b = 1
    rw [Subsingleton.elim a b, Matrix.one_apply_eq]

/-- The scalars `(s, s')` on `p₀ = (K, K)`. -/
def zst (s s' : K) : (p0 : Fin 2 → FinV K) ⟶ p0 := fun k =>
  FinV.hom (((![s, s'] : Fin 2 → K) k) • (1 : Matrix (Fin 1) (Fin 1) K))

omit [CharP K 2] in
theorem Zmap_zst_apply (U : FinV K) (s s' : K) :
    ∀ (o : Option (Fin 2)) (k : Fin 2) (_ : o = some k) (a b : (Zof U (p0 (K := K)) o).α),
      FinV.mat (Zmap (d := (U, p0)) (d' := (U, p0)) (prodHom (𝟙 U) (zst s s')) o) a b =
        (![s, s'] : Fin 2 → K) k := by
  rintro _ k rfl a b
  show ((((![s, s'] : Fin 2 → K) k) • (1 : Matrix (Fin 1) (Fin 1) K)) a b) = _
  rw [Subsingleton.elim a b]
  simp

omit [CharP K 2] in
theorem Zmap_zst_none (U : FinV K) (s s' : K) :
    ∀ (o : Option (Fin 2)) (_ : o = none),
      Zmap (d := (U, p0)) (d' := (U, p0)) (prodHom (𝟙 U) (zst s s')) o = 𝟙 _ := by
  rintro _ rfl
  rfl

include hτp in
/-- The coordinate of the off-diagonal block (row). -/
def xP (U : FinV K) : {_x : (Zof U (p0 (K := K)) (σ (σ.symm (some 0)))).α //
    σ.symm (some 1) = τ (σ.symm (some 0))} :=
  ⟨(zofSome (σ.apply_symm_apply (some 0))).symm 0, hτp.symm⟩

include hτq in
/-- The coordinate of the off-diagonal block (column). -/
def xQ (U : FinV K) : {_x : (Zof U (p0 (K := K)) (σ (σ.symm (some 1)))).α //
    σ.symm (some 0) = τ (σ.symm (some 1))} :=
  ⟨(zofSome (σ.apply_symm_apply (some 1))).symm 0, hτq.symm⟩

omit [Field K] [CharP K 2] in
theorem sub_p0_subsingleton (U : FinV K) (o : Option (Fin 2)) (ho : o ≠ none) (P : Prop) :
    Subsingleton {_x : (Zof U (p0 (K := K)) o).α // P} := by
  have := Zof_some_subsingleton (K := K) U o ho
  infer_instance

omit [CharP K 2] in
theorem κP_eq (U : FinV K) (s : (Scp (K := K) τ σ).obj (U, p0)) :
    κP τ σ hpq U s = s.2 ⟨(σ.symm (some 0), σ.symm (some 1)), hpq⟩ (xP τ σ hτp U)
      (xQ τ σ hτq U) := by
  have : Subsingleton ((G3 τ).obj ((Ecp σ).obj (U, p0))
      (Subtype.val (⟨(σ.symm (some 0), σ.symm (some 1)), hpq⟩ : Edge)).1
      (Subtype.val (⟨(σ.symm (some 0), σ.symm (some 1)), hpq⟩ : Edge)).2).α :=
    sub_p0_subsingleton U (σ (σ.symm (some 0))) (by simp) _
  have : Subsingleton ((G3 τ).obj ((Ecp σ).obj (U, p0))
      (Subtype.val (⟨(σ.symm (some 0), σ.symm (some 1)), hpq⟩ : Edge)).2
      (Subtype.val (⟨(σ.symm (some 0), σ.symm (some 1)), hpq⟩ : Edge)).1).α :=
    sub_p0_subsingleton U (σ (σ.symm (some 1))) (by simp) _
  exact sum_subsingleton_two _ _ _

include hτr in
theorem act_fix {a : Fin 3} (ha : σ a = none) : a = τ a := by
  have : a = σ.symm none := (Equiv.eq_symm_apply σ).2 ha
  rw [this, hτr]

omit [CharP K 2] in
include hτr hτp hτq hpq in
/-- `ιP t` is natural in the active variable. -/
theorem ιP_natural (t : K) {U U' : FinV K} (f : U ⟶ U') (M : (altS K).obj U) :
    (Scp τ σ).map (prodHom f (𝟙 p0)) (ιP τ σ t U M) = ιP τ σ t U' ((altS K).map f M) := by
  refine Prod.ext (funext fun a => Subtype.ext ?_) (funext fun e => ?_)
  · rw [S9_map_fst]
    by_cases ha : σ a = none
    · have hP : a = τ a := act_fix τ σ hτr ha
      ext x y
      refine (conj_transport (eAct ha _ hP) (eAct ha _ hP) (FinV.mat f) M.1 _ _
        (fun x y => Zmap_none_apply (d := (U, p0)) (d' := (U', p0)) (prodHom f (𝟙 p0)) ha x.1 y.1)
        (fun x y => ?_) x y).trans ?_
      · show (if h : σ a = none then _ else _) = _
        rw [dite_eq_left ha]
        rfl
      · show _ = if h : σ a = none then _ else _
        rw [dite_eq_left ha]
        rfl
    · have hP : ¬ a = τ a := fun h => ha (fix_none τ σ hτp hτq h)
      ext x
      exact absurd x.2 hP
  · rw [S9_map_snd]
    by_cases he : e.1.2 = τ e.1.1
    · have h0 := edge_eq τ σ hτr hτp hτq hpq e he
      obtain ⟨⟨a, b⟩, hab⟩ := e
      simp only [Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have := sub_p0_subsingleton U (σ (σ.symm (some 0))) (by simp)
        (σ.symm (some 1) = τ (σ.symm (some 0)))
      have := sub_p0_subsingleton U (σ (σ.symm (some 1))) (by simp)
        (σ.symm (some 0) = τ (σ.symm (some 1)))
      ext x y
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.sum_subsingleton _ (xQ τ σ hτq U)]
      rw [Fintype.sum_subsingleton _ (xP τ σ hτp U)]
      show FinV.mat (Zmap (prodHom f (𝟙 p0)) (σ (σ.symm (some 0)))) x.1 (xP τ σ hτp U).1 *
        (if _ then t else 0) * FinV.mat (Zmap (prodHom f (𝟙 p0)) (σ (σ.symm (some 1)))) y.1
          (xQ τ σ hτq U).1 = if _ then t else 0
      rw [Zmap_p0_fst_apply f _ (by simp), Zmap_p0_fst_apply f _ (by simp), one_mul, mul_one]
    · ext x
      exact absurd x.2 he

omit [CharP K 2] in
theorem mul_apply_two_subsingleton {T1 T2 T3 T4 : Type} [Fintype T2] [Fintype T3]
    [Subsingleton T2] [Subsingleton T3] (G : Matrix T1 T2 K) (E : Matrix T2 T3 K)
    (G' : Matrix T4 T3 K) (x : T1) (y : T4) (x0 : T2) (y0 : T3) :
    (G * E * G'.transpose) x y = G x x0 * E x0 y0 * G' y y0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fintype.sum_subsingleton _ y0, Fintype.sum_subsingleton _ x0]

omit [CharP K 2] in
include hτp hτq in
/-- The off-diagonal entry is invariant in the active variable. -/
theorem κP_natural {U U' : FinV K} (f : U ⟶ U') (s : (Scp (K := K) τ σ).obj (U, p0)) :
    κP τ σ hpq U' ((Scp τ σ).map (prodHom f (𝟙 p0)) s) = κP τ σ hpq U s := by
  rw [κP_eq τ σ hτp hτq hpq, κP_eq τ σ hτp hτq hpq, S9_map_snd]
  have := sub_p0_subsingleton U (σ (σ.symm (some 0))) (by simp)
    (σ.symm (some 1) = τ (σ.symm (some 0)))
  have := sub_p0_subsingleton U (σ (σ.symm (some 1))) (by simp)
    (σ.symm (some 0) = τ (σ.symm (some 1)))
  refine (mul_apply_two_subsingleton _ _ _ _ _ (xP τ σ hτp U) (xQ τ σ hτq U)).trans ?_
  show FinV.mat (Zmap (prodHom f (𝟙 p0)) (σ (σ.symm (some 0)))) (xP τ σ hτp U').1
      (xP τ σ hτp U).1 * _ *
    FinV.mat (Zmap (prodHom f (𝟙 p0)) (σ (σ.symm (some 1)))) (xQ τ σ hτq U').1
      (xQ τ σ hτq U).1 = _
  rw [Zmap_p0_fst_apply f _ (by simp), Zmap_p0_fst_apply f _ (by simp), one_mul, mul_one]

omit [CharP K 2] in
include hτr in
/-- The diagonal block is natural in the active variable. -/
theorem μP_natural {U U' : FinV K} (f : U ⟶ U') (s : (Scp (K := K) τ σ).obj (U, p0)) :
    μP τ σ hτr U' ((Scp τ σ).map (prodHom f (𝟙 p0)) s) = (altS K).map f (μP τ σ hτr U s) := by
  have hr : σ (σ.symm none) = none := σ.apply_symm_apply none
  apply Subtype.ext
  ext i j
  show ((((S9 K).map ((G3 τ).map ((Ecp σ).map (prodHom f (𝟙 p0)))) s).1 (σ.symm none)).1
    ((eAct hr _ hτr.symm).symm i) ((eAct hr _ hτr.symm).symm j)) = _
  rw [S9_map_fst]
  refine (conj_transport (eAct hr _ hτr.symm) (eAct hr _ hτr.symm) (FinV.mat f)
    (μP τ σ hτr U s).1 _ _
    (fun x y => Zmap_none_apply (d := (U, p0)) (d' := (U', p0)) (prodHom f (𝟙 p0)) hr x.1 y.1)
    (fun x y => ?_) _ _).trans ?_
  · show _ = (s.1 (σ.symm none)).1 ((eAct hr _ hτr.symm).symm (eAct hr _ hτr.symm x))
      ((eAct hr _ hτr.symm).symm (eAct hr _ hτr.symm y))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl

omit [CharP K 2] in
include hτr hτp hτq in
/-- A source element at `p₀` is the piece of its off-diagonal entry at its diagonal block. -/
theorem ιP_κP_μP (U : FinV K) (s : (Scp (K := K) τ σ).obj (U, p0)) :
    ιP τ σ (κP τ σ hpq U s) U (μP τ σ hτr U s) = s := by
  refine Prod.ext (funext fun a => Subtype.ext ?_) (funext fun e => ?_)
  · by_cases ha : σ a = none
    · have hra : a = σ.symm none := (Equiv.eq_symm_apply σ).2 ha
      subst hra
      ext x y
      show (if h : σ (σ.symm none) = none then _ else _) = _
      rw [dite_eq_left ha]
      show (s.1 (σ.symm none)).1 ((eAct ha _ hτr.symm).symm (eAct ha _ hτr.symm x))
        ((eAct ha _ hτr.symm).symm (eAct ha _ hτr.symm y)) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · have hP : ¬ a = τ a := fun h => ha (fix_none τ σ hτp hτq h)
      ext x
      exact absurd x.2 hP
  · by_cases he : e.1.2 = τ e.1.1
    · have h0 := edge_eq τ σ hτr hτp hτq hpq e he
      obtain ⟨⟨a, b⟩, hab⟩ := e
      simp only [Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have := sub_p0_subsingleton U (σ (σ.symm (some 0))) (by simp)
        (σ.symm (some 1) = τ (σ.symm (some 0)))
      have := sub_p0_subsingleton U (σ (σ.symm (some 1))) (by simp)
        (σ.symm (some 0) = τ (σ.symm (some 1)))
      ext x y
      show (if _ then _ else _) = _
      rw [ite_eq_left rfl, κP_eq τ σ hτp hτq hpq]
      exact congrArg₂ _ (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    · ext x
      exact absurd x.2 he

omit [CharP K 2] in
include hτr hτp hτq hpq in
/-- The scalars `(s, s')` on `p₀` move the piece `t` to `s s' t`. -/
theorem ιP_zst (s s' t : K) (U : FinV K) (M : (altS K).obj U) :
    (Scp τ σ).map (prodHom (𝟙 U) (zst s s')) (ιP τ σ t U M) = ιP τ σ (s * s' * t) U M := by
  refine Prod.ext (funext fun a => Subtype.ext ?_) (funext fun e => ?_)
  · rw [S9_map_fst]
    by_cases ha : σ a = none
    · have h1 : (G3 τ).map ((Ecp σ).map (prodHom (𝟙 U) (zst s s'))) a a = 𝟙 _ :=
        G3_map_id τ _ a a (Zmap_zst_none U s s' _ ha)
      rw [h1, FinV.id_mat, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
      rfl
    · have hP : ¬ a = τ a := fun h => ha (fix_none τ σ hτp hτq h)
      ext x
      exact absurd x.2 hP
  · rw [S9_map_snd]
    by_cases he : e.1.2 = τ e.1.1
    · have h0 := edge_eq τ σ hτr hτp hτq hpq e he
      obtain ⟨⟨a, b⟩, hab⟩ := e
      simp only [Prod.mk.injEq] at h0
      obtain ⟨rfl, rfl⟩ := h0
      have := sub_p0_subsingleton U (σ (σ.symm (some 0))) (by simp)
        (σ.symm (some 1) = τ (σ.symm (some 0)))
      have := sub_p0_subsingleton U (σ (σ.symm (some 1))) (by simp)
        (σ.symm (some 0) = τ (σ.symm (some 1)))
      ext x y
      refine (mul_apply_two_subsingleton _ _ _ _ _ (xP τ σ hτp U) (xQ τ σ hτq U)).trans ?_
      show FinV.mat (Zmap (prodHom (𝟙 U) (zst s s')) (σ (σ.symm (some 0)))) x.1
          (xP τ σ hτp U).1 * (if _ then t else 0) *
        FinV.mat (Zmap (prodHom (𝟙 U) (zst s s')) (σ (σ.symm (some 1)))) y.1
          (xQ τ σ hτq U).1 = if _ then s * s' * t else 0
      rw [Zmap_zst_apply U s s' _ 0 (by simp), Zmap_zst_apply U s s' _ 1 (by simp), ite_eq_left rfl,
        ite_eq_left rfl]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · ext x
      exact absurd x.2 he

/-- The scalars `(s, s')` on `p₀` act on the target by `s^{2^{a_p}} s'^{2^{a_q}}`. -/
theorem Ycp_zst (s s' : K) (U : FinV K) (v : (Ycp (K := K) σ tw).obj (U, p0)) :
    (Ycp σ tw).map (prodHom (𝟙 U) (zst s s')) v =
      (s ^ 2 ^ tw (σ.symm (some 0)) * s' ^ 2 ^ tw (σ.symm (some 1))) • v := by
  funext y
  refine (Ycp_map_apply σ tw _ v y).trans ?_
  rw [Finset.sum_eq_single y]
  · rw [Fintype.prod_option, Fin.prod_univ_two]
    show ((1 : Matrix U.α U.α K) (y none) (y none) ^ _ *
      (FinV.mat (zst s s' 0) (y (some 0)) (y (some 0)) ^ _ *
        FinV.mat (zst s s' 1) (y (some 1)) (y (some 1)) ^ _)) * v y = _
    simp [zst]
    rfl
  · intro x _ hx
    have hn : x none ≠ y none := by
      intro h
      apply hx
      funext o
      cases o with
      | none => exact h
      | some k => exact Subsingleton.elim (α := Fin 1) _ _
    have h0 : (∏ o, FinV.mat (Zmap (prodHom (𝟙 U) (zst s s')) o) (y o) (x o) ^
        2 ^ (tw ∘ σ.symm) o) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ none) ?_
      show (1 : Matrix U.α U.α K) (y none) (x none) ^ _ = 0
      simp [Ne.symm hn]
    rw [h0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The piece `t` of the slice at `p₀`: a cochain `K[Λ²] → Ycp(-, p₀)` on `𝓔`. -/
noncomputable def Apiece (t : K) (c : Cochain ((Scp (K := K) τ σ).lin K) (Ycp σ tw)) :
    Cochain ((altS K).lin K) ((Ycp σ tw).comp (insC p0)) :=
  pull (linNat (S := (Scp τ σ).comp (insC p0)) (ιP τ σ t)
    (fun f M => ιP_natural τ σ hτr hτp hτq hpq t f M)) ((Ycp σ tw).comp (insC p0))
    (restr (insC p0) _ _ c)

include hτr hτp hτq hpq in
/-- **Scalars on the parameters** (`tensor:sp-cubic-cohomology`): the piece `t` scaled by
`s^{2^{a_p}} s'^{2^{a_q}}` agrees with the piece `s s' t` up to an inner derivation. -/
theorem Apiece_rel {c : Cochain ((Scp (K := K) τ σ).lin K) (Ycp σ tw)}
    (hc : c ∈ Der ((Scp τ σ).lin K) (Ycp σ tw)) (s s' t : K) :
    Coh _ _ ((s ^ 2 ^ tw (σ.symm (some 0)) * s' ^ 2 ^ tw (σ.symm (some 1))) •
        Apiece τ σ tw hτr hτp hτq hpq t c)
      (Apiece τ σ tw hτr hτp hτq hpq (s * s' * t) c) := by
  have e := slice_rel hc (zst (K := K) s s')
  have e' := coh_map (pull (linNat (S := (Scp τ σ).comp (insC p0)) (ιP τ σ t)
    (fun f M => ιP_natural τ σ hτr hτp hτq hpq t f M)) ((Ycp σ tw).comp (insC p0)))
    (pull_cob_mem _) e
  convert e' using 1
  · rw [Apiece, ← map_smul]
    congr 1
    funext U U' f
    refine LinearMap.ext fun x => ?_
    exact (Ycp_zst σ tw s s' U' _).symm
  · funext U U' f
    refine Finsupp.lhom_ext fun M b => ?_
    show c _ _ _ (Finsupp.mapDomain _ (Finsupp.single M b)) =
      c _ _ _ (Finsupp.mapDomain _ (Finsupp.mapDomain _ (Finsupp.single M b)))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    congr 2
    exact (ιP_zst τ σ hτr hτp hτq hpq s s' t U M).symm

include hτr hτp hτq hpq in
/-- Every piece is determined by the piece `t = 1`. -/
theorem Apiece_of_one {c : Cochain ((Scp (K := K) τ σ).lin K) (Ycp σ tw)}
    (hc : c ∈ Der ((Scp τ σ).lin K) (Ycp σ tw))
    (h1 : Coh _ _ (Apiece τ σ tw hτr hτp hτq hpq 1 c) 0) (t : K) :
    Coh _ _ (Apiece τ σ tw hτr hτp hτq hpq t c) 0 := by
  have e := Apiece_rel τ σ tw hτr hτp hτq hpq hc t 1 1
  rw [mul_one, mul_one] at e
  have h2 := h1.smul (t ^ 2 ^ tw (σ.symm (some 0)) * 1 ^ 2 ^ tw (σ.symm (some 1)))
  rw [smul_zero] at h2
  exact e.symm.trans h2

include hτr hτp hτq hpq in
/-- **Ineligible pairs vanish** (`tensor:sp-cubic-cohomology`: `b ≢ c` gives `Hom = 0`). -/
theorem Apiece_one_inelig {c : Cochain ((Scp (K := K) τ σ).lin K) (Ycp σ tw)}
    (hc : c ∈ Der ((Scp τ σ).lin K) (Ycp σ tw))
    (hne : ¬ ∀ x : K, x ^ 2 ^ tw (σ.symm (some 0)) = x ^ 2 ^ tw (σ.symm (some 1))) :
    Coh _ _ (Apiece τ σ tw hτr hτp hτq hpq 1 c) 0 := by
  push Not at hne
  obtain ⟨s, hs⟩ := hne
  have e1 := Apiece_rel τ σ tw hτr hτp hτq hpq hc s 1 1
  have e2 := Apiece_rel τ σ tw hτr hτp hτq hpq hc 1 s 1
  rw [mul_one, mul_one, one_pow, mul_one] at e1
  rw [one_mul, mul_one, one_pow, one_mul] at e2
  have e3 := (e1.trans e2.symm)
  have e4 : Coh _ _ ((s ^ 2 ^ tw (σ.symm (some 0)) - s ^ 2 ^ tw (σ.symm (some 1))) •
      Apiece τ σ tw hτr hτp hτq hpq 1 c) 0 := by
    rw [sub_smul]
    exact coh_zero_iff.2 e3
  have e5 := e4.smul (s ^ 2 ^ tw (σ.symm (some 0)) - s ^ 2 ^ tw (σ.symm (some 1)))⁻¹
  rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hs), one_smul, smul_zero] at e5

include hτr hτp hτq hpq in
/-- **The pair survivor** (`tensor:sp-cubic-cohomology`): a derivation on the product category whose
piece `t = 1` at `p₀` is inner is inner. -/
theorem cob_pair {c : Cochain ((Scp (K := K) τ σ).lin K) (Ycp σ tw)}
    (hc : c ∈ Der ((Scp τ σ).lin K) (Ycp σ tw))
    (h1 : Coh _ _ (Apiece τ σ tw hτr hτp hτq hpq 1 c) 0) :
    c ∈ LinearMap.range (cob ((Scp τ σ).lin K) (Ycp σ tw)) := by
  refine cob_cp τ σ tw hτr hc ?_
  refine cob_of_cover (S := (Scp τ σ).comp (insC p0)) (S₀ := altS K) (ιP τ σ)
    (fun t U U' f M => ιP_natural τ σ hτr hτp hτq hpq t f M) (κP τ σ hpq) (μP τ σ hτr)
    (fun U s => ιP_κP_μP τ σ hτr hτp hτq hpq U s)
    (fun f s => κP_natural τ σ hτp hτq hpq f s)
    (fun f s => μP_natural τ σ hτr f s) (fun t => ?_)
  exact coh_zero_iff.1 (Apiece_of_one τ σ tw hτr hτp hτq hpq hc h1 t)

end Pair

end GroupIso.W23DV
