import GroupIso.Classical.W23DV.Ext

/-!
# Slices of derivations on a product category (wave 23, key DV)

Tools for the survivors of display (tensor:sp-functor) (`tensor:sp-cubic-cohomology`), on a product
category `C × P` (`C` the active variable, `P` the parameter variables):

* `insC p : C ⥤ C × P`, `U ↦ (U, p)`; the slice of a derivation at `p` is `restr (insC p) X Y c`.
* `KFun.pmap X g : X(-, p) → X(-, p')` for `g : p ⟶ p'`.
* `slice_rel`: the slices at `p` and `p'` agree after pushing along `Y(1, g)` and pulling along
  `X(1, g)`, up to an inner derivation (`tensor:sp-cubic-cohomology`: "restrict an extension to each
  parameter object ... these unique morphisms satisfy composition").
* `slice_of_tests`: a slice is inner if it is detected by test morphisms `g_n : p ⟶ p₀` with
  sections `h_n` and the slice at `p₀` is inner (coordinate functionals determine every value,
  `tensor:sp-cubic-cohomology`).
* `hom_vanish_lin`: natural maps `K[S](-, p) → Y(-, p')` vanish if an endomorphism `z` of a test
  object `O` fixes `S(O, p)` and kills `Y(O, p')`, and maps to `O` separate `Y` (the argument for
  `Hom(Ā, I_a) = 0`, `tensor:sp-cubic-cohomology`).
* `cob_of_cover`: a cochain out of `K[S]` is inner if its restrictions to the pieces of a natural
  decomposition `S = ⊔_t ι_t(S₀)` are inner.
-/

universe u v u' v'

namespace GroupIso.W23DV

open CategoryTheory

variable {K : Type} [Field K]

theorem cochain_sum_apply' {D : Type*} [Category D] {X Y : KFun K D} {ι : Type*} (t : Finset ι)
    (F : ι → Cochain X Y) {d d' : D} (f : d ⟶ d') (x : X.obj d) :
    (∑ i ∈ t, F i) d d' f x = ∑ i ∈ t, F i d d' f x := by
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, LinearMap.sum_apply]

section Slice

variable {C : Type u} [Category.{v} C] {P : Type u'} [Category.{v'} P]

/-- `U ↦ (U, p)`. -/
@[reducible] def insC (p : P) : C ⥤ C × P where
  obj U := (U, p)
  map f := prodHom f (𝟙 p)
  map_id U := rfl
  map_comp f g := by
    show prodHom (f ≫ g) (𝟙 p) = prodHom f (𝟙 p) ≫ prodHom g (𝟙 p)
    rw [prodHom_comp, Category.comp_id]

/-- `X(1, g) : X(-, p) → X(-, p')`. -/
def KFun.pmap (X : KFun K (C × P)) {p p' : P} (g : p ⟶ p') :
    NatT (X.comp (insC (C := C) p)) (X.comp (insC p')) :=
  ⟨fun U => X.map (prodHom (𝟙 U) g), fun {U U'} f => by
    show X.map (prodHom f (𝟙 p')) ∘ₗ X.map (prodHom (𝟙 U) g) =
      X.map (prodHom (𝟙 U') g) ∘ₗ X.map (prodHom f (𝟙 p))
    rw [← X.map_comp, ← X.map_comp, prodHom_comp, prodHom_comp]
    simp only [Category.comp_id, Category.id_comp]⟩

/-- **Slices are compatible**: for `g : p ⟶ p'`, `Y(1, g) ∘ c_p ≡ c_{p'} ∘ X(1, g)`. -/
theorem slice_rel {X Y : KFun K (C × P)} {c : Cochain X Y} (hc : c ∈ Der X Y) {p p' : P}
    (g : p ⟶ p') :
    Coh (X.comp (insC p)) (Y.comp (insC p'))
      (push (X.comp (insC p)) (Y.pmap g) (restr (insC p) X Y c))
      (pull (X.pmap g) (Y.comp (insC p')) (restr (insC p') X Y c)) := by
  refine ⟨fun U => c (U, p) (U, p') (prodHom (𝟙 U) g), ?_⟩
  funext U U' f
  ext x
  simp only [cob_apply, push, pull, restr, KFun.pmap, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
  have e1 := der_apply hc (prodHom f (𝟙 p)) (prodHom (𝟙 U') g) x
  have e2 := der_apply hc (prodHom (𝟙 U) g) (prodHom f (𝟙 p')) x
  have e3 : prodHom f (𝟙 p) ≫ prodHom (𝟙 U') g = prodHom (𝟙 U) g ≫ prodHom f (𝟙 p') := by
    rw [prodHom_comp, prodHom_comp]
    simp only [Category.comp_id, Category.id_comp]
  rw [e3, e2] at e1
  change Y.map (prodHom f (𝟙 p')) (c (U, p) (U, p') (prodHom (𝟙 U) g) x) +
      c (U, p') (U', p') (prodHom f (𝟙 p')) (X.map (prodHom (𝟙 U) g) x) =
    Y.map (prodHom (𝟙 U') g) (c (U, p) (U', p) (prodHom f (𝟙 p)) x) +
      c (U', p) (U', p') (prodHom (𝟙 U') g) (X.map (prodHom f (𝟙 p)) x) at e1
  change Y.map (prodHom f (𝟙 p')) (c (U, p) (U, p') (prodHom (𝟙 U) g) x) -
      c (U', p) (U', p') (prodHom (𝟙 U') g) (X.map (prodHom f (𝟙 p)) x) =
    Y.map (prodHom (𝟙 U') g) (c (U, p) (U', p) (prodHom f (𝟙 p)) x) -
      c (U, p') (U', p') (prodHom f (𝟙 p')) (X.map (prodHom (𝟙 U) g) x)
  rw [← sub_eq_zero] at e1 ⊢
  rw [← e1]
  abel

theorem KFun.pmap_comp_apply (X : KFun K (C × P)) {p p' p'' : P} (g : p ⟶ p') (g' : p' ⟶ p'')
    (U : C) (x : X.obj (U, p)) :
    (X.pmap (g ≫ g')).app U x = (X.pmap g').app U ((X.pmap g).app U x) := by
  show X.map (prodHom (𝟙 U) (g ≫ g')) x = X.map (prodHom (𝟙 U) g') (X.map (prodHom (𝟙 U) g) x)
  rw [← KFun.map_comp_apply, prodHom_comp, Category.comp_id]

theorem coh_zero_sum {D : Type*} [Category D] {X Y : KFun K D} {ι : Type*} (t : Finset ι)
    (F : ι → Cochain X Y) (h : ∀ i ∈ t, Coh X Y (F i) 0) : Coh X Y (∑ i ∈ t, F i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Coh.refl (0 : Cochain X Y)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have := (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa using this

/-- **Slices detected by tests.** Let `g_n : p ⟶ p₀`, `h_n : p₀ ⟶ p` (`n ∈ N`) with
`Σ_n Y(1, g_n ≫ h_n) = id` on every `Y(U, p)`. If the slice at `p₀` is inner, so is the slice
at `p`. -/
theorem slice_of_tests {X Y : KFun K (C × P)} {c : Cochain X Y} (hc : c ∈ Der X Y) {p p₀ : P}
    {N : Type*} [Fintype N] (g : N → (p ⟶ p₀)) (h : N → (p₀ ⟶ p))
    (hsum : ∀ (U : C) (y : Y.obj (U, p)), ∑ n, Y.map (prodHom (𝟙 U) (g n ≫ h n)) y = y)
    (h0 : restr (insC p₀) X Y c ∈ LinearMap.range (cob (X.comp (insC p₀)) (Y.comp (insC p₀)))) :
    restr (insC p) X Y c ∈ LinearMap.range (cob (X.comp (insC p)) (Y.comp (insC p))) := by
  set a := restr (insC p) X Y c
  have ha : a = ∑ n, push (X.comp (insC p)) (Y.pmap (g n ≫ h n)) a := by
    funext U U' f
    ext x
    rw [cochain_sum_apply']
    exact (hsum U' _).symm
  rw [← coh_zero_iff, ha]
  refine coh_zero_sum _ _ fun n _ => ?_
  have e1 : push (X.comp (insC p)) (Y.pmap (g n ≫ h n)) a =
      push (X.comp (insC p)) (Y.pmap (h n))
        (push (X.comp (insC p)) (Y.pmap (g n)) a) := by
    funext U U' f
    ext x
    exact KFun.pmap_comp_apply Y (g n) (h n) U' _
  rw [e1]
  have e2 := slice_rel hc (g n)
  have e3 : Coh (X.comp (insC p)) (Y.comp (insC p₀))
      (pull (X.pmap (g n)) (Y.comp (insC p₀)) (restr (insC p₀) X Y c)) 0 := by
    obtain ⟨k, hk⟩ := h0
    refine coh_zero_iff.2 ⟨_, (pull_cob (X.pmap (g n)) k).symm.trans ?_⟩
    rw [hk]
  have e4 := e2.trans e3
  have e5 := coh_map (push (X.comp (insC p)) (Y.pmap (h n))) (push_cob_mem _) e4
  simpa using e5

end Slice

section Hom

variable {C : Type u} [Category.{v} C] {P : Type u'} [Category.{v'} P]

/-- **Natural maps out of a linearization vanish** if a test object `O` with an endomorphism `z`
fixing `S(O, p)` and killing `Y(O, p')` separates `Y(-, p')`. -/
theorem hom_vanish_lin (S : SFun (C × P)) (Y : KFun K (C × P)) (O : C) (z : O ⟶ O) (p p' : P)
    (hzS : ∀ s : S.obj (O, p), S.map (prodHom z (𝟙 p)) s = s)
    (hzY : ∀ y : Y.obj (O, p'), Y.map (prodHom z (𝟙 p')) y = 0)
    (hsep : ∀ (U : C) (y : Y.obj (U, p')), (∀ ℓ : U ⟶ O, Y.map (prodHom ℓ (𝟙 p')) y = 0) → y = 0)
    (φ : ∀ U : C, (S.lin K).obj (U, p) →ₗ[K] Y.obj (U, p'))
    (hφ : ∀ (U U' : C) (f : U ⟶ U'), Y.map (prodHom f (𝟙 p')) ∘ₗ φ U =
      φ U' ∘ₗ (S.lin K).map (prodHom f (𝟙 p))) (U : C) : φ U = 0 := by
  refine Finsupp.lhom_ext fun s a => ?_
  rw [LinearMap.zero_apply]
  have hs : φ U (Finsupp.single s 1) = 0 := by
    refine hsep U _ fun ℓ => ?_
    have e1 := LinearMap.congr_fun (hφ U O ℓ) (Finsupp.single s 1)
    have e2 := LinearMap.congr_fun (hφ O O z) (Finsupp.single (S.map (prodHom ℓ (𝟙 p)) s) 1)
    simp only [LinearMap.comp_apply] at e1 e2
    rw [e1]
    show φ O (Finsupp.mapDomain (S.map (prodHom ℓ (𝟙 p))) (Finsupp.single s 1)) = 0
    rw [Finsupp.mapDomain_single]
    have e3 : (S.lin K).map (prodHom z (𝟙 p)) (Finsupp.single (S.map (prodHom ℓ (𝟙 p)) s) 1) =
        Finsupp.single (S.map (prodHom ℓ (𝟙 p)) s) 1 := by
      show Finsupp.mapDomain _ _ = _
      rw [Finsupp.mapDomain_single, hzS]
    rw [e3, hzY] at e2
    exact e2.symm
  rw [show Finsupp.single s a = a • Finsupp.single s 1 by simp, map_smul, hs, smul_zero]

end Hom

section Cover

variable {C : Type u} [Category.{v} C]

/-- The linearization of a natural map of set-valued functors. -/
noncomputable def linNat {S S' : SFun C} (ι : ∀ U, S'.obj U → S.obj U)
    (hι : ∀ {U U' : C} (f : U ⟶ U') (x : S'.obj U), S.map f (ι U x) = ι U' (S'.map f x)) :
    NatT (S'.lin K) (S.lin K) :=
  ⟨fun U => Finsupp.lmapDomain K K (ι U), fun {U U'} f => by
    show Finsupp.lmapDomain K K (S.map f) ∘ₗ Finsupp.lmapDomain K K (ι U) =
      Finsupp.lmapDomain K K (ι U') ∘ₗ Finsupp.lmapDomain K K (S'.map f)
    rw [← Finsupp.lmapDomain_comp, ← Finsupp.lmapDomain_comp]
    congr 1
    funext x
    exact hι f x⟩

theorem linNat_single {S S' : SFun C} (ι : ∀ U, S'.obj U → S.obj U) (hι) (U : C)
    (x : S'.obj U) :
    (linNat (K := K) ι hι).app U (Finsupp.single x 1) = Finsupp.single (ι U x) 1 :=
  Finsupp.mapDomain_single

/-- **Cover lemma.** Let `S` decompose naturally as `S(U) = ⊔_t ι_t(S₀(U))`, with `κ` the piece and
`μ` the coordinate. A cochain out of `K[S]` whose restrictions along all `ι_t` are inner is
inner. -/
theorem cob_of_cover {S S₀ : SFun C} {Y : KFun K C} {T : Type*} (ι : T → ∀ U, S₀.obj U → S.obj U)
    (hι : ∀ t {U U' : C} (f : U ⟶ U') (x : S₀.obj U), S.map f (ι t U x) = ι t U' (S₀.map f x))
    (κ : ∀ U, S.obj U → T) (μ : ∀ U, S.obj U → S₀.obj U)
    (hκμ : ∀ U (s : S.obj U), ι (κ U s) U (μ U s) = s)
    (hκ : ∀ {U U' : C} (f : U ⟶ U') (s : S.obj U), κ U' (S.map f s) = κ U s)
    (hμ : ∀ {U U' : C} (f : U ⟶ U') (s : S.obj U), μ U' (S.map f s) = S₀.map f (μ U s))
    {c : Cochain (S.lin K) Y}
    (h : ∀ t, pull (linNat (ι t) (hι t)) Y c ∈ LinearMap.range (cob (S₀.lin K) Y)) :
    c ∈ LinearMap.range (cob (S.lin K) Y) := by
  choose H hH using h
  refine ⟨fun U => Finsupp.lift (Y.obj U) K (S.obj U) fun s =>
    H (κ U s) U (Finsupp.single (μ U s) 1), ?_⟩
  funext U U' f
  refine Finsupp.lhom_ext fun s a => ?_
  rw [show Finsupp.single s a = a • Finsupp.single s 1 by simp, map_smul, map_smul]
  congr 1
  have e1 := LinearMap.congr_fun (congrFun (congrFun (congrFun (hH (κ U s)) U) U') f)
    (Finsupp.single (μ U s) 1)
  simp only [cob_apply, LinearMap.sub_apply, LinearMap.comp_apply] at e1
  rw [pull_apply, linNat_single, hκμ] at e1
  rw [← e1]
  simp only [cob_apply, LinearMap.sub_apply, LinearMap.comp_apply, Finsupp.lift_apply]
  rw [show (Finsupp.lmapDomain K K (S₀.map f)) (Finsupp.single (μ U s) 1) =
    Finsupp.single (S₀.map f (μ U s)) 1 from Finsupp.mapDomain_single]
  show Y.map f (Finsupp.sum (Finsupp.single s 1) fun s b => b • H (κ U s) U
      (Finsupp.single (μ U s) 1)) - Finsupp.sum (Finsupp.mapDomain (S.map f)
      (Finsupp.single s 1)) (fun s b => b • H (κ U' s) U' (Finsupp.single (μ U' s) 1)) = _
  rw [Finsupp.mapDomain_single, Finsupp.sum_single_index (by simp),
    Finsupp.sum_single_index (by simp), one_smul, one_smul, hκ, hμ]

end Cover

end GroupIso.W23DV
