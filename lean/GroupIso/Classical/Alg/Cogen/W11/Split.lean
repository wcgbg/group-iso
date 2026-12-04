import GroupIso.Classical.Alg.Cogen.W11.SumBase

/-!
# Splitting a tensor module along a partition of its components

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`: "Separate only the semisimple
direct factors [...] `I = I_lin ⊕ I_rem`"), namespace `GroupIso.W11Cogen`. The tensor module of a
shape `Z` is the direct sum of the tensor modules of the components selected by a predicate `P`
and of the others, equivariantly (`shSplit_filter`): there is a direct-sum structure (`BiData`)
on `F_p^{dim Z} = F_p^{dim Z_P} ⊕ F_p^{dim Z_{¬P}}` compatible with the actions of `D`.

* `BiData.put₁_rep`, `BiData.put₂_rep`: injections of a compatible direct sum are equivariant.
* `BiData.assocL`, `BiData.assocR`: `A ⊕ (X ⊕ Y) = (A ⊕ X) ⊕ Y = X ⊕ (A ⊕ Y)`.
* `compRep`: the action of `D` on one component.
* `ShSplit`, `shSplit_filter`: the split of the tensor module along a predicate on components.
-/

namespace GroupIso.W11Cogen

open GroupIso.Classical Matrix

namespace BiData

variable {W₁ W₂ W' : Type*} [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W']
  {B : BiData W₁ W₂ W'} {G : Type*} [Group G] {ρ₁ : Representation ℤ G W₁}
  {ρ₂ : Representation ℤ G W₂} {ρ' : Representation ℤ G W'}

theorem put₁_rep (h : B.IsRep ρ₁ ρ₂ ρ') (g : G) (x : W₁) : ρ' g (B.put₁ x) = B.put₁ (ρ₁ g x) :=
  B.ext_get (by rw [(h g _).1, B.get₁_put₁, B.get₁_put₁])
    (by rw [(h g _).2, B.get₂_put₁, B.get₂_put₁, map_zero])

theorem put₂_rep (h : B.IsRep ρ₁ ρ₂ ρ') (g : G) (x : W₂) : ρ' g (B.put₂ x) = B.put₂ (ρ₂ g x) :=
  B.ext_get (by rw [(h g _).1, B.get₁_put₂, B.get₁_put₂, map_zero])
    (by rw [(h g _).2, B.get₂_put₂, B.get₂_put₂])

end BiData

section Assoc

variable {A X Y W' W AX AY : Type*} [AddCommGroup A] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup W'] [AddCommGroup W] [AddCommGroup AX] [AddCommGroup AY]

/-- `A ⊕ (X ⊕ Y) = (A ⊕ X) ⊕ Y`. -/
def BiData.assocL (V : BiData A W' W) (B : BiData X Y W') (U : BiData A X AX) : BiData AX Y W where
  get₁ := U.put₁.comp V.get₁ + U.put₂.comp (B.get₁.comp V.get₂)
  get₂ := B.get₂.comp V.get₂
  put₁ := V.put₁.comp U.get₁ + V.put₂.comp (B.put₁.comp U.get₂)
  put₂ := V.put₂.comp B.put₂
  get₁_put₁ z := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, V.get₁_put₁,
      V.get₁_put₂, V.get₂_put₁, V.get₂_put₂, B.get₁_put₁, map_zero, add_zero, zero_add]
    exact U.put_get z
  get₁_put₂ y := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, V.get₁_put₂, V.get₂_put₂,
      B.get₁_put₂, map_zero, add_zero]
  get₂_put₁ z := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, V.get₂_put₁,
      V.get₂_put₂, B.get₂_put₁, map_zero, zero_add]
  get₂_put₂ y := by
    simp only [AddMonoidHom.comp_apply, V.get₂_put₂, B.get₂_put₂]
  put_get w := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, U.get₁_put₁,
      U.get₁_put₂, U.get₂_put₁, U.get₂_put₂, map_zero, add_zero, zero_add]
    conv_rhs => rw [← V.put_get w, ← B.put_get (V.get₂ w)]
    rw [map_add]
    abel

/-- `A ⊕ (X ⊕ Y) = X ⊕ (A ⊕ Y)`. -/
def BiData.assocR (V : BiData A W' W) (B : BiData X Y W') (U : BiData A Y AY) : BiData X AY W where
  get₁ := B.get₁.comp V.get₂
  get₂ := U.put₁.comp V.get₁ + U.put₂.comp (B.get₂.comp V.get₂)
  put₁ := V.put₂.comp B.put₁
  put₂ := V.put₁.comp U.get₁ + V.put₂.comp (B.put₂.comp U.get₂)
  get₁_put₁ x := by
    simp only [AddMonoidHom.comp_apply, V.get₂_put₂, B.get₁_put₁]
  get₁_put₂ z := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, V.get₂_put₁,
      V.get₂_put₂, B.get₁_put₂, map_zero, zero_add]
  get₂_put₁ x := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, V.get₁_put₂, V.get₂_put₂,
      B.get₂_put₁, map_zero, add_zero]
  get₂_put₂ z := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, V.get₁_put₁,
      V.get₁_put₂, V.get₂_put₁, V.get₂_put₂, B.get₂_put₂, map_zero, add_zero, zero_add]
    exact U.put_get z
  put_get w := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, U.get₁_put₁,
      U.get₁_put₂, U.get₂_put₁, U.get₂_put₂, map_zero, add_zero, zero_add]
    conv_rhs => rw [← V.put_get w, ← B.put_get (V.get₂ w)]
    rw [map_add]
    abel

variable {G : Type*} [Group G] {ρA : Representation ℤ G A} {ρX : Representation ℤ G X}
  {ρY : Representation ℤ G Y} {ρW' : Representation ℤ G W'} {ρW : Representation ℤ G W}
  {ρAX : Representation ℤ G AX} {ρAY : Representation ℤ G AY}
  {V : BiData A W' W} {B : BiData X Y W'} {U : BiData A X AX} {U' : BiData A Y AY}

theorem BiData.assocL_isRep (hV : V.IsRep ρA ρW' ρW) (hB : B.IsRep ρX ρY ρW')
    (hU : U.IsRep ρA ρX ρAX) : (BiData.assocL V B U).IsRep ρAX ρY ρW := by
  refine BiData.isRep_of_put (fun g z => ?_) (fun g y => ?_)
  · change ρW g (V.put₁ (U.get₁ z) + V.put₂ (B.put₁ (U.get₂ z))) =
      V.put₁ (U.get₁ (ρAX g z)) + V.put₂ (B.put₁ (U.get₂ (ρAX g z)))
    rw [map_add, BiData.put₁_rep hV, BiData.put₂_rep hV, BiData.put₁_rep hB, (hU g z).1,
      (hU g z).2]
  · change ρW g (V.put₂ (B.put₂ y)) = V.put₂ (B.put₂ (ρY g y))
    rw [BiData.put₂_rep hV, BiData.put₂_rep hB]

theorem BiData.assocR_isRep (hV : V.IsRep ρA ρW' ρW) (hB : B.IsRep ρX ρY ρW')
    (hU : U'.IsRep ρA ρY ρAY) : (BiData.assocR V B U').IsRep ρX ρAY ρW := by
  refine BiData.isRep_of_put (fun g x => ?_) (fun g z => ?_)
  · change ρW g (V.put₂ (B.put₁ x)) = V.put₂ (B.put₁ (ρX g x))
    rw [BiData.put₂_rep hV, BiData.put₁_rep hB]
  · change ρW g (V.put₁ (U'.get₁ z) + V.put₂ (B.put₂ (U'.get₂ z))) =
      V.put₁ (U'.get₁ (ρAY g z)) + V.put₂ (B.put₂ (U'.get₂ (ρAY g z)))
    rw [map_add, BiData.put₁_rep hV, BiData.put₂_rep hV, BiData.put₂_rep hB, (hU g z).1,
      (hU g z).2]

end Assoc

/-! ### Components -/

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The action of `D` on one component of a tensor module. -/
noncomputable def compRep (c : Component) :
    I.grp →* Matrix (Fin (compDim I.d c)) (Fin (compDim I.d c)) (ZMod I.p) where
  toFun g := compMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p))) c
  map_one' := by simp only [map_one, Units.val_one]; exact compMat_one c
  map_mul' g h := by simp only [map_mul, Units.val_mul]; exact compMat_mul _ _ c

/-- The blocks of `c :: Z` are compatible with the actions. -/
theorem vecBi_isRep_cons (c : Component) (Z : TensorShape) :
    (vecBi (R := ZMod I.p) (compDim I.d c) (shapeDim I.d Z)).IsRep (W10Cogen.mrep I (compRep I c))
      (W10Cogen.mrep I (W10Cogen.shRep I Z)) (W10Cogen.mrep I (W10Cogen.shRep I (c :: Z))) :=
  BiData.isRep_of_put (fun _ x => W10Cogen.blockSum_mulVec_inlV _ _ x)
    (fun _ x => W10Cogen.blockSum_mulVec_inrV _ _ x)

/-- **A split of a tensor module**: `F_p^{dim Z} = F_p^{dim Z₁} ⊕ F_p^{dim Z₂}`, compatibly with the
actions of `D`. -/
def ShSplit (Z Z₁ Z₂ : TensorShape) : Prop :=
  ∃ B : BiData (Fin (shapeDim I.d Z₁) → ZMod I.p) (Fin (shapeDim I.d Z₂) → ZMod I.p)
    (Fin (shapeDim I.d Z) → ZMod I.p),
    B.IsRep (W10Cogen.mrep I (W10Cogen.shRep I Z₁)) (W10Cogen.mrep I (W10Cogen.shRep I Z₂))
      (W10Cogen.mrep I (W10Cogen.shRep I Z))

theorem shSplit_nil : ShSplit I [] [] [] := by
  have hz : ∀ v : Fin (shapeDim I.d []) → ZMod I.p, v = 0 := fun v => funext fun k => k.elim0
  refine ⟨⟨0, 0, 0, 0, fun x => (hz _).trans (hz x).symm, fun x => hz _,
    fun x => hz _, fun x => (hz _).trans (hz x).symm, fun y => (hz _).trans (hz y).symm⟩,
    fun g y => ⟨(hz _).trans (hz _).symm, (hz _).trans (hz _).symm⟩⟩

theorem shSplit_consL {Z Z₁ Z₂ : TensorShape} (c : Component) (h : ShSplit I Z Z₁ Z₂) :
    ShSplit I (c :: Z) (c :: Z₁) Z₂ := by
  obtain ⟨B, hB⟩ := h
  exact ⟨BiData.assocL (vecBi _ _) B (vecBi _ _), BiData.assocL_isRep (vecBi_isRep_cons I c Z) hB
    (vecBi_isRep_cons I c Z₁)⟩

theorem shSplit_consR {Z Z₁ Z₂ : TensorShape} (c : Component) (h : ShSplit I Z Z₁ Z₂) :
    ShSplit I (c :: Z) Z₁ (c :: Z₂) := by
  obtain ⟨B, hB⟩ := h
  exact ⟨BiData.assocR (vecBi _ _) B (vecBi _ _), BiData.assocR_isRep (vecBi_isRep_cons I c Z) hB
    (vecBi_isRep_cons I c Z₂)⟩

/-- **The split along a predicate on components**: the tensor module of `Z` is the direct sum of
those of the selected components and of the others. -/
theorem shSplit_filter (P : Component → Bool) :
    ∀ Z : TensorShape, ShSplit I Z (Z.filter P) (Z.filter fun c => !P c)
  | [] => shSplit_nil I
  | c :: Z => by
    cases h : P c
    · rw [List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_pos (by simp [h])]
      exact shSplit_consR I c (shSplit_filter P Z)
    · rw [List.filter_cons_of_pos (by simp [h]), List.filter_cons_of_neg (by simp [h])]
      exact shSplit_consL I c (shSplit_filter P Z)

end GroupIso.W11Cogen
