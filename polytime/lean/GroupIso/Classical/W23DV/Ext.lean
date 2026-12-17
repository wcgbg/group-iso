import GroupIso.Classical.W23DV.Defs
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# Derivations and `Ext¹` in functor categories: general tools (wave 23, key DV)

Tools for the functor computation of `tensor:sp-cubic-cohomology` (display (tensor:sp-functor)):

* `Coh`: equality modulo inner derivations; `Ext1.mk`, `Ext1.map`.
* `NatT`, `pull`, `push`: functoriality of `Ext¹` in both arguments; `NatIso` gives equivalences.
* `coh_endo`: for a natural endomorphism `e` of the identity of `D`, `Y(e) ∘ c ≡ c ∘ X(e)`
  (`tensor:sp-cubic-cohomology`: "A summand missing a variable has zero Ext to the reduced target").
* `extAdj`: an adjunction `L ⊣ R` gives `Ext¹(X ∘ R, Y) ≅ Ext¹(X, Y ∘ L)` (the sum–diagonal
  adjunction, `tensor:sp-cubic-cohomology`).
* `cob_of_retract`: a derivation that factors through a retract `P ⋙ G` of the identity and whose
  restriction along `G` is inner is inner.
* `cob_of_prod`: on `C × P`, a derivation whose restrictions to the slices `C × {p}` are inner is
  inner, provided natural maps in the `C`-variable vanish (`tensor:sp-cubic-cohomology`).
-/

universe u v u' v'

namespace GroupIso.W23DV

open CategoryTheory

variable {K : Type} [Field K]

section Basic

variable {D : Type u} [Category.{v} D]

theorem der_apply {X Y : KFun K D} {c : Cochain X Y} (hc : c ∈ Der X Y) {d d' d'' : D}
    (f : d ⟶ d') (g : d' ⟶ d'') (x : X.obj d) :
    c d d'' (f ≫ g) x = Y.map g (c d d' f x) + c d' d'' g (X.map f x) := by
  rw [hc d d' d'' f g]; rfl

theorem KFun.map_comp_apply (X : KFun K D) {d d' d'' : D} (f : d ⟶ d') (g : d' ⟶ d'')
    (x : X.obj d) : X.map (f ≫ g) x = X.map g (X.map f x) := by
  rw [X.map_comp]; rfl

theorem KFun.map_id_apply (X : KFun K D) (d : D) (x : X.obj d) : X.map (𝟙 d) x = x := by
  rw [X.map_id]; rfl

/-- Equality modulo inner derivations. -/
def Coh (X Y : KFun K D) (c c' : Cochain X Y) : Prop := c - c' ∈ LinearMap.range (cob X Y)

theorem Coh.refl {X Y : KFun K D} (c : Cochain X Y) : Coh X Y c c := by
  simp [Coh]

theorem Coh.symm {X Y : KFun K D} {c c' : Cochain X Y} (h : Coh X Y c c') : Coh X Y c' c := by
  have := Submodule.neg_mem _ h
  rwa [neg_sub] at this

theorem Coh.trans {X Y : KFun K D} {c c' c'' : Cochain X Y} (h : Coh X Y c c')
    (h' : Coh X Y c' c'') : Coh X Y c c'' := by
  have := Submodule.add_mem _ h h'
  rwa [sub_add_sub_cancel] at this

theorem Coh.add {X Y : KFun K D} {c c' e e' : Cochain X Y} (h : Coh X Y c c')
    (h' : Coh X Y e e') : Coh X Y (c + e) (c' + e') := by
  have := Submodule.add_mem _ h h'
  show c + e - (c' + e') ∈ _
  rwa [add_sub_add_comm]

theorem Coh.smul {X Y : KFun K D} {c c' : Cochain X Y} (a : K) (h : Coh X Y c c') :
    Coh X Y (a • c) (a • c') := by
  have := Submodule.smul_mem _ a h
  rwa [smul_sub] at this

theorem coh_zero_iff {X Y : KFun K D} {c : Cochain X Y} :
    Coh X Y c 0 ↔ c ∈ LinearMap.range (cob X Y) := by
  simp [Coh]

/-- The class of a derivation. -/
def Ext1.mk {X Y : KFun K D} (c : Cochain X Y) (hc : c ∈ Der X Y) : Ext1 X Y :=
  Submodule.Quotient.mk ⟨c, hc⟩

theorem Ext1.mk_eq_mk_iff {X Y : KFun K D} {c c' : Cochain X Y} (hc : c ∈ Der X Y)
    (hc' : c' ∈ Der X Y) : Ext1.mk c hc = Ext1.mk c' hc' ↔ Coh X Y c c' := by
  unfold Ext1.mk
  rw [Submodule.Quotient.eq]
  rfl

theorem Ext1.mk_eq_zero_iff {X Y : KFun K D} {c : Cochain X Y} (hc : c ∈ Der X Y) :
    Ext1.mk c hc = 0 ↔ c ∈ LinearMap.range (cob X Y) := by
  unfold Ext1.mk
  rw [Submodule.Quotient.mk_eq_zero]
  rfl

theorem Ext1.mk_surjective {X Y : KFun K D} (z : Ext1 X Y) :
    ∃ c, ∃ hc : c ∈ Der X Y, Ext1.mk c hc = z := by
  obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact ⟨c, hc, rfl⟩

theorem Ext1.mk_add {X Y : KFun K D} {c c' : Cochain X Y} (hc : c ∈ Der X Y)
    (hc' : c' ∈ Der X Y) :
    Ext1.mk (c + c') (Submodule.add_mem _ hc hc') = Ext1.mk c hc + Ext1.mk c' hc' := rfl

/-- A linear map of cochains preserving derivations and inner derivations induces a map on
`Ext¹`. -/
def Ext1.map {X Y : KFun K D} {D' : Type u'} [Category.{v'} D'] {X' Y' : KFun K D'}
    (φ : Cochain X Y →ₗ[K] Cochain X' Y') (hD : ∀ c ∈ Der X Y, φ c ∈ Der X' Y')
    (hC : ∀ h, φ (cob X Y h) ∈ LinearMap.range (cob X' Y')) : Ext1 X Y →ₗ[K] Ext1 X' Y' :=
  Submodule.mapQ (Cob X Y) (Cob X' Y')
    (LinearMap.codRestrict (Der X' Y') (φ ∘ₗ (Der X Y).subtype) fun c => hD c.1 c.2)
    (by
      rintro ⟨c, hc⟩ ⟨h, rfl⟩
      exact hC h)

theorem Ext1.map_mk {X Y : KFun K D} {D' : Type u'} [Category.{v'} D'] {X' Y' : KFun K D'}
    (φ : Cochain X Y →ₗ[K] Cochain X' Y') (hD : ∀ c ∈ Der X Y, φ c ∈ Der X' Y')
    (hC : ∀ h, φ (cob X Y h) ∈ LinearMap.range (cob X' Y')) (c : Cochain X Y)
    (hc : c ∈ Der X Y) : Ext1.map φ hD hC (Ext1.mk c hc) = Ext1.mk (φ c) (hD c hc) := rfl

theorem coh_map {X Y : KFun K D} {D' : Type u'} [Category.{v'} D'] {X' Y' : KFun K D'}
    (φ : Cochain X Y →ₗ[K] Cochain X' Y')
    (hC : ∀ h, φ (cob X Y h) ∈ LinearMap.range (cob X' Y')) {c c' : Cochain X Y}
    (h : Coh X Y c c') : Coh X' Y' (φ c) (φ c') := by
  obtain ⟨k, hk⟩ := h
  have := hC k
  rwa [hk, map_sub] at this

end Basic

section Nat

variable {D : Type u} [Category.{v} D]

/-- A natural transformation of `KFun`s. -/
structure NatT (X X' : KFun K D) where
  /-- Components. -/
  app : ∀ d, X.obj d →ₗ[K] X'.obj d
  nat : ∀ {d d' : D} (f : d ⟶ d'), X'.map f ∘ₗ app d = app d' ∘ₗ X.map f

theorem NatT.nat_apply {X X' : KFun K D} (α : NatT X X') {d d' : D} (f : d ⟶ d') (x : X.obj d) :
    X'.map f (α.app d x) = α.app d' (X.map f x) := by
  rw [← LinearMap.comp_apply, α.nat]; rfl

/-- Precomposition of cochains with a natural transformation of the source. -/
def pull {X X' : KFun K D} (α : NatT X' X) (Y : KFun K D) : Cochain X Y →ₗ[K] Cochain X' Y where
  toFun c d d' f := c d d' f ∘ₗ α.app d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Postcomposition of cochains with a natural transformation of the target. -/
def push (X : KFun K D) {Y Y' : KFun K D} (β : NatT Y Y') : Cochain X Y →ₗ[K] Cochain X Y' where
  toFun c d d' f := β.app d' ∘ₗ c d d' f
  map_add' c c' := by funext d d' f; exact LinearMap.comp_add _ _ _
  map_smul' a c := by funext d d' f; exact LinearMap.comp_smul _ _ _

@[simp] theorem pull_apply {X X' Y : KFun K D} (α : NatT X' X) (c : Cochain X Y) {d d' : D}
    (f : d ⟶ d') (x : X'.obj d) : pull α Y c d d' f x = c d d' f (α.app d x) := rfl

@[simp] theorem push_apply {X Y Y' : KFun K D} (β : NatT Y Y') (c : Cochain X Y) {d d' : D}
    (f : d ⟶ d') (x : X.obj d) : push X β c d d' f x = β.app d' (c d d' f x) := rfl

theorem pull_der {X X' Y : KFun K D} (α : NatT X' X) {c : Cochain X Y} (hc : c ∈ Der X Y) :
    pull α Y c ∈ Der X' Y := by
  intro d d' d'' f g
  ext x
  simp only [pull, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.add_apply]
  rw [der_apply hc, α.nat_apply]

theorem push_der {X Y Y' : KFun K D} (β : NatT Y Y') {c : Cochain X Y} (hc : c ∈ Der X Y) :
    push X β c ∈ Der X Y' := by
  intro d d' d'' f g
  ext x
  simp only [push, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.add_apply]
  rw [der_apply hc, map_add, β.nat_apply]

theorem pull_cob {X X' Y : KFun K D} (α : NatT X' X) (h : Cochain0 X Y) :
    pull α Y (cob X Y h) = cob X' Y (fun d => h d ∘ₗ α.app d) := by
  funext d d' f
  ext x
  simp only [pull, cob_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.sub_apply]
  rw [α.nat_apply]

theorem push_cob {X Y Y' : KFun K D} (β : NatT Y Y') (h : Cochain0 X Y) :
    push X β (cob X Y h) = cob X Y' (fun d => β.app d ∘ₗ h d) := by
  funext d d' f
  ext x
  simp only [push, cob_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.sub_apply, map_sub]
  rw [β.nat_apply]

theorem pull_cob_mem {X X' Y : KFun K D} (α : NatT X' X) (h : Cochain0 X Y) :
    pull α Y (cob X Y h) ∈ LinearMap.range (cob X' Y) := ⟨_, (pull_cob α h).symm⟩

theorem push_cob_mem {X Y Y' : KFun K D} (β : NatT Y Y') (h : Cochain0 X Y) :
    push X β (cob X Y h) ∈ LinearMap.range (cob X Y') := ⟨_, (push_cob β h).symm⟩

/-- The identity natural transformation. -/
def NatT.id (X : KFun K D) : NatT X X := ⟨fun _ => LinearMap.id, fun _ => rfl⟩

/-- Composition of natural transformations. -/
def NatT.comp {X X' X'' : KFun K D} (α : NatT X X') (β : NatT X' X'') : NatT X X'' :=
  ⟨fun d => β.app d ∘ₗ α.app d, fun f => by
    rw [← LinearMap.comp_assoc, β.nat, LinearMap.comp_assoc, α.nat, LinearMap.comp_assoc]⟩

/-- A natural isomorphism of `KFun`s. -/
structure NatIso (X X' : KFun K D) where
  /-- Forward. -/
  hom : NatT X X'
  /-- Backward. -/
  inv : NatT X' X
  hom_inv : ∀ d (x : X.obj d), inv.app d (hom.app d x) = x
  inv_hom : ∀ d (x : X'.obj d), hom.app d (inv.app d x) = x

/-- A natural isomorphism of sources gives an isomorphism of `Ext¹`. -/
def extSrc {X X' : KFun K D} (e : NatIso X X') (Y : KFun K D) : Ext1 X Y ≃ₗ[K] Ext1 X' Y :=
  LinearEquiv.ofLinearMap
    (Ext1.map (pull e.inv Y) (fun _ hc => pull_der _ hc) (pull_cob_mem _))
    (Ext1.map (pull e.hom Y) (fun _ hc => pull_der _ hc) (pull_cob_mem _))
    (by
      refine LinearMap.ext fun z => ?_
      obtain ⟨c, hc, rfl⟩ := Ext1.mk_surjective z
      simp only [LinearMap.coe_comp, Function.comp_apply, Ext1.map_mk, LinearMap.id_coe, id_eq]
      congr 1
      funext d d' f; ext x
      simp [pull, e.inv_hom])
    (by
      refine LinearMap.ext fun z => ?_
      obtain ⟨c, hc, rfl⟩ := Ext1.mk_surjective z
      simp only [LinearMap.coe_comp, Function.comp_apply, Ext1.map_mk, LinearMap.id_coe, id_eq]
      congr 1
      funext d d' f; ext x
      simp [pull, e.hom_inv])

/-- A natural isomorphism of targets gives an isomorphism of `Ext¹`. -/
def extTgt (X : KFun K D) {Y Y' : KFun K D} (e : NatIso Y Y') : Ext1 X Y ≃ₗ[K] Ext1 X Y' :=
  LinearEquiv.ofLinearMap
    (Ext1.map (push X e.hom) (fun _ hc => push_der _ hc) (push_cob_mem _))
    (Ext1.map (push X e.inv) (fun _ hc => push_der _ hc) (push_cob_mem _))
    (by
      refine LinearMap.ext fun z => ?_
      obtain ⟨c, hc, rfl⟩ := Ext1.mk_surjective z
      simp only [LinearMap.coe_comp, Function.comp_apply, Ext1.map_mk, LinearMap.id_coe, id_eq]
      congr 1
      funext d d' f; ext x
      simp [push, e.inv_hom])
    (by
      refine LinearMap.ext fun z => ?_
      obtain ⟨c, hc, rfl⟩ := Ext1.mk_surjective z
      simp only [LinearMap.coe_comp, Function.comp_apply, Ext1.map_mk, LinearMap.id_coe, id_eq]
      congr 1
      funext d d' f; ext x
      simp [push, e.hom_inv])

/-- A natural endomorphism of the identity functor of `D`. -/
structure NatEnd (D : Type u) [Category.{v} D] where
  /-- Components. -/
  e : ∀ d : D, d ⟶ d
  nat : ∀ {d d' : D} (f : d ⟶ d'), f ≫ e d' = e d ≫ f

/-- The induced natural endomorphism of a `KFun`. -/
def KFun.endo (X : KFun K D) (e : NatEnd D) : NatT X X :=
  ⟨fun d => X.map (e.e d), fun f => by rw [← X.map_comp, ← X.map_comp, e.nat]⟩

/-- **Natural endomorphisms act equally on both arguments of `Ext¹`**: for a derivation `c` and a
natural endomorphism `e` of the identity, `Y(e) ∘ c − c ∘ X(e)` is the inner derivation of
`d ↦ c(e_d)`. -/
theorem coh_endo {X Y : KFun K D} (e : NatEnd D) {c : Cochain X Y} (hc : c ∈ Der X Y) :
    Coh X Y (push X (Y.endo e) c) (pull (X.endo e) Y c) := by
  refine ⟨fun d => c d d (e.e d), ?_⟩
  funext d d' f
  ext x
  simp only [cob_apply, push, pull, KFun.endo, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply]
  have h1 := der_apply hc f (e.e d') x
  have h2 := der_apply hc (e.e d) f x
  rw [e.nat f] at h1
  rw [h1] at h2
  rw [← sub_eq_zero, ← neg_eq_zero]
  rw [← sub_eq_zero] at h2
  rw [← h2]
  abel

end Nat

section Restrict

variable {D : Type u} [Category.{v} D] {D' : Type u'} [Category.{v'} D']

/-- Precomposition of a `KFun` with a functor. -/
@[reducible] def KFun.comp (X : KFun K D) (F : D' ⥤ D) : KFun K D' where
  obj d := X.obj (F.obj d)
  map f := X.map (F.map f)
  map_id d := by rw [F.map_id, X.map_id]
  map_comp f g := by rw [F.map_comp, X.map_comp]

/-- Restriction of cochains along a functor. -/
def restr (F : D' ⥤ D) (X Y : KFun K D) : Cochain X Y →ₗ[K] Cochain (X.comp F) (Y.comp F) where
  toFun c d d' f := c (F.obj d) (F.obj d') (F.map f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restr_der (F : D' ⥤ D) {X Y : KFun K D} {c : Cochain X Y} (hc : c ∈ Der X Y) :
    restr F X Y c ∈ Der (X.comp F) (Y.comp F) := by
  intro d d' d'' f g
  show c _ _ (F.map (f ≫ g)) = _
  rw [F.map_comp]
  exact hc _ _ _ _ _

theorem restr_cob (F : D' ⥤ D) (X Y : KFun K D) (h : Cochain0 X Y) :
    restr F X Y (cob X Y h) = cob (X.comp F) (Y.comp F) (fun d => h (F.obj d)) := rfl

theorem restr_cob_mem (F : D' ⥤ D) (X Y : KFun K D) (h : Cochain0 X Y) :
    restr F X Y (cob X Y h) ∈ LinearMap.range (cob (X.comp F) (Y.comp F)) :=
  ⟨_, (restr_cob F X Y h).symm⟩

end Restrict

section Adj

variable {D : Type u} [Category.{v} D] {E : Type u'} [Category.{v'} E]
variable {L : D ⥤ E} {R : E ⥤ D} (adj : L ⊣ R) (X : KFun K D) (Y : KFun K E)

/-- `Ψ c = c(L f) ∘ X(η)`. -/
def adjPsi : Cochain (X.comp R) Y →ₗ[K] Cochain X (Y.comp L) where
  toFun c d d' f := c (L.obj d) (L.obj d') (L.map f) ∘ₗ X.map (adj.unit.app d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `Θ c' = Y(ε) ∘ c'(R g)`. -/
def adjTheta : Cochain X (Y.comp L) →ₗ[K] Cochain (X.comp R) Y where
  toFun c e e' g := Y.map (adj.counit.app e') ∘ₗ c (R.obj e) (R.obj e') (R.map g)
  map_add' c c' := by funext e e' g; ext x; simp
  map_smul' a c := by funext e e' g; ext x; simp

@[simp] theorem adjPsi_apply (c : Cochain (X.comp R) Y) {d d' : D} (f : d ⟶ d') (x : X.obj d) :
    adjPsi adj X Y c d d' f x = c (L.obj d) (L.obj d') (L.map f) (X.map (adj.unit.app d) x) := rfl

@[simp] theorem adjTheta_apply (c : Cochain X (Y.comp L)) {e e' : E} (g : e ⟶ e')
    (x : X.obj (R.obj e)) :
    adjTheta adj X Y c e e' g x = Y.map (adj.counit.app e') (c (R.obj e) (R.obj e') (R.map g) x) :=
  rfl

theorem adj_X_unit (X : KFun K D) {d d' : D} (f : d ⟶ d') (x : X.obj d) :
    X.map (R.map (L.map f)) (X.map (adj.unit.app d) x) = X.map (adj.unit.app d') (X.map f x) := by
  rw [← KFun.map_comp_apply, ← KFun.map_comp_apply]
  exact congrArg (fun m => X.map m x) (adj.unit_naturality f)

theorem adj_Y_counit (Y : KFun K E) {e e' : E} (g : e ⟶ e') (z : Y.obj (L.obj (R.obj e))) :
    Y.map (adj.counit.app e') (Y.map (L.map (R.map g)) z) =
      Y.map g (Y.map (adj.counit.app e) z) := by
  rw [← KFun.map_comp_apply, ← KFun.map_comp_apply]
  exact congrArg (fun m => Y.map m z) (adj.counit_naturality g)

theorem adj_X_tri (X : KFun K D) (e : E) (x : X.obj (R.obj e)) :
    X.map (R.map (adj.counit.app e)) (X.map (adj.unit.app (R.obj e)) x) = x := by
  rw [← KFun.map_comp_apply]
  rw [show adj.unit.app (R.obj e) ≫ R.map (adj.counit.app e) = 𝟙 _ from
    adj.right_triangle_components e]
  exact KFun.map_id_apply _ _ _

theorem adj_Y_tri (Y : KFun K E) (d : D) (z : Y.obj (L.obj d)) :
    Y.map (adj.counit.app (L.obj d)) (Y.map (L.map (adj.unit.app d)) z) = z := by
  rw [← KFun.map_comp_apply]
  rw [show L.map (adj.unit.app d) ≫ adj.counit.app (L.obj d) = 𝟙 _ from
    adj.left_triangle_components d]
  exact KFun.map_id_apply _ _ _

theorem adjPsi_der {c : Cochain (X.comp R) Y} (hc : c ∈ Der (X.comp R) Y) :
    adjPsi adj X Y c ∈ Der X (Y.comp L) := by
  intro d d' d'' f g
  ext x
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  rw [adjPsi_apply, adjPsi_apply, adjPsi_apply, L.map_comp, der_apply hc]
  congr 2
  exact adj_X_unit adj X f x

theorem adjTheta_der {c : Cochain X (Y.comp L)} (hc : c ∈ Der X (Y.comp L)) :
    adjTheta adj X Y c ∈ Der (X.comp R) Y := by
  intro e e' e'' f g
  ext x
  simp only [LinearMap.comp_apply, LinearMap.add_apply]
  rw [adjTheta_apply, adjTheta_apply, adjTheta_apply, R.map_comp, der_apply hc, map_add]
  congr 1
  exact adj_Y_counit adj Y g _

theorem adjPsi_cob (h : Cochain0 (X.comp R) Y) :
    adjPsi adj X Y (cob (X.comp R) Y h) =
      cob X (Y.comp L) (fun d => h (L.obj d) ∘ₗ X.map (adj.unit.app d)) := by
  funext d d' f
  ext x
  rw [adjPsi_apply]
  simp only [cob_apply, LinearMap.comp_apply, LinearMap.sub_apply]
  congr 2
  exact adj_X_unit adj X f x

theorem adjTheta_cob (h : Cochain0 X (Y.comp L)) :
    adjTheta adj X Y (cob X (Y.comp L) h) =
      cob (X.comp R) Y (fun e => Y.map (adj.counit.app e) ∘ₗ h (R.obj e)) := by
  funext e e' g
  ext x
  rw [adjTheta_apply]
  simp only [cob_apply, LinearMap.comp_apply, LinearMap.sub_apply, map_sub]
  congr 1
  exact adj_Y_counit adj Y g _

theorem adj_theta_psi {c : Cochain (X.comp R) Y} (hc : c ∈ Der (X.comp R) Y) :
    Coh (X.comp R) Y (adjTheta adj X Y (adjPsi adj X Y c)) c := by
  refine ⟨fun e => c (L.obj (R.obj e)) e (adj.counit.app e) ∘ₗ X.map (adj.unit.app (R.obj e)), ?_⟩
  funext e e' g
  ext x
  simp only [cob_apply, LinearMap.comp_apply, LinearMap.sub_apply, Pi.sub_apply]
  rw [adjTheta_apply, adjPsi_apply]
  have h1 := der_apply hc (L.map (R.map g)) (adj.counit.app e') (X.map (adj.unit.app (R.obj e)) x)
  have h2 := der_apply hc (adj.counit.app e) g (X.map (adj.unit.app (R.obj e)) x)
  simp only [Functor.id_obj, Functor.comp_obj] at h1 h2
  rw [adj.counit_naturality] at h1
  rw [h1] at h2
  have h3 : (X.comp R).map (adj.counit.app e) (X.map (adj.unit.app (R.obj e)) x) = x :=
    adj_X_tri adj X e x
  have h4 : (X.comp R).map (L.map (R.map g)) (X.map (adj.unit.app (R.obj e)) x) =
      X.map (adj.unit.app (R.obj e')) ((X.comp R).map g x) := adj_X_unit adj X (R.map g) x
  rw [h3, h4] at h2
  rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, sub_eq_iff_eq_add]
  rw [h2]

theorem adj_psi_theta {c : Cochain X (Y.comp L)} (hc : c ∈ Der X (Y.comp L)) :
    Coh X (Y.comp L) (adjPsi adj X Y (adjTheta adj X Y c)) c := by
  refine ⟨fun d => -(Y.map (adj.counit.app (L.obj d)) ∘ₗ c d (R.obj (L.obj d)) (adj.unit.app d)),
    ?_⟩
  funext d d' f
  ext x
  simp only [cob_apply, LinearMap.comp_apply, LinearMap.sub_apply, Pi.sub_apply,
    LinearMap.neg_apply, LinearMap.comp_neg, LinearMap.neg_comp]
  rw [adjPsi_apply, adjTheta_apply]
  have h1 := der_apply hc f (adj.unit.app d') x
  have h2 := der_apply hc (adj.unit.app d) (R.map (L.map f)) x
  simp only [Functor.id_obj, Functor.comp_obj] at h1 h2
  rw [← adj.unit_naturality] at h1
  rw [h1] at h2
  have h3 := congrArg (Y.map (adj.counit.app (L.obj d'))) h2
  simp only [map_add] at h3
  have e1 : ∀ z, Y.map (adj.counit.app (L.obj d')) ((Y.comp L).map (adj.unit.app d') z) = z :=
    fun z => adj_Y_tri adj Y d' z
  have e2 : ∀ z, Y.map (adj.counit.app (L.obj d')) ((Y.comp L).map (R.map (L.map f)) z) =
      Y.map (L.map f) (Y.map (adj.counit.app (L.obj d)) z) :=
    fun z => adj_Y_counit adj Y (L.map f) z
  rw [e1, e2] at h3
  rw [← sub_eq_zero] at h3 ⊢
  rw [← h3]
  dsimp only [Functor.id_obj, Functor.comp_obj]
  abel

/-- **The adjunction isomorphism** `Ext¹(X ∘ R, Y) ≅ Ext¹(X, Y ∘ L)` for `L ⊣ R` (sum–diagonal
adjunction, `tensor:sp-cubic-cohomology`). -/
def extAdj : Ext1 (X.comp R) Y ≃ₗ[K] Ext1 X (Y.comp L) :=
  LinearEquiv.ofLinearMap
    (Ext1.map (adjPsi adj X Y) (fun _ hc => adjPsi_der adj X Y hc)
      (fun h => ⟨_, (adjPsi_cob adj X Y h).symm⟩))
    (Ext1.map (adjTheta adj X Y) (fun _ hc => adjTheta_der adj X Y hc)
      (fun h => ⟨_, (adjTheta_cob adj X Y h).symm⟩))
    (by
      refine LinearMap.ext fun z => ?_
      obtain ⟨c, hc, rfl⟩ := Ext1.mk_surjective z
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      exact (Ext1.mk_eq_mk_iff _ _).2 (adj_psi_theta adj X Y hc))
    (by
      refine LinearMap.ext fun z => ?_
      obtain ⟨c, hc, rfl⟩ := Ext1.mk_surjective z
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq]
      exact (Ext1.mk_eq_mk_iff _ _).2 (adj_theta_psi adj X Y hc))

end Adj

section Retract

variable {D : Type u} [Category.{v} D] {E : Type u'} [Category.{v'} E]

/-- **Retract lemma.** Let `r : V ⟶ G(P V)` and `q : G(P V) ⟶ V` be natural, and `c` a
derivation with `c ∘ X(r ≫ q) = c`. If the restriction of `c` along `G` is inner, so is `c`. -/
theorem cob_of_retract (G : D ⥤ E) (P : E ⥤ D) (r : ∀ V, V ⟶ G.obj (P.obj V))
    (q : ∀ V, G.obj (P.obj V) ⟶ V)
    (hr : ∀ (V V' : E) (m : V ⟶ V'), m ≫ r V' = r V ≫ G.map (P.map m))
    (hq : ∀ (V V' : E) (m : V ⟶ V'), G.map (P.map m) ≫ q V' = q V ≫ m)
    {X Y : KFun K E} {c : Cochain X Y} (hc : c ∈ Der X Y)
    (hπ : ∀ (V V' : E) (m : V ⟶ V') (x : X.obj V), c V V' m (X.map (r V ≫ q V) x) = c V V' m x)
    (hG : restr G X Y c ∈ LinearMap.range (cob (X.comp G) (Y.comp G))) :
    c ∈ LinearMap.range (cob X Y) := by
  obtain ⟨H, hH⟩ := hG
  refine ⟨fun V => Y.map (q V) ∘ₗ H (P.obj V) ∘ₗ X.map (r V) -
    c (G.obj (P.obj V)) V (q V) ∘ₗ X.map (r V), ?_⟩
  funext V V' m
  ext x
  have hHm := congrFun (congrFun (congrFun hH (P.obj V)) (P.obj V')) (P.map m)
  have hHm' := LinearMap.congr_fun hHm (X.map (r V) x)
  have hHm'' : c (G.obj (P.obj V)) (G.obj (P.obj V')) (G.map (P.map m)) (X.map (r V) x) =
      Y.map (G.map (P.map m)) (H (P.obj V) (X.map (r V) x)) -
        H (P.obj V') (X.map (G.map (P.map m)) (X.map (r V) x)) := hHm'.symm
  have e1 : (r V ≫ q V) ≫ m = r V ≫ (G.map (P.map m) ≫ q V') := by
    rw [hq, Category.assoc]
  have I1 := der_apply hc (r V ≫ q V) m x
  rw [hπ, e1] at I1
  have I2 := der_apply hc (r V) (G.map (P.map m) ≫ q V') x
  have I3 := der_apply hc (G.map (P.map m)) (q V') (X.map (r V) x)
  have I4 := der_apply hc (r V) (q V) x
  have n1 : X.map (G.map (P.map m)) (X.map (r V) x) = X.map (r V') (X.map m x) := by
    rw [← KFun.map_comp_apply, ← KFun.map_comp_apply, hr]
  have n2 : ∀ z, Y.map (G.map (P.map m) ≫ q V') z = Y.map m (Y.map (q V) z) := by
    intro z
    rw [← KFun.map_comp_apply, hq]
  have n3 : ∀ z, Y.map (q V') (Y.map (G.map (P.map m)) z) = Y.map m (Y.map (q V) z) := by
    intro z
    rw [← KFun.map_comp_apply, n2]
  rw [n1] at I3
  rw [I3, n2] at I2
  rw [I2, I4, map_add, hHm'', map_sub, n3, n1] at I1
  simp only [cob_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  rw [← sub_eq_zero] at I1 ⊢
  rw [← I1]
  abel

end Retract

section Prod

variable {C : Type u} [Category.{v} C] {P : Type u'} [Category.{v'} P]

/-- A morphism of `C × P` from its components. -/
def prodHom {U U' : C} {p p' : P} (f : U ⟶ U') (g : p ⟶ p') : ((U, p) : C × P) ⟶ (U', p') :=
  (f, g)

theorem prodHom_comp {U U' U'' : C} {p p' p'' : P} (f : U ⟶ U') (g : p ⟶ p') (f' : U' ⟶ U'')
    (g' : p' ⟶ p'') : prodHom f g ≫ prodHom f' g' = prodHom (f ≫ f') (g ≫ g') := rfl

/-- **Slice lemma.** On `C × P`, if every natural map `X(-, p) → Y(-, p')` in the `C`-variable
vanishes and the restriction of a derivation `c` to every slice `C × {p}` is inner, then `c` is
inner (`tensor:sp-cubic-cohomology`). -/
theorem cob_of_prod {X Y : KFun K (C × P)} {c : Cochain X Y} (hc : c ∈ Der X Y)
    (hhom : ∀ (p p' : P) (φ : ∀ U : C, X.obj (U, p) →ₗ[K] Y.obj (U, p')),
      (∀ (U U' : C) (f : U ⟶ U'), Y.map (prodHom f (𝟙 p')) ∘ₗ φ U =
        φ U' ∘ₗ X.map (prodHom f (𝟙 p))) → ∀ U, φ U = 0)
    (hslice : ∀ p : P, ∃ h : ∀ U : C, X.obj (U, p) →ₗ[K] Y.obj (U, p), ∀ (U U' : C) (f : U ⟶ U'),
      c (U, p) (U', p) (prodHom f (𝟙 p)) = Y.map (prodHom f (𝟙 p)) ∘ₗ h U -
        h U' ∘ₗ X.map (prodHom f (𝟙 p))) :
    c ∈ LinearMap.range (cob X Y) := by
  choose h hh using hslice
  refine ⟨fun d => h d.2 d.1, ?_⟩
  set c' := c - cob X Y (fun d => h d.2 d.1) with hc'
  have hc'der : c' ∈ Der X Y := Submodule.sub_mem _ hc (cob_mem_der _ _ _)
  have h0 : ∀ (U U' : C) (p : P) (f : U ⟶ U'), c' (U, p) (U', p) (prodHom f (𝟙 p)) = 0 := by
    intro U U' p f
    simp only [hc', Pi.sub_apply, cob_apply]
    rw [hh p U U' f]
    exact sub_self _
  suffices hz : c' = 0 by rw [sub_eq_zero] at hz; exact hz.symm
  funext d d' m
  obtain ⟨U, p⟩ := d
  obtain ⟨U', p'⟩ := d'
  have em : m = prodHom m.1 m.2 := rfl
  set f := m.1
  set g := m.2
  have e2 : prodHom f g = prodHom f (𝟙 p) ≫ prodHom (𝟙 U') g := by
    rw [prodHom_comp, Category.comp_id, Category.id_comp]
  have hnat : ∀ (W W' : C) (k : W ⟶ W'),
      Y.map (prodHom k (𝟙 p')) ∘ₗ c' (W, p) (W, p') (prodHom (𝟙 W) g) =
        c' (W', p) (W', p') (prodHom (𝟙 W') g) ∘ₗ X.map (prodHom k (𝟙 p)) := by
    intro W W' k
    have a1 := hc'der (W, p) (W, p') (W', p') (prodHom (𝟙 W) g) (prodHom k (𝟙 p'))
    have a2 := hc'der (W, p) (W', p) (W', p') (prodHom k (𝟙 p)) (prodHom (𝟙 W') g)
    have : prodHom (𝟙 W) g ≫ prodHom k (𝟙 p') = prodHom k (𝟙 p) ≫ prodHom (𝟙 W') g := by
      rw [prodHom_comp, prodHom_comp, Category.comp_id, Category.id_comp, Category.comp_id,
        Category.id_comp]
    rw [this, a2, h0 W W' p k, h0 W W' p' k] at a1
    simpa using a1.symm
  have hv := hhom p p' (fun W => c' (W, p) (W, p') (prodHom (𝟙 W) g)) hnat
  rw [em, e2, hc'der _ _ _ _ _, h0, hv U']
  simp

end Prod

end GroupIso.W23DV
