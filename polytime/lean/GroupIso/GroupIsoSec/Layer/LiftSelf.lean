import GroupIso.GroupIsoSec.Layer.LiftSolve
import GroupIso.GroupIsoSec.Layer.Pairs

/-!
# The lifting step: lifts of the stabilizer generators

`group:extension`, `group:main`. With `G` on both sides, the stabilizer of the transporter of
`group:h2-transport` is the group of pairs `(α, β)` for which `group:lift-equation` from
`(θ_G, f_G)` to itself is solvable, which is the image of `pairOfAut` in coordinates.

* `iso_pair`: an isomorphism of extensions preserving the kernel has the coordinate form
  `(u, q) ↦ (α u + b(q), β q)` with `b(1) = 0`, `(α, β)` compatible and `b` a solution of the lift
  equation (`compat_of_iso`).
* `extMap_trans`, `extMap_symm`: the coordinate forms of composites and inverses.
* `coordPair c qE`: the pair of automorphisms `(E(G), G / E(G))` in coordinates, an injective
  homomorphism into `GL(a, p) × Sym(Q)`; `coordPair_pairOfAut` computes it on `pairOfAut τ` from the
  coordinate form of `τ`.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec GroupIsoSec.ExtGroup Matrix

/-! ### Coordinate forms of isomorphisms of extensions -/

section ExtIso

variable {V Q : Type*} [AddCommGroup V] [Group Q]

/-- From `group:lift-equation`, `b(1) = 0`. -/
theorem lift_b_one {E E' : ExtData V Q} {α : V →+ V} {β : Q →* Q} {b : Q → V}
    (h : ∀ q r, b q + E'.θ (β q) (b r) - b (q * r) = α (E.f q r) - E'.f (β q) (β r)) :
    b 1 = 0 := by
  have h1 := h 1 1
  rw [map_one, θ_one, mul_one, (E.norm 1).1, (E'.norm 1).1, map_zero, sub_zero,
    add_sub_cancel_right] at h1
  exact h1

/-- **The coordinate form of an isomorphism of extensions preserving the kernel**
(`group:extension`), with `b(1) = 0`. -/
theorem iso_pair [Finite V] [Finite Q] {E E' : ExtData V Q} (Φ : ExtGroup E ≃* ExtGroup E')
    (hA : ∀ u, (Φ (ExtGroup.mk E u 1)).snd = 1) :
    ∃ (α : V ≃+ V) (β : Q ≃* Q) (b : Q → V),
      (∀ x, Φ x = extMap E E' (α : V →+ V) β.toMonoidHom b x) ∧ b 1 = 0 ∧
      (∀ q u, α (E.θ q u) = E'.θ (β q) (α u)) ∧
      ∀ q r, b q + E'.θ (β q) (b r) - b (q * r) = α (E.f q r) - E'.f (β q) (β r) := by
  obtain ⟨α, β, b, hΦ, hc, hl⟩ := compat_of_iso Φ hA
  exact ⟨α, β, b, hΦ, lift_b_one (α := (α : V →+ V)) (β := β.toMonoidHom) hl, hc, hl⟩

theorem extMap_mk {E E' : ExtData V Q} (α : V →+ V) (β : Q →* Q) (b : Q → V) (u : V) (q : Q) :
    extMap E E' α β b (ExtGroup.mk E u q) = ExtGroup.mk E' (α u + b q) (β q) := rfl

/-- The coordinate form of a composite. -/
theorem extMap_trans {E E' E'' : ExtData V Q} (F₁ : ExtGroup E ≃* ExtGroup E')
    (F₂ : ExtGroup E' ≃* ExtGroup E'') {α₁ α₂ : V →+ V} {β₁ β₂ : Q →* Q} {b₁ b₂ : Q → V}
    (h₁ : ∀ x, F₁ x = extMap E E' α₁ β₁ b₁ x) (h₂ : ∀ x, F₂ x = extMap E' E'' α₂ β₂ b₂ x)
    (x : ExtGroup E) :
    (F₁.trans F₂) x = extMap E E'' (α₂.comp α₁) (β₂.comp β₁)
      (fun q => α₂ (b₁ q) + b₂ (β₁ q)) x := by
  rw [MulEquiv.trans_apply, h₁, h₂]
  ext
  · simp only [extMap, fst_mk, snd_mk, map_add, AddMonoidHom.coe_comp, Function.comp_apply]
    abel
  · rfl

/-- The coordinate form of an inverse. -/
theorem extMap_symm {E E' : ExtData V Q} (F : ExtGroup E ≃* ExtGroup E') {α : V ≃+ V}
    {β : Q ≃* Q} {b : Q → V} (h : ∀ x, F x = extMap E E' (α : V →+ V) β.toMonoidHom b x)
    (y : ExtGroup E') :
    F.symm y = extMap E' E (α.symm : V →+ V) β.symm.toMonoidHom
      (fun r => -α.symm (b (β.symm r))) y := by
  apply F.injective
  rw [MulEquiv.apply_symm_apply, h]
  ext
  · simp only [extMap, fst_mk, snd_mk, AddMonoidHom.coe_ofClass, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply, map_add, map_neg, AddEquiv.apply_symm_apply]
    abel
  · simp [extMap]

end ExtIso

/-! ### Related lists -/

theorem forall₂_exists {α β γ : Type*} {R : α → β → Prop} {P : α → γ → Prop} {U : β → γ → Prop}
    {as : List α} {bs : List β} (h : List.Forall₂ R as bs)
    (hex : ∀ a b, R a b → b ∈ bs → ∃ c, P a c ∧ U b c) :
    ∃ cs : List γ, List.Forall₂ P as cs ∧ List.Forall₂ U bs cs := by
  induction h with
  | nil => exact ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | cons hab _ ih =>
    obtain ⟨c, hP, hU⟩ := hex _ _ hab List.mem_cons_self
    obtain ⟨cs, hPs, hUs⟩ := ih fun a b hr hb => hex a b hr (List.mem_cons_of_mem _ hb)
    exact ⟨c :: cs, List.Forall₂.cons hP hPs, List.Forall₂.cons hU hUs⟩

theorem set_eq_of_forall₂ {β γ : Type*} {f : γ → β} {bs : List β} {cs : List γ}
    (h : List.Forall₂ (fun b c => f c = b) bs cs) : {b | b ∈ bs} = f '' {c | c ∈ cs} := by
  induction h with
  | nil => ext; simp
  | cons hbc _ ih =>
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_image] at ih ⊢
    rw [Set.ext_iff] at ih
    constructor
    · rintro (rfl | hx)
      · exact ⟨_, Or.inl rfl, hbc⟩
      · obtain ⟨c, hc, rfl⟩ := (ih x).1 hx
        exact ⟨c, Or.inr hc, rfl⟩
    · rintro ⟨c, rfl | hc, rfl⟩
      · exact Or.inl hbc
      · exact Or.inr ((ih _).2 ⟨c, hc, rfl⟩)

/-! ### Listed data -/

theorem decMat_idMatL (p a : ℕ) : decMat (decFp p) a a (idMatL a) = 1 := by
  ext i j
  have hrow : (idMatL a).getD i [] = FpLA.toFVec (unitL a i) := by
    rw [idMatL, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp only [decMat, hrow, FpLA.toFVec, unitL, List.map_map]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  by_cases hij : i = j
  · subst hij; simp [decFp]
  · have : (j : ℕ) ≠ i := fun h => hij (Fin.ext h.symm)
    simp [decFp, Matrix.one_apply_ne hij, this]

theorem xL_getD (T : CayleyTable) {q r : ℕ} (hr : r < (desc T).length)
    (hq : q < (desc T).length) : (xL T).getD (q * (desc T).length + r) [] = fV T q r := by
  obtain ⟨d1, d2⟩ := div_mod_mul_add (x := q) hr
  have hlt : q * (desc T).length + r < (desc T).length * (desc T).length := by nlinarith
  rw [xL, List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range,
    d1, d2]

/-! ### Pairs of automorphisms in coordinates -/

section CoordPair

variable {G : Type*} [Group G] [Finite G] {Q : Type*} [Group Q] {p a : ℕ}
  (c : GroupIsoSec.eachar G ≃* Multiplicative (Fin a → ZMod p))
  (qE : Q ≃* G ⧸ GroupIsoSec.eachar G)

/-- An automorphism of `E(G)` in the coordinates `c`. -/
noncomputable def addConj (φ : MulAut (GroupIsoSec.eachar G)) : (Fin a → ZMod p) ≃+ (Fin a → ZMod p) where
  toFun v := Multiplicative.toAdd (c (φ (c.symm (Multiplicative.ofAdd v))))
  invFun v := Multiplicative.toAdd (c (φ.symm (c.symm (Multiplicative.ofAdd v))))
  left_inv v := by simp
  right_inv v := by simp
  map_add' v w := by simp [ofAdd_add, map_mul, toAdd_mul]

theorem addConj_apply (φ : MulAut (GroupIsoSec.eachar G)) (v : Fin a → ZMod p) :
    addConj c φ v = Multiplicative.toAdd (c (φ (c.symm (Multiplicative.ofAdd v)))) := rfl

theorem glOf_injective : Function.Injective (glOf (p := p) (a := a)) := by
  intro α β h
  ext v
  rw [← glOf_mulVec α v, ← glOf_mulVec β v, h]

theorem glOf_glEquiv (A : GL (Fin a) (ZMod p)) : glOf (glEquiv A) = A :=
  Units.ext (thMat_glEquiv A)

/-- **The pair of automorphisms `(E(G), G / E(G))` in coordinates**: `GL(a, p)` through `c`
and permutations of `Q` through `qE`. -/
noncomputable def coordPair : MulAut (GroupIsoSec.eachar G) × MulAut (G ⧸ GroupIsoSec.eachar G) →*
    GL (Fin a) (ZMod p) × Equiv.Perm Q where
  toFun π := (glOf (addConj c π.1), MulAut.toPerm (M := Q) (qE.trans (π.2.trans qE.symm)))
  map_one' := by
    refine Prod.ext (Units.ext (matrix_eq_of_mulVec fun v => ?_)) (Equiv.ext fun q => ?_)
    · rw [glOf_mulVec]
      simp [addConj_apply]
    · show qE.symm ((1 : MulAut (G ⧸ GroupIsoSec.eachar G)) (qE q)) = q
      rw [MulAut.one_apply, MulEquiv.symm_apply_apply]
  map_mul' π π' := by
    refine Prod.ext (Units.ext (matrix_eq_of_mulVec fun v => ?_)) (Equiv.ext fun q => ?_)
    · rw [Prod.fst_mul, Prod.fst_mul, Units.val_mul, ← Matrix.mulVec_mulVec, glOf_mulVec,
        glOf_mulVec, glOf_mulVec]
      simp [addConj_apply]
    · show qE.symm ((π.2 * π'.2) (qE q)) = qE.symm (π.2 (qE (qE.symm (π'.2 (qE q)))))
      rw [MulAut.mul_apply, MulEquiv.apply_symm_apply]

theorem coordPair_apply (π : MulAut (GroupIsoSec.eachar G) × MulAut (G ⧸ GroupIsoSec.eachar G)) :
    coordPair c qE π =
      (glOf (addConj c π.1), MulAut.toPerm (M := Q) (qE.trans (π.2.trans qE.symm))) := rfl

theorem coordPair_injective : Function.Injective (coordPair c qE) := by
  intro π π' h
  rw [coordPair_apply, coordPair_apply, Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h1' := glOf_injective h1
  refine Prod.ext (MulEquiv.ext fun u => ?_) (MulEquiv.ext fun x => ?_)
  · have := congrArg (fun e : (Fin a → ZMod p) ≃+ (Fin a → ZMod p) =>
      e (Multiplicative.toAdd (c u))) h1'
    simpa [addConj_apply] using this
  · have := congrArg (fun e : Equiv.Perm Q => e (qE.symm x)) h2
    change qE.symm (π.2 (qE (qE.symm x))) = qE.symm (π'.2 (qE (qE.symm x))) at this
    simp only [MulEquiv.apply_symm_apply] at this
    exact qE.symm.injective this

end CoordPair

/-! ### The coordinates of a table group -/

section Table

variable {T : CayleyTable} [Group (TableGroup T)] [Group (TableGroup (desc T))]
  {qE : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T)}
  (hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1) (hq : QuotSpec qE)
  {p a : ℕ} (c : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p))

/-- The elements of `E(G)` have coordinates `(c u, 1)`. -/
theorem eqvQ_of_mem {y : TableGroup T} (hy : y ∈ eachar (TableGroup T)) :
    eqvQ hmul hq c y = ExtGroup.mk _ (Multiplicative.toAdd (c ⟨y, hy⟩)) 1 := by
  have h := extEquivOf_apply_of_mem c (secF qE) (secF_mk hmul hq) (secF_one hmul hq) ⟨y, hy⟩
  show (comapEquiv (ext0 hmul hq c) qE).symm (extEquivOf c (secF qE) (secF_mk hmul hq)
    (secF_one hmul hq) y) = _
  rw [h]
  refine (comapEquiv_symm_apply _ _ _).trans ?_
  ext
  · rfl
  · show qE.symm 1 = 1
    exact map_one _

theorem eqvQ_symm_mk_zero (q : TableGroup (desc T)) :
    (eqvQ hmul hq c).symm (ExtGroup.mk _ 0 q) = secF qE (qE q) := by
  show (c.symm (Multiplicative.ofAdd 0) : TableGroup T) * secF qE (qE q) = _
  rw [ofAdd_zero, map_one, Subgroup.coe_one, one_mul]

/-- **The pair of an automorphism in coordinates** (`group:extension`): if `τ` in the coordinates
`eqvQ` is `(u, q) ↦ (α u + b(q), β q)` with `b(1) = 0`, then the pair of `τ` is `(α, β)`. -/
theorem coordPair_pairOfAut (τ : MulAut (TableGroup T)) {α : (Fin a → ZMod p) ≃+ (Fin a → ZMod p)}
    {β : TableGroup (desc T) ≃* TableGroup (desc T)} {b : TableGroup (desc T) → Fin a → ZMod p}
    (hτ : ∀ x, ((eqvQ hmul hq c).symm.trans (τ.trans (eqvQ hmul hq c))) x =
      extMap _ _ (α : (Fin a → ZMod p) →+ (Fin a → ZMod p)) β.toMonoidHom b x) (hb : b 1 = 0) :
    coordPair c qE (pairOfAut τ) = (glOf α, MulAut.toPerm (M := TableGroup (desc T)) β) := by
  rw [coordPair_apply]
  refine Prod.ext (congrArg glOf (AddEquiv.ext fun v => ?_)) (Equiv.ext fun q => ?_)
  · have h := hτ (ExtGroup.mk _ v 1)
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, eqvQ_symm_mk_one hmul hq c,
      eqvQ_of_mem hmul hq c (apply_mem_eachar τ (c.symm (Multiplicative.ofAdd v)).2),
      extMap_mk, hb, add_zero] at h
    exact congrArg ExtGroup.fst h
  · have h := hτ (ExtGroup.mk _ 0 q)
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, eqvQ_symm_mk_zero hmul hq c, extMap_mk] at h
    have h2 := congrArg ExtGroup.snd h
    rw [eqvQ_snd, ExtGroup.snd_mk] at h2
    show qE.symm (QuotientGroup.congr _ _ τ (map_eachar τ) (qE q)) = β q
    refine Eq.trans ?_ h2
    congr 1
    conv_lhs => rw [← secF_mk hmul hq (qE q)]
    rfl

end Table

end GroupIso.Layer
