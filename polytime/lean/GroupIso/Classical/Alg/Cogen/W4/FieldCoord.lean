import GroupIso.Classical.Alg.Cogen.W4.FieldComm

/-!
# The field data: natural coordinates

`matrix:local-structural-input-its-construction`. Under `CHyp` (the commutant of the listed matrices `xs` on `V = F_p^d` is the
image of a field `K'` acting on `K'^{a'}` through `e : V ≅ K'^{a'}`), the field
`L = F_p[X]/(poly)` and the coordinate matrix `E` computed by `fieldOf` satisfy
(`CHyp.key`): `L` is a valid presented field, `n = a'`, `d = n f`, and for a field map
`τ : L → K'` with `τ(X) = ℓ` (where `θ` is the scalar `ℓ`) and vectors `b_j` with `e b_j` a
`K'`-basis, `Σ_j τ(ξ(y)_j) e(b_j) = e(y)` for `ξ = presCoord E`.

Consequences, for any such data (`KeyData`): `ξ` is bijective, `ξ(θ y) = X · ξ(y)`, and a matrix
commuting with `θ` acts `L`-linearly in the coordinates `ξ` (`linMat`). A representation of a
group by matrices commuting with `θ` gives a representation over `L` (`coordRep`).
-/

namespace GroupIso.W4Cogen

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.MatrixGroup.W3Coords GroupIso.Classical

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

/-! ### The pieces of `fieldOf` -/

/-- The listed commutant basis. -/
abbrev fCb (p d : ℕ) (xs : List FMat) : List FVec := interBasis p d d (xs.map fun X => (X, X))

/-- The primitive element. -/
abbrev fθ (p d budget : ℕ) (xs : List FMat) : FMat := primElt p d budget (fCb p d xs)

/-- The polynomial of the field. -/
abbrev fPoly (p d budget : ℕ) (xs : List FMat) : List ℕ :=
  polyOf p d (fCb p d xs).length (fθ p d budget xs)

/-- The greedy basis. -/
abbrev fKb (p d budget : ℕ) (xs : List FMat) : ℕ × List FVec :=
  kBasis p d (fCb p d xs).length (fθ p d budget xs)

/-- The coordinate matrix. -/
abbrev fE (p d budget : ℕ) (xs : List FMat) : FMat :=
  colsMatR d (unitCoords p d (fKb p d budget xs).2)

theorem fieldOf_eq (p d budget : ℕ) (xs : List FMat) :
    fieldOf p d budget xs = (fPoly p d budget xs, (fKb p d budget xs).1, fE p d budget xs,
      dualCoord p d ((fPoly p d budget xs).length - 1) (fKb p d budget xs).1
        (invL p ((fPoly p d budget xs).length - 1) (trMat ⟨p, fPoly p d budget xs⟩))
        (fKb p d budget xs).2) := rfl

theorem deg_polyOf (p d f : ℕ) (θ : FMat) : (coordField p (polyOf p d f θ)).deg = f := by
  simp [FieldPres.deg, polyOf]

/-! ### Coordinates as `coordMap` -/

theorem natCast_val_K (F : FieldPres) (hp : F.p = p) (x : ZMod p) :
    (((x.val : ℕ) : ZMod F.p) : F.K) = algebraMap (ZMod F.p) F.K (hp ▸ x) := by
  subst hp
  rw [ZMod.natCast_zmod_val]
  rfl

/-- **The coordinates `presCoord E` are `coordMap` of the matrix `xiOf`** (the coordinates of the
unit vectors in the basis `Sv`, grouped into elements of `L`). -/
theorem presCoord_eq_coordMap (poly : List ℕ) (a d f : ℕ) (Sv : List FVec)
    (hf : (coordField p poly).deg = f) (hd : d = a * f) (y : Fin d → ZMod p) :
    presCoord (coordField p poly) a (colsMatR d (unitCoords p d Sv)) y =
      coordMap (p := p) poly a d (xiOf p d f a Sv) y := by
  subst hf
  funext j
  simp only [presCoord, coordMap, Matrix.mulVec, dotProduct, decMat, decFp]
  simp_rw [natCast_val_K (coordField p poly) rfl]
  simp only [map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [xiOf, getD_map_range _ _ _ j.2, getD_map_range _ _ _ l.2]
  rw [FqLA.dec_eq_sum_range _ (N := (coordField p poly).deg) (by simp),
    ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [getD_map_range _ _ _ t.2]
  have hk : (t : ℕ) + (coordField p poly).deg * j < d := by
    rw [hd]
    calc (t : ℕ) + (coordField p poly).deg * j < (coordField p poly).deg + (coordField p poly).deg * j :=
          Nat.add_lt_add_right t.2 _
      _ = (coordField p poly).deg * (j + 1) := by ring
      _ ≤ (coordField p poly).deg * a := Nat.mul_le_mul_left _ j.2
      _ = a * (coordField p poly).deg := Nat.mul_comm _ _
  have hl : (l : ℕ) < (unitCoords p d Sv).length := by simp [unitCoords]
  simp only [colsMatR, finProdFinEquiv_apply_val]
  rw [getD_map_range _ _ _ hk, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
    List.headD_cons, map_natCast, ← List.getD_eq_getElem _ [] hl,
    show (t : ℕ) + (coordField p poly).deg * j = j * (coordField p poly).deg + t by ring]
  ring

/-! ### The key relation -/

section Key

variable {d : ℕ} {xs : List FMat} {K' : Type} [Field K'] [Fintype K'] [Algebra (ZMod p) K']
  {a' : ℕ} {e : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin a' → K')}

/-- **The key relation of the natural coordinates** (`matrix:local-structural-input-its-construction`): the computed field is
valid, the natural dimension is `a'`, `d = n f`, and there are a field map `τ : L → K'`
(`X ↦ ℓ`, where the primitive element `θ` is the scalar `ℓ`) and vectors `b_j` with `e b_j`
independent over `K'` such that `Σ_j τ(ξ(y)_j) e(b_j) = e(y)` for `ξ = presCoord E`. -/
theorem CHyp.key (h : CHyp xs e) {budget : ℕ} (hbud : p ^ d ≤ budget) :
    (coordField p (fPoly p d budget xs)).Valid ∧ (fKb p d budget xs).1 = a' ∧
    d = (fKb p d budget xs).1 * (coordField p (fPoly p d budget xs)).deg ∧
    IsUnit (M[d] (colsMatR d (fKb p d budget xs).2)) ∧
    ∃ (ℓ : K') (τ : (coordField p (fPoly p d budget xs)).K →ₐ[ZMod p] K')
      (b : Fin (fKb p d budget xs).1 → (Fin d → ZMod p)),
      (M[d] (fθ p d budget xs)) = scalM e ℓ ∧
      τ (AdjoinRoot.root (coordField p (fPoly p d budget xs)).toPoly) = ℓ ∧
      LinearIndependent K' (fun j => e (b j)) ∧
      ∀ y, ∑ j, τ (presCoord (coordField p (fPoly p d budget xs)) (fKb p d budget xs).1
        (fE p d budget xs) y j) • e (b j) = e y := by
  obtain ⟨ℓ, hθ, hind⟩ := h.primElt_spec hbud
  have hfC : (fCb p d xs).length = finrank (ZMod p) K' := h.commB_length
  have hind' : LinearIndependent (ZMod p) (fun i : Fin (finrank (ZMod p) K') => ℓ ^ (i : ℕ)) :=
    hind.comp (Fin.cast hfC.symm) (Fin.cast_injective _)
  obtain ⟨hV, hroot⟩ := h.polyOf_spec hθ hind'
  have hV' : (coordField p (fPoly p d budget xs)).Valid := by
    unfold fPoly; rw [hfC]; exact hV
  have hroot' : Polynomial.aeval ℓ (coordField p (fPoly p d budget xs)).toPoly = 0 := by
    unfold fPoly; rw [hfC]; exact hroot
  set f := (fCb p d xs).length with hf
  have hf0 : 0 < f := by rw [hfC]; exact Module.finrank_pos
  have : Nonempty (Fin f) := ⟨⟨0, hf0⟩⟩
  have hspan : Submodule.span (ZMod p) (Set.range fun i : Fin f => ℓ ^ (i : ℕ)) = ⊤ :=
    hind.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hfC])
  have hn : d = a' * f := by rw [hfC]; exact h.n_eq
  obtain ⟨ha, hlen, hsp, b, hb, hbind, -⟩ := kBasis_final (e := e) hθ hspan hf0 hn
  have hU := isUnit_colsMatR hlen hsp
  have hdeg : (coordField p (fPoly p d budget xs)).deg = f := deg_polyOf p d f _
  have hd : d = (fKb p d budget xs).1 * f := by rw [ha]; exact hn
  let τ : (coordField p (fPoly p d budget xs)).K →ₐ[ZMod p] K' :=
    AdjoinRoot.liftAlgHom (coordField p (fPoly p d budget xs)).toPoly (Algebra.ofId (ZMod p) K') ℓ
      (by rw [Polynomial.aeval_def] at hroot'; exact hroot')
  have hτ : τ (AdjoinRoot.root (coordField p (fPoly p d budget xs)).toPoly) = ℓ :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  refine ⟨hV', ha, by rw [hdeg]; exact hd, hU, ℓ, τ, b, hθ, hτ, hbind, fun y => ?_⟩
  rw [presCoord_eq_coordMap _ _ _ f _ hdeg hd]
  exact xi_key τ hθ hτ hd hU hb y

end Key

/-! ### Linearity of the coordinates -/

section Lin

variable (poly : List ℕ) (n d : ℕ) (E : FMat)

/-- `presCoord` through `algebraMap`. -/
theorem presCoord_apply_alg (y : Fin d → ZMod p) (j : Fin n) :
    presCoord (coordField p poly) n E y j = ∑ t : Fin (coordField p poly).deg,
      algebraMap (ZMod p) (coordField p poly).K
        ((decMat (decFp p) (n * (coordField p poly).deg) d E *ᵥ y) (finProdFinEquiv (j, t))) *
        AdjoinRoot.root (coordField p poly).toPoly ^ (t : ℕ) := by
  simp only [presCoord]
  simp_rw [natCast_val_K (coordField p poly) rfl]

/-- `presCoord` as an `F_p`-linear map. -/
noncomputable def presLin : (Fin d → ZMod p) →ₗ[ZMod p] (Fin n → (coordField p poly).K) where
  toFun := presCoord (coordField p poly) n E
  map_add' y y' := by
    funext j
    simp only [presCoord_apply_alg, Matrix.mulVec_add, Pi.add_apply, map_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' r y := by
    funext j
    simp only [presCoord_apply_alg, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, Algebra.smul_def]
    ring

theorem presLin_apply (y : Fin d → ZMod p) :
    presLin poly n d E y = presCoord (coordField p poly) n E y := rfl

end Lin

/-! ### Consequences of the key relation -/

section Cons

variable {poly : List ℕ} {n d : ℕ} {E : FMat} {θ : FMat} {K' : Type} [Field K']
  [Algebra (ZMod p) K'] {a' : ℕ} {e : (Fin d → ZMod p) ≃ₗ[ZMod p] (Fin a' → K')}
  [Fact (Irreducible (coordField p poly).toPoly)]
  {ℓ : K'} {τ : (coordField p poly).K →ₐ[ZMod p] K'} {b : Fin n → (Fin d → ZMod p)}

/-- The coefficients in a family `e b_j` independent over `K'` are unique (through `τ`). -/
theorem coeff_unique (hbind : LinearIndependent K' (fun j => e (b j)))
    {c c' : Fin n → (coordField p poly).K}
    (h : ∑ j, τ (c j) • e (b j) = ∑ j, τ (c' j) • e (b j)) : c = c' := by
  have h0 : ∑ j, (τ (c j) - τ (c' j)) • e (b j) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
  have := Fintype.linearIndependent_iff.1 hbind _ h0
  funext j
  exact (τ : (coordField p poly).K →+* K').injective (sub_eq_zero.1 (this j))

variable (hbind : LinearIndependent K' (fun j => e (b j)))
  (hkey : ∀ y, ∑ j, τ (presCoord (coordField p poly) n E y j) • e (b j) = e y)
include hbind hkey

/-- **The coordinates are bijective.** -/
theorem presCoord_bijective : Function.Bijective (presCoord (coordField p poly) n E :
    (Fin d → ZMod p) → Fin n → (coordField p poly).K) := by
  refine ⟨fun y y' hy => e.injective (by rw [← hkey y, ← hkey y', hy]), fun c => ?_⟩
  refine ⟨e.symm (∑ j, τ (c j) • e (b j)), coeff_unique (τ := τ) hbind ?_⟩
  rw [hkey, LinearEquiv.apply_symm_apply]

/-- **The primitive element acts as the root of `L`.** -/
theorem presCoord_theta (hθ : (M[d] θ) = scalM e ℓ) (hτ : τ (AdjoinRoot.root _) = ℓ)
    (y : Fin d → ZMod p) :
    presCoord (coordField p poly) n E ((M[d] θ) *ᵥ y) =
      AdjoinRoot.root (coordField p poly).toPoly • presCoord (coordField p poly) n E y := by
  refine coeff_unique (τ := τ) hbind ?_
  rw [hkey, hθ, e_scalM_mulVec, ← hkey y, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, hτ, smul_smul]

end Cons

end GroupIso.W4Cogen
