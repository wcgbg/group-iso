import GroupIso.Classical.Alg.Cogen.W15.ResScal
import GroupIso.Classical.Alg.Cogen.W4.FieldAlg
import GroupIso.Classical.Alg.Characters

/-!
# The twisted products of one factor in the coordinates of the field data

A helper for `W14Cogen.factorEnvCover_alg` (`family:combined-characteristic-two-action`), namespace `GroupIso.W15Cogen`.
The field data of a factor `a` (`W4Cogen.FieldDataOK`) give its field `L = F_p[X]/(poly)`,
`[L : F_p] = f`, an action `ρ` of `D` on `L^n`, and coordinate matrices `E` (natural module) and
`E^*` (dual module) such that `presCoord E : F_p^{d} → L^n`, `d = d_a`, carries the action of `D` on
the input module `V_a` to `ρ`, and `presCoord E^*` carries the contragredient action to `ρ^{-T}`.
In these coordinates the same-factor tensor products of the input (over `F_p`) split into the
twisted products over `L` (`ResScal.lean`):

  `V_a^{δ₁} ⊗_{F_p} V_a^{δ₂} ≅ ⊕_{j < f} L^n_{ρ^{δ₁}} ⊗_L (L^n_{ρ^{δ₂}})^{[j]}`,

where `δ = true` selects the dual, `j = 0` is the same-factor square or adjoint, and `j ≠ 0` are the
twisted products of `family:binary-images` (`fieldData_twistSplit`).

* `coordMat`, `presCoord_eq_coordMat`: `presCoord E` as a matrix over `L` applied to `F_p`-vectors.
* `coordBij_of_bijective`, `coordMat_intertwine`: the hypotheses of `twistSplit_bijective` and
  `twistSplit_equivariant` from bijective and equivariant coordinates.
* `fieldData_twistSplit`: the decomposition for the field data of a factor.

All proved; no citation.
-/

namespace GroupIso.W15Cogen

open GroupIso.Classical Matrix

section Coord

variable (F : FieldPres) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] [CharP F.K F.p]

/-- The matrix over `L = F.K` of the coordinate map `presCoord F a E` (`a` rows, `d` columns):
entry `(x, k)` is `Σ_t E_{(x, t), k} θ^t`. -/
noncomputable def coordMat (a d : ℕ) (E : FMat) : Matrix (Fin a) (Fin d) F.K :=
  fun x k => ∑ t : Fin F.deg,
    cL (p := F.p) (L := F.K) (decMat (decFp F.p) (a * F.deg) d E (finProdFinEquiv (x, t)) k) *
      AdjoinRoot.root F.toPoly ^ (t : ℕ)

variable {F}

/-- **`presCoord E` is the matrix `coordMat E` applied to `F_p`-vectors read in `L`.** -/
theorem presCoord_eq_coordMat (a d : ℕ) (E : FMat) (v : Fin d → ZMod F.p) :
    presCoord F a E v = coordMat F a d E *ᵥ fun k => cL (v k) := by
  funext x
  simp only [presCoord, coordMat, Matrix.mulVec, dotProduct, ZMod.natCast_zmod_val]
  have hc : ∀ z : ZMod F.p, ((z : ZMod F.p) : F.K) = cL (p := F.p) (L := F.K) z := fun z =>
    congrFun (congrArg DFunLike.coe (Subsingleton.elim (AdjoinRoot.of F.toPoly)
      (cL (p := F.p) (L := F.K)))) z
  simp only [hc, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Bijective coordinates give a matrix whose columns form an `F_p`-basis of `L^a`. -/
theorem coordBij_of_bijective {a d : ℕ} {E : FMat}
    (h : Function.Bijective (presCoord F a E : (Fin d → ZMod F.p) → Fin a → F.K)) :
    CoordBij (p := F.p) (coordMat F a d E) := by
  have e : (presCoord F a E : (Fin d → ZMod F.p) → Fin a → F.K) =
      fun c => coordMat F a d E *ᵥ fun k => cL (c k) :=
    funext fun c => presCoord_eq_coordMat a d E c
  unfold CoordBij
  rw [← e]
  exact h

/-- Equivariant coordinates give the matrix identity `U X = A U` (tested on the unit vectors). -/
theorem coordMat_intertwine {a d : ℕ} {E : FMat} (X : Matrix (Fin d) (Fin d) (ZMod F.p))
    (A : Matrix (Fin a) (Fin a) F.K)
    (h : ∀ v, presCoord F a E (X *ᵥ v) = A *ᵥ presCoord F a E v) :
    coordMat F a d E * X.map cL = A * coordMat F a d E := by
  ext x k
  have hk := congrFun (h (Pi.single k 1)) x
  rw [presCoord_eq_coordMat, presCoord_eq_coordMat] at hk
  have h1 : (fun l => cL (p := F.p) (L := F.K) ((X *ᵥ Pi.single k 1) l)) =
      X.map cL *ᵥ fun l => cL (p := F.p) (L := F.K) ((Pi.single k (1 : ZMod F.p) : Fin d → ZMod F.p) l) :=
    funext fun l => RingHom.map_mulVec _ _ _ _
  have h2 : (fun l => cL (p := F.p) (L := F.K) ((Pi.single k (1 : ZMod F.p) : Fin d → ZMod F.p) l)) =
      Pi.single k 1 := by
    funext l
    by_cases hl : l = k
    · subst hl; simp
    · simp [Pi.single_eq_of_ne hl]
  rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
    Matrix.mulVec_single_one] at hk
  exact hk

end Coord

/-! ### The field data of a factor -/

open W4Cogen

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The `F_p`-matrix of `g` on the natural module of the factor `a` (`δ = false`) or on its dual
(`δ = true`, the contragredient `g ↦ g^{-T}`). -/
noncomputable def natMat (a : ℕ) (δ : Bool) (g : I.grp) : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) :=
  ((if δ then dualHomR (I.d a) (I.natGL a g) else I.natGL a g : GL (Fin (I.d a)) (ZMod I.p)) :
    Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p))

/-- **The twisted products of one factor in the coordinates of the field data** (`family:combined-characteristic-two-action`). Let `p` be prime, `fd` correct field data and `a` a factor, with field
`L = F_p[X]/(poly_a)` of degree `f`, natural dimension `n` and coordinate matrices `E` (natural)
and `E^*` (dual). There is an action `ρ` of `D` on `L^n` (the one of `FieldDataOK`, a basic module
for every classical witness) such that for all `δ₁, δ₂` (`true`: the dual), with
`U = coordMat E^{(δ₁)}` and `V = coordMat E^{(δ₂)}`, the map
`Ψ(X) = (U X (V^{[j]})ᵀ)_{j < f}` from `Mat(d × d, F_p)` (the tensor product
`V_a^{δ₁} ⊗_{F_p} V_a^{δ₂}`, with `g` acting by `X ↦ X₁(g) X X₂(g)ᵀ`) to `Mat(n × n, L)^f` is a
bijection carrying the action of `g` to `Y_j ↦ ρ^{δ₁}(g) Y_j (ρ^{δ₂}(g)^{[j]})ᵀ`, where
`ρ^{true}(g) = ρ(g)^{-T}`. -/
theorem fieldData_twistSplit (fd : FieldData) (hfd : FieldDataOK I fd) (a : ℕ) (ha : a < I.t)
    [Fact (Irreducible (fdField I.p fd a).toPoly)] [CharP (fdField I.p fd a).K I.p] :
    ∃ ρ : I.grp →* GL (Fin (fdAt fd a).2.1) (fdField I.p fd a).K,
      (∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
        IsBasicRep Fs (ρ.comp Φ)) ∧
      ∀ δ₁ δ₂ : Bool,
        let U := coordMat (fdField I.p fd a) (fdAt fd a).2.1 (I.d a)
          (if δ₁ then (fdAt fd a).2.2.2 else (fdAt fd a).2.2.1)
        let V := coordMat (fdField I.p fd a) (fdAt fd a).2.1 (I.d a)
          (if δ₂ then (fdAt fd a).2.2.2 else (fdAt fd a).2.2.1)
        let ρM : Bool → I.grp → Matrix (Fin (fdAt fd a).2.1) (Fin (fdAt fd a).2.1)
            (fdField I.p fd a).K := fun δ g =>
          ((if δ then dualHom (fdAt fd a).2.1 (ρ g) else ρ g :
            GL (Fin (fdAt fd a).2.1) (fdField I.p fd a).K) : Matrix _ _ _)
        Function.Bijective (twistSplit (p := I.p) (fdField I.p fd a).deg U V) ∧
        ∀ (g : I.grp) (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p))
          (j : Fin (fdField I.p fd a).deg),
          twistSplit (p := I.p) (fdField I.p fd a).deg U V
              (natMat I a δ₁ g * X * (natMat I a δ₂ g)ᵀ) j =
            ρM δ₁ g * twistSplit (p := I.p) (fdField I.p fd a).deg U V X j *
              ((ρM δ₂ g).map fun z => z ^ I.p ^ (j : ℕ))ᵀ := by
  obtain ⟨-, hfa⟩ := hfd
  obtain ⟨hF, hfa⟩ := hfa a ha
  obtain ⟨ρ, hnat, hdual, hbasic⟩ := hfa
  refine ⟨ρ, hbasic, fun δ₁ δ₂ => ?_⟩
  have : Fact (fdField I.p fd a).p.Prime := ‹Fact I.p.Prime›
  have : Fintype (fdField I.p fd a).K := Module.fintypeOfFintype (FqLA.powBasis hF)
  have hcard : Fintype.card (fdField I.p fd a).K = I.p ^ (fdField I.p fd a).deg := Alg.card_K hF
  -- the coordinates of one side
  have side : ∀ δ : Bool,
      CoordBij (p := I.p) (coordMat (fdField I.p fd a) (fdAt fd a).2.1 (I.d a) (if δ then (fdAt fd a).2.2.2 else (fdAt fd a).2.2.1)) ∧
      ∀ g, coordMat (fdField I.p fd a) (fdAt fd a).2.1 (I.d a) (if δ then (fdAt fd a).2.2.2 else (fdAt fd a).2.2.1) *
          (natMat I a δ g).map cL =
        ((if δ then dualHom (fdAt fd a).2.1 (ρ g) else ρ g : GL (Fin (fdAt fd a).2.1) (fdField I.p fd a).K) : Matrix _ _ _) *
          coordMat (fdField I.p fd a) (fdAt fd a).2.1 (I.d a) (if δ then (fdAt fd a).2.2.2 else (fdAt fd a).2.2.1) := by
    intro δ
    cases δ
    · obtain ⟨-, hbij, heq⟩ := hnat
      refine ⟨coordBij_of_bijective hbij, fun g => coordMat_intertwine _ _ fun v => ?_⟩
      have := heq g v
      simpa [natMat] using this
    · obtain ⟨-, hbij, heq⟩ := hdual
      refine ⟨coordBij_of_bijective hbij, fun g => coordMat_intertwine _ _ fun v => ?_⟩
      have := heq g v
      simpa [natMat] using this
  obtain ⟨hU, hUe⟩ := side δ₁
  obtain ⟨hV, hVe⟩ := side δ₂
  refine ⟨twistSplit_bijective hcard hU hV, fun g X j => ?_⟩
  exact twistSplit_equivariant _ (hUe g) (hVe g) X j

end GroupIso.W15Cogen
