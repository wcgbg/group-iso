import GroupIso.Deg2.W9Forms.Decode
import GroupIso.Deg2.W9Forms.SqForm
import GroupIso.Deg2.W9Forms.Ext
import GroupIso.Deg2.W5Cl.FixedHom

/-!
# The quadratic data of a square summand

For a summand `S` of kind `T/A` or `I_0` (a tensor square `T = V ⊗ V` of a basic module `V ≅ L^a`,
`family:binary-target-models`) in characteristic `2`, the quadratic data of the form step (the images of the
first copy under the maps of `homKerT`, compared as quadratic forms; `family:projected-equation-construction`) describe the class of the first copy in `T/A`:

* `kerHom_equivariant`: the maps of the kernel of `sysHom` are equivariant for `D`;
* `quad_imp`: if `h ∈ gInv` carries the quadratic data of `x_S` to those of `z_S`, then
  `h·x_S - z_S ∈ A` for the extended action `RhatA` (`W9Forms/Ext.lean`). The proof uses the
  transposition-compatible maps `Y ↦ sqB λ Y` on the block of `V` (`W9Forms/SqForm.lean`), which
  lie in the span of `homKerT` and are equivariant for every element acting linearly on `V`;
* `quad_iff`: for `g ∈ D`, the quadratic data of `x_S` are carried to those of `z_S` exactly when
  `g·x_S - z_S ∈ A`.
-/

namespace GroupIso.W9Forms

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA

noncomputable section

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "M[" n ", " m "] " A => decMat (decFp R.p) n m A
local notation "V[" n "] " v => decVec (decFp R.p) n v

/-- The first copy of a summand with `a = b` as a square matrix (the cast of `SumPres.sqView`). -/
def sqC {S : SumPres} (hab : S.a = S.b) (Y : Matrix (Fin S.a) (Fin S.b) S.L) :
    Matrix (Fin S.a) (Fin S.a) S.L :=
  Y.submatrix id (Fin.cast hab)

/-- **The maps of the kernel of `sysHom` are equivariant for `D`** (as
`W5Cl.homKer_equivariant`). -/
theorem kerHom_equivariant {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p)
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    {φ : Fin (wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)) → ZMod R.p}
    (hker : ∀ k < (gamsL R).length, phiM φ *
      (M[S.a * S.b * S.field.deg, S.a * S.b * S.field.deg] ((R.gens.map (ractL R.p S)).getD k [])) =
        ggM (M[wN R.dims, wN R.dims] ((gamsL R).getD k [])) * phiM φ)
    {g : R.Amb} (hg : g ∈ R.grp) (v : Fin (S.a * S.b * S.field.deg) → ZMod R.p) :
    reshapeM (phiM φ *ᵥ (Rhat R S ⟨g, hg⟩ *ᵥ v)) = Γw R g * reshapeM (phiM φ *ᵥ v) * (Γw R g)ᵀ := by
  change g ∈ Subgroup.closure R.genSet at hg
  revert v
  induction hg using Subgroup.closure_induction with
  | mem g hgen =>
    intro v
    obtain ⟨k, hk, hgk⟩ := hgen
    have h1 := hker k (by simpa using hk)
    rw [racts_decode hV hp h₁ h₂ (Subgroup.subset_closure ⟨k, hk, hgk⟩) hk hgk,
      gamsL_decode R hk hgk] at h1
    rw [mulVec_mulVec, h1, ← mulVec_mulVec, reshapeM_ggM]
  | one =>
    intro v
    have : (⟨1, R.grp.one_mem⟩ : R.grp) = 1 := rfl
    rw [this, Rhat_one hV hp h₁ h₂, one_mulVec, Γw_one]
    simp
  | mul g h hg hh ihg ihh =>
    intro v
    have : (⟨g * h, R.grp.mul_mem hg hh⟩ : R.grp) = ⟨g, hg⟩ * ⟨h, hh⟩ := rfl
    rw [this, Rhat_mul hV hp h₁ h₂, ← mulVec_mulVec, ihg, ihh, Γw_mul, transpose_mul]
    simp only [Matrix.mul_assoc]
  | inv g hg ihg =>
    intro v
    have hinv : (⟨g⁻¹, R.grp.inv_mem hg⟩ : R.grp) = (⟨g, hg⟩ : R.grp)⁻¹ := rfl
    have h1 : Rhat R S ⟨g, hg⟩ * Rhat R S ⟨g⁻¹, R.grp.inv_mem hg⟩ = 1 := by
      rw [hinv, ← Rhat_mul hV hp h₁ h₂, mul_inv_cancel, Rhat_one hV hp h₁ h₂]
    have h2 := ihg (Rhat R S ⟨g⁻¹, R.grp.inv_mem hg⟩ *ᵥ v)
    rw [show Rhat R S ⟨g, hg⟩ *ᵥ (Rhat R S ⟨g⁻¹, R.grp.inv_mem hg⟩ *ᵥ v) = v by
      rw [mulVec_mulVec, h1, one_mulVec]] at h2
    have hu : Γw R g⁻¹ * Γw R g = 1 := by rw [← Γw_mul, inv_mul_cancel, Γw_one]
    have key : ∀ X : Matrix (Fin (wN R.dims)) (Fin (wN R.dims)) (ZMod R.p),
        Γw R g⁻¹ * (Γw R g * X * (Γw R g)ᵀ) * (Γw R g⁻¹)ᵀ = X := by
      intro X
      calc Γw R g⁻¹ * (Γw R g * X * (Γw R g)ᵀ) * (Γw R g⁻¹)ᵀ
          = (Γw R g⁻¹ * Γw R g) * X * (Γw R g⁻¹ * Γw R g)ᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = X := by rw [hu]; simp
    rw [h2]
    exact (key _).symm

/-! ### Transporting quadratic forms between the coordinates of `W⁺` -/

omit hR in
theorem qf_toW (F : Matrix (WIdx R) (WIdx R) (ZMod R.p)) (v : Fin (wN R.dims) → ZMod R.p) :
    W7ClTwo.qf (toW R F) v = W7ClTwo.qf F (fun x => v (eWEquiv R x)) := by
  simp only [W7ClTwo.qf, toW, dotProduct, mulVec, submatrix_apply, Finset.mul_sum]
  rw [← (eWEquiv R).symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (eWEquiv R).symm.sum_comp]
  simp

theorem toW_sub (F G : Matrix (WIdx R) (WIdx R) (ZMod R.p)) : toW R (F - G) = toW R F - toW R G :=
  rfl

omit hR in
theorem toW_transpose (F : Matrix (WIdx R) (WIdx R) (ZMod R.p)) : toW R Fᵀ = (toW R F)ᵀ := rfl

theorem Γw_toW (g : R.Amb) (F : Matrix (WIdx R) (WIdx R) (ZMod R.p)) :
    Γw R g * toW R F * (Γw R g)ᵀ = toW R (gamM R g * F * (gamM R g)ᵀ) := by
  rw [← toW_toσ R (Γw R g), toσ_Γw, ← toW_mul, ← toW_transpose, ← toW_mul]

omit hR in
theorem single_transpose (s : Option (Fin R.t × Bool))
    (M : Matrix (Fin (dimL R s)) (Fin (dimL R s)) (ZMod R.p)) :
    single R s s Mᵀ = (single R s s M)ᵀ := by
  unfold W5Cl.single
  simp [transpose_mul, Matrix.mul_assoc]

/-- The coefficients of an additive map to the matrices on `W⁺`, flattened as in `phiM`. -/
def flatOf (m : ℕ) (Φ : (Fin m → ZMod R.p) →+ Matrix (WIdx R) (WIdx R) (ZMod R.p)) :
    Fin (wN R.dims * wN R.dims * m) → ZMod R.p :=
  fun col => toW R (Φ (Pi.single col.modNat 1)) col.divNat.divNat col.divNat.modNat

theorem phiM_flatOf (m : ℕ) (Φ : (Fin m → ZMod R.p) →+ Matrix (WIdx R) (WIdx R) (ZMod R.p))
    (u : Fin m → ZMod R.p) : reshapeM (phiM (flatOf m Φ) *ᵥ u) = toW R (Φ u) := by
  let ΦL := Φ.toZModLinearMap R.p
  have hu : u = ∑ mm, u mm • Pi.single mm 1 := by
    funext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hu]
  ext r c
  simp only [reshapeM, phiM, flatOf, of_apply, mulVec, dotProduct, divNat_fpf, modNat_fpf]
  rw [map_sum]
  simp only [toW, submatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun mm _ => ?_
  have : Φ (u mm • Pi.single mm 1) = u mm • Φ (Pi.single mm 1) :=
    (Φ.toZModLinearMap R.p).map_smul (u mm) (Pi.single mm 1)
  rw [this, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem phiM_add {w m : ℕ} (x y : Fin (w * w * m) → ZMod R.p) : phiM (x + y) = phiM x + phiM y := by
  ext; simp [phiM]

theorem phiM_smul {w m : ℕ} (c : ZMod R.p) (x : Fin (w * w * m) → ZMod R.p) :
    phiM (c • x) = c • phiM x := by
  ext; simp [phiM]

theorem phiM_zero {w m : ℕ} : phiM (0 : Fin (w * w * m) → ZMod R.p) = 0 := by
  ext; simp [phiM]

/-- The quadratic data condition is linear in the map. -/
theorem quad_span {w m : ℕ} (G : Matrix (Fin w) (Fin w) (ZMod R.p)) (xs zs : Fin m → ZMod R.p)
    {vs : List FVec}
    (hq : ∀ φ ∈ vs, qPoly (G * reshapeM (phiM (V[w * w * m] φ) *ᵥ xs) * Gᵀ) =
      qPoly (reshapeM (phiM (V[w * w * m] φ) *ᵥ zs)))
    {ψ : Fin (w * w * m) → ZMod R.p} (hψ : ψ ∈ spanVecs (decFp R.p) (w * w * m) vs) :
    qPoly (G * reshapeM (phiM ψ *ᵥ xs) * Gᵀ) = qPoly (reshapeM (phiM ψ *ᵥ zs)) := by
  refine Submodule.span_induction (p := fun ψ _ => qPoly (G * reshapeM (phiM ψ *ᵥ xs) * Gᵀ) =
    qPoly (reshapeM (phiM ψ *ᵥ zs))) ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨φ, hφ, rfl⟩
    exact hq φ hφ
  · simp only [phiM_zero, zero_mulVec]
    have : reshapeM (0 : Fin (w * w) → ZMod R.p) = 0 := by ext; simp [reshapeM]
    rw [this, Matrix.mul_zero, Matrix.zero_mul]
  · intro x y _ _ hx hy
    rw [phiM_add, add_mulVec, add_mulVec, reshapeM_add, reshapeM_add, Matrix.mul_add,
      Matrix.add_mul, qPoly_add, qPoly_add, hx, hy]
  · intro c x _ hx
    rw [phiM_smul, smul_mulVec, smul_mulVec, reshapeM_smul, reshapeM_smul, Matrix.mul_smul,
      Matrix.smul_mul, qPoly_smul, qPoly_smul, hx]

/-- **Quadratic data force `h·x_S - z_S ∈ A`**: if `h ∈ gInv` carries
the quadratic data of `x_S` to those of `z_S`, then `RhatA h · x_S - z_S` lies in `A`. -/
theorem quad_imp {S : SumPres} [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (hV : S.field.Valid) (hp : S.field.p = R.p) (h2 : R.p = 2)
    (hab : S.a = S.b) (hsrc : S.src₂ = S.src₁) (hcoord : S.coord₂ = S.coord₁) {i : ℕ} {δ : Bool}
    (hs : S.src₁ = some (i, δ))
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    (hRV : R.Valid) {h : R.Amb} (hh : h ∈ gInv R) (xs zs : Fin (S.a * S.b * S.field.deg) → ZMod R.p)
    (hq : ∀ φ ∈ homKerT R.p (wN R.dims) (S.a * S.b * S.field.deg) S.b S.field.deg (gamsL R)
        (R.gens.map (ractL R.p S)),
      qPoly (Γw R h * reshapeM (phiM (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ) *ᵥ
          xs) * (Γw R h)ᵀ) =
        qPoly (reshapeM (phiM (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ) *ᵥ zs))) :
    sqC hab (Coord R.p S (RhatA S h *ᵥ xs - zs)) ∈ altSub := by
  rcases S with ⟨⟨q, poly⟩, a, b, src₁, coord₁, src₂, coord₂, kind, form⟩
  simp only at hp hab hsrc hcoord hs
  subst q b coord₂ src₁ src₂
  have hB := h₁
  obtain ⟨hi, hbij, hint⟩ := hB
  have : Module.Finite (ZMod R.p) (FieldPres.mk R.p poly).K :=
    Module.Finite.of_basis (FqLA.powBasis hV)
  have : CharP (FieldPres.mk R.p poly).K 2 := by
    rw [← h2]; exact charP_of_injective_algebraMap (algebraMap (ZMod R.p) _).injective R.p
  obtain ⟨τ, hτ⟩ : ∃ τ : Module.Dual (ZMod R.p) (FieldPres.mk R.p poly).K, τ 1 ≠ 0 := by
    by_contra hne
    push Not at hne
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff (ZMod R.p) _).1 hne)
  set P := LinearEquiv.ofBijective (presLin R.p poly a (R.d i) coord₁) hbij with hPdef
  let Ψ : (FieldPres.mk R.p poly).K → (Fin (a * a * (FieldPres.mk R.p poly).deg) → ZMod R.p) →+
      Matrix (WIdx R) (WIdx R) (ZMod R.p) := fun lam =>
    AddMonoidHom.mk' (fun u => single R (some (⟨i, hi⟩, δ)) (some (⟨i, hi⟩, δ)) (sqB τ hτ P lam
        (Coord R.p (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ), coord₁, kind, form⟩ :
        SumPres) u)))
      (fun u u' => by rw [Coord_add (P := R.p) (S := (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁,
          some (i, δ), coord₁, kind, form⟩ : SumPres)) rfl, sqB_add, single_add])
  have hΨ : ∀ lam u, Ψ lam u = single R (some (⟨i, hi⟩, δ)) (some (⟨i, hi⟩, δ)) (sqB τ hτ P lam
      (Coord R.p (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ), coord₁, kind, form⟩ :
      SumPres) u)) := fun _ _ => rfl
  have hΨeq : ∀ lam (h' : R.Amb) (A' : Matrix (Fin a) (Fin a) (FieldPres.mk R.p poly).K),
      (∀ v, presCoord (FieldPres.mk R.p poly) a coord₁ (blkL R h' (some (⟨i, hi⟩, δ)) *ᵥ v) = A'
          *ᵥ presCoord (FieldPres.mk R.p poly) a coord₁ v) →
      ∀ u, Ψ lam (RhatA (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ), coord₁, kind, form⟩
          : SumPres) h' *ᵥ u) = gamM R h' * Ψ lam u * (gamM R h')ᵀ := by
    intro lam h' A' hA' u
    have hC := CmatA_spec (S := (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ), coord₁,
        kind, form⟩ : SumPres)) hV rfl hi hbij hA'
    rw [hΨ, hΨ, Coord_RhatA hC hC u, sqB_intertwine τ hτ P lam (g := blkL R h' (some (⟨i, hi⟩,
        δ))) hA',
      gamM_single]
  have hΨD : ∀ lam (g : R.grp) u, Ψ lam (Rhat R (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i,
      δ), coord₁, kind, form⟩ : SumPres) g *ᵥ u) =
      gamM R g * Ψ lam u * (gamM R g)ᵀ := by
    intro lam g u
    rw [← RhatA_eq_Rhat h₁ h₂ g]
    exact hΨeq lam g (ρ₁ g) (fun v => by rw [blkL_some hi]; exact hint g v) u
  have hΨT : ∀ lam u, Ψ lam (u ∘ trP a (FieldPres.mk R.p poly).deg) = (Ψ lam u)ᵀ := by
    intro lam u
    have hC : Coord R.p (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ), coord₁, kind, form⟩
        : SumPres) (u ∘ trP a (FieldPres.mk R.p poly).deg) = (Coord R.p (⟨⟨R.p, poly⟩, a, a, some
        (i, δ), coord₁, some (i, δ), coord₁, kind, form⟩ : SumPres) u)ᵀ := by
      ext x y
      simp only [Coord, of_apply, transpose_apply, Function.comp_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [trP_fpf]
    rw [hΨ, hΨ, hC, sqB_transpose, single_transpose]
  have hspan : ∀ lam, flatOf (a * a * (FieldPres.mk R.p poly).deg) (Ψ lam) ∈ spanVecs (decFp R.p)
      (wN R.dims * wN R.dims * (a * a * (FieldPres.mk R.p poly).deg))
      (homKerT R.p (wN R.dims) (a * a * (FieldPres.mk R.p poly).deg) a (FieldPres.mk R.p poly).deg
          (gamsL R) (R.gens.map (ractL R.p (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ),
          coord₁, kind, form⟩ : SumPres)))) := by
    intro lam
    rw [homKerT_mem]
    refine ⟨fun k hk => ?_, fun u mm => ?_⟩
    · have hk' : k < R.gens.length := by simpa using hk
      rw [racts_decode hV rfl h₁ h₂ (genElt_mem R hRV hk') hk'
        (genElt_apply R hRV hk'), gamsL_decode R hk' (genElt_apply R hRV hk')]
      refine rect_ext fun u => ?_
      apply reshapeM_injective (p := R.p)
      rw [← mulVec_mulVec, ← mulVec_mulVec, reshapeM_ggM, phiM_flatOf, phiM_flatOf, hΨD,
        Γw_toW]
    · have hsg : (Pi.single (trP a (FieldPres.mk R.p poly).deg mm) 1 : Fin (a * a * (FieldPres.mk
        R.p poly).deg) → ZMod R.p) =
          Pi.single mm 1 ∘ trP a (FieldPres.mk R.p poly).deg := by
        funext k
        simp only [Function.comp_apply, Pi.single_apply]
        congr 1
        exact propext ⟨fun e => by rw [e, trP_trP], fun e => by rw [← e, trP_trP]⟩
      simp only [phiM, flatOf, of_apply, divNat_fpf, modNat_fpf]
      rw [hsg, hΨT, toW_transpose, ← fpf_divNat_modNat u, swapW_fpf]
      simp only [transpose_apply, divNat_fpf, modNat_fpf]
  have hqψ : ∀ lam, qPoly (Γw R h * reshapeM (phiM (flatOf (a * a * (FieldPres.mk R.p poly).deg)
      (Ψ lam)) *ᵥ xs) *
      (Γw R h)ᵀ) = qPoly (reshapeM (phiM (flatOf (a * a * (FieldPres.mk R.p poly).deg) (Ψ lam)) *ᵥ
          zs)) :=
    fun lam => quad_span _ xs zs hq (hspan lam)
  obtain ⟨A, hA⟩ := exists_linA hV rfl h₁ hh
  have hsq : ∀ Y : Matrix (Fin a) (Fin a) (FieldPres.mk R.p poly).K,
      sqC (S := (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ), coord₁, kind, form⟩ :
          SumPres)) rfl Y = Y := fun Y => by ext; simp [sqC]
  rw [hsq]
  apply mem_altSub_of_qf_sqB τ hτ P
  intro lam ξ
  have e1 := hqψ lam
  rw [phiM_flatOf, phiM_flatOf, Γw_toW, ← hΨeq lam h A hA xs] at e1
  have e2 : qPoly (toW R (Ψ lam (RhatA (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ),
      coord₁, kind, form⟩ : SumPres) h *ᵥ xs - zs))) = 0 := by
    rw [map_sub, toW_sub, qPoly_sub, e1, sub_self]
  have e3 := congrArg (MvPolynomial.eval (fun r => (ιL R (some (⟨i, hi⟩, δ)) *ᵥ ξ) ((eWEquiv
      R).symm r))) e2
  rw [eval_qPoly, map_zero, qf_toW] at e3
  simp only [Equiv.symm_apply_apply] at e3
  rw [hΨ, W7ClTwo.qf_single, mulVec_mulVec, W7ClTwo.transpose_ιL_mul_ιL, one_mulVec] at e3
  exact e3

theorem reshapeM_sub {w : ℕ} (v v' : Fin (w * w) → ZMod R.p) :
    reshapeM (v - v') = reshapeM v - reshapeM v' := by
  ext r c; simp [reshapeM]

/-! ### The coordinates are a bijection -/

theorem Coord_surjective {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p) :
    Function.Surjective (Coord R.p S) := by
  have hcard : Nat.card S.L = R.p ^ S.field.deg := by rw [natCard_K hV, hp]
  have : Finite S.L :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ hR.out.ne_zero)
  refine ((Coord_injective hV hp).bijective_of_nat_card_le ?_).2
  change Nat.card (Fin S.a → Fin S.b → S.L) ≤ _
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_fin,
    Nat.card_zmod, hcard, ← pow_mul, ← pow_mul]
  apply le_of_eq
  congr 1
  ring

/-- **The quadratic data of a square summand, for an element of `D`** (`family:projected-equation-construction`): `g` carries the quadratic data of `x_S` to those of `z_S` exactly when
`g·x_S - z_S ∈ A`. -/
theorem quad_iff {S : SumPres} [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (hV : S.field.Valid) (hp : S.field.p = R.p) (h2 : R.p = 2)
    (hab : S.a = S.b) (hsrc : S.src₂ = S.src₁) (hcoord : S.coord₂ = S.coord₁) {i : ℕ} {δ : Bool}
    (hs : S.src₁ = some (i, δ))
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    (hRV : R.Valid) {g : R.Amb} (hg : g ∈ R.grp) (xs zs : Fin (S.a * S.b * S.field.deg) → ZMod
        R.p) :
    (∀ φ ∈ homKerT R.p (wN R.dims) (S.a * S.b * S.field.deg) S.b S.field.deg (gamsL R)
        (R.gens.map (ractL R.p S)),
      qPoly (Γw R g * reshapeM (phiM (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ) *ᵥ
          xs) * (Γw R g)ᵀ) =
        qPoly (reshapeM (phiM (V[wN R.dims * wN R.dims * (S.a * S.b * S.field.deg)] φ) *ᵥ zs))) ↔
      sqC hab (Coord R.p S (Rhat R S ⟨g, hg⟩ *ᵥ xs - zs)) ∈ altSub := by
  constructor
  · intro hq
    have := quad_imp hV hp h2 hab hsrc hcoord hs h₁ h₂ hRV (grp_le_gInv R hg) xs zs hq
    rwa [show g = ((⟨g, hg⟩ : R.grp) : R.Amb) from rfl, RhatA_eq_Rhat h₁ h₂] at this
  · intro halt φ hφ
    rcases S with ⟨⟨q, poly⟩, a, b, src₁, coord₁, src₂, coord₂, kind, form⟩
    simp only at hp hab hsrc hcoord hs
    subst q b coord₂ src₁ src₂
    have : CharP (ZMod R.p) 2 := CharP.congr R.p h2
    obtain ⟨hker, htr⟩ := (homKerT_mem _ _ _ _ _ _).1 (Submodule.subset_span ⟨φ, hφ, rfl⟩)
    rw [← kerHom_equivariant hV rfl h₁ h₂ hker hg xs]
    have hsq : ∀ Y : Matrix (Fin a) (Fin a) (FieldPres.mk R.p poly).K,
        sqC (S := (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁, some (i, δ), coord₁, kind, form⟩ :
          SumPres)) rfl Y = Y := fun Y => by ext; simp [sqC]
    rw [hsq] at halt
    obtain ⟨X, hX⟩ := halt
    obtain ⟨v, hv⟩ := Coord_surjective (S := (⟨⟨R.p, poly⟩, a, a, some (i, δ), coord₁,
      some (i, δ), coord₁, kind, form⟩ : SumPres)) hV rfl X
    have hu : Rhat R _ ⟨g, hg⟩ *ᵥ xs - zs = v + v ∘ trP a (FieldPres.mk R.p poly).deg := by
      apply Coord_injective hV rfl
      rw [Coord_add rfl, ← hX, hv]
      change X + Xᵀ = X + _
      congr 1
      ext x y
      rw [← hv]
      simp only [Coord, of_apply, transpose_apply, Function.comp_apply]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [trP_fpf]
    rw [← sub_eq_zero, ← qPoly_sub, ← reshapeM_sub, ← mulVec_sub, hu, mulVec_add,
      reshapeM_add, phiM_trP htr, qPoly_add_transpose]

/-! ### The invariant linear map `ℓ` in prime-field coordinates -/

/-- **The `F_p`-matrix of `ℓ`** (`family:sp-square`): `ellL S` acts on the coordinates of the
first copy as `Y ↦ ℓ(Y)` followed by an injective additive map `L → F_p^f`. -/
theorem ellL_decode {S : SumPres} [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (hV : S.field.Valid) (hp : S.field.p = R.p) (hab : S.a = S.b) :
    ∃ ι : S.L →+ (Fin (degL S) → ZMod R.p), Function.Injective ι ∧
      ∀ v : Fin (S.a * S.b * S.field.deg) → ZMod R.p,
        (M[degL S, S.a * S.b * S.field.deg] (ellL S)) *ᵥ v =
          ι (ellMat S.formMat (sqC hab (Coord R.p S v))) := by
  rcases S with ⟨⟨q, poly⟩, a, b, src₁, coord₁, src₂, coord₂, kind, form⟩
  simp only at hp hab
  subst q b
  set F : FieldPres := ⟨R.p, poly⟩ with hF
  refine ⟨(FqLA.coord hV).toLinearMap.toAddMonoidHom, (FqLA.coord hV).injective, fun v => ?_⟩
  have hsq : ∀ Y : Matrix (Fin a) (Fin a) F.K,
      sqC (S := (⟨F, a, a, src₁, coord₁, src₂, coord₂, kind, form⟩ : SumPres)) rfl Y = Y :=
    fun Y => by ext; simp [sqC]
  rw [hsq]
  funext s
  have hd : (s : ℕ) < 1 * F.deg := by rw [one_mul]; exact s.2
  have h1 := congrFun (FqLA.decMat_expandMat_mulVec hV 1 (a * a)
    [ellRow ⟨F, a, a, src₁, coord₁, src₂, coord₂, kind, form⟩] v) ⟨s, hd⟩
  have hdiv : (⟨s, hd⟩ : Fin (1 * F.deg)).divNat = 0 := Subsingleton.elim _ _
  have hmod : (⟨s, hd⟩ : Fin (1 * F.deg)).modNat = s := by
    ext
    show (s : ℕ) % F.deg = s
    exact Nat.mod_eq_of_lt s.2
  rw [FqLA.flat_apply, hdiv, hmod] at h1
  refine h1.trans (congrFun (congrArg (FqLA.coord hV) ?_) s)
  simp only [mulVec, dotProduct, ellMat, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sum_fpf]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hq : ((finProdFinEquiv (x, y) : Fin (a * a)) : ℕ) / a = x ∧
      ((finProdFinEquiv (x, y) : Fin (a * a)) : ℕ) % a = y := by
    simp only [finProdFinEquiv_apply_val]
    have hy := y.2
    exact ⟨by rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hy, zero_add],
      by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]⟩
  have hrow : decMat F.dec 1 (a * a) [ellRow ⟨F, a, a, src₁, coord₁, src₂, coord₂, kind, form⟩] 0
      (finProdFinEquiv (x, y)) = if x < y then decMat F.dec a a form x y else 0 := by
    simp only [decMat, ellRow, Fin.val_zero, List.getD_cons_zero]
    rw [getD_map_range _ _ (finProdFinEquiv (x, y)).2, hq.1, hq.2]
    by_cases hxy : x < y
    · rw [ite_eq_left (Nat.sub_pos_of_lt hxy), ite_eq_left hxy]; rfl
    · rw [ite_eq_right (by rw [Nat.sub_pos_iff_lt]; exact hxy), ite_eq_right hxy, FqLA.dec_nil]
  have hY : (FqLA.flat hV (a * a)).symm v (finProdFinEquiv (x, y)) =
      Coord R.p (⟨F, a, a, src₁, coord₁, src₂, coord₂, kind, form⟩ : SumPres) v x y := by
    rw [FqLA.flat_symm_apply]
    simp only [Coord, of_apply, Algebra.smul_def, AdjoinRoot.algebraMap_eq, ZMod.natCast_zmod_val]
  rw [hrow, hY, SumPres.formMat]
  split_ifs with hxy
  · exact mul_comm _ _
  · simp

end

end GroupIso.W9Forms
