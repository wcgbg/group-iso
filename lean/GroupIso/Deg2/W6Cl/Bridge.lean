import GroupIso.Deg2.W6Cl.Core
import GroupIso.Deg2.W5Cl.Coord
import GroupIso.Deg2.W5Cl.Index
import GroupIso.Deg2.W5Cl.Joint
import GroupIso.Classical.W4OddR.NatIrred

/-!
# The scalar-shift equations of one summand, from prime-field coordinates

The step of the count of the scalar-shift tuples (`family:projected-equation-construction`, the count in the docstring
of `W5Cl.odd_shifts`) that relates the prime-field equations solved by the algorithm to equations
over the defining field of a classical factor.

For a summand of the target model whose first basic module is the `i`-th input module or its
dual (`src₁ = some (i, δ)`), with coordinates `P = presCoord E` (`ReprRedInst.BasicOK`), and two
matrices `xL`, `yL` over the summand field `L`, the prime-field **scalar-shift equation** of an
`F_p`-matrix `N` on `V_i` with shift `l ∈ L` is `SemEq`: `P N P⁻¹ xL = (yL + l) P N P⁻¹`
(for `δ = false`), or `xL P Nᵀ P⁻¹ = P Nᵀ P⁻¹ (yL + l)` (for `δ = true`). An element `g` of `D` with
`g xL g⁻¹ = yL + l` in the summand gives a solution `N = g_i` (`W6Cl/ShiftSpec.lean`).

`bridge_summand`: for every classical witness (`ψ_i : K_i^{n_i} ≅ V_i`), there are matrices `A`, `B`
over `K_i` and an injective `κ : L → K_i` such that every solution `N` in the double commutant of
`D` on `V_i` (`DComm`) gives `Z A = (B + κ(l)) Z` for `Z = ψ_i⁻¹ N ψ_i` (`zmat`), a `K_i`-linear map.
The proof identifies the basic module with a twisted natural or dual module of the factor
(`IsBasicRep`, clause (ii) of `ReprRedInst.ModelOK`), so that `kcore` applies; for `δ = true` the
dual of `V_i` over `F_p` is identified with the dual over `K_i` by the trace form
(`exists_traceDual`).
-/

namespace GroupIso.W6Cl

open Matrix GroupIso.Classical GroupIso.W5Cl

noncomputable section

variable {R : ReprRedInst} [hp : Fact R.p.Prime]

/-! ### Definitions -/

/-- The double commutant of `D` on `V_i`: `N` commutes with every matrix commuting with `D`. -/
def DComm (R : ReprRedInst) (i : ℕ) (N : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) : Prop :=
  ∀ C : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p),
    (∀ g : R.grp, C * ((R.natGL i g : GL _ _) : Matrix _ _ (ZMod R.p)) =
      ((R.natGL i g : GL _ _) : Matrix _ _ (ZMod R.p)) * C) → N * C = C * N

/-- **The prime-field scalar-shift equation of a summand** with coordinates `P = presCoord E` of its
first basic module (the `i`-th input module, or its dual when `δ`), first copies `xL`, `yL` and
shift `l`: `P N P⁻¹ xL = (yL + l) P N P⁻¹`, resp. `xL P Nᵀ P⁻¹ = P Nᵀ P⁻¹ (yL + l)`. -/
def SemEq (R : ReprRedInst) (F : FieldPres) (a : ℕ) (E : FMat) (i : ℕ) (δ : Bool)
    (xL yL : Matrix (Fin a) (Fin a) F.K) (N : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))
    (l : F.K) : Prop :=
  if δ then ∀ v w : Fin (R.d i) → ZMod R.p, presCoord F a E w = (yL + l • 1) *ᵥ presCoord F a E v →
      presCoord F a E (Nᵀ *ᵥ w) = xL *ᵥ presCoord F a E (Nᵀ *ᵥ v)
  else ∀ v w : Fin (R.d i) → ZMod R.p, presCoord F a E w = xL *ᵥ presCoord F a E v →
      presCoord F a E (N *ᵥ w) = (yL + l • 1) *ᵥ presCoord F a E (N *ᵥ v)

/-- The map `ψ⁻¹ N ψ` of `K^n`, as a matrix (meaningful when it is `K`-linear). -/
def zmat {K : Type} [Field K] {n d : ℕ} (ψ : (Fin n → K) ≃+ (Fin d → ZMod R.p))
    (N : Matrix (Fin d) (Fin d) (ZMod R.p)) : Matrix (Fin n) (Fin n) K :=
  addMatK (ψ.symm.toAddMonoidHom.comp ((Matrix.mulVecLin N).toAddMonoidHom.comp ψ.toAddMonoidHom))

/-! ### Coordinates of a summand -/

/-- `presCoord` as an additive map. -/
def presHom (F : FieldPres) (hF : F.p = R.p) (a d : ℕ) (E : FMat) :
    (Fin d → ZMod R.p) →+ (Fin a → F.K) where
  toFun := presCoord F a E
  map_zero' := by
    funext x
    simp [presCoord]
  map_add' v w := by
    funext x
    simp only [presCoord, Matrix.mulVec_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [cast_val_add hF, map_add, add_mul]

/-! ### Elementary facts -/

theorem exists_ne_one_of_irred {K : Type} [Field K] {n : ℕ} {ι : Type*}
    {M : ι → Matrix (Fin n) (Fin n) K} (hM : GroupIso.Classical.P6Ext.IrredFam M) (hn : 2 ≤ n) :
    ∃ i, M i ≠ 1 := by
  by_contra! h
  set U : Submodule K (Fin n → K) := Submodule.span K {Pi.single ⟨0, by omega⟩ 1}
  rcases hM U (fun i v hv => by rw [h i, one_mulVec]; exact hv) with hU | hU
  · have : (Pi.single ⟨0, by omega⟩ 1 : Fin n → K) ∈ U := Submodule.subset_span rfl
    rw [hU, Submodule.mem_bot] at this
    exact one_ne_zero (congrFun this ⟨0, by omega⟩ |>.symm.trans (by simp)).symm
  · have h1 : Module.finrank K U ≤ 1 := finrank_span_le_card _ |>.trans (by simp)
    rw [hU, finrank_top, Module.finrank_fin_fun] at h1
    omega

/-- A matrix in the double commutant commutes with every additive map commuting with `D`. -/
theorem dcomm_comm {i : ℕ} {N : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)} (hN : DComm R i N)
    (f : (Fin (R.d i) → ZMod R.p) →+ (Fin (R.d i) → ZMod R.p))
    (hf : ∀ (g : R.grp) v, f (((R.natGL i g : GL _ _) : Matrix _ _ (ZMod R.p)) *ᵥ v) =
      ((R.natGL i g : GL _ _) : Matrix _ _ (ZMod R.p)) *ᵥ f v) (v) : N *ᵥ f v = f (N *ᵥ v) := by
  have h := hN (addMat f) fun g => GroupIso.W5Cl.matrix_eq_of_mulVec fun v => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, addMat_mulVec, addMat_mulVec, hf]
  have := congrArg (· *ᵥ v) h
  simp only [← mulVec_mulVec, addMat_mulVec] at this
  exact this

theorem zmat_mulVec {K : Type} [Field K] {n d : ℕ} (ψ : (Fin n → K) ≃+ (Fin d → ZMod R.p))
    {N : Matrix (Fin d) (Fin d) (ZMod R.p)}
    (hN : ∀ (κ : K) v, ψ.symm (N *ᵥ ψ (κ • v)) = κ • ψ.symm (N *ᵥ ψ v)) (v : Fin n → K) :
    zmat ψ N *ᵥ v = ψ.symm (N *ᵥ ψ v) :=
  addMatK_mulVec hN v

/-- The element `Pi.mulSingle i x` of `∏_i Cl(n_i, K_i)`. -/
abbrev single1 {t : ℕ} {Fs : Fin t → ClFactor R.p} (i : Fin t) (x : (Fs i).form.derived) :
    ClProd Fs := Pi.mulSingle i x

omit hp in
theorem nat_single1_same {t : ℕ} {Fs : Fin t → ClFactor R.p} (i : Fin t)
    (x : (Fs i).form.derived) : ClProd.nat Fs i (single1 (R := R) i x) = x := by
  simp [ClProd.nat, single1]

omit hp in
theorem nat_single1_ne {t : ℕ} {Fs : Fin t → ClFactor R.p} {i j : Fin t} (h : j ≠ i)
    (x : (Fs i).form.derived) : ClProd.nat Fs j (single1 (R := R) i x) = 1 := by
  simp [ClProd.nat, single1, Pi.mulSingle_eq_of_ne h]

omit hp in
theorem factor_two_le {t : ℕ} {Fs : Fin t → ClFactor R.p} (hstab : ClProd.Stable Fs) (i : Fin t) :
    2 ≤ (Fs i).n := by
  have := (hstab i).2.1; omega

omit hp in
theorem factor_irr {t : ℕ} {Fs : Fin t → ClFactor R.p} (hstab : ClProd.Stable Fs) (i : Fin t) :
    GroupIso.Classical.P6Ext.IrredFam fun x : (Fs i).form.derived =>
      ((x : GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) :=
  (W4OddR.clForm_irr_cent (Fs i).form (hstab i).1 (factor_two_le hstab i) (le_refl 4 |>.trans
    (by norm_num : 4 ≤ 32)) (hstab i).2.2).1

/-- If `D` acts trivially on a basic module given by coordinates of `V_i`, it acts trivially on
`V_i`. -/
theorem natGL_one_of_rho {F : FieldPres} {a : ℕ} {E : FMat} {δ : Bool} {i : ℕ}
    {ρ : R.grp →* GL (Fin a) F.K} (hP : Function.Bijective (presCoord F a E :
      (Fin (R.d i) → ZMod R.p) → Fin a → F.K))
    (hint : ∀ (g : R.grp) v, presCoord F a E (((if δ then dualHomR (R.d i) (R.natGL i g) else
      R.natGL i g : GL (Fin (R.d i)) (ZMod R.p)) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))
        *ᵥ v) = ((ρ g : GL (Fin a) F.K) : Matrix _ _ F.K) *ᵥ presCoord F a E v)
    {g : R.grp} (hg : ρ g = 1) : R.natGL i g = 1 := by
  have h1 : ∀ v, ((if δ then dualHomR (R.d i) (R.natGL i g) else R.natGL i g :
      GL (Fin (R.d i)) (ZMod R.p)) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *ᵥ v = v :=
    fun v => hP.1 (by rw [hint, hg, Units.val_one, one_mulVec])
  have h2 : ((if δ then dualHomR (R.d i) (R.natGL i g) else R.natGL i g :
      GL (Fin (R.d i)) (ZMod R.p))) = 1 :=
    Units.ext (GroupIso.W5Cl.matrix_eq_of_mulVec fun v => by rw [h1, Units.val_one, one_mulVec])
  rcases δ with _ | _
  · exact h2
  · simp only [ite_true] at h2
    have h3 := congrArg (fun M : GL (Fin (R.d i)) (ZMod R.p) =>
      (M : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))ᵀ) h2
    simp only [dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, transpose_transpose, Units.val_one,
      transpose_one] at h3
    exact inv_eq_one.1 (Units.ext h3)

/-! ### The bridge -/

section Bridge

variable {Fs : Fin R.t → ClFactor R.p} {Φ : ClProd Fs →* R.grp}
  (hstab : ClProd.Stable Fs) (hsurj : Function.Surjective Φ)
  (ψ : ∀ i : Fin R.t, (Fin (Fs i).n → (Fs i).K) ≃+ (Fin (R.d i) → ZMod R.p))
  (hψ : ∀ g i v, ((((Φ g : R.Amb) i : GL _ _)) : Matrix _ _ (ZMod R.p)) *ᵥ ψ i v =
    ψ i (((ClProd.nat Fs i g : GL _ _) : Matrix _ _ (Fs i).K) *ᵥ v))
include hψ

/-- The action of `Φ g` on `V_i` is that of `g_i` on `K_i^{n_i}`, through `ψ_i`. -/
theorem natGL_psi (i : Fin R.t) (g : ClProd Fs) (v : Fin (Fs i).n → (Fs i).K) :
    ((R.natGL i (Φ g) : GL _ _) : Matrix _ _ (ZMod R.p)) *ᵥ ψ i v =
      ψ i (((ClProd.nat Fs i g : GL _ _) : Matrix _ _ (Fs i).K) *ᵥ v) := by
  rw [natGL_of_lt i.2]
  exact hψ g i v

include hsurj in
/-- An additive map of `K_i^{n_i}` commuting with the derived group, carried to `V_i`, commutes
with `D`. -/
theorem comm_of_comm (i : Fin R.t) (f : (Fin (Fs i).n → (Fs i).K) →+ (Fin (Fs i).n → (Fs i).K))
    (hf : ∀ (x : (Fs i).form.derived) v,
      f (((x : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K) *ᵥ v) =
        ((x : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K) *ᵥ f v) (h : R.grp) (v : Fin (R.d i) → ZMod R.p) :
    (ψ i).toAddMonoidHom.comp (f.comp (ψ i).symm.toAddMonoidHom)
        (((R.natGL i h : GL _ _) : Matrix _ _ (ZMod R.p)) *ᵥ v) =
      ((R.natGL i h : GL _ _) : Matrix _ _ (ZMod R.p)) *ᵥ
        (ψ i).toAddMonoidHom.comp (f.comp (ψ i).symm.toAddMonoidHom) v := by
  obtain ⟨g, rfl⟩ := hsurj h
  obtain ⟨w, rfl⟩ := (ψ i).surjective v
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, natGL_psi ψ hψ,
    AddEquiv.symm_apply_apply]
  rw [show ClProd.nat Fs i g = ((g i : (Fs i).form.derived) : GL _ _) from rfl, hf]

include hsurj in
/-- A matrix of the double commutant is `K_i`-linear on `K_i^{n_i}`. -/
theorem dcomm_klin (i : Fin R.t) {N : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)}
    (hN : DComm R i N) (κ : (Fs i).K) (v : Fin (Fs i).n → (Fs i).K) :
    (ψ i).symm (N *ᵥ ψ i (κ • v)) = κ • (ψ i).symm (N *ᵥ ψ i v) := by
  set f : (Fin (Fs i).n → (Fs i).K) →+ (Fin (Fs i).n → (Fs i).K) :=
    { toFun := fun v => κ • v, map_zero' := smul_zero κ, map_add' := smul_add κ }
  have h := dcomm_comm hN _ (comm_of_comm hsurj ψ hψ i f fun x v => by
    simp [f, mulVec_smul]) (ψ i v)
  simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
    f, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h
  rw [h, AddEquiv.symm_apply_apply]

include hstab hsurj in
/-- **The scalar-shift equation of one summand over the defining field** (`family:projected-equation-construction`; `family:odd-target-models`): for a summand whose first basic module has
coordinates `P = presCoord E` of `V_i` or its dual, a natural, dual or twisted module of the
factor `i` up to restriction of scalars (`IsBasicRep`), there are matrices `A`, `B` over `K_i` and
an injective `κ : L → K_i` such that every solution `N` of the prime-field scalar-shift equation
with shift `l` in the double commutant of `D` on `V_i` gives `Z A = (B + κ(l)) Z` for
`Z = ψ_i⁻¹ N ψ_i`. -/
theorem bridge_summand (i : Fin R.t) {F : FieldPres} [Fact F.p.Prime]
    [Fact (Irreducible F.toPoly)] (hF : F.p = R.p) {a : ℕ} {E : FMat} {δ : Bool}
    {ρ : R.grp →* GL (Fin a) F.K} (hB : R.BasicOK F a (some ((i : ℕ), δ)) E ρ)
    (hbr : IsBasicRep Fs (ρ.comp Φ)) (xL yL : Matrix (Fin a) (Fin a) F.K) :
    ∃ (A B : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) (κ : F.K → (Fs i).K),
      Function.Injective κ ∧ ∀ (N : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) (l : F.K),
        DComm R i N → SemEq R F a E i δ xL yL N l →
          zmat (ψ i) N * A = (B + κ l • 1) * zmat (ψ i) N := by
  obtain ⟨-, hPbij, hPint⟩ := hB
  have hn := factor_two_le hstab i
  have hIrr := factor_irr hstab i
  rcases hbr with htriv | ⟨i', e, r, dual, hbr⟩
  · exfalso
    obtain ⟨x, hx⟩ := exists_ne_one_of_irred hIrr hn
    have h1 := natGL_one_of_rho hPbij hPint (htriv (single1 (R := R) i x))
    apply hx
    refine GroupIso.W5Cl.matrix_eq_of_mulVec fun v => (ψ i).injective ?_
    have := natGL_psi ψ hψ i (single1 (R := R) i x) v
    rw [h1, nat_single1_same] at this
    rw [← this, Units.val_one, one_mulVec, one_mulVec]
  let : Module F.K (Fin (Fs i').n → (Fs i').K) := Module.compHom _ e
  obtain ⟨b, hb⟩ := hbr
  obtain rfl : i = i' := by
    by_contra hne
    have hn' := factor_two_le hstab i'
    obtain ⟨hIrr', -⟩ := W4OddR.clForm_twistDual_irr_cent (p := R.p) (Fs i').form (hstab i').1 hn'
      (le_refl 4 |>.trans (by norm_num : 4 ≤ 32)) (hstab i').2.2 r dual
    obtain ⟨x, hx⟩ := exists_ne_one_of_irred hIrr' hn'
    set g := single1 (R := R) i' x
    have hgi : ClProd.nat Fs i g = 1 := nat_single1_ne hne x
    have hgi' : ClProd.nat Fs i' g = x := nat_single1_same i' x
    have h1 : R.natGL i (Φ g) = 1 := by
      refine Units.ext (GroupIso.W5Cl.matrix_eq_of_mulVec fun v => ?_)
      obtain ⟨w, rfl⟩ := (ψ i).surjective v
      simp only [natGL_psi ψ hψ i g w, hgi, Units.val_one, one_mulVec]
    have h2 : ρ (Φ g) = 1 := by
      refine Units.ext (GroupIso.W5Cl.matrix_eq_of_mulVec fun c => ?_)
      obtain ⟨v, rfl⟩ := hPbij.2 c
      rw [← hPint, h1]
      rcases δ with _ | _ <;> simp [dualHomR]
    apply hx
    refine GroupIso.W5Cl.matrix_eq_of_mulVec fun w => ?_
    have := hb g (b.equivFun w)
    simp only [MonoidHom.comp_apply, h2, Units.val_one, one_mulVec, hgi'] at this
    rw [one_mulVec]
    have hw : ∑ k, b.equivFun w k • b k = w := b.sum_equivFun w
    rw [hw] at this
    exact this.symm
  -- the basis map `B : L^a → K^n`
  set Bq : (Fin a → F.K) ≃+ (Fin (Fs i).n → (Fs i).K) := b.equivFun.symm.toAddEquiv with hBqdef
  have hBq : ∀ c, Bq c = ∑ k, c k • b k := fun c => b.equivFun_symm_apply c
  have hBsmul : ∀ (l : F.K) c, Bq (l • c) = e l • Bq c := fun l c => b.equivFun.symm.map_smul l c
  have hBsymm : ∀ (l : F.K) v, Bq.symm (e l • v) = l • Bq.symm v := by
    intro l v
    apply Bq.injective
    rw [hBsmul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  have hBint : ∀ (g : ClProd Fs) c, Bq (((ρ (Φ g) : GL _ _) : Matrix _ _ F.K) *ᵥ c) =
      ((twistDualHom R.p (Fs i).n r dual (ClProd.nat Fs i g) : GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ
        Bq c := by
    intro g c
    rw [hBq, hBq]
    exact hb g c
  -- the coordinates `P`
  set Pe : (Fin (R.d i) → ZMod R.p) ≃+ (Fin a → F.K) :=
    AddEquiv.ofBijective (presHom F hF a (R.d i) E) hPbij with hPedef
  have hPe : ∀ v, Pe v = presCoord F a E v := fun v => rfl
  -- the maps `X = B xL B⁻¹` and `Y = B yL B⁻¹`
  set X : (Fin (Fs i).n → (Fs i).K) →+ (Fin (Fs i).n → (Fs i).K) :=
    Bq.toAddMonoidHom.comp ((Matrix.mulVecLin xL).toAddMonoidHom.comp Bq.symm.toAddMonoidHom)
  set Y : (Fin (Fs i).n → (Fs i).K) →+ (Fin (Fs i).n → (Fs i).K) :=
    Bq.toAddMonoidHom.comp ((Matrix.mulVecLin yL).toAddMonoidHom.comp Bq.symm.toAddMonoidHom)
  have hXv : ∀ v, X v = Bq (xL *ᵥ Bq.symm v) := fun v => rfl
  have hYv : ∀ v, Y v = Bq (yL *ᵥ Bq.symm v) := fun v => rfl
  have hX : ∀ c v, X (e c • v) = e c • X v := by
    intro c v; rw [hXv, hXv, hBsymm, mulVec_smul, hBsmul]
  have hY : ∀ c v, Y (e c • v) = e c • Y v := by
    intro c v; rw [hYv, hYv, hBsymm, mulVec_smul, hBsmul]
  have hYadd : ∀ (l : F.K) c, Bq ((yL + l • 1) *ᵥ c) = Y (Bq c) + e l • Bq c := by
    intro l c
    rw [hYv, AddEquiv.symm_apply_apply, add_mulVec, smul_mulVec, one_mulVec, map_add, hBsmul]
  have hlin := fun {N : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)} (hD : DComm R i N) =>
    dcomm_klin hsurj ψ hψ i hD
  rcases δ with _ | _
  · -- `δ = false`: the module is `V_i`
    set Q : (Fin (Fs i).n → (Fs i).K) ≃+ (Fin (Fs i).n → (Fs i).K) := (ψ i).trans (Pe.trans Bq)
    have hQv : ∀ v, Q v = Bq (Pe (ψ i v)) := fun v => rfl
    have hQs : ∀ u, Q.symm u = (ψ i).symm (Pe.symm (Bq.symm u)) := fun u => rfl
    have hQ : ∀ (x : (Fs i).form.derived) v,
        Q (((x : GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ v) =
          ((twistDualHom R.p (Fs i).n r dual (x : GL (Fin (Fs i).n) (Fs i).K) : GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ Q v := by
      intro x v
      have h1 := natGL_psi ψ hψ i (single1 (R := R) i x) v
      rw [nat_single1_same] at h1
      have h2 := hPint (Φ (single1 (R := R) i x)) (ψ i v)
      simp only [Bool.false_eq_true, ite_false] at h2
      rw [hQv, hQv, ← h1, hPe, h2, hBint, nat_single1_same, hPe]
    obtain ⟨A, B', κ, hκ, H⟩ := kcore R.p e
      (fun x : (Fs i).form.derived => ((x : GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K))
      (fun x => ((twistDualHom R.p (Fs i).n r dual (x : GL (Fin (Fs i).n) (Fs i).K) : GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K))
      hIrr Q hQ X Y hX hY
    refine ⟨A, B', κ, hκ, fun N l hD hS => ?_⟩
    set Z := zmat (ψ i) N
    have hZv : ∀ v, Z *ᵥ v = (ψ i).symm (N *ᵥ ψ i v) := zmat_mulVec (ψ i) (hlin hD)
    have hZ : ∀ R' : (Fin (Fs i).n → (Fs i).K) →+ (Fin (Fs i).n → (Fs i).K),
        (∀ x : (Fs i).form.derived, ∀ v,
          R' (((x : GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ v) =
            ((x : GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ R' v) →
        ∀ v, R' (Z *ᵥ v) = Z *ᵥ R' v := by
      intro R' hR' v
      have := dcomm_comm hD _ (comm_of_comm hsurj ψ hψ i R' hR') (ψ i v)
      simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        AddEquiv.symm_apply_apply] at this
      rw [hZv, hZv, this, AddEquiv.symm_apply_apply]
    have hQZ : ∀ u, Q (Z *ᵥ Q.symm u) = Bq (Pe (N *ᵥ Pe.symm (Bq.symm u))) := by
      intro u
      rw [hQs, hZv, AddEquiv.apply_symm_apply, hQv, AddEquiv.apply_symm_apply]
    refine (H Z hZ l).1 fun u => ?_
    rw [hQZ, hQZ, hXv, AddEquiv.symm_apply_apply]
    simp only [SemEq, Bool.false_eq_true, ite_false] at hS
    have := hS (Pe.symm (Bq.symm u)) (Pe.symm (xL *ᵥ Bq.symm u)) (by
      rw [← hPe, ← hPe, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
    rw [hPe, this, hYadd, hPe]
  · -- `δ = true`: the module is the dual of `V_i`, identified by the trace form
    obtain ⟨Γ, hΓ⟩ := exists_traceDual (ψ i)
    set Q : (Fin (Fs i).n → (Fs i).K) ≃+ (Fin (Fs i).n → (Fs i).K) := Γ.trans (Pe.trans Bq)
    have hQv : ∀ v, Q v = Bq (Pe (Γ v)) := fun v => rfl
    have hQs : ∀ u, Q.symm u = Γ.symm (Pe.symm (Bq.symm u)) := fun u => rfl
    -- `Γ` intertwines the dual actions
    have hΓd : ∀ (g : ClProd Fs) v, Γ ((((ClProd.nat Fs i g : GL _ _)⁻¹ : GL _ _) :
        Matrix _ _ (Fs i).K)ᵀ *ᵥ v) = ((dualHomR (R.d i) (R.natGL i (Φ g)) : GL _ _) :
          Matrix _ _ (ZMod R.p)) *ᵥ Γ v := by
      intro g v
      have h1 := hΓ _ _ (natGL_psi ψ hψ i g)
      set M := R.natGL i (Φ g)
      set x := ClProd.nat Fs i g
      show Γ (((x⁻¹ : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K)ᵀ *ᵥ v) =
        ((M⁻¹ : GL (Fin (R.d i)) (ZMod R.p)) : Matrix _ _ (ZMod R.p))ᵀ *ᵥ Γ v
      calc Γ (((x⁻¹ : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K)ᵀ *ᵥ v)
          = (((M⁻¹ : GL (Fin (R.d i)) (ZMod R.p)) : Matrix _ _ (ZMod R.p))ᵀ *
              (M : Matrix _ _ (ZMod R.p))ᵀ) *ᵥ
            Γ (((x⁻¹ : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K)ᵀ *ᵥ v) := by
            rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one,
              one_mulVec]
        _ = ((M⁻¹ : GL (Fin (R.d i)) (ZMod R.p)) : Matrix _ _ (ZMod R.p))ᵀ *ᵥ
            Γ ((x : Matrix _ _ (Fs i).K)ᵀ *ᵥ
              (((x⁻¹ : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K)ᵀ *ᵥ v)) := by
            rw [← mulVec_mulVec, h1]
        _ = ((M⁻¹ : GL (Fin (R.d i)) (ZMod R.p)) : Matrix _ _ (ZMod R.p))ᵀ *ᵥ Γ v := by
            rw [mulVec_mulVec, ← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
              transpose_one, one_mulVec]
    have hQ : ∀ (x : (Fs i).form.derived) v,
        Q ((((x : GL (Fin (Fs i).n) (Fs i).K)⁻¹ : GL (Fin (Fs i).n) (Fs i).K) :
            Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)ᵀ *ᵥ v) =
          ((twistDualHom R.p (Fs i).n r dual (x : GL (Fin (Fs i).n) (Fs i).K) :
            GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ
            Q v := by
      intro x v
      have h1 := hΓd (single1 (R := R) i x) v
      rw [nat_single1_same] at h1
      have h2 := hPint (Φ (single1 (R := R) i x)) (Γ v)
      simp only [ite_true] at h2
      rw [hQv, hQv, h1, hPe, h2, hBint, nat_single1_same, hPe]
    obtain ⟨A, B', κ, hκ, H⟩ := kcore R.p e
      (fun x : (Fs i).form.derived => ((((x : GL (Fin (Fs i).n) (Fs i).K)⁻¹ :
        GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K))ᵀ)
      (fun x => ((twistDualHom R.p (Fs i).n r dual (x : GL (Fin (Fs i).n) (Fs i).K) :
        GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K))
      (W4OddR.irredFam_dual (Fs i).form.derived hIrr) Q hQ X Y hX hY
    refine ⟨Aᵀ, B'ᵀ, κ, hκ, fun N l hD hS => ?_⟩
    set Z0 := zmat (ψ i) N
    have hZv : ∀ v, Z0 *ᵥ v = (ψ i).symm (N *ᵥ ψ i v) := zmat_mulVec (ψ i) (hlin hD)
    have hΓZ : ∀ w, Nᵀ *ᵥ Γ w = Γ (Z0ᵀ *ᵥ w) :=
      hΓ Z0 N fun v => by rw [hZv, AddEquiv.apply_symm_apply]
    have hZ : ∀ R' : (Fin (Fs i).n → (Fs i).K) →+ (Fin (Fs i).n → (Fs i).K),
        (∀ x : (Fs i).form.derived, ∀ v,
          R' ((((x : GL (Fin (Fs i).n) (Fs i).K)⁻¹ : GL (Fin (Fs i).n) (Fs i).K) :
            Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)ᵀ *ᵥ v) =
          (((x : GL (Fin (Fs i).n) (Fs i).K)⁻¹ : GL (Fin (Fs i).n) (Fs i).K) :
            Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)ᵀ *ᵥ R' v) →
        ∀ v, R' (Z0ᵀ *ᵥ v) = Z0ᵀ *ᵥ R' v := by
      intro R' hR' v
      set f : (Fin (R.d i) → ZMod R.p) →+ (Fin (R.d i) → ZMod R.p) :=
        Γ.toAddMonoidHom.comp (R'.comp Γ.symm.toAddMonoidHom) with hfdef
      have hfv : ∀ w, f (Γ w) = Γ (R' w) := fun w => by
        simp [f, AddEquiv.symm_apply_apply]
      have hfD : ∀ h : R.grp, addMat f * ((dualHomR (R.d i) (R.natGL i h) : GL _ _) :
          Matrix _ _ (ZMod R.p)) = ((dualHomR (R.d i) (R.natGL i h) : GL _ _) :
            Matrix _ _ (ZMod R.p)) * addMat f := by
        intro h
        obtain ⟨g, rfl⟩ := hsurj h
        refine GroupIso.W5Cl.matrix_eq_of_mulVec fun w => ?_
        obtain ⟨u, rfl⟩ := Γ.surjective w
        rw [← mulVec_mulVec, ← mulVec_mulVec, ← hΓd, addMat_mulVec, addMat_mulVec, hfv, hfv,
          ← hΓd]
        congr 1
        exact hR' (g i) u
      have hC : ∀ h : R.grp, (addMat f)ᵀ * ((R.natGL i h : GL _ _) : Matrix _ _ (ZMod R.p)) =
          ((R.natGL i h : GL _ _) : Matrix _ _ (ZMod R.p)) * (addMat f)ᵀ := by
        intro h
        have e1 := congrArg Matrix.transpose (hfD h)
        simp only [dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, transpose_mul,
          transpose_transpose] at e1
        set Mi := ((R.natGL i h : GL _ _)⁻¹ : GL (Fin (R.d i)) (ZMod R.p))
        calc (addMat f)ᵀ * ((R.natGL i h : GL _ _) : Matrix _ _ (ZMod R.p))
            = ((R.natGL i h : GL _ _) : Matrix _ _ (ZMod R.p)) * ((Mi : Matrix _ _ (ZMod R.p)) *
                (addMat f)ᵀ) * ((R.natGL i h : GL _ _) : Matrix _ _ (ZMod R.p)) := by
              rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
                Matrix.one_mul]
          _ = ((R.natGL i h : GL _ _) : Matrix _ _ (ZMod R.p)) * (addMat f)ᵀ := by
              rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
                Units.val_one, Matrix.mul_one]
      have hNC := congrArg Matrix.transpose (hD _ hC)
      simp only [transpose_mul, transpose_transpose] at hNC
      have e2 := congrArg (· *ᵥ Γ v) hNC
      simp only [← mulVec_mulVec, addMat_mulVec] at e2
      rw [hΓZ, hfv, hfv, hΓZ] at e2
      exact Γ.injective e2
    have hQZ : ∀ u, Q (Z0ᵀ *ᵥ Q.symm u) = Bq (Pe (Nᵀ *ᵥ Pe.symm (Bq.symm u))) := by
      intro u
      rw [hQs, hQv, ← hΓZ, AddEquiv.apply_symm_apply]
    have key := (H Z0ᵀ hZ l).2 fun u => by
      rw [hQZ, hQZ, hXv, AddEquiv.symm_apply_apply]
      simp only [SemEq, ite_true] at hS
      have hy : Bq.symm (Y u + e l • u) = (yL + l • 1) *ᵥ Bq.symm u := by
        rw [map_add, hBsymm, hYv, AddEquiv.symm_apply_apply, add_mulVec, smul_mulVec, one_mulVec]
      have := hS (Pe.symm (Bq.symm u)) (Pe.symm ((yL + l • 1) *ᵥ Bq.symm u)) (by
        rw [← hPe, ← hPe, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply])
      rw [hy]
      exact congrArg Bq this.symm
    have := congrArg Matrix.transpose key
    simpa [transpose_mul, transpose_add, transpose_smul] using this

end Bridge

end

end GroupIso.W6Cl
