import GroupIso.Deg2.W5Cl.Coord
import GroupIso.Deg2.W5Cl.WMat
import GroupIso.Deg2.W5Cl.Embed

/-!
# The action of `D` on a summand of the target model, in prime-field coordinates

For a summand `S` of the target model listed by `family:representation-reduction` (`family:odd-target-models`), the group `D` acts on the first copy of `Mat(a × b, L)` by `Y ↦ ρ₁(g) Y ρ₂(g)ᵀ`, where
`ρ₁`, `ρ₂` are given by coordinates (`ReprRedInst.BasicOK`): the `F_p`-matrix `E` of the
coordinate map carries the action of `g` on an argument space (or its dual) to `ρ(g)`.

* `Cmat R n E src g = E · g_src · E⁻¹`: the prime-field matrix of `ρ(g)` in power-basis
  coordinates (`1` for a trivial basic module); `Cmat_spec`.
* `Rhat R S g = RcolM (Cmat …) · RrowM (Cmat …)`: the prime-field matrix of the action on the first
  copy; `Coord_Rhat`: `Coord (Rhat g · u) = ρ₁(g) · Coord u · ρ₂(g)ᵀ`.
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical

noncomputable section

variable (R : ReprRedInst)

/-- A `k × k` matrix viewed as an `n × n` matrix (zero unless `k = n`). -/
def castM {k : ℕ} (n : ℕ) (M : Matrix (Fin k) (Fin k) (ZMod R.p)) :
    Matrix (Fin n) (Fin n) (ZMod R.p) :=
  Matrix.of fun r c => if h : k = n then M (Fin.cast h.symm r) (Fin.cast h.symm c) else 0

/-- The action of `g` on the source of a basic module: the argument space `i`, or its dual. -/
def gsM (src : Option (ℕ × Bool)) (g : R.grp) (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod R.p) :=
  match src with
  | none => 1
  | some (i, δ) => castM R n (((if δ then dualHomR (R.d i) (R.natGL i g) else R.natGL i g :
      GL (Fin (R.d i)) (ZMod R.p))) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p))

/-- The prime-field matrix `E · g_src · E⁻¹` of the action on a basic module. -/
def Cmat (n : ℕ) (E : FMat) (src : Option (ℕ × Bool)) (g : R.grp) :
    Matrix (Fin n) (Fin n) (ZMod R.p) :=
  match src with
  | none => 1
  | some _ => decMat (decFp R.p) n n E * gsM R src g n * (decMat (decFp R.p) n n E)⁻¹

/-- The prime-field matrix of the action of `g` on the first copy of the summand `S`. -/
def Rhat (S : SumPres) (g : R.grp) :
    Matrix (Fin (S.a * S.b * S.field.deg)) (Fin (S.a * S.b * S.field.deg)) (ZMod R.p) :=
  RcolM R.p S (Cmat R (S.a * S.field.deg) S.coord₁ S.src₁ g) *
    RrowM R.p S (Cmat R (S.b * S.field.deg) S.coord₂ S.src₂ g)

/-! ### Coordinates over a presented field -/

section Cvec

variable {P : ℕ} {S : SumPres}

theorem cvec_eq_flat (hV : S.field.Valid) (a : ℕ) (w : Fin (a * S.field.deg) → ZMod P) :
    cvec P S a w = (FqLA.flat hV a).symm (fun k => (((w k).val : ℕ) : ZMod S.field.p)) := by
  funext x
  rw [FqLA.flat_symm_apply]
  simp only [cvec, Algebra.smul_def, AdjoinRoot.algebraMap_eq]

theorem castv_injective [NeZero P] (hp : S.field.p = P) {k : ℕ} :
    Function.Injective (fun (w : Fin k → ZMod P) (j : Fin k) =>
      (((w j).val : ℕ) : ZMod S.field.p)) := by
  intro w w' h
  funext j
  have := congrFun h j
  simp only at this
  rw [← ZMod.natCast_zmod_val (w j), ← ZMod.natCast_zmod_val (w' j)]
  have h1 := congrArg ZMod.val this
  rw [ZMod.val_natCast, ZMod.val_natCast, hp, Nat.mod_eq_of_lt (ZMod.val_lt _),
    Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
  rw [h1]

theorem cvec_injective [NeZero P] (hV : S.field.Valid) (hp : S.field.p = P) (a : ℕ) :
    Function.Injective (cvec P S a) := by
  intro w w' h
  rw [cvec_eq_flat hV, cvec_eq_flat hV] at h
  exact castv_injective hp ((FqLA.flat hV a).symm.injective h)

theorem cvec_add [NeZero P] (hp : S.field.p = P) (a : ℕ) (w w' : Fin (a * S.field.deg) → ZMod P) :
    cvec P S a (w + w') = cvec P S a w + cvec P S a w' := by
  funext x
  simp only [cvec, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [cast_val_add hp, map_add, add_mul]

theorem Coord_injective [NeZero P] (hV : S.field.Valid) (hp : S.field.p = P) :
    Function.Injective (Coord P S) := by
  intro u u' h
  have hc : ∀ y, colS P S u y = colS P S u' y := fun y => cvec_injective hV hp S.a (by
    funext x
    rw [← Coord_apply_col, ← Coord_apply_col, h])
  funext r
  rw [← fpf_divNat_modNat r, ← fpf_divNat_modNat r.divNat]
  have := congrFun (hc r.divNat.modNat) (finProdFinEquiv (r.divNat.divNat, r.modNat))
  simpa only [colS, divNat_fpf, modNat_fpf] using this

end Cvec

section CmatSpec

variable {R}

theorem castM_mulVec {k n : ℕ} (h : k = n) (M : Matrix (Fin k) (Fin k) (ZMod R.p))
    (v : Fin n → ZMod R.p) :
    castM R n M *ᵥ v = fun r => (M *ᵥ fun c => v (Fin.cast h c)) (Fin.cast h.symm r) := by
  subst h
  funext r
  simp [castM, mulVec, dotProduct]

theorem decMat_mulVec_cast {m k n : ℕ} (h : k = n) (E : FMat) (v : Fin n → ZMod R.p) :
    decMat (decFp R.p) m k E *ᵥ (fun c => v (Fin.cast h c)) = decMat (decFp R.p) m n E *ᵥ v := by
  subst h
  rfl

theorem natCard_K {S : SumPres} (hV : S.field.Valid) : Nat.card S.L = S.field.p ^ S.field.deg := by
  rw [Nat.card_congr (FqLA.coord hV).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- **The coordinate matrix of a basic module** (`family:representation-reduction`, `family:odd-target-models`): `Cmat` is the
prime-field matrix of `ρ(g)` in power-basis coordinates. -/
theorem Cmat_spec [hR : Fact R.p.Prime] {S : SumPres} (hV : S.field.Valid) (hp : S.field.p = R.p)
    {a : ℕ} {src : Option (ℕ × Bool)} {E : FMat} {ρ : R.grp →* GL (Fin a) S.L}
    (hB : R.BasicOK S.field a src E ρ) (g : R.grp) (w : Fin (a * S.field.deg) → ZMod R.p) :
    cvec R.p S a (Cmat R (a * S.field.deg) E src g *ᵥ w) =
      ((ρ g : GL _ _) : Matrix _ _ S.L) *ᵥ cvec R.p S a w := by
  rcases src with _ | ⟨i, δ⟩
  · have := hB g
    simp [Cmat, this]
  obtain ⟨-, hbij, hint⟩ := hB
  -- the dimension of the argument space
  have hd : R.d i = a * S.field.deg := by
    have h1 := Nat.card_congr (Equiv.ofBijective _ hbij)
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_fin, natCard_K hV, hp,
      ← pow_mul] at h1
    have := Nat.pow_right_injective hR.out.two_le h1
    rw [this, mul_comm]
  set E'' := decMat (decFp R.p) (a * S.field.deg) (R.d i) E
  set E' := decMat (decFp R.p) (a * S.field.deg) (a * S.field.deg) E
  have hE'' : Function.Injective (fun v => E'' *ᵥ v) := by
    intro v v' h
    apply hbij.1
    simp only [presCoord_eq]
    exact congrArg (cvec R.p S a) h
  have hcast : ∀ v' : Fin (a * S.field.deg) → ZMod R.p, E' *ᵥ v' = E'' *ᵥ fun c => v' (Fin.cast hd c) :=
    fun v' => (decMat_mulVec_cast hd E v').symm
  have hE' : IsUnit E' := by
    rw [← mulVec_injective_iff_isUnit]
    intro v v' h
    rw [hcast, hcast] at h
    have := hE'' h
    funext r
    have := congrFun this (Fin.cast hd.symm r)
    simpa using this
  have hEinv : E' * E'⁻¹ = 1 := mul_nonsing_inv E' ((isUnit_iff_isUnit_det E').1 hE')
  set gδ := (((if δ then dualHomR (R.d i) (R.natGL i g) else R.natGL i g :
      GL (Fin (R.d i)) (ZMod R.p))) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) with hgδ
  set v : Fin (R.d i) → ZMod R.p := fun c => (E'⁻¹ *ᵥ w) (Fin.cast hd c)
  have hv : E'' *ᵥ v = w := by
    rw [← hcast, mulVec_mulVec, hEinv, one_mulVec]
  have hC : Cmat R (a * S.field.deg) E (some (i, δ)) g *ᵥ w = E'' *ᵥ (gδ *ᵥ v) := by
    simp only [Cmat, gsM]
    rw [← mulVec_mulVec, ← mulVec_mulVec, castM_mulVec hd, hcast]
    congr 1
  rw [hC, ← presCoord_eq, hint g v, presCoord_eq, hv]

end CmatSpec

section RhatSpec

variable {R} [Fact R.p.Prime] {S : SumPres}

/-- **The action on the first copy of a summand**: `Coord (Rhat g · u) = ρ₁(g) Coord u ρ₂(g)ᵀ`. -/
theorem Coord_Rhat (hV : S.field.Valid) (hp : S.field.p = R.p)
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    (g : R.grp) (u : Fin (S.a * S.b * S.field.deg) → ZMod R.p) :
    Coord R.p S (Rhat R S g *ᵥ u) =
      ((ρ₁ g : GL _ _) : Matrix _ _ S.L) * Coord R.p S u * ((ρ₂ g : GL _ _) : Matrix _ _ S.L)ᵀ := by
  rw [Rhat, ← mulVec_mulVec, Coord_RcolM R.p S (fun w => Cmat_spec hV hp h₁ g w),
    Coord_RrowM R.p S (fun w => Cmat_spec hV hp h₂ g w), Matrix.mul_assoc]

theorem matrix_ext_mulVec {m : ℕ} {A B : Matrix (Fin m) (Fin m) (ZMod R.p)}
    (h : ∀ u, A *ᵥ u = B *ᵥ u) : A = B := by
  ext r c
  have := congrFun (h (Pi.single c 1)) r
  simpa [mulVec_single] using this

theorem Rhat_mul (hV : S.field.Valid) (hp : S.field.p = R.p)
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    (g h : R.grp) : Rhat R S (g * h) = Rhat R S g * Rhat R S h := by
  refine matrix_ext_mulVec fun u => Coord_injective hV hp ?_
  rw [← mulVec_mulVec, Coord_Rhat hV hp h₁ h₂, Coord_Rhat hV hp h₁ h₂, Coord_Rhat hV hp h₁ h₂,
    map_mul, map_mul, Units.val_mul, Units.val_mul, transpose_mul]
  simp only [Matrix.mul_assoc]

theorem Rhat_one (hV : S.field.Valid) (hp : S.field.p = R.p)
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂) :
    Rhat R S 1 = 1 := by
  refine matrix_ext_mulVec fun u => Coord_injective hV hp ?_
  rw [Coord_Rhat hV hp h₁ h₂, one_mulVec, map_one, map_one]
  simp

end RhatSpec

end

end GroupIso.W5Cl
