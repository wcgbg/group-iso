import GroupIso.Deg2.W10Shifts.ShSq
import GroupIso.Deg2.W10Shifts.ShSpecA
import GroupIso.Deg2.W6Cl.ShiftFacts

/-!
# The scalar-shift tuples in characteristic two: the basic modules of a target model

For a summand of the target model whose first basic module is the `i`-th input module or its dual
(`ReprRedInst.BasicOK`) and a classical witness (`ReprRedInst.ClassicalWitness`, with the basic
modules of `ReprRedInst.ModelOK`):

* `basic_some`: the module is irreducible over the summand field, has no nonzero fixed vector, and,
  when it has the full dimension `n_i`, its commutant is the summand field;
* `omega_fixed`: the invariant tensor `ω = J⁻¹` of a square summand of kind `T/Kω` or `I_0` is
  fixed (`family:binary-target-models`).
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA GroupIso.W6Cl

noncomputable section

section Basic

variable {R : ReprRedInst} [hR : Fact R.p.Prime] {Fs : Fin R.t → ClFactor R.p}
  {Φ : ClProd Fs →* R.grp} (hW : R.ClassicalWitness Fs Φ)
include hW

/-- **A basic module of an input module**: irreducible, without fixed vectors, and with the field as
commutant in full dimension. -/
theorem basic_some {F : FieldPres} [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (hF : F.Valid)
    {a i : ℕ}
    {δ : Bool} {E : FMat} {ρ : R.grp →* GL (Fin a) F.K} (hB : R.BasicOK F a (some (i, δ)) E ρ)
    (hbr : IsBasicRep Fs (ρ.comp Φ)) :
    IrrL ρ ∧ NoFix ρ ∧ ∀ hi : i < R.t, a = (Fs ⟨i, hi⟩).n → CentL ρ := by
  obtain ⟨hstab, -, hsurj, ψ, hψ⟩ := hW
  obtain ⟨hi, hPbij, hPint⟩ := hB
  set i₀ : Fin R.t := ⟨i, hi⟩
  have hn := factor_two_le (R := R) hstab i₀
  have hIrr := factor_irr (R := R) hstab i₀
  rcases hbr with htriv | ⟨i', e, r, dual, hbr⟩
  · exfalso
    obtain ⟨x, hx⟩ := exists_ne_one_of_irred hIrr hn
    have h1 := natGL_one_of_rho (R := R) hPbij hPint (htriv (Pi.mulSingle i₀ x))
    apply hx
    refine GroupIso.W5Cl.matrix_eq_of_mulVec fun v => (ψ i₀).injective ?_
    have := natGL_psi ψ hψ i₀ (Pi.mulSingle i₀ x) v
    rw [h1, nat_mulSingle] at this
    rw [← this, Units.val_one, one_mulVec, one_mulVec]
  have hbr' := hbr
  let _ : Module F.K (Fin (Fs i').n → (Fs i').K) := Module.compHom _ e
  obtain ⟨b, hb⟩ := hbr
  obtain rfl : i₀ = i' := by
    by_contra hne
    have hn' := factor_two_le (R := R) hstab i'
    obtain ⟨hIrr', -⟩ := W4OddR.clForm_twistDual_irr_cent (p := R.p) (Fs i').form (hstab i').1 hn'
      (le_refl 4 |>.trans (by norm_num : 4 ≤ 32)) (hstab i').2.2 r dual
    obtain ⟨x, hx⟩ := exists_ne_one_of_irred hIrr' hn'
    set g : ClProd Fs := Pi.mulSingle i' x
    have hgi : ClProd.nat Fs i₀ g = 1 := nat_single1_ne (R := R) hne x
    have hgi' : ClProd.nat Fs i' g = x := nat_mulSingle i' x
    have h1 : R.natGL i (Φ g) = 1 := by
      refine Units.ext (GroupIso.W5Cl.matrix_eq_of_mulVec fun v => ?_)
      obtain ⟨w, rfl⟩ := (ψ i₀).surjective v
      have := natGL_psi ψ hψ i₀ g w
      rw [hgi] at this
      simp only [Units.val_one, one_mulVec] at this ⊢
      exact this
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
  refine ⟨fun U hU => ?_, fun w hw => ?_, fun hi' ha => ?_⟩
  · exact basic_irr hstab (ρ.comp Φ) i₀ e r dual hbr' U fun x v hv => hU (Φ x) v hv
  · exact basic_noFix hstab (ρ.comp Φ) i₀ e r dual hbr' fun x => hw (Φ x)
  · have : Finite F.K := Finite.of_equiv _ (FqLA.coord hF).toEquiv.symm
    let _ : Fintype F.K := Fintype.ofFinite _
    have hc := basic_cent hstab (ρ.comp Φ) i₀ e r dual hbr' ha
    intro C hC
    exact hc C fun x => hC (Φ x)

end Basic

/-! ### The invariant tensor of a square summand -/

section Omega

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

/-- In a square summand (kinds `2`–`5`) the two basic modules agree. -/
theorem sq_rho_eq (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    {ρ₁ : R.grp →* GL (Fin S.a) S.L} {ρ₂ : R.grp →* GL (Fin S.b) S.L}
    (h₁ : R.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁) (h₂ : R.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂)
    (hK : S.KindOK ρ₁ ρ₂) (hk : 2 ≤ S.kind) (g : R.grp) (Y : S.Mat) :
    (ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L) * Y * (ρ₂ g : Matrix (Fin S.b) (Fin S.b) S.L)ᵀ =
      ((ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L) * sqC (hK.2.2.1 hk).1 Y *
        (ρ₁ g : Matrix (Fin S.a) (Fin S.a) S.L)ᵀ).submatrix id (Fin.cast (hK.2.2.1 hk).1.symm) := by
  obtain ⟨hab, hsrc, hco⟩ := hK.2.2.1 hk
  rcases S with ⟨F, a, b, src₁, coord₁, src₂, coord₂, kind, form⟩
  simp only at hab hsrc hco h₁ h₂ ρ₁ ρ₂ Y ⊢
  subst hab hsrc hco
  have := W6Cl.basicOK_unique' h₁ h₂
  subst this
  ext x y
  simp [sqC]

end Omega

end

end GroupIso.W10Shifts
