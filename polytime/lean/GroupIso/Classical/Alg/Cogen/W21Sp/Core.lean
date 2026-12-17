import GroupIso.Classical.Alg.Cogen.W21Sp.FqTarget
import GroupIso.Classical.Alg.Cogen.W21Sp.SymTarget
import GroupIso.Classical.Alg.Cogen.W21Sp.AnnEquiv

/-!
# The square of the natural module of a symplectic factor: maps from the dual of `A_ρ`

A helper for `W19CogenTy.envCover0_symplectic` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:combined-characteristic-two-action`, `family:representation-reduction`),
namespace `GroupIso.W21CogenSp`. For the square `V ⊗_{F_2} V` of the natural module of a symplectic
factor in characteristic two (`J₀ = sqJ I a false 0 0`), `D(A_ρ)` maps to `M₂/M₂^D ⊕ T/A`
(`envCover0_spSquare`): the field data of the factor (`natRep_sp`, the coordinates of
`W4Cogen.basicOK_nat`), polar duality (`exists_Q`) and the decoded targets (`exists_iota`,
`fq_target`, `sym_target`) instantiate `envCover0_of_spSq`.

* `envCover0_of_spData`: `envCover0_of_spSq` in an arbitrary dimension `n = 2m`;
* `envCover0_spSquare`: the result.

All proved; the cited inputs are those of `Assembly.lean`.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.W4Cogen GroupIso.MatrixGroup

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ}

/-- `envCover0_of_spSq` with the field data given in an arbitrary dimension `n = 2m`. -/
theorem envCover0_of_spData (hp : I.p = 2) {L : Type} [Field L] [Fintype L] [CharP L I.p]
    [Algebra (ZMod I.p) L] {n m f : ℕ} (hn : n = 2 * m) (hf : Fintype.card L = I.p ^ f)
    (hf1 : 1 ≤ f) (hm : 32 ≤ m) (B : Matrix (Fin n) (Fin n) L)
    (hB : (ClForm.symplectic B).Valid) (hS : (ClForm.symplectic B).Stable)
    (ρ : (sqJ I a false 0 0).grp →* GL (Fin n) L) (hmem : ∀ g, ρ g ∈ spG B)
    (hsurj : ∀ h ∈ spG B, ∃ g, ρ g = h) (U : Matrix (Fin n) (Fin (I.d a)) L)
    (hU : CoordBij (p := I.p) U)
    (hint : ∀ g, U * (natMat (sqJ I a false 0 0) a false g).map cL =
      rhoM (sqJ I a false 0 0) ρ false g * U)
    (o₁ o₂ : ReprRedOut)
    (ι₁ : (Fin (sqJ I a false 0 0).D → ZMod I.p) →+ (Fin o₁.modE.dim → ZMod I.p))
    (h₁num : ∀ v, ι₁ v ∈ (sqJ I a false 0 0).numOf o₁.modE)
    (h₁eq : ∀ j < (sqJ I a false 0 0).gens.length, ∀ g : (sqJ I a false 0 0).grp,
      IsGen (sqJ I a false 0 0) j g → ∀ v,
      ι₁ ((sqJ I a false 0 0).repM g v) =
        decMat (decFp I.p) o₁.modE.dim o₁.modE.dim (o₁.modE.act.getD j []) *ᵥ ι₁ v)
    (h₁den : ∀ v, ι₁ v ∈ (sqJ I a false 0 0).denOf o₁.modE ↔
      ∀ g, (sqJ I a false 0 0).repM g v = v)
    (U₂ : (Fin o₂.modE.dim → ZMod I.p) ≃+ (Matrix (Fin n) (Fin n) L × Matrix (Fin n) (Fin n) L))
    (h₂num : ∀ v, v ∈ (sqJ I a false 0 0).numOf o₂.modE ↔ (U₂ v).2 = 0)
    (h₂den : ∀ v, v ∈ (sqJ I a false 0 0).denOf o₂.modE ↔
      (U₂ v).1 ∈ (altSub : Submodule L (Matrix (Fin n) (Fin n) L)) ∧ (U₂ v).2 = 0)
    (h₂act : ∀ j < (sqJ I a false 0 0).gens.length, ∀ g : (sqJ I a false 0 0).grp,
      IsGen (sqJ I a false 0 0) j g → ∀ v,
      U₂ (decMat (decFp I.p) o₂.modE.dim o₂.modE.dim (o₂.modE.act.getD j []) *ᵥ v) =
        (((ρ g : GL _ L) : Matrix _ _ L) * (U₂ v).1 * ((ρ g : GL _ L) : Matrix _ _ L)ᵀ,
          ((ρ g : GL _ L) : Matrix _ _ L) * (U₂ v).2 * ((ρ g : GL _ L) : Matrix _ _ L)ᵀ)) :
    EnvCover0 (sqJ I a false 0 0) (W11Cogen.sumOut o₁ o₂) := by
  subst hn
  exact envCover0_of_spSq hp ⟨f, m, hf, hf1, hm, B, hB, hS, ρ, hmem, hsurj, U, hU, hint⟩ o₁ o₂ ι₁
    h₁num h₁eq h₁den U₂ h₂num h₂den h₂act

/-- **The square of the natural module of a symplectic factor: maps from `D(A_ρ)` to
`M₂/M₂^D ⊕ T/A`** (`family:general-linear-symplectic-unitary-tensor-squares`, `family:combined-characteristic-two-action`, `family:representation-reduction`). For `p = 2`, an ambient module
`M` all of whose components belong to the block of one factor `a` (nonempty), with a component of
degree two, and a factor `a` of symplectic type `Sp_{2m}(K)` for every classical witness: the
instance `J₀ = sqJ I a false 0 0` with the single component `V_a ⊗_{F_2} V_a` (same group and
generators) admits maps `π_k : D(A_{J₀}) → fqOut I ⊕ symOut I (fieldData I)` as in
`W12Cogen.EnvCover0` (into the numerator, compatible with the listed generators modulo the
denominator, common kernel in the span of the type images, fixed vectors into the denominator).

Why it holds (`family:binary-images`, `family:combined-characteristic-two-action`, and `family:representation-reduction`). In the
coordinates of the field data (`natRep_sp`: `ρ` maps `D` onto `Sp(B)` on `T = Mat(2m, L)`),
`V ⊗_{F_2} V = T ⊕ ⊕_{0<j<f} L^{2m} ⊗ (L^{2m})^{[j]}` (`W15Cogen.fieldData_twistSplit`). The
twisted products are absolutely irreducible ([SteinbergLectures, Thms 41, 43]) and
composition-disjoint from every Frobenius twist of `T` (which has the invariant symmetric
matrices), so the two-sided Chinese remainder argument and the trace descent give an idempotent
`e ∈ A_ρ` acting as `1` on `T` and `0` on the twisted products (`exists_xS`). The prime-field
enveloping algebra of `T` is `F_2 I + 𝒜₀`, `𝒜₀ = {b ∈ End_C(T) : b ω = 0}` (`family:sp-square`), so `A_ρ = F_2 e ⊕ 𝒜₀ ⊕ A_ρ (1 - e)` (`elemOf_decompS`), and `𝒜₀` is an
`L`-space, so `w ↦ (b ↦ sharp w(λ b))` identifies the part of `D(A_ρ)` on `𝒜₀` with its `L`-dual
(the field-trace pairing, `family:binary-images`). That dual embeds in copies of `I_H = T/Kω` and
`I_W = T/A` (`b0Dual_jointKer`); `T/Kω` lies in `M₂/M₂^D` through a component of degree two of `M`
(isomorphic to `V ⊗ V` by polar duality, `exists_iota`, and `T^D = Kω`, `fixed_T0`), and `T/A` is
`symOut` (`sym_target`). The part `(1 - e) D(A_ρ)` is semisimple and maps to `M₂/M₂^D` by the
coordinates of a section (`exists_twistedMapsS`). The common kernel consists of fixed vectors (the
scalar socle of the trivial-type injective, `family:representation-reduction`: `fixed_of_lift_zero`), and the
fixed vectors are killed by all the maps (`fixed_lift_zero`, `twisted_fixed_zero`).

Proof: `envCover0_of_spData` (`Assembly.lean`). -/
theorem envCover0_spSquare (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsp : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, W16Cogen.clKind (Fs ⟨a, ha⟩).form = .Sp) :
    W12Cogen.EnvCover0 (sqJ I a false 0 0)
      (W11Cogen.sumOut (W17Cogen.fqOut I) (W20CogenSpO.symOut I (W4Cogen.fieldData I))) := by
  classical
  obtain ⟨c0, hc0, hc02⟩ := h2
  obtain ⟨hc0ne, hc0a⟩ := (W12Cogen.blockB_iff a c0).1 (hZ c0 hc0)
  have ha : a < I.t := by
    obtain ⟨f0, hf0⟩ := List.exists_mem_of_ne_nil c0 hc0ne
    rw [← hc0a f0 hf0]; exact hI.factors c0 hc0 f0 hf0
  -- the field data of the factor
  set F := coordField I.p (iPoly I a) with hFdef
  have hFv : F.Valid := field_valid I hI ha
  have : Fact (Irreducible F.toPoly) := ⟨hFv.irreducible⟩
  let _ : Fintype F.K := Module.fintypeOfFintype (FqLA.powBasis hFv)
  have hcard : Fintype.card F.K = I.p ^ F.deg := card_K hFv
  have hdeg : 1 ≤ F.deg := hFv.deg_pos
  have : CharP F.K I.p := W3Cogen.charP_K F rfl
  obtain ⟨B, hBv, hBS, hmem, hsurj, m, hnm, hm32⟩ := natRep_sp I hI ha hsp
  have hBN := basicOK_nat I hI ha
  have hBD := basicOK_dual I hI ha
  have hU := coordBij_of_bijective hBN.2.1
  have hU' := coordBij_of_bijective hBD.2.1
  have hint : ∀ g, coordMat F (iN I a) (I.d a) (iE I a) * (natMat I a false g).map cL =
      ((natRep I hI ha g : GL _ _) : Matrix _ _ F.K) * coordMat F (iN I a) (I.d a) (iE I a) :=
    fun g => coordMat_intertwine _ _ fun v => by
      have := hBN.2.2 g v
      simpa [natMat] using this
  have hint' : ∀ g, coordMat F (iN I a) (I.d a) (iE' I a) * (natMat I a true g).map cL =
      ((dualHom (iN I a) (natRep I hI ha g) : GL _ _) : Matrix _ _ F.K) *
        coordMat F (iN I a) (I.d a) (iE' I a) :=
    fun g => coordMat_intertwine _ _ fun v => by
      have := hBD.2.2 g v
      simpa [natMat] using this
  obtain ⟨Q, hQu, hQ⟩ := exists_Q (a := a) (natRep I hI ha) hU hU' hint hint' B hBv.2.2 hmem
  -- the component of degree two
  obtain ⟨δ₁, δ₂, t₁, t₂, rfl⟩ : ∃ δ₁ δ₂ t₁ t₂, c0 = [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩] := by
    rcases c0 with _ | ⟨⟨i₁, d₁, s₁⟩, _ | ⟨⟨i₂, d₂, s₂⟩, _ | ⟨f, c⟩⟩⟩
    · exact absurd rfl hc0ne
    · simp at hc02
    · have e1 : i₁ = a := hc0a ⟨i₁, d₁, s₁⟩ (by simp)
      have e2 : i₂ = a := hc0a ⟨i₂, d₂, s₂⟩ (by simp)
      subst e1 e2
      exact ⟨d₁, d₂, s₁, s₂, rfl⟩
    · simp at hc02
  let Qd : Bool → Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) := fun δ => if δ then Q else 1
  have hQd : ∀ δ g, natMat I a δ g * Qd δ = Qd δ * natMat I a false g := by
    intro δ g
    cases δ
    · simp [Qd]
    · exact (hQ g).symm
  have hQdu : ∀ δ, IsUnit (Qd δ).det := by
    intro δ
    cases δ
    · simp [Qd]
    · exact hQu
  obtain ⟨ι, hι, hιfix⟩ := exists_iota I a δ₁ δ₂ t₁ t₂ hc0 (Qd δ₁) (Qd δ₂) (hQdu δ₁) (hQdu δ₂)
    (hQd δ₁) (hQd δ₂)
  obtain ⟨ι₁, h₁num, h₁eq, h₁den⟩ := fq_target I hI a ι hι hιfix
  obtain ⟨U₂, h₂num, h₂den, h₂act⟩ := sym_target I hI a hZ (List.ne_nil_of_mem hc0) ha
  let : Algebra (ZMod I.p) F.K := ZMod.algebra _ _
  exact envCover0_of_spData hp hnm hcard hdeg hm32 B hBv hBS (natRep I hI ha) hmem hsurj
    (coordMat F (iN I a) (I.d a) (iE I a)) hU (fun g => by simp only [rhoM, Bool.false_eq_true, ↓reduceIte]; exact hint g)
    (W17Cogen.fqOut I) (W20CogenSpO.symOut I (W4Cogen.fieldData I)) ι₁ h₁num h₁eq h₁den
    U₂ h₂num h₂den h₂act

end GroupIso.W21CogenSp
