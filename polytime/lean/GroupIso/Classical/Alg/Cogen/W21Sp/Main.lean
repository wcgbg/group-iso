import GroupIso.Classical.Alg.Cogen.W21Sp.Core
import GroupIso.Classical.Alg.Cogen.W21Sp.Ann
import GroupIso.Classical.Alg.Cogen.W21Sp.AnnEquiv

/-!
# The maps from `D(A_ρ)` for a symplectic factor in characteristic two

The proof of `W19CogenTy.envCover0_symplectic` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:combined-characteristic-two-action`, `family:representation-reduction`),
namespace `GroupIso.W21CogenSp`. Every component of the block of a symplectic factor `a` is, over
`F_2`, isomorphic to a subquotient of the square `V ⊗ V` of the natural module (by polar duality the
dual is isomorphic to `V`, and `V ≅ V^{[1]} ≅ Γ/A ⊆ T/A`), and some component is isomorphic to
`V ⊗ V`; so `M` and `V ⊗ V` have the same annihilator in `F_2[D]` (`ann_equiv`), and maps from the
dual of the enveloping algebra of `V ⊗ V` (`envCover0_spSquare`) give the maps for `M`
(`envCover0_of_ann`): "adjoining a natural occurrence whose simple type already occurs [...] adds no
new algebra factor" (`family:binary-images`).

* `ann_equiv`: the annihilators agree.
* `envCover0_sp`: the result.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.W4Cogen GroupIso.MatrixGroup GroupIso.W11Cogen

/-- **The module `M` of a symplectic block and `V ⊗ V` have the same annihilator in `F_2[D]`**
(`family:binary-images`, `family:general-linear-symplectic-unitary-tensor-squares`). For `p = 2`, an ambient module `M` all of whose
components belong to the block of one factor `a` (nonempty), with a component of degree two, and a
factor `a` of symplectic type for every classical witness: an element `x ∈ F_2[D]` acts as `0` on
`M` if and only if it acts as `0` on `V_a ⊗ V_a` (the instance `sqJ I a false 0 0`).

Why it holds: by polar duality there is an invertible `F_2`-matrix `Q` with `Q R(g) = R^*(g) Q`
(`dual_iso`, from the form `B` of `natRep_sp` and the coordinates of the natural module and its
dual), so every component `V^{δ₁} ⊗ V^{δ₂}` is isomorphic to `V ⊗ V` and every component `V^δ` to
`V`; and `V` embeds in `T/A` by `v ↦ [diag((U v)²)]` (`Γ/A ≅ V^{[1]}`, `family:general-linear-symplectic-unitary-tensor-squares`), a
subquotient of the summand `T` of `V ⊗ V` (`W15Cogen.fieldData_twistSplit`): in characteristic two
`(Σ_g x_g u_g)² = Σ_g x_g u_g²` for `x_g ∈ F_2`.

Classification: elementary: polar duality over `F_2` and the embedding of the natural module into
`T/A`, component by component. -/
theorem ann_equiv (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2) (a : ℕ)
    (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsp : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, W16Cogen.clKind (Fs ⟨a, ha⟩).form = .Sp) :
    ∀ x : kD I, actM I (W10Cogen.shRep I I.shape) x = 0 ↔
      actM (sqJ I a false 0 0) (W10Cogen.shRep (sqJ I a false 0 0) (sqJ I a false 0 0).shape) x =
        0 := by
  classical
  intro x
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
  obtain ⟨B, hBv, -, hmem, -, -⟩ := natRep_sp I hI ha hsp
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
  -- the conjugating matrices
  let Qd : Bool → Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) := fun δ => if δ then Q else 1
  let Qi : Bool → Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p) := fun δ => if δ then Q⁻¹ else 1
  have hQd : ∀ δ g, natMat I a δ g * Qd δ = Qd δ * natMat I a false g := by
    intro δ g
    cases δ
    · simp [Qd]
    · exact (hQ g).symm
  have hQi : ∀ δ, Qd δ * Qi δ = 1 ∧ Qi δ * Qd δ = 1 := by
    intro δ
    cases δ
    · simp [Qd, Qi]
    · exact ⟨Matrix.mul_nonsing_inv _ hQu, Matrix.nonsing_inv_mul _ hQu⟩
  -- components of degree two
  have htwo : ∀ (δ₁ δ₂ : Bool) (t₁ t₂ : ℕ), actM I (compRep I [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]) x = 0 ↔
      actM I (compRep I [⟨a, false, 0⟩, ⟨a, false, 0⟩]) x = 0 := by
    intro δ₁ δ₂ t₁ t₂
    refine actM_zero_iff _ _ (kron (Qd δ₁) (kron (Qd δ₂) 1)) (kron (Qi δ₁) (kron (Qi δ₂) 1))
      ?_ ?_ (fun g => ?_) x
    · rw [← kron_mul, ← kron_mul, (hQi δ₁).1, (hQi δ₂).1, Matrix.one_mul, kron_one, kron_one]
    · rw [← kron_mul, ← kron_mul, (hQi δ₁).2, (hQi δ₂).2, Matrix.one_mul, kron_one, kron_one]
    · have := conj_two _ _ _ _ _ (hQd δ₁ g) (hQd δ₂ g)
      erw [compRep_two (I := I) a δ₁ δ₂ t₁ t₂ g, compRep_two (I := I) a false false 0 0 g]
      exact this
  -- components of degree one
  have hone : ∀ (δ : Bool) (t : ℕ), actM I (natHom a false) x = 0 →
      actM I (compRep I [⟨a, δ, t⟩]) x = 0 := by
    intro δ t h
    have h' : actM I (natHom a δ) x = 0 := by
      refine (actM_zero_iff _ _ (Qd δ) (Qi δ) (hQi δ).1 (hQi δ).2 (fun g => ?_) x).2 h
      rw [natHom_apply, natHom_apply, hQd]
    rw [actM_compRep_one, h', kron_zero_left]
    rfl
  have hJ0 : actM (sqJ I a false 0 0) (W10Cogen.shRep (sqJ I a false 0 0)
      (sqJ I a false 0 0).shape) x = 0 ↔ actM I (compRep I [⟨a, false, 0⟩, ⟨a, false, 0⟩]) x = 0 :=
    actM_single (I := sqJ I a false 0 0) _ x
  -- the shape of the components
  have hform : ∀ c ∈ I.shape, (∃ δ t, c = [⟨a, δ, t⟩]) ∨
      ∃ δ₁ δ₂ t₁ t₂, c = [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩] := by
    intro c hc
    obtain ⟨hcne, hca⟩ := (W12Cogen.blockB_iff a c).1 (hZ c hc)
    have hle := (TensorShape.length_le_degree hc).trans hI.degree
    rcases c with _ | ⟨⟨i₁, d₁, t₁⟩, _ | ⟨⟨i₂, d₂, t₂⟩, _ | ⟨f, c⟩⟩⟩
    · exact absurd rfl hcne
    · have e1 : i₁ = a := hca ⟨i₁, d₁, t₁⟩ (by simp)
      subst e1
      exact Or.inl ⟨d₁, t₁, rfl⟩
    · have e1 : i₁ = a := hca ⟨i₁, d₁, t₁⟩ (by simp)
      have e2 : i₂ = a := hca ⟨i₂, d₂, t₂⟩ (by simp)
      subst e1 e2
      exact Or.inr ⟨d₁, d₂, t₁, t₂, rfl⟩
    · simp at hle
  constructor
  · intro hx
    rw [hJ0]
    have h0 := act_comp_of_shape x I.shape hx c0 hc0
    rcases hform c0 hc0 with ⟨δ, t, rfl⟩ | ⟨δ₁, δ₂, t₁, t₂, rfl⟩
    · simp at hc02
    · exact (htwo δ₁ δ₂ t₁ t₂).1 h0
  · intro hx
    have h0 := hJ0.1 hx
    have hV : actM I (natHom a false) x = 0 :=
      kill_nat (a := a) hp hcard hdeg (natRep I hI ha) hU (fun g => hint g) x hx
    refine act_shape_zero I x I.shape fun c hc => ?_
    rcases hform c hc with ⟨δ, t, rfl⟩ | ⟨δ₁, δ₂, t₁, t₂, rfl⟩
    · exact hone δ t hV
    · exact (htwo δ₁ δ₂ t₁ t₂).2 h0

/-- **The maps from `D(A_ρ)` for a symplectic factor** (`family:general-linear-symplectic-unitary-tensor-squares`, `family:combined-characteristic-two-action`, `family:representation-reduction`): the statement of `W19CogenTy.envCover0_symplectic`, from `ann_equiv`,
`envCover0_of_ann` and `envCover0_spSquare`. -/
theorem envCover0_sp (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2) (a : ℕ)
    (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsp : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, W16Cogen.clKind (Fs ⟨a, ha⟩).form = .Sp) :
    W12Cogen.EnvCover0 I (W11Cogen.sumOut (W17Cogen.fqOut I)
      (W20CogenSpO.symOut I (W4Cogen.fieldData I))) :=
  envCover0_of_ann (Z' := [[⟨a, false, 0⟩, ⟨a, false, 0⟩]]) _ (ann_equiv I hI hp a hZ h2 hsp)
    (envCover0_spSquare I hI hp a hZ h2 hsp)

end GroupIso.W21CogenSp
