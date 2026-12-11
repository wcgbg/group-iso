import GroupIso.ThreeTensor.Alg3.W10Ax.Witness

/-!
# The partition `2 + 1` for a central product: actual submodules over the prime field

`cubic_witness_two_one` (`cubic:socle-witness`, `cubic:detection`, `cubic:field-descent`), the statement of the
former axiom `Cited.steinberg_cubic_witness_two_one`, unchanged, now a theorem. Consumer:
`GroupIso.W9Cubic.two_one_detect` (hence `W8Cubic.fp_detect_two_one` and
`W4Cubic.target_simple_detect`).

* `natRepW`, `natRepW_isNat`: the natural or dual module of a factor as a prime-field
  representation (a copy of `W8Cubic.natRepF`, which sits above this file in the import order).
* `fvE`, `fvE_natRepW`: the Frobenius coordinate map `fv r` identifies the prime-field natural
  module with the twisted module `V^{[r]}` (`tensor:cubic-targets-semisimple-comparison`: "these twists are coordinate
  identifications on the original prime-field spaces").
* `witness_concrete`: `witness_K` for the repeated factor `G_j` (its defining field `K_j`,
  `piJ`), with the third position on `G_k`; the low constituents occur in degree at most two
  (`OccursDeg2Fp`: a constituent of `B` or of `V_j ⊗_{F_p} B`).
* `cubic_witness_two_one`: the three arrangements of the positions.
-/

namespace GroupIso.W10Ax

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W5Cubic GroupIso.W6Cubic
  GroupIso.Deg2 Matrix
open scoped TensorProduct

section Nat

variable (cp : CentralProductPres)

/-- The natural or dual module `K_j^{n_j}` of the factor `j`, as a prime-field representation of
the cover (the same as `W8Cubic.natRepF`). -/
noncomputable def natRepW (j : cp.ι) [Fact (cp.factors[j]).field.p.Prime]
    [Fact (Irreducible (cp.factors[j]).field.toPoly)] (b : Bool) :
    Representation (ZMod (cp.factors[j]).field.p) cp.Cover
      (Fin (cp.factors[j]).n → (cp.factors[j]).K) where
  toFun x := AddMonoidHom.toZModLinearMap _ (Matrix.mulVecLin (Alg.natActD cp j b x)).toAddMonoidHom
  map_one' := LinearMap.ext fun v => by
    show Alg.natActD cp j b 1 *ᵥ v = v
    rw [W5Cubic.natActD_one, Matrix.one_mulVec]
  map_mul' x y := LinearMap.ext fun v => by
    show Alg.natActD cp j b (x * y) *ᵥ v = Alg.natActD cp j b x *ᵥ (Alg.natActD cp j b y *ᵥ v)
    rw [W5Cubic.natActD_mul, Matrix.mulVec_mulVec]

variable {cp} in
theorem natRepW_isNat (j : cp.ι) [Fact (cp.factors[j]).field.p.Prime]
    [Fact (Irreducible (cp.factors[j]).field.toPoly)] (b : Bool) :
    Cited.IsNatFp cp j b (natRepW cp j b) :=
  ⟨AddEquiv.refl _, fun _ _ => rfl⟩

end Nat

section Concrete

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres}

set_option maxHeartbeats 400000 in
/-- **The witness for a central product, positions `(j, j, k)` up to the order** (`cubic:socle-witness`, `cubic:detection`, `cubic:field-descent`). `T ≅ (V_a ⊗ V_b) ⊗ B` (`e`), with `V_a`, `V_b` natural or
dual modules of the factor `G_j` and `B` one of `G_k`, `j ≠ k`, `j, k ∈ js`. Every simple
subquotient of `T` that does not occur in degree at most two lies in an actual submodule all of
whose simple subquotients occur in degree at most two or are isomorphic to it. -/
theorem witness_concrete (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {j k : cp.ι}
    (hjk : j ≠ k) {js : List cp.ι} (hj : j ∈ js) (hk : k ∈ js) {Va Vb B T : Type}
    [AddCommGroup Va] [Module (ZMod p) Va] [AddCommGroup Vb] [Module (ZMod p) Vb]
    [AddCommGroup B] [Module (ZMod p) B] [AddCommGroup T] [Module (ZMod p) T]
    {ρa : Representation (ZMod p) cp.Cover Va} {ρb : Representation (ZMod p) cp.Cover Vb}
    {ρB : Representation (ZMod p) cp.Cover B} {ρT : Representation (ZMod p) cp.Cover T}
    {ba bb bk : Bool} (ha : Cited.IsNatFp cp j ba ρa) (hb : Cited.IsNatFp cp j bb ρb)
    (hB : Cited.IsNatFp cp k bk ρB) (e : (Va ⊗[ZMod p] Vb) ⊗[ZMod p] B ≃ₗ[ZMod p] T)
    (he : ∀ x t, e (TensorProduct.map ((ρa.tprod ρb) x) (ρB x) t) = ρT x (e t))
    (N P : Submodule (ZMod p) T) (hs : IsSimpleSubquot ρT N P)
    (hnd : ¬Cited.OccursDeg2Fp cp js ρT N P) :
    ∃ Q : Submodule (ZMod p) T, (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
        Cited.OccursDeg2Fp cp js ρT N' P' ∨ SubquotIso ρT N' P' ρT N P := by
  obtain ⟨ea, hea⟩ := W9Cubic.natAct_of ha
  obtain ⟨eb, heb⟩ := W9Cubic.natAct_of hb
  obtain ⟨eB, heB⟩ := W9Cubic.natAct_of hB
  have := finiteDimensional_of hcp eB
  have := natRep_nontrivial hcp hst eB
  have hBs := natRep_simple hcp hst heB
  have hBd : DepOn ρB k := depOn_of heB
  obtain ⟨hFv, hFp⟩ := hcp.factors _ (List.getElem_mem j.2)
  have hSt := hst _ (List.getElem_mem j.2)
  subst hFp
  have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
  have : CharP (cp.factors[j]).K (cp.factors[j]).field.p := Cl2.charP_K
  let _ : Fintype (cp.factors[j]).K := Cl2.fintypeK hFv.field
  have hd := Cl2.toClForm_derived hFv.field hFv.form
  have hπ : Function.Surjective (piJ hd) := by
    intro y
    refine ⟨Pi.mulSingle (M := fun i : cp.ι => ↥(cp.factors[i]).group) j
      ((MulEquiv.subgroupCongr hd.symm).symm y), ?_⟩
    simp [piJ]
  have hsplit : ∀ g, ∃ g₁ g₂, piJ hd g₁ = piJ hd g ∧ ρB g₁ = 1 ∧ piJ hd g₂ = 1 ∧
      ρB g₂ = ρB g := by
    intro g
    refine ⟨MonoidHom.mulSingle (fun i : cp.ι => ↥(cp.factors[i]).group) j (g j),
      MonoidHom.mulSingle (fun i : cp.ι => ↥(cp.factors[i]).group) k (g k), ?_,
      hBd.single_ne hjk.symm _, ?_, hBd _ _ (by simp)⟩
    · simp [piJ]
    · simp [piJ, Pi.mulSingle_eq_of_ne hjk]
  obtain ⟨hs', hne⟩ := (isSimpleSubquot_iff ρT N P).1 hs
  obtain ⟨Q, hQ, ⟨N', P', hN'Q, hsN', hneN', hisoN'⟩, hall⟩ :=
    witness_K (q := (cp.factors[j]).field.p) (Cl2.card_K hFv.field)
      (Cl2.toClForm (cp.factors[j])) (Cl2.toClForm_valid hFv.field hFv.form)
      (Cl2.toClForm_stable hFv.field hFv.form hSt) (piJ hd) hπ ρa ρb ρB ρT ea eb ba bb
      (twist_slot hd ρa ba ea hea) (twist_slot hd ρb bb eb heb) hBs hsplit e he
      (fun N P => Cited.OccursDeg2Fp cp js ρT N P)
      (fun N₃ P₃ _ N' P' hsB hneB hiso => Or.inr (Or.inl ⟨k, hk, bk, B, inferInstance,
        inferInstance, ρB, hB, N', P', (isSimpleSubquot_iff _ _ _).2 ⟨hsB, hneB⟩, hiso⟩))
      (fun r d N₃ P₃ _ N' P' hsN hneN hisoN => by
        have hfr : ∀ x v, fv (cp.factors[j]).field.p r (natRepW cp j d x v) =
            oneRep (cp.factors[j]).field.p (Cl2.toClForm (cp.factors[j])) (r, d) (piJ hd x)
              (fv (cp.factors[j]).field.p r v) := fun x v => natActD_map_fr hd d r x v
        obtain ⟨N'', P'', hsq, hiso⟩ := twist_tensor_sq (natRepW cp j d) ρB
          (fun g => oneRep (cp.factors[j]).field.p (Cl2.toClForm (cp.factors[j])) (r, d)
            (piJ hd g)) r hfr hsN hneN
        exact Or.inr (Or.inr ⟨j, hj, k, hk, d, bk, _, B, inferInstance, inferInstance,
          inferInstance, inferInstance, natRepW cp j d, ρB, natRepW_isNat j d, hB, N'', P'', hsq,
          sqIso_trans hsN.le hisoN hiso⟩))
      N P hs' hne hnd
  refine ⟨Q, hQ, ⟨N', P', hN'Q, (isSimpleSubquot_iff _ _ _).2 ⟨hsN', hneN'⟩, hisoN'⟩,
    fun N' P' hN' hs'' => ?_⟩
  obtain ⟨h1, h2⟩ := (isSimpleSubquot_iff _ _ _).1 hs''
  exact hall N' P' hN' h1 h2

/-- **Actual submodules with exactly one composition type outside degree two, partition `2 + 1`**
(`cubic:socle-witness`, `cubic:detection`, `cubic:field-descent`, proof of `cubic:detection`). The statement of
the former axiom `Cited.steinberg_cubic_witness_two_one` (wave 9), unchanged.

Let `cp` be a valid explicit central product of classical groups in characteristic `p` in the
stable range (`n ≥ 64`, Witt index `≥ 32`), and let `V₁, V₂, V₃` be prime-field representations
of its cover `∏ G_i`, each the natural or dual module of a factor `G_{j_r}` (`IsNatFp`), with two
of `j₁, j₂, j₃` equal and not all three equal. If a simple subquotient `N/P` of
`T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` does not occur in degree at most two (`OccursDeg2Fp` for the factors
`j₁, j₂, j₃`), then there is a submodule `Q ≤ T` that has a simple subquotient isomorphic to
`N/P` and every simple subquotient of which occurs in degree at most two or is isomorphic to
`N/P`.

Proved from `W10Ax.square_witness` (the cited `Cited.steinberg_square_witness_eqTwist`,
[GuralnickTiep2005, §3.2] with [SteinbergLectures, Thms 41, 43], and
`Cited.steinberg_twistProduct_absIrred`) by `witness_concrete` (the descent of `cubic:field-descent` over
the defining field of the repeated factor, and the simple layers of `cubic:detection`). -/
theorem cubic_witness_two_one (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    {V₁ V₂ V₃ : Type}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    [AddCommGroup V₃] [Module (ZMod p) V₃]
    (ρ₁ : Representation (ZMod p) cp.Cover V₁) (ρ₂ : Representation (ZMod p) cp.Cover V₂)
    (ρ₃ : Representation (ZMod p) cp.Cover V₃) (j₁ j₂ j₃ : cp.ι) (b₁ b₂ b₃ : Bool)
    (h₁ : Cited.IsNatFp cp j₁ b₁ ρ₁) (h₂ : Cited.IsNatFp cp j₂ b₂ ρ₂)
    (h₃ : Cited.IsNatFp cp j₃ b₃ ρ₃)
    (hj : ¬(j₂ = j₁ ∧ j₃ = j₁)) (hj₂ : j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃) :
    ∀ N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)),
      IsSimpleSubquot (cubeRep ρ₁ ρ₂ ρ₃) N P →
      ¬Cited.OccursDeg2Fp cp [j₁, j₂, j₃] (cubeRep ρ₁ ρ₂ ρ₃) N P →
      ∃ Q : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)),
        (∀ g, ∀ x ∈ Q, cubeRep ρ₁ ρ₂ ρ₃ g x ∈ Q) ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot (cubeRep ρ₁ ρ₂ ρ₃) N' P' ∧
          SubquotIso (cubeRep ρ₁ ρ₂ ρ₃) N' P' (cubeRep ρ₁ ρ₂ ρ₃) N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot (cubeRep ρ₁ ρ₂ ρ₃) N' P' →
          Cited.OccursDeg2Fp cp [j₁, j₂, j₃] (cubeRep ρ₁ ρ₂ ρ₃) N' P' ∨
            SubquotIso (cubeRep ρ₁ ρ₂ ρ₃) N' P' (cubeRep ρ₁ ρ₂ ρ₃) N P := by
  intro N P hs hnd
  rcases hj₂ with h | h | h
  · -- `j₁ = j₂ ≠ j₃`: `T = (V₁ ⊗ V₂) ⊗ V₃`
    subst h
    refine witness_concrete hcp hst (fun h' => hj ⟨rfl, h'.symm⟩) (by simp) (by simp) h₁ h₂ h₃
      (TensorProduct.assoc (ZMod p) V₁ V₂ V₃) (fun x t => ?_) N P hs hnd
    suffices h : (TensorProduct.assoc (ZMod p) V₁ V₂ V₃).toLinearMap ∘ₗ
        TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ x) =
        cubeRep ρ₁ ρ₂ ρ₃ x ∘ₗ (TensorProduct.assoc (ZMod p) V₁ V₂ V₃).toLinearMap from
      LinearMap.congr_fun h t
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [cubeRep, Representation.tprod_apply]
  · -- `j₁ = j₃ ≠ j₂`: `T ≅ (V₁ ⊗ V₃) ⊗ V₂`
    subst h
    let e := (TensorProduct.assoc (ZMod p) V₁ V₃ V₂).trans
      (LinearEquiv.lTensor V₁ (TensorProduct.comm (ZMod p) V₃ V₂))
    refine witness_concrete hcp hst (fun h' => hj ⟨h'.symm, rfl⟩) (by simp) (by simp) h₁ h₃ h₂
      e (fun x t => ?_) N P hs hnd
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ x) =
        cubeRep ρ₁ ρ₂ ρ₃ x ∘ₗ e.toLinearMap from LinearMap.congr_fun h t
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply]
  · -- `j₂ = j₃ ≠ j₁`: `T ≅ (V₂ ⊗ V₃) ⊗ V₁`
    subst h
    let e := TensorProduct.comm (ZMod p) (V₂ ⊗[ZMod p] V₃) V₁
    refine witness_concrete hcp hst (fun h' => hj ⟨h', h'⟩) (by simp) (by simp) h₂ h₃ h₁
      e (fun x t => ?_) N P hs hnd
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ x) =
        cubeRep ρ₁ ρ₂ ρ₃ x ∘ₗ e.toLinearMap from LinearMap.congr_fun h t
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply]

end Concrete

end GroupIso.W10Ax
