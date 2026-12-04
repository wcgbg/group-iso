import GroupIso.Classical.Alg.Cogen.W21O.Elem
import GroupIso.Classical.Alg.Cogen.W20.SymWit

/-!
# The field data of an orthogonal factor, over its defining field

A helper for `W19CogenTy.envCoverK_fqOut_omega` (`matrix:local-structural-input-its-construction`, `family:orthogonal-image`), namespace
`GroupIso.W21CogenO`. For a factor `a` of orthogonal type `Ω(Q)` for every classical witness
(characteristic two), `exists_omData` gives the data `OmData` of `Elem.lean` over the defining field
`K_a` of a classical witness `(F_s, Φ)`: the quadratic form `Q` of the witness (valid and stable),
the natural representation `ρ` of `D` onto `Ω(Q)` (the natural representation `ρ_a` of the field
data, conjugated by the matrices `P`, `P⁻¹` and the field map `τ : L_a → K_a` of
`W20CogenSpO.natRep_witness`), and coordinates of the natural module and of its dual (those of
`W4Cogen.basicOK_nat`, `W4Cogen.basicOK_dual`, transported by `τ` and `P`, resp. `P⁻ᵀ`).

* `conjHom`: `g ↦ P g^τ P⁻¹`.
* `exists_omData`: the data.

All proved; no citation.
-/

namespace GroupIso.W21CogenO

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.W4Cogen GroupIso.W16Cogen GroupIso.MatrixGroup

/-- **Conjugation and a field map**: `g ↦ P g^τ Q` for mutually inverse matrices `P`, `Q`. -/
noncomputable def conjHom {F K : Type} [Field F] [Field K] {m n : ℕ} (τ : F →+* K)
    (P : Matrix (Fin n) (Fin m) K) (Q : Matrix (Fin m) (Fin n) K) (hPQ : P * Q = 1)
    (hQP : Q * P = 1) : GL (Fin m) F →* GL (Fin n) K where
  toFun g := ⟨P * (g : Matrix (Fin m) (Fin m) F).map τ * Q,
    P * ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).map τ * Q, by
      rw [show P * (g : Matrix (Fin m) (Fin m) F).map τ * Q *
          (P * ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).map τ * Q) =
          P * ((g : Matrix (Fin m) (Fin m) F).map τ * (Q * P) *
            ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).map τ) * Q by
          simp only [Matrix.mul_assoc],
        hQP, Matrix.mul_one, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.map_one _ (map_zero τ) (map_one τ), Matrix.mul_one, hPQ], by
      rw [show P * ((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).map τ * Q *
          (P * (g : Matrix (Fin m) (Fin m) F).map τ * Q) =
          P * (((g⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F).map τ * (Q * P) *
            (g : Matrix (Fin m) (Fin m) F).map τ) * Q by
          simp only [Matrix.mul_assoc],
        hQP, Matrix.mul_one, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.map_one _ (map_zero τ) (map_one τ), Matrix.mul_one, hPQ]⟩
  map_one' := by
    ext : 1
    simp only [Units.val_one, Matrix.map_one _ (map_zero τ) (map_one τ), Matrix.mul_one, hPQ]
  map_mul' g h := by
    ext : 1
    simp only [Units.val_mul, Matrix.map_mul]
    rw [show P * ((g : Matrix (Fin m) (Fin m) F).map τ * (h : Matrix (Fin m) (Fin m) F).map τ) * Q =
      P * (g : Matrix (Fin m) (Fin m) F).map τ * (Q * P) * (h : Matrix (Fin m) (Fin m) F).map τ * Q
      by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]]
    simp only [Matrix.mul_assoc]

variable {I : ReprRedInst} [Fact I.p.Prime]

/-- **The field data of an orthogonal factor exist**, over the defining field of a classical
witness. -/
theorem exists_omData (hI : I.Valid) (hp : I.p = 2) {a : ℕ} (ha : a < I.t)
    (hom : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Omega) (t₁ t₂ : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K I.p)
      (_ : CharP K (sqJ I a false t₁ t₂).p), Nonempty (OmData (sqJ I a false t₁ t₂) a K) := by
  classical
  let _ := hp
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  set F := coordField I.p (iPoly I a) with hFdef
  have hFv : F.Valid := field_valid I hI ha
  have : Fact (Irreducible F.toPoly) := ⟨hFv.irreducible⟩
  let _ : Fintype F.K := Module.fintypeOfFintype (FqLA.powBasis hFv)
  have hcardF : Fintype.card F.K = I.p ^ F.deg := card_K hFv
  have : CharP F.K I.p := W3Cogen.charP_K F rfl
  have hk := hom Fs Φ hw ha
  obtain ⟨Q, hF⟩ : ∃ Q : QuadraticForm (Fs ⟨a, ha⟩).K (Fin (Fs ⟨a, ha⟩).n → (Fs ⟨a, ha⟩).K),
      (Fs ⟨a, ha⟩).form = .orthogonal Q := by
    rcases h : (Fs ⟨a, ha⟩).form with _ | J | ⟨σ, H⟩ | Q
    all_goals rw [h] at hk
    all_goals simp [clKind] at hk
    exact ⟨Q, rfl⟩
  obtain ⟨τ, P, Qm, hτb, hPQ, hQP, hnat⟩ := W20CogenSpO.natRep_witness I hI ha Fs Φ hw
  have hV : (ClForm.orthogonal Q).Valid := hF ▸ (hw.1 ⟨a, ha⟩).1
  have hS : (ClForm.orthogonal Q).Stable := hF ▸ (hw.1 ⟨a, ha⟩).2
  have hd : (Fs ⟨a, ha⟩).form.derived = omegaG Q := by rw [hF]; rfl
  have hder : ∀ y : (Fs ⟨a, ha⟩).form.derived,
      ((y : GL _ _) : GL (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K) ∈ omegaG Q := by
    intro y
    have := y.2
    simpa only [hd] using this
  -- the natural representation of `D` over `K_a`
  set ρ0 := natRep I hI ha with hρ0
  let ρ : I.grp →* GL (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K := (conjHom τ P Qm hPQ hQP).comp ρ0
  have hρΦ : ∀ x : ClProd Fs, ((ρ (Φ x) : GL (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K) :
      Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K) =
      ((ClProd.nat Fs ⟨a, ha⟩ x : GL (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K) :
        Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K) := by
    intro x
    change P * ((ρ0 (Φ x) : GL _ _) : Matrix _ _ F.K).map τ * Qm = _
    rw [hnat x, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  have hmem : ∀ g, ρ g ∈ omegaG Q := by
    intro g
    obtain ⟨x, rfl⟩ := hw.2.2.1 g
    have h1 : ρ (Φ x) = ClProd.nat Fs ⟨a, ha⟩ x := Units.ext (hρΦ x)
    rw [h1]
    exact hder (x ⟨a, ha⟩)
  have hsurj : ∀ h ∈ omegaG Q, ∃ g, ρ g = h := by
    intro h hh
    have hh' : h ∈ (Fs ⟨a, ha⟩).form.derived := by rw [hd]; exact hh
    let x : ClProd Fs := Pi.mulSingle (M := fun i => (Fs i).form.derived) (⟨a, ha⟩ : Fin I.t)
      ⟨h, hh'⟩
    refine ⟨Φ x, Units.ext ?_⟩
    rw [hρΦ x]
    simp [x, ClProd.nat]
  -- the coordinates
  have hBE : ∀ d : Bool, ∃ E : FMat, I.BasicOK F (iN I a) (some (a, d)) E
      ((if d then (dualHom (iN I a)).comp ρ0 else ρ0 : I.grp →* GL (Fin (iN I a)) F.K)) := by
    intro d
    cases d
    · exact ⟨_, basicOK_nat I hI ha⟩
    · exact ⟨_, basicOK_dual I hI ha⟩
  choose E hE using hBE
  have hUF : ∀ d, CoordBij (p := I.p) (coordMat F (iN I a) (I.d a) (E d)) := fun d =>
    coordBij_of_bijective (hE d).2.1
  have hintF : ∀ d g, coordMat F (iN I a) (I.d a) (E d) * (natMat I a d g).map cL =
      rhoM I ρ0 d g * coordMat F (iN I a) (I.d a) (E d) := by
    intro d g
    refine coordMat_intertwine _ _ fun v => ?_
    have := (hE d).2.2 g v
    cases d <;> simpa [natMat, rhoM] using this
  have hτc : τ.comp (cL (p := I.p) (L := F.K)) = cL (p := I.p) (L := (Fs ⟨a, ha⟩).K) :=
    RingHom.ext_zmod _ _
  have hmapc : ∀ M : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p),
      (M.map (cL (p := I.p) (L := F.K))).map τ = M.map (cL (p := I.p) (L := (Fs ⟨a, ha⟩).K)) := by
    intro M
    rw [Matrix.map_map]
    congr 1
    exact congrArg DFunLike.coe hτc
  let U : Bool → Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (I.d a)) (Fs ⟨a, ha⟩).K := fun d =>
    if d then Qmᵀ * (coordMat F (iN I a) (I.d a) (E d)).map τ
    else P * (coordMat F (iN I a) (I.d a) (E d)).map τ
  have hU : ∀ d, CoordBij (p := I.p) (U d) := by
    intro d
    -- the coordinates factor through `τ` and an invertible matrix
    let eτ : (Fin (iN I a) → F.K) ≃ (Fin (iN I a) → (Fs ⟨a, ha⟩).K) :=
      Equiv.piCongrRight fun _ => Equiv.ofBijective τ hτb
    have hR : Function.Bijective fun y : Fin (iN I a) → (Fs ⟨a, ha⟩).K =>
        (if d then Qmᵀ else P) *ᵥ y := by
      cases d
      · refine ⟨fun y y' h => ?_, fun z => ⟨Qm *ᵥ z, ?_⟩⟩
        · have := congrArg (fun z => Qm *ᵥ z) h
          simpa [Matrix.mulVec_mulVec, hQP] using this
        · simp [Matrix.mulVec_mulVec, hPQ]
      · refine ⟨fun y y' h => ?_, fun z => ⟨Pᵀ *ᵥ z, ?_⟩⟩
        · have := congrArg (fun z => Pᵀ *ᵥ z) h
          simpa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hQP] using this
        · simp [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hPQ]
    have e : (fun c : Fin (I.d a) → ZMod I.p =>
          U d *ᵥ fun l => cL (p := I.p) (L := (Fs ⟨a, ha⟩).K) (c l)) =
        (fun y => (if d then Qmᵀ else P) *ᵥ y) ∘ eτ ∘
          fun c => coordMat F (iN I a) (I.d a) (E d) *ᵥ
            fun l => cL (p := I.p) (L := F.K) (c l) := by
      funext c
      change U d *ᵥ _ = (if d then Qmᵀ else P) *ᵥ (fun i => τ ((coordMat F (iN I a) (I.d a) (E d) *ᵥ
        fun l => cL (p := I.p) (L := F.K) (c l)) i))
      have h1 : (fun i => τ ((coordMat F (iN I a) (I.d a) (E d) *ᵥ
          fun l => cL (p := I.p) (L := F.K) (c l)) i)) =
          (coordMat F (iN I a) (I.d a) (E d)).map τ *ᵥ
            fun l => cL (p := I.p) (L := (Fs ⟨a, ha⟩).K) (c l) := by
        funext i
        rw [RingHom.map_mulVec]
        congr 1
        funext l
        exact congrFun (congrArg DFunLike.coe hτc) (c l)
      rw [h1, Matrix.mulVec_mulVec]
      cases d <;> rfl
    unfold CoordBij
    rw [e]
    exact hR.comp (eτ.bijective.comp (hUF d))
  have hint : ∀ d g, U d * (natMat (sqJ I a false t₁ t₂) a d g).map cL =
      rhoM (sqJ I a false t₁ t₂) ρ d g * U d := by
    intro d g
    have h0 := congrArg (fun M => M.map τ) (hintF d g)
    simp only [Matrix.map_mul, hmapc] at h0
    have hρg : ((ρ g : GL _ _) : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n)
        (Fs ⟨a, ha⟩).K) =
        P * ((ρ0 g : GL _ _) : Matrix (Fin (iN I a)) (Fin (iN I a)) F.K).map τ * Qm := rfl
    have hρi : (((ρ g)⁻¹ : GL _ _) : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n)
        (Fs ⟨a, ha⟩).K) =
        P * (((ρ0 g)⁻¹ : GL _ _) : Matrix (Fin (iN I a)) (Fin (iN I a)) F.K).map τ * Qm := rfl
    cases d
    · simp only [U, Bool.false_eq_true, ↓reduceIte, rhoM] at h0 ⊢
      erw [hρg]
      rw [Matrix.mul_assoc]
      erw [h0]
      rw [Matrix.mul_assoc _ Qm, ← Matrix.mul_assoc Qm P, hQP, Matrix.one_mul, Matrix.mul_assoc]
    · simp only [U, ↓reduceIte, rhoM] at h0 ⊢
      have hd1 : ((dualHom _ (ρ g) : GL _ _) : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n)
          (Fs ⟨a, ha⟩).K) = (((ρ g)⁻¹ : GL _ _) : Matrix _ _ (Fs ⟨a, ha⟩).K)ᵀ := rfl
      have hd0 : ((dualHom _ (ρ0 g) : GL _ _) : Matrix (Fin (iN I a)) (Fin (iN I a)) F.K) =
          (((ρ0 g)⁻¹ : GL _ _) : Matrix _ _ F.K)ᵀ := rfl
      rw [hd0] at h0
      erw [hd1, hρi]
      rw [Matrix.mul_assoc]
      erw [h0]
      rw [Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_map]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Pᵀ Qmᵀ, ← Matrix.transpose_mul, hQP, Matrix.transpose_one,
        Matrix.one_mul]
  have hcardK : Fintype.card (Fs ⟨a, ha⟩).K = I.p ^ F.deg := by
    rw [← hcardF]
    exact (Fintype.card_of_bijective hτb).symm
  have hn : 64 ≤ (Fs ⟨a, ha⟩).n := hS.1
  have : CharP (Fs ⟨a, ha⟩).K (sqJ I a false t₁ t₂).p := (inferInstance : CharP (Fs ⟨a, ha⟩).K I.p)
  exact ⟨(Fs ⟨a, ha⟩).K, inferInstance, inferInstance, inferInstance, this, ⟨{
    f := F.deg
    n := (Fs ⟨a, ha⟩).n
    hf := hcardK
    hf1 := hFv.deg_pos
    Q := Q
    hV := hV
    hS := hS
    ρ := ρ
    hmem := hmem
    hsurj := hsurj
    U := U
    hU := hU
    hint := hint }⟩⟩

end GroupIso.W21CogenO
