import GroupIso.Classical.Alg.Cogen.W20.SymRep
import GroupIso.Classical.Alg.Cogen.W4.FieldSpec

/-!
# The natural coordinates of the field data and a classical witness

A helper for `W19CogenTy.twoTargetFacts_symOut` (`matrix:local-structural-input-its-construction`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSpO`. For the field data of a factor `i` (`W4Cogen.fieldData`) and a classical
witness `(F_s, Φ)`, the presented field `L` of the factor is isomorphic to its defining field `K_i`
through the field map `τ` of `W4Cogen.witness_key`, and the natural representation `ρ_i` of the
field data is conjugate over `K_i` to the natural representation of the factor: there are mutually
inverse matrices `P`, `Q` with `P ρ_i(Φ g)^τ = g_i P` (`natRep_witness`).
-/

namespace GroupIso.W20CogenSpO

open Matrix GroupIso.Classical GroupIso.W4Cogen GroupIso.MatrixGroup

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- `|L| = p^f` for a valid presented field. -/
theorem natCard_field {F : FieldPres} (hF : F.Valid) : Nat.card F.K = F.p ^ F.deg := by
  rw [Nat.card_congr (FqLA.coord hF).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- **The natural coordinates and a classical witness.** -/
theorem natRep_witness (hI : I.Valid) {a : ℕ} (ha : a < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I a)).toPoly)] (Fs : Fin I.t → ClFactor I.p)
    (Φ : ClProd Fs →* I.grp) (hw : I.ClassicalWitness Fs Φ) :
    ∃ (τ : (coordField I.p (iPoly I a)).K →+* (Fs ⟨a, ha⟩).K)
      (P : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (iN I a)) (Fs ⟨a, ha⟩).K)
      (Q : Matrix (Fin (iN I a)) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K),
      Function.Bijective τ ∧ P * Q = 1 ∧ Q * P = 1 ∧
      ∀ g, P * ((natRep I hI ha (Φ g) : GL _ _) : Matrix _ _ _).map τ =
        ((ClProd.nat Fs ⟨a, ha⟩ g : GL _ _) : Matrix _ _ _) * P := by
  let _ : Algebra (ZMod I.p) (Fs ⟨a, ha⟩).K := ZMod.algebra (Fs ⟨a, ha⟩).K I.p
  obtain ⟨e, -, hint, hV, hn, hd, -, ℓ, τ, b, -, -, hbind, hkey⟩ := witness_key I hI hw ha
  let P : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (iN I a)) (Fs ⟨a, ha⟩).K :=
    Matrix.of fun i j => e (b j) i
  have hP : ∀ y, P *ᵥ (fun j => τ (presCoord (coordField I.p (iPoly I a)) (iN I a) (iE I a) y j)) = e y := by
    intro y
    funext i
    have := congrFun (hkey y) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  -- `P` is invertible: its columns are linearly independent and it is square
  let c : Fin (Fs ⟨a, ha⟩).n ≃ Fin (iN I a) := finCongr hn.symm
  let P' : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K := P.submatrix id c
  have hP'u : IsUnit P' := by
    rw [← Matrix.linearIndependent_col_iff_isUnit]
    have : (fun j => P'.col j) = (fun j => e (b j)) ∘ c := by
      funext j i; rfl
    rw [show P'.col = (fun j => e (b j)) ∘ c from this]
    exact hbind.comp _ c.injective
  have hP'd : IsUnit P'.det := (Matrix.isUnit_iff_isUnit_det _).1 hP'u
  let Q : Matrix (Fin (iN I a)) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K := P'⁻¹.submatrix c.symm id
  have hPP' : P = P'.submatrix id c.symm := by
    ext i j; simp [P']
  have hPQ : P * Q = 1 := by
    rw [hPP', Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hP'd]
    simp
  have hQP : Q * P = 1 := by
    rw [hPP', ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.nonsing_inv_mul _ hP'd]
    simp
  -- `τ` is bijective: `|L| = |K|`
  have hFv := field_valid I hI ha
  have hτb : Function.Bijective (τ : (coordField I.p (iPoly I a)).K →+* (Fs ⟨a, ha⟩).K) := by
    have hinj : Function.Injective (τ : (coordField I.p (iPoly I a)).K →+* (Fs ⟨a, ha⟩).K) := (τ : (coordField I.p (iPoly I a)).K →+* (Fs ⟨a, ha⟩).K).injective
    refine hinj.bijective_of_nat_card_le ?_
    have h1 : Nat.card (coordField I.p (iPoly I a)).K = I.p ^ (coordField I.p (iPoly I a)).deg := natCard_field hFv
    have h2 : Nat.card (Fin (I.d a) → ZMod I.p) = Nat.card (Fin (Fs ⟨a, ha⟩).n → (Fs ⟨a, ha⟩).K) :=
      Nat.card_congr e.toEquiv
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin (I.d a)),
      Fintype.card_fin, Nat.card_eq_fintype_card (α := Fin (Fs ⟨a, ha⟩).n), Fintype.card_fin, hd, ← hn,
      mul_comm, pow_mul] at h2
    have hn0 : iN I a ≠ 0 := by
      have := (hw.1 ⟨a, ha⟩).2.1
      rw [← hn] at this; omega
    have h3 := Nat.pow_left_injective hn0 h2
    rw [h1, h3]
  refine ⟨τ, P, Q, hτb, hPQ, hQP, fun g => ?_⟩
  -- the intertwining, column by column
  have hm : ∀ y : Fin (I.d a) → ZMod I.p,
      (((natRep I hI ha (Φ g) : GL (Fin (iN I a)) (coordField I.p (iPoly I a)).K) :
        Matrix (Fin (iN I a)) (Fin (iN I a)) (coordField I.p (iPoly I a)).K).map τ) *ᵥ
        (fun j => τ (presCoord (coordField I.p (iPoly I a)) (iN I a) (iE I a) y j)) =
      fun j => τ ((((natRep I hI ha (Φ g) : GL (Fin (iN I a)) (coordField I.p (iPoly I a)).K) :
        Matrix (Fin (iN I a)) (Fin (iN I a)) (coordField I.p (iPoly I a)).K) *ᵥ
          presCoord (coordField I.p (iPoly I a)) (iN I a) (iE I a) y) j) := by
    intro y
    funext j
    exact (RingHom.map_mulVec (τ : (coordField I.p (iPoly I a)).K →+* (Fs ⟨a, ha⟩).K) _ _ j).symm
  have hvec : ∀ y : Fin (I.d a) → ZMod I.p,
      (P * ((natRep I hI ha (Φ g) : GL (Fin (iN I a)) (coordField I.p (iPoly I a)).K) :
        Matrix (Fin (iN I a)) (Fin (iN I a)) (coordField I.p (iPoly I a)).K).map τ) *ᵥ
      (fun j => τ (presCoord (coordField I.p (iPoly I a)) (iN I a) (iE I a) y j)) =
      (((ClProd.nat Fs ⟨a, ha⟩ g : GL _ _) : Matrix _ _ (Fs ⟨a, ha⟩).K) * P) *ᵥ
        (fun j => τ (presCoord (coordField I.p (iPoly I a)) (iN I a) (iE I a) y j)) := by
    intro y
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, hm, natRep_mulVec, hP, hint]
  ext i j
  obtain ⟨y, hy⟩ := (coordOK I hI ha).bij.2 (Pi.single j 1)
  have h := congrFun (hvec y) i
  have hs : (fun k => τ (presCoord (coordField I.p (iPoly I a)) (iN I a) (iE I a) y k)) = Pi.single j 1 := by
    rw [show presCoord (coordField I.p (iPoly I a)) (iN I a) (iE I a) y = Pi.single j 1 from hy]
    funext k
    simp only [Pi.single_apply]
    split_ifs <;> simp
  rw [hs, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  exact h

end GroupIso.W20CogenSpO
