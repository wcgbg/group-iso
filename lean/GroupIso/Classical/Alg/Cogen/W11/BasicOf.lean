import GroupIso.Classical.Alg.Cogen.W5.OddAlg
import GroupIso.Classical.OddWhole.External

/-!
# The input modules are basic modules of their own factors

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`), namespace `GroupIso.W11Cogen`.
`W5Cogen.isBasicRep_natGL` and `W5Cogen.isBasicRep_mapGL` record that the input modules (over
`F_p`, and over the presented prime field) are basic modules (`IsBasicRep`); their proofs show more:
they are basic modules of the factor they belong to (`IsBasicOf`), which is what
`family:product-cocycles` in the form `odd_whole_hom_external` needs. The proofs below are those
of the cited lemmas, with the conclusion `IsBasicOf`.
-/

namespace GroupIso.W11Cogen

open Matrix GroupIso.Classical GroupIso.Classical.W5Cogen

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The `i`-th input module over `F_p` is a basic module of the factor `i`. -/
theorem isBasicOf_natGL {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) {i : ℕ} (hi : i < I.t) :
    IsBasicOf Fs ⟨i, hi⟩ ((I.natGL i).comp Φ) := by
  obtain ⟨-, -, -, ψ, hψ⟩ := hw
  let e : ZMod I.p →+* (Fs ⟨i, hi⟩).K := ZMod.castHom (dvd_refl _) _
  let _ : Module (ZMod I.p) (Fin (Fs ⟨i, hi⟩).n → (Fs ⟨i, hi⟩).K) := Module.compHom _ e
  have hsm : ∀ (c : ZMod I.p) (w : Fin (Fs ⟨i, hi⟩).n → (Fs ⟨i, hi⟩).K), c • w = e c • w :=
    fun _ _ => rfl
  have hlin : ∀ (c : ZMod I.p) (v : Fin (I.d i) → ZMod I.p),
      (ψ ⟨i, hi⟩).symm (c • v) = c • (ψ ⟨i, hi⟩).symm v := by
    intro c v
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ZMod I.p) = c := ⟨c.val, ZMod.natCast_zmod_val c⟩
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, hsm, map_natCast]
    funext k
    simp [nsmul_eq_mul]
  let ζ : (Fin (I.d i) → ZMod I.p) ≃ₗ[ZMod I.p] (Fin (Fs ⟨i, hi⟩).n → (Fs ⟨i, hi⟩).K) :=
    { toFun := (ψ ⟨i, hi⟩).symm
      invFun := ψ ⟨i, hi⟩
      map_add' := map_add _
      map_smul' := hlin
      left_inv := (ψ ⟨i, hi⟩).apply_symm_apply
      right_inv := (ψ ⟨i, hi⟩).symm_apply_apply }
  refine ⟨e, 0, false, (Pi.basisFun (ZMod I.p) (Fin (I.d i))).map ζ, fun g c => ?_⟩
  have hsum : ∀ c : Fin (I.d i) → ZMod I.p,
      ∑ k, c k • ((Pi.basisFun (ZMod I.p) (Fin (I.d i))).map ζ) k = ζ c := by
    intro c
    simp only [Module.Basis.map_apply, Pi.basisFun_apply, ← map_smul, ← map_sum]
    congr 1
    conv_rhs => rw [pi_eq_sum_univ c]
    refine Finset.sum_congr rfl fun k _ => ?_
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [hsum, hsum, W4OddR.twistDualHom_zero_false]
  have h := hψ g ⟨i, hi⟩ ((ψ ⟨i, hi⟩).symm c)
  rw [(ψ ⟨i, hi⟩).apply_symm_apply] at h
  change (ψ ⟨i, hi⟩).symm ((((I.natGL i (Φ g)) : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ c) = _
  rw [natGL_apply' I hi, h, (ψ ⟨i, hi⟩).symm_apply_apply]
  rfl

/-- A tensor factor over `F_p` is a basic module of its factor. -/
theorem isBasicOf_facRep {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) {f : Factor} (hf : f.idx < I.t) :
    IsBasicOf Fs ⟨f.idx, hf⟩ ((facRep I f).comp Φ) := by
  unfold facRep
  split
  · rw [MonoidHom.comp_assoc]
    exact P6Ext.isBasicOf_dual (isBasicOf_natGL I hw hf)
  · exact isBasicOf_natGL I hw hf

/-- A basic module over `F_p` remains basic over the presented prime field. -/
theorem isBasicOf_mapGL {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) {a : ℕ} {i : Fin t}
    (ρ : ClProd Fs →* GL (Fin a) (ZMod p)) (h : IsBasicOf Fs i ρ) :
    IsBasicOf Fs i ((mapGL a).comp ρ) := by
  obtain ⟨e, r, dual, b, hb⟩ := h
  let e' : (FieldPres.prime p).K →+* (Fs i).K := e.comp (MTC.toFp p)
  let m0 : Module (ZMod p) (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
  let m1 : Module (FieldPres.prime p).K (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e'
  have hsm : ∀ (c : ZMod p) (x : Fin (Fs i).n → (Fs i).K), ιPEquiv p c • x = c • x := by
    intro c x
    change e (MTC.toFp p (ιP p c)) • x = e c • x
    rw [toFp_ιP]
  refine ⟨e', r, dual, b.mapCoeffs (ιPEquiv p) hsm, fun g c => ?_⟩
  obtain ⟨c0, rfl⟩ : ∃ c0 : Fin a → ZMod p, (fun k => ιP p (c0 k)) = c :=
    ⟨fun k => (ιP_surjective (c k)).choose, funext fun k => (ιP_surjective (c k)).choose_spec⟩
  have hmv : ((mapGL a (ρ g) : GL _ _) : Matrix _ _ _) *ᵥ (fun k => ιP p (c0 k)) =
      fun k => ιP p ((((ρ g : GL _ _) : Matrix (Fin a) (Fin a) (ZMod p)) *ᵥ c0) k) := by
    rw [mapGL_val]
    funext k
    simp [Matrix.mulVec, dotProduct, map_sum]
  simp only [MonoidHom.comp_apply, Module.Basis.coe_mapCoeffs]
  rw [hmv]
  have h1 : ∀ z : ZMod p, ∀ x : Fin (Fs i).n → (Fs i).K, ιP p z • x = z • x := hsm
  simp only [h1]
  exact hb g c0

/-- The first basic module of a component with a first factor `f`. -/
theorem isBasicOf_shapeRho1 {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (f : Factor) (c : Component) (hf : f.idx < I.t) :
    IsBasicOf Fs ⟨f.idx, hf⟩ ((shapeRho1 I (f :: c)).comp Φ) := by
  rw [shapeRho1, MonoidHom.comp_assoc]
  exact isBasicOf_mapGL Fs _ (isBasicOf_facRep I hw hf)

/-- The second basic module of a component with a second factor `f'`. -/
theorem isBasicOf_shapeRho2 {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (f f' : Factor) (c : Component) (hf : f'.idx < I.t) :
    IsBasicOf Fs ⟨f'.idx, hf⟩ ((shapeRho2 I (f :: f' :: c)).comp Φ) := by
  have h : shapeRho2 I (f :: f' :: c) = (mapGL _).comp (facRep I f') := by
    ext g : 1
    simp only [shapeRho2, compX, MonoidHom.comp_apply]
    rfl
  have h2 := isBasicOf_mapGL Fs _ (isBasicOf_facRep I hw hf)
  rw [← MonoidHom.comp_assoc, ← h] at h2
  exact h2

end GroupIso.W11Cogen
