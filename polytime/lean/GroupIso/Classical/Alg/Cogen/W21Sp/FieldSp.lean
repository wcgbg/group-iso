import GroupIso.Classical.Alg.Cogen.W21Sp.Data
import GroupIso.Classical.Alg.Cogen.W16.TypeNat
import GroupIso.Classical.OddWhole.Sym.Basic

/-!
# The natural representation of a symplectic factor

A helper for `W19CogenTy.envCover0_symplectic` (`matrix:local-structural-input-its-construction`, `family:general-linear-symplectic-unitary-tensor-squares`), namespace
`GroupIso.W21CogenSp`:

* `stable_of_sympl`: a nondegenerate alternating form in dimension `n ≥ 64` is in the stable range
  (a symplectic basis gives a totally isotropic subspace of dimension `32`);
* `natRep_sp`: the natural representation `ρ` of the field data of a symplectic factor maps `D`
  onto the isometry group `Sp(B)` of a nondegenerate alternating form `B` in the stable range, and
  `n = 2m` with `m ≥ 32` (`W16Cogen.natRep_typed`);
* `dual_iso`: in characteristic two the dual of the natural module of such a factor is isomorphic
  over `F_p` to the natural module: an invertible `Q` with `Q R = R^* Q` (polar duality,
  `family:binary-images`).

All proved; no citation.
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.W4Cogen GroupIso.MatrixGroup

/-- **The stable range for a symplectic form**: a nondegenerate alternating form in dimension at
least `64` has a totally isotropic subspace of dimension `32`. -/
theorem stable_of_sympl {K : Type} [Field K] {n : ℕ} (B : Matrix (Fin n) (Fin n) K)
    (hB : (ClForm.symplectic B).Valid) (hn : 64 ≤ n) : (ClForm.symplectic B).Stable := by
  obtain ⟨hskew, hdiag, hdet⟩ := hB
  obtain ⟨m, Q, Q', hm, hQQ', hQ'Q, hQB⟩ := P6Sym.exists_sympl_change B hskew hdiag hdet
  refine ⟨hn, ?_⟩
  have h32 : 32 ≤ m := by omega
  let f : Fin 32 → Fin m ⊕ Fin m := fun k => Sum.inl ⟨k, by omega⟩
  have hf : Function.Injective f := by
    intro k l h
    simp only [f, Sum.inl.injEq, Fin.mk.injEq] at h
    exact Fin.ext h
  let Q₃ : Matrix (Fin n) (Fin 32) K := Q.submatrix id f
  refine ⟨LinearMap.range (Matrix.mulVecLin Q₃), ?_, ?_⟩
  · have hinj : Function.Injective (Matrix.mulVecLin Q₃) := by
      intro c c' h
      have e : ∀ c : Fin 32 → K, Q₃ *ᵥ c = Q *ᵥ (fun i => match i with
          | Sum.inl i => if h : (i : ℕ) < 32 then c ⟨i, h⟩ else 0
          | Sum.inr _ => 0) := by
        intro c
        funext r
        simp only [Q₃, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Fintype.sum_sum_type,
          mul_zero, Finset.sum_const_zero, add_zero, f]
        rw [← Finset.sum_subset (s₁ := Finset.univ.map ⟨fun k : Fin 32 => (⟨k, by omega⟩ : Fin m),
          fun k l h => Fin.ext (by simpa using congrArg Fin.val h)⟩) (Finset.subset_univ _)]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs with h
          · rfl
          · exact absurd k.2 h
        · intro i _ hi
          have : ¬ (i : ℕ) < 32 := by
            intro h
            exact hi (Finset.mem_map.2 ⟨⟨i, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [this]
      have h' : Q *ᵥ _ = Q *ᵥ _ := (e c).symm.trans (h.trans (e c'))
      have h'' := congrArg (fun v => Q' *ᵥ v) h'
      simp only [Matrix.mulVec_mulVec, hQ'Q, Matrix.one_mulVec] at h''
      funext k
      have := congrFun h'' (Sum.inl ⟨k, by omega⟩)
      simpa [k.2] using this
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  · rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
    simp only [Matrix.mulVecLin_apply]
    have h0 : Q₃ᵀ * B * Q₃ = 0 := by
      have e : Q₃ᵀ * B * Q₃ = (Qᵀ * B * Q).submatrix f f := by
        ext k l
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Q₃, id]
      rw [e, hQB]
      ext k l
      simp [f, P6Sym.J0]
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h0, Matrix.zero_mulVec,
      zero_dotProduct]

/-- **The natural representation of a symplectic factor** (`W16Cogen.natRep_typed`): onto the
isometry group of a nondegenerate alternating form in the stable range, `n = 2m`, `m ≥ 32`. -/
theorem natRep_sp (I : ReprRedInst) [Fact I.p.Prime] (hI : I.Valid) {a : ℕ} (ha : a < I.t)
    [Fact (Irreducible (coordField I.p (iPoly I a)).toPoly)]
    (hsp : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, W16Cogen.clKind (Fs ⟨a, ha⟩).form = .Sp) :
    ∃ B : Matrix (Fin (iN I a)) (Fin (iN I a)) (coordField I.p (iPoly I a)).K,
      (ClForm.symplectic B).Valid ∧ (ClForm.symplectic B).Stable ∧
      (∀ g, natRep I hI ha g ∈ spG B) ∧ (∀ h ∈ spG B, ∃ g, natRep I hI ha g = h) ∧
      ∃ m, iN I a = 2 * m ∧ 32 ≤ m := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  have htyped := W16Cogen.natRep_typed I hI ha hw
  rw [hsp Fs Φ hw ha] at htyped
  obtain ⟨B, hdet, hskew, hdiag, hset⟩ := htyped
  have hV : (ClForm.symplectic B).Valid := ⟨hskew, hdiag, hdet⟩
  have hn : 64 ≤ iN I a := by
    let _ : Algebra (ZMod I.p) (Fs ⟨a, ha⟩).K := ZMod.algebra (Fs ⟨a, ha⟩).K I.p
    obtain ⟨-, -, -, -, hn', -⟩ := witness_key I hI hw ha
    rw [hn']
    exact (hw.1 ⟨a, ha⟩).2.1
  have hmap : ∀ M : Matrix (Fin (iN I a)) (Fin (iN I a)) (coordField I.p (iPoly I a)).K,
      M.map (RingHom.id _) = M := fun M => by ext; rfl
  have hspG : ∀ h : GL (Fin (iN I a)) (coordField I.p (iPoly I a)).K, h ∈ spG B ↔
      h ∈ ((natRep I hI ha).range : Set (GL (Fin (iN I a)) (coordField I.p (iPoly I a)).K)) := by
    intro h
    rw [hset]
    change (((h : Matrix _ _ _).map (RingHom.id _))ᵀ * B * (h : Matrix _ _ _) = B) ↔ _
    rw [hmap]
    rfl
  obtain ⟨m, -, -, hm, -⟩ := P6Sym.exists_sympl_change B hskew hdiag hdet
  refine ⟨B, hV, stable_of_sympl B hV hn, fun g => (hspG _).2 ⟨g, rfl⟩,
    fun h hh => (hspG h).1 hh, m, hm.symm, by omega⟩

/-- **Polar duality over `F_p`** (`family:binary-images`): if coordinates `U`, `U'` carry the
`F_p`-matrices `R g`, `R' g` to `ρ g`, `ρ' g` over `L`, and an invertible `B` intertwines `ρ` and
`ρ'`, then some invertible `F_p`-matrix `Q` intertwines `R` and `R'`. -/
theorem dual_iso {p : ℕ} [Fact p.Prime] {L : Type} [Field L] [CharP L p] {n d : ℕ} {G : Type*}
    (R R' : G → Matrix (Fin d) (Fin d) (ZMod p)) (ρ ρ' : G → Matrix (Fin n) (Fin n) L)
    {U U' : Matrix (Fin n) (Fin d) L} (hU : CoordBij (p := p) U) (hU' : CoordBij (p := p) U')
    (hint : ∀ g, U * (R g).map cL = ρ g * U) (hint' : ∀ g, U' * (R' g).map cL = ρ' g * U')
    (B : Matrix (Fin n) (Fin n) L) (hB : IsUnit B.det) (hBρ : ∀ g, B * ρ g = ρ' g * B) :
    ∃ Q : Matrix (Fin d) (Fin d) (ZMod p), IsUnit Q.det ∧ ∀ g, Q * R g = R' g * Q := by
  classical
  let e := Equiv.ofBijective _ hU
  let e' := Equiv.ofBijective _ hU'
  have he : ∀ y, e y = U *ᵥ fun l => cL (y l) := fun y => rfl
  have he' : ∀ y, e' y = U' *ᵥ fun l => cL (y l) := fun y => rfl
  have hcL : ∀ (X : Matrix (Fin d) (Fin d) (ZMod p)) (y : Fin d → ZMod p),
      (fun l => cL (p := p) (L := L) ((X *ᵥ y) l)) = X.map cL *ᵥ fun l => cL (y l) :=
    fun X y => funext fun l => RingHom.map_mulVec _ _ _ _
  have heR : ∀ g y, e (R g *ᵥ y) = ρ g *ᵥ e y := by
    intro g y
    rw [he, he, hcL, Matrix.mulVec_mulVec, hint, ← Matrix.mulVec_mulVec]
  have heR' : ∀ g y, e' (R' g *ᵥ y) = ρ' g *ᵥ e' y := by
    intro g y
    rw [he', he', hcL, Matrix.mulVec_mulVec, hint', ← Matrix.mulVec_mulVec]
  have eadd : ∀ y z, e (y + z) = e y + e z := fun y z => by
    rw [he, he, he, ← Matrix.mulVec_add]; congr 1; funext l; simp
  have eadd' : ∀ y z, e' (y + z) = e' y + e' z := fun y z => by
    rw [he', he', he', ← Matrix.mulVec_add]; congr 1; funext l; simp
  let φ : (Fin d → ZMod p) →+ (Fin d → ZMod p) :=
    { toFun := fun y => e'.symm (B *ᵥ e y)
      map_zero' := by
        apply e'.injective
        rw [Equiv.apply_symm_apply]
        have h0 : e 0 = 0 := by
          rw [he]
          have : (fun l => cL (p := p) (L := L) ((0 : Fin d → ZMod p) l)) = 0 := funext fun l => map_zero _
          rw [this, Matrix.mulVec_zero]
        have h0' : e' 0 = 0 := by
          rw [he']
          have : (fun l => cL (p := p) (L := L) ((0 : Fin d → ZMod p) l)) = 0 := funext fun l => map_zero _
          rw [this, Matrix.mulVec_zero]
        rw [h0, h0', Matrix.mulVec_zero]
      map_add' := fun y z => by
        apply e'.injective
        rw [Equiv.apply_symm_apply, eadd', Equiv.apply_symm_apply, Equiv.apply_symm_apply, eadd,
          Matrix.mulVec_add] }
  have hφ : ∀ g y, φ (R g *ᵥ y) = R' g *ᵥ φ y := by
    intro g y
    apply e'.injective
    change e' (e'.symm (B *ᵥ e (R g *ᵥ y))) = e' (R' g *ᵥ e'.symm (B *ᵥ e y))
    rw [Equiv.apply_symm_apply, heR', Equiv.apply_symm_apply, heR, Matrix.mulVec_mulVec, hBρ,
      ← Matrix.mulVec_mulVec]
  have hφinj : Function.Injective φ := by
    intro y z h
    have h1 : B *ᵥ e y = B *ᵥ e z := e'.symm.injective h
    have h2 := congrArg (fun v => B⁻¹ *ᵥ v) h1
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec] at h2
    exact e.injective h2
  let Q := LinearMap.toMatrix' (φ.toZModLinearMap p)
  have hQ : ∀ y, Q *ᵥ y = φ y := fun y => by
    rw [show Q *ᵥ y = Matrix.toLin' Q y from rfl, Matrix.toLin'_toMatrix']
    rfl
  refine ⟨Q, ?_, fun g => ?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro y z h
    rw [hQ, hQ] at h
    exact hφinj h
  · refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hQ, hQ, hφ]

end GroupIso.W21CogenSp
