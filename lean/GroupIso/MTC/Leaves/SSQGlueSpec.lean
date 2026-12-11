import GroupIso.MTC.Leaves.SSQGlue
import GroupIso.MTC.Leaves.QuotCoords

/-!
# The semisimple step of `lem:semisimple-quotient`: correctness of the coordinates and lifts

`lem:semisimple-quotient`. For a valid instance `x` and the quotient map `π` of `F` in
coordinates (`QuotOK x Q`):

* `sum_cE_fpCoef`, `decT_piOf`: `fpCoef` and `piOf` compute the coordinates of `θ^k z` in the
  `F_p`-basis `c_s = θ^m b_j` of `F`, and `π(θ^k z)`.
* `decPair_liftL`, `liftT_spec`: `liftT` lifts an element of `∏_j Mat(a_j, K_j)` to `F`.
-/

namespace GroupIso.MTC.Leaves

open Matrix GroupIso.FqLA

/-! ### Lists -/

theorem decMat_transF {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (A : FMat) :
    decMat dec n n (transF n A) = (decMat dec n n A)ᵀ := by
  ext r c
  simp only [decMat, transF, Matrix.transpose_apply, getD_range_map _ _ _ r.isLt,
    getD_range_map _ _ _ c.isLt]

theorem decPair_starPairL {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (b : FPair) :
    decPair dec n (starPairL n b) = estar n K (decPair dec n b) := by
  simp only [starPairL, decPair, decMat_transF, estar_apply]

section SSQ

variable {x : SSQInst} (hF : x.field.Valid)

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly x.field)

/-- The `F_p`-basis element `c_s = θ^m b_j` of `F`, `s = j f + m`. -/
noncomputable def cE (x : SSQInst) (s : ℕ) : E x.n x.field.K :=
  AdjoinRoot.root x.field.toPoly ^ (s % x.field.deg) •
    decPair x.field.dec x.n (x.basis.getD (s / x.field.deg) ([], []))

theorem div_mod_lt {s L f : ℕ} (hs : s < L * f) : s / f < L ∧ s % f < f := by
  have hf : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · simp [h] at hs
    · exact h
  exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hs), Nat.mod_lt _ hf⟩

include hF in
/-- The listed matrix of the `s`-th element of `restrictBasis` is `ι(c_s)`. -/
theorem decMat_restrictBasis {s : ℕ} (hs : s < x.basis.length * x.field.deg) :
    decMat (decFp x.field.p) (x.n * x.field.deg + x.n * x.field.deg)
        (x.n * x.field.deg + x.n * x.field.deg)
        ((restrictBasis x.field x.n x.basis).getD s []) = iotaE hF (cE x s) := by
  obtain ⟨h1, h2⟩ := div_mod_lt hs
  have := getD_restrictBasis x.field x.n x.basis h1 h2
  rw [Nat.div_add_mod'] at this
  rw [this, decMat_restrictPair hF]
  rfl

variable (hv : x.ValidOver x.field.dec x.field.p x.field.deg)

include hv in
theorem decPair_basis_mem (i : ℕ) :
    decPair x.field.dec x.n (x.basis.getD i ([], [])) ∈ x.F x.field.dec := by
  by_cases hi : i < x.basis.length
  · have h := hv.basis_span ▸ Submodule.subset_span (R := x.field.K)
      (s := Set.range fun j : Fin x.basis.length => decPair x.field.dec x.n x.basis[j])
      ⟨⟨i, hi⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ hi]
    exact h
  · rw [List.getD_eq_default _ _ (not_lt.1 hi)]
    have : decPair x.field.dec x.n (([], []) : FPair) = 0 := by
      ext <;> simp [decPair, decMat]
    rw [this]
    exact (x.F x.field.dec).zero_mem

include hv in
theorem cE_mem (s : ℕ) : cE x s ∈ x.F x.field.dec :=
  Subalgebra.smul_mem _ (decPair_basis_mem hv _) _

include hF hv in
/-- **The elements `c_s` span `F` over `F_p`.** -/
theorem exists_sum_cE {y : E x.n x.field.K} (hy : y ∈ x.F x.field.dec) :
    ∃ c : Fin (restrictBasis x.field x.n x.basis).length → ZMod x.field.p,
      ∑ s, c s • cE x s = y := by
  have hyE := (mem_toAlgInst_E hF hv).2 ⟨y, hy, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (restrictBasis x.field x.n x.basis).length → ZMod x.field.p,
      ∑ s, c s • decMat (decFp x.field.p) (x.n * x.field.deg + x.n * x.field.deg)
        (x.n * x.field.deg + x.n * x.field.deg) ((restrictBasis x.field x.n x.basis).getD s []) =
        iotaE hF y := (algE_mem_iff (toAlgInst x) _).1 hyE
  refine ⟨c, iotaE_injective hF ?_⟩
  rw [← iotaLin_apply, map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) hc
  have hs : (s : ℕ) < x.basis.length * x.field.deg := by
    have := s.isLt; have h := length_restrictBasis x.field x.n x.basis; omega
  rw [map_smul, iotaLin_apply, decMat_restrictBasis hF hs]

include hF hv in
/-- **`fpCoef` computes the coordinates of `θ^k z`** in the `F_p`-basis `c_s` of `F`. -/
theorem sum_cE_fpCoef {zl : FPair} (hz : decPair x.field.dec x.n zl ∈ x.F x.field.dec) (k : ℕ) :
    ∑ s : Fin (restrictBasis x.field x.n x.basis).length,
      (fpCoef x.field x.n x.basis zl k).getD s 0 • cE x s = θ ^ k • decPair x.field.dec x.n zl ∧
    (fpCoef x.field x.n x.basis zl k).length = (restrictBasis x.field x.n x.basis).length := by
  have := Fact.mk hF.prime
  have hmem : θ ^ k • decPair x.field.dec x.n zl ∈ x.F x.field.dec := Subalgebra.smul_mem _ hz _
  have hE := (mem_toAlgInst_E hF hv).2 ⟨_, hmem, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (restrictBasis x.field x.n x.basis).length → ZMod x.field.p,
      ∑ s, c s • decMat (decFp x.field.p) (x.n * x.field.deg + x.n * x.field.deg)
        (x.n * x.field.deg + x.n * x.field.deg) ((restrictBasis x.field x.n x.basis).getD s []) =
        iotaE hF (θ ^ k • decPair x.field.dec x.n zl) := (algE_mem_iff (toAlgInst x) _).1 hE
  have hX : decMat (decFp x.field.p) (x.n * x.field.deg + x.n * x.field.deg)
      (x.n * x.field.deg + x.n * x.field.deg) (restrictPair x.field x.n zl k) =
      iotaE hF (θ ^ k • decPair x.field.dec x.n zl) := decMat_restrictPair hF zl k
  obtain ⟨ys, hys⟩ := eqSolve_isSome c ((spanEqs_iff _ _ _ c).2 (hc.trans hX.symm))
  obtain ⟨heqs, hwf⟩ := eqSolve_some hys
  have h2 := ((spanEqs_iff _ _ _ _).1 heqs).trans hX
  have hf : fpCoef x.field x.n x.basis zl k = coeffs ys := by
    simp only [fpCoef, hys, Option.getD_some]
  refine ⟨iotaE_injective hF ?_, by rw [hf]; simp [coeffs, hwf.1]⟩
  rw [← h2, ← iotaLin_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (s : ℕ) < x.basis.length * x.field.deg := by
    have := s.isLt; have h := length_restrictBasis x.field x.n x.basis; omega
  rw [map_nsmul, iotaLin_apply, ← decMat_restrictBasis hF hs, ← Nat.cast_smul_eq_nsmul (ZMod x.field.p),
    hf, coeffs, getD_map_eq ys _ [] 0 rfl]
  rfl

/-- The image condition of `QuotOK`: `π(c_s) = π(θ^k b_i)` is the listed image at `s`. -/
theorem pi_cE {Q : AlgInst.QuotOut} {π : E x.n x.field.K →+ Q.Target x.field.p}
    (himg : ∀ i < x.basis.length, ∀ k < x.field.deg,
      π (θ ^ k • decPair x.field.dec x.n (x.basis.getD i ([], []))) =
        Q.image x.field.p (i * x.field.deg + k))
    {s : ℕ} (hs : s < x.basis.length * x.field.deg) : π (cE x s) = Q.image x.field.p s := by
  obtain ⟨h1, h2⟩ := div_mod_lt hs
  have := himg _ h1 _ h2
  rwa [Nat.div_add_mod'] at this

theorem pi_sum_cE {Q : AlgInst.QuotOut} {π : E x.n x.field.K →+ Q.Target x.field.p}
    (himg : ∀ i < x.basis.length, ∀ k < x.field.deg,
      π (θ ^ k • decPair x.field.dec x.n (x.basis.getD i ([], []))) =
        Q.image x.field.p (i * x.field.deg + k))
    {L : ℕ} (hL : L = x.basis.length * x.field.deg) (c : ℕ → ℕ) :
    π (∑ s : Fin L, c s • cE x s) = ∑ s : Fin L, c s • Q.image x.field.p s := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_nsmul, pi_cE himg (hL ▸ s.isLt)]

variable {Q : AlgInst.QuotOut} (hfield : ∀ j, (Q.field x.field.p j).Valid)
  (hQlen : Q.2.2.length = x.basis.length * x.field.deg)
  (hwf : ∀ img ∈ Q.2.2, ∀ j : Fin Q.t, ∀ row ∈ img.getD j [], ∀ e ∈ row,
    e.length ≤ (Q.field x.field.p j).deg)
  {π : E x.n x.field.K →+ Q.Target x.field.p}
  (himg : ∀ i < x.basis.length, ∀ k < x.field.deg,
    π (AdjoinRoot.root x.field.toPoly ^ k • decPair x.field.dec x.n (x.basis.getD i ([], []))) =
      Q.image x.field.p (i * x.field.deg + k))

include hF hv hfield hQlen hwf himg in
/-- **`piOf` computes `π(θ^k z)`**, for `z ∈ F`. -/
theorem decT_piOf {zl : FPair} (hz : decPair x.field.dec x.n zl ∈ x.F x.field.dec) (k : ℕ) :
    QO.decT Q x.field.p (piOf x.field x.n x.basis Q zl k) =
      π (θ ^ k • decPair x.field.dec x.n zl) := by
  obtain ⟨hsum, hlen⟩ := sum_cE_fpCoef hF hv hz k
  have hL := length_restrictBasis x.field x.n x.basis
  rw [← hsum, pi_sum_cE himg hL (fun s => (fpCoef x.field x.n x.basis zl k).getD s 0)]
  funext j
  simp only [QO.decT, piOf]
  rw [getD_range_map _ _ _ (show (j : ℕ) < Q.1.length from j.isLt),
    QO.decMat_cornerP hfield hwf _ (hlen.trans (hL.trans hQlen.symm)) j, Finset.sum_apply,
    sum_fin_eq_sum_range (hQlen.trans hL.symm)
      (fun s => (fpCoef x.field x.n x.basis zl k).getD s 0 • Q.image x.field.p s j)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rfl

include hF in
/-- The `F_q`-pair of matrices `c_s`, componentwise from `shiftedL`. -/
theorem decMat_shiftedL (sel : FPair → FMat)
    (hsel : ∀ b : FPair, sel b = b.1 ∨ sel b = b.2) (s : ℕ) :
    decMat x.field.dec x.n x.n ((shiftedL x.field x.basis sel).getD s []) =
      θ ^ (s % x.field.deg) • decMat x.field.dec x.n x.n (sel (x.basis.getD (s / x.field.deg)
        ([], []))) := by
  have hd := hF.deg_pos
  by_cases hs : s < x.basis.length * x.field.deg
  · obtain ⟨h1, h2⟩ := div_mod_lt hs
    have := getD_flatMap_range x.field.deg (fun b k => shiftMat k (sel b)) ([], []) [] x.basis
      _ _ h1 h2
    rw [Nat.div_add_mod'] at this
    rw [shiftedL, this, decMat_shiftMat]
  · have h1 : x.basis.length ≤ s / x.field.deg := by
      rw [Nat.le_div_iff_mul_le hd]; omega
    rw [List.getD_eq_default _ _ (by rw [shiftedL, List.length_flatMap]; simp; omega),
      List.getD_eq_default _ _ h1]
    rcases hsel ([], []) with h | h <;> rw [h] <;> ext <;> simp [decMat]

include hF hv in
/-- **`liftL` forms `Σ_s y_s c_s`.** -/
theorem decPair_liftL (y : List ℕ) :
    decPair x.field.dec x.n (liftL x.field x.n x.basis y) =
      ∑ s : Fin y.length, y.getD s 0 • cE x s := by
  have hlen : ∀ (sel : FPair → FMat), (∀ b : FPair, sel b = b.1 ∨ sel b = b.2) →
      ∀ M ∈ shiftedL x.field x.basis sel, ∀ row ∈ M, ∀ e ∈ row,
        e.length ≤ x.field.deg + x.field.deg := by
    intro sel hsel M hM row hrow e he
    simp only [shiftedL, List.mem_flatMap, List.mem_map, List.mem_range] at hM
    obtain ⟨b, hb, k, hk, rfl⟩ := hM
    simp only [shiftMat, shiftVec, List.mem_map] at hrow
    obtain ⟨r, hr, rfl⟩ := hrow
    simp only [List.mem_map] at he
    obtain ⟨e', he', rfl⟩ := he
    have hwfb : WellFormedMat x.field.p x.field.deg x.n x.n (sel b) := by
      rcases hsel b with h | h <;> rw [h]
      · exact hv.wf _ (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inl
          (List.mem_append.2 (Or.inr (List.mem_map_of_mem hb)))))))
      · exact hv.wf _ (List.mem_append.2 (Or.inl (List.mem_append.2 (Or.inr
          (List.mem_map_of_mem hb)))))
    have := ((hwfb.2 r hr).2 e' he').1
    simp only [List.length_append, List.length_replicate]
    omega
  have h1 := decMat_lcMat hF (d := x.field.deg + x.field.deg) (a := x.n) (b := x.n) y
    _ (hlen Prod.fst (fun _ => Or.inl rfl))
  have h2 := decMat_lcMat hF (d := x.field.deg + x.field.deg) (a := x.n) (b := x.n) y
    _ (hlen Prod.snd (fun _ => Or.inr rfl))
  refine Prod.ext ?_ ?_
  · simp only [decPair, liftL] at h1 ⊢
    rw [h1, Prod.fst_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.cast_smul_eq_nsmul, decMat_shiftedL hF Prod.fst (fun _ => Or.inl rfl)]
    rfl
  · simp only [decPair, liftL] at h2 ⊢
    rw [h2, Prod.snd_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.cast_smul_eq_nsmul, decMat_shiftedL hF Prod.snd (fun _ => Or.inr rfl)]
    rfl

include hF hv hfield hQlen himg in
/-- **`liftT` lifts to `F`**: for any `w`, `liftT w ∈ F` and `π(liftT w) = w`, when the listed
images span `∏_j Mat(a_j, K_j)` additively. -/
theorem liftT_spec (hspan : ∀ z : Q.Target x.field.p, ∃ c : Fin Q.2.2.length → ℕ,
      ∑ l, c l • Q.image x.field.p l = z) (w : List FMat) :
    decPair x.field.dec x.n (liftT x.field x.n x.basis Q w) ∈ x.F x.field.dec ∧
      π (decPair x.field.dec x.n (liftT x.field x.n x.basis Q w)) = QO.decT Q x.field.p w := by
  have := Fact.mk hF.prime
  obtain ⟨c, hc⟩ := hspan (QO.decT Q x.field.p w)
  obtain ⟨d, hd⟩ := eqSolve_isSome (fun l => (c l : ZMod x.field.p))
    ((QO.liftEqs_iff hfield w c).2 hc)
  obtain ⟨hdeqs, hdwf⟩ := eqSolve_some hd
  have hdsum := (QO.liftEqs_iff hfield w (fun l => (d.getD l []).headD 0)).1 hdeqs
  have hlt : liftT x.field x.n x.basis Q w = liftL x.field x.n x.basis (coeffs d) := by
    simp only [liftT, hd, Option.getD_some]
  have hcl : (coeffs d).length = x.basis.length * x.field.deg := by
    simp [coeffs, hdwf.1, hQlen]
  rw [hlt, decPair_liftL hF hv]
  refine ⟨Subalgebra.sum_mem _ fun s _ => nsmul_mem (cE_mem hv _) _, ?_⟩
  rw [pi_sum_cE himg hcl (fun s => (coeffs d).getD s 0), ← hdsum,
    sum_fin_eq_sum_range (hcl.trans hQlen.symm) (fun s => (coeffs d).getD s 0 • Q.image x.field.p s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeffs, getD_map_eq d _ [] 0 rfl]

end SSQ

/-! ### The involution and units of `F` -/

theorem exists_units_of_inv {R : Type*} [Ring R] {a b : R} (hab : a * b = 1) (hba : b * a = 1) :
    ∃ w : Rˣ, (w : R) = a ∧ ((w⁻¹ : Rˣ) : R) = b :=
  ⟨⟨a, b, hab, hba⟩, rfl, rfl⟩

section Units

variable {x : SSQInst} (hv : x.ValidOver x.field.dec x.field.p x.field.deg) {Q : AlgInst.QuotOut}
  {π : E x.n x.field.K →+ Q.Target x.field.p} (hπ1 : π 1 = 1)
  (hmul : ∀ y ∈ x.F x.field.dec, ∀ z ∈ x.F x.field.dec, π (y * z) = π y * π z)
  (hsurj : ∀ w, ∃ y ∈ x.F x.field.dec, π y = w)
  (hker : ∀ y ∈ x.F x.field.dec, (π y = 0 ↔ y ∈ x.J x.field.dec))

include hπ1 hmul hsurj hker in
/-- **The involution induced on `F/J`** (`lem:semisimple-quotient`): `τ(π y) = π(y^*)`. -/
theorem exists_tau : ∃ τ : Q.Target x.field.p →+ Q.Target x.field.p, τ 1 = 1 ∧
    (∀ y z, τ (y * z) = τ z * τ y) ∧ (∀ y, τ (τ y) = y) ∧
    ∀ y ∈ x.F x.field.dec, τ (π y) = π (estar x.n x.field.K y) := by
  choose s hsF hsπ using hsurj
  have key : ∀ y ∈ x.F x.field.dec, π (estar x.n x.field.K (s (π y))) =
      π (estar x.n x.field.K y) := by
    intro y hy
    have h1 : s (π y) - y ∈ x.J x.field.dec :=
      (hker _ (sub_mem (hsF _) hy)).1 (by rw [map_sub, hsπ, sub_self])
    have h2 : estar x.n x.field.K (s (π y) - y) ∈ x.J x.field.dec := estar_mem_radF h1
    have h3 := (hker _ (radF_le_FAlg h2)).2 h2
    rwa [KInvolution.map_sub, map_sub, sub_eq_zero] at h3
  have hz : π 0 = 0 := map_zero π
  let τ : Q.Target x.field.p →+ Q.Target x.field.p :=
    { toFun := fun z => π (estar x.n x.field.K (s z))
      map_zero' := by
        show π (estar x.n x.field.K (s 0)) = 0
        rw [← hz, key 0 (x.F x.field.dec).zero_mem, KInvolution.map_zero]
      map_add' := fun z z' => by
        show π (estar x.n x.field.K (s (z + z'))) = π (estar x.n x.field.K (s z)) +
          π (estar x.n x.field.K (s z'))
        rw [show z + z' = π (s z + s z') by rw [map_add, hsπ, hsπ],
          key _ (add_mem (hsF _) (hsF _)), KInvolution.map_add, map_add] }
  have hτ : ∀ z, τ z = π (estar x.n x.field.K (s z)) := fun _ => rfl
  refine ⟨τ, ?_, fun z z' => ?_, fun z => ?_, fun y hy => ?_⟩
  · rw [hτ, ← hπ1, key 1 (x.F x.field.dec).one_mem, KInvolution.map_one]
  · rw [hτ, hτ, hτ, show z * z' = π (s z * s z') by rw [hmul _ (hsF _) _ (hsF _), hsπ, hsπ],
      key _ ((x.F x.field.dec).mul_mem (hsF _) (hsF _)), KInvolution.map_mul,
      hmul _ (estar_mem_FAlg (hsF _)) _ (estar_mem_FAlg (hsF _))]
  · rw [hτ, hτ, key _ (estar_mem_FAlg (hsF _)), KInvolution.invol, hsπ]
  · rw [hτ, key y hy]

omit hv in
/-- The inverse of an element of `F` that is a unit of `E` lies in `F`. -/
theorem inv_mem_F (hF : x.field.Valid) {u : (E x.n x.field.K)ˣ} (hu : (u : E x.n x.field.K) ∈
    x.F x.field.dec) : ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ x.F x.field.dec := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  let A := x.F x.field.dec
  let φ : A →ₗ[x.field.K] A := LinearMap.mulLeft x.field.K ⟨u, hu⟩
  have hinj : Function.Injective φ := by
    intro a b hab
    have h := congrArg (fun c : A => ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) * (c : E x.n x.field.K)) hab
    simp only [φ, LinearMap.mulLeft_apply, Subalgebra.coe_mul, ← mul_assoc, Units.inv_mul,
      one_mul] at h
    exact Subtype.ext h
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
  have h1 : (u : E x.n x.field.K) * a = 1 := congrArg Subtype.val ha
  have : ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) = a := by
    calc ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K)
        = ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) * (u * a) := by rw [h1, mul_one]
      _ = a := by rw [← mul_assoc, Units.inv_mul, one_mul]
  rw [this]
  exact a.2

include hπ1 hmul hsurj hker in
/-- An element of `F` whose image is a unit is a unit of `E` with inverse in `F` (`J` is
nilpotent). -/
theorem unit_of_pi {y : E x.n x.field.K} (hy : y ∈ x.F x.field.dec) (hu : IsUnit (π y)) :
    ∃ u : (E x.n x.field.K)ˣ, (u : E x.n x.field.K) = y ∧
      ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ x.F x.field.dec := by
  obtain ⟨v, hv'⟩ := hu
  obtain ⟨z, hzF, hz⟩ := hsurj (↑v⁻¹ : Q.Target x.field.p)
  have hr : y * z - 1 ∈ x.J x.field.dec := (hker _ (sub_mem ((x.F x.field.dec).mul_mem hy hzF)
    (x.F x.field.dec).one_mem)).1 (by rw [map_sub, hmul _ hy _ hzF, hπ1, ← hv', hz,
      Units.mul_inv, sub_self])
  have hl : z * y - 1 ∈ x.J x.field.dec := (hker _ (sub_mem ((x.F x.field.dec).mul_mem hzF hy)
    (x.F x.field.dec).one_mem)).1 (by rw [map_sub, hmul _ hzF _ hy, hπ1, ← hv', hz,
      Units.inv_mul, sub_self])
  obtain ⟨u1, hu1, hu1F⟩ := radF_unit hr
  obtain ⟨u2, hu2, hu2F⟩ := radF_unit hl
  rw [add_sub_cancel] at hu1 hu2
  -- right inverse `z u1⁻¹`, left inverse `u2⁻¹ z`
  have hR : y * (z * ↑u1⁻¹) = 1 := by rw [← mul_assoc, ← hu1, Units.mul_inv]
  have hL : (↑u2⁻¹ * z) * y = 1 := by rw [mul_assoc, ← hu2, Units.inv_mul]
  have hLR : (↑u2⁻¹ * z : E x.n x.field.K) = z * ↑u1⁻¹ := by
    calc (↑u2⁻¹ * z : E x.n x.field.K) = (↑u2⁻¹ * z) * (y * (z * ↑u1⁻¹)) := by rw [hR, mul_one]
      _ = ((↑u2⁻¹ * z) * y) * (z * ↑u1⁻¹) := by simp only [mul_assoc]
      _ = z * ↑u1⁻¹ := by rw [hL, one_mul]
  have hRL : (z * ↑u1⁻¹ : E x.n x.field.K) * y = 1 := by rw [← hLR, hL]
  obtain ⟨w, hw, hwinv⟩ := exists_units_of_inv hR hRL
  refine ⟨w, hw, ?_⟩
  rw [hwinv]
  exact (x.F x.field.dec).mul_mem hzF hu1F

omit hv in
include hπ1 hmul in
/-- The image of a unit of `E` lying in `F` is a unit. -/
theorem isUnit_pi (hF : x.field.Valid) {u : (E x.n x.field.K)ˣ}
    (hu : (u : E x.n x.field.K) ∈ x.F x.field.dec) : IsUnit (π u) := by
  have hi := inv_mem_F hF hu
  obtain ⟨w, hw, -⟩ := exists_units_of_inv (R := Q.Target x.field.p) (a := π u)
    (b := π ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K))
    (by rw [← hmul _ hu _ hi, Units.mul_inv, hπ1]) (by rw [← hmul _ hi _ hu, Units.inv_mul, hπ1])
  exact ⟨w, hw⟩

end Units

end GroupIso.MTC.Leaves
