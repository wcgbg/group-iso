import GroupIso.F2RepAlg.Rad
import GroupIso.MTC.Leaves.SSQAssemble
import GroupIso.MTC.Alg.W6.Frame

/-!
# The semisimple step for an arbitrary `*`-stable subalgebra of `E`

`linear:represented-algebra-outputs` ("The represented-algebra outputs") and `linear:computing-semisimple-quotient-solutions`
(`lem:semisimple-quotient`): the semisimple step uses only the represented algebra, its
involution and its radical. This file restates the correctness proofs of
`MTC/Leaves/Restrict.lean`, `SSQGlueSpec.lean`, `SSQAssemble.lean` and of `recoverL_spec`
(`MTC/Alg/W6/Frame.lean`) for an instance `x : SSQInst` whose listed basis spans an arbitrary
unital subalgebra `F ≤ E = M(n, q) × M(n, q)` stable under the exchange-transpose involution
(`GValid x F`), instead of the algebra `FAlg B` of eq. (4.2). The algorithms are unchanged (they
never read the tuple `B`); only their specifications are generalized.

* `GValid x F`, `GSpec x F`: validity and the specification of `lem:semisimple-quotient`
  relative to `F` (as `SSQInst.ValidOver`, `SSQInst.SpecOver` with `x.F` replaced by `F` and
  `x.J` by `radS F`).
* `toAlgInst_validG`, `quotOK_of_quotSpecG`, `iotaE_mem_radSet_iffG`: restriction of scalars and
  the quotient map of `struct:algebra`.
* `ssqStep_spec_gG`: the semisimple step from the computation in coordinates.
* `recoverL_specG`: reading elements of `ι(F)` back in `F`.
-/

namespace GroupIso.F2RepAlg

open GroupIso.MTC GroupIso.MTC.Leaves GroupIso.FqLA GroupIso.W6MTC Matrix
open scoped Pointwise

/-- **Validity relative to a subalgebra `F`**: the matrices are well formed, the listed elements
form a basis of `F`, `F` is stable under `estar`, and `h ∈ F^×` with `h^* = h`. -/
structure GValid (x : SSQInst) (F : Subalgebra x.field.K (E x.n x.field.K)) : Prop where
  wf : ∀ M ∈ x.B ++ x.basis.map Prod.fst ++ x.basis.map Prod.snd ++ [x.h.1, x.h.2],
    WellFormedMat x.field.p x.field.deg x.n x.n M
  basis_li : LinearIndependent x.field.K fun j : Fin x.basis.length =>
    decPair x.field.dec x.n x.basis[j]
  basis_span : Submodule.span x.field.K
    (Set.range fun j : Fin x.basis.length => decPair x.field.dec x.n x.basis[j]) =
      Subalgebra.toSubmodule F
  star : StarStable F
  h_mem : x.hE x.field.dec ∈ F
  h_unit : IsUnit (x.hE x.field.dec)
  h_sym : estar x.n x.field.K (x.hE x.field.dec) = x.hE x.field.dec

/-- **The specification of the semisimple step relative to `F`**: (1) the quotient equation
`x̄^* x̄ = h + J` is solved in `F^×` or shown unsolvable; (2) the listed elements of `F^×` are
unitary modulo `J = rad F` and their classes generate `U(F/J)`. -/
def GSpec (x : SSQInst) (F : Subalgebra x.field.K (E x.n x.field.K)) (out : SSQOut) : Prop :=
  (match out.1 with
    | none => ¬∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) ∈ F ∧
        estar x.n x.field.K y * y - x.hE x.field.dec ∈ radS F
    | some w => ∃ y : (E x.n x.field.K)ˣ, (y : E x.n x.field.K) = decPair x.field.dec x.n w ∧
        (y : E x.n x.field.K) ∈ F ∧ estar x.n x.field.K y * y - x.hE x.field.dec ∈ radS F) ∧
  ∃ gs : List (E x.n x.field.K)ˣ,
    List.Forall₂ (fun (l : FPair) (u : (E x.n x.field.K)ˣ) => decPair x.field.dec x.n l = u)
      out.2 gs ∧
    (∀ u ∈ gs, (u : E x.n x.field.K) ∈ F ∧ estar x.n x.field.K u * u - 1 ∈ radS F) ∧
    ∀ g : (E x.n x.field.K)ˣ, (g : E x.n x.field.K) ∈ F → estar x.n x.field.K g * g - 1 ∈ radS F →
      ∃ w ∈ Subgroup.closure {u | u ∈ gs}, (g : E x.n x.field.K) - w ∈ radS F

/-! ### Restriction of scalars -/

section SSQ

variable {x : SSQInst} (hF : x.field.Valid) {F : Subalgebra x.field.K (E x.n x.field.K)}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly x.field)


/-- The listed `F_q`-basis spans `F`. -/
theorem span_basis_eqG (hv : GValid x F) :
    Submodule.span x.field.K {v | ∃ b ∈ x.basis, decPair x.field.dec x.n b = v} =
      Subalgebra.toSubmodule F := by
  rw [← hv.basis_span, range_getElem_eq (decPair x.field.dec x.n)]

/-- The `F_p`-span of the matrices `ι(θ^k b_i)` is `ι(F)`. -/
theorem span_restrictBasisG (hv : GValid x F) :
    Submodule.span (ZMod x.field.p) {y | ∃ A ∈ restrictBasis x.field x.n x.basis,
      decMat (decFp x.field.p) (x.n * x.field.deg + x.n * x.field.deg)
        (x.n * x.field.deg + x.n * x.field.deg) A = y} =
      ((Subalgebra.toSubmodule F).restrictScalars (ZMod x.field.p)).map
        (iotaLin hF) := by
  have hset : {y | ∃ A ∈ restrictBasis x.field x.n x.basis,
      decMat (decFp x.field.p) (x.n * x.field.deg + x.n * x.field.deg)
        (x.n * x.field.deg + x.n * x.field.deg) A = y} =
      (iotaLin hF) '' (Set.range (powBasis hF) •
        {v | ∃ b ∈ x.basis, decPair x.field.dec x.n b = v}) := by
    ext y
    simp only [mem_restrictBasis, Set.mem_ofPred_eq, Set.mem_image, Set.mem_smul, Set.mem_range,
      iotaLin_apply]
    constructor
    · rintro ⟨A, ⟨b, hb, k, hk, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, ⟨⟨k, hk⟩, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩,
        by rw [decMat_restrictPair hF, powBasis_apply]⟩
    · rintro ⟨_, ⟨_, ⟨k, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨b, hb, k, k.isLt, rfl⟩, by rw [decMat_restrictPair hF, powBasis_apply]⟩
  rw [hset, Submodule.span_image,
    Submodule.span_smul_of_span_eq_top (powBasis hF).span_eq, span_basis_eqG hv]

/-- The algebra of `toAlgInst x` is `ι(F)`. -/
theorem mem_toAlgInst_EG (hv : GValid x F)
    {y : Matrix (Fin (x.n * x.field.deg + x.n * x.field.deg))
      (Fin (x.n * x.field.deg + x.n * x.field.deg)) (ZMod x.field.p)} :
    y ∈ (toAlgInst x).E ↔ ∃ z ∈ F, iotaE hF z = y := by
  change y ∈ Submodule.span (ZMod x.field.p) {y | ∃ A ∈ restrictBasis x.field x.n x.basis,
      decMat (decFp x.field.p) (x.n * x.field.deg + x.n * x.field.deg)
        (x.n * x.field.deg + x.n * x.field.deg) A = y} ↔ _
  rw [span_restrictBasisG hF hv]
  exact Submodule.mem_map

/-- `toAlgInst x` is a valid instance of `struct:algebra`. -/
theorem toAlgInst_validG (hF : x.field.Valid)
    (hv : GValid x F) :
    (toAlgInst x).Valid := by
  refine ⟨hF.prime, fun A hA => ?_, ?_, fun y hy z hz => ?_, le_rfl⟩
  · obtain ⟨b, -, k, -, rfl⟩ := mem_restrictBasis.1 hA
    exact wellFormed_blockDiag hF.p_pos (wellFormed_expandMat hF _ _ _)
      (wellFormed_expandMat hF _ _ _)
  · exact (mem_toAlgInst_EG hF hv).2 ⟨1, F.one_mem, iotaE_one hF⟩
  · obtain ⟨y', hy', rfl⟩ := (mem_toAlgInst_EG hF hv).1 hy
    obtain ⟨z', hz', rfl⟩ := (mem_toAlgInst_EG hF hv).1 hz
    exact (mem_toAlgInst_EG hF hv).2 ⟨y' * z', F.mul_mem hy' hz',
      iotaE_mul hF _ _⟩

/-- **The radical of `ι(F)` is `ι(rad F)`.** -/
theorem iotaE_mem_radSet_iffG (hv : GValid x F)
    {z : E x.n x.field.K} (hz : z ∈ F) :
    iotaE hF z ∈ (toAlgInst x).radSet ↔ z ∈ radS F := by
  have := Fact.mk hF.irreducible
  have := Fact.mk hF.prime
  rw [mem_radS_iff]
  simp only [AlgInst.radSet]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨hz, fun y hy => ?_⟩
    have := h _ ((mem_toAlgInst_EG hF hv).2 ⟨y, hy, rfl⟩)
    rw [← isNilpotent_iotaE_iff hF, iotaE_mul]
    exact this
  · rintro ⟨-, h⟩
    refine ⟨(mem_toAlgInst_EG hF hv).2 ⟨z, hz, rfl⟩, fun y hy => ?_⟩
    obtain ⟨y', hy', rfl⟩ := (mem_toAlgInst_EG hF hv).1 hy
    have := (isNilpotent_iotaE_iff hF (z * y')).2 (h y' hy')
    rw [iotaE_mul] at this
    exact this

/-! ### The quotient map of `F` -/

/-- **The quotient of `F` in explicit coordinates** (`lem:semisimple-quotient`). `Q` lists the sizes
`a_j`, the fields `K_j` over `F_p` and, at position `i f + k`, the image of the `F_p`-basis
element `θ^k b_i` of `F`, under a map `π` that is additive (hence `F_p`-linear) and restricts to
a surjective ring homomorphism `F → ∏_j Mat(a_j, K_j)` with kernel `J = rad F`. This is the
output of `struct:algebra` for `F`, read back from `toAlgInst x` (`quotOK_of_quotSpecG`). -/
def QuotOKG (x : SSQInst) (F : Subalgebra x.field.K (E x.n x.field.K)) (Q : AlgInst.QuotOut) : Prop :=
  Q.2.1.length = Q.t ∧ (∀ j, 1 ≤ Q.a j) ∧ (∀ j, (Q.field x.field.p j).Valid) ∧
    Q.2.2.length = x.basis.length * x.field.deg ∧
    (∀ b < Q.2.2.length, ∀ j : Fin Q.t, WellFormedMat x.field.p (Q.field x.field.p j).deg
      (Q.a j) (Q.a j) ((Q.2.2.getD b []).getD j [])) ∧
    ∃ π : E x.n x.field.K →+ Q.Target x.field.p,
      (∀ i < x.basis.length, ∀ k < x.field.deg,
        π (AdjoinRoot.root x.field.toPoly ^ k • decPair x.field.dec x.n (x.basis.getD i ([], [])))
          = Q.image x.field.p (i * x.field.deg + k)) ∧
      π 1 = 1 ∧ (∀ y ∈ F, ∀ z ∈ F, π (y * z) = π y * π z) ∧
      (∀ w : Q.Target x.field.p, ∃ y ∈ F, π y = w) ∧
      ∀ y ∈ F, (π y = 0 ↔ y ∈ radS F)

/-- **Restriction of scalars** (`prelim:algebra-structures`, `lem:semisimple-quotient`): the output of the quotient
algorithm of `struct:algebra` on `toAlgInst x` describes the quotient map of `F`. -/
theorem quotOK_of_quotSpecG (hF : x.field.Valid)
    (hv : GValid x F) {Q : AlgInst.QuotOut}
    (hQ : (toAlgInst x).QuotSpec Q) : QuotOKG x F Q := by
  obtain ⟨h1, h2, h3, h4, h5, π', himg, hone, hmul, hsurj, hker⟩ := hQ
  have hlen : (toAlgInst x).basis.length = x.basis.length * x.field.deg :=
    length_restrictBasis _ _ _
  let π : E x.n x.field.K →+ Q.Target x.field.p :=
    { toFun := fun y => π' (iotaE hF y)
      map_zero' := by
        change π' (iotaHom hF 0) = 0
        rw [map_zero]
        exact π'.map_zero
      map_add' := fun y z => by
        change π' (iotaHom hF (y + z)) = π' (iotaHom hF y) + π' (iotaHom hF z)
        rw [map_add]
        exact π'.map_add _ _ }
  have hπ : ∀ y, π y = π' (iotaE hF y) := fun _ => rfl
  refine ⟨h1, h2, h3, h4.trans hlen, h5, π, fun i hi k hk => ?_, ?_, fun y hy z hz => ?_,
    fun w => ?_, fun y hy => ?_⟩
  · have hb : i * x.field.deg + k < (toAlgInst x).basis.length := by
      rw [hlen]; nlinarith
    rw [hπ, ← decMat_restrictPair hF, ← getD_restrictBasis _ _ _ hi hk]
    exact himg _ hb
  · rw [hπ, iotaE_one]
    exact hone
  · rw [hπ, hπ, hπ, iotaE_mul]
    exact hmul _ ((mem_toAlgInst_EG hF hv).2 ⟨y, hy, rfl⟩) _
      ((mem_toAlgInst_EG hF hv).2 ⟨z, hz, rfl⟩)
  · obtain ⟨y, hy, rfl⟩ := hsurj w
    obtain ⟨z, hz, rfl⟩ := (mem_toAlgInst_EG hF hv).1 hy
    exact ⟨z, hz, rfl⟩
  · rw [hπ, ← iotaE_mem_radSet_iffG hF hv hy]
    exact hker _ ((mem_toAlgInst_EG hF hv).2 ⟨y, hy, rfl⟩)


variable (hv : GValid x F)

include hv in
theorem decPair_basis_memG (i : ℕ) :
    decPair x.field.dec x.n (x.basis.getD i ([], [])) ∈ F := by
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
    exact F.zero_mem

include hv in
theorem cE_memG (s : ℕ) : cE x s ∈ F :=
  Subalgebra.smul_mem _ (decPair_basis_memG hv _) _

include hF hv in
/-- **The elements `c_s` span `F` over `F_p`.** -/
theorem exists_sum_cEG {y : E x.n x.field.K} (hy : y ∈ F) :
    ∃ c : Fin (restrictBasis x.field x.n x.basis).length → ZMod x.field.p,
      ∑ s, c s • cE x s = y := by
  have hyE := (mem_toAlgInst_EG hF hv).2 ⟨y, hy, rfl⟩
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
theorem sum_cE_fpCoefG {zl : FPair} (hz : decPair x.field.dec x.n zl ∈ F) (k : ℕ) :
    ∑ s : Fin (restrictBasis x.field x.n x.basis).length,
      (fpCoef x.field x.n x.basis zl k).getD s 0 • cE x s = θ ^ k • decPair x.field.dec x.n zl ∧
    (fpCoef x.field x.n x.basis zl k).length = (restrictBasis x.field x.n x.basis).length := by
  have := Fact.mk hF.prime
  have hmem : θ ^ k • decPair x.field.dec x.n zl ∈ F := Subalgebra.smul_mem _ hz _
  have hE := (mem_toAlgInst_EG hF hv).2 ⟨_, hmem, rfl⟩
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
theorem decT_piOfG {zl : FPair} (hz : decPair x.field.dec x.n zl ∈ F) (k : ℕ) :
    QO.decT Q x.field.p (piOf x.field x.n x.basis Q zl k) =
      π (θ ^ k • decPair x.field.dec x.n zl) := by
  obtain ⟨hsum, hlen⟩ := sum_cE_fpCoefG hF hv hz k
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
theorem decPair_liftLG (y : List ℕ) :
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
theorem liftT_specG (hspan : ∀ z : Q.Target x.field.p, ∃ c : Fin Q.2.2.length → ℕ,
      ∑ l, c l • Q.image x.field.p l = z) (w : List FMat) :
    decPair x.field.dec x.n (liftT x.field x.n x.basis Q w) ∈ F ∧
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
  rw [hlt, decPair_liftLG hF hv]
  refine ⟨Subalgebra.sum_mem _ fun s _ => nsmul_mem (cE_memG hv _) _, ?_⟩
  rw [pi_sum_cE himg hcl (fun s => (coeffs d).getD s 0), ← hdsum,
    sum_fin_eq_sum_range (hcl.trans hQlen.symm) (fun s => (coeffs d).getD s 0 • Q.image x.field.p s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeffs, getD_map_eq d _ [] 0 rfl]

end SSQ

/-! ### The involution and units of `F` -/

section Units

variable {x : SSQInst} {F : Subalgebra x.field.K (E x.n x.field.K)} {Q : AlgInst.QuotOut}
  {π : E x.n x.field.K →+ Q.Target x.field.p} (hπ1 : π 1 = 1)
  (hmul : ∀ y ∈ F, ∀ z ∈ F, π (y * z) = π y * π z)
  (hsurj : ∀ w, ∃ y ∈ F, π y = w)
  (hker : ∀ y ∈ F, (π y = 0 ↔ y ∈ radS F))

include hπ1 hmul hsurj hker in
/-- **The involution induced on `F/J`** (`lem:semisimple-quotient`): `τ(π y) = π(y^*)`. -/
theorem exists_tauG (hS : StarStable F) : ∃ τ : Q.Target x.field.p →+ Q.Target x.field.p, τ 1 = 1 ∧
    (∀ y z, τ (y * z) = τ z * τ y) ∧ (∀ y, τ (τ y) = y) ∧
    ∀ y ∈ F, τ (π y) = π (estar x.n x.field.K y) := by
  choose s hsF hsπ using hsurj
  have key : ∀ y ∈ F, π (estar x.n x.field.K (s (π y))) =
      π (estar x.n x.field.K y) := by
    intro y hy
    have h1 : s (π y) - y ∈ radS F :=
      (hker _ (sub_mem (hsF _) hy)).1 (by rw [map_sub, hsπ, sub_self])
    have h2 : estar x.n x.field.K (s (π y) - y) ∈ radS F := estar_mem_radS hS h1
    have h3 := (hker _ (radS_le h2)).2 h2
    rwa [KInvolution.map_sub, map_sub, sub_eq_zero] at h3
  have hz : π 0 = 0 := map_zero π
  let τ : Q.Target x.field.p →+ Q.Target x.field.p :=
    { toFun := fun z => π (estar x.n x.field.K (s z))
      map_zero' := by
        show π (estar x.n x.field.K (s 0)) = 0
        rw [← hz, key 0 F.zero_mem, KInvolution.map_zero]
      map_add' := fun z z' => by
        show π (estar x.n x.field.K (s (z + z'))) = π (estar x.n x.field.K (s z)) +
          π (estar x.n x.field.K (s z'))
        rw [show z + z' = π (s z + s z') by rw [map_add, hsπ, hsπ],
          key _ (add_mem (hsF _) (hsF _)), KInvolution.map_add, map_add] }
  have hτ : ∀ z, τ z = π (estar x.n x.field.K (s z)) := fun _ => rfl
  refine ⟨τ, ?_, fun z z' => ?_, fun z => ?_, fun y hy => ?_⟩
  · rw [hτ, ← hπ1, key 1 F.one_mem, KInvolution.map_one]
  · rw [hτ, hτ, hτ, show z * z' = π (s z * s z') by rw [hmul _ (hsF _) _ (hsF _), hsπ, hsπ],
      key _ (F.mul_mem (hsF _) (hsF _)), KInvolution.map_mul,
      hmul _ (hS _ (hsF _)) _ (hS _ (hsF _))]
  · rw [hτ, hτ, key _ (hS _ (hsF _)), KInvolution.invol, hsπ]
  · rw [hτ, key y hy]

include hπ1 hmul hsurj hker in
/-- An element of `F` whose image is a unit is a unit of `E` with inverse in `F` (`J` is
nilpotent). -/
theorem unit_of_piG {y : E x.n x.field.K} (hy : y ∈ F) (hu : IsUnit (π y)) :
    ∃ u : (E x.n x.field.K)ˣ, (u : E x.n x.field.K) = y ∧
      ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ F := by
  obtain ⟨v, hv'⟩ := hu
  obtain ⟨z, hzF, hz⟩ := hsurj (↑v⁻¹ : Q.Target x.field.p)
  have hr : y * z - 1 ∈ radS F := (hker _ (sub_mem (F.mul_mem hy hzF)
    F.one_mem)).1 (by rw [map_sub, hmul _ hy _ hzF, hπ1, ← hv', hz,
      Units.mul_inv, sub_self])
  have hl : z * y - 1 ∈ radS F := (hker _ (sub_mem (F.mul_mem hzF hy)
    F.one_mem)).1 (by rw [map_sub, hmul _ hzF _ hy, hπ1, ← hv', hz,
      Units.inv_mul, sub_self])
  obtain ⟨u1, hu1, hu1F⟩ := radS_unit hr
  obtain ⟨u2, hu2, hu2F⟩ := radS_unit hl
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
  exact F.mul_mem hzF hu1F

include hπ1 hmul in
/-- The image of a unit of `E` lying in `F` is a unit. -/
theorem isUnit_piG (hF : x.field.Valid) {u : (E x.n x.field.K)ˣ}
    (hu : (u : E x.n x.field.K) ∈ F) : IsUnit (π u) := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have hi := inv_mem_S hu
  obtain ⟨w, hw, -⟩ := exists_units_of_inv (R := Q.Target x.field.p) (a := π u)
    (b := π ((u⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K))
    (by rw [← hmul _ hu _ hi, Units.mul_inv, hπ1]) (by rw [← hmul _ hi _ hu, Units.inv_mul, hπ1])
  exact ⟨w, hw⟩

end Units

/-! ### The semisimple step -/

/-- **The semisimple step from the computation in coordinates**, for `F`. -/
theorem ssqStep_spec_gG {core : StarQInst → StarQOut} (x : SSQInst)
    {F : Subalgebra x.field.K (E x.n x.field.K)} (Q : AlgInst.QuotOut)
    (hF : x.field.Valid) (hv : GValid x F)
    (hQ : QuotOKG x F Q)
    (hcore : W8ClOdd.SValid (toStarQ x Q) → (toStarQ x Q).Spec (core (toStarQ x Q))) :
    GSpec x F (ssqStep core (x, Q)) := by
  classical
  obtain ⟨hQ1, hQa, hQfield, hQlen, hQwf, π, himg, hπ1, hπmul, hπsurj, hπker⟩ := hQ
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  -- the entries of the images
  have hwf : ∀ img ∈ Q.2.2, ∀ j : Fin Q.t, ∀ row ∈ img.getD j [], ∀ e ∈ row,
      e.length ≤ (Q.field x.field.p j).deg := by
    intro img himg' j row hrow e he
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem himg'
    have := hQwf b hb j
    rw [List.getD_eq_getElem _ _ hb] at this
    exact ((this.2 row hrow).2 e he).1.le
  have hL := length_restrictBasis x.field x.n x.basis
  -- the images span the algebra additively
  have hspan : ∀ z : Q.Target x.field.p, ∃ c : Fin Q.2.2.length → ℕ,
      ∑ l, c l • Q.image x.field.p l = z := by
    intro z
    obtain ⟨w, hwF, rfl⟩ := hπsurj z
    obtain ⟨c, hc⟩ := exists_sum_cEG hF hv hwF
    let c' : ℕ → ℕ := fun s => if h : s < (restrictBasis x.field x.n x.basis).length then
      (c ⟨s, h⟩).val else 0
    refine ⟨fun l => c' l, ?_⟩
    rw [← pi_sum_cE himg hQlen c', sum_fin_eq_sum_range (hQlen.trans hL.symm)
      (fun s => c' s • cE x s), ← hc]
    refine congrArg π (Finset.sum_congr rfl fun s _ => ?_)
    simp only [c', dite_eq_left s.isLt]
    rw [← Nat.cast_smul_eq_nsmul (ZMod x.field.p), ZMod.natCast_zmod_val]
  -- the involution induced on `F/J`
  obtain ⟨τ, hτ1, hτmul, hτinv, hτπ⟩ := exists_tauG hπ1 hπmul hπsurj hπker hv.star
  set y := toStarQ x Q with hy
  have hdecT : ∀ Z : List FMat, y.decT Z = QO.decT Q x.field.p Z := fun _ => rfl
  have hInv : y.InvOK τ := by
    refine ⟨fun l hl => ?_, hτ1, hτmul, hτinv⟩
    have hl' : l < x.basis.length * x.field.deg := hQlen ▸ hl
    obtain ⟨h1, h2⟩ := div_mod_lt hl'
    have hst := getD_flatMap_range x.field.deg
      (fun b k => piOf x.field x.n x.basis Q (starPairL x.n b) k) ([], []) [] x.basis _ _ h1 h2
    rw [Nat.div_add_mod'] at hst
    have hsF : decPair x.field.dec x.n (starPairL x.n (x.basis.getD (l / x.field.deg) ([], []))) ∈
        F := by
      rw [decPair_starPairL]
      exact hv.star _ (decPair_basis_memG hv _)
    show τ (Q.image x.field.p l) = y.decT ((starsOf x.field x.n x.basis Q).getD l [])
    rw [starsOf, hst, hdecT, decT_piOfG hF hv hQfield hQlen hwf himg hsF, ← pi_cE himg hl',
      hτπ _ (cE_memG hv l), decPair_starPairL]
    exact congrArg π ((estar x.n x.field.K).toLin.map_smul _ _)
  -- `h̄ = π(h)`
  have hhE : y.decT y.h = π (x.hE x.field.dec) := by
    rw [hdecT]
    show QO.decT Q x.field.p (piOf x.field x.n x.basis Q x.h 0) = _
    rw [decT_piOfG hF hv hQfield hQlen hwf himg hv.h_mem, pow_zero, one_smul]
    rfl
  obtain ⟨hU, hUeq⟩ := hv.h_unit
  have hyv : W8ClOdd.SValid y := by
    refine ⟨hF.prime, hQ1, hQa, hQfield, fun z => hspan z, τ, hInv, ?_, ?_⟩
    · rw [hhE, ← hUeq]
      exact isUnit_piG hπ1 hπmul hF (hUeq ▸ hv.h_mem)
    · rw [hhE]
      exact (hτπ _ hv.h_mem).trans (congrArg π hv.h_sym)
  obtain ⟨hsol, us₀, hus₀, husU₀, husGen₀⟩ := hcore hyv τ hInv
  -- the same, typed in `∏_j Mat(a_j, K_j)` of `Q`
  let us : List (Q.Target x.field.p)ˣ := us₀
  have hus : List.Forall₂ (fun (l : List FMat) (u : (Q.Target x.field.p)ˣ) =>
      QO.decT Q x.field.p l = u) (core y).2 us := hus₀
  have husU : ∀ u ∈ us, τ u * u = 1 := husU₀
  have husGen : ∀ u : (Q.Target x.field.p)ˣ, τ u * u = 1 →
      u ∈ Subgroup.closure {v | v ∈ us} := husGen₀
  have hlift := liftT_specG hF hv hQfield hQlen himg hspan
  have hJ : ∀ a ∈ F, ∀ b ∈ F, π a = π b → a - b ∈ radS F :=
    fun a ha b hb hab => (hπker _ (sub_mem ha hb)).1 (by rw [map_sub, hab, sub_self])
  have hstarF : ∀ a ∈ F, estar x.n x.field.K a * a ∈ F :=
    fun a ha => F.mul_mem (hv.star _ ha) ha
  have hπstar : ∀ a ∈ F,
      π (estar x.n x.field.K a * a) = τ (π a) * π a := fun a ha => by
    rw [hπmul _ (hv.star _ ha) _ ha, hτπ _ ha]
  refine ⟨?_, ?_⟩
  · -- the solution
    show (match ((core y).1.map (liftT x.field x.n x.basis Q)) with
      | none => _ | some w => _)
    cases hout : (core y).1 with
    | none =>
      rw [hout] at hsol
      rintro ⟨u, huF, huJ⟩
      obtain ⟨v, hv'⟩ := isUnit_piG hπ1 hπmul hF huF
      refine hsol ⟨v, ?_⟩
      rw [hv', hhE]
      refine (hπstar _ huF).symm.trans ?_
      have := (hπker _ (sub_mem (hstarF _ huF) hv.h_mem)).2 huJ
      rwa [map_sub, sub_eq_zero] at this
    | some w =>
      rw [hout] at hsol
      obtain ⟨hwU, hweq⟩ := hsol
      obtain ⟨hlF, hlπ⟩ := hlift w
      obtain ⟨u, hu, -⟩ := unit_of_piG hπ1 hπmul hπsurj hπker hlF (by rw [hlπ]; exact hwU)
      refine ⟨u, hu, hu ▸ hlF, ?_⟩
      rw [hu]
      refine hJ _ (hstarF _ hlF) _ hv.h_mem ?_
      rw [hπstar _ hlF, hlπ, ← hhE]
      exact hweq
  · -- the generators
    have hmemU : ∀ l ∈ (core y).2, IsUnit (π (decPair x.field.dec x.n
        (liftT x.field x.n x.basis Q l))) := by
      intro l hl
      obtain ⟨u, hu, hlu⟩ := forall₂_exists_left hus hl
      rw [(hlift l).2, hlu]
      exact u.isUnit
    let liftU : List FMat → (E x.n x.field.K)ˣ := fun l =>
      if h : IsUnit (π (decPair x.field.dec x.n (liftT x.field x.n x.basis Q l))) then
        Classical.choose (unit_of_piG hπ1 hπmul hπsurj hπker (hlift l).1 h) else 1
    have hliftU : ∀ l ∈ (core y).2,
        ((liftU l : (E x.n x.field.K)ˣ) : E x.n x.field.K) =
          decPair x.field.dec x.n (liftT x.field x.n x.basis Q l) ∧
        (((liftU l)⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ F := by
      intro l hl
      simp only [liftU, dite_eq_left (hmemU l hl)]
      exact Classical.choose_spec (unit_of_piG hπ1 hπmul hπsurj hπker (hlift l).1 (hmemU l hl))
    refine ⟨(core y).2.map liftU, ?_, ?_, ?_⟩
    · show List.Forall₂ _ ((core y).2.map (liftT x.field x.n x.basis Q)) _
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun l hl => (hliftU l hl).1.symm
    · intro u hu
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
      obtain ⟨huval, -⟩ := hliftU l hl
      have hlF := (hlift l).1
      rw [huval]
      refine ⟨hlF, ?_⟩
      obtain ⟨v, hv'', hlv⟩ := forall₂_exists_left hus hl
      refine (hπker _ (sub_mem (hstarF _ hlF) F.one_mem)).1 ?_
      rw [map_sub, hπstar _ hlF, (hlift l).2, hlv, husU v hv'', hπ1, sub_self]
    · intro g hgF hgJ
      obtain ⟨v, hv'⟩ := isUnit_piG hπ1 hπmul hF hgF
      have hvU : τ v * v = 1 := by
        rw [hv', ← hπstar _ hgF, ← hπ1]
        have := (hπker _ (sub_mem (hstarF _ hgF) F.one_mem)).2 hgJ
        rwa [map_sub, sub_eq_zero] at this
      -- every element of the closure of the `us` lifts to the closure of the lifts
      have key : ∀ v ∈ Subgroup.closure {v | v ∈ us}, ∃ w ∈ Subgroup.closure
          {u | u ∈ (core y).2.map liftU},
          ((w : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ F ∧
          ((w⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) ∈ F ∧
          π w = (v : Q.Target x.field.p) := by
        intro v hv
        induction hv using Subgroup.closure_induction with
        | mem v hv =>
          obtain ⟨l, hl, hlv⟩ := forall₂_exists_right hus hv
          obtain ⟨h1, h2⟩ := hliftU l hl
          refine ⟨liftU l, Subgroup.subset_closure (List.mem_map_of_mem hl), h1 ▸ (hlift l).1,
            h2, ?_⟩
          rw [h1, (hlift l).2, hlv]
        | one => exact ⟨1, Subgroup.one_mem _, F.one_mem,
            by simp [F.one_mem], by simp [hπ1]⟩
        | mul a b _ _ iha ihb =>
          obtain ⟨wa, hwa, hwaF, hwaI, hπa⟩ := iha
          obtain ⟨wb, hwb, hwbF, hwbI, hπb⟩ := ihb
          refine ⟨wa * wb, Subgroup.mul_mem _ hwa hwb, ?_, ?_, ?_⟩
          · rw [Units.val_mul]; exact F.mul_mem hwaF hwbF
          · rw [_root_.mul_inv_rev, Units.val_mul]; exact F.mul_mem hwbI hwaI
          · rw [Units.val_mul, hπmul _ hwaF _ hwbF, hπa, hπb, Units.val_mul]
        | inv a _ iha =>
          obtain ⟨wa, hwa, hwaF, hwaI, hπa⟩ := iha
          refine ⟨wa⁻¹, Subgroup.inv_mem _ hwa, hwaI, by simpa using hwaF, ?_⟩
          have h1 : π ((wa⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) *
              (a : Q.Target x.field.p) = 1 := by
            rw [← hπa, ← hπmul _ hwaI _ hwaF, Units.inv_mul, hπ1]
          calc π ((wa⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K)
              = π ((wa⁻¹ : (E x.n x.field.K)ˣ) : E x.n x.field.K) * (a : Q.Target x.field.p) *
                  ((a⁻¹ : (Q.Target x.field.p)ˣ) : Q.Target x.field.p) := by
                rw [mul_assoc, Units.mul_inv, mul_one]
            _ = ((a⁻¹ : (Q.Target x.field.p)ˣ) : Q.Target x.field.p) := by rw [h1, one_mul]
      obtain ⟨w, hw, hwF, -, hπw⟩ := key v (husGen v hvU)
      exact ⟨w, hw, hJ _ hgF _ hwF (by rw [hπw, hv'])⟩


section Recover

variable {y : SSQInst} (hF : y.field.Valid) {F : Subalgebra y.field.K (E y.n y.field.K)}
  (hv : GValid y F)

include hv in
/-- **`recoverL` reads an element of `ι(F)` back in `F`.** -/
theorem recoverL_specG {u : FMat} (hu : (toAlgInst y).dec u ∈ (toAlgInst y).E) :
    decPair y.field.dec y.n (recoverL y.field y.n y.basis u) ∈ F ∧
      iotaE hF (decPair y.field.dec y.n (recoverL y.field y.n y.basis u)) = (toAlgInst y).dec u := by
  have := Fact.mk hF.prime
  have : Fact (toAlgInst y).p.Prime := Fact.mk hF.prime
  obtain ⟨c, hc⟩ := (algE_mem_iff (toAlgInst y) _).1 hu
  obtain ⟨ys, hys⟩ := eqSolve_isSome c ((spanEqs_iff _ _ _ c).2 hc)
  obtain ⟨heqs, hwf⟩ := eqSolve_some hys
  have h2 := (spanEqs_iff _ _ _ _).1 heqs
  have hr : recoverL y.field y.n y.basis u = liftL y.field y.n y.basis (coeffs ys) := by
    change liftL _ _ _ (coeffs ((eqSolve (toAlgInst y).p (toAlgInst y).basis.length
      (spanEqs (toAlgInst y).m (toAlgInst y).basis u)).getD [])) = _
    rw [hys, Option.getD_some]
  have hL := length_restrictBasis y.field y.n y.basis
  have hcl : (coeffs ys).length = (toAlgInst y).basis.length := by simp [coeffs, hwf.1]
  rw [hr, decPair_liftLG hF hv]
  refine ⟨Subalgebra.sum_mem _ fun s _ => nsmul_mem (cE_memG hv _) _, ?_⟩
  rw [← iotaLin_apply, map_sum]
  refine Eq.trans ?_ h2
  rw [sum_fin_eq_sum_range hcl (fun s => iotaLin hF ((coeffs ys).getD s 0 • cE y s))]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hs : (s : ℕ) < y.basis.length * y.field.deg := by
    have := s.isLt; change _ < (restrictBasis _ _ _).length at this; omega
  rw [map_nsmul, iotaLin_apply, ← decMat_restrictBasis hF hs, ← Nat.cast_smul_eq_nsmul (ZMod y.field.p),
    coeffs, getD_map_eq ys _ [] 0 rfl]
  rfl

end Recover

end GroupIso.F2RepAlg
