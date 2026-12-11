import GroupIso.MTC.Alg.W6.FBasis
import GroupIso.MTC.Alg.W6.Blocks
import GroupIso.MTC.Leaves.CornerSpec

/-!
# The augmented equivalence step of §4.2

`linear:framework-reduction`. For `q = 2^f` and matrix tuples `A, B`, find `L, R ∈ GL(n, q)` with
`L B_i = A_i R` and `L B_iᵗ = A_iᵗ R` (eq. (4.1)), or determine that none exist; in the latter
case the tuples are not congruent. As in the paper:

* `hatL`: the tuple `C_i = diag(A_i, B_i)` (`diagL`), of size `2n`;
* `eInst x`: the algebra `𝓔 = FAlg C` of pairs `(U, V)` with `U C = C V` for every
  `C ∈ {C_i, C_iᵗ}`, with the basis `fBasisL` (`linear:framework-reduction`), as an instance of the
  restriction of scalars of `MTC/Leaves/Restrict.lean`;
* `cornerI x Q`: the instance of `struct:corner-isomorphism` for `𝓔` restricted to `F_2`, its
  quotient `Q` (from `struct:algebra`), and `e = (diag(1, 0), diag(1, 0))` (`linear:framework-reduction`);
* `frameAlg quotA cornerA`: run `struct:corner-isomorphism`, read the corner element `u` back
  in `𝓔` (`recoverL`) and return its top right blocks `L, R`.

`FrameSpec` is the specification, and `frameAlg_spec` the correctness, for algorithms `quotA`
(`struct:algebra`) and `cornerA` (`struct:corner-isomorphism`) meeting their specifications.
-/

namespace GroupIso.W6MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA Matrix

variable (F : FieldPres)

/-! ### Definitions -/

/-- The block diagonal matrix `diag(A, B)` of two `n × n` matrices, in normal form off the
blocks. -/
def diagL (n : ℕ) (A B : FMat) : FMat :=
  (List.range (n + n)).map fun r => (List.range (n + n)).map fun c =>
    if r < n then (if c < n then entry A r c else rd F [])
    else (if c < n then rd F [] else entry B (r - n) (c - n))

/-- The tuple `C_i = diag(A_i, B_i)` (`linear:framework-reduction`). -/
def hatL (n : ℕ) (As Bs : List FMat) : List FMat :=
  (List.range As.length).map fun i => diagL F n (As.getD i []) (Bs.getD i [])

/-- The idempotent `e = (diag(1, 0), diag(1, 0))` (`linear:framework-reduction`). -/
def ePairL (n : ℕ) : FPair := (diagL F n (idMat F n) [], diagL F n (idMat F n) [])

/-- The algebra `𝓔 = FAlg C` with its basis, in the format of `SSQInst` (the element `h = 1`
is not used). -/
def eInst (x : FormInst) : SSQInst :=
  ⟨x.field, x.n + x.n, hatL x.field x.n x.A x.B, fBasisL x.field (x.n + x.n) (hatL x.field x.n x.A x.B),
    (idMat x.field (x.n + x.n), idMat x.field (x.n + x.n))⟩

/-- The instance of `struct:corner-isomorphism`: `𝓔` restricted to `F_p`, its quotient `Q`, and
`ι(e)`. -/
def cornerI (x : FormInst) (Q : AlgInst.QuotOut) : CornerInst :=
  ⟨toAlgInst (eInst x), Q.1, Q.2.1, Q.2.2, restrictPair x.field (x.n + x.n) (ePairL x.field x.n) 0⟩

/-- Read an element of `ι(𝓔)` back in `𝓔`: its coordinates in the `F_p`-basis `ι(θ^k b_i)`, by
linear equations over `F_p`, and the corresponding combination over `F_q`. -/
def recoverL (N : ℕ) (basis : List FPair) (u : FMat) : FPair :=
  liftL F N basis (coeffs ((eqSolve F.p (restrictBasis F N basis).length
    (spanEqs (N * F.deg + N * F.deg) (restrictBasis F N basis) u)).getD []))

/-- The top right `n × n` block of a `2n × 2n` matrix. -/
def trL (n : ℕ) (M : FMat) : FMat :=
  (List.range n).map fun r => (List.range n).map fun c => entry M r (n + c)

/-- The answer from a corner pair `(u, v)`: the top right blocks of `u`, read back in `𝓔`. -/
def frameOut (x : FormInst) (uv : FMat × FMat) : FMat × FMat :=
  (trL x.n (recoverL x.field (x.n + x.n) (eInst x).basis uv.1).1,
    trL x.n (recoverL x.field (x.n + x.n) (eInst x).basis uv.1).2)

/-- **The augmented equivalence step** (`linear:framework-reduction`), from algorithms `quotA` for the
quotient of `struct:algebra` and `cornerA` for `struct:corner-isomorphism`. -/
def frameAlg (quotA : AlgInst → AlgInst.QuotOut) (cornerA : CornerInst → Option (FMat × FMat))
    (x : FormInst) : Option (FMat × FMat) :=
  (cornerA (cornerI x (quotA (toAlgInst (eInst x))))).map (frameOut x)

/-- The specification of the augmented equivalence step: `none` when the tuples are not
congruent; otherwise invertible `L, R` with `L B_i = A_i R` and `L B_iᵗ = A_iᵗ R` (eq. (4.1)). -/
def FrameSpec (x : FormInst) : Option (FMat × FMat) → Prop
  | none => ¬∃ G : GL (Fin x.n) x.field.K, ∀ i, decTuple x.field.dec x.n x.A x.A.length i =
      (G : Matrix (Fin x.n) (Fin x.n) x.field.K) * decTuple x.field.dec x.n x.B x.A.length i *
        (G : Matrix (Fin x.n) (Fin x.n) x.field.K)ᵀ
  | some (Ll, Rl) => IsUnit (decMat x.field.dec x.n x.n Ll) ∧ IsUnit (decMat x.field.dec x.n x.n Rl) ∧
      ∀ i, decMat x.field.dec x.n x.n Ll * decTuple x.field.dec x.n x.B x.A.length i =
          decTuple x.field.dec x.n x.A x.A.length i * decMat x.field.dec x.n x.n Rl ∧
        decMat x.field.dec x.n x.n Ll * (decTuple x.field.dec x.n x.B x.A.length i)ᵀ =
          (decTuple x.field.dec x.n x.A x.A.length i)ᵀ * decMat x.field.dec x.n x.n Rl

/-! ### Decoding -/

variable {F} (hF : F.Valid)

include hF in
theorem decMat_diagL (n : ℕ) (A B : FMat) :
    decMat F.dec (n + n) (n + n) (diagL F n A B) = blk (decMat F.dec n n A) 0 0 (decMat F.dec n n B) := by
  ext r c
  refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
  · have hr : (Fin.castAdd n r : ℕ) < n + n := by rw [Fin.val_castAdd]; omega
    have hc : (Fin.castAdd n c : ℕ) < n + n := by rw [Fin.val_castAdd]; omega
    rw [blk_apply_cc, decMat, diagL, getD_getD_map_range _ _ _ _ hr hc]
    simp [r.2, c.2, decMat, entry]
  · have hr : (Fin.castAdd n r : ℕ) < n + n := by rw [Fin.val_castAdd]; omega
    have hc : (Fin.natAdd n c : ℕ) < n + n := by rw [Fin.val_natAdd]; omega
    rw [blk_apply_cn, decMat, diagL, getD_getD_map_range _ _ _ _ hr hc]
    simp [r.2, dec_rd_nil hF]
  · have hr : (Fin.natAdd n r : ℕ) < n + n := by rw [Fin.val_natAdd]; omega
    have hc : (Fin.castAdd n c : ℕ) < n + n := by rw [Fin.val_castAdd]; omega
    rw [blk_apply_nc, decMat, diagL, getD_getD_map_range _ _ _ _ hr hc]
    simp [c.2, dec_rd_nil hF]
  · have hr : (Fin.natAdd n r : ℕ) < n + n := by rw [Fin.val_natAdd]; omega
    have hc : (Fin.natAdd n c : ℕ) < n + n := by rw [Fin.val_natAdd]; omega
    rw [blk_apply_nn, decMat, diagL, getD_getD_map_range _ _ _ _ hr hc]
    simp [decMat, entry]

theorem length_hatL (n : ℕ) (As Bs : List FMat) : (hatL F n As Bs).length = As.length := by
  simp [hatL]

include hF in
theorem decMat_hatL (n : ℕ) (As Bs : List FMat) {i : ℕ} (hi : i < As.length) :
    decMat F.dec (n + n) (n + n) ((hatL F n As Bs).getD i []) =
      blk (decMat F.dec n n (As.getD i [])) 0 0 (decMat F.dec n n (Bs.getD i [])) := by
  rw [hatL, getD_map_range _ _ _ hi, decMat_diagL hF]

include hF in
/-- The algebra `FAlg` of the listed tuple `C` is `FAlg (hatC A B)`. -/
theorem FAlg_hatL (n : ℕ) (As Bs : List FMat) (m : ℕ) (hm : As.length = m) :
    FAlg (decTuple F.dec (n + n) (hatL F n As Bs) (hatL F n As Bs).length) =
      FAlg (hatC (decTuple F.dec n As m) (decTuple F.dec n Bs m)) := by
  ext z
  simp only [mem_FAlg]
  constructor
  · intro h i
    have := h ⟨i, by rw [length_hatL]; omega⟩
    simp only [decTuple] at this
    rwa [decMat_hatL hF n As Bs (by omega)] at this
  · intro h i
    have hi : (i : ℕ) < As.length := lt_of_lt_of_eq i.2 (length_hatL (F := F) n As Bs)
    have := h ⟨i, by omega⟩
    simp only [decTuple]
    rwa [decMat_hatL hF n As Bs hi]

include hF in
theorem decPair_ePairL (n : ℕ) : decPair F.dec (n + n) (ePairL F n) = eE := by
  have h0 : decMat F.dec n n ([] : FMat) = 0 := by ext; simp [decMat]
  simp only [ePairL, decPair, decMat_diagL hF, decMat_idMat hF, h0, eE]

/-! ### Validity of the instances -/

section Valid

variable {x : FormInst} (hx : x.field.Valid ∧ x.WF x.field.p x.field.deg)

theorem wf_entry {p f n : ℕ} {A : FMat} (hA : WellFormedMat p f n n A) {r c : ℕ} (hr : r < n)
    (hc : c < n) : (entry A r c).length = f ∧ ∀ a ∈ entry A r c, a < p := by
  have hr' : r < A.length := by rw [hA.1]; exact hr
  have hrow : A.getD r [] ∈ A := by
    rw [List.getD_eq_getElem _ _ hr']; exact List.getElem_mem _
  have hrw := hA.2 _ hrow
  have hc' : c < (A.getD r []).length := by rw [hrw.1]; exact hc
  have he : (A.getD r []).getD c [] ∈ A.getD r [] := by
    rw [List.getD_eq_getElem _ _ hc']; exact List.getElem_mem _
  exact hrw.2 _ he

theorem wf_rd' (hF : F.Valid) (e : FElt) : (rd F e).length = F.deg ∧ ∀ a ∈ rd F e, a < F.p := by
  rw [rd_eq_red hF]
  exact ⟨length_red _, fun a ha => lt_of_mem_red hF ha⟩

theorem wf_diagL (hF : F.Valid) {n : ℕ} {A B : FMat} (hA : WellFormedMat F.p F.deg n n A)
    (hB : WellFormedMat F.p F.deg n n B) : WellFormedMat F.p F.deg (n + n) (n + n) (diagL F n A B) := by
  refine ⟨by simp [diagL], fun row hrow => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrow
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
  rw [List.mem_range] at hr hc
  split_ifs with h1 h2 h2
  · exact wf_entry hA h1 h2
  · exact wf_rd' hF _
  · exact wf_rd' hF _
  · exact wf_entry hB (by omega) (by omega)

theorem wf_idMat (hF : F.Valid) (n : ℕ) : WellFormedMat F.p F.deg n n (idMat F n) := by
  refine ⟨by simp [idMat], fun row hrow => ?_⟩
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hrow
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 he
  exact wf_rd' hF _

include hx in
theorem wf_A {M : FMat} (hM : M ∈ x.A) : WellFormedMat x.field.p x.field.deg x.n x.n M :=
  hx.2.2.2 M (by simp [hM])

include hx in
theorem wf_B {M : FMat} (hM : M ∈ x.B) : WellFormedMat x.field.p x.field.deg x.n x.n M :=
  hx.2.2.2 M (by simp [hM])

include hx in
theorem wf_getD_A (i : ℕ) (hi : i < x.A.length) :
    WellFormedMat x.field.p x.field.deg x.n x.n (x.A.getD i []) := by
  rw [List.getD_eq_getElem _ _ hi]; exact wf_A hx (List.getElem_mem _)

include hx in
theorem wf_getD_B (i : ℕ) (hi : i < x.A.length) :
    WellFormedMat x.field.p x.field.deg x.n x.n (x.B.getD i []) := by
  have hAB := hx.2.1
  rw [List.getD_eq_getElem _ _ (by rw [← hAB]; exact hi)]; exact wf_B hx (List.getElem_mem _)

include hx in
/-- `eInst x` is a valid description of `𝓔` with a basis. -/
theorem eInst_validOver :
    (eInst x).ValidOver x.field.dec x.field.p x.field.deg := by
  have hF := hx.1
  have h1 : decPair x.field.dec (x.n + x.n) (idMat x.field (x.n + x.n), idMat x.field (x.n + x.n)) =
      1 := by
    simp only [decPair, decMat_idMat hF]; rfl
  refine ⟨fun M hM => ?_, fBasisL_li hF _ _, fBasisL_span hF _ _, ?_, ?_, ?_⟩
  · simp only [eInst, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hM
    rcases hM with ((hM | ⟨b, hb, rfl⟩) | ⟨b, hb, rfl⟩) | hM | hM
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hM
      rw [List.mem_range] at hi
      exact wf_diagL hF (wf_getD_A hx i hi) (wf_getD_B hx i hi)
    · exact (fBasisL_wf hF _ _ b hb).1
    · exact (fBasisL_wf hF _ _ b hb).2
    · rw [hM]; exact wf_idMat hF _
    · rw [hM]; exact wf_idMat hF _
  · have h1m := ((eInst x).F x.field.dec).one_mem
    change decPair x.field.dec (x.n + x.n) (idMat x.field (x.n + x.n), idMat x.field (x.n + x.n)) ∈
      (eInst x).F x.field.dec
    rw [h1]; exact h1m
  · change IsUnit (decPair x.field.dec (x.n + x.n) (idMat x.field (x.n + x.n), idMat x.field (x.n + x.n)))
    rw [h1]; exact isUnit_one
  · change estar (x.n + x.n) x.field.K (decPair x.field.dec (x.n + x.n) (idMat x.field (x.n + x.n),
      idMat x.field (x.n + x.n))) = decPair x.field.dec (x.n + x.n) (idMat x.field (x.n + x.n),
      idMat x.field (x.n + x.n))
    rw [h1]; simp

include hx in
/-- The algebra of `eInst x` is `𝓔 = FAlg (hatC A B)`. -/
theorem eInst_F : (eInst x).F x.field.dec =
    FAlg (hatC (decTuple x.field.dec x.n x.A x.A.length) (decTuple x.field.dec x.n x.B x.A.length)) :=
  FAlg_hatL hx.1 x.n x.A x.B x.A.length rfl

include hx in
theorem mem_eInst_F {z : E (x.n + x.n) x.field.K} : z ∈ (eInst x).F (eInst x).field.dec ↔
    z ∈ FAlg (hatC (decTuple x.field.dec x.n x.A x.A.length) (decTuple x.field.dec x.n x.B x.A.length)) :=
  SetLike.ext_iff.1 (eInst_F hx) z

include hx in
/-- `cornerI x Q` is a valid instance of `struct:corner-isomorphism` when `Q` is the quotient of
`struct:algebra` for `ι(𝓔)`. -/
theorem cornerI_valid {Q : AlgInst.QuotOut} (hQ : (toAlgInst (eInst x)).QuotSpec Q) :
    (cornerI x Q).Valid := by
  have hF := hx.1
  have hv := eInst_validOver hx
  obtain ⟨h1, -, h3, h4, h5, π, himg, hone, hmul, hsurj, hker⟩ := hQ
  have heM : (cornerI x Q).eM = iotaE hF (eE : E (x.n + x.n) x.field.K) := by
    change decMat (decFp x.field.p) ((x.n + x.n) * x.field.deg + (x.n + x.n) * x.field.deg)
      ((x.n + x.n) * x.field.deg + (x.n + x.n) * x.field.deg)
      (restrictPair x.field (x.n + x.n) (ePairL x.field x.n) 0) = _
    rw [decMat_restrictPair hF, pow_zero, one_smul, decPair_ePairL hF]
  refine ⟨toAlgInst_valid hF hv, h1, h3, h4, h5, ?_, ?_, ?_, π, himg, hone, hmul, hsurj, hker⟩
  · exact wellFormed_blockDiag hF.p_pos (wellFormed_expandMat hF _ _ _)
      (wellFormed_expandMat hF _ _ _)
  · have hmem : (eE : E (x.n + x.n) x.field.K) ∈ (eInst x).F x.field.dec := by
      rw [eInst_F hx]; exact eE_mem _ _
    rw [heM]
    exact (mem_toAlgInst_E hF hv).2 ⟨eE, hmem, rfl⟩
  · rw [heM]
    have hee : (eE : E (x.n + x.n) x.field.K) * eE = eE := by
      refine Prod.ext ?_ ?_ <;> simp [eE, blk_mul]
    calc iotaE hF (eE : E (x.n + x.n) x.field.K) * iotaE hF eE = iotaE hF (eE * eE) :=
          (iotaE_mul hF _ _).symm
      _ = iotaE hF eE := by rw [hee]

end Valid

/-! ### Reading elements of `ι(𝓔)` back -/

section Recover

variable {y : SSQInst} (hF : y.field.Valid) (hv : y.ValidOver y.field.dec y.field.p y.field.deg)

include hv in
/-- **`recoverL` reads an element of `ι(F)` back in `F`.** -/
theorem recoverL_spec {u : FMat} (hu : (toAlgInst y).dec u ∈ (toAlgInst y).E) :
    decPair y.field.dec y.n (recoverL y.field y.n y.basis u) ∈ y.F y.field.dec ∧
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
  rw [hr, decPair_liftL hF hv]
  refine ⟨Subalgebra.sum_mem _ fun s _ => nsmul_mem (cE_mem hv _) _, ?_⟩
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

/-! ### Correctness -/

theorem decMat_trL {K : Type*} [CommRing K] (dec : FElt → K) (n : ℕ) (M : FMat) :
    decMat dec n n (trL n M) = tr (decMat dec (n + n) (n + n) M) := by
  ext r c
  simp only [decMat, trL, getD_getD_map_range _ _ _ _ r.2 c.2, tr, entry, Fin.val_castAdd,
    Fin.val_natAdd]

theorem iotaE_sub {F : FieldPres} (hF : F.Valid) {n : ℕ} (a b : E n F.K) :
    iotaE hF (a - b) = iotaE hF a - iotaE hF b := by
  rw [← iotaLin_apply, map_sub]; rfl

theorem iotaE_corner {F : FieldPres} (hF : F.Valid) {N : ℕ} (e a : E N F.K) :
    iotaE hF e * iotaE hF a * (1 - iotaE hF e) = iotaE hF (e * a * (1 - e)) := by
  rw [iotaE_mul, iotaE_mul, iotaE_sub, iotaE_one]

theorem iotaE_corner' {F : FieldPres} (hF : F.Valid) {N : ℕ} (e a : E N F.K) :
    (1 - iotaE hF e) * iotaE hF a * iotaE hF e = iotaE hF ((1 - e) * a * e) := by
  rw [iotaE_mul, iotaE_mul, iotaE_sub, iotaE_one]

theorem iotaE_one_sub {F : FieldPres} (hF : F.Valid) {N : ℕ} (e : E N F.K) :
    1 - iotaE hF e = iotaE hF (1 - e) := by
  rw [iotaE_sub, iotaE_one]

/-- **Correctness of the augmented equivalence step** (`linear:framework-reduction`), in every
characteristic: only a valid field presentation and well-formed tuples are needed (the
paired-algebra identities do not depend on the characteristic, `family:projected-equation-construction`). -/
theorem frameAlg_spec_of {quotA : AlgInst → AlgInst.QuotOut}
    {cornerA : CornerInst → Option (FMat × FMat)}
    (hQ : ∀ I : AlgInst, I.Valid → I.QuotSpec (quotA I))
    (hC : ∀ I : CornerInst, I.Valid → I.Spec (cornerA I)) {x : FormInst}
    (hx : x.field.Valid ∧ x.WF x.field.p x.field.deg) :
    FrameSpec x (frameAlg quotA cornerA x) := by
  have hF := hx.1
  have hv := eInst_validOver hx
  have hval := cornerI_valid hx (hQ _ (toAlgInst_valid hF hv))
  set I := cornerI x (quotA (toAlgInst (eInst x))) with hI
  have hspec := hC I hval
  have heM : I.eM = iotaE hF (eE : E (x.n + x.n) x.field.K) := by
    change decMat (decFp x.field.p) ((x.n + x.n) * x.field.deg + (x.n + x.n) * x.field.deg)
      ((x.n + x.n) * x.field.deg + (x.n + x.n) * x.field.deg)
      (restrictPair x.field (x.n + x.n) (ePairL x.field x.n) 0) = _
    rw [decMat_restrictPair hF, pow_zero, one_smul, decPair_ePairL hF]
  unfold frameAlg
  rw [← hI]
  rcases hout : cornerA I with _ | ⟨u, v⟩
  · rw [hout] at hspec
    rintro ⟨G, hG⟩
    obtain ⟨u, v, hu, hv', huc, hvc, huv, hvu⟩ := pair_of_congruent hG
    refine hspec ⟨iotaE hF u, iotaE hF v, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (mem_toAlgInst_E hF hv).2 ⟨u, (mem_eInst_F hx).2 hu, rfl⟩
    · exact (mem_toAlgInst_E hF hv).2 ⟨v, (mem_eInst_F hx).2 hv', rfl⟩
    · rw [heM]; exact (iotaE_corner hF eE u).trans (congrArg _ huc)
    · rw [heM]; exact (iotaE_corner' hF eE v).trans (congrArg _ hvc)
    · rw [heM]; exact (iotaE_mul hF u v).symm.trans (congrArg _ huv)
    · rw [heM]; exact ((iotaE_mul hF v u).symm.trans (congrArg _ hvu)).trans
        (iotaE_one_sub hF eE).symm
  · rw [hout] at hspec
    obtain ⟨hu, hv', huc, hvc, huv, hvu⟩ := hspec
    obtain ⟨hũ, hιu⟩ := recoverL_spec hF hv hu
    obtain ⟨w, hw, hιw⟩ : ∃ w : E (x.n + x.n) x.field.K, w ∈ (eInst x).F (eInst x).field.dec ∧
        iotaE hF w = decMat (decFp x.field.p)
          ((x.n + x.n) * x.field.deg + (x.n + x.n) * x.field.deg)
          ((x.n + x.n) * x.field.deg + (x.n + x.n) * x.field.deg) v :=
      (mem_toAlgInst_E hF hv).1 hv'
    set ũ := decPair x.field.dec (x.n + x.n) (recoverL x.field (x.n + x.n) (eInst x).basis u)
    have hinj := iotaE_injective (n := x.n + x.n) hF
    have hιu0 : iotaE hF ũ = decMat (decFp x.field.p)
        ((x.n + x.n) * x.field.deg + (x.n + x.n) * x.field.deg)
        ((x.n + x.n) * x.field.deg + (x.n + x.n) * x.field.deg) u := hιu
    have hιw0 : iotaE hF w = decMat (decFp x.field.p)
        ((x.n + x.n) * x.field.deg + (x.n + x.n) * x.field.deg)
        ((x.n + x.n) * x.field.deg + (x.n + x.n) * x.field.deg) v := hιw
    clear hw
    have huc' : iotaE hF eE * iotaE hF ũ * (1 - iotaE hF eE) = iotaE hF ũ := by
      rw [hιu0]; rw [heM] at huc; exact huc
    have hvc' : (1 - iotaE hF eE) * iotaE hF w * iotaE hF eE = iotaE hF w := by
      rw [hιw0]; rw [heM] at hvc; exact hvc
    have huv' : iotaE hF ũ * iotaE hF w = iotaE hF eE := by
      rw [hιu0, hιw0]; rw [heM] at huv; exact huv
    have hvu' : iotaE hF w * iotaE hF ũ = 1 - iotaE hF eE := by
      rw [hιu0, hιw0]; rw [heM] at hvu; exact hvu
    rw [iotaE_corner] at huc'
    rw [iotaE_corner'] at hvc'
    rw [← iotaE_mul] at huv'
    rw [← iotaE_mul, iotaE_one_sub] at hvu'
    replace hũ := (mem_eInst_F hx).1 hũ
    obtain ⟨hL, hR, heq⟩ := augEquiv_of_pair hũ (hinj huc') (hinj hvc') (hinj huv') (hinj hvu')
    simp only [Option.map_some, frameOut, FrameSpec, decMat_trL]
    exact ⟨hL, hR, heq⟩

/-- **Correctness of the augmented equivalence step** (`linear:framework-reduction`), over `F_q`,
`q = 2^f` (`frameAlg_spec_of`). -/
theorem frameAlg_spec {quotA : AlgInst → AlgInst.QuotOut}
    {cornerA : CornerInst → Option (FMat × FMat)}
    (hQ : ∀ I : AlgInst, I.Valid → I.QuotSpec (quotA I))
    (hC : ∀ I : CornerInst, I.Valid → I.Spec (cornerA I)) {x : FormInst} (hx : x.ValidFq) :
    FrameSpec x (frameAlg quotA cornerA x) :=
  frameAlg_spec_of hQ hC ⟨hx.1, hx.2.2.1⟩

end GroupIso.W6MTC
