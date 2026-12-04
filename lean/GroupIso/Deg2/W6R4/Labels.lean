import GroupIso.Deg2.W6R4.Setup

/-!
# Step L2: the labels of the natural modules

In the setting of `Deg2/W6R4/Setup.lean`: the intertwiner equations of the recognition algorithm
(`homB`) describe the intertwiners of the natural modules (`homB_iff`); a nonzero intertwiner is
bijective (Schur's lemma, `inter_bij`); natural modules with equal labels are isomorphic
(`iso_of_labB`), so that the matrix `yOf k` identifies the argument space of the label of `k` with
`X_k` (`yOf_spec`); and the argument space of a natural label is the representative of its factor
(`lbk_nat`). Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.W4Bridge
  Matrix

/-! ### Generic facts -/

section Generic

variable {p : ℕ} [Fact p.Prime]

theorem mem_spanVecs_of_mem' {n : ℕ} {l : List FVec} {v : FVec} (hv : v ∈ l) :
    decVec (decFp p) n v ∈ spanVecs (decFp p) n l :=
  Submodule.subset_span ⟨v, hv, rfl⟩

theorem spanVecs_nil'' (n : ℕ) : spanVecs (decFp p) n [] = ⊥ := by
  rw [eq_bot_iff, spanVecs, Submodule.span_le]
  rintro _ ⟨v, hv, -⟩
  exact absurd hv (List.not_mem_nil)

/-- The solutions of the listed intertwiner equations. -/
theorem interBasis_sol {m n : ℕ} {pairs : List (FMat × FMat)} {w : FVec}
    (hw : w ∈ interBasis p m n pairs) :
    ∀ AB ∈ pairs, decMat (decFp p) m m AB.1 * unvecR (decVec (decFp p) (m * n) w) =
      unvecR (decVec (decFp p) (m * n) w) * decMat (decFp p) n n AB.2 :=
  (mem_interBasis_span m n pairs _).1 (mem_spanVecs_of_mem' hw)

/-- The listed solutions are nonzero. -/
theorem interBasis_ne_zero {m n : ℕ} {pairs : List (FMat × FMat)} {w : FVec}
    (hw : w ∈ interBasis p m n pairs) : unvecR (decVec (decFp p) (m * n) w) ≠ 0 := by
  intro h0
  have h1 : decVec (decFp p) (m * n) w = 0 := by
    rw [← vecR_unvecR (decVec (decFp p) (m * n) w), h0]; rfl
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hli := FpLA.kernel_linearIndependent (p := p) (interRows p m n pairs).length (m * n)
    (interRows p m n pairs)
  exact hli.ne_zero ⟨i, hi⟩ h1

/-- A nonzero solution gives a listed solution. -/
theorem interBasis_ne_nil {m n : ℕ} {pairs : List (FMat × FMat)} {Y : Matrix (Fin m) (Fin n) (ZMod p)}
    (hY : Y ≠ 0) (hsol : ∀ AB ∈ pairs, decMat (decFp p) m m AB.1 * Y = Y * decMat (decFp p) n n AB.2) :
    interBasis p m n pairs ≠ [] := by
  intro hnil
  have hmem : vecR Y ∈ spanVecs (decFp p) (m * n) (interBasis p m n pairs) :=
    (mem_interBasis_span m n pairs _).2 (by rw [unvecR_vecR]; exact hsol)
  rw [hnil, spanVecs_nil'', Submodule.mem_bot] at hmem
  exact hY (by rw [← unvecR_vecR Y, hmem]; rfl)

/-- An additive map between `F_p`-spaces as a matrix. -/
noncomputable def matOfAdd {n m : ℕ} (Z : (Fin n → ZMod p) →+ (Fin m → ZMod p)) :
    Matrix (Fin m) (Fin n) (ZMod p) :=
  LinearMap.toMatrix' (Z.toZModLinearMap p)

theorem matOfAdd_mulVec {n m : ℕ} (Z : (Fin n → ZMod p) →+ (Fin m → ZMod p)) (v : Fin n → ZMod p) :
    matOfAdd Z *ᵥ v = Z v := by
  rw [matOfAdd, LinearMap.toMatrix'_mulVec]; rfl

/-- An additive intertwiner as an intertwining matrix. -/
theorem matOfAdd_inter {G : Type*} {n m : ℕ} {A : G → Matrix (Fin n) (Fin n) (ZMod p)}
    {B : G → Matrix (Fin m) (Fin m) (ZMod p)} (Z : (Fin n → ZMod p) →+ (Fin m → ZMod p))
    (hZ : ∀ g v, Z (A g *ᵥ v) = B g *ᵥ Z v) (g : G) : B g * matOfAdd Z = matOfAdd Z * A g := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matOfAdd_mulVec, matOfAdd_mulVec, hZ]

theorem matOfAdd_ne_zero {n m : ℕ} (Z : (Fin n → ZMod p) →+ (Fin m → ZMod p)) (hZ : ∃ v, Z v ≠ 0) :
    matOfAdd Z ≠ 0 := by
  intro h
  obtain ⟨v, hv⟩ := hZ
  rw [← matOfAdd_mulVec, h, Matrix.zero_mulVec] at hv
  exact hv rfl

/-- Bijective linear maps between coordinate spaces preserve the dimension. -/
theorem dim_eq_of_bij {n m : ℕ} {Y : Matrix (Fin m) (Fin n) (ZMod p)}
    (hY : Function.Bijective (Y *ᵥ ·)) : n = m := by
  have h := Fintype.card_congr (Equiv.ofBijective _ hY)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
  exact Nat.pow_right_injective (Fact.out : p.Prime).two_le h

end Generic

/-! ### Elements of `H` from generators -/

section Gens

variable {φ : CallSt}

/-- A property closed under products and inverses holding on the generators holds on `H`. -/
theorem forall_of_gens {P : φ.1.H → Prop} (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b))
    (hinv : ∀ a, P a → P a⁻¹)
    (hgen : ∀ (j : ℕ) (hj : j < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
      (hσ : PermRep φ.1.m φ.1.gens[j] σ), P (genH φ hj hσ)) (h : φ.1.H) : P h := by
  let C : Subgroup (genGroup φ.1.m φ.1.gens) :=
    { carrier := {h | P h}
      one_mem' := h1
      mul_mem' := fun {a b} ha hb => hmul a b ha hb
      inv_mem' := fun {a} ha => hinv a ha }
  have htop : C = ⊤ := by
    rw [eq_top_iff, show (⊤ : Subgroup (genGroup φ.1.m φ.1.gens)) = Subgroup.closure
      (((↑) : genGroup φ.1.m φ.1.gens → Equiv.Perm (Fin φ.1.m)) ⁻¹'
        {σ | ∃ l ∈ φ.1.gens, PermRep φ.1.m l σ})
      from Subgroup.closure_closure_coe_preimage.symm, Subgroup.closure_le]
    rintro ⟨σ, hσmem⟩ ⟨l, hl, hσ⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact hgen j hj σ hσ
  have : h ∈ C := htop ▸ Subgroup.mem_top h
  exact this

/-- **Intertwining on the generators is intertwining.** -/
theorem inter_of_gens {K : Type*} [CommRing K] {n m : ℕ}
    (A : φ.1.H →* Matrix (Fin n) (Fin n) K) (B : φ.1.H →* Matrix (Fin m) (Fin m) K)
    (Y : Matrix (Fin n) (Fin m) K)
    (hgen : ∀ (j : ℕ) (hj : j < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
      (hσ : PermRep φ.1.m φ.1.gens[j] σ), A (genH φ hj hσ) * Y = Y * B (genH φ hj hσ))
    (h : φ.1.H) : A h * Y = Y * B h := by
  refine forall_of_gens (P := fun h => A h * Y = Y * B h) (by simp) (fun a b ha hb => ?_)
    (fun a ha => ?_) hgen h
  · simp only [map_mul]
    rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
  · have h1 : A a⁻¹ * A a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h2 : B a * B a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc A a⁻¹ * Y = A a⁻¹ * Y * (B a * B a⁻¹) := by rw [h2, Matrix.mul_one]
      _ = A a⁻¹ * (A a * Y) * B a⁻¹ := by rw [ha]; simp only [Matrix.mul_assoc]
      _ = Y * B a⁻¹ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

end Gens

/-! ### The labels in the setting -/

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)
include s

theorem genH_exists {j : ℕ} (hj : j < φ.1.gens.length) :
    ∃ σ, PermRep φ.1.m φ.1.gens[j] σ := s.gens_rep _ (List.getElem_mem hj)

/-- **The intertwiner equations of `homB`** describe the intertwiners `X_{k'} → X_k`. -/
theorem homB_iff {k k' : ℕ} (hk : k < nbk (xOf memb φ)) (hk' : k' < nbk (xOf memb φ))
    (Y : Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k')) (ZMod R.p)) :
    (∀ AB ∈ homPairs (xOf memb φ) k k', decMat (decFp R.p) (ndk (xOf memb φ) k)
        (ndk (xOf memb φ) k) AB.1 * Y = Y * decMat (decFp R.p) (ndk (xOf memb φ) k')
        (ndk (xOf memb φ) k') AB.2) ↔ ∀ h, s.N k h * Y = Y * s.N k' h := by
  have hng : ngen (xOf memb φ) = φ.1.gens.length := ngen_eq
  constructor
  · intro hAB h
    refine inter_of_gens (s.N k) (s.N k') Y (fun j hj σ hσ => ?_) h
    have := hAB _ (List.mem_map.2 ⟨j, List.mem_range.2 (hng ▸ hj), rfl⟩)
    simp only at this
    rw [s.hdec k hk j hj σ hσ, s.hdec k' hk' j hj σ hσ] at this
    exact this
  · intro hY AB hAB
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hAB
    have hj' : j < φ.1.gens.length := hng ▸ List.mem_range.1 hj
    obtain ⟨σ, hσ⟩ := s.genH_exists hj'
    simp only
    rw [s.hdec k hk j hj' σ hσ, s.hdec k' hk' j hj' σ hσ]
    exact hY _

theorem homB_eq (k k' : ℕ) :
    homB (xOf memb φ) k k' = interBasis R.p (ndk (xOf memb φ) k) (ndk (xOf memb φ) k')
      (homPairs (xOf memb φ) k k') := by
  unfold homB; rw [s.x1]

/-- The listed intertwiners are intertwiners. -/
theorem homB_sol {k k' : ℕ} (hk : k < nbk (xOf memb φ)) (hk' : k' < nbk (xOf memb φ)) {w : FVec}
    (hw : w ∈ homB (xOf memb φ) k k') (h : φ.1.H) :
    s.N k h * unvecR (decVec (decFp R.p) (ndk (xOf memb φ) k * ndk (xOf memb φ) k') w) =
      unvecR (decVec (decFp R.p) (ndk (xOf memb φ) k * ndk (xOf memb φ) k') w) * s.N k' h := by
  have := s.prime
  rw [s.homB_eq] at hw
  exact (s.homB_iff hk hk' _).1 (interBasis_sol hw) h

/-- A nonzero intertwiner gives a listed one. -/
theorem homB_ne_nil {k k' : ℕ} (hk : k < nbk (xOf memb φ)) (hk' : k' < nbk (xOf memb φ))
    {Y : Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k')) (ZMod R.p)} (hY : Y ≠ 0)
    (hYi : ∀ h, s.N k h * Y = Y * s.N k' h) : homB (xOf memb φ) k k' ≠ [] := by
  have := s.prime
  rw [s.homB_eq]
  exact interBasis_ne_nil hY ((s.homB_iff hk hk' Y).2 hYi)

theorem homB_head_ne {k k' : ℕ} (hne : homB (xOf memb φ) k k' ≠ []) :
    unvecR (decVec (decFp R.p) (ndk (xOf memb φ) k * ndk (xOf memb φ) k')
      ((homB (xOf memb φ) k k').headD [])) ≠ 0 := by
  have := s.prime
  obtain ⟨w, l, hl⟩ := List.exists_cons_of_ne_nil hne
  have hw : w ∈ homB (xOf memb φ) k k' := by rw [hl]; exact List.mem_cons_self
  rw [hl, List.headD_cons]
  rw [s.homB_eq] at hw
  exact interBasis_ne_zero hw

/-- **Schur's lemma for the natural modules**: a nonzero intertwiner is bijective. -/
theorem inter_bij (B : BlkData memb R φ s.N) {k k' : ℕ} (hk : k < nbk (xOf memb φ))
    (hk' : k' < nbk (xOf memb φ))
    {Y : Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k')) (ZMod R.p)} (hY : Y ≠ 0)
    (hYi : ∀ h, s.N k h * Y = Y * s.N k' h) : Function.Bijective (Y *ᵥ ·) := by
  have := s.prime
  have hirr := fun k (hk : k < nbk (xOf memb φ)) => B.S.irred B.hcp B.hst hk
  have hne : ∃ v, Y *ᵥ v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hY (Matrix.ext_of_mulVec_single fun j => by rw [hc, Matrix.zero_mulVec])
  have := schur (hirr k' hk') (hirr k hk) (Matrix.mulVecLin Y).toAddMonoidHom
    (fun g v => by
      simp only [LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, BlkSys.actA_apply, B.hSN]
      rw [Matrix.mulVec_mulVec, ← hYi g, ← Matrix.mulVec_mulVec]) hne
  exact this

/-- The dimension of `X_k` is positive. -/
theorem ndk_pos {k : ℕ} (hk : k < nbk (xOf memb φ)) : 0 < ndk (xOf memb φ) k := by
  obtain ⟨-, -, hX, -⟩ := s.hN k hk
  have hne := hX.2.1
  rcases Nat.eq_zero_or_pos (ndk (xOf memb φ) k) with h | h
  · exfalso
    apply hne
    have hnil : (blk (xOf memb φ) k).2 = [] := List.eq_nil_of_length_eq_zero h
    rw [hnil]
    have := s.prime
    exact spanVecs_nil'' _
  · exact h

/-- The function grouping the natural modules: the factor of the block system. -/
abbrev facF (B : BlkData memb R φ s.N) (k : ℕ) : ℕ := (B.S.fac k).val

theorem jOf_facts (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ)) :
    jOf ordA (xOf memb φ) k < nfac ordA (xOf memb φ) ∧
      repJ ordA (xOf memb φ) (jOf ordA (xOf memb φ) k) = repOf ordA (xOf memb φ) k ∧
      repOf ordA (xOf memb φ) k ≤ k ∧
      facF s B (repOf ordA (xOf memb φ) k) = facF s B k ∧
      repOf ordA (xOf memb φ) k < nbk (xOf memb φ) := by
  obtain ⟨h1, h2⟩ := jOf_spec ordA (xOf memb φ) (s.hS B) hk
  obtain ⟨h3, h4, -⟩ := repOf_spec ordA (xOf memb φ) (s.hS B) hk
  exact ⟨h1, h2, h3, h4, by omega⟩

/-- `isNat k` holds exactly when there is a nonzero intertwiner from the representative. -/
theorem isNat_iff (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ)) :
    isNat ordA (xOf memb φ) k = true ↔
      ∃ Y : Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) (repOf ordA (xOf memb φ) k)))
        (ZMod R.p), Y ≠ 0 ∧ ∀ h, s.N k h * Y = Y * s.N (repOf ordA (xOf memb φ) k) h := by
  have hr := (s.jOf_facts B hk).2.2.2.2
  unfold isNat
  rw [decide_eq_true_iff, List.length_pos_iff]
  constructor
  · intro hne
    exact ⟨_, s.homB_head_ne hne, s.homB_sol hk hr (List.head_mem hne) |> fun h => by
      intro g
      have := List.head_mem hne
      obtain ⟨w, l, hl⟩ := List.exists_cons_of_ne_nil hne
      have hw : w ∈ homB (xOf memb φ) k (repOf ordA (xOf memb φ) k) := by
        rw [hl]; exact List.mem_cons_self
      rw [hl, List.headD_cons]
      exact s.homB_sol hk hr hw g⟩
  · rintro ⟨Y, hY, hYi⟩
    exact s.homB_ne_nil hk hr hY hYi

theorem isNat_of (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ)) (r' : ℕ)
    (hr' : repOf ordA (xOf memb φ) k = r')
    (h : ∃ Y : Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) r')) (ZMod R.p),
      Y ≠ 0 ∧ ∀ h, s.N k h * Y = Y * s.N r' h) : isNat ordA (xOf memb φ) k = true := by
  subst hr'; exact (s.isNat_iff B hk).2 h

/-- The representative is natural. -/
theorem isNat_rep (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ))
    (hrep : repOf ordA (xOf memb φ) k = k) : isNat ordA (xOf memb φ) k = true := by
  rw [s.isNat_iff B hk]
  rw [hrep]
  refine ⟨1, fun h => ?_, fun g => by rw [Matrix.mul_one, Matrix.one_mul]⟩
  have hp := s.ndk_pos hk
  have h0 := congrFun (congrFun h ⟨0, hp⟩) ⟨0, hp⟩
  have := s.prime
  rw [Matrix.one_apply_eq] at h0
  exact one_ne_zero h0

/-- An additive isomorphism of natural modules gives a nonzero intertwining matrix. -/
theorem mat_of_iso {k k' : ℕ} (hk : k < nbk (xOf memb φ))
    (Z : (Fin (ndk (xOf memb φ) k') → ZMod R.p) ≃+ (Fin (ndk (xOf memb φ) k) → ZMod R.p))
    (hZ : ∀ g v, Z (s.N k' g *ᵥ v) = s.N k g *ᵥ Z v) :
    ∃ Y : Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k')) (ZMod R.p),
      Y ≠ 0 ∧ ∀ h, s.N k h * Y = Y * s.N k' h := by
  have := s.prime
  refine ⟨matOfAdd Z.toAddMonoidHom, matOfAdd_ne_zero _ ?_, matOfAdd_inter _ hZ⟩
  have hp := s.ndk_pos hk
  obtain ⟨v, hv⟩ := Z.surjective (Pi.single ⟨0, hp⟩ 1)
  refine ⟨v, ?_⟩
  show Z v ≠ 0
  rw [hv]
  intro h
  have := congrFun h ⟨0, hp⟩
  simp at this

theorem jOf_eq (B : BlkData memb R φ s.N) {k k' : ℕ} (hk : k < nbk (xOf memb φ))
    (hk' : k' < nbk (xOf memb φ)) (h : jOf ordA (xOf memb φ) k = jOf ordA (xOf memb φ) k') :
    repOf ordA (xOf memb φ) k = repOf ordA (xOf memb φ) k' := by
  rw [← (s.jOf_facts B hk).2.1, ← (s.jOf_facts B hk').2.1, h]

theorem jOf_repOf (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ)) :
    jOf ordA (xOf memb φ) (repOf ordA (xOf memb φ) k) = jOf ordA (xOf memb φ) k := by
  unfold jOf
  rw [repOf_repOf ordA (xOf memb φ) (s.hS B) hk]

/-- Two nonzero intertwiners from the same natural module give one between the targets. -/
theorem compose (B : BlkData memb R φ s.N) {k k' r : ℕ} (hk : k < nbk (xOf memb φ))
    (hk' : k' < nbk (xOf memb φ)) (hr : r < nbk (xOf memb φ))
    {Y1 : Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) r)) (ZMod R.p)} (hY1 : Y1 ≠ 0)
    (hY1i : ∀ h, s.N k h * Y1 = Y1 * s.N r h)
    {Y2 : Matrix (Fin (ndk (xOf memb φ) k')) (Fin (ndk (xOf memb φ) r)) (ZMod R.p)} (hY2 : Y2 ≠ 0)
    (hY2i : ∀ h, s.N k' h * Y2 = Y2 * s.N r h) :
    ∃ Y : Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k')) (ZMod R.p),
      Y ≠ 0 ∧ ∀ h, s.N k h * Y = Y * s.N k' h := by
  have := s.prime
  have hb1 := s.inter_bij B hk hr hY1 hY1i
  have hb2 := s.inter_bij B hk' hr hY2 hY2i
  let Z2 := LinearEquiv.ofBijective (Matrix.mulVecLin Y2) hb2
  let Z : (Fin (ndk (xOf memb φ) k') → ZMod R.p) →+ (Fin (ndk (xOf memb φ) k) → ZMod R.p) :=
    (Matrix.mulVecLin Y1).toAddMonoidHom.comp Z2.symm.toLinearMap.toAddMonoidHom
  have hZ : ∀ v, Z v = Y1 *ᵥ Z2.symm v := fun v => rfl
  refine ⟨matOfAdd Z, matOfAdd_ne_zero _ ?_, matOfAdd_inter _ (fun g v => ?_)⟩
  · have hp := s.ndk_pos hk
    obtain ⟨w, hw⟩ := hb1.2 (Pi.single ⟨0, hp⟩ 1)
    refine ⟨Z2 w, ?_⟩
    have hw' : Y1 *ᵥ w = Pi.single ⟨0, hp⟩ 1 := hw
    rw [hZ, LinearEquiv.symm_apply_apply, hw']
    intro h
    have := congrFun h ⟨0, hp⟩
    simp at this
  · rw [hZ, hZ]
    have e : Z2.symm (s.N k' g *ᵥ v) = s.N r g *ᵥ Z2.symm v := by
      apply Z2.injective
      rw [LinearEquiv.apply_symm_apply]
      show s.N k' g *ᵥ v = Y2 *ᵥ (s.N r g *ᵥ Z2.symm v)
      rw [Matrix.mulVec_mulVec, ← hY2i, ← Matrix.mulVec_mulVec]
      congr 1
      exact (Z2.apply_symm_apply v).symm
    rw [e, Matrix.mulVec_mulVec, ← hY1i, ← Matrix.mulVec_mulVec]

/-- **Equal labels give isomorphic natural modules.** -/
theorem iso_of_labB (B : BlkData memb R φ s.N) {k k' : ℕ} (hk : k < nbk (xOf memb φ))
    (hk' : k' < nbk (xOf memb φ)) (hl : labB ordA (xOf memb φ) k = labB ordA (xOf memb φ) k') :
    ∃ Y : Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k')) (ZMod R.p),
      Y ≠ 0 ∧ ∀ h, s.N k h * Y = Y * s.N k' h := by
  have := s.prime
  have hj : jOf ordA (xOf memb φ) k = jOf ordA (xOf memb φ) k' := congrArg Prod.fst hl
  have hn : isNat ordA (xOf memb φ) k = isNat ordA (xOf memb φ) k' := by
    have := congrArg Prod.snd hl
    simpa [labB] using this
  have hrr := s.jOf_eq B hk hk' hj
  obtain ⟨-, -, -, hFk, hr⟩ := s.jOf_facts B hk
  obtain ⟨-, -, -, hFk', hr'⟩ := s.jOf_facts B hk'
  set r := repOf ordA (xOf memb φ) k with hrdef
  cases hnk : isNat ordA (xOf memb φ) k
  · -- dual labels: neither is isomorphic to the representative
    have hnk' : isNat ordA (xOf memb φ) k' = false := hn ▸ hnk
    have hd : ∀ m, m < nbk (xOf memb φ) → repOf ordA (xOf memb φ) m = r →
        isNat ordA (xOf memb φ) m = false → B.S.dual m ≠ B.S.dual r := by
      intro m hm hmr hnm hdm
      have hFm := (s.jOf_facts B hm).2.2.2.1
      rw [hmr] at hFm
      have hfac : B.S.fac m = B.S.fac r := Fin.ext (by simp only [facF] at hFm hFk ⊢; omega)
      obtain ⟨Z, hZ⟩ := B.S.iso_of_eq hr hm hfac.symm hdm.symm
      obtain ⟨Y, hY, hYi⟩ := s.mat_of_iso hm Z (fun g v => by rw [← B.hSN]; exact hZ g v)
      have : isNat ordA (xOf memb φ) m = true := s.isNat_of B hm _ hmr ⟨Y, hY, hYi⟩
      rw [hnm] at this; exact absurd this (by simp)
    have h1 := hd k hk rfl hnk
    have h2 := hd k' hk' hrr.symm hnk'
    have hdd : B.S.dual k' = B.S.dual k := by
      revert h1 h2; cases B.S.dual k <;> cases B.S.dual k' <;> cases B.S.dual r <;> simp
    have hfac : B.S.fac k' = B.S.fac k := Fin.ext (by
      rw [← hrr] at hFk'
      simp only [facF] at hFk hFk' ⊢; omega)
    obtain ⟨Z, hZ⟩ := B.S.iso_of_eq hk' hk hfac hdd
    exact s.mat_of_iso hk Z (fun g v => by rw [← B.hSN]; exact hZ g v)
  · -- natural labels: both are isomorphic to the representative
    have hnk' : isNat ordA (xOf memb φ) k' = true := hn ▸ hnk
    obtain ⟨Y1, hY1, hY1i⟩ := (s.isNat_iff B hk).1 hnk
    obtain ⟨Y2, hY2, hY2i⟩ := (s.isNat_iff B hk').1 hnk'
    have key : ∀ r', r' = repOf ordA (xOf memb φ) k' →
        ∃ Y : Matrix (Fin (ndk (xOf memb φ) k')) (Fin (ndk (xOf memb φ) r')) (ZMod R.p),
          Y ≠ 0 ∧ ∀ h, s.N k' h * Y = Y * s.N r' h := by
      intro r' h; subst h; exact ⟨Y2, hY2, hY2i⟩
    obtain ⟨Y3, hY3, hY3i⟩ := key r hrr
    exact s.compose B hk hk' hr hY1 hY1i hY3 hY3i

/-- The decoded identification `yOf k` of the argument space of the label of `k` with `X_k`. -/
noncomputable abbrev Ymat (k : ℕ) :
    Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) (lbk ordA (xOf memb φ) k))) (ZMod R.p) :=
  decMat (decFp R.p) _ _ (yOf ordA (xOf memb φ) k)

/-- **`yOf k` is a bijective intertwiner** from the argument space of the label of `k` onto
`X_k`. -/
theorem yOf_spec (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ)) :
    (∀ h, s.N k h * Ymat (ordA := ordA) k = Ymat k * s.N (lbk ordA (xOf memb φ) k) h) ∧
      Function.Bijective (Ymat (memb := memb) (R := R) (φ := φ) (ordA := ordA) k *ᵥ ·) := by
  have := s.prime
  obtain ⟨-, hl, hlab, -⟩ := lbk_spec ordA (xOf memb φ) hk
  obtain ⟨Y, hY, hYi⟩ := s.iso_of_labB B hk hl hlab.symm
  have hne := s.homB_ne_nil hk hl hY hYi
  have hY' : Ymat (memb := memb) (R := R) (φ := φ) (ordA := ordA) k =
      unvecR (decVec (decFp R.p) (ndk (xOf memb φ) k * ndk (xOf memb φ) (lbk ordA (xOf memb φ) k))
        ((homB (xOf memb φ) k (lbk ordA (xOf memb φ) k)).headD [])) := by
    unfold Ymat yOf; rw [vecToMatR_dec]
  have hsol : ∀ h, s.N k h * Ymat (ordA := ordA) k = Ymat k * s.N (lbk ordA (xOf memb φ) k) h := by
    intro h
    obtain ⟨w, l, hwl⟩ := List.exists_cons_of_ne_nil hne
    have hw : w ∈ homB (xOf memb φ) k (lbk ordA (xOf memb φ) k) := by
      rw [hwl]; exact List.mem_cons_self
    rw [hY']
    rw [hwl, List.headD_cons]
    exact s.homB_sol hk hl hw h
  refine ⟨hsol, s.inter_bij B hk hl ?_ hsol⟩
  rw [hY']
  exact s.homB_head_ne hne

/-- The argument space of the label of `k` has the dimension of `X_k`. -/
theorem ndk_lbk (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ)) :
    ndk (xOf memb φ) (lbk ordA (xOf memb φ) k) = ndk (xOf memb φ) k := by
  have := s.prime
  exact dim_eq_of_bij (s.yOf_spec B hk).2

theorem labB_rep (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ)) :
    labB ordA (xOf memb φ) (repOf ordA (xOf memb φ) k) = (jOf ordA (xOf memb φ) k, false) := by
  have hr := (s.jOf_facts B hk).2.2.2.2
  unfold labB
  rw [s.jOf_repOf B hk, s.isNat_rep B hr (repOf_repOf ordA (xOf memb φ) (s.hS B) hk)]
  rfl

/-- **The argument space of a natural label is the representative of its factor.** -/
theorem lbk_nat (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ))
    (hn : (labB ordA (xOf memb φ) k).2 = false) :
    lbk ordA (xOf memb φ) k = repOf ordA (xOf memb φ) k := by
  obtain ⟨-, -, hrk, -, hr⟩ := s.jOf_facts B hk
  have hlab : labB ordA (xOf memb φ) (repOf ordA (xOf memb φ) k) = labB ordA (xOf memb φ) k := by
    rw [s.labB_rep B hk]
    unfold labB at hn ⊢
    simp only at hn
    rw [hn]
  obtain ⟨h1, -, h3, h4⟩ := lbk_spec ordA (xOf memb φ) hk
  have h5 := lbk_eq_of_labB ordA (xOf memb φ) hk hr hlab
  rcases lt_trichotomy (lbk ordA (xOf memb φ) k) (repOf ordA (xOf memb φ) k) with hlt | heq | hgt
  · exfalso
    have hm : lbk ordA (xOf memb φ) k < nbk (xOf memb φ) := by omega
    have hj : jOf ordA (xOf memb φ) (lbk ordA (xOf memb φ) k) = jOf ordA (xOf memb φ) k :=
      congrArg Prod.fst h3
    have := s.jOf_eq B hm hk hj
    have := (s.jOf_facts B hm).2.2.1
    omega
  · exact heq
  · exact absurd (h4 _ hgt) (by rw [hlab]; exact fun h => h rfl)

end Setup

end GroupIso.W6R4
