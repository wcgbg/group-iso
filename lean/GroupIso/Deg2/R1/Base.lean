import GroupIso.Deg2.R1.Search

/-!
# The call in adapted coordinates

`transport:the-induced-flag`, `rewrite:step-flag` (step R1(a) of `rewrite:common-algorithm`: "compute composition
flags of all active factors, including the inclusion and quotient maps"). Given adapted bases `B_i`
of the modules (`AdOK`), the call `bcCall f ad` has the generator matrices `B_i⁻¹ ρ_i(g) B_i` and
the vectors `T⁻¹ v` of `Z`, where `T` is the matrix of the `B_i` on the tensor module. It is a call
with the same group, transporter and parameters (`bcCall_ok'`), its representations are adapted
(block triangular with irreducible diagonal blocks), and invariant intermediate subspaces map back
by `T` (`bcCall_mid'`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

/-! ### Lists in normal form -/

section Normal

variable {p : ℕ} [hp : Fact p.Prime]

theorem dotP_lt (n : ℕ) (r v : FVec) : FpA.dotP p n r v < p := by
  unfold FpA.dotP
  have : ∀ (l : List ℕ) (a : ℕ), a < p → l.foldl (FpA.dotStep p r v) a < p := by
    intro l
    induction l with
    | nil => intro a ha; exact ha
    | cons x l ih => intro a _; exact ih _ (FpA.md_lt _)
  exact this _ 0 hp.out.pos

theorem wellFormed_matVecP (D : ℕ) (A : FMat) (v : FVec) :
    WellFormedVec p 1 D (FpA.matVecP p D A v) := by
  refine ⟨by simp [FpA.matVecP], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact dotP_lt _ _ _⟩

theorem wellFormed_matMulP (d : ℕ) (A B : FMat) :
    WellFormedMat p 1 d d (FpA.matMulP p d A B) := by
  refine ⟨by simp [FpA.matMulP], fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact dotP_lt _ _ _⟩

end Normal

theorem mem_map_inj {K M N : Type*} [Semiring K] [AddCommMonoid M] [Module K M] [AddCommMonoid N]
    [Module K N] {F : M →ₗ[K] N} (hF : Function.Injective F) {S : Submodule K M} {v : M} :
    F v ∈ S.map F ↔ v ∈ S :=
  ⟨fun ⟨_, hy, he⟩ => hF he ▸ hy, fun h => Submodule.mem_map_of_mem h⟩

variable {R : RootPar} {f : CallSt} {ad : List (FMat × FMat × List ℕ)}

/-! ### The adapted bases -/

theorem biMat_mul_bMat (had : AdOK R f ad) (i : ℕ) : biMat R f ad i * bMat R f ad i = 1 :=
  mul_eq_one_comm.1 (had.inv i)

/-- The representation in the adapted bases: `h ↦ B_i⁻¹ ρ_i(h) B_i`. -/
noncomputable def conjRep (had : AdOK R f ad)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) (i : ℕ) :
    f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p) where
  toFun h := biMat R f ad i * ρ i h * bMat R f ad i
  map_one' := by rw [map_one, mul_one, biMat_mul_bMat had]
  map_mul' g h := by
    rw [map_mul]
    calc biMat R f ad i * (ρ i g * ρ i h) * bMat R f ad i
        = biMat R f ad i * ρ i g * (bMat R f ad i * biMat R f ad i) * ρ i h * bMat R f ad i := by
          rw [had.inv i]; simp only [mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

theorem conjRep_apply (had : AdOK R f ad)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) (i : ℕ) (h : f.1.H) :
    conjRep had ρ i h = biMat R f ad i * ρ i h * bMat R f ad i := rfl

theorem conjRep_aux (had : AdOK R f ad)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) {i : ℕ}
    (hi : i < f.1.dims.length) (hk : kindOf f i ≠ 0) : conjRep had ρ i = ρ i := by
  have hB := (had.aux i hi hk).1
  have hBi : biMat R f ad i = 1 := by
    have := had.inv i
    rw [hB, one_mul] at this
    exact this
  ext1 h
  rw [conjRep_apply, hB, hBi, one_mul, mul_one]

/-- The matrices `as` decode to `biMat` and `ais` to their inverses. -/
theorem facOK_bi (had : AdOK R f ad) [Fact R.p.Prime] :
    FpA.FacOK R.p f.1.dims (ad.map fun a => a.2.1) (ad.map fun a => a.1) (biMat R f ad) := by
  intro k
  have e1 : (ad.map fun a => a.2.1).getD k [] = (ad.getD k ([], [], [])).2.1 := by
    by_cases hk : k < ad.length
    · rw [getD_map_lt _ _ _ hk, List.getD_eq_getElem _ _ hk]
    · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by omega)]
  have e2 : (ad.map fun a => a.1).getD k [] = (ad.getD k ([], [], [])).1 := by
    by_cases hk : k < ad.length
    · rw [getD_map_lt _ _ _ hk, List.getD_eq_getElem _ _ hk]
    · rw [List.getD_eq_default _ _ (by simpa using hk), List.getD_eq_default _ _ (by omega)]
  refine ⟨by rw [e1]; rfl, ?_⟩
  rw [e2]
  exact (Matrix.inv_eq_left_inv (had.inv k)).symm

theorem facOK_b (had : AdOK R f ad) [Fact R.p.Prime] :
    FpA.FacOK R.p f.1.dims (ad.map fun a => a.1) (ad.map fun a => a.2.1) (bMat R f ad) := by
  intro k
  have h := facOK_bi had k
  have h2 : (bMat R f ad k)⁻¹ = biMat R f ad k := Matrix.inv_eq_right_inv (had.inv k)
  refine ⟨h.2.trans (Matrix.inv_eq_left_inv (had.inv k)), ?_⟩
  exact h.1.trans h2.symm

/-- The matrix `T⁻¹` of the inverse adapted bases on the tensor module. -/
noncomputable abbrev tInvM (R : RootPar) (f : CallSt) (ad : List (FMat × FMat × List ℕ)) :
    Matrix (Fin f.1.D) (Fin f.1.D) (ZMod R.p) :=
  shapeMat R.p f.1.d (biMat R f ad) f.1.shape

/-- The matrix `T` of the adapted bases on the tensor module. -/
noncomputable abbrev tM (R : RootPar) (f : CallSt) (ad : List (FMat × FMat × List ℕ)) :
    Matrix (Fin f.1.D) (Fin f.1.D) (ZMod R.p) :=
  shapeMat R.p f.1.d (bMat R f ad) f.1.shape

theorem tM_mul_tInvM [Fact R.p.Prime] (had : AdOK R f ad) : tM R f ad * tInvM R f ad = 1 := by
  have h := (shapeMat_mul (p := R.p) (d := f.1.d) (bMat R f ad) (biMat R f ad) f.1.shape).symm
  simp only [had.inv] at h
  rw [shapeMat_one] at h
  exact h

theorem tInvM_mul_tM [Fact R.p.Prime] (had : AdOK R f ad) : tInvM R f ad * tM R f ad = 1 :=
  mul_eq_one_comm.1 (tM_mul_tInvM had)

theorem dec_tInvOf (hf : Pre f R) (had : AdOK R f ad) :
    decMat (decFp R.p) f.1.D f.1.D (tInvOf f ad) = tInvM R f ad := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  unfold tInvOf
  rw [hp, x_length hf]
  exact FpA.decMat_tensorMatP (facOK_bi had) f.1.shape

theorem dec_tOf (hf : Pre f R) (had : AdOK R f ad) :
    decMat (decFp R.p) f.1.D f.1.D (tOf f ad) = tM R f ad := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  unfold tOf
  rw [hp, x_length hf]
  exact FpA.decMat_tensorMatP (facOK_b had) f.1.shape

theorem tInvM_injective [Fact R.p.Prime] (had : AdOK R f ad) : Function.Injective (Matrix.toLin' (tInvM R f ad)) := by
  intro u v huv
  have := congrArg (Matrix.toLin' (tM R f ad)) huv
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, tM_mul_tInvM had, Matrix.one_mulVec] at this
  exact this

theorem tM_injective [Fact R.p.Prime] (had : AdOK R f ad) : Function.Injective (Matrix.toLin' (tM R f ad)) := by
  intro u v huv
  have := congrArg (Matrix.toLin' (tInvM R f ad)) huv
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, tInvM_mul_tM had, Matrix.one_mulVec] at this
  exact this

/-! ### The data of the call in adapted coordinates -/

theorem bc_vec (hf : Pre f R) (had : AdOK R f ad) (v : FVec) :
    decVec (decFp R.p) f.1.D (FpA.matVecP f.1.field.p f.1.x.length (tInvOf f ad) v) =
      (tInvM R f ad).mulVec (decVec (decFp R.p) f.1.D v) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  rw [hp, x_length hf, FpA.decVec_matVecP, dec_tInvOf hf had]

theorem bc_span (hf : Pre f R) (had : AdOK R f ad) (vs : List FVec) :
    spanVecs (decFp R.p) f.1.D (vs.map (FpA.matVecP f.1.field.p f.1.x.length (tInvOf f ad))) =
      (spanVecs (decFp R.p) f.1.D vs).map (Matrix.toLin' (tInvM R f ad)) := by
  unfold spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, by rw [Matrix.toLin'_apply, bc_vec hf had]⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, by rw [Matrix.toLin'_apply, bc_vec hf had]⟩

theorem bc_N (hf : Pre f R) (had : AdOK R f ad) :
    (bcCall f ad).1.Nsp (decFp R.p) = (f.1.Nsp (decFp R.p)).map (Matrix.toLin' (tInvM R f ad)) :=
  bc_span hf had f.1.N

theorem bc_P (hf : Pre f R) (had : AdOK R f ad) :
    (bcCall f ad).1.Psp (decFp R.p) = (f.1.Psp (decFp R.p)).map (Matrix.toLin' (tInvM R f ad)) :=
  bc_span hf had f.1.P

theorem bc_c (hf : Pre f R) (had : AdOK R f ad) (j : ℕ) :
    decVec (decFp R.p) (bcCall f ad).1.D ((bcCall f ad).1.c.getD j []) =
      (tInvM R f ad).mulVec (decVec (decFp R.p) f.1.D (f.1.c.getD j [])) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  by_cases hj : j < f.1.c.length
  · show decVec _ _ ((f.1.c.map _).getD j []) = _
    rw [getD_map_lt _ _ _ hj, List.getD_eq_getElem _ _ hj]
    exact bc_vec hf had _
  · show decVec _ _ ((f.1.c.map _).getD j []) = _
    rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]
    have e : (tInvM R f ad).mulVec (decVec (decFp R.p) f.1.D []) = 0 := by
      rw [FpA.decVec_nil, Matrix.mulVec_zero]
    rw [e]
    exact FpA.decVec_nil _

theorem bc_x (hf : Pre f R) (had : AdOK R f ad) :
    decVec (decFp R.p) (bcCall f ad).1.D (bcCall f ad).1.x =
      (tInvM R f ad).mulVec (decVec (decFp R.p) f.1.D f.1.x) :=
  bc_vec hf had f.1.x

theorem bc_y (hf : Pre f R) (had : AdOK R f ad) :
    decVec (decFp R.p) (bcCall f ad).1.D (bcCall f ad).1.y =
      (tInvM R f ad).mulVec (decVec (decFp R.p) f.1.D f.1.y) :=
  bc_vec hf had f.1.y

theorem bc_rep (hf : Pre f R) (had : AdOK R f ad)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) : (bcCall f ad).1.RepOK (decFp R.p) (conjRep (f := f) had ρ) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  intro i hi j hj σ hσ
  have h1 := hρ i hi j hj σ hσ
  have hjr : j < f.1.reps.length := by rw [hf.valid.reps_len]; exact hj
  have hjr' : j < (bcReps f.1.field.p f.1.dims ad f.1.reps).length := by
    simpa [bcReps] using hjr
  have h2 : ((bcReps f.1.field.p f.1.dims ad f.1.reps).map fun r =>
      decMat (decFp R.p) (f.1.d i) (f.1.d i) (r.getD i [])).getD j 1 =
      biMat R f ad i * (f.1.reps.map fun r =>
        decMat (decFp R.p) (f.1.d i) (f.1.d i) (r.getD i [])).getD j 1 * bMat R f ad i := by
    have hi' : i < f.1.dims.length := hi
    rw [getD_map_lt _ _ _ hjr, getD_map_lt _ _ _ hjr']
    simp only [bcReps, List.getElem_map]
    rw [getD_map_lt _ _ _ (by simpa using hi'), List.getElem_range]
    generalize f.1.reps[j] = q
    rw [hp]
    show decMat (decFp R.p) (f.1.d i) (f.1.d i) (FpA.matMulP R.p (f.1.d i) _
      (FpA.matMulP R.p (f.1.d i) _ _)) = _
    rw [FpA.decMat_matMulP, FpA.decMat_matMulP, Matrix.mul_assoc]
    rfl
  exact (congrArg (fun M => biMat R f ad i * M * bMat R f ad i) h1).trans h2.symm

theorem bc_L (hf : Pre f R) (had : AdOK R f ad)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) (h : (bcCall f ad).1.H) :
    (bcCall f ad).1.L (conjRep (f := f) had ρ) h = tInvM R f ad * f.1.L ρ h * tM R f ad := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  have e1 : (bcCall f ad).1.L (conjRep (f := f) had ρ) h = shapeMat f.1.field.p f.1.d
      (fun i => biMat R f ad i * ρ i h * bMat R f ad i) f.1.shape := rfl
  have e2 : f.1.L ρ h = shapeMat f.1.field.p f.1.d (fun i => ρ i h) f.1.shape := rfl
  rw [e1, e2, hp, shapeMat_mul, shapeMat_mul]
  rfl

theorem bc_L_mulVec (hf : Pre f R) (had : AdOK R f ad)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) (h : (bcCall f ad).1.H)
    (v : Fin f.1.D → ZMod R.p) :
    ((bcCall f ad).1.L (conjRep (f := f) had ρ) h).mulVec ((tInvM R f ad).mulVec v) =
      (tInvM R f ad).mulVec ((f.1.L ρ h).mulVec v) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have e := bc_L hf had ρ h
  have key : (tInvM R f ad * f.1.L ρ h * tM R f ad).mulVec ((tInvM R f ad).mulVec v) =
      (tInvM R f ad).mulVec ((f.1.L ρ h).mulVec v) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, tM_mul_tInvM had,
      Matrix.mul_one, Matrix.mulVec_mulVec]
  rw [e]
  exact key

/-- The translations in adapted coordinates form a cocycle. -/
theorem bc_cocycle (hf : Pre f R) (had : AdOK R f ad)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    {ch : f.1.H → Fin f.1.D → ZMod R.p} (hch : f.1.CocycleOK (decFp R.p) ρ ch) :
    (bcCall f ad).1.CocycleOK (decFp R.p) (conjRep (f := f) had ρ)
      (fun h => (tInvM R f ad).mulVec (ch h)) := by
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · rw [bc_N hf had]; exact Submodule.mem_map_of_mem (f := Matrix.toLin' _) (hch.1 h)
  · rw [bc_P hf had]
    refine ⟨_, hch.2.1 g h, ?_⟩
    have e1 := bc_L_mulVec hf had ρ g (ch h)
    simp only [Matrix.toLin'_apply]
    rw [Matrix.mulVec_sub, Matrix.mulVec_add, ← e1]
    rfl
  · rw [bc_P hf had]
    refine ⟨_, hch.2.2 j hj σ hσ, ?_⟩
    simp only [Matrix.toLin'_apply]
    rw [Matrix.mulVec_sub, bc_c hf had]
    rfl

/-- **The call in adapted coordinates is valid.** -/
theorem bc_valid (hf : Pre f R) (had : AdOK R f ad) :
    (bcCall f ad).1.ValidOver (decFp R.p) R.r := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hv := hf.valid
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  have hdeg : f.1.field.deg = 1 := by rw [hf.field]; rfl
  have hD := x_length hf
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hrep : ∀ ρ', (bcCall f ad).1.RepOK (decFp R.p) ρ' → ρ' = conjRep had ρ :=
    fun ρ' hρ' => rep_unique hρ' (bc_rep hf had hρ)
  refine ⟨hv.perms, by simp [bcCall, bcReps, hv.reps_len], fun r hr => ?_, ⟨_, bc_rep hf had hρ⟩,
    hv.factors, hv.degree, fun v hv' => ?_, ?_, fun ρ' hρ' h => ?_, fun ρ' hρ' => ?_, ?_, ?_,
    hv.budget⟩
  · simp only [bcCall, bcReps, List.mem_map] at hr
    obtain ⟨r0, -, rfl⟩ := hr
    refine ⟨by simp [bcCall], fun i hi => ?_⟩
    have hi' : i < f.1.dims.length := hi
    rw [getD_map_lt _ _ _ (by simpa using hi'), List.getElem_range]
    show WellFormedMat f.1.field.p f.1.field.deg _ _ _
    rw [hdeg, hp]
    exact wellFormed_matMulP _ _ _
  · show WellFormedVec f.1.field.p f.1.field.deg f.1.D v
    rw [hdeg, hp, ← hD]
    simp only [bcCall, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil,
      or_false] at hv'
    rcases hv' with ((⟨w, -, rfl⟩ | ⟨w, -, rfl⟩) | ⟨w, -, rfl⟩) | rfl | rfl <;>
      (rw [hp]; exact wellFormed_matVecP _ _ _)
  · rw [bc_N hf had, bc_P hf had]; exact Submodule.map_mono hv.P_le_N
  · rw [hrep ρ' hρ', bc_N hf had, bc_P hf had]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨_, (hv.invariant ρ hρ h).1 ⟨n, hn, rfl⟩, (bc_L_mulVec hf had ρ h n).symm⟩
    · rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨_, (hv.invariant ρ hρ h).2 ⟨n, hn, rfl⟩, (bc_L_mulVec hf had ρ h n).symm⟩
  · rw [hrep ρ' hρ']
    obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    exact ⟨_, bc_cocycle hf had hch⟩
  · rw [bc_x hf had, bc_N hf had]
    exact Submodule.mem_map_of_mem (f := Matrix.toLin' _) hv.x_mem
  · rw [bc_y hf had, bc_N hf had]
    exact Submodule.mem_map_of_mem (f := Matrix.toLin' _) hv.y_mem

/-- The transporter in adapted coordinates. -/
theorem bc_trans (hf : Pre f R) (had : AdOK R f ad)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    {ch : f.1.H → Fin f.1.D → ZMod R.p} :
    (bcCall f ad).1.Trans (decFp R.p) (conjRep (f := f) had ρ)
      (fun h => (tInvM R f ad).mulVec (ch h)) = f.1.Trans (decFp R.p) ρ ch := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  ext σ
  simp only [QTMTInst.Trans, Set.mem_ofPred_eq]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  rw [bc_P hf had, bc_x hf had, bc_y hf had, bc_L_mulVec hf had]
  have e : (tInvM R f ad).mulVec ((f.1.L ρ h).mulVec (decVec (decFp R.p) f.1.D f.1.x)) +
      (tInvM R f ad).mulVec (ch h) - (tInvM R f ad).mulVec (decVec (decFp R.p) f.1.D f.1.y) =
      Matrix.toLin' (tInvM R f ad) ((f.1.L ρ h).mulVec (decVec (decFp R.p) f.1.D f.1.x) + ch h -
        decVec (decFp R.p) f.1.D f.1.y) := by
    rw [Matrix.toLin'_apply, Matrix.mulVec_sub, Matrix.mulVec_add]
  have key := mem_map_inj (S := f.1.Psp (decFp R.p)) (tInvM_injective had)
    (v := (f.1.L ρ h).mulVec (decVec (decFp R.p) f.1.D f.1.x) + ch h -
      decVec (decFp R.p) f.1.D f.1.y)
  rw [← e] at key
  exact key

end GroupIso.Deg2.R1
