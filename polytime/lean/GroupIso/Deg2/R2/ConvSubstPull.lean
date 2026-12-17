import GroupIso.Deg2.R2.ConvSubstFam

/-!
# The substitution: the pulled back equation

`transport:transport-quotient-its-affine-equation`, `transport:preimage-quotient`. For a call `f` and
presentations `pres` with `SubstHyp`, the substituted instance `instN f pres r` is the pullback of
the instance of `f` along the tensor products `η`, `σ`, `ι` of the factor maps
(`substPullHyp`): the identities of `Deg2/R2/ConvSubstFam.lean` pass to the tensor products by
`shapeMatR_mul`, and the computed lists decode to these matrices and to the pulled back
subspaces. Hence (`Deg2/R2/ConvPull.lean`) the substituted instance has the same transporter and
`m`, and its promises hold.
-/

namespace GroupIso.Deg2.W3Convert

open Matrix GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.Alg

variable {R : RootPar} {f : CallSt} {pres : List (Option AuxPres)}

/-! ### List arithmetic -/

section Arith

variable {p : ℕ} [Fact p.Prime]

theorem decVec_matVecR (R C : ℕ) (A : FMat) (v : FVec) :
    decVec (decFp p) R (matVecR p R C A v) = decMat (decFp p) R C A *ᵥ decVec (decFp p) C v := by
  funext i
  simp only [decVec, matVecR, Matrix.mulVec, dotProduct]
  rw [getD_map_range _ _ i.2, decFp_singleton, cast_dotP]
  rfl

theorem decVec_colL (n k : ℕ) (B : FMat) (hk : k < n) :
    decVec (decFp p) n (colL n k B) = decMat (decFp p) n n B *ᵥ Pi.single ⟨k, hk⟩ 1 := by
  rw [← col_mulVec]
  funext i
  simp only [decVec, colL]
  rw [getD_map_range _ _ i.2]
  rfl

theorem spanVecs_append' (n : ℕ) (l₁ l₂ : List FVec) :
    spanVecs (decFp p) n (l₁ ++ l₂) = spanVecs (decFp p) n l₁ ⊔ spanVecs (decFp p) n l₂ := by
  unfold spanVecs
  rw [← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

theorem spanVecs_map' {n N : ℕ} (vs : List FVec) (g : FVec → FVec)
    (A : Matrix (Fin N) (Fin n) (ZMod p))
    (hg : ∀ v, decVec (decFp p) N (g v) = A *ᵥ decVec (decFp p) n v) :
    spanVecs (decFp p) N (vs.map g) = (spanVecs (decFp p) n vs).map (Matrix.toLin' A) := by
  unfold spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, by rw [Matrix.toLin'_apply, hg]⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, by rw [Matrix.toLin'_apply, hg]⟩

end Arith

/-! ### Dimensions -/

section Dims

theorem dN_le (hs : SubstHyp R f pres) (k : ℕ) : dN f pres k ≤ 3 * f.1.d k := by
  by_cases hk : k < f.1.dims.length
  · rcases hpk : pres.getD k none with _ | pr
    · rw [dN_none hpk]; omega
    · rw [dN_some hk hpk]; exact (hs.conv k pr hpk).2.2.2.dim_le
  · rw [dN_ge f pres (by omega)]; omega

theorem compDim_dN_le (hs : SubstHyp R f pres) (c : Component) :
    compDim (dN f pres) c ≤ 3 ^ c.length * compDim f.1.d c := by
  induction c with
  | nil => simp [compDim]
  | cons x c ih =>
    rw [compDim_cons, compDim_cons, List.length_cons, pow_succ]
    calc dN f pres x.idx * compDim (dN f pres) c
        ≤ (3 * f.1.d x.idx) * (3 ^ c.length * compDim f.1.d c) :=
          Nat.mul_le_mul (dN_le hs x.idx) ih
      _ = 3 ^ c.length * 3 * (f.1.d x.idx * compDim f.1.d c) := by ring

theorem compDim_le_cap (hs : SubstHyp R f pres) {c : Component} (hc : c ∈ f.1.shape) :
    compDim (dN f pres) c ≤ capN f R.r := by
  have hlen : c.length ≤ R.r := (TensorShape.length_le_degree hc).trans hs.pre.valid.degree
  have hD : compDim f.1.d c ≤ f.1.D := compDim_le_shapeDim _ _ c hc
  rw [capN, oldD, (hs.pre.valid.vecs_wf f.1.x (by simp)).1]
  calc compDim (dN f pres) c ≤ 3 ^ c.length * compDim f.1.d c := compDim_dN_le hs c
    _ ≤ 3 ^ R.r * f.1.D := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hlen) hD

theorem foldl_add_eq {α : Type*} (g : α → ℕ) (l : List α) (a : ℕ) :
    l.foldl (fun acc c => acc + g c) a = a + (l.map g).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

/-- **The dimension of the new tensor module.** -/
theorem newD_eq_D (hs : SubstHyp R f pres) : newD f pres R.r = (instN f pres R.r).D := by
  have : ∀ c ∈ f.1.shape, capDim (capN f R.r) (dimsN f pres) (c.map toT) =
      compDim (dN f pres) c := fun c hc => by
    rw [capDim_eq _ c, min_eq_left
      ((compDim_le_cap hs hc).trans (Nat.le_succ _))]
  rw [newD, foldl_add_eq, zero_add, shapeT, List.map_map]
  show _ = ((f.1.shape).map (compDim (dN f pres))).sum
  congr 1
  exact List.map_congr_left fun c hc => this c hc

theorem oldD_eq_D (hs : SubstHyp R f pres) : oldD f = f.1.D := (hs.pre.valid.vecs_wf f.1.x (by simp)).1

end Dims

/-! ### The tensor matrices -/

section Tensor

variable [Fact R.p.Prime]

variable (f pres)

/-- `η`. -/
noncomputable abbrev etaT (p : ℕ) : Matrix (Fin (shapeDim f.1.d f.1.shape))
    (Fin (shapeDim (dN f pres) f.1.shape)) (ZMod p) :=
  shapeMatR f.1.d (dN f pres) (etaNf f pres p) (etaDf f pres p) f.1.shape

/-- `σ`. -/
noncomputable abbrev sigT (p : ℕ) : Matrix (Fin (shapeDim (dN f pres) f.1.shape))
    (Fin (shapeDim f.1.d f.1.shape)) (ZMod p) :=
  shapeMatR (dN f pres) f.1.d (sigNf f pres p) (sigDf f pres p) f.1.shape

/-- `ι`. -/
noncomputable abbrev iotT (p : ℕ) : Matrix (Fin (shapeDim (dN f pres) f.1.shape))
    (Fin (shapeDim (dN f pres) f.1.shape)) (ZMod p) :=
  shapeMatR (dN f pres) (dN f pres) (iotNf f pres p) (iotDf f pres p) f.1.shape

variable {f pres}

theorem etaT_sigT (hs : SubstHyp R f pres) : etaT f pres R.p * sigT f pres R.p = 1 := by
  have := (⟨hs.pre.prime⟩ : Fact R.p.Prime)
  rw [etaT, sigT, ← shapeMatR_mul]
  have e1 : (fun k => etaNf f pres R.p k * sigNf f pres R.p k) = fun _ => 1 :=
    funext fun k => (famQS hs k).1
  have e2 : (fun k => etaDf f pres R.p k * sigDf f pres R.p k) = fun _ => 1 :=
    funext fun k => (famQS hs k).2
  rw [e1, e2]
  exact shapeMatR_one _

theorem sigT_mem (hs : SubstHyp R f pres) (v : Fin (shapeDim f.1.d f.1.shape) → ZMod R.p) :
    sigT f pres R.p *ᵥ v ∈ Z0 (iotT f pres R.p) := by
  choose XN hXN using fun k => (famRange hs k).1
  choose XD hXD using fun k => (famRange hs k).2
  have e : sigT f pres R.p = iotT f pres R.p * shapeMatR (dN f pres) f.1.d XN XD f.1.shape := by
    rw [sigT, iotT, ← shapeMatR_mul]
    congr 1
    · exact funext hXN
    · exact funext hXD
  rw [e, ← Matrix.mulVec_mulVec]
  exact mem_Z0.2 ⟨_, rfl⟩

theorem L_eq_shapeMatR (hf : Pre f R) {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (h : f.1.H) : f.1.L ρ h = shapeMatR f.1.d f.1.d (fun i => ρ i h) (fun i => ((ρ i h)⁻¹)ᵀ) f.1.shape := by
  have := (⟨hf.prime⟩ : Fact R.p.Prime)
  unfold QTMTInst.L
  rw [pF_eq hf]
  exact shapeMat_eq_shapeMatR _ _ _

theorem LN_eq_shapeMatR (hf : Pre f R) {r : ℕ}
    {ρ' : (i : ℕ) → f.1.H →* Matrix (Fin (dN f pres i)) (Fin (dN f pres i)) (ZMod R.p)}
    (h : f.1.H) : (instN f pres r).L ρ' h =
      shapeMatR (dN f pres) (dN f pres) (fun i => ρ' i h) (fun i => ((ρ' i h)⁻¹)ᵀ) f.1.shape := by
  have := (⟨hf.prime⟩ : Fact R.p.Prime)
  unfold QTMTInst.L
  show shapeMat f.1.field.p (dN f pres) (fun i => ρ' i h) f.1.shape = _
  rw [pF_eq hf]
  exact shapeMat_eq_shapeMatR _ _ _

/-- The matrix of an element on the new tensor module. -/
noncomputable abbrev LT (f : CallSt) (pres : List (Option AuxPres)) (p : ℕ)
    (ρ' : (i : ℕ) → f.1.H →* Matrix (Fin (dN f pres i)) (Fin (dN f pres i)) (ZMod p)) (h : f.1.H) :
    Matrix (Fin (shapeDim (dN f pres) f.1.shape)) (Fin (shapeDim (dN f pres) f.1.shape)) (ZMod p) :=
  shapeMatR (dN f pres) (dN f pres) (fun i => ρ' i h) (fun i => ((ρ' i h)⁻¹)ᵀ) f.1.shape

/-- The matrix of an element on the old tensor module. -/
noncomputable abbrev LF (f : CallSt) (p : ℕ)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod p)) (h : f.1.H) :
    Matrix (Fin (shapeDim f.1.d f.1.shape)) (Fin (shapeDim f.1.d f.1.shape)) (ZMod p) :=
  shapeMatR f.1.d f.1.d (fun i => ρ i h) (fun i => ((ρ i h)⁻¹)ᵀ) f.1.shape

theorem substEquiv (hs : SubstHyp R f pres)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ)
    {ρ' : (i : ℕ) → f.1.H →* Matrix (Fin (dN f pres i)) (Fin (dN f pres i)) (ZMod R.p)}
    (hρ' : (instN f pres R.r).RepOK (decFp R.p) ρ') (h : f.1.H) :
    etaT f pres R.p * LT f pres R.p ρ' h * iotT f pres R.p =
      LF f R.p ρ h * etaT f pres R.p * iotT f pres R.p := by
  rw [LF, LT, etaT, iotT, ← shapeMatR_mul, ← shapeMatR_mul,
    ← shapeMatR_mul, ← shapeMatR_mul]
  congr 1
  · exact funext fun k => (famEquiv hs hρ hρ' k h).1
  · exact funext fun k => (famEquiv hs hρ hρ' k h).2

theorem substInv (hs : SubstHyp R f pres)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ)
    {ρ' : (i : ℕ) → f.1.H →* Matrix (Fin (dN f pres i)) (Fin (dN f pres i)) (ZMod R.p)}
    (hρ' : (instN f pres R.r).RepOK (decFp R.p) ρ') (h : f.1.H) (z) (hz : z ∈ Z0 (iotT f pres R.p)) :
    LT f pres R.p ρ' h *ᵥ z ∈ Z0 (iotT f pres R.p) := by
  choose XN hXN using fun k => (famInv hs hρ hρ' k h).1
  choose XD hXD using fun k => (famInv hs hρ hρ' k h).2
  have e : LT f pres R.p ρ' h * iotT f pres R.p =
      iotT f pres R.p * shapeMatR (dN f pres) (dN f pres) XN XD f.1.shape := by
    rw [LT, iotT, ← shapeMatR_mul, ← shapeMatR_mul]
    congr 1
    · exact funext hXN
    · exact funext hXD
  obtain ⟨u, rfl⟩ := mem_Z0.1 hz
  rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec]
  exact mem_Z0.2 ⟨_, rfl⟩

end Tensor

/-! ### Decoding the computed lists -/

section Decode

variable [Fact R.p.Prime]

variable (f pres) in
/-- The dimension of the old tensor module. -/
abbrev DO : ℕ := shapeDim f.1.d f.1.shape

variable (f pres) in
/-- The dimension of the new tensor module. -/
abbrev DN : ℕ := shapeDim (dN f pres) f.1.shape

omit [Fact R.p.Prime] in
theorem newD_eq_DN (hs : SubstHyp R f pres) : newD f pres R.r = DN f pres := newD_eq_D hs

omit [Fact R.p.Prime] in
theorem oldD_eq_DO (hs : SubstHyp R f pres) : oldD f = DO f := oldD_eq_D hs

theorem decMat_etaM (hs : SubstHyp R f pres) :
    decMat (decFp R.p) (DO f) (DN f pres) (etaM f pres R.r) = etaT f pres R.p := by
  unfold etaM
  rw [pF_eq hs.pre, oldD_eq_DO hs, newD_eq_DN hs]
  exact decMat_tensorMatR (fun k => ⟨rfl, rfl⟩) f.1.shape

theorem decMat_sigM (hs : SubstHyp R f pres) :
    decMat (decFp R.p) (DN f pres) (DO f) (sigM f pres R.r) = sigT f pres R.p := by
  unfold sigM
  rw [pF_eq hs.pre, oldD_eq_DO hs, newD_eq_DN hs]
  exact decMat_tensorMatR (fun k => ⟨rfl, rfl⟩) f.1.shape

theorem decMat_iotM (hs : SubstHyp R f pres) :
    decMat (decFp R.p) (DN f pres) (DN f pres) (iotM f pres R.r) = iotT f pres R.p := by
  unfold iotM
  rw [pF_eq hs.pre, newD_eq_DN hs]
  exact decMat_tensorMatR (fun k => ⟨rfl, rfl⟩) f.1.shape

theorem decVec_sigV (hs : SubstHyp R f pres) (v : FVec) :
    decVec (decFp R.p) (DN f pres) (sigV f pres R.r v) =
      sigT f pres R.p *ᵥ decVec (decFp R.p) (DO f) v := by
  unfold sigV
  rw [pF_eq hs.pre, newD_eq_DN hs, oldD_eq_DO hs, decVec_matVecR, decMat_sigM hs]

theorem decVec_kerV (hs : SubstHyp R f pres) {k : ℕ} (hk : k < DN f pres) :
    decVec (decFp R.p) (DN f pres) (kerV f pres R.r k) =
      (1 - sigT f pres R.p * etaT f pres R.p) *ᵥ (iotT f pres R.p *ᵥ Pi.single ⟨k, hk⟩ 1) := by
  unfold kerV
  rw [pF_eq hs.pre, newD_eq_DN hs, decVec_vecAddP, decVec_vecNegP, decVec_sigV hs,
    oldD_eq_DO hs, decVec_matVecR, decMat_etaM hs, decVec_colL _ _ _ hk, decMat_iotM hs]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  abel

theorem spanVecs_kerVs (hs : SubstHyp R f pres) :
    spanVecs (decFp R.p) (DN f pres) (kerVs f pres R.r) =
      (Z0 (iotT f pres R.p)).map (Matrix.toLin' (1 - sigT f pres R.p * etaT f pres R.p)) := by
  rw [Z0, Matrix.range_toLin', Submodule.map_span, spanVecs]
  congr 1
  ext w
  simp only [kerVs, List.mem_map, List.mem_range, Set.mem_ofPred_eq, Set.mem_image,
    Set.mem_range]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rw [newD_eq_DN hs] at hk
    refine ⟨_, ⟨⟨k, hk⟩, rfl⟩, ?_⟩
    rw [decVec_kerV hs hk, Matrix.toLin'_apply, ← col_mulVec]
    rfl
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨_, ⟨k, by rw [newD_eq_DN hs]; exact k.2, rfl⟩, ?_⟩
    rw [decVec_kerV hs k.2, Matrix.toLin'_apply, ← col_mulVec]
    rfl

end Decode

end GroupIso.Deg2.W3Convert
