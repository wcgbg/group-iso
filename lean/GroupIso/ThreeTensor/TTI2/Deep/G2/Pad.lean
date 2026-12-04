import GroupIso.ThreeTensor.TTI2.Deep.G2.Main

/-!
# Step G2: listing the original modules several times

Not a section of the paper: a tool for the presentation of Step G2 (`tensor:G2`) in the
cases of `tensor:degree-two-exit` where the catalogue module is an argument
`R_i = A_i` with its one-summand decomposition. The paper bounds the image `G_i` by `p^{O(d)}`,
where the constant in `O(d)` depends on the threshold constant `C_*` (`|S_i/Z(S_i)| ≤ T_cl`,
`tensor:degree-two-exit`), and the presentation has "original representation dimension `O(d)`"
(`tensor:degree-two-exit`). In Lean the summand-stabilizer constant `β` of
`quadratic:evaluation-problem` is fixed before the threshold constant (`G2Pres κ β C`), and the
original dimension of a presentation is the total dimension `Σ_i dim V_i` of its listed original
modules (`EvalQTMTInst.d`). Listing the modules of the call `2^j` times (`padI j`) multiplies this
dimension by `2^j`, so that `|G_i| ≤ p^{c d}` becomes `|G_i| ≤ p^{β · 2^j d}` for `β 2^j ≥ c`.
The repeated modules carry the same representation of `H`; the tensor module only uses the
first three, so the comparison is unchanged.

* `dupI`: the instance listing every module twice (and the budget squared); `padI j = dupI^[j]`.
* `dupI_valid`, `tr_dupI`: a valid degree-3 instance over `F_p` of the form of a call stays valid,
  with the same transporter; `padI_valid`, `tr_padI`.
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.Deg2.Alg (CallSt instM tr pOf)
open GroupIso.W10DeepG2 (MEq castHom castE meq_castHom meq_of_idx shapeMat_meq
  shapeMat_meq_of_eq spanVecs_cast decVec_cast getD_map_lt)

/-- A list of generator matrices listed twice. -/
def dupR (r : List FMat) : List FMat := r ++ r

/-- **The instance listing every module twice**, with the budget squared. -/
abbrev dupI (I : QTMTInst) : QTMTInst where
  field := I.field
  m := I.m
  gens := I.gens
  dims := I.dims ++ I.dims
  reps := I.reps.map dupR
  shape := I.shape
  P := I.P
  N := I.N
  c := I.c
  x := I.x
  y := I.y
  budget := I.budget * I.budget

/-- **The instance listing every module `2^j` times.** -/
def padI (j : ℕ) (I : QTMTInst) : QTMTInst := dupI^[j] I

/-- The module of `I` listed as the module `i` of `dupI I`. -/
def tauD (n i : ℕ) : ℕ := if i < n then i else i - n

theorem tauD_lt {n i : ℕ} (hi : i < 2 * n) : tauD n i < n := by
  unfold tauD; split_ifs <;> omega

theorem tauD_of_lt {n i : ℕ} (hi : i < n) : tauD n i = i := by
  simp [tauD, hi]

section Basic

variable {I : QTMTInst}

theorem dupI_dims_length : (dupI I).dims.length = 2 * I.dims.length := by
  simp; ring

theorem dupI_d (i : ℕ) : (dupI I).d i = I.d (tauD I.dims.length i) := by
  simp only [QTMTInst.d, tauD]
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_append_right _ _ _ _ (by omega)]

theorem dupI_d_of_lt {i : ℕ} (hi : i < I.dims.length) : (dupI I).d i = I.d i := by
  rw [dupI_d, tauD_of_lt hi]

theorem dupI_dims_sum : (dupI I).dims.sum = 2 * I.dims.sum := by
  simp; ring

theorem dupR_getD {r : List FMat} {n : ℕ} (hr : r.length = n) (i : ℕ) :
    (dupR r).getD i [] = r.getD (tauD n i) [] := by
  unfold dupR tauD
  split_ifs with h
  · exact List.getD_append _ _ _ _ (by omega)
  · rw [List.getD_append_right _ _ _ _ (by omega), hr]

theorem dupI_D (hsh : I.shape = rootShape) (hs : 3 ≤ I.dims.length) : (dupI I).D = I.D := by
  have e1 : (dupI I).D = (dupI I).d 0 * ((dupI I).d 1 * ((dupI I).d 2 * 1)) + 0 := by
    show shapeDim (dupI I).d I.shape = _
    rw [hsh]; rfl
  have e2 : I.D = I.d 0 * (I.d 1 * (I.d 2 * 1)) + 0 := by rw [QTMTInst.D, hsh]; rfl
  rw [e1, e2, dupI_d_of_lt (by omega : 0 < I.dims.length),
    dupI_d_of_lt (by omega : 1 < I.dims.length), dupI_d_of_lt (by omega : 2 < I.dims.length)]

end Basic

/-! ### Representations -/

section Rep

variable {I : QTMTInst} {K : Type*} [CommRing K]

/-- **The representation of `dupI I`** from a representation `ρ` of `I`: the module `i` of
`dupI I` is the module `tauD s i` of `I`. -/
noncomputable def repD (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (i : ℕ) :
    (dupI I).H →* Matrix (Fin ((dupI I).d i)) (Fin ((dupI I).d i)) K :=
  castHom (dupI_d i).symm (ρ (tauD I.dims.length i))

theorem repOK_repD {dec : FElt → K} (hlen : I.reps.length = I.gens.length)
    (hwf : ∀ r ∈ I.reps, r.length = I.dims.length)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K} (hρ : I.RepOK dec ρ) :
    (dupI I).RepOK dec (repD ρ) := by
  intro i hi j hj σ hσ
  rw [dupI_dims_length] at hi
  have hti := tauD_lt hi
  have e := hρ _ hti j hj σ hσ
  have hjr : j < I.reps.length := hlen ▸ hj
  rw [getD_map_lt _ _ _ [] hjr] at e
  have e2 : ((dupI I).reps.map fun r => decMat dec ((dupI I).d i)
      ((dupI I).d i) (r.getD i [])).getD j 1 = decMat dec ((dupI I).d i)
      ((dupI I).d i) ((I.reps.getD j []).getD (tauD I.dims.length i) []) := by
    change ((I.reps.map dupR).map fun r => decMat dec ((dupI I).d i)
      ((dupI I).d i) (r.getD i [])).getD j 1 = _
    rw [List.map_map, getD_map_lt _ _ _ [] hjr, Function.comp_apply,
      dupR_getD (hwf _ (by rw [List.getD_eq_getElem _ _ hjr]; exact List.getElem_mem hjr))]
  rw [e2]
  ext a b
  exact congrFun (congrFun e (Fin.cast (dupI_d i) a)) (Fin.cast (dupI_d i) b)

theorem meq_L_dup (hsh : I.shape = rootShape) (hs : 3 ≤ I.dims.length)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (h : I.H) :
    MEq (I.L ρ h) ((dupI I).L (repD ρ) h) := by
  have hf : ∀ i < 3, MEq (ρ i h) (repD (I := I) ρ i h) :=
    fun i hi => (meq_of_idx (fun i => ρ i h) (tauD_of_lt (by omega)).symm).trans
      (meq_castHom _ _ _)
  refine (shapeMat_meq_of_eq _ _ _ hsh).trans (shapeMat_meq _ ?_)
  show List.Forall₂ _ rootShape I.shape
  rw [hsh]
  simp only [rootShape, List.forall₂_cons, List.forall₂_nil_left_iff, and_true]
  exact ⟨⟨rfl, rfl, hf 0 (by norm_num)⟩, ⟨rfl, rfl, hf 1 (by norm_num)⟩,
    ⟨rfl, rfl, hf 2 (by norm_num)⟩⟩

end Rep

/-! ### Transfer of the affine data -/

section Transfer

variable {I : QTMTInst} {K : Type*} [CommRing K] (dec : FElt → K)
  (hsh : I.shape = rootShape) (hs : 3 ≤ I.dims.length)

include hsh hs

omit hsh hs in
/-- The cast `Z → Z` of `dupI I`. -/
noncomputable abbrev eD (K : Type*) [CommRing K] (hsh : I.shape = rootShape)
    (hs : 3 ≤ I.dims.length) : (Fin I.D → K) ≃ₗ[K] (Fin (dupI I).D → K) :=
  castE (dupI_D hsh hs).symm

theorem Nsp_dup : (dupI I).Nsp dec = (I.Nsp dec).map (eD K hsh hs : _ →ₗ[K] _) :=
  spanVecs_cast dec _ I.N

theorem Psp_dup : (dupI I).Psp dec = (I.Psp dec).map (eD K hsh hs : _ →ₗ[K] _) :=
  spanVecs_cast dec _ I.P

theorem decVec_dup (v : FVec) : decVec dec (dupI I).D v = eD K hsh hs (decVec dec I.D v) :=
  decVec_cast dec _ v

theorem mem_map_eD {S : Submodule K (Fin I.D → K)} {v : Fin I.D → K} :
    eD K hsh hs v ∈ S.map (eD K hsh hs : _ →ₗ[K] _) ↔ v ∈ S := by
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

theorem L_dup (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (h : I.H)
    (v : Fin I.D → K) :
    (dupI I).L (repD ρ) h *ᵥ eD K hsh hs v = eD K hsh hs (I.L ρ h *ᵥ v) :=
  (meq_L_dup hsh hs ρ h).mulVec v

theorem L_dup_symm (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (h : I.H)
    (v : Fin (dupI I).D → K) :
    I.L ρ h *ᵥ (eD K hsh hs).symm v = (eD K hsh hs).symm ((dupI I).L (repD ρ) h *ᵥ v) := by
  have e := L_dup hsh hs ρ h ((eD K hsh hs).symm v)
  rw [LinearEquiv.apply_symm_apply] at e
  rw [e, LinearEquiv.symm_apply_apply]

theorem cocycle_fwd_dup {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K}
    {ch : I.H → Fin I.D → K} (hc : I.CocycleOK dec ρ ch) :
    (dupI I).CocycleOK dec (repD ρ) (fun h => eD K hsh hs (ch h)) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · rw [Nsp_dup dec hsh hs]
    exact Submodule.mem_map_of_mem (h1 h)
  · show eD K hsh hs (ch (g * h)) - (eD K hsh hs (ch g) +
      (dupI I).L (repD ρ) g *ᵥ eD K hsh hs (ch h)) ∈ (dupI I).Psp dec
    rw [Psp_dup dec hsh hs, L_dup hsh hs ρ g (ch h), ← map_add, ← map_sub]
    exact Submodule.mem_map_of_mem (h2 g h)
  · rw [Psp_dup dec hsh hs]
    change eD K hsh hs (ch _) - decVec dec (dupI I).D (I.c.getD j []) ∈ _
    rw [decVec_dup dec hsh hs, ← map_sub]
    exact Submodule.mem_map_of_mem (h3 j hj σ hσ)

theorem cocycle_bwd_dup {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K}
    {ch : (dupI I).H → Fin (dupI I).D → K} (hc : (dupI I).CocycleOK dec (repD ρ) ch) :
    I.CocycleOK dec ρ (fun h => (eD K hsh hs).symm (ch h)) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · have := h1 h
    rw [Nsp_dup dec hsh hs, Submodule.mem_map_equiv] at this
    exact this
  · have := h2 g h
    rw [Psp_dup dec hsh hs, Submodule.mem_map_equiv] at this
    show (eD K hsh hs).symm (ch (g * h)) - ((eD K hsh hs).symm (ch g) +
      I.L ρ g *ᵥ (eD K hsh hs).symm (ch h)) ∈ I.Psp dec
    rw [L_dup_symm hsh hs ρ g (ch h)]
    rw [map_sub, map_add] at this
    exact this
  · have := h3 j hj σ hσ
    rw [Psp_dup dec hsh hs, Submodule.mem_map_equiv] at this
    change (eD K hsh hs).symm (_ - decVec dec (dupI I).D (I.c.getD j [])) ∈ _ at this
    rw [map_sub, decVec_dup dec hsh hs, LinearEquiv.symm_apply_apply] at this
    exact this

theorem trans_fwd_dup {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K}
    {ch : I.H → Fin I.D → K} {σ : Equiv.Perm (Fin I.m)} :
    σ ∈ (dupI I).Trans dec (repD ρ) (fun h => eD K hsh hs (ch h)) ↔ σ ∈ I.Trans dec ρ ch := by
  have key : ∀ h : I.H, (dupI I).L (repD ρ) h *ᵥ decVec dec (dupI I).D I.x +
      eD K hsh hs (ch h) - decVec dec (dupI I).D I.y =
      eD K hsh hs (I.L ρ h *ᵥ decVec dec I.D I.x + ch h - decVec dec I.D I.y) := by
    intro h
    rw [decVec_dup dec hsh hs, decVec_dup dec hsh hs, L_dup hsh hs ρ h (decVec dec I.D I.x),
      map_sub, map_add]
  constructor
  · rintro ⟨h, rfl, hm⟩
    refine ⟨h, rfl, ?_⟩
    have hm' : (dupI I).L (repD ρ) h *ᵥ decVec dec (dupI I).D I.x +
        eD K hsh hs (ch h) - decVec dec (dupI I).D I.y ∈ (dupI I).Psp dec := hm
    rw [key h, Psp_dup dec hsh hs, mem_map_eD] at hm'
    exact hm'
  · rintro ⟨h, rfl, hm⟩
    refine ⟨h, rfl, ?_⟩
    show (dupI I).L (repD ρ) h *ᵥ decVec dec (dupI I).D I.x +
        eD K hsh hs (ch h) - decVec dec (dupI I).D I.y ∈ (dupI I).Psp dec
    rw [key h, Psp_dup dec hsh hs, mem_map_eD]
    exact hm

end Transfer

/-! ### Validity and transporter -/

section Valid

variable {I : QTMTInst}

/-- **`dupI I` is a valid degree-3 instance over `F_p`.** -/
theorem dupI_valid (hI : I.ValidFp 3) (hsh : I.shape = rootShape) (hs : 3 ≤ I.dims.length) :
    (dupI I).ValidFp 3 := by
  obtain ⟨hp, hF, hV⟩ := hI
  have hdeg : I.field.deg = 1 := by rw [hF]; rfl
  have hD := dupI_D hsh hs
  have hwf : ∀ r ∈ I.reps, r.length = I.dims.length := fun r hr => (hV.reps_wf r hr).1
  refine ⟨hp, hF, ?_⟩
  obtain ⟨ρ₀, hρ₀⟩ := hV.rep
  have hρJ := repOK_repD hV.reps_len hwf hρ₀
  have huniq : ∀ ρ', (dupI I).RepOK (decFp (dupI I).field.p) ρ' → ρ' = repD ρ₀ :=
    fun ρ' h => GroupIso.Deg2.W3Cl.repOK_unique h hρJ
  set dec := decFp I.field.p
  refine
    { perms := hV.perms
      reps_len := by simp [hV.reps_len]
      reps_wf := ?_
      rep := ⟨repD ρ₀, hρJ⟩
      factors := ?_
      degree := hV.degree
      vecs_wf := ?_
      P_le_N := ?_
      invariant := ?_
      cocycle := ?_
      x_mem := ?_
      y_mem := ?_
      budget := ?_ }
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨by simp [dupR, hwf r hr], fun i hi => ?_⟩
    rw [dupI_dims_length] at hi
    rw [dupR_getD (hwf r hr), dupI_d]
    exact (hV.reps_wf r hr).2 _ (tauD_lt hi)
  · intro c hc f hf
    have := hV.factors c hc f hf
    rw [dupI_dims_length]; omega
  · intro v hv
    have : v ∈ I.P ++ I.N ++ I.c ++ [I.x, I.y] := hv
    have h := hV.vecs_wf v this
    change WellFormedVec _ _ (dupI I).D v
    rw [hD]
    exact h
  · change (dupI I).Psp dec ≤ (dupI I).Nsp dec
    rw [Psp_dup dec hsh hs, Nsp_dup dec hsh hs]
    exact Submodule.map_mono hV.P_le_N
  · intro ρ' hρ' h
    rw [huniq ρ' hρ']
    change ((dupI I).Nsp dec).map _ ≤ (dupI I).Nsp dec ∧
      ((dupI I).Psp dec).map _ ≤ (dupI I).Psp dec
    have key : ∀ S : Submodule (ZMod I.field.p) (Fin I.D → ZMod I.field.p),
        S.map (Matrix.toLin' (I.L ρ₀ h)) ≤ S →
        (S.map (eD (ZMod I.field.p) hsh hs : _ →ₗ[ZMod I.field.p] _)).map
          (Matrix.toLin' ((dupI I).L (repD ρ₀) h)) ≤
          S.map (eD (ZMod I.field.p) hsh hs : _ →ₗ[ZMod I.field.p] _) := by
      intro S hS
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [Matrix.toLin'_apply]
      change (dupI I).L (repD ρ₀) h *ᵥ eD (ZMod I.field.p) hsh hs v ∈ _
      rw [L_dup hsh hs ρ₀ h v]
      exact Submodule.mem_map_of_mem (hS ⟨v, hv, rfl⟩)
    rw [Nsp_dup dec hsh hs, Psp_dup dec hsh hs]
    exact ⟨key _ (hV.invariant ρ₀ hρ₀ h).1, key _ (hV.invariant ρ₀ hρ₀ h).2⟩
  · intro ρ' hρ'
    rw [huniq ρ' hρ']
    obtain ⟨ch, hch⟩ := hV.cocycle ρ₀ hρ₀
    exact ⟨_, cocycle_fwd_dup dec hsh hs hch⟩
  · change decVec dec (dupI I).D I.x ∈ (dupI I).Nsp dec
    rw [Nsp_dup dec hsh hs, decVec_dup dec hsh hs]
    exact Submodule.mem_map_of_mem hV.x_mem
  · change decVec dec (dupI I).D I.y ∈ (dupI I).Nsp dec
    rw [Nsp_dup dec hsh hs, decVec_dup dec hsh hs]
    exact Submodule.mem_map_of_mem hV.y_mem
  · change I.field.p ^ (I.field.deg * (dupI I).dims.sum) ≤ I.budget * I.budget
    have hb := hV.budget
    rw [hdeg, one_mul] at hb ⊢
    rw [dupI_dims_sum, two_mul, pow_add]
    exact Nat.mul_le_mul hb hb

/-- **`dupI I` has the transporter of `I`.** -/
theorem tr_dupI (bk bk' : GroupIso.Deg2.Alg.Book) (hI : I.ValidFp 3) (hsh : I.shape = rootShape)
    (hs : 3 ≤ I.dims.length) : tr (dupI I, bk) I.m = tr (I, bk') I.m := by
  obtain ⟨hp, hF, hV⟩ := hI
  have hwf : ∀ r ∈ I.reps, r.length = I.dims.length := fun r hr => (hV.reps_wf r hr).1
  obtain ⟨ρ₀, hρ₀⟩ := hV.rep
  have hρJ := repOK_repD hV.reps_len hwf hρ₀
  set dec := decFp I.field.p
  ext σ
  simp only [tr, Set.mem_ofPred_eq]
  constructor
  · intro H ρ ch hρ hch
    have hJ := repOK_repD hV.reps_len hwf hρ
    exact (trans_fwd_dup dec hsh hs).1 (H _ _ hJ (cocycle_fwd_dup dec hsh hs hch))
  · intro H ρ' ch' hρ' hch'
    have e := GroupIso.Deg2.W3Cl.repOK_unique hρ' hρJ
    subst e
    have hc := cocycle_bwd_dup dec hsh hs hch'
    exact (trans_fwd_dup dec hsh hs).2 (H _ _ hρ₀ hc)

end Valid

/-! ### Iteration -/

section Pad

variable {I : QTMTInst}

theorem padI_zero (I : QTMTInst) : padI 0 I = I := rfl

theorem padI_succ (j : ℕ) (I : QTMTInst) : padI (j + 1) I = dupI (padI j I) :=
  Function.iterate_succ_apply' dupI j I

theorem padI_field (j : ℕ) : (padI j I).field = I.field := by
  induction j with
  | zero => rfl
  | succ j ih => rw [padI_succ]; exact ih

theorem padI_m (j : ℕ) : (padI j I).m = I.m := by
  induction j with
  | zero => rfl
  | succ j ih => rw [padI_succ]; exact ih

theorem padI_gens (j : ℕ) : (padI j I).gens = I.gens := by
  induction j with
  | zero => rfl
  | succ j ih => rw [padI_succ]; exact ih

theorem padI_shape (j : ℕ) : (padI j I).shape = I.shape := by
  induction j with
  | zero => rfl
  | succ j ih => rw [padI_succ]; exact ih

theorem padI_dims_length (j : ℕ) : (padI j I).dims.length = 2 ^ j * I.dims.length := by
  induction j with
  | zero => simp [padI_zero]
  | succ j ih => rw [padI_succ, dupI_dims_length, ih]; ring

theorem padI_dims_sum (j : ℕ) : (padI j I).dims.sum = 2 ^ j * I.dims.sum := by
  induction j with
  | zero => simp [padI_zero]
  | succ j ih => rw [padI_succ, dupI_dims_sum, ih]; ring

theorem le_padI_dims_length (j : ℕ) : I.dims.length ≤ (padI j I).dims.length := by
  rw [padI_dims_length]
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by positivity))

theorem padI_d (j : ℕ) {i : ℕ} (hi : i < I.dims.length) : (padI j I).d i = I.d i := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [padI_succ, dupI_d_of_lt (lt_of_lt_of_le hi (le_padI_dims_length j)), ih]

theorem genMats_dupI (hwf : ∀ r ∈ I.reps, r.length = I.dims.length) {k : ℕ}
    (hk : k < I.dims.length) : GroupIso.W10DeepG2.genMats (dupI I) k =
      GroupIso.W10DeepG2.genMats I k := by
  unfold GroupIso.W10DeepG2.genMats
  rw [List.map_map]
  refine List.map_congr_left fun r hr => ?_
  rw [Function.comp_apply, dupR_getD (hwf r hr), tauD_of_lt hk]

theorem padI_valid (hI : I.ValidFp 3) (hsh : I.shape = rootShape) (hs : 3 ≤ I.dims.length)
    (j : ℕ) : (padI j I).ValidFp 3 := by
  induction j with
  | zero => exact hI
  | succ j ih =>
    rw [padI_succ]
    exact dupI_valid ih ((padI_shape j).trans hsh) (hs.trans (le_padI_dims_length j))

theorem genMats_padI (hI : I.ValidFp 3) (hsh : I.shape = rootShape) (hs : 3 ≤ I.dims.length)
    {k : ℕ} (hk : k < I.dims.length) (j : ℕ) :
    GroupIso.W10DeepG2.genMats (padI j I) k = GroupIso.W10DeepG2.genMats I k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [padI_succ, genMats_dupI (fun r hr => ((padI_valid hI hsh hs j).2.2.reps_wf r hr).1)
      (lt_of_lt_of_le hk (le_padI_dims_length j)), ih]

theorem tr_padI (bk bk' : GroupIso.Deg2.Alg.Book) (hI : I.ValidFp 3) (hsh : I.shape = rootShape)
    (hs : 3 ≤ I.dims.length) (j : ℕ) : tr (padI j I, bk) I.m = tr (I, bk') I.m := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [padI_succ]
    have e := tr_dupI (I := padI j I) bk bk (padI_valid hI hsh hs j)
      ((padI_shape j).trans hsh) (hs.trans (le_padI_dims_length j))
    rw [padI_m] at e
    rw [e, ih]

end Pad

end GroupIso.W11DeepG2
