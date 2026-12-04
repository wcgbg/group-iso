import GroupIso.MTC.Alg.W4.Red

/-!
# The reduction of `thm:deg1`: validity of the reduced instance

`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`. The flag `Q_k = ((N ∩ Z_k) + P)/P` of `lem:deg1-invariant-flag`, in the
coordinates `π` of `Q`, is `R_k = Q̃_k.comap vec` (`spanVecs_rawFlagL`); after deleting the
repeated terms (`flag_fold_spec`) it is a strict invariant flag ending at `Q` with quotients of
dimension at most `d`. `redNF_validFq` assembles the validity of the reduced instance.
-/

namespace GroupIso.W4MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.FqLA Matrix

variable {x : QTMTInst}

section Flag

variable [Fact x.field.p.Prime] [Fact (Irreducible x.field.toPoly)]

variable (x) in
/-- The term `R_k = π((N ∩ Z_k) + P)` of the flag, in the coordinates of `Q`. -/
noncomputable def Rk (k : ℕ) : Submodule x.field.K (Fin (eQ x) → x.field.K) :=
  (deg1Flag x x.field.dec k).comap (vecLin (b1Q x))

variable (hF : x.field.Valid) (V : x.ValidOver x.field.dec 1)
include hF V

omit V in
theorem deg1Flag_ge (k : ℕ) : Wlay (b2Q x) ≤ deg1Flag x x.field.dec k := by
  rw [WlayQ hF]; exact le_sup_right

theorem deg1Flag_le (k : ℕ) : deg1Flag x x.field.dec k ≤ Ulay (b1Q x) (b2Q x) := by
  rw [UlayQ hF V.P_le_N]; exact sup_le inf_le_left V.P_le_N

theorem mem_Rk_iff (k : ℕ) (a : Fin (eQ x) → x.field.K) :
    a ∈ Rk x k ↔ ∃ v ∈ deg1Flag x x.field.dec k, piQ x v = a :=
  mem_comap_vecLin_iff (indepQ hF) (deg1Flag_ge hF k) (deg1Flag_le hF V k) a

/-- **The raw flag.** `rawFlagL k` spans `R_k` (`lem:deg1-invariant-flag`). -/
theorem spanVecs_rawFlagL (k : ℕ) :
    spanVecs x.field.dec (eQ x) (rawFlagL x.field x.dims (shapeT x.shape) x.N (cpQ x) (bPQ x) k) =
      Rk x k := by
  have hPN := V.P_le_N
  let πN : ↥(x.Nsp x.field.dec) →ₗ[x.field.K] (Fin (eQ x) → x.field.K) :=
    { toFun := fun v => piQ x v.1
      map_add' := fun v w => piQ_add hF hPN v.2 w.2
      map_smul' := fun t v => lam_smul (indepQ hF) t (mem_UlayQ hF hPN v.2) }
  obtain ⟨πG, hπG⟩ := LinearMap.exists_extend πN
  have hG : ∀ v ∈ x.Nsp x.field.dec, πG v = piQ x v := fun v hv =>
    LinearMap.congr_fun hπG ⟨v, hv⟩
  have hmeet := spanVecs_meetL hF x.D (offset x.d x.shape k) (spanBasis x.field x.D x.N)
  rw [spanBasis_span hF] at hmeet
  unfold rawFlagL
  rw [dimL_eqD V, offL_eq x.dims x.shape (degree_le_one V)]
  change spanVecs x.field.dec (eQ x) ((meetL x.field x.D (offset x.d x.shape k)
    (spanBasis x.field x.D x.N)).map (lamQx x)) = _
  have hsub : ∀ z ∈ meetL x.field x.D (offset x.d x.shape k) (spanBasis x.field x.D x.N),
      decVec x.field.dec x.D z ∈ x.Nsp x.field.dec := fun z hz => by
    have : decVec x.field.dec x.D z ∈ spanVecs x.field.dec x.D
        (meetL x.field x.D (offset x.d x.shape k) (spanBasis x.field x.D x.N)) :=
      Submodule.subset_span ⟨z, hz, rfl⟩
    rw [hmeet] at this
    exact this.1
  rw [spanVecs_map_of_lin x.field.dec πG _ _ fun z hz => by
    rw [(decVec_lamQx hF hPN (hsub z hz)).1, hG _ (hsub z hz)], hmeet]
  ext a
  rw [Submodule.mem_map, mem_Rk_iff hF V]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, Submodule.mem_sup_left hv, (hG v hv.1).symm⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨n, hn, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
    refine ⟨n, hn, ?_⟩
    have hw0 : piQ x w = 0 := by
      have := (piQ_eq_iff hF hPN (hPN hw) (zero_mem _)).2 (by rwa [sub_zero])
      rw [this]
      exact lam_zero (indepQ hF)
    rw [hG n hn.1, piQ_add hF hPN hn.1 (hPN hw), hw0, add_zero]

theorem rawFlagL_wf (k : ℕ) :
    ∀ w ∈ rawFlagL x.field x.dims (shapeT x.shape) x.N (cpQ x) (bPQ x) k,
      WellFormedVec x.field.p x.field.deg (eQ x) w := by
  have hPN := V.P_le_N
  have hmeet := spanVecs_meetL hF x.D (offset x.d x.shape k) (spanBasis x.field x.D x.N)
  rw [spanBasis_span hF] at hmeet
  unfold rawFlagL
  rw [dimL_eqD V, offL_eq x.dims x.shape (degree_le_one V)]
  intro w hw
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
  have hzN : decVec x.field.dec x.D z ∈ x.Nsp x.field.dec := by
    have : decVec x.field.dec x.D z ∈ spanVecs x.field.dec x.D
        (meetL x.field x.D (offset x.d x.shape k) (spanBasis x.field x.D x.N)) :=
      Submodule.subset_span ⟨z, hz, rfl⟩
    rw [hmeet] at this
    exact this.1
  exact (decVec_lamQx hF hPN hzN).2

variable {ρ : (i : ℕ) → x.H →* Matrix (Fin (x.d i)) (Fin (x.d i)) x.field.K}
  (hρ : x.RepOK x.field.dec ρ) (hd : 1 ≤ x.dims.sum)
include hρ hd

theorem Rk_zero : Rk x 0 = ⊥ := by
  refine eq_bot_iff.2 fun a ha => ?_
  obtain ⟨v, hv, rfl⟩ := (mem_Rk_iff hF V 0 a).1 ha
  rw [(lem_deg1_invariant_flag x x.field.dec V hd ρ hρ).1] at hv
  have := (piQ_eq_iff hF V.P_le_N (V.P_le_N hv) (zero_mem _)).2 (by rwa [sub_zero])
  rw [this]
  exact lam_zero (indepQ hF)

theorem Rk_top : Rk x x.shape.length = ⊤ := by
  rw [Rk, (lem_deg1_invariant_flag x x.field.dec V hd ρ hρ).2.1, ← UlayQ hF V.P_le_N]
  exact comap_vecLin_Ulay

omit hF in
theorem Rk_mono (k : ℕ) : Rk x k ≤ Rk x (k + 1) :=
  Submodule.comap_mono ((lem_deg1_invariant_flag x x.field.dec V hd ρ hρ).2.2.1 k)

theorem Rk_invariant (k : ℕ) (h : x.H) :
    (Rk x k).map (Matrix.toLin' (LbarHom hF V hρ h)) ≤ Rk x k := by
  rintro _ ⟨a, ha, rfl⟩
  rw [Matrix.toLin'_apply, LbarHom_apply]
  have hv : vec (b1Q x) a ∈ deg1Flag x x.field.dec k := ha
  have hvN := vec_memN hF V.P_le_N a
  rw [← piQ_vec hF a, ← intertwine hF V hρ h hvN]
  refine (mem_Rk_iff hF V k _).2 ⟨_, ?_, rfl⟩
  exact mulVec_mem_of_map_le ((lem_deg1_invariant_flag x x.field.dec V hd ρ hρ).2.2.2.1 k h) hv

theorem Rk_dims {k : ℕ} (hk : k < x.shape.length) :
    Module.finrank x.field.K ↥(Rk x (k + 1)) ≤ Module.finrank x.field.K ↥(Rk x k) + x.dims.sum := by
  have hI := indepQ hF (x := x)
  have h1 : Module.finrank x.field.K ↥(Rk x k) + Module.finrank x.field.K ↥(Wlay (b2Q x)) =
      Module.finrank x.field.K ↥(deg1Flag x x.field.dec k) :=
    finrank_comap_vecLin hI (deg1Flag_ge hF k) (deg1Flag_le hF V k)
  have h2 : Module.finrank x.field.K ↥(Rk x (k + 1)) +
      Module.finrank x.field.K ↥(Wlay (b2Q x)) =
      Module.finrank x.field.K ↥(deg1Flag x x.field.dec (k + 1)) :=
    finrank_comap_vecLin hI (deg1Flag_ge hF (k + 1)) (deg1Flag_le hF V (k + 1))
  have h3 := (lem_deg1_invariant_flag x x.field.dec V hd ρ hρ).2.2.2.2 k hk
  omega

end Flag

/-- **The reduced instance is valid** (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`). -/
theorem redNF_validFq (hx : x.ValidFq 1) (hd : 1 ≤ x.dims.sum) : (redNF x).ValidFq := by
  obtain ⟨hF, V⟩ := hx
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have hPN := V.P_le_N
  obtain ⟨ρ, hρ⟩ := V.rep
  obtain ⟨ch, hch⟩ := V.cocycle ρ hρ
  set raws := (List.range x.shape.length).map fun k =>
    rawFlagL x.field x.dims (shapeT x.shape) x.N (cpQ x) (bPQ x) (k + 1) with hraws
  have hlen : raws.length = x.shape.length := by simp [raws]
  have hfl : (redNF x).flag =
      (raws.foldl (flagStepP ((x.field.p, x.field.poly), eQ x)) ([], [])).2 := by
    show flagL x.field x.dims (shapeT x.shape) x.N (cpQ x) (bPQ x) = _
    unfold flagL
    rw [length_shapeT]
  have hspec := flag_fold_spec hF (eQ x) (Rk x) raws
    (fun i hi => by
      simp only [raws, List.getElem_map, List.getElem_range]
      exact spanVecs_rawFlagL hF V (i + 1))
    (Rk_zero hF V hρ hd) (fun i _ => Rk_mono V hρ hd i)
  rw [← hfl, hlen] at hspec
  obtain ⟨htop, hchain, hstep⟩ := hspec
  have hQj : ∀ j, (redNF x).Qj (redNF x).field.dec j = chainOf x.field (eQ x) (redNF x).flag j := by
    intro j; cases j <;> rfl
  refine ⟨hF, V.perms, ?_, ?_, ?_, ?_, ⟨LbarHom hF V hρ, linOK_redNF hF V hρ⟩, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · simp [redNF, V.reps_len]
  · simp [redNF]
  · intro M hM
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hM
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
    have hjg : j < x.gens.length := by rw [← V.reps_len]; exact hj
    obtain ⟨σ, hσ⟩ := V.perms _ (List.getElem_mem hjg)
    have := (decMat_lbarL hF V hρ hjg hσ).2
    rwa [List.getD_eq_getElem _ _ hj] at this
  · intro w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatten] at hw
    rcases hw with (hw | rfl | rfl) | ⟨vs, hvs, hw⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hw
      exact (decVec_lamQx hF hPN (c_mem V hch (List.mem_range.1 hj))).2
    · exact (decVec_lamQx hF hPN V.x_mem).2
    · exact (decVec_lamQx hF hPN V.y_mem).2
    · rw [hfl] at hvs
      refine mem_foldl_flagStep _ (fun vs => ∀ w ∈ vs, WellFormedVec x.field.p x.field.deg
        (eQ x) w) raws ([], []) (by simp) (fun vs hvs => ?_) vs hvs w hw
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hvs
      exact rawFlagL_wf hF V (k + 1)
  · intro L hL
    rw [eq_LbarHom hF V hρ hL]
    exact ⟨_, cocOK_redNF hF V hρ hch⟩
  · intro j hj
    rw [hQj, hQj]
    exact hchain j hj
  · rw [hQj, htop]
    exact Rk_top hF V hρ hd
  · intro L hL h j hj
    rw [eq_LbarHom hF V hρ hL, hQj]
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · obtain ⟨k, -, hk, -⟩ := hstep j hj
      rw [hk]
      exact Rk_invariant hF V hρ hd k h
    · rw [htop]
      exact Rk_invariant hF V hρ hd _ h
  · intro j hj
    rw [hQj, hQj]
    obtain ⟨k, hk, h1, h2⟩ := hstep j hj
    rw [h1, h2]
    show _ ≤ _ + sumL x.dims
    rw [sumL_eq]
    exact Rk_dims hF V hρ hd hk
  · show x.field.p ^ (x.field.deg * sumL x.dims) ≤ x.budget
    rw [sumL_eq]
    exact V.budget

end GroupIso.W4MTC
