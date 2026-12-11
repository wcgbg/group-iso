import GroupIso.MTC.Alg.W7.Inst

/-!
# One radical layer of the lifting: validity of the transporter instance

`thm:matrix-tuple-now`. In the context `LCtx` of one layer (a valid instance, `i ≥ 1`, an output of
`layer_flag`, a solution `y` modulo `J^i` and units `gs` generating `H_i` modulo `1 + J^i`),
`atInst x fo w S` is a valid instance of `prop:affine-transporter-flag` (`LCtx.validFq`). Its
group is the image of `⟨gs⟩` under the permutation representation `π` of `(M(n) × M(n))^×` on
the numbered vectors of `F_q^{2n}` (`LCtx.H_eq`), its linear part and translations are those of
`α_g(z) = (g⁻¹)^* z g⁻¹ + c(g)` on `Q_i` (`LCtx.linH`, `LCtx.chH`), and its transporter from `0`
to `δ(y)` consists of the `π(v)` with `c(v) ≡ δ(y) (mod ImS)` (`LCtx.mem_Trans`).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix

/-- The data of one layer. -/
structure LCtx (x : NormInst) (i : ℕ) (fo : FlagOut) (w : FPair) (S : List FPair) where
  hx : x.Valid
  hi : 1 ≤ i
  hfo : FlagSpec x i fo
  y : (E x.n x.field.K)ˣ
  hy : decPair x.field.dec x.n w = y
  hyF : (y : E x.n x.field.K) ∈ x.FF
  hyh : estar x.n x.field.K y * y - x.hh ∈ x.JJ ^ i
  gs : List (E x.n x.field.K)ˣ
  hgs : List.Forall₂ (fun (l : FPair) (u : (E x.n x.field.K)ˣ) =>
    decPair x.field.dec x.n l = u) S gs
  hgsH : ∀ u ∈ gs, (u : E x.n x.field.K) ∈ x.FF ∧
    estar x.n x.field.K u * u - 1 ∈ x.JJ ^ i
  hgen : ∀ g : (E x.n x.field.K)ˣ, (g : E x.n x.field.K) ∈ x.FF →
    estar x.n x.field.K g * g - 1 ∈ x.JJ ^ i →
    ∃ v ∈ Subgroup.closure {u | u ∈ gs}, (g : E x.n x.field.K) - v ∈ x.JJ ^ i

/-- The context from the hypotheses of `layer_step`. -/
noncomputable def LCtx.mk' {x : NormInst} {i : ℕ} {fo : FlagOut} {w : FPair} {S : List FPair}
    (hx : x.Valid) (hi : 1 ≤ i) (hfo : FlagSpec x i fo) (hw : x.SolMod i w)
    (hS : x.GensMod i S) : LCtx x i fo w S :=
  ⟨hx, hi, hfo, hw.choose, hw.choose_spec.1.symm, hw.choose_spec.2.1, hw.choose_spec.2.2,
    hS.choose, hS.choose_spec.1, hS.choose_spec.2.1, hS.choose_spec.2.2⟩

theorem decMat_colsToMat {K : Type*} [CommRing K] (dec : FElt → K) {D : ℕ} {bs : List FVec}
    (hlen : bs.length = D) :
    decMat dec D D (colsToMat D bs) =
      Matrix.of fun (r k : Fin D) => decVec dec D (bs.getD k []) r := by
  ext r k
  rw [decMat, colsToMat, getD_getD_map_range _ _ _ _ r.2 (hlen ▸ k.2), Matrix.of_apply, decVec,
    entry]

theorem wf_colsToMat {p f D : ℕ} {bs : List FVec} (hlen : bs.length = D)
    (hbs : ∀ b ∈ bs, WellFormedVec p f D b) : WellFormedMat p f D D (colsToMat D bs) := by
  refine ⟨by simp [colsToMat], fun row hrow => ?_⟩
  simp only [colsToMat, List.mem_map, List.mem_range] at hrow
  obtain ⟨r, hr, rfl⟩ := hrow
  refine ⟨by simp [hlen], fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨l, hl, rfl⟩ := he
  have hb := hbs _ (List.getElem_mem hl)
  rw [entry, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ (by rw [hb.1]; exact hr)]
  exact hb.2 _ (List.getElem_mem _)

namespace LCtx

variable {x : NormInst} {i : ℕ} {fo : FlagOut} {w : FPair} {S : List FPair}
  (C : LCtx x i fo w S)

/-- The radical layer `(F, J^i, J^{i+1})`. -/
noncomputable abbrev Λ : Layer x.field.K (E x.n x.field.K) := lay C.hx i C.hi

/-- The radical layer `(F, J^{i+1}, J^{i+2})`. -/
noncomputable abbrev Λ' : Layer x.field.K (E x.n x.field.K) := lay C.hx (i + 1) (by omega)

theorem co : CoordOK C.Λ (ιE x) (bb1 x fo) (bb2 x fo) := coordOK C.hfo C.hx C.hi

/-- The number `q^{2n}` of numbered vectors. -/
noncomputable abbrev M (_C : LCtx x i fo w S) : ℕ := numP x.field x.n x.budget

theorem hM : C.M = x.field.p ^ ((x.n + x.n) * x.field.deg) := by
  rw [M, numP, capPow_eq, min_eq_right]
  have h := C.hx.2.2.2
  calc x.field.p ^ ((x.n + x.n) * x.field.deg)
      = x.field.p ^ (x.field.deg * x.n) * x.field.p ^ (x.field.deg * x.n) := by
        rw [← pow_add]; congr 1; ring
    _ ≤ x.budget * x.budget := Nat.mul_le_mul h h

/-- The permutation representation of `(M(n) × M(n))^×` on the numbered vectors of
`F_q^{2n}`, through `diag(U, V)`. -/
noncomputable def π : (E x.n x.field.K)ˣ →* Equiv.Perm (Fin C.M) :=
  (piHom (thetaM C.hx.1 C.hM)).comp blkU

theorem π_injective : Function.Injective C.π :=
  (piHom_injective _).comp blkU_injective

theorem permRep_permP {g : FPair} {u : (E x.n x.field.K)ˣ} (hu : decPair x.field.dec x.n g = u) :
    PermRep C.M (permP x.field x.n C.M g) (C.π u) := by
  refine permRep_permL C.hx.1 C.hM ?_
  rw [decMat_blkL _ dec_nil, hu]
  rfl

theorem decPair_ofPermL {wp : List ℕ} {u : (E x.n x.field.K)ˣ} (hw : PermRep C.M wp (C.π u)) :
    decPair x.field.dec x.n (ofPermL x.field x.n C.M wp) = u := by
  rw [ofPermL, decPair_unblkL, decMat_matOfPermL C.hx.1 C.hM hw, blkU_val, tl_blk, br_blk]

/-- The group `⟨gs⟩`. -/
noncomputable def Hm : Subgroup (E x.n x.field.K)ˣ := Subgroup.closure {u | u ∈ C.gs}

theorem gs_mem_H {u : (E x.n x.field.K)ˣ} (hu : u ∈ C.gs) : u ∈ C.Λ.H :=
  (mem_lay_H C.hx C.hi).2 (C.hgsH u hu)

theorem Hm_le : C.Hm ≤ C.Λ.H := (Subgroup.closure_le _).2 fun _ hu => C.gs_mem_H hu

/-- The instance. -/
noncomputable abbrev I (_C : LCtx x i fo w S) : ATInst := atInst x fo w S

theorem permRep_gens : List.Forall₂ (fun l u => PermRep C.M l (C.π u))
    (S.map (permP x.field x.n C.M)) C.gs := by
  rw [List.forall₂_map_left_iff]
  exact C.hgs.imp fun _ _ h => C.permRep_permP h

theorem H_eq : C.I.H = C.Hm.map C.π := genGroup_eq_map C.permRep_gens

/-- `H → ⟨gs⟩`, the inverse of `π` on its image. -/
noncomputable def ψ : C.I.H →* C.Hm := preHom C.π_injective C.Hm C.H_eq

theorem π_ψ (h : C.I.H) : C.π (C.ψ h) = h.1 := preHom_spec _ _ _ h

theorem ψ_eq_of {h : C.I.H} {u : (E x.n x.field.K)ˣ} (hh : h.1 = C.π u) :
    (C.ψ h : (E x.n x.field.K)ˣ) = u :=
  C.π_injective ((C.π_ψ h).trans hh)

theorem π_mem {u : (E x.n x.field.K)ˣ} (hu : u ∈ C.Hm) : C.π u ∈ C.I.H := by
  rw [C.H_eq]; exact Subgroup.mem_map_of_mem _ hu

/-- `π(v)` as an element of the instance's group. -/
noncomputable def πH {v : (E x.n x.field.K)ˣ} (hv : v ∈ C.Hm) : C.I.H := ⟨C.π v, C.π_mem hv⟩

theorem ψ_πH {v : (E x.n x.field.K)ˣ} (hv : v ∈ C.Hm) : (C.ψ (C.πH hv) : (E x.n x.field.K)ˣ) = v :=
  C.ψ_eq_of rfl

theorem ψ_mem_H (h : C.I.H) : (C.ψ h : (E x.n x.field.K)ˣ) ∈ C.Λ.H := C.Hm_le (C.ψ h).2

/-- The linear part `L_g` of the affine action on `Q_i`, in coordinates. -/
noncomputable def linH :
    C.I.H →* Matrix (Fin (DQ x.field x.n fo)) (Fin (DQ x.field x.n fo)) x.field.K where
  toFun h := Lmat C.Λ (ιE x) (bb1 x fo) (bb2 x fo) (C.ψ h)
  map_one' := by rw [map_one]; exact Lmat_one C.co
  map_mul' g h := by
    rw [map_mul, Subgroup.coe_mul]
    exact Lmat_mul C.co (C.ψ_mem_H g) (C.ψ_mem_H h)

theorem linH_apply (h : C.I.H) : C.linH h = Lmat C.Λ (ιE x) (bb1 x fo) (bb2 x fo) (C.ψ h) := rfl

/-- The translation part `c(g)` on `Q_i`, in coordinates. -/
noncomputable def chH (h : C.I.H) : Fin (DQ x.field x.n fo) → x.field.K :=
  ℓ (ιE x) (bb1 x fo) (bb2 x fo) (Layer'.cR C.Λ (C.ψ h))

theorem gen_eq {j : ℕ} (hj : j < C.I.gens.length) {σ : Equiv.Perm (Fin C.M)}
    (hσ : PermRep C.M C.I.gens[j] σ) :
    ∃ (hj' : j < C.gs.length), σ = C.π C.gs[j] ∧
      decPair x.field.dec x.n (S.getD j ([], [])) = C.gs[j] := by
  have hlen := C.hgs.length_eq
  have hj1 : j < S.length := by simpa [I, atInst] using hj
  have hj' : j < C.gs.length := hlen ▸ hj1
  refine ⟨hj', ?_, ?_⟩
  · have h := (List.forall₂_iff_get.1 C.permRep_gens).2 j (by simpa using hj1) hj'
    exact hσ.unique (by simpa [I, atInst] using h)
  · rw [List.getD_eq_getElem _ _ hj1]
    exact (List.forall₂_iff_get.1 C.hgs).2 j hj1 hj'

theorem decMat_LmL {g : FPair} {u : (E x.n x.field.K)ˣ} (hu : decPair x.field.dec x.n g = u)
    (huH : u ∈ C.Λ.H) :
    decMat x.field.dec (DQ x.field x.n fo) (DQ x.field x.n fo) (LmL x.field x.n fo g) =
      Lmat C.Λ (ιE x) (bb1 x fo) (bb2 x fo) u := by
  rw [LmL, decMat_colsToMat _ (by simp)]
  ext r k
  rw [Matrix.of_apply, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  have hτ : decPair x.field.dec x.n (vecToPair x.n (b1L x.field x.n fo)[(k : ℕ)]) =
      τL (ιE x) (bb1 x fo) (Pi.single k 1) := by
    rw [decPair_vecToPair]
    simp only [τL, vecL, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.coe_mk]
    congr 1
    simp [Alg.vec, Pi.single_apply, lbOf]
  have htw : decPair x.field.dec x.n
      (twL x.field x.n g (vecToPair x.n (b1L x.field x.n fo)[(k : ℕ)])) =
      C.Λ.twist u (τL (ιE x) (bb1 x fo) (Pi.single k 1)) := by
    rw [decPair_twL C.hx.1 hu, hτ]; rfl
  have hK : decPair x.field.dec x.n
      (twL x.field x.n g (vecToPair x.n (b1L x.field x.n fo)[(k : ℕ)])) ∈ KerS x i := by
    rw [htw]; exact C.Λ.twist_mem_Ker huH (τ_mem C.co _)
  have h := (decVec_lamQL C.hfo C.hx C.hi hK).1
  rw [htw] at h
  simp only [Lmat, Matrix.of_apply]
  exact congrFun h r

theorem linOK : C.I.LinOK x.field.dec C.linH := by
  intro j hj σ hσ
  obtain ⟨hj', hσeq, hdec⟩ := C.gen_eq hj hσ
  have hj1 : j < S.length := by simpa [I, atInst] using hj
  show Lmat C.Λ (ιE x) (bb1 x fo) (bb2 x fo)
      (C.ψ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) = ((S.map (LmL x.field x.n fo)).map
    (decMat x.field.dec (DQ x.field x.n fo) (DQ x.field x.n fo))).getD j 1
  rw [C.ψ_eq_of (h := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) hσeq]
  rw [List.getD_eq_getElem _ _ (by simpa using hj1), List.getElem_map, List.getElem_map,
    decMat_LmL C (g := S[j]) (by rw [← List.getD_eq_getElem _ ([], []) hj1]; exact hdec)
      (C.gs_mem_H (List.getElem_mem _))]

theorem linH_unique
    {L : C.I.H →* Matrix (Fin (DQ x.field x.n fo)) (Fin (DQ x.field x.n fo)) x.field.K}
    (hL : C.I.LinOK x.field.dec L) : L = C.linH :=
  homOnGens_unique hL C.linOK

theorem decPair_cRawL' {g : FPair} {u : (E x.n x.field.K)ˣ} (hu : decPair x.field.dec x.n g = u) :
    decPair x.field.dec x.n (cRawL x.field x.n g) = Layer'.cR C.Λ u := by
  have := charP_two_of C.hx
  rw [decPair_cRawL C.hx.1 hu]; rfl

theorem decVec_cvL {g : FPair} {u : (E x.n x.field.K)ˣ} (hu : decPair x.field.dec x.n g = u)
    (huH : u ∈ C.Λ.H) :
    decVec x.field.dec (DQ x.field x.n fo) (cvL x.field x.n fo g) =
      ℓ (ιE x) (bb1 x fo) (bb2 x fo) (Layer'.cR C.Λ u) ∧
    Reduced x.field (DQ x.field x.n fo) (cvL x.field x.n fo g) := by
  have hK : decPair x.field.dec x.n (cRawL x.field x.n g) ∈ KerS x i := by
    rw [C.decPair_cRawL' hu]; exact Layer'.cR_mem_Ker huH
  have h := decVec_lamQL C.hfo C.hx C.hi hK
  rw [C.decPair_cRawL' hu] at h
  exact h

theorem cocOK : C.I.CocOK x.field.dec C.linH C.chH := by
  refine ⟨fun g h => ?_, fun j hj σ hσ => ?_⟩
  · simp only [chH, map_mul, Subgroup.coe_mul]
    rw [ℓ_cR_mul C.co (C.ψ_mem_H g) (C.ψ_mem_H h)]
    rfl
  · obtain ⟨hj', hσeq, hdec⟩ := C.gen_eq hj hσ
    have hj1 : j < S.length := by simpa [I, atInst] using hj
    simp only [chH]
    rw [C.ψ_eq_of (h := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) hσeq]
    show _ = decVec x.field.dec (DQ x.field x.n fo) ((S.map (cvL x.field x.n fo)).getD j [])
    rw [List.getD_eq_getElem _ _ (by simpa using hj1), List.getElem_map,
      (C.decVec_cvL (g := S[j]) (by rw [← List.getD_eq_getElem _ ([], []) hj1]; exact hdec)
        (C.gs_mem_H (List.getElem_mem _))).1]

/-! ### The flag -/

theorem flag_getD (j : ℕ) : C.I.flag.getD j [] =
    (fo.2.2.2.getD j []).map fun P => lamQL x.field x.n fo (pairToVec x.n P) := by
  show (fo.2.2.2.map fun L => L.map fun P => lamQL x.field x.n fo (pairToVec x.n P)).getD j [] = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
  cases fo.2.2.2[j]? <;> rfl

theorem flag_length : C.I.flag.length = fo.2.2.2.length := by simp [I, atInst]

include C in
theorem Cs_Im_eq_bot : Cs (ιE x) (bb1 x fo) (ImS x i) = ⊥ := by
  refine eq_bot_iff.2 fun a ha => ?_
  have h0 := (ℓ_eq_zero_iff C.co (τ_mem C.co a)).2 ha
  rw [ℓ_τ C.co] at h0
  rw [h0]; exact Submodule.zero_mem _

theorem Qj_eq {j : ℕ} (hj : j ≤ fo.2.2.2.length) :
    C.I.Qj C.I.field.dec j = Cs (ιE x) (bb1 x fo) (flagU x fo.2.2.1 fo.2.2.2 j) := by
  cases j with
  | zero => rw [ATInst.Qj, flagU, C.hfo.bot, C.Cs_Im_eq_bot]; rfl
  | succ j =>
    rw [ATInst.Qj, C.flag_getD, flagU]
    have hU := flagU_le_Ker C.hfo hj
    have hIm := Im_le_flagU C.hfo hj
    rw [flagU] at hU hIm
    rw [← span_image_ℓ C.co hIm hU rfl, spanVecs]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq, List.mem_map]
    constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hP
      have hmem : decPair x.field.dec x.n (fo.2.2.2.getD j [])[k] ∈ KerS x i :=
        hU (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)
      exact ⟨_, ⟨⟨k, hk⟩, rfl⟩, (decVec_lamQL C.hfo C.hx C.hi hmem).1.symm⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      have hmem : decPair x.field.dec x.n (fo.2.2.2.getD j [])[k] ∈ KerS x i :=
        hU (Submodule.subset_span ⟨k, rfl⟩)
      exact ⟨_, ⟨_, List.getElem_mem _, rfl⟩, (decVec_lamQL C.hfo C.hx C.hi hmem).1⟩

include C in
theorem hh_mem : x.hh ∈ x.FF := C.hx.2.2.1.h_mem

include C in
theorem hh_sym : estar x.n x.field.K x.hh = x.hh := C.hx.2.2.1.h_sym

theorem y_cand : C.Λ.Cand x.hh C.y := ⟨C.hyF, inv_mem_FF C.hx C.hyF, C.hyh⟩

theorem δ_mem : C.Λ.δ x.hh C.y ∈ KerS x i := C.Λ.δ_mem_Ker C.hh_mem C.hh_sym C.y_cand

theorem decPair_delta : decPair x.field.dec x.n (deltaL x.field x.n x.h w) = C.Λ.δ x.hh C.y := by
  have := charP_two_of C.hx
  rw [decPair_deltaL C.hx.1 _ C.hy]; rfl

theorem twist_eq (u : (E x.n x.field.K)ˣ) (z : E x.n x.field.K) :
    C.Λ.twist u z = estar x.n x.field.K ↑u⁻¹ * z *
      estar x.n x.field.K (estar x.n x.field.K ↑u⁻¹) := by
  rw [Layer.twist_apply, KInvolution.invol]; rfl

/-! ### Validity -/

theorem validFq : C.I.ValidFq := by
  have hF := C.hx.1
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  refine ⟨hF, ?_⟩
  exact {
    perms := by
      intro l hl
      obtain ⟨u, -, h⟩ := forall₂_mem_left C.permRep_gens hl
      exact ⟨_, h⟩
    Lmat_len := by simp [I, atInst, C.hgs.length_eq]
    c_len := by simp [I, atInst]
    Lmat_wf := by
      intro Mt hMt
      simp only [I, atInst, List.mem_map] at hMt
      obtain ⟨g, hg, rfl⟩ := hMt
      obtain ⟨u, hu, hgu⟩ := forall₂_mem_left C.hgs hg
      refine wf_colsToMat (by rw [List.length_map]; rfl) fun b hb => ?_
      simp only [List.mem_map] at hb
      obtain ⟨b', hb', rfl⟩ := hb
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb'
      have hK : decPair x.field.dec x.n (twL x.field x.n g (vecToPair x.n (b1L x.field x.n fo)[k]))
          ∈ KerS x i := by
        rw [decPair_twL hF hgu, decPair_vecToPair]
        exact C.Λ.twist_mem_Ker (C.gs_mem_H hu) ((mem_Ulay_iff' C.co).1 (by
          rw [ιE_apply, ofE_toE]
          exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩)))
      exact (decVec_lamQL C.hfo C.hx C.hi hK).2
    vecs_wf := by
      intro v hv
      simp only [List.mem_append, List.mem_cons, List.mem_flatten, List.not_mem_nil,
        or_false] at hv
      rcases hv with (hv | rfl | rfl) | ⟨l, hl, hvl⟩
      · simp only [I, atInst, List.mem_map] at hv
        obtain ⟨g, hg, rfl⟩ := hv
        obtain ⟨u, hu, hgu⟩ := forall₂_mem_left C.hgs hg
        exact (C.decVec_cvL hgu (C.gs_mem_H hu)).2
      · exact reduced_zeroV hF _
      · exact (decVec_lamQL C.hfo C.hx C.hi (by rw [C.decPair_delta]; exact C.δ_mem)).2
      · simp only [I, atInst, List.mem_map] at hl
        obtain ⟨L, hL, rfl⟩ := hl
        simp only [List.mem_map] at hvl
        obtain ⟨P, hP, rfl⟩ := hvl
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hL
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hP
        have hU := flagU_le_Ker C.hfo (j := j + 1) hj
        have hmem : decPair x.field.dec x.n (fo.2.2.2[j])[k] ∈ KerS x i := by
          refine hU ?_
          show _ ∈ spanP x (fo.2.2.2.getD j [])
          rw [List.getD_eq_getElem _ _ hj]
          exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
        exact (decVec_lamQL C.hfo C.hx C.hi hmem).2
    lin := ⟨C.linH, C.linOK⟩
    coc := fun L hL => ⟨C.chH, by rw [C.linH_unique hL]; exact C.cocOK⟩
    chain := by
      intro j hj
      rw [C.flag_length] at hj
      rw [C.Qj_eq hj.le, C.Qj_eq hj]
      exact Cs_lt C.co (Im_le_flagU C.hfo hj.le) (flagU_le_Ker C.hfo hj) (C.hfo.chain j hj)
    top := by
      rw [C.flag_length, C.Qj_eq le_rfl, C.hfo.top]
      exact Cs_top C.co
    invariant := by
      intro L hL h j hj
      rw [C.flag_length] at hj
      rw [C.linH_unique hL, C.Qj_eq hj]
      rintro _ ⟨a, ha, rfl⟩
      rw [Matrix.toLin'_apply]
      show Lmat C.Λ (ιE x) (bb1 x fo) (bb2 x fo) (C.ψ h) *ᵥ a ∈
        Cs (ιE x) (bb1 x fo) (flagU x fo.2.2.1 fo.2.2.2 j)
      have hu := C.ψ_mem_H h
      refine Cs_invariant C.co (Im_le_flagU C.hfo hj) hu (fun z hz => ?_) ha
      rw [C.twist_eq]
      exact C.hfo.invariant j hj _ (estar_mem_FAlg ((C.Λ.mem_H).1 hu).2.1) z hz
    dims := by
      intro j hj
      rw [C.flag_length] at hj
      rw [C.Qj_eq hj.le, C.Qj_eq hj]
      have h1 := finrank_Cs C.co (Im_le_flagU C.hfo (j := j + 1) hj) (flagU_le_Ker C.hfo (j := j + 1) hj)
      have h2 := finrank_Cs C.co (Im_le_flagU C.hfo hj.le) (flagU_le_Ker C.hfo hj.le)
      have h3 := C.hfo.dims j hj
      have h4 : Module.finrank x.field.K ↥(Cs (ιE x) (bb1 x fo) (flagU x fo.2.2.1 fo.2.2.2 (j + 1)))
          ≤ Module.finrank x.field.K ↥(Cs (ιE x) (bb1 x fo) (flagU x fo.2.2.1 fo.2.2.2 j)) +
            (x.n + x.n) := by omega
      exact h4
    budget := by
      show x.field.p ^ (x.field.deg * (x.n + x.n)) ≤ x.budget * x.budget
      rw [Nat.mul_comm, ← C.hM]
      rw [M, numP, capPow_eq]
      exact min_le_left _ _ }

end LCtx

end GroupIso.W7MTC
