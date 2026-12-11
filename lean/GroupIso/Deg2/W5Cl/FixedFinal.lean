import GroupIso.Deg2.W5Cl.FixedMain

/-!
# The fixed-shift branch of the classical solver: the answer

`fixedAlg_spec`: with an algorithm `alg` meeting the specification of
`W5Cl.matrix_tuple_coset_odd`, `fixedAlg alg` solves one fixed-shift branch (`family:projected-equation-construction`):
"a norm solution … gives the witness `a` … and generators of `U(F)` give generators of `S` …
Thus the matrix transporter is exactly `aS`".

* `data_cond_iff`: for `g ∈ D`, the action `Γw g` (or `ε • Γw g`, `ε² = 1`) solves the data
  equations exactly when `g·x = z`;
* `hOf`: the element `h` of `gInv` with `G = ε • Γw h`, for `G` preserving the listed forms; it is
  multiplicative (`hOf_mul`), so it carries the closure of the automorphism generators onto the
  closure of their images;
* `prL_decode`: the projection `prL` of a solution lists `hOf`.
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical Deg2.Alg2.FpA Deg2.Cl Deg2.W3Cl

noncomputable section

variable {J : QTMTInst} [hR : Fact (toRR J).p.Prime]

local notation "R" => toRR J
local notation "M[" n ", " m "] " A => decMat (decFp J.field.p) n m A
local notation "V[" n "] " v => decVec (decFp J.field.p) n v

/-! ### The data equations -/

section Data

variable {o : ReprRedOut} {x z : FVec}

omit hR in
theorem mem_dataL {q : FMat × FMat} : q ∈ dataL J o x z ↔ ∃ j : Fin o.model.s,
    ∃ φ ∈ homKerS R (o.model.S j), q = dataPair J.field.p (wN J.dims)
      ((o.model.S j).a * (o.model.S j).b * (o.model.S j).field.deg) (o.model.off j) x z φ := by
  simp only [dataL, List.mem_flatMap, List.mem_range, dataS, List.mem_map]
  constructor
  · rintro ⟨j, hj, φ, hφ, rfl⟩
    refine ⟨⟨j, hj⟩, φ, ?_, ?_⟩
    · have : o.model.summands.getD j defS = o.model.S ⟨j, hj⟩ := List.getD_eq_getElem _ _ hj
      rw [this] at hφ
      exact hφ
    · have : o.model.summands.getD j defS = o.model.S ⟨j, hj⟩ := List.getD_eq_getElem _ _ hj
      rw [this, offM_eq]
      rfl
  · rintro ⟨j, φ, hφ, rfl⟩
    refine ⟨j, j.2, φ, ?_, ?_⟩
    · have : o.model.summands.getD j defS = o.model.S j := List.getD_eq_getElem _ _ j.2
      rw [this]
      exact hφ
    · have : o.model.summands.getD j defS = o.model.S j := List.getD_eq_getElem _ _ j.2
      rw [this, offM_eq]
      rfl

theorem dataPair_decode (m off : ℕ) (φ : FVec) :
    (M[wN J.dims, wN J.dims] (dataPair J.field.p (wN J.dims) m off x z φ).1) =
      reshapeM (phiM (V[wN J.dims * wN J.dims * m] φ) *ᵥ V[m] (sliceL z off m)) ∧
    (M[wN J.dims, wN J.dims] (dataPair J.field.p (wN J.dims) m off x z φ).2) =
      reshapeM (phiM (V[wN J.dims * wN J.dims * m] φ) *ᵥ V[m] (sliceL x off m)) := by
  constructor <;>
  · simp only [dataPair]
    rw [reshapeL_decode, applyHom_decode]

theorem smul_pres (ε : ZMod J.field.p) (hε : ε * ε = 1)
    (G A : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) :
    (ε • G) * A * (ε • G)ᵀ = G * A * Gᵀ := by
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hε, one_smul]

/-- **The data equations, for an element of `D`** (`family:projected-equation-construction`). -/
theorem data_cond_iff (hRV : (toRR J).Valid)
    {ρ₁ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L}
    {ρ₂ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L}
    (hacts : ModelActs (toRR J) o ρ₁ ρ₂)
    (hfield : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = (toRR J).p)
    (hx2 : ∀ j, (o.model.unflat (V[o.model.dim] x) j).2 = 0)
    (hz2 : ∀ j, (o.model.unflat (V[o.model.dim] z) j).2 = 0)
    {g : (toRR J).Amb} (hg : g ∈ (toRR J).grp) {ε : ZMod J.field.p} (hε : ε * ε = 1) :
    (∀ q ∈ dataL J o x z, (M[wN J.dims, wN J.dims] q.1) =
        (ε • Γw R g) * (M[wN J.dims, wN J.dims] q.2) * (ε • Γw R g)ᵀ) ↔
      o.model.rep ρ₁ ρ₂ ⟨g, hg⟩ (o.model.unflat (V[o.model.dim] x)) =
        o.model.unflat (V[o.model.dim] z) := by
  rw [rep_iff hacts hfield hx2 hz2]
  simp only [smul_pres ε hε]
  constructor
  · intro h j
    refine (data_iff (hfield j).1 (hfield j).2 (hacts j).1 (hacts j).2 hRV hg _ _).1 fun φ hφ => ?_
    have := h _ ((mem_dataL).2 ⟨j, φ, hφ, rfl⟩)
    rw [(dataPair_decode _ _ φ).1, (dataPair_decode _ _ φ).2] at this
    exact this.symm
  · intro h q hq
    obtain ⟨j, φ, hφ, rfl⟩ := (mem_dataL).1 hq
    rw [(dataPair_decode _ _ φ).1, (dataPair_decode _ _ φ).2]
    exact ((data_iff (hfield j).1 (hfield j).2 (hacts j).1 (hacts j).2 hRV hg _ _).2 (h j) φ hφ).symm

end Data

/-! ### From solutions to elements of `gInv` -/

section HOf

variable (hRV : (toRR J).Valid)

/-- `G` preserves the listed forms. -/
def StrF (G : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) : Prop :=
  ∀ f ∈ invForms (toRR J).p (wN (toRR J).dims) (gamsL (toRR J)),
    G * (M[wN J.dims, wN J.dims] f) * Gᵀ = M[wN J.dims, wN J.dims] f

/-- The element `h` of `gInv` with `G = ε • Γw h`. -/
def hOf (G : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) : (toRR J).Amb :=
  @dite _ (StrF G) (Classical.propDecidable _)
    (fun h => Classical.choose (sol_struct (toRR J) hRV h).2) fun _ => 1

/-- The scalar `ε` of `G`. -/
abbrev εOf (G : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) : ZMod J.field.p :=
  G (eWEquiv (toRR J) (Sum.inr 0)) (eWEquiv (toRR J) (Sum.inr 0))

theorem hOf_spec {G : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)} (hG : StrF G) :
    εOf G * εOf G = 1 ∧ G = εOf G • Γw R (hOf hRV G) ∧ hOf hRV G ∈ gInv R ∧
      ∀ (i : Fin (toRR J).t) (a b : Fin ((toRR J).d i)),
        (((hOf hRV G) i : GL _ _) : Matrix _ _ (ZMod J.field.p)) a b =
          εOf G * G (eWEquiv R (Sum.inl ⟨i, Sum.inl a⟩)) (eWEquiv R (Sum.inl ⟨i, Sum.inl b⟩)) := by
  have h := sol_struct (toRR J) hRV hG
  rw [hOf, dite_eq_left hG]
  exact ⟨h.1, Classical.choose_spec h.2⟩

theorem Γw_T (g : (toRR J).Amb) : Γw R g (eWEquiv R (Sum.inr 0)) (eWEquiv R (Sum.inr 0)) = 1 := by
  simp [Γw, gamM]

omit hR in
theorem Γw_injective {a b : (toRR J).Amb} (h : Γw R a = Γw R b) : a = b := by
  have h' : gamM R a = gamM R b := by rw [← toσ_Γw, ← toσ_Γw, h]
  funext i
  ext x y
  have := congrFun (congrFun h' (Sum.inl ⟨i, Sum.inl x⟩)) (Sum.inl ⟨i, Sum.inl y⟩)
  have ha := gamM_posL R a (some (i, false)) x y
  have hb := gamM_posL R b (some (i, false)) x y
  simp only [posL, blkL] at ha hb
  rw [ha, hb] at this
  exact this

theorem smul_Γw_unique {ε ε' : ZMod J.field.p} (hε : ε * ε = 1) {a b : (toRR J).Amb}
    (h : ε • Γw R a = ε' • Γw R b) : ε = ε' ∧ a = b := by
  have hT := congrFun (congrFun h (eWEquiv R (Sum.inr 0))) (eWEquiv R (Sum.inr 0))
  simp only [Matrix.smul_apply, smul_eq_mul] at hT
  rw [Γw_T, Γw_T, mul_one, mul_one] at hT
  subst hT
  refine ⟨rfl, Γw_injective ?_⟩
  have := congrArg (ε • ·) h
  simpa [smul_smul, hε] using this

theorem strF_mul {G₁ G₂ : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)}
    (h₁ : StrF G₁) (h₂ : StrF G₂) : StrF (G₁ * G₂) := by
  intro f hf
  rw [transpose_mul]
  calc G₁ * G₂ * (M[wN J.dims, wN J.dims] f) * (G₂ᵀ * G₁ᵀ)
      = G₁ * (G₂ * (M[wN J.dims, wN J.dims] f) * G₂ᵀ) * G₁ᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h₂ f hf, h₁ f hf]

theorem hOf_mul {G₁ G₂ : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)}
    (h₁ : StrF G₁) (h₂ : StrF G₂) : hOf hRV (G₁ * G₂) = hOf hRV G₁ * hOf hRV G₂ := by
  obtain ⟨e₁, s₁, -, -⟩ := hOf_spec hRV h₁
  obtain ⟨e₂, s₂, -, -⟩ := hOf_spec hRV h₂
  obtain ⟨e₁₂, s₁₂, -, -⟩ := hOf_spec hRV (strF_mul h₁ h₂)
  have : εOf (G₁ * G₂) • Γw R (hOf hRV (G₁ * G₂)) =
      (εOf G₁ * εOf G₂) • Γw R (hOf hRV G₁ * hOf hRV G₂) := by
    calc εOf (G₁ * G₂) • Γw R (hOf hRV (G₁ * G₂)) = G₁ * G₂ := s₁₂.symm
      _ = (εOf G₁ • Γw R (hOf hRV G₁)) * (εOf G₂ • Γw R (hOf hRV G₂)) := by
          rw [← s₁, ← s₂]
      _ = _ := by rw [Γw_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  exact (smul_Γw_unique e₁₂ this).2

theorem strF_Γw {g : (toRR J).Amb} (hg : g ∈ (toRR J).grp) : StrF (Γw R g) :=
  fun _ hf => invForms_pres (toRR J) hf hg

theorem hOf_Γw {g : (toRR J).Amb} (hg : g ∈ (toRR J).grp) : hOf hRV (Γw R g) = g := by
  obtain ⟨e, s, -, -⟩ := hOf_spec hRV (strF_Γw hg)
  have : εOf (Γw R g) • Γw R (hOf hRV (Γw R g)) = (1 : ZMod J.field.p) • Γw R g := by
    rw [← s, one_smul]
  exact (smul_Γw_unique e this).2

theorem strF_one : StrF (1 : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) := by
  intro _ _; simp

theorem hOf_one : hOf hRV (1 : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) = 1 := by
  rw [← Γw_one (toRR J)]
  exact hOf_Γw hRV (Subgroup.one_mem _)

end HOf

/-! ### The projection, validity, and the cosets of the instance -/

theorem prL_decode (hRV : (toRR J).Valid) (Gl : FMat)
    (hG : StrF (M[wN J.dims, wN J.dims] Gl)) :
    TupRep (toRR J) (prL J.field.p J.dims Gl) (hOf hRV (M[wN J.dims, wN J.dims] Gl)) := by
  intro i
  ext a b
  rw [(hOf_spec hRV hG).2.2.2 i a b]
  have ha : (a : ℕ) < dN J.dims i := a.2
  have hb : (b : ℕ) < dN J.dims i := b.2
  simp only [decMat, prL]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ ha, getD_map_range _ _ hb, decFp_singleton,
    cast_md, Nat.cast_mul]
  rfl

theorem wf_reshapeL (w : ℕ) (y : FVec) : WellFormedMat J.field.p 1 w w (reshapeL J.field.p w y) := by
  refine ⟨by simp [reshapeL], fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by
    simp only [List.mem_singleton] at ha
    subst ha
    exact md_lt (p := J.field.p) _⟩

/-- **The instance is valid** for `matrix_tuple_coset_odd`. -/
theorem mtcInst_valid (hG : Good J) (hp2 : J.field.p ≠ 2) (o : ReprRedOut) (x z : FVec) :
    ValidFpOdd (mtcInst J o x z) := by
  refine ⟨hG.rr.prime, hp2, ⟨by simp [mtcInst], fun M hM => ?_⟩, ?_⟩
  · have hM' : ∃ y, M = reshapeL J.field.p (wN J.dims) y := by
      simp only [mtcInst, List.mem_append, List.mem_map, invForms] at hM
      rcases hM with ((⟨v, -, rfl⟩ | ⟨q, hq, rfl⟩) | (⟨v, -, rfl⟩ | ⟨q, hq, rfl⟩))
      · exact ⟨v, rfl⟩
      · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hq
        obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hj
        exact ⟨_, rfl⟩
      · exact ⟨v, rfl⟩
      · obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hq
        obtain ⟨φ, -, rfl⟩ := List.mem_map.1 hj
        exact ⟨_, rfl⟩
    obtain ⟨y, rfl⟩ := hM'
    exact wf_reshapeL (wN J.dims) y
  · have hb := hG.rr.budget
    simp only [mtcInst, wN, sumN_eq]
    calc J.field.p ^ (2 * J.dims.sum + 1) = J.field.p * J.field.p ^ J.dims.sum *
          J.field.p ^ J.dims.sum := by ring
      _ ≤ J.field.p * J.budget * J.budget := by gcongr

theorem forall₂_and_mem {α β : Type*} {r : α → β → Prop} {P : β → Prop} :
    ∀ {l : List α} {l' : List β}, List.Forall₂ r l l' → (∀ b ∈ l', P b) →
      List.Forall₂ (fun a b => r a b ∧ P b) l l'
  | [], [], List.Forall₂.nil, _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons h t, hP =>
    List.Forall₂.cons ⟨h, hP _ List.mem_cons_self⟩
      (forall₂_and_mem t fun b hb => hP b (List.mem_cons_of_mem _ hb))

section Cosets

variable {K : Type*} [CommRing K] {dec : FElt → K} {X : MTC.MTCInst}

theorem solSet_autSet {L₀ L : GL (Fin X.n) K} (h₀ : L₀ ∈ X.toForm.SolSet dec)
    (h : L ∈ X.toForm.SolSet dec) : L₀⁻¹ * L ∈ X.toForm.AutSet dec := by
  refine ⟨fun i => ?_, fun j => j.elim0⟩
  have e₀ := h₀.1 i
  have e := h.1 i
  set B : Matrix (Fin X.n) (Fin X.n) K := MTC.decTuple dec X.toForm.n X.toForm.B X.toForm.A.length i
  have hu : ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) *
      (L₀ : Matrix (Fin X.n) (Fin X.n) K) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e' : (L : Matrix (Fin X.n) (Fin X.n) K) * B * (L : Matrix (Fin X.n) (Fin X.n) K)ᵀ =
      (L₀ : Matrix (Fin X.n) (Fin X.n) K) * B * (L₀ : Matrix (Fin X.n) (Fin X.n) K)ᵀ :=
    e.symm.trans e₀
  show ((L₀⁻¹ * L : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) * B *
      ((L₀⁻¹ * L : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ = B
  calc ((L₀⁻¹ * L : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) * B *
        ((L₀⁻¹ * L : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ
      = ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) *
          ((L : Matrix (Fin X.n) (Fin X.n) K) * B * (L : Matrix (Fin X.n) (Fin X.n) K)ᵀ) *
          ((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ := by
        simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]
    _ = (((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) *
          (L₀ : Matrix (Fin X.n) (Fin X.n) K)) * B *
          (((L₀⁻¹ : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) *
            (L₀ : Matrix (Fin X.n) (Fin X.n) K))ᵀ := by
        rw [e']; simp only [transpose_mul, Matrix.mul_assoc]
    _ = B := by rw [hu]; simp

theorem solSet_mul {L₀ U : GL (Fin X.n) K} (h₀ : L₀ ∈ X.toForm.SolSet dec)
    (hU : U ∈ X.toForm.AutSet dec) : L₀ * U ∈ X.toForm.SolSet dec := by
  refine ⟨fun i => ?_, fun j => j.elim0⟩
  set B : Matrix (Fin X.n) (Fin X.n) K := MTC.decTuple dec X.toForm.n X.toForm.B X.toForm.A.length i
  have eU : (U : Matrix (Fin X.n) (Fin X.n) K) * B * (U : Matrix (Fin X.n) (Fin X.n) K)ᵀ = B :=
    hU.1 i
  show MTC.decTuple dec X.toForm.n X.toForm.A X.toForm.A.length i =
    ((L₀ * U : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K) * B *
      ((L₀ * U : GL (Fin X.n) K) : Matrix (Fin X.n) (Fin X.n) K)ᵀ
  rw [h₀.1 i]
  calc (L₀ : Matrix (Fin X.n) (Fin X.n) K) * B * (L₀ : Matrix (Fin X.n) (Fin X.n) K)ᵀ
      = (L₀ : Matrix (Fin X.n) (Fin X.n) K) *
          ((U : Matrix (Fin X.n) (Fin X.n) K) * B * (U : Matrix (Fin X.n) (Fin X.n) K)ᵀ) *
          (L₀ : Matrix (Fin X.n) (Fin X.n) K)ᵀ := by rw [eU]
    _ = _ := by simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]

end Cosets

/-! ### The answer -/

/-- The action on `W⁺` as an invertible matrix. -/
def ΓwU (g : (toRR J).Amb) : GL (Fin (wN J.dims)) (ZMod J.field.p) :=
  ⟨Γw R g, Γw R g⁻¹, by rw [← Γw_mul, mul_inv_cancel, Γw_one],
    by rw [← Γw_mul, inv_mul_cancel, Γw_one]⟩

theorem strF_inv (U : GL (Fin (wN J.dims)) (ZMod J.field.p))
    (hU : StrF (U : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p))) :
    StrF ((U⁻¹ : GL _ _) : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) := by
  intro f hf
  rw [Matrix.coe_units_inv]
  exact pres_inv (toRR J) (Units.isUnit U) (hU f hf)

theorem hOf_inv (hRV : (toRR J).Valid) (U : GL (Fin (wN J.dims)) (ZMod J.field.p))
    (hU : StrF (U : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p))) :
    hOf hRV ((U⁻¹ : GL _ _) : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) =
      (hOf hRV (U : Matrix _ _ _))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hOf_mul hRV hU (strF_inv U hU), ← Units.val_mul, mul_inv_cancel, Units.val_one, hOf_one]

/-- **The fixed-shift branch** (`family:projected-equation-construction`): with an algorithm `alg` meeting the
specification of `W5Cl.matrix_tuple_coset_odd`, the answer of `fixedAlg alg` is at most one coset
of `gInv`, whose elements in `D` are exactly the `g ∈ D` with `g·x = z`. -/
theorem fixedAlg_spec {alg : MTC.MTCInst → MTC.MatCosetOut}
    (halg : ∀ X : MTC.MTCInst, ValidFpOdd X →
      X.toForm.SpecOver (K := ZMod X.field.p) (decFp X.field.p) (alg X))
    (o : ReprRedOut) (x z : FVec) (hG : Good J) (hp2 : J.field.p ≠ 2)
    (hSpec : (toRR J).Spec o)
    (hx2 : ∀ j, (o.model.unflat (V[o.model.dim] x) j).2 = 0)
    (hz2 : ∀ j, (o.model.unflat (V[o.model.dim] z) j).2 = 0)
    (ρ₁ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L)
    (ρ₂ : ∀ j, (toRR J).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L)
    (hacts : ModelActs (toRR J) o ρ₁ ρ₂) :
    ∃ cs : List ((toRR J).Amb × List (toRR J).Amb),
      List.Forall₂ (fun o c => TupRep (toRR J) o.1 c.1 ∧ List.Forall₂ (TupRep (toRR J)) o.2 c.2)
        (fixedAlg alg (J, o, x, z)) cs ∧
      (∀ c ∈ cs, c.1 ∈ gInv (toRR J) ∧ ∀ g ∈ c.2, g ∈ gInv (toRR J)) ∧
      ∀ g : (toRR J).grp,
        o.model.rep ρ₁ ρ₂ g (o.model.unflat (V[o.model.dim] x)) =
            o.model.unflat (V[o.model.dim] z) ↔
          ∃ c ∈ cs, c.1⁻¹ * (g : (toRR J).Amb) ∈ Subgroup.closure {h | h ∈ c.2} := by
  have hRV := hG.rr
  have hfield : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = (toRR J).p := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMod⟩, _⟩ := hSpec
    exact fun j => hMod.1 _ (List.getElem_mem _)
  have hsp := halg (mtcInst J o x z) (mtcInst_valid hG hp2 o x z)
  have key : ∀ (g : (toRR J).Amb) (hg : g ∈ (toRR J).grp),
      ΓwU g ∈ (mtcInst J o x z).toForm.SolSet (decFp J.field.p) ↔
        o.model.rep ρ₁ ρ₂ ⟨g, hg⟩ (o.model.unflat (V[o.model.dim] x)) =
          o.model.unflat (V[o.model.dim] z) := by
    intro g hg
    rw [solSet_iff, ← data_cond_iff hRV hacts hfield hx2 hz2 hg (ε := 1) (by simp)]
    simp only [one_smul]
    constructor
    · rintro ⟨-, h⟩; exact h
    · intro h; exact ⟨fun f hf => (invForms_pres (toRR J) hf hg).symm, h⟩
  have hsolF : ∀ L : GL (Fin (wN J.dims)) (ZMod J.field.p),
      L ∈ (mtcInst J o x z).toForm.SolSet (decFp J.field.p) →
      StrF (L : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) :=
    fun L hL f hf => (((solSet_iff J o x z _ L).1 hL).1 f hf).symm
  have hautF : ∀ U : GL (Fin (wN J.dims)) (ZMod J.field.p),
      U ∈ (mtcInst J o x z).toForm.AutSet (decFp J.field.p) →
      StrF (U : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) :=
    fun U hU f hf => ((autSet_iff J o x z _ U).1 hU).1 f hf
  have hfx : fixedAlg alg (J, o, x, z) = (alg (mtcInst J o x z)).elim [] fun r =>
      [(prL J.field.p J.dims r.1, r.2.map (prL J.field.p J.dims))] := rfl
  rw [hfx]
  rcases hA : alg (mtcInst J o x z) with _ | ⟨Gl, Usl⟩
  · rw [hA] at hsp
    refine ⟨[], List.Forall₂.nil, by simp, fun g => ⟨fun h => ?_, by simp⟩⟩
    exact absurd ((key g g.2).2 h) (hsp _)
  rw [hA] at hsp
  have hsp' : ∃ L₀ : GL (Fin (wN J.dims)) (ZMod J.field.p),
      decMat (decFp J.field.p) (wN J.dims) (wN J.dims) Gl = (L₀ : Matrix _ _ _) ∧
      L₀ ∈ (mtcInst J o x z).toForm.SolSet (decFp J.field.p) ∧
      ∃ gs' : List (GL (Fin (wN J.dims)) (ZMod J.field.p)),
        List.Forall₂ (fun l (U : GL (Fin (wN J.dims)) (ZMod J.field.p)) =>
          decMat (decFp J.field.p) (wN J.dims) (wN J.dims) l = (U : Matrix _ _ _)) Usl gs' ∧
        ∀ U : GL (Fin (wN J.dims)) (ZMod J.field.p), U ∈ Subgroup.closure {U | U ∈ gs'} ↔
          U ∈ (mtcInst J o x z).toForm.AutSet (decFp J.field.p) := hsp
  obtain ⟨L₀, hL₀, hL₀s, gs', hgs', hcl⟩ := hsp'
  have hL₀F := hsolF L₀ hL₀s
  have hclF : ∀ U ∈ Subgroup.closure {U | U ∈ gs'},
      StrF (U : Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) :=
    fun U hU => hautF U ((hcl U).1 hU)
  set f : GL (Fin (wN J.dims)) (ZMod J.field.p) → (toRR J).Amb := fun U => hOf hRV (U : Matrix _ _ _)
  -- `f` carries the closure of `gs'` onto the closure of the images
  have hmap : ∀ U ∈ Subgroup.closure {U | U ∈ gs'}, f U ∈ Subgroup.closure {h | h ∈ gs'.map f} := by
    intro U hU
    induction hU using Subgroup.closure_induction with
    | mem U hU => exact Subgroup.subset_closure (List.mem_map_of_mem hU)
    | one => simp only [f, Units.val_one, hOf_one]; exact Subgroup.one_mem _
    | mul U V hU hV ihU ihV =>
      simp only [f, Units.val_mul]
      rw [hOf_mul hRV (hclF U hU) (hclF V hV)]
      exact Subgroup.mul_mem _ ihU ihV
    | inv U hU ihU =>
      simp only [f]
      rw [hOf_inv hRV U (hclF U hU)]
      exact Subgroup.inv_mem _ ihU
  have hpre : ∀ y ∈ Subgroup.closure {h | h ∈ gs'.map f},
      ∃ U ∈ Subgroup.closure {U | U ∈ gs'}, f U = y := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem y hy =>
      obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hy
      exact ⟨U, Subgroup.subset_closure hU, rfl⟩
    | one => exact ⟨1, Subgroup.one_mem _, by simp only [f, Units.val_one, hOf_one]⟩
    | mul y y' _ _ ihy ihy' =>
      obtain ⟨U, hU, rfl⟩ := ihy
      obtain ⟨V, hV, rfl⟩ := ihy'
      refine ⟨U * V, Subgroup.mul_mem _ hU hV, ?_⟩
      simp only [f, Units.val_mul]
      rw [hOf_mul hRV (hclF U hU) (hclF V hV)]
    | inv y _ ihy =>
      obtain ⟨U, hU, rfl⟩ := ihy
      exact ⟨U⁻¹, Subgroup.inv_mem _ hU, hOf_inv hRV U (hclF U hU)⟩
  refine ⟨[(hOf hRV L₀, gs'.map f)], List.Forall₂.cons ⟨?_, ?_⟩ List.Forall₂.nil, ?_, fun g => ?_⟩
  · have := prL_decode hRV Gl (by rw [hL₀]; exact hL₀F)
    rwa [hL₀] at this
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine (forall₂_and_mem hgs' fun U hU => hclF U (Subgroup.subset_closure hU)).imp
      fun u U ⟨hu, hs⟩ => ?_
    have := prL_decode hRV u (by rw [hu]; exact hs)
    rwa [hu] at this
  · intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    refine ⟨(hOf_spec hRV hL₀F).2.2.1, fun h hh => ?_⟩
    obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hh
    exact (hOf_spec hRV (hclF U (Subgroup.subset_closure hU))).2.2.1
  simp only [List.mem_singleton, exists_eq_left]
  constructor
  · intro h
    have hs := (key g g.2).2 h
    have hc : (L₀⁻¹ * ΓwU (g : (toRR J).Amb) : GL (Fin (wN J.dims)) (ZMod J.field.p)) ∈
        Subgroup.closure {U | U ∈ gs'} := (hcl _).2 (solSet_autSet hL₀s hs)
    have := hmap _ hc
    simp only [f] at this
    rw [Units.val_mul] at this
    rw [show ((ΓwU (g : (toRR J).Amb) : GL (Fin (wN J.dims)) (ZMod J.field.p)) :
        Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) = Γw R g from rfl] at this
    rwa [hOf_mul hRV (strF_inv L₀ hL₀F) (strF_Γw g.2), hOf_inv hRV L₀ hL₀F,
      hOf_Γw hRV g.2] at this
  · intro h
    obtain ⟨U, hU, hUeq⟩ := hpre _ h
    have hs : (L₀ * U : GL (Fin (wN J.dims)) (ZMod J.field.p)) ∈
        (mtcInst J o x z).toForm.SolSet (decFp J.field.p) := solSet_mul hL₀s ((hcl U).1 hU)
    have hsF := hsolF _ hs
    obtain ⟨hε, hdec, -, -⟩ := hOf_spec hRV hsF
    have hhg : hOf hRV ((L₀ * U : GL (Fin (wN J.dims)) (ZMod J.field.p)) :
        Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) (ZMod J.field.p)) = g := by
      rw [Units.val_mul, hOf_mul hRV hL₀F (hclF U hU)]
      simp only [f] at hUeq
      rw [hUeq, mul_inv_cancel_left]
    rw [hhg] at hdec
    rw [← data_cond_iff hRV hacts hfield hx2 hz2 g.2 hε, ← hdec]
    exact ((solSet_iff J o x z _ _).1 hs).2

end

end GroupIso.W5Cl
