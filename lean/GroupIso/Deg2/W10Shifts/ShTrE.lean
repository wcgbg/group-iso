import GroupIso.Deg2.W10Shifts.ShTrD

/-!
# The scalar-shift tuples in characteristic two: active summands

For `W10Shifts.combineL2_tracked` (`family:projected-equation-construction`). For an active summand `j` of a target
model (its candidate span is nonzero) with a classical witness:

* `active_facts`: the pivot `c₀` is a nonzero fixed matrix; if the first basic module is trivial,
  so is the second; otherwise the summand is square and `c₀` is invertible (`fixed_isUnit`);
* `card_basis_job`: if the first basic module is `V_i` or its dual, the candidate span has at most
  `p^{d_i}` elements (its shift matrices are distinct and commute with `D`, `card_le_of_comm`);
* `job_comm`, `job_eqn`: the commutation and the realized equation of the factor search.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W6Cl GroupIso.W9Forms Deg2.Alg2.FpA
  GroupIso.GroupIsoSec.ModAlg

noncomputable section

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "V[" n "] " v => decVec (decFp R.p) n v

/-- Right multiplication by the identity rectangle of a square shape cancels. -/
theorem cancel_idR {L : Type*} [Field L] {a b : ℕ} (h : a = b) {X Y : Matrix (Fin a) (Fin b) L}
    (hXY : X * (idR a b)ᵀ = Y * (idR a b)ᵀ) : X = Y := by
  subst h
  simpa [idR_self] using hXY

/-- For a square shape, padding by `idR` is the square view. -/
theorem mul_idR_eq_submatrix {L : Type*} [Field L] {a b : ℕ} (h : a = b)
    (X : Matrix (Fin a) (Fin b) L) : X * (idR a b)ᵀ = X.submatrix id (Fin.cast h) := by
  subst h
  simp [idR_self]

variable (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
  [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

/-- The hypotheses on the target model used below. -/
structure TgtOK (ρ₁ : ∀ j, R.grp →* GL (Fin (M.S j).a) (M.S j).L)
    (ρ₂ : ∀ j, R.grp →* GL (Fin (M.S j).b) (M.S j).L) : Prop where
  field : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p
  p2 : R.p = 2
  B₁ : ∀ j, R.BasicOK (M.S j).field (M.S j).a (M.S j).src₁ (M.S j).coord₁ (ρ₁ j)
  B₂ : ∀ j, R.BasicOK (M.S j).field (M.S j).b (M.S j).src₂ (M.S j).coord₂ (ρ₂ j)
  kind : ∀ j, (M.S j).KindOK (ρ₁ j) (ρ₂ j)
  rel : M.relSub R.p ≤ fixedSub (M.rep ρ₁ ρ₂)

variable {M} {ρ₁ : ∀ j, R.grp →* GL (Fin (M.S j).a) (M.S j).L}
  {ρ₂ : ∀ j, R.grp →* GL (Fin (M.S j).b) (M.S j).L}

theorem TgtOK.hk (hT : TgtOK M ρ₁ ρ₂) (j : Fin M.s) : (M.S j).kind ≤ 5 := (hT.kind j).1

theorem TgtOK.hab (hT : TgtOK M ρ₁ ρ₂) (j : Fin M.s) (h : 2 ≤ (M.S j).kind) :
    (M.S j).a = (M.S j).b := ((hT.kind j).2.2.1 h).1

theorem TgtOK.hJ (hT : TgtOK M ρ₁ ρ₂) (j : Fin M.s) : FormOK (M.S j) := fun h => by
  obtain ⟨h1, h2, h3, -⟩ := (hT.kind j).2.2.2 h
  exact ⟨h1, h2, h3⟩

/-- The candidate span, written `relA`. -/
abbrev BS (M : ModelPres) (j : Fin M.s) : List FVec :=
  basisS R.p M.summands (relA R.p M.summands M.rel) j

/-- The pivot `c₀` as a matrix. -/
abbrev c0M (M : ModelPres) (j : Fin M.s) : Matrix (Fin (M.S j).a) (Fin (M.S j).b) (M.S j).L :=
  Coord R.p (M.S j) (V[mJ M j] ((BS (R := R) M j).getD 0 []))

/-- Elements of the candidate span decode to fixed matrices. -/
theorem TgtOK.fixed (hT : TgtOK M ρ₁ ρ₂) {j : Fin M.s} (htrk : trk (M.S j) = true)
    {u : Fin (mJ M j) → ZMod R.p} (hu : u ∈ spanVecs (decFp R.p) (mJ M j) (BS (R := R) M j))
    (g : R.grp) :
    (ρ₁ j g : Matrix (Fin (M.S j).a) (Fin (M.S j).a) (M.S j).L) * Coord R.p (M.S j) u *
      (ρ₂ j g : Matrix (Fin (M.S j).b) (Fin (M.S j).b) (M.S j).L)ᵀ = Coord R.p (M.S j) u := by
  rw [BS, basisS_span M _ j htrk] at hu
  exact candSpan_fixed M hT.field hT.p2 hT.hk hT.hab hT.hJ hT.B₁ hT.B₂ hT.kind hT.rel j htrk hu g

/-- **The facts about an active summand.** -/
theorem active_facts (hT : TgtOK M ρ₁ ρ₂) {Fs : Fin R.t → ClFactor R.p} {Φ : ClProd Fs →* R.grp}
    (hW : R.ClassicalWitness Fs Φ)
    (hbasic : ∀ j, IsBasicRep Fs ((ρ₁ j).comp Φ) ∧ IsBasicRep Fs ((ρ₂ j).comp Φ))
    {j : Fin M.s} (hact : actS R.p M.summands (relA R.p M.summands M.rel) j = true) :
    c0M (R := R) M j ≠ 0 ∧
    (∀ g, (ρ₁ j g : Matrix (Fin (M.S j).a) (Fin (M.S j).a) (M.S j).L) * c0M (R := R) M j *
      (ρ₂ j g : Matrix (Fin (M.S j).b) (Fin (M.S j).b) (M.S j).L)ᵀ = c0M (R := R) M j) ∧
    ((M.S j).src₁ = none → ∀ g, ρ₂ j g = 1) ∧
    (∀ i δ, (M.S j).src₁ = some (i, δ) → (M.S j).a = (M.S j).b ∧
      IsUnit (c0M (R := R) M j * (idR (M.S j).a (M.S j).b)ᵀ)) := by
  have htrk := trk_of_actS M _ hact
  have hpos : 0 < (BS (R := R) M j).length := by simpa [actS] using hact
  have hget : (BS (R := R) M j).getD 0 [] = (BS (R := R) M j)[0] :=
    List.getD_eq_getElem _ _ hpos
  have hne : c0M (R := R) M j ≠ 0 := by
    intro h0
    have hli := basisS_li (R := R) M (relA R.p M.summands M.rel) j
    have hv := hli.ne_zero ⟨0, hpos⟩
    apply hv
    have : (V[mJ M j] ((BS (R := R) M j).getD 0 [])) = 0 :=
      Coord_injective (hT.field j).1 (hT.field j).2 (h0.trans (Coord_zero (hT.field j).2).symm)
    rw [hget] at this
    exact this
  have hfix : ∀ g, (ρ₁ j g : Matrix (Fin (M.S j).a) (Fin (M.S j).a) (M.S j).L) *
      c0M (R := R) M j * (ρ₂ j g : Matrix (Fin (M.S j).b) (Fin (M.S j).b) (M.S j).L)ᵀ =
        c0M (R := R) M j := fun g =>
    hT.fixed htrk (Submodule.subset_span ⟨_, by rw [hget]; exact List.getElem_mem _, rfl⟩) g
  obtain ⟨hstab, -, hsurj, -⟩ := id hW
  refine ⟨hne, hfix, fun hsrc g => ?_, fun i δ hsrc => ?_⟩
  · have h1 := hT.B₁ j
    rw [hsrc] at h1
    rcases basic_dich_comp hstab Φ hsurj (ρ₂ j) (hbasic j).2 with h | ⟨-, hN⟩
    · exact h g
    · exact absurd (fixed_zero_left (ρ₁ j) (ρ₂ j) h1 hN hfix) hne
  · have hB : R.BasicOK (M.S j).field (M.S j).a (some (i, δ)) (M.S j).coord₁ (ρ₁ j) :=
      hsrc ▸ hT.B₁ j
    obtain ⟨hI, hN, -⟩ := basic_some hW (hT.field j).1 hB (hbasic j).1
    rcases basic_dich_comp hstab Φ hsurj (ρ₂ j) (hbasic j).2 with h | ⟨hI₂, -⟩
    · exact absurd (fixed_zero_right (ρ₁ j) (ρ₂ j) hN h hfix) hne
    · obtain ⟨hab, hu⟩ := fixed_isUnit (ρ₁ j) (ρ₂ j) hI hI₂ hfix hne
      exact ⟨hab, by rw [mul_idR_eq_submatrix hab]; exact hu⟩

section Job

variable (hT : TgtOK M ρ₁ ρ₂) {Fs : Fin R.t → ClFactor R.p} {Φ : ClProd Fs →* R.grp}
  (hW : R.ClassicalWitness Fs Φ)
  (hbasic : ∀ j, IsBasicRep Fs ((ρ₁ j).comp Φ) ∧ IsBasicRep Fs ((ρ₂ j).comp Φ))
  {j : Fin M.s} (hact : actS R.p M.summands (relA R.p M.summands M.rel) j = true) {i : ℕ} {δ : Bool}
  (hsrc : (M.S j).src₁ = some (i, δ))
include hT hW hbasic hact hsrc

local notation "MD[" A "]" => decMat (decFp R.p) (R.d i) (R.d i) A
local notation "C₀" => c0L R.p M.summands (relA R.p M.summands M.rel) j

/-- **The shift matrix of a candidate commutes with `D`.** -/
theorem job_comm (u : FVec) (hu : (V[mJ M j] u) ∈ spanVecs (decFp R.p) (mJ M j) (BS (R := R) M j))
    (g : R.grp) :
    ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *
        MD[trIf R.p (R.d i) δ
            (uMatC R.p (R.d i) (M.S j) (xMat (u) 0 (M.S j).a (M.S j).b (degL (M.S j))) C₀)] =
      MD[trIf R.p (R.d i) δ
          (uMatC R.p (R.d i) (M.S j) (xMat (u) 0 (M.S j).a (M.S j).b (degL (M.S j))) C₀)] *
        ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) := by
  have htrk := trk_of_actS M _ hact
  obtain ⟨-, hfix, -, hsq⟩ := active_facts hT hW hbasic hact
  obtain ⟨hab, hCu⟩ := hsq i δ hsrc
  have hB : R.BasicOK (M.S j).field (M.S j).a (some (i, δ)) (M.S j).coord₁ (ρ₁ j) :=
    hsrc ▸ hT.B₁ j
  have hdC := decMat_c0L M (relA R.p M.summands M.rel) hT.field j hab.le
  have hdZ : decMat (M.S j).field.dec (M.S j).a (M.S j).a
      (xMat (u) 0 (M.S j).a (M.S j).b (degL (M.S j))) =
      Coord R.p (M.S j) (V[mJ M j] u) * (idR (M.S j).a (M.S j).b)ᵀ := by
    rw [decMat_xMat_slice (M.S j) (hT.field j).1 (hT.field j).2 _ 0 hab.le, decVec_sliceL_zero]
  refine comm_of_conj (hT.field j).1 (hT.field j).2 hB _ _ (by rw [hdC]; exact hCu) g ?_
  rw [hdC, hdZ]
  have := conj_sq hab (ρ₁ j g) (ρ₂ j g) (X := Coord R.p (M.S j) (V[mJ M j] u))
    (Y := Coord R.p (M.S j) (V[mJ M j] u)) (Z := 0) hCu (hfix g)
    (by rw [add_zero]; exact hT.fixed htrk hu g)
  simpa only [Matrix.zero_mul, add_zero] using this

/-- **The realized equation of a job.** -/
theorem job_eqn (x y z : FVec) (ox oy : ℕ) (g : R.grp)
    (heq : (ρ₁ j g : Matrix (Fin (M.S j).a) (Fin (M.S j).a) (M.S j).L) *
        Coord R.p (M.S j) (V[mJ M j] (sliceL x ox (mJ M j))) *
        (ρ₂ j g : Matrix (Fin (M.S j).b) (Fin (M.S j).b) (M.S j).L)ᵀ =
      Coord R.p (M.S j) (V[mJ M j] (sliceL y oy (mJ M j))) + Coord R.p (M.S j) (V[mJ M j] z)) :
    ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *
        MD[trIf R.p (R.d i) δ
            (uMatC R.p (R.d i) (M.S j) (xMat (x) ox (M.S j).a (M.S j).b (degL (M.S j))) C₀)] =
      (MD[trIf R.p (R.d i) δ
          (uMatC R.p (R.d i) (M.S j) (xMat (y) oy (M.S j).a (M.S j).b (degL (M.S j))) C₀)] +
        MD[trIf R.p (R.d i) δ
            (uMatC R.p (R.d i) (M.S j) (xMat (z) 0 (M.S j).a (M.S j).b (degL (M.S j))) C₀)]) *
        ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) := by
  obtain ⟨-, hfix, -, hsq⟩ := active_facts hT hW hbasic hact
  obtain ⟨hab, hCu⟩ := hsq i δ hsrc
  have hB : R.BasicOK (M.S j).field (M.S j).a (some (i, δ)) (M.S j).coord₁ (ρ₁ j) :=
    hsrc ▸ hT.B₁ j
  have hdC := decMat_c0L M (relA R.p M.summands M.rel) hT.field j hab.le
  have hd : ∀ (u : FVec) (o : ℕ), decMat (M.S j).field.dec (M.S j).a (M.S j).a
      (xMat (u) o (M.S j).a (M.S j).b (degL (M.S j))) =
      Coord R.p (M.S j) (V[mJ M j] (sliceL u o (mJ M j))) * (idR (M.S j).a (M.S j).b)ᵀ :=
    fun u o => decMat_xMat_slice (M.S j) (hT.field j).1 (hT.field j).2 _ o hab.le
  refine eqn_of_conj (hT.field j).1 (hT.field j).2 hB _ _ _ _ (by rw [hdC]; exact hCu) g ?_
  rw [hdC, hd, hd, hd, decVec_sliceL_zero]
  exact conj_sq hab (ρ₁ j g) (ρ₂ j g) hCu (hfix g) heq

/-- **The shift matrices of distinct candidates are distinct.** -/
theorem job_inj {budget : ℕ} {co co' : FVec}
    (hco : co ∈ allVecs R.p (BS (R := R) M j).length budget)
    (hco' : co' ∈ allVecs R.p (BS (R := R) M j).length budget)
    (h : MD[trIf R.p (R.d i) δ (uMatC R.p (R.d i) (M.S j)
        (xMat (candV R.p M.summands (relA R.p M.summands M.rel) j co) 0 (M.S j).a (M.S j).b
          (degL (M.S j))) C₀)] =
      MD[trIf R.p (R.d i) δ (uMatC R.p (R.d i) (M.S j)
        (xMat (candV R.p M.summands (relA R.p M.summands M.rel) j co') 0 (M.S j).a (M.S j).b
          (degL (M.S j))) C₀)]) : co = co' := by
  obtain ⟨-, -, -, hsq⟩ := active_facts hT hW hbasic hact
  obtain ⟨hab, hCu⟩ := hsq i δ hsrc
  have hB : R.BasicOK (M.S j).field (M.S j).a (some (i, δ)) (M.S j).coord₁ (ρ₁ j) :=
    hsrc ▸ hT.B₁ j
  have hdC := decMat_c0L M (relA R.p M.summands M.rel) hT.field j hab.le
  have h1 := uMatC_inj (hT.field j).1 (hT.field j).2 hB _ _ _ (by rw [hdC]; exact hCu) h
  rw [decMat_candV M _ hT.field j hab.le, decMat_candV M _ hT.field j hab.le] at h1
  exact candV_inj M _ j hco hco'
    (Coord_injective (hT.field j).1 (hT.field j).2 (cancel_idR hab h1))

/-- **The size of the candidate span of a job.** -/
theorem card_basis_job : R.p ^ (BS (R := R) M j).length ≤ R.p ^ R.d i := by
  have htrk := trk_of_actS M _ hact
  obtain ⟨-, -, -, hsq⟩ := active_facts hT hW hbasic hact
  obtain ⟨hab, hCu⟩ := hsq i δ hsrc
  have hB : R.BasicOK (M.S j).field (M.S j).a (some (i, δ)) (M.S j).coord₁ (ρ₁ j) :=
    hsrc ▸ hT.B₁ j
  have hdC := decMat_c0L M (relA R.p M.summands M.rel) hT.field j hab.le
  set n := (BS (R := R) M j).length
  let uα : (Fin n → ZMod R.p) → Fin (mJ M j) → ZMod R.p := fun α =>
    ∑ t : Fin n, α t • V[mJ M j] (BS (R := R) M j)[t]
  have huα : ∀ α, uα α ∈ spanVecs (decFp R.p) (mJ M j) (BS (R := R) M j) := fun α =>
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩)
  let F : (Fin n → ZMod R.p) → Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p) := fun α =>
    MD[trIf R.p (R.d i) δ
        (uMatC R.p (R.d i) (M.S j) (xMat (vecL (uα α)) 0 (M.S j).a (M.S j).b (degL (M.S j))) C₀)]
  have hdZ : ∀ α, decMat (M.S j).field.dec (M.S j).a (M.S j).a
      (xMat (vecL (uα α)) 0 (M.S j).a (M.S j).b (degL (M.S j))) =
      Coord R.p (M.S j) (uα α) * (idR (M.S j).a (M.S j).b)ᵀ := fun α => by
    rw [decMat_xMat_slice (M.S j) (hT.field j).1 (hT.field j).2 _ 0 hab.le, decVec_sliceL_zero,
      decVec_vecL]
  have hinj : Function.Injective F := by
    intro α β h
    have h1 := uMatC_inj (hT.field j).1 (hT.field j).2 hB _ _ _ (by rw [hdC]; exact hCu) h
    rw [hdZ, hdZ] at h1
    have h2 := Coord_injective (hT.field j).1 (hT.field j).2 (cancel_idR hab h1)
    have h0 : (∑ t : Fin n, (α t - β t) • (V[mJ M j] (BS (R := R) M j)[t])) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h2
    have hli := basisS_li (R := R) M (relA R.p M.summands M.rel) j
    have := Fintype.linearIndependent_iff.1 hli _ h0
    funext t
    exact sub_eq_zero.1 (this t)
  have hc : ∀ α (g : R.grp), ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i))
      (ZMod R.p)) * F α = F α * ((R.natGL i g : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i))
        (ZMod R.p)) := fun α g =>
    job_comm hT hW hbasic hact hsrc _ (by rw [decVec_vecL]; exact huα α) g
  have := card_le_of_comm hW hB.1 F hinj hc
  rwa [Fintype.card_fun, Fintype.card_fin, ZMod.card] at this

end Job

end

end GroupIso.W10Shifts
