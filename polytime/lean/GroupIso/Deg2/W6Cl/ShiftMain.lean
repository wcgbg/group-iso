import GroupIso.Deg2.W6Cl.ShiftFacts

/-!
# The scalar-shift tuples in odd characteristic: the specification

The specification of `W5Cl.odd_shifts` for `shiftAlg` (`family:projected-equation-construction`, with
`family:scalar-shifts`):

* `shiftAlg_listed`: every listed vector lies in the correlated scalar subspace `C`;
* `shiftAlg_realized`: every shift realized by an element `g` of `D` is listed. The realized shift
  `v = g·x - y ∈ C ≤ Σ` is scalar, `λ_j I`, in the first copy of every summand and zero elsewhere
  (`family:odd-target-models`). On an inactive summand `λ_j = 0`; on an active
  summand with trivial first module `λ_j` is the forced shift `x_j(0,0) - y_j(0,0)`; on an active
  summand over `V_i` (or its dual), `N = g_i` is a nonzero solution in the double commutant of the
  equations of all such summands with the coordinates of the `λ_j` (`conj_of_shift`,
  `semEq_of_conj`, `semEq_iff`), so these coordinates form a path of the factor search
  (`factorSearch_mem`, with the count `countOK`). The combination of the paths with the forced
  shifts is formed (`combineL_mem`) and decodes to `v`, hence lies in the span of the relations.
-/

namespace GroupIso.W6Cl

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA

noncomputable section

/-! ### Generic list facts -/

theorem foldl_trivStep (J : QTMTInst) (summ : List SumPres) (rel : List FVec) (x y : FVec)
    (L : List ℕ) (acc : FVec) :
    L.foldl (trivStep J.field.p summ rel x y) acc =
      ((L.filter fun j => activeS J.field.p rel summ j && !(summ.getD j defS).src₁.isSome).map
        fun j => (j, forcedL J.field.p (offM summ j) (degL (summ.getD j defS)) x y)).foldl
        (fun c e => vecAddP J.field.p (mdimS summ) c (embJ J summ e.1 e.2)) acc := by
  induction L generalizing acc with
  | nil => rfl
  | cons j L ih =>
    rw [List.foldl_cons, ih, List.filter_cons]
    unfold trivStep
    by_cases h1 : activeS J.field.p rel summ j = true
    · by_cases h2 : (summ.getD j defS).src₁.isSome = true
      · rw [ite_eq_left h1, ite_eq_left h2]
        simp only [h1, h2, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      · rw [ite_eq_left h1, ite_eq_right h2]
        simp only [Bool.not_eq_true] at h2
        simp only [h1, h2, Bool.not_false, Bool.and_self, ite_true, List.map_cons,
          List.foldl_cons]
        rfl
    · rw [ite_eq_right h1]
      simp only [Bool.not_eq_true] at h1
      simp only [h1, Bool.false_and, Bool.false_eq_true, ite_false]

theorem sum_range_ite {α : Type*} [AddCommMonoid α] (n i₀ : ℕ) (e : α) (f : ℕ → α)
    (hf : ∀ i, f i = if i = i₀ then e else 0) :
    ((List.range n).map f).sum = if i₀ < n then e else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [hf n]
    split_ifs <;> first | (exfalso; omega) | simp

/-- The coordinates of a field element, as a coefficient list. -/
def lamOf {F : FieldPres} (hF : F.Valid) (c : F.K) : FElt :=
  List.ofFn fun t => (FqLA.coord hF c t).val

theorem length_lamOf {F : FieldPres} (hF : F.Valid) (c : F.K) : (lamOf hF c).length = F.deg := by
  simp [lamOf]

theorem lt_of_mem_lamOf {F : FieldPres} (hF : F.Valid) (c : F.K) :
    ∀ e ∈ lamOf hF c, e < F.p := by
  intro e he
  obtain ⟨t, rfl⟩ := List.mem_ofFn.1 he
  have : NeZero F.p := ⟨hF.prime.ne_zero⟩
  exact ZMod.val_lt _

theorem dec_lamOf {F : FieldPres} (hF : F.Valid) (c : F.K) : F.dec (lamOf hF c) = c := by
  have : NeZero F.p := ⟨hF.prime.ne_zero⟩
  apply (FqLA.coord hF).injective
  rw [FqLA.coord_dec_of_length_le hF (length_lamOf hF c).le]
  funext t
  rw [lamOf, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  exact ZMod.natCast_zmod_val _

/-! ### The model -/

section Model

variable (J : QTMTInst) (o : ReprRedOut) (x y : FVec)

theorem rep_apply_fst {G : Type*} [Group G] (M : ModelPres)
    (ρ₁ : ∀ j, G →* GL (Fin (M.S j).a) (M.S j).L) (ρ₂ : ∀ j, G →* GL (Fin (M.S j).b) (M.S j).L)
    (g : G) (A : M.Amb) (j : Fin M.s) :
    (M.rep ρ₁ ρ₂ g A j).1 = ((ρ₁ j g : GL _ _) : Matrix _ _ (M.S j).L) * (A j).1 *
      ((ρ₂ j g : GL _ _) : Matrix _ _ (M.S j).L)ᵀ := rfl

/-- The forced shifts of the active summands with trivial first module. -/
def trivP : List (ℕ × FElt) :=
  ((List.range o.model.summands.length).filter fun j =>
      activeS J.field.p o.model.rel o.model.summands j &&
        !(o.model.summands.getD j defS).src₁.isSome).map
    fun j => (j, forcedL J.field.p (offM o.model.summands j)
      (degL (o.model.summands.getD j defS)) x y)

theorem trivVec_eq :
    trivVec J.field.p o.model.summands o.model.rel x y = cOf J o.model.summands (trivP J o x y) := by
  unfold trivVec cOf trivP
  rw [foldl_trivStep]

variable [Fact J.field.p.Prime]

theorem unflat_foldl_add (hP : ∀ j, (o.model.S j).field.p = J.field.p) (w : ℕ → FVec)
    (L : List ℕ) (u : FVec) :
    o.model.unflat (decVec (decFp J.field.p) o.model.dim
      (L.foldl (fun u i => vecAddP J.field.p (mdimS o.model.summands) u (w i)) u)) =
      o.model.unflat (decVec (decFp J.field.p) o.model.dim u) +
        (L.map fun i => o.model.unflat (decVec (decFp J.field.p) o.model.dim (w i))).sum := by
  induction L generalizing u with
  | nil => simp
  | cons i L ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc, mdimS_eq o.model,
      decVec_vecAddP, unflat_add' o.model hP]

/-- The shift vectors of a filtered list of summands, on one summand. -/
theorem sum_embJ_apply (pr : ℕ → Bool)
    (f : ℕ → FElt) (L : List ℕ) (hL : L.Nodup) (hLs : ∀ j ∈ L, j < o.model.s)
    (j' : Fin o.model.s) :
    ((((L.filter pr).map fun j => (j, f j)).map fun q => o.model.unflat (decVec (decFp J.field.p)
      o.model.dim (embJ J o.model.summands q.1 q.2)))).sum j' =
      if (j' : ℕ) ∈ L ∧ pr j' = true then
        o.model.unflat (decVec (decFp J.field.p) o.model.dim (embJ J o.model.summands j' (f j'))) j'
      else 0 := by
  induction L with
  | nil => simp
  | cons j L ih =>
    have hjL := (List.nodup_cons.1 hL).1
    have ih' := ih (List.nodup_cons.1 hL).2 fun j hj => hLs j (List.mem_cons_of_mem _ hj)
    have hjs : j < o.model.s := hLs j List.mem_cons_self
    rw [List.filter_cons]
    by_cases hpj : pr j = true
    · rw [ite_eq_left hpj, List.map_cons, List.map_cons, List.sum_cons, Pi.add_apply, ih']
      by_cases hjj : j = j'
      · subst hjj
        rw [ite_eq_right (fun h => hjL h.1), add_zero, ite_eq_left ⟨List.mem_cons_self, hpj⟩]
      · have h0 := unflat_embJ_ne J o ⟨j, hjs⟩ j' (fun h => hjj (congrArg Fin.val h).symm) (f j)
        simp only at h0
        rw [h0, zero_add]
        congr 1
        simp only [List.mem_cons, eq_iff_iff]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd h1.symm hjj
          · exact ⟨h1, h2⟩
    · rw [ite_eq_right hpj, ih']
      congr 1
      simp only [List.mem_cons, eq_iff_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h1 | h1, h2⟩
        · subst h1; exact absurd h2 hpj
        · exact ⟨h1, h2⟩

theorem list_sum_apply {ι : Type*} {α : ι → Type*} [∀ i, AddCommMonoid (α i)] {β : Type*}
    (L : List β) (F : β → ∀ i, α i) (i : ι) : (L.map F).sum i = (L.map fun b => F b i).sum := by
  induction L with
  | nil => rfl
  | cons b L ih => simp [ih]

/-- The matrix of `g ∈ D` on `V_i`. -/
abbrev gMat (J : QTMTInst) (i : ℕ) (g : (Deg2.Cl.toRR J).grp) :
    Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p) :=
  (((Deg2.Cl.toRR J).natGL i g : GL (Fin ((Deg2.Cl.toRR J).d i)) (ZMod (Deg2.Cl.toRR J).p)) :
    Matrix (Fin ((Deg2.Cl.toRR J).d i)) (Fin ((Deg2.Cl.toRR J).d i)) (ZMod (Deg2.Cl.toRR J).p))

/-! ### Listed vectors lie in `C` -/

theorem shiftAlg_listed (hP : ∀ j, (o.model.S j).field.p = J.field.p) :
    ∀ c ∈ shiftAlg (J, o, x, y),
      o.model.unflat (decVec (decFp J.field.p) o.model.dim c) ∈ o.model.relSub J.field.p := by
  intro c hc
  have h := (List.mem_filter.1 hc).2
  rw [FpLA.memSpan_iff, mdimS_eq o.model] at h
  exact unflat_mem_relSub o.model hP h

/-! ### Realized shifts are listed -/

/-- **Every realized shift is listed** (`family:projected-equation-construction`). -/
theorem shiftAlg_realized (hG : Deg2.Cl.Good J) (hp2 : J.field.p ≠ 2)
    (hSpec : (Deg2.Cl.toRR J).Spec o)
    (ρ₁ : ∀ j, (Deg2.Cl.toRR J).grp →* GL (Fin (o.model.S j).a) (o.model.S j).L)
    (ρ₂ : ∀ j, (Deg2.Cl.toRR J).grp →* GL (Fin (o.model.S j).b) (o.model.S j).L)
    (hacts : ModelActs (Deg2.Cl.toRR J) o ρ₁ ρ₂) (g : (Deg2.Cl.toRR J).grp)
    (hv : o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp J.field.p) o.model.dim x)) -
        o.model.unflat (decVec (decFp J.field.p) o.model.dim y) ∈ o.model.relSub J.field.p) :
    ∃ c ∈ shiftAlg (J, o, x, y),
      o.model.rep ρ₁ ρ₂ g (o.model.unflat (decVec (decFp J.field.p) o.model.dim x)) =
        o.model.unflat (decVec (decFp J.field.p) o.model.dim y) +
          o.model.unflat (decVec (decFp J.field.p) o.model.dim c) := by
  have hRV := hG.rr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨_, hMod⟩, _⟩ := hSpec
  have hMod' := hMod
  obtain ⟨hfield, hM⟩ := hMod'
  have hV : ∀ j : Fin o.model.s, (o.model.S j).field.Valid := fun j =>
    (hfield _ (List.getElem_mem _)).1
  have hP : ∀ j : Fin o.model.s, (o.model.S j).field.p = J.field.p := fun j =>
    (hfield _ (List.getElem_mem _)).2
  have inst1 : ∀ j : Fin o.model.s, Fact (o.model.S j).field.p.Prime :=
    fun j => ⟨(hV j).prime⟩
  have inst2 : ∀ j : Fin o.model.s, Fact (Irreducible (o.model.S j).field.toPoly) :=
    fun j => ⟨(hV j).irreducible⟩
  obtain ⟨ρ₁', ρ₂', hB₁, hB₂, -, hodd, -⟩ := @hM inst1 inst2
  have e1 : ρ₁' = ρ₁ := funext fun j => basicOK_unique' (hB₁ j) (hacts j).1
  have e2 : ρ₂' = ρ₂ := funext fun j => basicOK_unique' (hB₂ j) (hacts j).2
  subst e1 e2
  set X := o.model.unflat (decVec (decFp J.field.p) o.model.dim x)
  set Y := o.model.unflat (decVec (decFp J.field.p) o.model.dim y)
  set v := o.model.rep ρ₁' ρ₂' g X - Y with hvdef
  have hsig : ∀ A ∈ o.model.relSub J.field.p, A ∈ o.model.sigma (o.model.rep ρ₁' ρ₂') :=
    fun A hA => (hodd hp2).2 hA
  obtain ⟨hvS, -⟩ := mem_sigma_iff' o.model (hsig v hv)
  choose lam hlam using fun j => (hvS j).2
  -- active summands: square, with fixed identity
  have hactF : ∀ j : Fin o.model.s, activeS J.field.p o.model.rel o.model.summands j = true →
      0 < (o.model.S j).a ∧ ∃ hab : (o.model.S j).a = (o.model.S j).b, ∀ h,
        ((ρ₁' j h : GL _ _) : Matrix (Fin (o.model.S j).a) (Fin (o.model.S j).a) (o.model.S j).L) *
          idR (o.model.S j).a (o.model.S j).b *
          ((ρ₂' j h : GL _ _) : Matrix (Fin (o.model.S j).b) (Fin (o.model.S j).b) (o.model.S j).L)ᵀ =
          idR (o.model.S j).a (o.model.S j).b := by
    intro j hj
    obtain ⟨r, hr, hne⟩ := exists_rel_ne_of_active o.model hV hP j hj
    have hrS := mem_sigma_iff' o.model (hsig _ (AddSubgroup.subset_closure ⟨r, hr, rfl⟩))
    obtain ⟨-, μ, hμ, hab'⟩ := hrS.1 j
    have hab : (o.model.S j).a = (o.model.S j).b := by
      by_contra h; exact hne (hab' h)
    have ha : 0 < (o.model.S j).a := by
      rcases Nat.eq_zero_or_pos (o.model.S j).a with h | h
      · exact absurd (Matrix.ext fun r _ => absurd r.2 (by omega)) hne
      · exact h
    refine ⟨ha, hab, fun h => ?_⟩
    have hμ0 : μ ≠ 0 := by
      rintro rfl; apply hne; rw [hμ]; ext; simp [scalarRect]
    have hf := congrArg (fun A => (A j).1) (hrS.2 h)
    simp only [rep_apply_fst] at hf
    rw [hμ, scalarRect_eq_smul, Matrix.mul_smul, Matrix.smul_mul] at hf
    have := congrArg (μ⁻¹ • ·) hf
    simpa only [smul_smul, inv_mul_cancel₀ hμ0, one_smul] using this
  -- the coordinates of the shifts
  set lamJ : ℕ → FElt := fun j => if h : j < o.model.s then lamOf (hV ⟨j, h⟩) (lam ⟨j, h⟩) else []
    with hlamJ
  have hlamJ' : ∀ j : Fin o.model.s, lamJ j = lamOf (hV j) (lam j) := fun j => by
    simp only [hlamJ, dite_eq_left j.2]
  -- the realized shift on a summand, in the first copy
  have heq : ∀ j : Fin o.model.s,
      ((ρ₁' j g : GL _ _) : Matrix (Fin (o.model.S j).a) (Fin (o.model.S j).a) (o.model.S j).L) *
        (X j).1 *
        ((ρ₂' j g : GL _ _) : Matrix (Fin (o.model.S j).b) (Fin (o.model.S j).b) (o.model.S j).L)ᵀ =
        (Y j).1 + scalarRect (lam j) := by
    intro j
    rw [← rep_apply_fst, ← (hlam j).1, hvdef, Pi.sub_apply, Prod.fst_sub, add_sub_cancel]
  -- the summands of a factor
  have hjob : ∀ i j, isJob J.field.p o.model.rel o.model.summands i j = true →
      gMat J i g ≠ 0 ∧ gMat J i g ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧
        EqOK J o.model.summands x y i (j, lamJ j) (gMat J i g) ∧
        lamJ j ∈ candL J.field.p (degL (o.model.summands.getD j defS)) J.budget := by
    intro i j hJ
    obtain ⟨hj, hact, hsrc⟩ := isJob_spec hJ
    set jF : Fin o.model.s := ⟨j, hj⟩
    have hgd : o.model.summands.getD j defS = o.model.S jF := List.getD_eq_getElem _ _ hj
    rw [hgd] at hsrc
    have hB : (Deg2.Cl.toRR J).BasicOK (o.model.S jF).field (o.model.S jF).a
        (some (i, dlt o.model.summands j)) (o.model.S jF).coord₁ (ρ₁' jF) := hsrc ▸ hB₁ jF
    have hi : i < (Deg2.Cl.toRR J).t := hB.1
    have hD := dim_eq_of_basicOK (hV jF) (hP jF) hB
    obtain ⟨ha, hab, hfix⟩ := hactF jF hact
    have hdeg := (hV jF).deg_pos
    have hlj : lamJ j = lamOf (hV jF) (lam jF) := hlamJ' jF
    refine ⟨?_, natGL_mem_initB hi g, ?_, ?_⟩
    · have : Nonempty (Fin (dN J.dims i)) := ⟨⟨0, show 0 < (Deg2.Cl.toRR J).d i by
        rw [hD]; positivity⟩⟩
      exact Units.ne_zero _
    · have hc := conj_of_shift hab (Units.isUnit _) (hfix g) (heq jF)
      rw [← decMat_xMat o.model jF (hV jF) (hP jF) x hab.le,
        ← decMat_xMat o.model jF (hV jF) (hP jF) y hab.le, ← dec_lamOf (hV jF) (lam jF),
        ← hlj] at hc
      have hs := semEq_of_conj hB g hc
      have h := (semEq_iff (hV jF) (hP jF) hB _ _ (scalMat (o.model.S jF).a (lamJ j))
        (decMat_scalMat _ _ _) _).1 hs
      unfold EqOK Umat Mmat
      rw [hgd, offM_getD]
      exact h
    · rw [hgd, hlj]
      have h1 : (o.model.S jF).field.deg ≤ (Deg2.Cl.toRR J).d i := by
        rw [hD]; exact Nat.le_mul_of_pos_left _ ha
      have h2 : (Deg2.Cl.toRR J).d i ≤ J.dims.sum := by
        show J.dims.getD i 0 ≤ _
        rw [List.getD_eq_getElem _ _ hi]
        exact List.le_sum_of_mem (List.getElem_mem _)
      refine candL_complete ?_ (length_lamOf _ _) fun e he => hP jF ▸ lt_of_mem_lamOf _ _ e he
      calc J.field.p ^ degL (o.model.S jF) ≤ J.field.p ^ J.dims.sum :=
            Nat.pow_le_pow_right (Fact.out : J.field.p.Prime).pos (h1.trans h2)
        _ ≤ J.budget := hRV.budget
  -- the combination
  set w : ℕ → FVec := fun i => cOf J o.model.summands
    ((jobsOf J o.model.summands o.model.rel i (List.range o.model.summands.length)).map fun j => (j, lamJ j)) with hw
  have hwm : ∀ i < J.dims.length, w i ∈ factorSearch J o.model.summands o.model.rel x y i := fun i _ =>
    factorSearch_mem (countOK hRV hMod x y i) lamJ (gMat J i g) (hjob i)
  set c := (List.range J.dims.length).foldl (fun u i => vecAddP J.field.p (mdimS o.model.summands) u (w i))
    (trivVec J.field.p o.model.summands o.model.rel x y) with hc
  have hcm : c ∈ combineL J o.model.summands o.model.rel x y :=
    combineL_mem J o.model.summands o.model.rel x y w hwm (prod_mF_le J hRV.budget)
  -- the combination decodes to the realized shift
  have hrange : ∀ j ∈ List.range o.model.summands.length, j < o.model.s := fun j hj => List.mem_range.1 hj
  have hdec : o.model.unflat (decVec (decFp J.field.p) o.model.dim c) = v := by
    funext j'
    have hgd : o.model.summands.getD j' defS = o.model.S j' := List.getD_eq_getElem _ _ j'.2
    have hj'r : (j' : ℕ) ∈ List.range o.model.summands.length := List.mem_range.2 j'.2
    rw [hc, unflat_foldl_add J o hP w, trivVec_eq, unflat_cOf J o hP, Pi.add_apply,
      list_sum_apply (List.range J.dims.length)]
    have hwj : ∀ i, o.model.unflat (decVec (decFp J.field.p) o.model.dim (w i)) j' =
        if isJob J.field.p o.model.rel o.model.summands i j' = true then
          o.model.unflat (decVec (decFp J.field.p) o.model.dim
            (embJ J o.model.summands j' (lamJ j'))) j' else 0 := fun i => by
      rw [hw]
      rw [unflat_cOf J o hP, jobsOf, sum_embJ_apply J o _ _ _ (List.nodup_range) hrange]
      simp only [hj'r, true_and]
    simp only [hwj]
    unfold trivP
    rw [sum_embJ_apply J o _ _ _ (List.nodup_range) hrange]
    simp only [hj'r, true_and]
    by_cases hact : activeS J.field.p o.model.rel o.model.summands j' = true
    · obtain ⟨ha, hab, hfix⟩ := hactF j' hact
      have hdeg := (hV j').deg_pos
      have hb : 0 < (o.model.S j').b := hab ▸ ha
      rcases hsrc : (o.model.S j').src₁ with _ | ⟨i₀, δ⟩
      · -- trivial first module: the forced shift
        have hnot : ∀ i, isJob J.field.p o.model.rel o.model.summands i j' = false := fun i => by
          unfold isJob; rw [hgd, hsrc]; simp
        simp only [hnot, Bool.false_eq_true, ite_false, List.map_const', List.sum_replicate,
          smul_zero, add_zero, hact, hgd, hsrc, Option.isSome_none, Bool.not_false,
          Bool.and_self, ite_true]
        have hB := hB₁ j'
        rw [hsrc] at hB
        have hc1 := conj_of_shift hab (Units.isUnit _) (hfix g) (heq j')
        rw [hB g, Units.val_one, Matrix.one_mul, Matrix.mul_one] at hc1
        have h00 := congrFun (congrFun hc1 ⟨0, ha⟩) ⟨0, ha⟩
        rw [mul_idR_transpose_apply _ _ _ hb, Matrix.add_apply, mul_idR_transpose_apply _ _ _ hb,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
        have hf := dec_forcedL o.model j' (hV j') (hP j') x y ha hb
        rw [offM_getD]
        have hlf : (forcedL J.field.p (o.model.off j') (degL (o.model.S j')) x y).length =
            (o.model.S j').field.deg := by
          simp only [forcedL, List.length_map, List.length_range]; rfl
        rw [unflat_embJ_self J o hP hV j' _ hlf, hf]
        refine Prod.ext ?_ ((hvS j').1).symm
        rw [(hlam j').1]
        dsimp only
        congr 1
        linear_combination h00
      · -- a summand of factor `i₀`
        have hB := hB₁ j'
        rw [hsrc] at hB
        have hi₀ : i₀ < J.dims.length := hB.1
        have hjob' : ∀ i, isJob J.field.p o.model.rel o.model.summands i j' = decide (i = i₀) := fun i => by
          unfold isJob
          rw [hgd, hsrc, hact]
          simp only [Option.isSome_some, Bool.true_and, Option.getD_some]
          by_cases h : i₀ = i
          · subst h; simp
          · simp [h, Ne.symm h]
        have hnt : (activeS J.field.p o.model.rel o.model.summands j' && !(o.model.S j').src₁.isSome) = false :=
          by rw [hsrc]; simp
        rw [hgd, hnt]
        simp only [Bool.false_eq_true, ite_false, zero_add, hjob', decide_eq_true_eq]
        rw [sum_range_ite _ i₀ _ _ fun i => rfl, ite_eq_left hi₀,
          unflat_embJ_self J o hP hV j' _ (by rw [hlamJ' j']; exact length_lamOf _ _), hlamJ' j',
          dec_lamOf]
        exact Prod.ext (hlam j').1.symm ((hvS j').1).symm
    · -- inactive summand
      have hnot : ∀ i, isJob J.field.p o.model.rel o.model.summands i j' = false := fun i => by
        simp only [Bool.not_eq_true] at hact
        simp [isJob, hact]
      simp only [Bool.not_eq_true] at hact
      simp only [hnot, hact, Bool.false_and, Bool.false_eq_true, ite_false, List.map_const',
        List.sum_replicate, smul_zero, add_zero]
      exact (Prod.ext (fst_zero_of_inactive o.model hP j' hact hv) (hvS j').1).symm
  -- the combination is listed
  obtain ⟨w', hw', hw'eq⟩ := exists_span_of_relSub o.model hP hv
  have hcw : decVec (decFp J.field.p) o.model.dim c = w' :=
    unflat_injective o.model hV hP rfl (hdec.trans hw'eq.symm)
  refine ⟨c, List.mem_filter.2 ⟨hcm, ?_⟩, ?_⟩
  · show FpLA.memSpan J.field.p (mdimS o.model.summands) o.model.rel c = true
    rw [FpLA.memSpan_iff, mdimS_eq o.model, hcw]
    exact hw'
  · rw [hdec, hvdef, add_sub_cancel]

end Model

end

end GroupIso.W6Cl
