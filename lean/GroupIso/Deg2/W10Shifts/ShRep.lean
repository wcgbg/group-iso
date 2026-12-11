import GroupIso.Deg2.W10Shifts.ShTrk

/-!
# The scalar-shift tuples in characteristic two: the listed vectors and the representatives

* `shiftAlg2_listed`: every listed vector lies in the denominator `⊕_j den_j + C`;
* `repOf_mem`: if a combination `v` agrees modulo `locDenA` with an element of the span of `relA`,
  `repOf` lists an element `c` of that span with `v - c ∈ locDenA`.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA GroupIso.W6Cl
  GroupIso.GroupIsoSec.ModAlg

noncomputable section

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "V[" n "] " v => decVec (decFp R.p) n v

variable (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
  [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

omit [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)] in
/-- The combinations of `relA` lie in its span. -/
theorem combo_mem_span (α : FVec) (L : List FVec) :
    (V[M.dim] (combo R.p (mdimS M.summands) α L)) ∈ spanVecs (decFp R.p) M.dim L := by
  rw [mdimS_eq M, combo_dec]
  refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨L[t], List.getElem_mem _, rfl⟩

/-- **The span of `relA` decodes into the denominator.** -/
theorem unflat_mem_den_of_span (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p)
    (hp2 : R.p = 2) (hk : ∀ j, (M.S j).kind ≤ 5)
    (hab : ∀ j, 2 ≤ (M.S j).kind → (M.S j).a = (M.S j).b) (hJ : ∀ j, FormOK (M.S j))
    {w : Fin M.dim → ZMod R.p} (hw : w ∈ spanVecs (decFp R.p) M.dim (relA R.p M.summands M.rel)) :
    M.unflat w ∈ M.den R.p := by
  have hP : ∀ j, (M.S j).field.p = R.p := fun j => (hfield j).2
  rw [relA, spanVecs_append] at hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hw
  rw [W6Cl.unflat_add' M hP]
  refine AddSubgroup.add_mem _ ?_ ?_
  · exact le_sup_right (a := AddSubgroup.pi Set.univ fun j => (M.S j).den)
      (W6Cl.unflat_mem_relSub M hP hu)
  · exact le_sup_left (b := M.relSub R.p) ((denGens_iff M hfield hp2 hk hab hJ v).1 hv)

/-- **Every listed vector lies in the denominator.** -/
theorem shiftAlg2_listed {J : QTMTInst} (o : ReprRedOut) (x y : FVec)
    [∀ j, Fact (o.model.S j).field.p.Prime] [∀ j, Fact (Irreducible (o.model.S j).field.toPoly)]
    [Fact J.field.p.Prime]
    (hfield : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = J.field.p)
    (hp2 : J.field.p = 2) (hk : ∀ j, (o.model.S j).kind ≤ 5)
    (hab : ∀ j, 2 ≤ (o.model.S j).kind → (o.model.S j).a = (o.model.S j).b)
    (hJ : ∀ j, FormOK (o.model.S j)) :
    ∀ c ∈ shiftAlg2 (J, o, x, y),
      o.model.unflat (decVec (decFp J.field.p) o.model.dim c) ∈ o.model.den J.field.p := by
  intro c hc
  obtain ⟨v, -, hv⟩ := List.mem_flatMap.1 hc
  unfold repOf at hv
  split_ifs at hv with hs
  · rcases List.mem_singleton.1 hv with rfl
    exact unflat_mem_den_of_span (R := Deg2.Cl.toRR J) o.model hfield hp2 hk hab hJ
      (combo_mem_span (R := Deg2.Cl.toRR J) o.model _ _)
  · simp at hv

/-- The dot product with a row, as a linear form. -/
def dotL (n : ℕ) (row : FVec) (u : Fin n → ZMod R.p) : ZMod R.p := ∑ l : Fin n, (vel row l : ZMod R.p) * u l

theorem dotL_decVec (n : ℕ) (row v : FVec) :
    dotL (R := R) n row (V[n] v) = ((dotP R.p n row v : ℕ) : ZMod R.p) := by
  rw [cast_dotP]; rfl

theorem dotL_vecL (n : ℕ) (row : FVec) (u : Fin n → ZMod R.p) :
    ((dotP R.p n row (vecL u) : ℕ) : ZMod R.p) = dotL (R := R) n row u := by
  rw [← dotL_decVec, decVec_vecL]

theorem dotL_sub (n : ℕ) (row : FVec) (u v : Fin n → ZMod R.p) :
    dotL (R := R) n row (u - v) = dotL n row u - dotL n row v := by
  simp [dotL, mul_sub, Finset.sum_sub_distrib]

theorem dotL_sum (n : ℕ) (row : FVec) {m : ℕ} (β : Fin m → ZMod R.p) (u : Fin m → Fin n → ZMod R.p) :
    dotL (R := R) n row (∑ t, β t • u t) = ∑ t, β t * dotL n row (u t) := by
  simp only [dotL, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => by ring

omit [∀ j, Fact (Irreducible (M.S j).field.toPoly)] in
/-- **The flattened coordinates reach every element of the model.** -/
theorem unflat_surjective (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) :
    Function.Surjective (M.unflat : (Fin M.dim → ZMod R.p) → M.Amb) := by
  have hinj : Function.Injective (M.unflat : (Fin M.dim → ZMod R.p) → M.Amb) := fun u v h =>
    W6Cl.unflat_injective M (fun j => (hfield j).1) (fun j => (hfield j).2) rfl h
  have hfin : ∀ j, Finite (M.S j).L := fun j =>
    Finite.of_equiv _ (FqLA.coord (hfield j).1).toEquiv.symm
  have hcardL : ∀ j, Nat.card (M.S j).L = R.p ^ (M.S j).field.deg := fun j => by
    rw [W5Cl.natCard_K (hfield j).1, (hfield j).2]
  have hcardS : ∀ j, Nat.card (M.S j).Amb = R.p ^ (M.S j).size := by
    intro j
    have := hfin j
    simp only [SumPres.Amb, SumPres.Mat, Nat.card_prod, Matrix, Nat.card_fun, Nat.card_fin, hcardL,
      SumPres.size]
    rw [← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  have : ∀ j, Finite (M.S j).Amb := fun j => by
    have := hfin j
    exact inferInstanceAs (Finite (Matrix _ _ _ × Matrix _ _ _))
  have hcard : Nat.card M.Amb = Nat.card (Fin M.dim → ZMod R.p) := by
    rw [Nat.card_pi, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    simp only [hcardS]
    rw [Finset.prod_pow_eq_pow_sum, ModelPres.dim]
    congr 1
    exact Fin.sum_univ_fun_getElem M.summands SumPres.size
  exact (Function.Injective.bijective_of_nat_card_le hinj hcard.le).2

/-- **The representative**: if `v` agrees modulo `locDenA` with an element of the span of `relA`,
`repOf` lists an element `c` with `v - c ∈ locDenA`. -/
theorem repOf_mem (hfield : ∀ j, (M.S j).field.Valid ∧ (M.S j).field.p = R.p) (hp2 : R.p = 2)
    (hk : ∀ j, (M.S j).kind ≤ 5) (hab : ∀ j, 2 ≤ (M.S j).kind → (M.S j).a = (M.S j).b)
    (v' : FVec) {w : Fin M.dim → ZMod R.p}
    (hw : w ∈ spanVecs (decFp R.p) M.dim (relA R.p M.summands M.rel))
    (hdiff : M.unflat w - M.unflat (V[M.dim] v') ∈ W8ClTwo.locDenA M) :
    ∃ c ∈ repOf R.p M.summands (relA R.p M.summands M.rel) v',
      M.unflat (V[M.dim] v') - M.unflat (V[M.dim] c) ∈ W8ClTwo.locDenA M := by
  have hP : ∀ j, (M.S j).field.p = R.p := fun j => (hfield j).2
  have hmd : mdimS M.summands = M.dim := mdimS_eq M
  set rA := relA R.p M.summands M.rel with hrA
  set Φ := phiA M.summands
  -- the rows of `locDenA` on a vector
  have hrow : ∀ u : Fin M.dim → ZMod R.p, M.unflat u ∈ W8ClTwo.locDenA M ↔
      ∀ row ∈ Φ, dotL (R := R) M.dim row u = 0 := by
    intro u
    rw [show M.unflat u = M.unflat (V[M.dim] (vecL u)) by rw [decVec_vecL],
      ← phiA_iff M hfield hp2 hk hab (vecL u)]
    simp only [hmd, dotL_vecL]
    exact Iff.rfl
  have hsub : ∀ u u' : Fin M.dim → ZMod R.p, M.unflat u - M.unflat u' = M.unflat (u - u') := by
    intro u u'
    have := W6Cl.unflat_add' M hP (u - u') u'
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  -- coefficients of `w`
  have hw' : w ∈ Submodule.span (ZMod R.p) (Set.range fun t : Fin rA.length => V[M.dim] rA[t]) := by
    have e : {u | ∃ r ∈ rA, (V[M.dim] r) = u} = Set.range fun t : Fin rA.length => V[M.dim] rA[t] := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hr
        exact ⟨⟨t, ht⟩, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨rA[t], List.getElem_mem _, rfl⟩
    rw [← e]; exact hw
  obtain ⟨β, hβ⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod R.p) |>.1 hw'
  -- the system on the coefficients
  have hsys : ∀ γ : Fin rA.length → ZMod R.p,
      (decMat (decFp R.p) Φ.length rA.length (sysA R.p M.summands rA)) *ᵥ γ =
        (V[Φ.length] (rhsA R.p M.summands v')) ↔
      ∀ row ∈ Φ, ∑ t, γ t * dotL (R := R) M.dim row (V[M.dim] rA[t]) =
        dotL (R := R) M.dim row (V[M.dim] v') := by
    intro γ
    have hE : ∀ (i : ℕ) (hi : i < Φ.length) (t : Fin rA.length),
        decMat (decFp R.p) Φ.length rA.length (sysA R.p M.summands rA) ⟨i, hi⟩ t =
          dotL (R := R) M.dim Φ[i] (V[M.dim] rA[t]) := by
      intro i hi t
      have h1 : (sysA R.p M.summands rA).getD i [] =
          rA.map fun r => [dotP R.p (mdimS M.summands) Φ[i] r] := by
        simp only [sysA]
        rw [List.getD_eq_getElem _ _ (by simpa [Φ] using hi), List.getElem_map]
      simp only [decMat]
      rw [h1, List.getD_eq_getElem _ _ (by simp), List.getElem_map, decFp_singleton, dotL_decVec,
        hmd]
      rfl
    have hF : ∀ (i : ℕ) (hi : i < Φ.length),
        (V[Φ.length] (rhsA R.p M.summands v')) ⟨i, hi⟩ = dotL (R := R) M.dim Φ[i] (V[M.dim] v') := by
      intro i hi
      simp only [decVec, rhsA]
      rw [List.getD_eq_getElem _ _ (by simpa [Φ] using hi), List.getElem_map, decFp_singleton,
        dotL_decVec, hmd]
    constructor
    · intro h row hrow
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
      have := congrFun h ⟨i, hi⟩
      simp only [mulVec, dotProduct, hE] at this
      rw [hF] at this
      rw [← this]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    · intro h
      funext ⟨i, hi⟩
      simp only [mulVec, dotProduct, hE]
      rw [hF, ← h Φ[i] (List.getElem_mem hi)]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hβs : (decMat (decFp R.p) Φ.length rA.length (sysA R.p M.summands rA)) *ᵥ β =
      V[Φ.length] (rhsA R.p M.summands v') := by
    rw [hsys]
    intro row hr
    have h1 := (hrow (w - V[M.dim] v')).1 (by rw [← hsub]; exact hdiff) row hr
    rw [dotL_sub, sub_eq_zero, ← hβ, dotL_sum] at h1
    exact h1
  have hsome : (FpLA.solve R.p Φ.length rA.length (sysA R.p M.summands rA)
      (rhsA R.p M.summands v')).isSome := by
    rcases hs : FpLA.solve R.p Φ.length rA.length (sysA R.p M.summands rA)
      (rhsA R.p M.summands v') with _ | α
    · exact absurd ⟨β, hβs⟩ ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
    · rfl
  obtain ⟨α, hα⟩ := Option.isSome_iff_exists.1 hsome
  refine ⟨combo R.p (mdimS M.summands) α rA, ?_, ?_⟩
  · unfold repOf
    rw [hα]
    simp
  · have hαs := (FpLA.solve_some hα).1
    rw [hsys] at hαs
    have hc : (V[M.dim] (combo R.p (mdimS M.summands) α rA)) =
        ∑ t : Fin rA.length, (V[rA.length] α) t • V[M.dim] rA[t] := by
      rw [hmd]; exact combo_dec (p := R.p) M.dim α rA
    rw [hsub, hrow]
    intro row hr
    rw [dotL_sub, hc, dotL_sum, hαs row hr, sub_self]

end

end GroupIso.W10Shifts
