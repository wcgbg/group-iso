import GroupIso.MTC.Leaves.W7.SQPairUnits

/-!
# The semisimple step on an exchanged pair: the algorithm and its correctness

For `GroupIso.MTC.Leaves.starq_semisimple` (`lem:semisimple-quotient`). For factors `j ≠ j'` exchanged
by `τ`, and an algorithm `ronU` for the unit generators of `struct:algebra`, `pairAlg ronU`
returns

* the solution `w = (h_j at j, 1 elsewhere)` (`wL`; `(h_1, 1)` in `lem:semisimple-quotient`);
* for each generator `A` of the units of `S_1 = Mat(a_j, K_j)` (computed by `ronU` on `algI`,
  read back as `g = gL A` with inverse `giL A`), the unit with `g` at `j`, `φ(g⁻¹)` at `j'` and
  identity components elsewhere (`genL`; `(a, φ(a⁻¹))` in `lem:semisimple-quotient`).

`pairAlg_spec`: the result satisfies `OrbSpec x [j, j']`.

All proved.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves GroupIso.FqLA GroupIso.W8ClOdd

/-! ### Definitions -/

/-- The matrix `M` at `j` and zero components elsewhere. -/
def padL (sizes : List ℕ) (j : ℕ) (M : FMat) : List FMat :=
  (List.range sizes.length).map fun k => if k = j then M else []

/-- The solution `(h_j at j, 1 elsewhere)`. -/
def wL (sizes : List ℕ) (h : List FMat) (j : ℕ) : List FMat :=
  (List.range sizes.length).map fun k => if k = j then h.getD j [] else idF (sizes.getD k 0)

/-- The generator `(G at j, τ(Gi at j) at j', 1 elsewhere)`. -/
def genL (p : ℕ) (sizes : List ℕ) (fields : List (List ℕ)) (gens stars : List (List FMat))
    (j j' : ℕ) (G Gi : FMat) : List FMat :=
  (List.range sizes.length).map fun k =>
    if k = j then G
    else if k = j' then (tauT p sizes fields gens stars (padL sizes j Gi)).getD j' []
    else idF (sizes.getD k 0)

/-- **The semisimple step on an exchanged pair of factors** (`lem:semisimple-quotient`). -/
def pairAlg (ronU : AlgInst → List FMat) (z : StarQInst × ℕ × ℕ) : StarQOut :=
  (some (wL z.1.sizes z.1.h z.2.1),
    (ronU (algI z.1.p (z.1.fields.getD z.2.1 []) (z.1.sizes.getD z.2.1 0))).map fun A =>
      genL z.1.p z.1.sizes z.1.fields z.1.gens z.1.stars z.2.1 z.2.2
        (gL z.1.p (z.1.fields.getD z.2.1 []) (z.1.sizes.getD z.2.1 0) A)
        (giL z.1.p (z.1.fields.getD z.2.1 []) (z.1.sizes.getD z.2.1 0) A))

/-! ### Lists -/

theorem exists_of_forall₂ {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {a : α} (ha : a ∈ l) : ∃ b ∈ l', R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- The coerced list of units in `AlgInst.UnitsSpec` is the list of their values. -/
theorem bind_pure_eq_map {M : Type*} [Monoid M] (us : List Mˣ) :
    (do let a ← us; pure (a : M)) = us.map Units.val := by
  change List.flatMap (fun a : Mˣ => [(a : M)]) us = _
  induction us with
  | nil => rfl
  | cons u us ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl

theorem forall₂_imp_mem {α β : Type*} {R S : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (hRS : ∀ a ∈ l, ∀ b, R a b → S a b) : List.Forall₂ S l l' := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (hRS _ (List.mem_cons_self ..) _ hab)
      (ih fun a ha b h => hRS a (List.mem_cons_of_mem _ ha) b h)

theorem eq_map_of_forall₂ {α β : Type*} {f : α → β} {l : List α} {l' : List β}
    (h : List.Forall₂ (fun a b => f a = b) l l') : l' = l.map f := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, ← hab, ih]

/-! ### Correctness -/

section Spec

variable {x : StarQInst} (hx : SValid x) {j j' : Fin x.Q.t} (hne : j ≠ j')
  {τ : x.Target →+ x.Target} (hτ : x.InvOK τ) (hjj : τ (eP x (· = j)) = eP x (· = j'))

theorem decT_padL (M : FMat) :
    x.decT (padL x.sizes j M) = Pi.single j (decMat (x.Q.field x.p j).dec (x.Q.a j) (x.Q.a j) M) := by
  funext k
  rw [decT_apply, padL, getD_range_map x.sizes.length _ _ k.isLt]
  by_cases hk : k = j
  · subst hk; rw [ite_eq_left rfl, Pi.single_eq_same]
  · rw [ite_eq_right (fun h => hk (Fin.ext h)), Pi.single_eq_of_ne hk]; exact decMat_nil _ _

theorem decT_wL :
    x.decT (wL x.sizes x.h j) = eP x (· = j) * x.decT x.h + (1 - eP x (· = j)) := by
  classical
  funext k
  rw [decT_apply, wL, getD_range_map x.sizes.length _ _ k.isLt, Pi.add_apply, eP_mul_apply,
    Pi.sub_apply, Pi.one_apply, eP_apply]
  by_cases hk : k = j
  · subst hk; simp only [ite_true, sub_self, add_zero]; rfl
  · simp only [hk, ite_false, show ¬((k : ℕ) = j) from fun h => hk (Fin.ext h), sub_zero, zero_add]
    exact decMat_idF _

variable (F : FieldPres) (hF : F.Valid)

/-- The unit read back from a generator `A`, or `1` if `gL A`, `giL A` are not inverse. -/
noncomputable def mkU (A : FMat) : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ :=
  if h : decMat (x.Q.field x.p j).dec (x.Q.a j) (x.Q.a j)
        (gL x.p (x.fields.getD j []) (x.Q.a j) A) *
      decMat (x.Q.field x.p j).dec (x.Q.a j) (x.Q.a j)
        (giL x.p (x.fields.getD j []) (x.Q.a j) A) = 1 ∧
    decMat (x.Q.field x.p j).dec (x.Q.a j) (x.Q.a j)
        (giL x.p (x.fields.getD j []) (x.Q.a j) A) *
      decMat (x.Q.field x.p j).dec (x.Q.a j) (x.Q.a j)
        (gL x.p (x.fields.getD j []) (x.Q.a j) A) = 1 then
    ⟨_, _, h.1, h.2⟩
  else 1

/-- The regular representation as a monoid homomorphism. -/
noncomputable def regRepHom {F : FieldPres} (hF : F.Valid) (a : ℕ) :
    Matrix (Fin a) (Fin a) F.K →* Matrix (Fin (a * F.deg)) (Fin (a * F.deg)) (ZMod F.p) where
  toFun := regRep hF a
  map_one' := regRep_one hF
  map_mul' := regRep_mul hF

/-- **Correctness of the semisimple step on an exchanged pair.** -/
theorem pairAlg_spec_g {ronU : AlgInst → List FMat}
    (hronS : ∀ I : AlgInst, I.Valid → I.UnitsSpec (ronU I)) (x : StarQInst) (j j' : ℕ)
    (hx : SValid x) (hj : j < x.Q.t) (hj' : j' < x.Q.t) (hne : j ≠ j')
    (hjj : ∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j', hj'⟩)) :
    OrbSpec x [j, j'] (pairAlg ronU (x, j, j')) := by
  classical
  intro τ hτ
  set jF : Fin x.Q.t := ⟨j, hj⟩ with hjF
  set j'F : Fin x.Q.t := ⟨j', hj'⟩ with hj'F
  have hneF : jF ≠ j'F := fun h => hne (congrArg Fin.val h)
  have hjjτ := hjj τ hτ
  have hmem : ∀ k : Fin x.Q.t, (k : ℕ) ∈ [j, j'] ↔ k = jF ∨ k = j'F := fun k => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, hjF, hj'F, Fin.ext_iff]
  obtain ⟨τ0, hτ0, hunit, hτ0h⟩ := hx.2.2.2.2.2
  have hH : τ (x.decT x.h) = x.decT x.h := by rw [tau_unique_g hx hτ hτ0]; exact hτ0h
  constructor
  · show IsUnit (x.decT (wL x.sizes x.h jF)) ∧ ∀ k : Fin x.Q.t, (k : ℕ) ∈ [j, j'] →
      (τ (x.decT (wL x.sizes x.h jF)) * x.decT (wL x.sizes x.h jF)) k = x.decT x.h k
    rw [decT_wL]
    exact ⟨pair_isUnit hjjτ hunit, fun k hk => pair_solution hτ hjjτ hneF hH k ((hmem k).1 hk)⟩
  -- the generators
  have hF := field_valid_g hx jF
  set F := x.Q.field x.p jF with hFdef
  set a := x.Q.a jF with hadef
  obtain ⟨us, hus, hcl⟩ := hronS (algI x.p (x.fields.getD j []) a) (algI_valid hF a)
  rw [bind_pure_eq_map, List.forall₂_map_right_iff] at hus
  -- each listed generator is read back as a unit
  have hgood : ∀ A ∈ ronU (algI x.p (x.fields.getD j []) a), ∃ u ∈ us,
      regRep hF a (decMat F.dec a a (gL x.p (x.fields.getD j []) a A)) =
        decMat (decFp F.p) (a * F.deg) (a * F.deg) A ∧
      ((mkU (j := jF) A : Matrix (Fin a) (Fin a) F.K) =
        decMat F.dec a a (gL x.p (x.fields.getD j []) a A)) ∧
      ((↑(mkU (j := jF) A)⁻¹ : Matrix (Fin a) (Fin a) F.K) =
        decMat F.dec a a (giL x.p (x.fields.getD j []) a A)) := by
    intro A hA
    obtain ⟨u, hu, hAu⟩ := exists_of_forall₂ hus hA
    have hAu' : decMat (decFp F.p) (a * F.deg) (a * F.deg) A = u.val := hAu
    obtain ⟨hE1, hE2⟩ := (hcl u).1 (Subgroup.subset_closure hu)
    have hE1' : decMat (decFp F.p) (a * F.deg) (a * F.deg) A ∈ EA a := by rw [hAu']; exact hE1
    have hg : regRep hF a (decMat F.dec a a (gL x.p (x.fields.getD j []) a A)) =
        decMat (decFp F.p) (a * F.deg) (a * F.deg) A := regRep_gL hF a hE1'
    have hgi : decMat (decFp F.p) (a * F.deg) (a * F.deg) A *
        regRep hF a (decMat F.dec a a (giL x.p (x.fields.getD j []) a A)) = 1 :=
      regRep_giL hF a (A := A) hE2 (by rw [hAu']; exact u.mul_inv)
    have h1 : decMat F.dec a a (gL x.p (x.fields.getD j []) a A) *
        decMat F.dec a a (giL x.p (x.fields.getD j []) a A) = 1 :=
      regRep_injective hF (by rw [regRep_mul, hg, hgi, regRep_one])
    have h2 : decMat F.dec a a (giL x.p (x.fields.getD j []) a A) *
        decMat F.dec a a (gL x.p (x.fields.getD j []) a A) = 1 :=
      regRep_injective hF (by rw [regRep_mul, hg, mul_eq_one_comm.1 hgi, regRep_one])
    refine ⟨u, hu, hg, ?_, ?_⟩
    · unfold mkU; rw [dite_eq_left ⟨h1, h2⟩]
    · unfold mkU; rw [dite_eq_left ⟨h1, h2⟩]; rfl
  set gUs := (ronU (algI x.p (x.fields.getD j []) a)).map (mkU (j := jF)) with hgUs
  refine ⟨gUs.map (phiU hτ), ?_, fun v hv => ?_, fun u hu hsupp => ?_⟩
  · -- the listed generators decode to `φ` of the read-back units
    show List.Forall₂ _ ((ronU (algI x.p (x.fields.getD j []) a)).map fun A => genL x.p x.sizes x.fields x.gens x.stars j j'
      (gL x.p (x.fields.getD j []) a A) (giL x.p (x.fields.getD j []) a A)) _
    rw [hgUs, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun A hA => ?_
    obtain ⟨u, -, -, hval, hinv⟩ := hgood A hA
    funext k
    rw [decT_apply, genL, getD_range_map x.sizes.length _ _ k.isLt]
    by_cases hk : k = jF
    · subst hk
      rw [ite_eq_left rfl, Function.comp_apply, phiU_apply_self hτ hjjτ hneF, hval]
    · by_cases hk' : k = j'F
      · subst hk'
        rw [ite_eq_right hne.symm, ite_eq_left rfl, Function.comp_apply, phiU_apply_j' hτ hjjτ hneF, hinv]
        have := congrFun (decT_tauL_g hx hτ (padL x.sizes j (giL x.p (x.fields.getD j []) a A)))
          j'F
        rw [decT_padL (j := jF), decT_apply] at this
        exact this
      · rw [ite_eq_right (fun h => hk (Fin.ext h)), ite_eq_right (fun h => hk' (Fin.ext h)),
          Function.comp_apply, supp_phiU hτ hjjτ _ k (by tauto)]
        exact decMat_idF _
  · obtain ⟨g, -, rfl⟩ := List.mem_map.1 hv
    refine ⟨congrArg Units.val (phiU_unitary hτ hjjτ hneF g), fun k hk => ?_⟩
    exact supp_phiU hτ hjjτ g k (fun h => hk ((hmem k).2 h))
  · -- generation
    have hu' : tauU hτ u * u = 1 := Units.ext hu
    have hsupp' : SuppIn u (fun k => k = jF ∨ k = j'F) := fun k hk =>
      hsupp k (fun h => hk ((hmem k).1 h))
    rw [eq_phiU hτ hjjτ hneF u hu' hsupp']
    let ψ : (Matrix (Fin a) (Fin a) F.K)ˣ →*
        (Matrix (Fin (algI x.p (x.fields.getD j []) a).m) (Fin (algI x.p (x.fields.getD j []) a).m)
          (ZMod (algI x.p (x.fields.getD j []) a).p))ˣ := Units.map (regRepHom hF a)
    have hψinj : Function.Injective ψ := fun g g' h =>
      Units.ext (regRep_injective hF (congrArg Units.val h))
    have hus_eq : us = gUs.map ψ := by
      rw [hgUs, List.map_map]
      refine eq_map_of_forall₂ (forall₂_imp_mem hus fun A hA u' hAu' => ?_)
      obtain ⟨u'', hu'', hg, hval, -⟩ := hgood A hA
      refine Units.ext ?_
      change regRep hF a (mkU (j := jF) A : Matrix _ _ _) = _
      rw [hval]
      exact hg.trans hAu'
    have hc : ψ (compU jF u) ∈ Subgroup.closure {v | v ∈ us} := by
      refine (hcl _).2 ⟨(mem_EA hF a).2 ⟨_, rfl⟩, (mem_EA hF a).2 ⟨↑(compU jF u)⁻¹, rfl⟩⟩
    have hset : {v | v ∈ us} = ψ '' {g | g ∈ gUs} := by
      rw [hus_eq]; ext v; simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
    rw [hset, ← MonoidHom.map_closure] at hc
    obtain ⟨g', hg', hψg'⟩ := Subgroup.mem_map.1 hc
    rw [← hψinj hψg']
    have hset' : {v | v ∈ gUs.map (phiU hτ)} = (phiHom hτ hjjτ hneF) '' {g | g ∈ gUs} := by
      ext v; simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]; rfl
    rw [hset', ← MonoidHom.map_closure]
    exact Subgroup.mem_map_of_mem _ hg'

end Spec

/-- **Correctness of the semisimple step on an exchanged pair** (characteristic two). -/
theorem pairAlg_spec {ronU : AlgInst → List FMat}
    (hronS : ∀ I : AlgInst, I.Valid → I.UnitsSpec (ronU I)) (x : StarQInst) (j j' : ℕ)
    (hx : x.Valid) (hj : j < x.Q.t) (hj' : j' < x.Q.t) (hne : j ≠ j')
    (hjj : ∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j', hj'⟩)) :
    OrbSpec x [j, j'] (pairAlg ronU (x, j, j')) :=
  pairAlg_spec_g hronS x j j' (SValid.of_valid hx) hj hj' hne hjj

end GroupIso.W7MTC
