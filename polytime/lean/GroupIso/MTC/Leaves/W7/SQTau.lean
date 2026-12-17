import GroupIso.MTC.Leaves.StarQDefs
import GroupIso.MTC.Leaves.QuotCoords
import GroupIso.MTC.Leaves.W8ClOdd.SValid

/-!
# The involution in coordinates and its orbits on the factors

For `GroupIso.MTC.Leaves.starq_semisimple` (`lem:semisimple-quotient`): "Since `J` is `*`-stable, we can
compute the induced involution in these coordinates. It permutes the simple factors in orbits of
size one or two."

* `tauT`: the image `τ(z)` of an element of `∏_j Mat(a_j, K_j)`: `z = Σ_l c_l gens[l]` is solved
  over `F_p` in the coordinates of the factors (`liftEqs`), and `τ(z) = Σ_l c_l stars[l]` is
  formed componentwise (`decT_tauL`).
* `eP A`: the central idempotent of the factors in `A`.
* `tau_eP_single`: `τ` maps the identity `e_j` of a factor to the identity `e_{j'}` of a factor:
  the `τ(e_j)` are nonzero, pairwise orthogonal central idempotents, hence sums of `e_k` over
  disjoint nonempty sets of factors, and there are as many as factors.
* `piT`: the factor `j'`, read off the entry `(0, 0)` of the components of `τ(e_j)`
  (`piT_spec`).

All proved.
-/

namespace GroupIso.W7MTC

open GroupIso.MTC.Leaves GroupIso.FqLA GroupIso.W8ClOdd

/-! ### Entrywise reduction -/

/-- Entrywise reduction modulo the defining polynomial. -/
def redM (F : FieldPres) (A : FMat) : FMat := A.map fun r => r.map (red F)

theorem dec_getD_map_red {F : FieldPres} (hF : F.Valid) (l : FVec) (c : ℕ) :
    F.dec ((l.map (red F)).getD c []) = F.dec (l.getD c []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[c]? with
  | none => rfl
  | some e => exact dec_red hF e

theorem decMat_redM {F : FieldPres} (hF : F.Valid) (a b : ℕ) (A : FMat) :
    decMat F.dec a b (redM F A) = decMat F.dec a b A := by
  ext r c
  simp only [decMat, redM]
  rw [getD_map_eq A _ [] [] rfl, dec_getD_map_red hF]

theorem length_le_of_mem_redM {F : FieldPres} {A : FMat} :
    ∀ row ∈ redM F A, ∀ e ∈ row, e.length ≤ F.deg := by
  intro row hrow e he
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hrow
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 he
  exact (length_red e').le

/-! ### The involution in coordinates -/

/-- The coefficients `c_l` with `Σ_l c_l gens[l] = Z`, solved over `F_p`. -/
def coefT (p : ℕ) (sizes : List ℕ) (fields : List (List ℕ)) (gens : List (List FMat))
    (Z : List FMat) : List ℕ :=
  coeffs ((eqSolve p gens.length (liftEqs p sizes fields gens Z)).getD [])

/-- The reduced components `k` of the listed images. -/
def starComp (p : ℕ) (fields : List (List ℕ)) (stars : List (List FMat)) (k : ℕ) : List FMat :=
  stars.map fun s => redM ⟨p, fields.getD k []⟩ (s.getD k [])

/-- `τ(Z) = Σ_l c_l stars[l]`, componentwise. -/
def tauT (p : ℕ) (sizes : List ℕ) (fields : List (List ℕ)) (gens stars : List (List FMat))
    (Z : List FMat) : List FMat :=
  (List.range sizes.length).map fun k =>
    lcMat p ((fields.getD k []).length - 1) (sizes.getD k 0) (sizes.getD k 0)
      (coefT p sizes fields gens Z) (starComp p fields stars k)

/-- `τ` in coordinates, for an instance. -/
abbrev tauL (x : StarQInst) (Z : List FMat) : List FMat :=
  tauT x.p x.sizes x.fields x.gens x.stars Z

section Tau

variable {x : StarQInst}

theorem decT_apply (Z : List FMat) (j : Fin x.Q.t) :
    x.decT Z j = decMat (x.Q.field x.p j).dec (x.Q.a j) (x.Q.a j) (Z.getD j []) := rfl

theorem t_eq : x.Q.t = x.sizes.length := rfl

variable (hx : SValid x) {τ : x.Target →+ x.Target} (hτ : x.InvOK τ)
include hx hτ

/-- **`tauT` computes `τ`.** -/
theorem decT_tauL_g (Z : List FMat) : x.decT (tauL x Z) = τ (x.decT Z) := by
  have := Fact.mk hx.1
  obtain ⟨-, -, -, hfield, hspan, -⟩ := hx
  obtain ⟨c, hc⟩ := hspan (x.decT Z)
  obtain ⟨d, hd⟩ := eqSolve_isSome (fun l => (c l : ZMod x.p))
    ((QO.liftEqs_iff (Q := x.Q) hfield Z c).2 hc)
  obtain ⟨hdeqs, hdwf⟩ := eqSolve_some hd
  have hdsum := (QO.liftEqs_iff (Q := x.Q) hfield Z (fun l => (d.getD l []).headD 0)).1 hdeqs
  change _ = x.decT Z at hdsum
  replace hd : eqSolve x.p x.gens.length (liftEqs x.p x.sizes x.fields x.gens Z) = some d := hd
  have hcoef : coefT x.p x.sizes x.fields x.gens Z = coeffs d := by
    simp only [coefT, hd, Option.getD_some]
  have hcl : (coeffs d).length = x.gens.length := by simp [coeffs, hdwf.1]
  have hsum : x.decT Z = ∑ l : Fin x.gens.length, (coeffs d).getD l 0 • x.decT (x.gens.getD l []) := by
    rw [← hdsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeffs, getD_map_eq d _ [] 0 rfl]
    rfl
  rw [hsum, map_sum]
  simp_rw [map_nsmul]
  funext k
  rw [Finset.sum_apply, decT_apply]
  simp only [tauL, tauT]
  rw [getD_range_map x.sizes.length _ _ k.isLt, hcoef]
  have hF := hfield k
  change decMat (x.Q.field x.p k).dec (x.Q.a k) (x.Q.a k) (lcMat (x.Q.field x.p k).p
    (x.Q.field x.p k).deg (x.Q.a k) (x.Q.a k) (coeffs d) (starComp x.p x.fields x.stars k)) = _
  rw [decMat_lcMat hF _ _ (by
    intro M hM
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hM
    exact length_le_of_mem_redM)]
  refine Fintype.sum_equiv (finCongr hcl) _ _ fun l => ?_
  have hl : ((finCongr hcl l : Fin x.gens.length) : ℕ) = l := rfl
  rw [hl, hτ.1 l (hcl ▸ l.isLt), Pi.smul_apply, Nat.cast_smul_eq_nsmul]
  congr 1
  rw [starComp, getD_map_eq x.stars _ [] [] rfl]
  exact decMat_redM hF _ _ _

omit hx in
include hx in
/-- `τ` is determined by its values on the spanning elements. -/
theorem tau_unique_g {τ' : x.Target →+ x.Target} (hτ' : x.InvOK τ') : τ = τ' := by
  obtain ⟨-, -, -, -, hspan, -⟩ := hx
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨c, rfl⟩ := hspan z
  simp only [map_sum, map_nsmul]
  exact Finset.sum_congr rfl fun l _ => by rw [hτ.1 l l.isLt, hτ'.1 l l.isLt]

end Tau

/-! ### Central idempotents of the factors -/

section Idem

variable (x : StarQInst)

open Classical in
/-- The central idempotent `e_A` of the factors in `A`. -/
noncomputable def eP (A : Fin x.Q.t → Prop) : x.Target := fun k => if A k then 1 else 0

variable {x}

theorem eP_apply (A : Fin x.Q.t → Prop) (k : Fin x.Q.t) [Decidable (A k)] :
    eP x A k = if A k then 1 else 0 := by
  unfold eP; congr

theorem eP_apply_pos {A : Fin x.Q.t → Prop} {k : Fin x.Q.t} (h : A k) : eP x A k = 1 := by
  classical rw [eP_apply, ite_eq_left_iff.2 (fun h' => absurd h h')]

theorem eP_apply_neg {A : Fin x.Q.t → Prop} {k : Fin x.Q.t} (h : ¬A k) : eP x A k = 0 := by
  classical rw [eP_apply, ite_eq_right_iff.2 (fun h' => absurd h' h)]

theorem eP_mul_apply (A : Fin x.Q.t → Prop) (y : x.Target) (k : Fin x.Q.t) [Decidable (A k)] :
    (eP x A * y) k = if A k then y k else 0 := by
  rw [Pi.mul_apply, eP_apply]; split_ifs <;> simp

theorem mul_eP_apply (A : Fin x.Q.t → Prop) (y : x.Target) (k : Fin x.Q.t) [Decidable (A k)] :
    (y * eP x A) k = if A k then y k else 0 := by
  rw [Pi.mul_apply, eP_apply]; split_ifs <;> simp

theorem eP_comm (A : Fin x.Q.t → Prop) (y : x.Target) : eP x A * y = y * eP x A := by
  classical
  funext k
  rw [eP_mul_apply, mul_eP_apply]

theorem eP_mul_eP (A B : Fin x.Q.t → Prop) : eP x A * eP x B = eP x (fun k => A k ∧ B k) := by
  classical
  funext k
  simp only [eP_mul_apply, eP_apply]
  by_cases hA : A k <;> by_cases hB : B k <;> simp [hA, hB]

theorem eP_false : eP x (fun _ => False) = 0 := by
  funext k; exact eP_apply_neg id

theorem eP_congr {A B : Fin x.Q.t → Prop} (h : ∀ k, A k ↔ B k) : eP x A = eP x B := by
  rw [show A = B from funext fun k => propext (h k)]

end Idem

section Orbit

variable {x : StarQInst} (hx : SValid x) {τ : x.Target →+ x.Target} (hτ : x.InvOK τ)

include hτ in
theorem tau_injective : Function.Injective τ := fun a b h => by
  rw [← hτ.2.2.2 a, ← hτ.2.2.2 b, h]

include hτ in
/-- `τ` maps central elements to central elements. -/
theorem tau_central {f : x.Target} (hf : ∀ y, f * y = y * f) (y : x.Target) :
    τ f * y = y * τ f := by
  rw [← hτ.2.2.2 y, ← hτ.2.2.1, ← hτ.2.2.1, hf]

include hτ in
theorem tau_eP_central (A : Fin x.Q.t → Prop) (y : x.Target) :
    τ (eP x A) * y = y * τ (eP x A) :=
  tau_central hτ (eP_comm A) y

include hτ in
theorem tau_eP_idem (A : Fin x.Q.t → Prop) : τ (eP x A) * τ (eP x A) = τ (eP x A) := by
  rw [← hτ.2.2.1, eP_mul_eP]
  exact congrArg τ (eP_congr fun k => and_self_iff)

include hx in
theorem field_valid_g (k : Fin x.Q.t) : (x.Q.field x.p k).Valid := hx.2.2.2.1 k

include hx in
/-- A central idempotent of `∏_j Mat(a_j, K_j)` is `0` or `1` in each component. -/
theorem central_idem_apply_g {f : x.Target} (hc : ∀ y, f * y = y * f) (hi : f * f = f)
    (k : Fin x.Q.t) : f k = 0 ∨ f k = 1 := by
  have hF := field_valid_g hx k
  have : Fact (x.Q.field x.p k).p.Prime := ⟨hF.prime⟩
  have : Fact (Irreducible (x.Q.field x.p k).toPoly) := ⟨hF.irreducible⟩
  have hcomm : Pairwise fun r s => Commute (Matrix.single r s 1) (f k) := by
    intro r s _
    have := congrFun (hc (Pi.single k (Matrix.single r s 1))) k
    simp only [Pi.mul_apply, Pi.single_eq_same] at this
    exact this.symm
  obtain ⟨c, hcf⟩ := Matrix.mem_range_scalar_of_commute_single hcomm
  have hik := congrFun hi k
  simp only [Pi.mul_apply] at hik
  rw [← hcf] at hik ⊢
  rw [← map_mul] at hik
  cases isEmpty_or_nonempty (Fin (x.Q.a k)) with
  | inl _ => exact Or.inl (Subsingleton.elim _ _)
  | inr hne =>
    obtain ⟨r⟩ := hne
    have hcc : c * c = c := by
      have := congrFun (congrFun hik r) r
      simpa using this
    rcases (IsIdempotentElem.iff_eq_zero_or_one.1 hcc) with h | h
    · left; rw [h, map_zero]
    · right; rw [h, map_one]

include hx in
theorem one_ne_zero_apply_g (k : Fin x.Q.t) : (1 : x.Target) k ≠ 0 := by
  have hF := field_valid_g hx k
  have : Fact (x.Q.field x.p k).p.Prime := ⟨hF.prime⟩
  have : Fact (Irreducible (x.Q.field x.p k).toPoly) := ⟨hF.irreducible⟩
  have : Nonempty (Fin (x.Q.a k)) := ⟨⟨0, hx.2.2.1 k⟩⟩
  exact one_ne_zero

include hx hτ in
/-- **`τ` maps the identity of a factor to the identity of a factor.** -/
theorem tau_eP_single_g (j : Fin x.Q.t) : ∃ j' : Fin x.Q.t,
    τ (eP x (· = j)) = eP x (· = j') := by
  classical
  set f : Fin x.Q.t → x.Target := fun i => τ (eP x (· = i)) with hfdef
  have hf01 : ∀ i k, f i k = 0 ∨ f i k = 1 := fun i =>
    central_idem_apply_g hx (tau_eP_central hτ _) (tau_eP_idem hτ _)
  let S : Fin x.Q.t → Finset (Fin x.Q.t) := fun i => Finset.univ.filter fun k => f i k ≠ 0
  have hfS : ∀ i, f i = eP x (· ∈ S i) := fun i => by
    funext k
    rcases hf01 i k with h | h
    · rw [eP_apply_neg]; · exact h
      simp [S, h]
    · rw [eP_apply_pos]; · exact h
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, h]
      exact one_ne_zero_apply_g hx k
  have hdisj : (↑(Finset.univ : Finset (Fin x.Q.t)) : Set (Fin x.Q.t)).PairwiseDisjoint S := by
    intro i _ i' _ hii'
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk hk'
    have h0 : f i * f i' = 0 := by
      simp only [hfdef]
      rw [← hτ.2.2.1, eP_mul_eP, eP_congr (B := fun _ => False) (fun k => by
        constructor
        · rintro ⟨h1, h2⟩; exact hii' (h2.symm.trans h1)
        · exact False.elim), eP_false, map_zero]
    have := congrFun h0 k
    rw [Pi.mul_apply, hfS i, hfS i', eP_apply_pos hk, eP_apply_pos hk', mul_one] at this
    exact one_ne_zero_apply_g hx k this
  have hne : ∀ i, 1 ≤ (S i).card := fun i => by
    rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
    intro hS
    have hfi : f i = 0 := by rw [hfS i, hS]; exact eP_congr (by simp) |>.trans eP_false
    have : eP x (· = i) = 0 := tau_injective hτ (by rw [map_zero]; exact hfi)
    have h1 := congrFun this i
    rw [eP_apply_pos (A := fun k => k = i) rfl] at h1
    exact one_ne_zero_apply_g hx i h1
  have hsum : ∑ i, (S i).card ≤ ∑ _i : Fin x.Q.t, 1 := by
    rw [← Finset.card_biUnion hdisj, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
    exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  have hone : ∀ i, (S i).card = 1 := fun i =>
    le_antisymm (by
      by_contra hlt
      push Not at hlt
      have : ∑ i, 1 < ∑ i, (S i).card :=
        Finset.sum_lt_sum (fun i _ => hne i) ⟨i, Finset.mem_univ _, hlt⟩
      omega) (hne i)
  obtain ⟨j', hj'⟩ := Finset.card_eq_one.1 (hone j)
  refine ⟨j', ?_⟩
  rw [show τ (eP x (· = j)) = f j from rfl, hfS j, hj']
  exact eP_congr fun k => Finset.mem_singleton

end Orbit

/-! ### The orbit partner of a factor -/

/-- The identity `e_j` of the factor `j`, as a list. -/
def eL (sizes : List ℕ) (j : ℕ) : List FMat :=
  (List.range sizes.length).map fun k => if k = j then idF (sizes.getD k 0) else []

/-- Whether the field element `e` is nonzero (its reduced form differs from that of `0`). -/
def nzE (F : FieldPres) (e : FElt) : Bool := !(red F e == red F [])

/-- Whether the entry `(0, 0)` of the component `k` of `Z` is nonzero. -/
def nzT (p : ℕ) (fields : List (List ℕ)) (Z : List FMat) (k : ℕ) : Bool :=
  nzE ⟨p, fields.getD k []⟩ (((Z.getD k []).getD 0 []).getD 0 [])

/-- The first index `k < t` with `P k`, or `d`. -/
def firstT (t d : ℕ) (P : ℕ → Bool) : ℕ :=
  ((List.range t).flatMap fun k => if P k then [k] else []).headD d

/-- The factor `j'` with `τ(e_j) = e_{j'}`. -/
def piT (p : ℕ) (sizes : List ℕ) (fields : List (List ℕ)) (gens stars : List (List FMat))
    (j : ℕ) : ℕ :=
  firstT sizes.length j (nzT p fields (tauT p sizes fields gens stars (eL sizes j)))

theorem firstT_eq {t d j' : ℕ} {P : ℕ → Bool} (hP : ∀ k < t, P k = true ↔ k = j') (hj : j' < t) :
    firstT t d P = j' := by
  induction t with
  | zero => omega
  | succ t ih =>
    unfold firstT
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · have := ih (fun k hk => hP k (by omega)) h
      unfold firstT at this
      have hne : ((List.range t).flatMap fun k => if P k then [k] else []) ≠ [] := by
        rw [Ne, List.flatMap_eq_nil_iff]
        push Not
        exact ⟨j', List.mem_range.2 h, by rw [(hP j' (by omega)).2 rfl]; simp⟩
      obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hne
      rw [hl] at this ⊢
      exact this
    · have hnil : ((List.range t).flatMap fun k => if P k then [k] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro k hk
        have hk := List.mem_range.1 hk
        have : P k = false := by
          cases hPk : P k
          · rfl
          · exact absurd ((hP k (by omega)).1 hPk) (by omega)
        simp [this]
      rw [hnil, List.nil_append, List.flatMap_singleton, (hP t (by omega)).2 h.symm]
      exact h.symm

theorem red_eq_of_dec_eq {F : FieldPres} (hF : F.Valid) {e e' : FElt} (h : F.dec e = F.dec e') :
    red F e = red F e' := by
  have := Fact.mk hF.prime
  have hc := congrArg (coord hF) h
  rw [coord_dec hF, coord_dec hF, funext_iff] at hc
  refine List.ext_getElem (by rw [length_red, length_red]) fun i hi hi' => ?_
  rw [length_red] at hi
  have := hc ⟨i, hi⟩
  simp only [List.getD_eq_getElem _ _ (by rwa [length_red] : i < (red F e).length),
    List.getD_eq_getElem _ _ (by rwa [length_red] : i < (red F e').length)] at this
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_mem_red hF (List.getElem_mem _)),
    Nat.mod_eq_of_lt (lt_of_mem_red hF (List.getElem_mem _))] at this
  exact this

theorem nzE_iff {F : FieldPres} (hF : F.Valid) (e : FElt) : nzE F e = true ↔ F.dec e ≠ 0 := by
  rw [nzE, Bool.not_eq_true', beq_eq_false_iff_ne, Ne, Ne, not_iff_not]
  constructor
  · intro h
    rw [← dec_red hF, h, dec_red hF, dec_nil]
  · intro h
    exact red_eq_of_dec_eq hF (h.trans dec_nil.symm)

section PiT

variable {x : StarQInst}

theorem decMat_nil {F : FieldPres} (a b : ℕ) : decMat F.dec a b ([] : FMat) = 0 := by
  ext r c
  simp [decMat, dec_nil]

theorem decT_eL (j : Fin x.Q.t) : x.decT (eL x.sizes j) = eP x (· = j) := by
  classical
  funext k
  rw [decT_apply, eL, getD_range_map x.sizes.length _ _ k.isLt, eP_apply]
  by_cases h : k = j
  · subst h; simp only [ite_true]; exact decMat_idF _
  · simp only [h, ite_false, show ¬((k : ℕ) = j) from fun h' => h (Fin.ext h')]
    exact decMat_nil _ _

/-- The orbit partner `j'` of `j`, for an instance. -/
abbrev piL (x : StarQInst) (j : ℕ) : ℕ := piT x.p x.sizes x.fields x.gens x.stars j

variable (hx : SValid x) {τ : x.Target →+ x.Target} (hτ : x.InvOK τ)
include hx hτ

/-- **`piT` computes the factor `j'` with `τ(e_j) = e_{j'}`.** -/
theorem tau_eP_piL_g (j : Fin x.Q.t) :
    ∃ hlt : piL x j < x.Q.t, τ (eP x (· = j)) = eP x (· = ⟨piL x j, hlt⟩) := by
  classical
  obtain ⟨j', hj'⟩ := tau_eP_single_g hx hτ j
  have hpi : piL x j = j' := by
    refine firstT_eq (fun k hk => ?_) j'.isLt
    have hF := field_valid_g hx ⟨k, hk⟩
    have : Fact (x.Q.field x.p ⟨k, hk⟩).p.Prime := ⟨hF.prime⟩
    have : Fact (Irreducible (x.Q.field x.p ⟨k, hk⟩).toPoly) := ⟨hF.irreducible⟩
    have h0 : 0 < x.Q.a ⟨k, hk⟩ := hx.2.2.1 ⟨k, hk⟩
    rw [nzT]
    change nzE (x.Q.field x.p ⟨k, hk⟩) _ = true ↔ _
    rw [nzE_iff hF]
    have hent := congrFun (congrFun (congrFun (decT_tauL_g hx hτ (eL x.sizes j)) ⟨k, hk⟩)
      ⟨0, h0⟩) ⟨0, h0⟩
    rw [decT_eL, hj', decT_apply, eP_apply] at hent
    change (x.Q.field x.p ⟨k, hk⟩).dec _ = _ at hent
    rw [hent]
    by_cases hk' : (⟨k, hk⟩ : Fin x.Q.t) = j'
    · rw [ite_eq_left hk', Matrix.one_apply_eq]
      exact ⟨fun _ => congrArg Fin.val hk', fun _ => one_ne_zero⟩
    · rw [ite_eq_right hk', Matrix.zero_apply]
      exact ⟨fun h => absurd rfl h, fun h => absurd (Fin.ext h) hk'⟩
  refine ⟨hpi ▸ j'.isLt, ?_⟩
  rw [hj']
  exact eP_congr fun k => by
    rw [Fin.ext_iff, Fin.ext_iff]
    exact ⟨fun h => h.trans hpi.symm, fun h => h.trans hpi⟩

/-- `π` is an involution. -/
theorem piL_piL_g (j : Fin x.Q.t) : piL x (piL x j) = j := by
  classical
  obtain ⟨h1, e1⟩ := tau_eP_piL_g hx hτ j
  obtain ⟨h2, e2⟩ := tau_eP_piL_g hx hτ ⟨piL x j, h1⟩
  have : eP x (· = j) = eP x (· = (⟨piL x (piL x j), h2⟩ : Fin x.Q.t)) := by
    rw [← e2, ← e1, hτ.2.2.2]
  have h := congrFun this j
  rw [eP_apply_pos (A := fun k => k = j) rfl] at h
  by_contra hne
  rw [eP_apply_neg (A := fun k => k = (⟨piL x (piL x j), h2⟩ : Fin x.Q.t))
    (fun h' => hne (congrArg Fin.val h').symm)] at h
  exact one_ne_zero_apply_g hx j h

end PiT

/-! ### The same statements in characteristic two

The lemmas above are stated under `SValid` (any prime `p`, for the odd-characteristic semisimple
step `GroupIso.W7ClOdd.ssq_odd`); the original statements under `StarQInst.Valid` follow. -/

section Valid

variable {x : StarQInst} (hx : x.Valid) {τ : x.Target →+ x.Target} (hτ : x.InvOK τ)

include hx hτ in
/-- **`tauT` computes `τ`.** -/
theorem decT_tauL (Z : List FMat) : x.decT (tauL x Z) = τ (x.decT Z) :=
  decT_tauL_g (SValid.of_valid hx) hτ Z

include hx hτ in
/-- `τ` is determined by its values on the spanning elements. -/
theorem tau_unique {τ' : x.Target →+ x.Target} (hτ' : x.InvOK τ') : τ = τ' :=
  tau_unique_g (SValid.of_valid hx) hτ hτ'

include hx in
theorem field_valid (k : Fin x.Q.t) : (x.Q.field x.p k).Valid :=
  field_valid_g (SValid.of_valid hx) k

include hx in
/-- A central idempotent of `∏_j Mat(a_j, K_j)` is `0` or `1` in each component. -/
theorem central_idem_apply {f : x.Target} (hc : ∀ y, f * y = y * f) (hi : f * f = f)
    (k : Fin x.Q.t) : f k = 0 ∨ f k = 1 :=
  central_idem_apply_g (SValid.of_valid hx) hc hi k

include hx hτ in
/-- **`τ` maps the identity of a factor to the identity of a factor.** -/
theorem tau_eP_single (j : Fin x.Q.t) : ∃ j' : Fin x.Q.t,
    τ (eP x (· = j)) = eP x (· = j') :=
  tau_eP_single_g (SValid.of_valid hx) hτ j

include hx hτ in
/-- **`piT` computes the factor `j'` with `τ(e_j) = e_{j'}`.** -/
theorem tau_eP_piL (j : Fin x.Q.t) :
    ∃ hlt : piL x j < x.Q.t, τ (eP x (· = j)) = eP x (· = ⟨piL x j, hlt⟩) :=
  tau_eP_piL_g (SValid.of_valid hx) hτ j

include hx hτ in
/-- `π` is an involution. -/
theorem piL_piL (j : Fin x.Q.t) : piL x (piL x j) = j :=
  piL_piL_g (SValid.of_valid hx) hτ j

end Valid

end GroupIso.W7MTC
