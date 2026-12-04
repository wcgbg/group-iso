import GroupIso.MTC.Leaves.W8.GenInd
import GroupIso.MTC.Leaves.W8.NFAlg

/-!
# Generators of the isometry groups of the normal forms: lists

For `GroupIso.W8MTC.normal_gens` (`lem:semisimple-quotient`). The generators of `GenInd.lean` as lists
of matrices over `K = F_p[X]/(poly)`, for a list `kg` of pairs `(t, t⁻¹)` of generators of `K^×`
(`lem:semisimple-quotient`), the additive generators `θ^l`, `l < deg K`, and `t0` with `t0 + σ(t0) = 1`:

* `swL2`, `dgL2`, `uL2`, `bsL2` (decoded by `decMat_swL2`, ... to `swA`, `dgA`, `uA`, `bsA`);
* `gensL`: the generators at the levels `≥ k0` (`mem_gensL`: decoded, they are exactly the set
  `gsk`); `gsEL`: those of `gsE`; `hypTL`, `hypEL`: the forms.
-/

namespace GroupIso.W8MTC

open GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.FqLA Matrix

/-! ### Definitions -/

/-- `σ(e)`, for `σ` given by its values `sig` on the power basis. -/
def sigE (F : FieldPres) (sig : FVec) (e : FElt) : FElt := lcElt F.p F.deg (rd F e) sig

/-- `hTN` as a boolean. -/
def hTNb (r j i : ℕ) : Bool :=
  (j / 2 == i / 2 && !(j == i)) || (j == i && j + 1 == r && r % 2 == 1)

/-- The swap at level `k`. -/
def swL2 (r k : ℕ) : FMat :=
  (List.range r).map fun i => (List.range r).map fun j =>
    if i / 2 = k ∧ j / 2 = k then (if i = j then [] else [1]) else (if i = j then [1] else [])

/-- The scaling at level `k` by `G` and `σ(Gi)`. -/
def dgL2 (F : FieldPres) (sig : FVec) (r k : ℕ) (G Gi : FElt) : FMat :=
  (List.range r).map fun i => (List.range r).map fun j =>
    if i = j then (if i = 2 * k then G else if i = 2 * k + 1 then sigE F sig Gi else [1]) else []

/-- `u_{c e_j, t}` at level `k` (characteristic two). -/
def uL2 (F : FieldPres) (sig : FVec) (r k j : ℕ) (c t : FElt) : FMat :=
  (List.range r).map fun i => (List.range r).map fun i' =>
    addE (addE (addE (if i = i' then [1] else []) (if i = 2 * k ∧ i' = 2 * k + 1 then t else []))
      (if i = j ∧ i' = 2 * k + 1 then c else []))
      (if i = 2 * k ∧ hTNb r j i' = true then sigE F sig c else [])

/-- The scalar `G σ(Gi)` on the line `e_{r-1}`. -/
def bsL2 (F : FieldPres) (sig : FVec) (r : ℕ) (G Gi : FElt) : FMat :=
  (List.range r).map fun i => (List.range r).map fun j =>
    if i = j then (if i + 1 = r then mulE F G (sigE F sig Gi) else [1]) else []

/-- The value `σ(c) c t0` on the line `e_{r-1}`, and `0` otherwise. -/
def tfL (F : FieldPres) (sig : FVec) (t0 : FElt) (r j : ℕ) (c : FElt) : FElt :=
  if j + 1 = r ∧ r % 2 = 1 then mulE F (mulE F (sigE F sig c) c) t0 else []

/-- The generators at level `k`. -/
def levL (F : FieldPres) (sig : FVec) (kg : List (FElt × FElt)) (t0 : FElt) (ex : Bool)
    (r k : ℕ) : List FMat :=
  [swL2 r k] ++ kg.map (fun p => dgL2 F sig r k p.1 p.2) ++ [uL2 F sig r k (2 * k + 2) [] [1]] ++
    (List.range r).flatMap fun j => (List.range F.deg).flatMap fun l =>
      if 2 * k + 2 ≤ j ∧ ¬(ex = true ∧ j + 1 = r ∧ r % 2 = 1) then
        [uL2 F sig r k j (thetaL l) (tfL F sig t0 r j (thetaL l))] else []

/-- The generators at the levels `≥ k0`, and the scalars on the line `e_{r-1}` for odd `r`. -/
def gensL (F : FieldPres) (sig : FVec) (kg : List (FElt × FElt)) (t0 : FElt) (ex : Bool)
    (r k0 : ℕ) : List FMat :=
  ((List.range (r / 2)).flatMap fun k => if k0 ≤ k then levL F sig kg t0 ex r k else []) ++
    (if r % 2 = 1 then kg.map (fun p => bsL2 F sig r p.1 p.2) else [])

/-- The generators of the orthogonal group of `hypE r`. -/
def gsEL (F : FieldPres) (sig : FVec) (kg : List (FElt × FElt)) (t0 : FElt) (r : ℕ) :
    List FMat :=
  ((List.range F.deg).map fun l => uL2 F sig r 0 2 [] (thetaL l)) ++
    ((List.range r).flatMap fun j => (List.range F.deg).flatMap fun l =>
      if 2 ≤ j then [uL2 F sig r 0 j (thetaL l) []] else []) ++
    gensL F sig kg t0 true r 1

/-- `hypT r`. -/
def hypTL (r : ℕ) : FMat :=
  (List.range r).map fun i => (List.range r).map fun j => if hTNb r i j = true then [1] else []

/-- `hypE r`. -/
def hypEL (r : ℕ) : FMat :=
  (List.range r).map fun i => (List.range r).map fun j =>
    if hTNb r i j = true ∨ (i = 1 ∧ j = 1) then [1] else []

/-! ### Decoding -/

theorem hTNb_iff (r j i : ℕ) : hTNb r j i = true ↔ hTN r j i := by
  simp only [hTNb, hTN, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq]
  tauto

section Decode

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

theorem dec_sigE (hF : F.Valid) (σ : F.K →+* F.K) (sig : FVec)
    (hsig : ∀ l < F.deg, F.dec (sig.getD l []) = σ (θ ^ l)) (hsl : ∀ e ∈ sig, e.length ≤ F.deg)
    (e : FElt) : F.dec (sigE F sig e) = σ (F.dec e) := by
  have h := congrFun (congrFun (decMat_conjTL hF 1 σ sig hsig hsl [[e]]) 0) 0
  simpa [conjTL, decMat, entry, conjT_apply, sigE] using h

theorem decMat_swL2 (r k : ℕ) : decMat F.dec r r (swL2 r k) = swA r k := by
  ext i j
  simp only [decMat, swL2, getD_getD_map_range _ _ _ _ i.isLt j.isLt, swA, of_apply,
    Fin.ext_iff]
  split_ifs <;> simp [dec_one, dec_nil]

variable (hF : F.Valid) {σ : F.K →+* F.K} {sig : FVec}
  (hsig : ∀ l < F.deg, F.dec (sig.getD l []) = σ (AdjoinRoot.root F.toPoly ^ l))
  (hsl : ∀ e ∈ sig, e.length ≤ F.deg)
include hF hsig hsl

theorem decMat_dgL2 (r k : ℕ) (G Gi : FElt) :
    decMat F.dec r r (dgL2 F sig r k G Gi) = dgA σ r k (F.dec G) (F.dec Gi) := by
  ext i j
  simp only [decMat, dgL2, getD_getD_map_range _ _ _ _ i.isLt j.isLt, dgA, of_apply,
    Fin.ext_iff]
  split_ifs <;> simp [dec_one, dec_sigE hF σ sig hsig hsl]

theorem decMat_uL2 (h2 : (2 : F.K) = 0) (r k j : ℕ) (c t : FElt) :
    decMat F.dec r r (uL2 F sig r k j c t) = uA σ r k j (F.dec c) (F.dec t) := by
  have hneg : ∀ a : F.K, -a = a := fun a => by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  ext i i'
  simp only [decMat, uL2, getD_getD_map_range _ _ _ _ i.isLt i'.isLt, uA, of_apply,
    Fin.ext_iff, dec_addE, hTNb_iff, hneg]
  congr 1
  · congr 1
    · congr 1
      · split_ifs <;> simp [dec_one]
      · split_ifs <;> simp
    · split_ifs <;> simp
  · split_ifs <;> simp [dec_sigE hF σ sig hsig hsl]

theorem decMat_bsL2 (r : ℕ) (G Gi : FElt) :
    decMat F.dec r r (bsL2 F sig r G Gi) = bsA σ r (F.dec G) (F.dec Gi) := by
  ext i j
  simp only [decMat, bsL2, getD_getD_map_range _ _ _ _ i.isLt j.isLt, bsA, of_apply,
    Fin.ext_iff]
  split_ifs <;> simp [dec_one, dec_mulE hF, dec_sigE hF σ sig hsig hsl]

theorem dec_tfL (t0 : FElt) (r j : ℕ) (c : FElt) :
    F.dec (tfL F sig t0 r j c) = tf σ (F.dec t0) r j (F.dec c) := by
  unfold tfL tf
  split_ifs <;> simp [dec_mulE hF, dec_sigE hF σ sig hsig hsl]

omit hF hsig hsl in
theorem decMat_hypTL (r : ℕ) : decMat F.dec r r (hypTL r) = hypT r := by
  ext i j
  simp only [decMat, hypTL, getD_getD_map_range _ _ _ _ i.isLt j.isLt, hypT, of_apply, hTNb_iff]
  split_ifs <;> simp [dec_one]

omit hF hsig hsl in
theorem decMat_hypEL (r : ℕ) : decMat F.dec r r (hypEL r) = hypE r := by
  ext i j
  simp only [decMat, hypEL, getD_getD_map_range _ _ _ _ i.isLt j.isLt, hypE, of_apply, hTNb_iff]
  split_ifs <;> simp [dec_one]

end Decode

/-! ### The decoded lists are the generating sets -/

section Sets

variable {F : FieldPres} [Fact F.p.Prime] [Fact (Irreducible F.toPoly)]

/-- The units listed by `kg`: `a` with `(a, a⁻¹)` in `kg`, decoded. -/
def kgSet (F : FieldPres) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (kg : List (FElt × FElt)) :
    Set F.Kˣ :=
  {a | ∃ p ∈ kg, F.dec p.1 = (a : F.K) ∧ F.dec p.2 = (a : F.K)⁻¹}

/-- The additive generators `θ^l`, `l < deg K`. -/
def thetaSet (F : FieldPres) : Set F.K := {c | ∃ l < F.deg, c = AdjoinRoot.root F.toPoly ^ l}

variable (hF : F.Valid) {σ : F.K →+* F.K} {sig : FVec}
  (hsig : ∀ l < F.deg, F.dec (sig.getD l []) = σ (AdjoinRoot.root F.toPoly ^ l))
  (hsl : ∀ e ∈ sig, e.length ≤ F.deg) (h2 : (2 : F.K) = 0)
  {kg : List (FElt × FElt)} (hkg : ∀ p ∈ kg, F.dec p.1 * F.dec p.2 = 1)
include hF hsig hsl h2 hkg

omit hF hsig hsl h2 in
theorem kg_unit {p : FElt × FElt} (hp : p ∈ kg) :
    ∃ a ∈ kgSet F kg, F.dec p.1 = (a : F.K) ∧ F.dec p.2 = (a : F.K)⁻¹ := by
  have h := hkg p hp
  refine ⟨Units.mk (F.dec p.1) (F.dec p.2) h (by rw [mul_comm]; exact h), ⟨p, hp, rfl, ?_⟩, rfl, ?_⟩ <;>
    exact (eq_inv_of_mul_eq_one_right h)

theorem gensL_sub (t0 : FElt) (ex : Bool) (r k0 : ℕ) :
    ∀ A ∈ gensL F sig kg t0 ex r k0,
      decMat F.dec r r A ∈ gsk σ (kgSet F kg) (thetaSet F) (F.dec t0) ex r k0 := by
  intro A hA
  simp only [gensL, levL, List.mem_append, List.mem_flatMap, List.mem_range] at hA
  rcases hA with ⟨k, hk, hA⟩ | hA
  · split_ifs at hA with hk0
    swap
    · simp at hA
    have hk2 : 2 * k + 2 ≤ r := by omega
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_flatMap,
      List.mem_range] at hA
    rcases hA with (((rfl | ⟨p, hp, rfl⟩) | rfl) | ⟨j, hj, l, hl, hA⟩)
    · exact Or.inl ⟨k, hk0, hk2, Or.inl (decMat_swL2 r k)⟩
    · obtain ⟨a, ha, h1, h2'⟩ := kg_unit hkg hp
      refine Or.inl ⟨k, hk0, hk2, Or.inr (Or.inl ⟨a, ha, ?_⟩)⟩
      rw [decMat_dgL2 hF hsig hsl, h1, h2']
    · refine Or.inl ⟨k, hk0, hk2, Or.inr (Or.inr (Or.inl ?_))⟩
      rw [decMat_uL2 hF hsig hsl h2, dec_nil, dec_one]
    · split_ifs at hA with hc
      · rw [List.mem_singleton] at hA
        subst hA
        refine Or.inl ⟨k, hk0, hk2, Or.inr (Or.inr (Or.inr
          ⟨j, _, hc.1, hj, ⟨l, hl, rfl⟩, hc.2, ?_⟩))⟩
        rw [decMat_uL2 hF hsig hsl h2, dec_tfL hF hsig hsl, dec_thetaL]
      · simp at hA
  · split_ifs at hA with hr
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA
      obtain ⟨a, ha, h1, h2'⟩ := kg_unit hkg hp
      refine Or.inr ⟨hr, a, ha, ?_⟩
      rw [decMat_bsL2 hF hsig hsl, h1, h2']
    · simp at hA

omit hkg in
theorem gensL_sup (t0 : FElt) (ex : Bool) (r k0 : ℕ) :
    ∀ M ∈ gsk σ (kgSet F kg) (thetaSet F) (F.dec t0) ex r k0,
      ∃ A ∈ gensL F sig kg t0 ex r k0, decMat F.dec r r A = M := by
  rintro M (⟨k, hk0, hk2, hM⟩ | ⟨hr, a, ⟨p, hp, h1, h2'⟩, rfl⟩)
  · have hlev : ∀ A ∈ levL F sig kg t0 ex r k, A ∈ gensL F sig kg t0 ex r k0 := by
      intro A hA
      simp only [gensL, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl ⟨k, by omega, by rw [ite_eq_left hk0]; exact hA⟩
    rcases hM with rfl | ⟨a, ⟨p, hp, h1, h2'⟩, rfl⟩ | rfl | ⟨j, c, hj, hjr, ⟨l, hl, rfl⟩, hex, rfl⟩
    · exact ⟨swL2 r k, hlev _ (by simp [levL]), decMat_swL2 r k⟩
    · have hmem : dgL2 F sig r k p.1 p.2 ∈ levL F sig kg t0 ex r k := by
        simp only [levL, List.mem_append, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨p, hp, rfl⟩))
      refine ⟨_, hlev _ hmem, ?_⟩
      rw [decMat_dgL2 hF hsig hsl, h1, h2']
    · refine ⟨uL2 F sig r k (2 * k + 2) [] [1], hlev _ (by simp [levL]), ?_⟩
      rw [decMat_uL2 hF hsig hsl h2, dec_nil, dec_one]
    · refine ⟨uL2 F sig r k j (thetaL l) (tfL F sig t0 r j (thetaL l)), hlev _ ?_, ?_⟩
      · simp only [levL, List.mem_append, List.mem_flatMap, List.mem_range]
        refine Or.inr ⟨j, hjr, l, hl, ?_⟩
        rw [ite_eq_left ⟨hj, hex⟩]
        exact List.mem_singleton_self _
      · rw [decMat_uL2 hF hsig hsl h2, dec_tfL hF hsig hsl, dec_thetaL]
  · refine ⟨bsL2 F sig r p.1 p.2, ?_, ?_⟩
    · simp only [gensL, List.mem_append, ite_eq_left hr, List.mem_map]
      exact Or.inr ⟨p, hp, rfl⟩
    · rw [decMat_bsL2 hF hsig hsl, h1, h2']

theorem gsEL_sub (t0 : FElt) (r : ℕ) :
    ∀ A ∈ gsEL F sig kg t0 r, decMat F.dec r r A ∈ gsE σ (kgSet F kg) (thetaSet F) (F.dec t0) r := by
  intro A hA
  simp only [gsEL, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hA
  rcases hA with (⟨l, hl, rfl⟩ | ⟨j, hj, l, hl, hA⟩) | hA
  · refine Or.inl (Or.inl ⟨_, ⟨l, hl, rfl⟩, ?_⟩)
    rw [decMat_uL2 hF hsig hsl h2, dec_nil, dec_thetaL]
  · split_ifs at hA with hc
    · rw [List.mem_singleton] at hA
      subst hA
      refine Or.inl (Or.inr ⟨j, _, hc, hj, ⟨l, hl, rfl⟩, ?_⟩)
      rw [decMat_uL2 hF hsig hsl h2, dec_nil, dec_thetaL]
    · simp at hA
  · exact Or.inr (gensL_sub hF hsig hsl h2 hkg t0 true r 1 A hA)

omit hkg in
theorem gsEL_sup (t0 : FElt) (r : ℕ) :
    ∀ M ∈ gsE σ (kgSet F kg) (thetaSet F) (F.dec t0) r,
      ∃ A ∈ gsEL F sig kg t0 r, decMat F.dec r r A = M := by
  rintro M ((⟨c, ⟨l, hl, rfl⟩, rfl⟩ | ⟨j, c, hj, hjr, ⟨l, hl, rfl⟩, rfl⟩) | hM)
  · refine ⟨uL2 F sig r 0 2 [] (thetaL l), ?_, ?_⟩
    · simp only [gsEL, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl ⟨l, hl, rfl⟩)
    · rw [decMat_uL2 hF hsig hsl h2, dec_nil, dec_thetaL]
  · refine ⟨uL2 F sig r 0 j (thetaL l) [], ?_, ?_⟩
    · simp only [gsEL, List.mem_append, List.mem_flatMap, List.mem_range]
      refine Or.inl (Or.inr ⟨j, hjr, l, hl, ?_⟩)
      rw [ite_eq_left hj]
      exact List.mem_singleton_self _
    · rw [decMat_uL2 hF hsig hsl h2, dec_nil, dec_thetaL]
  · obtain ⟨A, hA, e⟩ := gensL_sup hF hsig hsl h2 t0 true r 1 M hM
    exact ⟨A, by simp only [gsEL, List.mem_append]; exact Or.inr hA, e⟩

end Sets

end GroupIso.W8MTC
