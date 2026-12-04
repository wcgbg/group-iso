import GroupIso.MTC.Leaves.W7.SQPairAlg
import GroupIso.MTC.Leaves.W8.SQFactor
import GroupIso.MTC.Leaves.W8.FormIsom
import GroupIso.MTC.Leaves.W8.ListForm
import GroupIso.MTC.Alg.Arith

/-!
# The semisimple step on a fixed factor: the algorithm

For `GroupIso.W7MTC.starq_fixed` (`lem:semisimple-quotient`). For a factor `j` of `∏_k Mat(a_k, K_k)`
with `τ(e_j) = e_j`, and an algorithm `fB` for the isometry problem of `σ`-Hermitian forms
(`form_isom`), `fixedAlg fB` computes, with `n = a_j`, `K = K_j`, `τ_j = τ` on the factor:

* `sigL`: the values `σ(θ^l)` of the involution `σ` of the center `K`, read off `τ_j(θ^l · 1)`
  (`lem:semisimple-quotient`);
* `tsL`: the matrices `T_u = τ_j(E_{u0})`; `candL n Ts a`: the matrix with rows `u` equal to the
  rows `a` of `T_u`, i.e. `D_a = Σ_u E_{ua} τ_j(E_{u0})`, which satisfies
  `D_a τ_j(Y) = Y^{σt} D_a` (`lem:semisimple-quotient` instead build `P` from `w ∈ im b_11` and set
  `D = P⁻¹`; any nonzero solution `D_a` is invertible, so the two constructions are equivalent);
  `d0L`: the first nonzero `D_a`;
* `symL`: `D = D_a + D_a^{σt}` if this is nonzero, and `D_a` otherwise; then `D` is invertible,
  `τ_j(Y) = D⁻¹ Y^{σt} D` and `D^{σt} = D` (`lem:semisimple-quotient`, with `λ = 1 + ε`);
* `hermL`: the forms `D` and `D h_j` (`lem:semisimple-quotient`), passed to `fB`; the isometry and the
  generators are embedded with identity components outside `j` (`padI`).

`fixedAlg_spec`: `OrbSpec x [j]` holds when `fB` satisfies the specification of `form_isom`.

All proved.
-/

namespace GroupIso.W8MTC

open GroupIso.MTC.Leaves GroupIso.W7MTC GroupIso.FqLA GroupIso.MTC.Alg Matrix

/-! ### Definitions -/

/-- The matrix `θ^l · 1` of size `a`. -/
def scalM (a l : ℕ) : FMat :=
  (List.range a).map fun r => (List.range a).map fun s =>
    if r = s then List.replicate l 0 ++ [1] else []

/-- `τ_j(M)`, in coordinates. -/
def tauJL (x : StarQInst) (j : ℕ) (M : FMat) : FMat := (tauL x (padL x.sizes j M)).getD j []

/-- The field `K_j`. -/
def fldL (x : StarQInst) (j : ℕ) : FieldPres := ⟨x.p, x.fields.getD j []⟩

/-- The values `σ(θ^l)`, `l < deg K_j`: the entries `(0, 0)` of `τ_j(θ^l · 1)`. -/
def sigL (x : StarQInst) (j : ℕ) : FVec :=
  (List.range (fldL x j).deg).map fun l =>
    rd (fldL x j) (entry (tauJL x j (scalM (x.sizes.getD j 0) l)) 0 0)

/-- The matrices `T_u = τ_j(E_{u0})`. -/
def tsL (x : StarQInst) (j : ℕ) : List FMat :=
  (List.range (x.sizes.getD j 0)).map fun u => tauJL x j (unitM (x.sizes.getD j 0) u 0 0)

/-- The candidate `D_a`: its row `u` is the row `a` of `T_u`. -/
def candL (n : ℕ) (Ts : List FMat) (a : ℕ) : FMat :=
  (List.range n).map fun u => (List.range n).map fun v => entry (Ts.getD u []) a v

/-- Whether an `n × n` matrix is zero. -/
def zeroL (F : FieldPres) (n : ℕ) (A : FMat) : Bool :=
  (List.range n).all fun u => (List.range n).all fun v => !nzE F (entry A u v)

/-- The sum of two `n × n` matrices. -/
def addML (n : ℕ) (A B : FMat) : FMat :=
  (List.range n).map fun u => (List.range n).map fun v => addE (entry A u v) (entry B u v)

/-- The first nonzero candidate. -/
def d0L (F : FieldPres) (n : ℕ) (Ts : List FMat) : FMat :=
  (((List.range n).map (candL n Ts)).filter fun A => !zeroL F n A).headD []

/-- `D_a + D_a^{σt}` if it is nonzero, else `D_a`. -/
def symL (F : FieldPres) (n : ℕ) (sig : FVec) (D0 : FMat) : FMat :=
  if zeroL F n (addML n D0 (conjTL F n sig D0)) then D0 else addML n D0 (conjTL F n sig D0)

/-- The matrix `D` of the factor `j`. -/
def dL (x : StarQInst) (j : ℕ) : FMat :=
  symL (fldL x j) (x.sizes.getD j 0) (sigL x j) (d0L (fldL x j) (x.sizes.getD j 0) (tsL x j))

/-- The isometry problem for the forms `D` and `D h_j`. -/
def hermL (x : StarQInst) (j : ℕ) : HermInst :=
  ⟨x.p, x.fields.getD j [], x.sizes.getD j 0, sigL x j, dL x j,
    matMul (fldL x j) (x.sizes.getD j 0) (dL x j) (x.h.getD j [])⟩

/-- The matrix `M` at `j` and identity components elsewhere. -/
def padI (sizes : List ℕ) (j : ℕ) (M : FMat) : List FMat :=
  (List.range sizes.length).map fun k => if k = j then M else idF (sizes.getD k 0)

/-- **The semisimple step on a fixed factor** (`lem:semisimple-quotient`), from an algorithm `fB` for
the isometry problem of `σ`-Hermitian forms. -/
def fixedAlg (fB : HermInst → HermOut) (z : StarQInst × ℕ) : StarQOut :=
  ((fB (hermL z.1 z.2)).1.map (padI z.1.sizes z.2), (fB (hermL z.1 z.2)).2.map (padI z.1.sizes z.2))

/-! ### Decoding of the list operations -/

section Lists

variable {F : FieldPres}

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

theorem decMat_scalM (a l : ℕ) : decMat F.dec a a (scalM a l) = scalar (Fin a) (θ ^ l) := by
  ext r s
  simp only [decMat, scalM, getD_getD_map_range _ _ _ _ r.isLt s.isLt, scalar_apply,
    diagonal_apply, Fin.val_inj]
  split_ifs
  · rw [dec_replicate_append, dec_one_list, mul_one]
  · exact dec_nil

theorem zeroL_iff (hF : F.Valid) (n : ℕ) (A : FMat) :
    zeroL F n A = true ↔ decMat F.dec n n A = 0 := by
  simp only [zeroL, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · intro h
    ext u v
    have := h u u.isLt v v.isLt
    rw [Bool.eq_false_iff, ne_eq, nzE_iff hF, not_not] at this
    exact this
  · intro h u hu v hv
    rw [Bool.eq_false_iff, ne_eq, nzE_iff hF, not_not]
    exact congrFun (congrFun h ⟨u, hu⟩) ⟨v, hv⟩

theorem decMat_addML (n : ℕ) (A B : FMat) :
    decMat F.dec n n (addML n A B) = decMat F.dec n n A + decMat F.dec n n B := by
  ext u v
  simp only [decMat, addML, getD_getD_map_range _ _ _ _ u.isLt v.isLt, dec_addE]
  rfl

end Lists

/-! ### The matrix `D` -/

section Form

variable {x : StarQInst} (hx : x.Valid) {j : Fin x.Q.t} {τ : x.Target →+ x.Target}
  (hτ : x.InvOK τ) (hj : τ (eP x (· = j)) = eP x (· = j))

set_option quotPrecheck false in
local notation "dMj" => decMat (x.Q.field x.p j).dec (x.Q.a j) (x.Q.a j)
set_option quotPrecheck false in
local notation "θj" => AdjoinRoot.root (FieldPres.toPoly (x.Q.field x.p j))

/-- The index `0` of the factor `j`. -/
def iZ (hx : x.Valid) (j : Fin x.Q.t) : Fin (x.Q.a j) := ⟨0, hx.2.2.1 j⟩

include hx hτ in
theorem decMat_tauJL (M : FMat) : dMj (tauJL x j M) = tauJ τ j (dMj M) := by
  change (x.decT (tauL x (padL x.sizes j M))) j = _
  rw [decT_tauL hx hτ, decT_padL]
  rfl

theorem length_sigL : ∀ e ∈ sigL x j, e.length ≤ (x.Q.field x.p j).deg := by
  intro e he
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 he
  exact (length_rd _).le

variable [Fact (x.Q.field x.p j).p.Prime] [Fact (Irreducible (x.Q.field x.p j).toPoly)]

include hx hτ in
/-- **`sigL` lists the values `σ(θ^l)`** (`lem:semisimple-quotient`). -/
theorem sigL_spec : ∀ l < (x.Q.field x.p j).deg,
    (x.Q.field x.p j).dec ((sigL x j).getD l []) = sigma (tauJ_invol hτ hj) (iZ hx j) (θj ^ l) := by
  intro l hl
  have hF := field_valid hx j
  rw [sigL, getD_map_range (fldL x j).deg _ _ hl]
  change (x.Q.field x.p j).dec (rd (x.Q.field x.p j) _) = _
  rw [dec_rd hF]
  change dMj (tauJL x j (scalM (x.Q.a j) l)) (iZ hx j) (iZ hx j) = _
  rw [decMat_tauJL hx hτ, decMat_scalM]
  rfl

include hx hτ in
theorem decMat_candL {a : ℕ} (ha : a < x.Q.a j) :
    dMj (candL (x.Q.a j) (tsL x j) a) = candD (tauJ τ j) (iZ hx j) ⟨a, ha⟩ := by
  ext u v
  rw [candD_apply]
  simp only [decMat, candL, getD_getD_map_range _ _ _ _ u.isLt v.isLt]
  rw [tsL, getD_map_range (x.sizes.getD j 0) _ _ u.isLt]
  change dMj (tauJL x j (unitM (x.Q.a j) u 0 0)) ⟨a, ha⟩ v = _
  rw [decMat_tauJL hx hτ, show unitM (x.Q.a j) u 0 0 = unitM (x.Q.a j) u (iZ hx j) 0 from rfl,
    decMat_unitM, pow_zero]

include hx hτ hj in
/-- **`d0L` is a nonzero candidate.** -/
theorem d0L_spec : ∃ (a : ℕ) (ha : a < x.Q.a j),
    d0L (x.Q.field x.p j) (x.Q.a j) (tsL x j) = candL (x.Q.a j) (tsL x j) a ∧
      candD (tauJ τ j) (iZ hx j) ⟨a, ha⟩ ≠ 0 := by
  have hF := field_valid hx j
  obtain ⟨a0, ha0⟩ := exists_candD_ne (tauJ_invol hτ hj) (iZ hx j)
  have hmem : candL (x.Q.a j) (tsL x j) a0 ∈ ((List.range (x.Q.a j)).map
      (candL (x.Q.a j) (tsL x j))).filter fun A => !zeroL (x.Q.field x.p j) (x.Q.a j) A := by
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨a0, List.mem_range.2 a0.isLt, rfl⟩, ?_⟩
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, zeroL_iff hF, decMat_candL hx hτ a0.isLt]
    exact ha0
  obtain ⟨A, L, hAL⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  have hA : A ∈ ((List.range (x.Q.a j)).map
      (candL (x.Q.a j) (tsL x j))).filter fun A => !zeroL (x.Q.field x.p j) (x.Q.a j) A := by
    rw [hAL]; exact List.mem_cons_self ..
  obtain ⟨hA1, hA2⟩ := List.mem_filter.1 hA
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hA1
  refine ⟨a, List.mem_range.1 ha, by rw [d0L, hAL]; rfl, ?_⟩
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, zeroL_iff hF, decMat_candL hx hτ] at hA2
  exact hA2

include hx in
theorem two_eq_zero_K : (2 : (x.Q.field x.p j).K) = 0 := by
  have h : ((x.Q.field x.p j).p : (x.Q.field x.p j).K) = 0 := natCast_p
  have hp : (x.Q.field x.p j).p = 2 := hx.1
  have h2 := congrArg (fun m : ℕ => (m : (x.Q.field x.p j).K)) hp
  simp only [Nat.cast_ofNat] at h2
  rw [← h2, h]

include hx hτ hj in
/-- **The matrix `D`** (`lem:semisimple-quotient`): an invertible solution of `D τ_j(Y) = Y^{σt} D`
with `D^{σt} = D`. -/
theorem dL_spec :
    IsSol (tauJ τ j) (sigma (tauJ_invol hτ hj) (iZ hx j)) (dMj (dL x j)) ∧
      IsUnit (dMj (dL x j)) ∧
      conjT (sigma (tauJ_invol hτ hj) (iZ hx j)) (dMj (dL x j)) = dMj (dL x j) := by
  have hF := field_valid hx j
  have hφ := tauJ_invol hτ hj
  set σ := sigma hφ (iZ hx j)
  obtain ⟨a, ha, h0, hne⟩ := d0L_spec hx hτ hj
  have hsol0 := candD_sol hφ (iZ hx j) ⟨a, ha⟩
  obtain ⟨hS1, hS2, hS3⟩ := symm_of_sol hφ (iZ hx j) (two_eq_zero_K hx) hsol0 hne
  have hconj := decMat_conjTL hF (x.Q.a j) σ (sigL x j) (sigL_spec hx hτ hj) length_sigL
  have hD0 : dMj (d0L (x.Q.field x.p j) (x.Q.a j) (tsL x j)) = candD (tauJ τ j) (iZ hx j) ⟨a, ha⟩ :=
    by rw [h0, decMat_candL hx hτ ha]
  have hsum : dMj (addML (x.Q.a j) (d0L (x.Q.field x.p j) (x.Q.a j) (tsL x j))
      (conjTL (x.Q.field x.p j) (x.Q.a j) (sigL x j) (d0L (x.Q.field x.p j) (x.Q.a j) (tsL x j)))) =
      candD (tauJ τ j) (iZ hx j) ⟨a, ha⟩ + conjT σ (candD (tauJ τ j) (iZ hx j) ⟨a, ha⟩) := by
    rw [decMat_addML, hconj, hD0]
  have hdL : dL x j = symL (x.Q.field x.p j) (x.Q.a j) (sigL x j)
      (d0L (x.Q.field x.p j) (x.Q.a j) (tsL x j)) := rfl
  rw [hdL, symL]
  by_cases hz : zeroL (x.Q.field x.p j) (x.Q.a j) (addML (x.Q.a j)
      (d0L (x.Q.field x.p j) (x.Q.a j) (tsL x j)) (conjTL (x.Q.field x.p j) (x.Q.a j) (sigL x j)
        (d0L (x.Q.field x.p j) (x.Q.a j) (tsL x j)))) = true
  · rw [ite_eq_left hz, hD0]
    have h0' : candD (tauJ τ j) (iZ hx j) ⟨a, ha⟩ +
        conjT σ (candD (tauJ τ j) (iZ hx j) ⟨a, ha⟩) = 0 := by
      rw [← hsum]; exact (zeroL_iff hF _ _).1 hz
    exact ⟨hsol0, isUnit_of_sol hφ _ hsol0 hne, hS3 h0'⟩
  · rw [ite_eq_right hz, hsum]
    have hne' : candD (tauJ τ j) (iZ hx j) ⟨a, ha⟩ +
        conjT σ (candD (tauJ τ j) (iZ hx j) ⟨a, ha⟩) ≠ 0 := fun h =>
      hz ((zeroL_iff hF _ _).2 (hsum.trans h))
    exact ⟨hS1, isUnit_of_sol hφ _ hS1 hne', hS2⟩

end Form

end GroupIso.W8MTC
