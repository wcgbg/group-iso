import GroupIso.ThreeTensor.TTI2.Deep.T.T23Defs
import GroupIso.Cited.Algorithmic.Ron90
import GroupIso.ThreeTensor.Alg3.ComboP
import GroupIso.ThreeTensor.Alg2.EnvAlg
import GroupIso.Algo.FqLinAlg.Spec

/-!
# Step T2: the field quotients of an algebra from its matrix factors

The algebraic core of the test of Step T2 of Algorithm `tensor:algorithm` (`tensor:T2`),
as in the proof of `tensor:field-quotient-alternative`: "Compute the
matrix factors of `B/rad B` by Lemma `struct:algebra`. For each field factor solve the linear
equations `Ia = 0` for its kernel `I`."

* `exists_factor_of_ringHom`: for a surjective ring map `π : R → ∏_j Mat(a_j, K_j)` whose kernel
  consists of nilpotent elements, every ring map `φ : R → L` to a field factors through one
  factor `j` with `a_j = 1`: `π x j = 0` implies `φ x = 0`.
* `factorHom`: conversely, a factor with `a_j = 1` is a ring map `x ↦ π x j`.
* `exists_field_quot_iff`: for a unital matrix algebra `B` over `F_p` spanned by the basis of an
  `AlgInst` and an output of `struct:algebra` (`AlgInst.QuotSpec`), `B` has a field quotient
  whose kernel annihilates at least `c` prime-field dimensions if and only if some factor with
  `a_j = 1` does (`annC`, stated with the listed images of the basis).

Not a numbered environment.
-/

namespace GroupIso.W15T23

open Matrix Module

/-! ### Ring maps from a product of matrix rings to a field -/

section Ring

variable {R : Type*} [Ring R] {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ι → ℕ}
  {Kf : ι → Type*} [∀ j, CommRing (Kf j)]

/-- **A ring map to a field factors through one factor of size one** (`tensor:field-quotient-alternative`: the
field quotients of `B` are the field factors of `B/rad B`). -/
theorem exists_factor_of_ringHom
    (π : R →+* ((j : ι) → Matrix (Fin (a j)) (Fin (a j)) (Kf j))) (hs : Function.Surjective π)
    (hnil : ∀ x, π x = 0 → IsNilpotent x) {L : Type*} [Field L] (φ : R →+* L) :
    ∃ j, a j = 1 ∧ ∀ x, π x j = 0 → φ x = 0 := by
  have hker : RingHom.ker π ≤ RingHom.ker φ := fun x hx =>
    RingHom.mem_ker.2 (((hnil x (RingHom.mem_ker.1 hx)).map φ).eq_zero)
  set ψ := π.liftOfSurjective hs ⟨φ, hker⟩ with hψdef
  have hψ : ∀ x, ψ (π x) = φ x := fun x => RingHom.liftOfSurjective_comp_apply π hs ⟨φ, hker⟩ x
  let e : ι → ((j : ι) → Matrix (Fin (a j)) (Fin (a j)) (Kf j)) := fun j => Pi.single j 1
  have hsum : ∑ j, e j = 1 := Finset.univ_sum_single (fun j => (1 : Matrix (Fin (a j)) _ _))
  have hidem : ∀ j, ψ (e j) * ψ (e j) = ψ (e j) := fun j => by
    rw [← map_mul, ← Pi.single_mul, mul_one]
  obtain ⟨j, hj⟩ : ∃ j, ψ (e j) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : ψ (∑ j, e j) = 0 := by rw [map_sum]; exact Finset.sum_eq_zero fun j _ => hc j
    rw [hsum, map_one] at h1
    exact one_ne_zero h1
  have hj1 : ψ (e j) = 1 := by
    have := hidem j
    exact mul_left_cancel₀ hj (by rw [this, mul_one])
  -- the map `M ↦ ψ (single j M)`
  let χ : Matrix (Fin (a j)) (Fin (a j)) (Kf j) → L := fun M => ψ (Pi.single j M)
  have hχmul : ∀ M N, χ (M * N) = χ M * χ N := fun M N => by
    show ψ _ = ψ _ * ψ _; rw [Pi.single_mul, map_mul]
  have hχ1 : χ 1 = 1 := hj1
  have hχ0 : χ 0 = 0 := by show ψ _ = 0; rw [Pi.single_zero, map_zero]
  have hχadd : ∀ M N, χ (M + N) = χ M + χ N := fun M N => by
    show ψ _ = ψ _ + ψ _; rw [Pi.single_add, map_add]
  refine ⟨j, ?_, fun x hx => ?_⟩
  · by_contra ha
    rcases Nat.lt_or_ge (a j) 2 with hlt | hge
    · have h0 : a j = 0 := by omega
      have : (1 : Matrix (Fin (a j)) (Fin (a j)) (Kf j)) = 0 := by
        ext k; exact absurd k.2 (by omega)
      rw [this, hχ0] at hχ1
      exact zero_ne_one hχ1
    · let i0 : Fin (a j) := ⟨0, by omega⟩
      let i1 : Fin (a j) := ⟨1, by omega⟩
      let E : Fin (a j) → Fin (a j) → Matrix (Fin (a j)) (Fin (a j)) (Kf j) :=
        fun i k => Matrix.single i k 1
      have hE : ∀ i k l, E i k * E k l = E i l := fun i k l => by
        simp only [E, single_mul_single_same, mul_one]
      have h00 : χ (E i0 i0) = χ (E i1 i1) := by
        rw [← hE i0 i1 i0, ← hE i1 i0 i1, hχmul, hχmul, mul_comm]
      have h01 : i0 ≠ i1 := fun h => by simp [i0, i1, Fin.ext_iff] at h
      have hprod : χ (E i0 i0) * χ (E i1 i1) = 0 := by
        rw [← hχmul]
        rw [show E i0 i0 * E i1 i1 = 0 from single_mul_single_of_ne (c := (1 : Kf j)) i0 i0 i1 h01 1, hχ0]
      rw [← h00, mul_self_eq_zero] at hprod
      have hall : ∀ i, χ (E i i) = 0 := fun i => by
        rw [← hE i i0 i, hχmul, mul_comm, ← hχmul, hE, hprod]
      have hone : (1 : Matrix (Fin (a j)) (Fin (a j)) (Kf j)) = ∑ i, E i i := by
        ext k l
        simp only [E, Matrix.one_apply, Matrix.sum_apply, Matrix.single_apply]
        by_cases hkl : k = l
        · subst hkl; simp
        · rw [ite_eq_right hkl]
          refine (Finset.sum_eq_zero fun i _ => ?_).symm
          refine ite_eq_right ?_
          rintro ⟨rfl, rfl⟩
          exact hkl rfl
      have hχsum : ∀ s : Finset (Fin (a j)), χ (∑ i ∈ s, E i i) = ∑ i ∈ s, χ (E i i) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [hχ0]
        | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, hχadd, ih]
      rw [hone, hχsum, Finset.sum_eq_zero fun i _ => hall i] at hχ1
      exact zero_ne_one hχ1
  · have hz : π x * e j = 0 := by
      funext k
      simp only [Pi.mul_apply, Pi.zero_apply, e]
      by_cases hk : k = j
      · subst hk; rw [hx, zero_mul]
      · rw [Pi.single_eq_of_ne hk, mul_zero]
    have := congrArg ψ hz
    rw [map_mul, hj1, mul_one, map_zero, hψ] at this
    exact this

/-- The entry `(0, 0)` of a factor of size one. -/
def i0 {n : ℕ} (h : n = 1) : Fin n := ⟨0, by omega⟩

theorem eq_i0 {n : ℕ} (h : n = 1) (k : Fin n) : k = i0 h := Fin.ext (by have := k.2; simp [i0]; omega)

omit [Fintype ι] [DecidableEq ι] in
/-- **A factor of size one is a ring map**: `x ↦ π x j`. -/
def factorHom (π : R →+* ((j : ι) → Matrix (Fin (a j)) (Fin (a j)) (Kf j))) (j : ι)
    (h : a j = 1) : R →+* Kf j where
  toFun x := π x j (i0 h) (i0 h)
  map_one' := by simp
  map_mul' x y := by
    rw [map_mul, Pi.mul_apply, Matrix.mul_apply, Finset.sum_eq_single (i0 h)]
    · intro k _ hk; exact absurd (eq_i0 h k) hk
    · intro hk; exact absurd (Finset.mem_univ _) hk
  map_zero' := by simp
  map_add' x y := by simp

omit [Fintype ι] [DecidableEq ι] in
theorem factorHom_eq_zero (π : R →+* ((j : ι) → Matrix (Fin (a j)) (Fin (a j)) (Kf j))) (j : ι)
    (h : a j = 1) (x : R) : factorHom π j h x = 0 ↔ π x j = 0 := by
  constructor
  · intro hx
    ext k l
    rw [eq_i0 h k, eq_i0 h l]
    exact hx
  · intro hx
    show π x j _ _ = 0
    rw [hx]; rfl

end Ring

/-! ### The field quotients of a listed algebra -/

section Alg

variable {I : AlgInst} [Fact I.p.Prime]

theorem E_eq_span_range :
    I.E = Submodule.span (ZMod I.p) (Set.range fun i : Fin I.basis.length => I.dec (I.basis.getD i [])) := by
  unfold AlgInst.E
  congr 1
  ext x
  constructor
  · rintro ⟨A, hA, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hA
    exact ⟨⟨k, hk⟩, by simp only [List.getD_eq_getElem _ _ hk]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, by rw [List.getD_eq_getElem _ _ i.2]; exact List.getElem_mem _, rfl⟩

theorem mem_E_iff (x : Matrix (Fin I.m) (Fin I.m) (ZMod I.p)) :
    x ∈ I.E ↔ ∃ c : Fin I.basis.length → ZMod I.p, ∑ i, c i • I.dec (I.basis.getD i []) = x := by
  rw [E_eq_span_range, Submodule.mem_span_range_iff_exists_fun]

/-- An `F_p`-multiple is a natural multiple. -/
theorem zmod_smul_eq_nsmul {p : ℕ} [NeZero p] {M : Type*} [AddCommGroup M] [Module (ZMod p) M]
    (c : ZMod p) (x : M) : c • x = c.val • x := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

variable (I) in
/-- The listed image `π(b_i)` in a factor `K_j` of size one. -/
noncomputable def epsC (out : AlgInst.QuotOut) (i : ℕ) (j : Fin out.t) (h : out.a j = 1) :
    (out.field I.p j).K :=
  out.image I.p i j (i0 h) (i0 h)

variable (I) in
/-- **The annihilator of the kernel of the factor `j` of size one**, in terms of the listed
basis `b_i` and the listed images `ε_i = π(b_i)`: the vectors `u` killed by every combination
`Σ c_i b_i` with `Σ c_i ε_i = 0` (the coefficients act on `K_j` as natural multiples). -/
def annC (out : AlgInst.QuotOut) (j : Fin out.t) (h : out.a j = 1) :
    Submodule (ZMod I.p) (Fin I.m → ZMod I.p) where
  carrier := {u | ∀ c : Fin I.basis.length → ZMod I.p, ∑ i, (c i).val • epsC I out i j h = 0 →
    (∑ i, c i • I.dec (I.basis.getD i [])) *ᵥ u = 0}
  add_mem' := fun ha hb c hc => by rw [mulVec_add, ha c hc, hb c hc, add_zero]
  zero_mem' := fun c _ => mulVec_zero _
  smul_mem' := fun r u hu c hc => by rw [mulVec_smul, hu c hc, smul_zero]

variable {B : Subalgebra (ZMod I.p) (Matrix (Fin I.m) (Fin I.m) (ZMod I.p))}
  (hB : Subalgebra.toSubmodule B = I.E) {out : AlgInst.QuotOut}

include hB in
theorem mem_B_iff (x : Matrix (Fin I.m) (Fin I.m) (ZMod I.p)) : x ∈ B ↔ x ∈ I.E := by
  rw [← hB, Subalgebra.mem_toSubmodule]

/-- The quotient map on `B` as a ring map. -/
def bHom (π : Matrix (Fin I.m) (Fin I.m) (ZMod I.p) →+ out.Target I.p) (h1 : π 1 = 1)
    (hmul : ∀ x ∈ I.E, ∀ y ∈ I.E, π (x * y) = π x * π y) : B →+* out.Target I.p where
  toFun x := π x.1
  map_one' := h1
  map_mul' x y := hmul x.1 ((mem_B_iff hB _).1 x.2) y.1 ((mem_B_iff hB _).1 y.2)
  map_zero' := map_zero π
  map_add' x y := map_add π x.1 y.1

include hB in
/-- **`B` has a field quotient with a large annihilator iff a factor of size one does**
(`tensor:field-quotient-alternative`). -/
theorem exists_field_quot_iff (hQ : I.QuotSpec out) (c : ℕ) :
    (∃ (L : Type) (_ : Field L) (φ : B →+* L), c ≤ finrank (ZMod I.p) (W14T23.annKer B φ)) ↔
      ∃ j : Fin out.t, ∃ h : out.a j = 1, c ≤ finrank (ZMod I.p) (annC I out j h) := by
  obtain ⟨-, -, hval, -, -, π, hπb, hπ1, hπmul, hπsurj, hπker⟩ := hQ
  let πB := bHom hB π hπ1 hπmul
  have hs : Function.Surjective πB := fun z => by
    obtain ⟨x, hx, rfl⟩ := hπsurj z
    exact ⟨⟨x, (mem_B_iff hB x).2 hx⟩, rfl⟩
  have hnil : ∀ x, πB x = 0 → IsNilpotent x := fun x hx => by
    have hxE := (mem_B_iff hB _).1 x.2
    obtain ⟨-, hn⟩ := (hπker _ hxE).1 hx
    obtain ⟨k, hk⟩ := hn 1 ((mem_B_iff hB _).1 B.one_mem)
    refine ⟨k, Subtype.ext ?_⟩
    rw [mul_one] at hk
    simp [hk]
  -- the annihilator of a factor of size one
  have hann : ∀ (j : Fin out.t) (h : out.a j = 1),
      W14T23.annKer B (factorHom πB j h) = annC I out j h := by
    intro j h
    have hval : ∀ cf : Fin I.basis.length → ZMod I.p,
        π (∑ i, cf i • I.dec (I.basis.getD i [])) j (i0 h) (i0 h) =
          ∑ i, (cf i).val • epsC I out i j h := by
      intro cf
      rw [map_sum, Finset.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [zmod_smul_eq_nsmul, map_nsmul, hπb i i.2]
      rfl
    ext u
    constructor
    · intro hu cf hcf
      have hx : ∑ i, cf i • I.dec (I.basis.getD i []) ∈ B :=
        (mem_B_iff hB _).2 ((mem_E_iff _).2 ⟨cf, rfl⟩)
      exact hu ⟨_, hx⟩ (by show π _ j _ _ = 0; rw [hval]; exact hcf)
    · intro hu x hx
      obtain ⟨cf, hcf⟩ := (mem_E_iff _).1 ((mem_B_iff hB _).1 x.2)
      have := hu cf (by rw [← hval, hcf]; exact hx)
      rw [hcf] at this
      exact this
  constructor
  · rintro ⟨L, _, φ, hφ⟩
    obtain ⟨j, h, hker⟩ := exists_factor_of_ringHom πB hs hnil φ
    refine ⟨j, h, le_trans hφ (Submodule.finrank_mono ?_)⟩
    rw [← hann j h]
    intro u hu x hx
    exact hu x (hker x ((factorHom_eq_zero πB j h x).1 hx))
  · rintro ⟨j, h, hc⟩
    have : Fact (Irreducible (out.field I.p j).toPoly) := ⟨(hval j).irreducible⟩
    have : Fact (out.field I.p j).p.Prime := ⟨(hval j).prime⟩
    let _ : Field (out.field I.p j).K := AdjoinRoot.instField (f := (out.field I.p j).toPoly)
    let φ' : B →+* (out.field I.p j).K :=
      { toFun := factorHom πB j h
        map_one' := (factorHom πB j h).map_one
        map_mul' := (factorHom πB j h).map_mul
        map_zero' := (factorHom πB j h).map_zero
        map_add' := (factorHom πB j h).map_add }
    have e : W14T23.annKer B φ' = W14T23.annKer B (factorHom πB j h) := rfl
    refine ⟨(out.field I.p j).K, inferInstance, φ', ?_⟩
    rw [e, hann j h]
    exact hc

end Alg

/-! ### The annihilator by linear equations -/

open GroupIso.GroupIsoSec.CohomAlg2 (getD_map_range decFp_singleton)
open GroupIso.ThreeTensor.W3Cubic (comboP decVec_comboP)
open GroupIso.ThreeTensor.Alg2 (flatM unflatM matOfVec matOfVecL decMat_unflatM matOfVec_flatM)

/-- The listed coefficients of `π(b_i)` in the factor `j` (entry `(0, 0)`). -/
def entL (out : AlgInst.QuotOut) (i j : ℕ) : FElt :=
  (((out.2.2.getD i []).getD j []).getD 0 []).getD 0 []

/-- The degree `[K_j : F_p]` of the factor `j`. -/
def degL (out : AlgInst.QuotOut) (j : ℕ) : ℕ := (out.2.1.getD j []).length - 1

/-- The coefficient matrix of `c ↦ Σ c_i π(b_i)` in the factor `j`: column `i` holds the
coefficients of `π(b_i)` in the power basis of `K_j`. -/
def coefM (out : AlgInst.QuotOut) (len j : ℕ) : FMat :=
  (List.range (degL out j)).map fun k => (List.range len).map fun i => [(entL out i j).getD k 0]

/-- The rows of the matrices `Σ c_i b_i` for the listed vectors `c` (the kernel of `π_j`). -/
def stackL (p n : ℕ) (Bs : List FMat) (ks : List FVec) : FMat :=
  ks.flatMap fun c => unflatM p n (comboP p (n * n) (Bs.map (flatM p n)) c)

/-- The listed kernel of `π_j` on `B`, as coefficient vectors. -/
noncomputable def kerL (p : ℕ) (Bs : List FMat) (out : AlgInst.QuotOut) (j : ℕ) : List FVec :=
  FpLA.kernel p (degL out j) Bs.length (coefM out Bs.length j)

/-- **The dimension of the annihilator of the kernel of the factor `j`**: `n` minus the rank of
the stacked matrices `Σ c_i b_i` over a basis of the kernel. -/
noncomputable def annDim (p n : ℕ) (Bs : List FMat) (out : AlgInst.QuotOut) (j : ℕ) : ℕ :=
  n - FpLA.rank p (stackL p n Bs (kerL p Bs out j)).length n (stackL p n Bs (kerL p Bs out j))

theorem getD_mem' {α : Type*} {l : List α} {i : ℕ} (h : i < l.length) {d : α} : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

section Lin

variable {p : ℕ} [Fact p.Prime]

theorem mulVec_eq_zero_iff_rows {R n : ℕ} (S : FMat) (hS : S.length = R) (u : Fin n → ZMod p) :
    decMat (decFp p) R n S *ᵥ u = 0 ↔
      ∀ r ∈ S, ∑ k : Fin n, decFp p (r.getD k []) * u k = 0 := by
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    have := congrFun h ⟨i, by omega⟩
    simp only [mulVec, dotProduct, decMat, Pi.zero_apply] at this
    rw [List.getD_eq_getElem _ _ hi] at this
    exact this
  · intro h
    funext i
    simp only [mulVec, dotProduct, decMat, Pi.zero_apply]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h _ (List.getElem_mem _)

omit [Fact p.Prime] in
theorem length_unflatM (n : ℕ) (v : FVec) : (unflatM p n v).length = n := by
  simp [unflatM]

theorem mem_ker_stackL_iff (n : ℕ) (Bs : List FMat) (ks : List FVec) (u : Fin n → ZMod p) :
    decMat (decFp p) (stackL p n Bs ks).length n (stackL p n Bs ks) *ᵥ u = 0 ↔
      ∀ c ∈ ks, decMat (decFp p) n n (unflatM p n (comboP p (n * n) (Bs.map (flatM p n)) c)) *ᵥ u
        = 0 := by
  rw [mulVec_eq_zero_iff_rows _ rfl]
  simp only [stackL, List.mem_flatMap]
  constructor
  · intro h c hc
    exact (mulVec_eq_zero_iff_rows _ (length_unflatM n _) u).2 fun r hr => h r ⟨c, hc, hr⟩
  · rintro h r ⟨c, hc, hr⟩
    exact (mulVec_eq_zero_iff_rows _ (length_unflatM n _) u).1 (h c hc) r hr

theorem decMat_combo (n : ℕ) (Bs : List FMat) (c : FVec) :
    decMat (decFp p) n n (unflatM p n (comboP p (n * n) (Bs.map (flatM p n)) c)) =
      ∑ i : Fin Bs.length, decVec (decFp p) Bs.length c i • decMat (decFp p) n n (Bs.getD i []) := by
  rw [decMat_unflatM, decVec_comboP]
  have e : ∀ i : Fin (Bs.map (flatM p n)).length,
      matOfVec (decVec (decFp p) (n * n) ((Bs.map (flatM p n)).getD i [])) =
        decMat (decFp p) n n (Bs.getD i []) := by
    intro i
    have hi : (i : ℕ) < Bs.length := by simpa using i.2
    rw [List.getD_eq_getElem _ _ i.2, List.getElem_map, matOfVec_flatM,
      List.getD_eq_getElem _ _ hi]
  have h1 : ∀ (s : Finset (Fin (Bs.map (flatM p n)).length))
      (f : Fin (Bs.map (flatM p n)).length → Fin (n * n) → ZMod p),
      matOfVec (∑ i ∈ s, f i) = ∑ i ∈ s, matOfVec (f i) := fun s f =>
    map_sum (matOfVecL (p := p) (D := n)) f s
  have h2 : ∀ (a : ZMod p) (v : Fin (n * n) → ZMod p), matOfVec (a • v) = a • matOfVec v :=
    fun a v => map_smul (matOfVecL (p := p) (D := n)) a v
  rw [h1]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Fin.sum_congr' (fun i => decFp p (c.getD i []) • decMat (decFp p) n n (Bs.getD i [])) (by simp))
  rw [h2, e]
  rfl

end Lin

section AnnDim

variable {I : AlgInst} [Fact I.p.Prime] {out : AlgInst.QuotOut}

omit [Fact I.p.Prime] in
theorem epsC_eq (i : ℕ) (j : Fin out.t) (h : out.a j = 1) :
    epsC I out i j h = (out.field I.p j).dec (entL out i j) := rfl

/-- **The annihilator of a factor of size one has the computed dimension** (`tensor:field-quotient-alternative`: "solve the linear equations `Ia = 0` for its kernel `I`"). -/
theorem finrank_annC (hQ : I.QuotSpec out) (j : Fin out.t) (h : out.a j = 1) :
    finrank (ZMod I.p) (annC I out j h) = annDim I.p I.m I.basis out j := by
  obtain ⟨-, -, hval, hlen2, hwf, -⟩ := hQ
  have hF := hval j
  set len := I.basis.length
  -- the coefficients of the listed images
  have hlenE : ∀ i : Fin len, (entL out i j).length ≤ (out.field I.p j).deg := by
    intro i
    have hw := hwf i (by rw [hlen2]; exact i.2) j
    have hrow : ((out.2.2.getD i []).getD j []).getD 0 [] ∈ (out.2.2.getD i []).getD j [] :=
      getD_mem' (by rw [hw.1, h]; omega)
    have hr := hw.2 _ hrow
    have hent : entL out i j ∈ ((out.2.2.getD i []).getD j []).getD 0 [] :=
      getD_mem' (by rw [hr.1, h]; omega)
    exact (hr.2 _ hent).1.le
  have hcond : ∀ c : Fin len → ZMod I.p,
      ∑ i, (c i).val • epsC I out i j h = 0 ↔
        decMat (decFp I.p) (degL out j) len (coefM out len j) *ᵥ c = 0 := by
    intro c
    have hv : (FqLA.coord hF (∑ i, (c i).val • epsC I out i j h) :
        Fin (degL out j) → ZMod I.p) = decMat (decFp I.p) (degL out j) len (coefM out len j) *ᵥ c := by
      funext k
      rw [map_sum, Finset.sum_apply]
      simp only [mulVec, dotProduct, decMat, coefM]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_nsmul, epsC_eq, FqLA.coord_dec_of_length_le hF (hlenE _), Pi.smul_apply,
        getD_map_range _ _ (show (k : ℕ) < degL out j from k.2), getD_map_range _ _ i.2, decFp_singleton,
        nsmul_eq_mul, mul_comm]
      exact congrArg (_ * ·) (ZMod.natCast_zmod_val (c i))
    rw [← (FqLA.coord hF).map_eq_zero_iff]
    change (FqLA.coord hF (∑ i, (c i).val • epsC I out i j h) : Fin (degL out j) → ZMod I.p) = 0 ↔ _
    rw [hv]
    exact Iff.rfl
  -- the annihilator is the kernel of the stacked matrix
  have hker : annC I out j h = LinearMap.ker
      (decMat (decFp I.p) (stackL I.p I.m I.basis (kerL I.p I.basis out j)).length I.m
        (stackL I.p I.m I.basis (kerL I.p I.basis out j))).mulVecLin := by
    ext u
    rw [LinearMap.mem_ker, mulVecLin_apply, mem_ker_stackL_iff]
    let Lu : (Fin len → ZMod I.p) →ₗ[ZMod I.p] (Fin I.m → ZMod I.p) :=
      { toFun := fun c => (∑ i, c i • I.dec (I.basis.getD i [])) *ᵥ u
        map_add' := fun c c' => by
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, add_mulVec]
        map_smul' := fun r c => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_mulVec,
            RingHom.id_apply] }
    have hspan := FpLA.kernel_span (p := I.p) (degL out j) len (coefM out len j)
    change (∀ c, _ → Lu c = 0) ↔ _
    constructor
    · intro hu c hc
      have := hu (decVec (decFp I.p) len c) ((hcond _).2 ?_)
      · rw [decMat_combo]
        exact this
      · have hmem : decVec (decFp I.p) len c ∈ spanVecs (decFp I.p) len (kerL I.p I.basis out j) :=
          Submodule.subset_span ⟨c, hc, rfl⟩
        rw [kerL, hspan, LinearMap.mem_ker, mulVecLin_apply] at hmem
        exact hmem
    · intro hu c hc
      have hmem : c ∈ LinearMap.ker (decMat (decFp I.p) (degL out j) len (coefM out len j)).mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply]; exact (hcond c).1 hc
      rw [← hspan] at hmem
      have hle : spanVecs (decFp I.p) len (FpLA.kernel I.p (degL out j) len (coefM out len j)) ≤
          LinearMap.ker Lu := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨v, hv, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        have := hu v hv
        rw [decMat_combo] at this
        exact this
      exact hle hmem
  rw [hker, annDim]
  have hrn := LinearMap.finrank_range_add_finrank_ker (decMat (decFp I.p)
    (stackL I.p I.m I.basis (kerL I.p I.basis out j)).length I.m
    (stackL I.p I.m I.basis (kerL I.p I.basis out j))).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  rw [FpLA.rank_eq, Matrix.rank]
  omega

end AnnDim

end GroupIso.W15T23
