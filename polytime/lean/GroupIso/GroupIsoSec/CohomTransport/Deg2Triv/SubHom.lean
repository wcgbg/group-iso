import GroupIso.GroupIsoSec.CohomTransport.HomBasis
import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.PolyTime

/-!
# Homomorphisms of a listed subgroup to `F_p`

`group:degree-two` (the paragraph "Degree two" of the proof of `group:h2-transport`): the maps
`κ_f` and `λ_f` are additive in their argument from `M'` (the preimage of `C = M'/M`), so they are
determined by their values at elements of `M'` dual to a basis of homomorphisms. This file is the
analogue of `CohomTransport/HomBasis.lean` for a subgroup `K` of a table group `G`, listed by its
elements. For the basis `h_1, …, h_s` (`homBasisK`) of the space of maps `G → F_p` that are
additive on `K` and vanish outside `K` (`Hom(K, F_p)`, computed as the kernel of the equations
`homEqsK`):

* `coordFunK q = (h_1(q), …, h_s(q))` maps `K` onto `F_p^s` (`coordFunK_surjOn`), so
  `p^s ≤ |K|` (`pow_rkK_le`).
* The elements `c_m` found by `dualElt` lie in `K` and satisfy `h_i(c_m) = δ_im`
  (`dualEltK_spec`, `sEltK`).
* A map `g` from `G` to an `F_p`-vector space that is additive on `K` satisfies
  `g(c) = Σ_m h_m(c) g(c_m)` for `c ∈ K` (`isAddHomK_expand`).
* An endomorphism `φ` mapping `K` into itself acts on `F_p^s` by the matrix `MVmatK φ` with
  columns `coordFunK (φ c_m)` (`coordFunK_map`), multiplicatively; `repVHomK` is the action of a
  group of automorphisms preserving `K`, and `repV` computes it (`decMat_repVK`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg6

open Turing.MultiTapeTM GroupIso.CayleyTable Matrix GroupIso.GroupIsoSec.CohomAlg

/-! ### Definitions -/

/-- `x` is listed in `K`. -/
def memL (K : List ℕ) (x : ℕ) : Bool := K.any (· == x)

/-- The zero row of length `n`. -/
def zRow (n : ℕ) : FVec := (List.range n).map fun _ => [0]

/-- The unit row `e_x` of length `n`. -/
def uRow (n x : ℕ) : FVec := (List.range n).map fun q => [if x == q then 1 else 0]

/-- Row `k` of the equations of `Hom(K, F_p)`: for `k = a n + b < n^2` with `a, b ∈ K`, the
equation `h(ab) - h(a) - h(b) = 0`; for `k = n^2 + x` with `x ∉ K`, the equation `h(x) = 0`. -/
def homRowK (p : ℕ) (T : CayleyTable) (K : List ℕ) (k : ℕ) : FVec :=
  if k < T.length * T.length then
    (if memL K (k / T.length) && memL K (k % T.length) then homRow p T k else zRow T.length)
  else if memL K (k - T.length * T.length) then zRow T.length
  else uRow T.length (k - T.length * T.length)

/-- The equations of `Hom(K, F_p)`. -/
def homEqsK (p : ℕ) (T : CayleyTable) (K : List ℕ) : FMat :=
  (List.range (T.length * T.length + T.length)).map (homRowK p T K)

/-- A basis `h_1, …, h_s` of `Hom(K, F_p)`, each listed by its values on `G` (zero outside
`K`). -/
def homBasisK (p : ℕ) (T : CayleyTable) (K : List ℕ) : List FVec :=
  FpLA.kernel p (T.length * T.length + T.length) T.length (homEqsK p T K)

/-! ### The equations -/

/-- The value of a row on a vector. -/
def rowVal {p n : ℕ} (r : FVec) (v : Fin n → ZMod p) : ZMod p :=
  ∑ q : Fin n, decFp p (r.getD q []) * v q

theorem mulVec_eq_rowVal {p m n : ℕ} (A : FMat) (v : Fin n → ZMod p) (k : Fin m) :
    (decMat (decFp p) m n A *ᵥ v) k = rowVal (A.getD k []) v := rfl

section Eqs

variable {p : ℕ} [hp : Fact p.Prime] {T : CayleyTable} (hT : IsGroupTable T)

theorem memL_iff {K : List ℕ} {x : ℕ} : memL K x = true ↔ x ∈ K := by
  simp only [memL, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem rowVal_zRow {n : ℕ} (v : Fin n → ZMod p) : rowVal (zRow n) v = 0 := by
  refine Finset.sum_eq_zero fun q _ => ?_
  simp [zRow, decFp, List.getD_eq_getElem?_getD]

theorem rowVal_uRow {n x : ℕ} (hx : x < n) (v : Fin n → ZMod p) :
    rowVal (uRow n x) v = v ⟨x, hx⟩ := by
  simp only [rowVal, uRow, List.getD_eq_getElem?_getD, List.getElem?_map, decFp, beq_iff_eq]
  rw [← sum_ite_val v x hx]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [List.getElem?_range q.2, Option.map_some, Option.getD_some, List.headD_cons]
  split_ifs <;> simp

theorem pos_of_lt_mul {k n : ℕ} (h : k < n * n) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | h'
  · simp at h
  · exact h'

theorem rowVal_homRow (v : Fin T.length → ZMod p) {k : ℕ} (hk : k < T.length * T.length) :
    rowVal (homRow p T k) v =
      v ⟨T.mulD (k / T.length) (k % T.length), mulD_lt hT.rows
          (Nat.div_lt_of_lt_mul hk) (Nat.mod_lt _ (pos_of_lt_mul hk))⟩ -
        v ⟨k / T.length, Nat.div_lt_of_lt_mul hk⟩ -
        v ⟨k % T.length, Nat.mod_lt _ (pos_of_lt_mul hk)⟩ := by
  have hn : 0 < T.length := pos_of_lt_mul hk
  have h := homEqs_mulVec (p := p) hT v ⟨k / T.length, Nat.div_lt_of_lt_mul hk⟩
    ⟨k % T.length, Nat.mod_lt _ hn⟩
  rw [mulVec_eq_rowVal] at h
  have e : k % T.length + T.length * (k / T.length) = k := Nat.mod_add_div k T.length
  simp only [e] at h
  rw [← h]
  congr 1
  simp only [homEqs]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range]

/-- `v` is additive on the subgroup `K`. -/
def IsAddHomK {W : Type*} [Add W] (K : letI := hT.group; Subgroup (TableGroup T))
    (v : TableGroup T → W) : Prop :=
  letI := hT.group; ∀ a ∈ K, ∀ b ∈ K, v (a * b) = v a + v b

variable {K : letI := hT.group; Subgroup (TableGroup T)} {Kl : List ℕ}
  (hKl : ∀ x : TableGroup T, x.1 ∈ Kl ↔ x ∈ K)
include hKl

/-- The kernel of the equations is `Hom(K, F_p)`, extended by zero. -/
theorem mem_ker_homEqsK_iff (v : Fin T.length → ZMod p) :
    v ∈ LinearMap.ker
        (decMat (decFp p) (T.length * T.length + T.length) T.length (homEqsK p T Kl)).mulVecLin ↔
      IsAddHomK hT K v ∧ ∀ x : TableGroup T, x ∉ K → v x = 0 := by
  let _ := hT.group
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hrow : ∀ k (hk : k < T.length * T.length + T.length),
      (decMat (decFp p) (T.length * T.length + T.length) T.length (homEqsK p T Kl) *ᵥ v) ⟨k, hk⟩ =
        rowVal (homRowK p T Kl k) v := by
    intro k hk
    rw [mulVec_eq_rowVal, homEqsK, List.getD_eq_getElem _ _ (by simpa using hk),
      List.getElem_map, List.getElem_range]
  have hn : ∀ a b : ℕ, a < T.length → b < T.length → b + T.length * a < T.length * T.length :=
    fun a b ha hb => by nlinarith
  have hdiv : ∀ a b : ℕ, b < T.length → (b + T.length * a : ℕ) / T.length = a := fun a b hb => by
    have : 0 < T.length := by omega
    rw [Nat.add_mul_div_left _ _ this, Nat.div_eq_of_lt hb, zero_add]
  have hmod : ∀ a b : ℕ, b < T.length → (b + T.length * a : ℕ) % T.length = b := fun a b hb => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  constructor
  · intro h
    refine ⟨fun a ha b hb => ?_, fun x hx => ?_⟩
    · have hab := hn a.1 b.1 a.2 b.2
      have e := hrow (b.1 + T.length * a.1) (by omega)
      rw [h, homRowK, ite_eq_left hab, ite_eq_left (by
        rw [hdiv _ _ b.2, hmod _ _ b.2, Bool.and_eq_true, memL_iff, memL_iff]
        exact ⟨(hKl a).2 ha, (hKl b).2 hb⟩), rowVal_homRow hT v hab] at e
      simp only [hdiv _ _ b.2, hmod _ _ b.2] at e
      have e' : v (a * b) = v ⟨T.mulD a.1 b.1, mulD_lt hT.rows a.2 b.2⟩ := rfl
      rw [e']
      have := e.symm
      simp only [Pi.zero_apply] at this
      change v _ - v a - v b = 0 at this
      linear_combination this
    · have e := hrow (T.length * T.length + x.1) (by have := x.2; omega)
      rw [h, homRowK, ite_eq_right (by omega), Nat.add_sub_cancel_left,
        ite_eq_right (by rw [memL_iff]; exact fun h' => hx ((hKl x).1 h')), rowVal_uRow x.2] at e
      exact e.symm
  · rintro ⟨hadd, hzero⟩
    funext k
    obtain ⟨k, hk⟩ := k
    rw [hrow k hk, homRowK, Pi.zero_apply]
    split_ifs with h1 h2 h3
    · rw [Bool.and_eq_true, memL_iff, memL_iff] at h2
      rw [rowVal_homRow hT v h1]
      have hn0 : 0 < T.length := pos_of_lt_mul h1
      have e := hadd ⟨k / T.length, Nat.div_lt_of_lt_mul h1⟩ ((hKl _).1 h2.1)
        ⟨k % T.length, Nat.mod_lt _ hn0⟩ ((hKl _).1 h2.2)
      change v ⟨T.mulD _ _, _⟩ = _ + _ at e
      rw [e]
      ring
    · exact rowVal_zRow v
    · exact rowVal_zRow v
    · rw [memL_iff] at h3
      have hx : k - T.length * T.length < T.length := by omega
      rw [rowVal_uRow hx]
      exact hzero ⟨_, hx⟩ fun h' => h3 ((hKl _).2 h')

end Eqs

/-! ### The basis -/

section Basis

variable {p : ℕ} [hp : Fact p.Prime] {T : CayleyTable} (hT : IsGroupTable T)
  {K : letI := hT.group; Subgroup (TableGroup T)} {Kl : List ℕ}
  (hKl : ∀ x : TableGroup T, x.1 ∈ Kl ↔ x ∈ K)

/-- The number `s` of basis homomorphisms. -/
abbrev rkK (p : ℕ) (T : CayleyTable) (Kl : List ℕ) : ℕ := (homBasisK p T Kl).length

/-- The basis homomorphism `h_i`, extended by zero. -/
def hvecK (p : ℕ) (T : CayleyTable) (Kl : List ℕ) (i : Fin (rkK p T Kl)) :
    Fin T.length → ZMod p :=
  decVec (decFp p) T.length (homBasisK p T Kl)[i]

theorem span_hvecK : Submodule.span (ZMod p) (Set.range (hvecK p T Kl)) =
    LinearMap.ker
      (decMat (decFp p) (T.length * T.length + T.length) T.length (homEqsK p T Kl)).mulVecLin := by
  rw [← FpLA.kernel_span]
  exact (spanVecs_eq_span_range _ _ _).symm

include hKl in
theorem hvecK_spec (i : Fin (rkK p T Kl)) :
    IsAddHomK hT K (hvecK p T Kl i) ∧ ∀ x : TableGroup T, x ∉ K → hvecK p T Kl i x = 0 := by
  rw [← mem_ker_homEqsK_iff hT hKl, ← span_hvecK]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem hvecK_linearIndependent : LinearIndependent (ZMod p) (hvecK p T Kl) :=
  FpLA.kernel_linearIndependent _ _ _

include hKl in
/-- Every element of `Hom(K, F_p)`, extended by zero, is a combination of the basis. -/
theorem exists_eq_sum_hvecK {v : Fin T.length → ZMod p} (hv : IsAddHomK hT K v)
    (h0 : ∀ x : TableGroup T, x ∉ K → v x = 0) :
    ∃ c : Fin (rkK p T Kl) → ZMod p, ∀ x, ∑ i, c i * hvecK p T Kl i x = v x := by
  have : v ∈ Submodule.span (ZMod p) (Set.range (hvecK p T Kl)) := by
    rw [span_hvecK, mem_ker_homEqsK_iff hT hKl]
    exact ⟨hv, h0⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1 this
  exact ⟨c, fun x => by
    rw [← hc]
    exact (Finset.sum_apply x Finset.univ fun i => c i • hvecK p T Kl i).symm⟩

/-- The coordinates `q ↦ (h_i(q))_i`. -/
def coordFunK (p : ℕ) (T : CayleyTable) (Kl : List ℕ) (q : TableGroup T) :
    Fin (rkK p T Kl) → ZMod p :=
  fun i => hvecK p T Kl i q

include hKl in
theorem coordFunK_isAddHomK : IsAddHomK hT K (coordFunK p T Kl) := by
  intro a ha b hb
  funext i
  exact (hvecK_spec hT hKl i).1 a ha b hb

include hKl in
theorem coordFunK_of_not_mem {x : TableGroup T} (hx : x ∉ K) : coordFunK p T Kl x = 0 := by
  funext i
  exact (hvecK_spec hT hKl i).2 x hx

include hKl in
/-- **The coordinates map `K` onto `F_p^s`.** If the image of `K` (an additive subgroup) were a
proper subspace, a nonzero functional vanishing on it would give a linear relation among the
`h_i`, which vanish outside `K`. -/
theorem coordFunK_surjOn (w : Fin (rkK p T Kl) → ZMod p) :
    ∃ x : TableGroup T, (letI := hT.group; x ∈ K) ∧ coordFunK p T Kl x = w := by
  let _ := hT.group
  -- the image of `K`, as a subspace
  let S : AddSubgroup (Fin (rkK p T Kl) → ZMod p) :=
    { carrier := {w | ∃ x ∈ K, coordFunK p T Kl x = w}
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x * y, K.mul_mem hx hy, coordFunK_isAddHomK hT hKl x hx y hy⟩
      zero_mem' := ⟨1, K.one_mem, by
        have := coordFunK_isAddHomK hT hKl (p := p) 1 K.one_mem 1 K.one_mem
        rw [mul_one] at this
        exact (add_eq_left.1 this.symm)⟩
      neg_mem' := by
        rintro _ ⟨x, hx, rfl⟩
        refine ⟨x⁻¹, K.inv_mem hx, ?_⟩
        have h1 := coordFunK_isAddHomK hT hKl (p := p) x hx x⁻¹ (K.inv_mem hx)
        have h2 := coordFunK_isAddHomK hT hKl (p := p) 1 K.one_mem 1 K.one_mem
        rw [mul_one] at h2
        have h0 : coordFunK p T Kl 1 = 0 := add_eq_left.1 h2.symm
        rw [mul_inv_cancel, h0] at h1
        exact (eq_neg_of_add_eq_zero_right h1.symm) }
  let Sm := AddSubgroup.toZModSubmodule p S
  suffices hS : Sm = ⊤ by
    have : w ∈ Sm := hS ▸ Submodule.mem_top
    exact this
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  apply hf0
  set c : Fin (rkK p T Kl) → ZMod p := fun i => f fun j => if i = j then 1 else 0 with hcdef
  have hfx : ∀ x : TableGroup T, f (coordFunK p T Kl x) = ∑ i, c i * hvecK p T Kl i x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [smul_eq_mul, coordFunK, c]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hc : ∑ i, c i • hvecK p T Kl i = 0 := by
    funext x
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    erw [← hfx x]
    by_cases hx : x ∈ K
    · have : f (coordFunK p T Kl x) ∈ Sm.map f :=
        Submodule.mem_map_of_mem (show coordFunK p T Kl x ∈ Sm from ⟨x, hx, rfl⟩)
      rw [hf] at this
      exact this
    · rw [coordFunK_of_not_mem hT hKl hx, map_zero]
  have h0 := Fintype.linearIndependent_iff.1 (hvecK_linearIndependent (p := p) (T := T) (Kl := Kl))
    _ hc
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by
    have : (f fun j => if i = j then 1 else 0) = 0 := h0 i
    rw [this, smul_zero]

include hKl in
/-- `p^s ≤ |K| ≤ |G|`. -/
theorem pow_rkK_le : p ^ rkK p T Kl ≤ T.length := by
  have hsurj : Function.Surjective (coordFunK p T Kl) := fun w => by
    obtain ⟨x, -, hx⟩ := coordFunK_surjOn hT hKl w
    exact ⟨x, hx⟩
  have := Fintype.card_le_of_surjective _ hsurj
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at this
  exact this.trans (Fintype.card_fin T.length).le

theorem hvalK_cast (i : Fin (rkK p T Kl)) (q : Fin T.length) :
    (hval p (homBasisK p T Kl) i q : ZMod p) = hvecK p T Kl i q := by
  rw [hval, cast_entry, List.getD_eq_getElem _ _ i.2]
  rfl

include hKl in
/-- The search of `dualElt` succeeds: it finds `c_m ∈ K` with `h_i(c_m) = δ_im`. -/
theorem dualEltK_spec (l : Fin (rkK p T Kl)) :
    ∃ h : dualElt p T.length (homBasisK p T Kl) l < T.length,
      coordFunK p T Kl ⟨dualElt p T.length (homBasisK p T Kl) l, h⟩ = Pi.single l 1 := by
  set P : ℕ → Bool := fun q => (List.range (homBasisK p T Kl).length).all fun i =>
    hval p (homBasisK p T Kl) i q == if i = l then 1 else 0 with hP
  have hP_iff : ∀ q (hq : q < T.length),
      P q = true ↔ coordFunK p T Kl ⟨q, hq⟩ = Pi.single l 1 := by
    intro q hq
    simp only [hP, List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro h
      funext i
      have := h i i.2
      simp only [coordFunK, ← hvalK_cast]
      rw [this, Pi.single_apply]
      split_ifs <;> simp_all [Fin.ext_iff]
    · intro h i hi
      have e := congrFun h ⟨i, hi⟩
      simp only [coordFunK, ← hvalK_cast, Pi.single_apply] at e
      have h1 : (if i = (l : ℕ) then 1 else 0 : ℕ) < p := by
        split_ifs
        · exact hp.out.one_lt
        · exact hp.out.pos
      have : ((hval p (homBasisK p T Kl) i q : ℕ) : ZMod p) =
          ((if i = (l : ℕ) then 1 else 0 : ℕ) : ZMod p) := by
        rw [e]; split_ifs <;> simp_all [Fin.ext_iff]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hval_lt _ _ _),
        Nat.mod_eq_of_lt h1] at this
      exact this
  obtain ⟨q0, -, hq0⟩ := coordFunK_surjOn hT hKl (p := p) (Pi.single l 1)
  have hmem : q0.1 ∈ (List.range T.length).filter P :=
    List.mem_filter.2 ⟨List.mem_range.2 q0.2, (hP_iff q0.1 q0.2).2 hq0⟩
  obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  have hd : dualElt p T.length (homBasisK p T Kl) l = x := by
    simp only [dualElt]
    rw [show ((List.range T.length).filter fun q => (List.range (homBasisK p T Kl).length).all
      fun i => hval p (homBasisK p T Kl) i q == if i = l then 1 else 0) = x :: rest from hx]
    rfl
  have hxmem : x ∈ (List.range T.length).filter P := by rw [hx]; exact List.mem_cons_self ..
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hxmem
  have hxn := List.mem_range.1 h1
  subst hd
  exact ⟨hxn, (hP_iff _ hxn).1 h2⟩

/-- The element `c_m` with `h_i(c_m) = δ_im`. -/
def sEltK (l : Fin (rkK p T Kl)) : TableGroup T :=
  ⟨dualElt p T.length (homBasisK p T Kl) l, (dualEltK_spec hT hKl l).1⟩

theorem coordFunK_sEltK (l : Fin (rkK p T Kl)) :
    coordFunK p T Kl (sEltK hT hKl l) = Pi.single l 1 :=
  (dualEltK_spec hT hKl l).2

theorem sEltK_mem (l : Fin (rkK p T Kl)) : (letI := hT.group; sEltK hT hKl l ∈ K) := by
  by_contra h
  have e := congrFun (coordFunK_sEltK hT hKl l) l
  rw [coordFunK_of_not_mem hT hKl h] at e
  simp at e

theorem sEltK_val (l : Fin (rkK p T Kl)) :
    (sEltK hT hKl l).1 = (dualElts p T.length (homBasisK p T Kl)).getD l 0 := by
  simp [sEltK, dualElts, List.getD_eq_getElem?_getD]

/-- A map to an `F_p`-vector space that is additive on `K` and vanishes at `c_1, …, c_s`
vanishes on `K`. -/
theorem isAddHomK_eq_zero {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    {g : TableGroup T → W} (hg : IsAddHomK hT K g)
    (h0 : ∀ l : Fin (rkK p T Kl), g (sEltK hT hKl l) = 0) {x : TableGroup T}
    (hx : letI := hT.group; x ∈ K) : g x = 0 := by
  classical
  let _ := hT.group
  rw [← Module.forall_dual_apply_eq_zero_iff (ZMod p)]
  intro φ
  have hφ : IsAddHomK hT K fun y => if y ∈ K then φ (g y) else 0 := by
    intro a ha b hb
    simp only [ha, hb, K.mul_mem ha hb, ↓reduceIte, hg a ha b hb, map_add]
  obtain ⟨c, hc⟩ := exists_eq_sum_hvecK hT hKl hφ fun y hy => by simp only [hy, ↓reduceIte]
  have hc0 : ∀ l, c l = 0 := by
    intro l
    have := hc (sEltK hT hKl l)
    have e : ∀ i, hvecK p T Kl i (sEltK hT hKl l) =
        (Pi.single l (1 : ZMod p) : Fin (rkK p T Kl) → ZMod p) i :=
      fun i => congrFun (coordFunK_sEltK hT hKl l) i
    simp only [e, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at this
    rw [this]
    simp only [sEltK_mem hT hKl l, ↓reduceIte, h0 l, map_zero]
  have := hc x
  simp only [hc0, zero_mul, Finset.sum_const_zero, hx, ↓reduceIte] at this
  exact this.symm

/-- **Additive maps on `K` through the dual elements.** A map `g` additive on `K` satisfies
`g(c) = Σ_m h_m(c) g(c_m)` for `c ∈ K`. -/
theorem isAddHomK_expand {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    {g : TableGroup T → W} (hg : IsAddHomK hT K g) {x : TableGroup T}
    (hx : letI := hT.group; x ∈ K) :
    g x = ∑ l, coordFunK p T Kl x l • g (sEltK hT hKl l) := by
  have h := isAddHomK_eq_zero (p := p) hT hKl
    (g := fun y => g y - ∑ l, coordFunK p T Kl y l • g (sEltK hT hKl l))
    (fun a ha b hb => by
      simp only
      rw [hg a ha b hb, coordFunK_isAddHomK hT hKl a ha b hb]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel)
    (fun l => by
      simp only [coordFunK_sEltK, Pi.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self]) hx
  exact sub_eq_zero.1 h

/-- The matrix of a map `φ` on `F_p^s`: column `m` is `coordFunK (φ c_m)`. -/
def MVmatK (φ : TableGroup T → TableGroup T) :
    Matrix (Fin (rkK p T Kl)) (Fin (rkK p T Kl)) (ZMod p) :=
  Matrix.of fun i l => coordFunK p T Kl (φ (sEltK hT hKl l)) i

theorem coordFunK_map (φ : (letI := hT.group; TableGroup T →* TableGroup T))
    (hφ : letI := hT.group; ∀ x ∈ K, φ x ∈ K) {x : TableGroup T} (hx : letI := hT.group; x ∈ K) :
    coordFunK p T Kl (φ x) = MVmatK hT hKl φ *ᵥ coordFunK p T Kl x := by
  let _ := hT.group
  have h := isAddHomK_expand (p := p) hT hKl (g := fun y => coordFunK p T Kl (φ y))
    (fun a ha b hb => by
      simp only [map_mul]
      exact coordFunK_isAddHomK hT hKl _ (hφ a ha) _ (hφ b hb)) hx
  rw [h]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, MVmatK, of_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem MVmatK_comp (φ ψ : (letI := hT.group; TableGroup T →* TableGroup T))
    (hφ : letI := hT.group; ∀ x ∈ K, φ x ∈ K) (hψ : letI := hT.group; ∀ x ∈ K, ψ x ∈ K) :
    MVmatK (p := p) hT hKl (fun x => φ (ψ x)) = MVmatK hT hKl φ * MVmatK hT hKl ψ := by
  let _ := hT.group
  ext i l
  rw [Matrix.mul_apply]
  change coordFunK p T Kl (φ (ψ (sEltK hT hKl l))) i = _
  rw [coordFunK_map hT hKl φ hφ (hψ _ (sEltK_mem hT hKl l))]
  rfl

theorem MVmatK_id : MVmatK (p := p) hT hKl id = 1 := by
  ext i l
  simp only [MVmatK, of_apply, id, coordFunK_sEltK, Pi.single_apply]
  rw [Matrix.one_apply]

/-- The action of `H` on `F_p^s`, through automorphisms preserving `K`. -/
noncomputable def repVHomK {H : Type*} [Group H] (β : H →* TableAut hT)
    (hβ : ∀ g, letI := hT.group; ∀ x ∈ K, β g x ∈ K) :
    H →* Matrix (Fin (rkK p T Kl)) (Fin (rkK p T Kl)) (ZMod p) where
  toFun g := MVmatK hT hKl (β g)
  map_one' := by
    rw [map_one]
    exact MVmatK_id hT hKl
  map_mul' g h := by
    let _ := hT.group
    rw [map_mul]
    exact MVmatK_comp hT hKl (β g).toMonoidHom (β h).toMonoidHom (hβ g) (hβ h)

theorem repVHomK_apply {H : Type*} [Group H] (β : H →* TableAut hT)
    (hβ : ∀ g, letI := hT.group; ∀ x ∈ K, β g x ∈ K) (g : H) :
    repVHomK (p := p) hT hKl β hβ g = MVmatK hT hKl (β g) := rfl

theorem coordFunK_repVHomK {H : Type*} [Group H] (β : H →* TableAut hT)
    (hβ : ∀ g, letI := hT.group; ∀ x ∈ K, β g x ∈ K) (g : H) {x : TableGroup T}
    (hx : letI := hT.group; x ∈ K) :
    coordFunK p T Kl (β g x) = repVHomK hT hKl β hβ g *ᵥ coordFunK p T Kl x := by
  let _ := hT.group
  exact coordFunK_map hT hKl (β g).toMonoidHom (hβ g) hx

/-- `repV` computes the matrix of a listed map. -/
theorem decMat_repVK {φ : TableGroup T → TableGroup T} {βl : List ℕ} (hφ : Represents βl φ) :
    decMat (decFp p) (rkK p T Kl) (rkK p T Kl)
      (repV p (homBasisK p T Kl) (dualElts p T.length (homBasisK p T Kl)) βl) =
        MVmatK hT hKl φ := by
  ext i l
  have hl : (dualElts p T.length (homBasisK p T Kl))[(l : ℕ)]?.getD 0 = (sEltK hT hKl l).1 := by
    simp [dualElts, sEltK]
  have hβ : βl.getD (sEltK hT hKl l).1 0 = (φ (sEltK hT hKl l)).1 := hφ.2 _
  simp only [decMat, repV, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.2, List.getElem?_range l.2, Option.map_some, Option.getD_some, decFp,
    List.headD_cons, MVmatK, of_apply, coordFunK]
  rw [hl, ← List.getD_eq_getElem?_getD, hβ]
  exact hvalK_cast i (φ (sEltK hT hKl l))

end Basis

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

theorem homRowK_polyTime : ComputableInPolyTime
    (fun x : ℕ × CayleyTable × List ℕ × ℕ => homRowK x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encTable (encPair (encList encUnary) encUnary))) encFVec := by
  have := homRow_polyTime
  unfold homRowK memL zRow uRow
  polytime

theorem homEqsK_polyTime : ComputableInPolyTime
    (fun x : ℕ × CayleyTable × List ℕ => homEqsK x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encTable (encList encUnary))) encFMat := by
  have := homRowK_polyTime
  unfold homEqsK
  polytime

theorem homBasisK_polyTime : ComputableInPolyTime
    (fun x : ℕ × CayleyTable × List ℕ => homBasisK x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encTable (encList encUnary))) (encList encFVec) := by
  have := homEqsK_polyTime
  have := FpLA.kernel_polyTime
  unfold homBasisK
  polytime

@[fun_prop]
theorem homBasisK_polyTime' {p : γ → ℕ} {Q : γ → CayleyTable} {K : γ → List ℕ}
    (hp : ComputableInPolyTime p enc encUnary) (hQ : ComputableInPolyTime Q enc encTable)
    (hK : ComputableInPolyTime K enc (encList encUnary)) :
    ComputableInPolyTime (fun x => homBasisK (p x) (Q x) (K x)) enc (encList encFVec) :=
  homBasisK_polyTime.comp (g := fun x => (p x, Q x, K x)) (hp.prod (hQ.prod hK))

end PolyTime

end GroupIso.GroupIsoSec.CohomAlg6
