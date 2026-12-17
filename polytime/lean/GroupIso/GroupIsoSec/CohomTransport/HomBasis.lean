import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.Defs
import GroupIso.Algo.FpLinAlg.Spec
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Homomorphisms of a table group to `F_p`

`group:h1-transport` (the paragraph "Degree one" of the proof of `group:h1-transport`): for a
table group `G` and `V_G = G/[G, G]G^p`, the space `Hom(G, F_p) = V_G^*` is computed as the
kernel of the linear equations `h(ab) = h(a) + h(b)` (`homEqs`). For its basis
`h_1, …, h_r` (`homBasis`):

* `coordFun q = (h_1(q), …, h_r(q))` is a surjective homomorphism `G → F_p^r`
  (`coordFun_surjective`), so `p^r ≤ |G|`; its kernel is `[G, G]G^p`, and it identifies `V_G`
  with `F_p^r`.
* The elements `s_l` found by `dualElt` satisfy `h_i(s_l) = δ_il` (`dualElt_spec`).
* Every homomorphism `g` from `G` to an `F_p`-vector space satisfies
  `g(q) = Σ_l h_l(q) g(s_l)` (`isAddHom_expand`); in particular it vanishes if it vanishes at
  `s_1, …, s_r` (`isAddHom_eq_zero`).
* An endomorphism `φ` of `G` acts on `F_p^r` by the matrix `MVmat φ` with columns
  `coordFun (φ s_l)` (`coordFun_map`), multiplicatively (`MVmat_comp`); `repV` computes it.
-/

namespace GroupIso.GroupIsoSec.CohomAlg

open GroupIso.CayleyTable Matrix

variable {p : ℕ} [hp : Fact p.Prime] {T : CayleyTable} (hT : IsGroupTable T)

/-- `v` is a homomorphism from the group of `T` to an additive group. -/
def IsAddHom {W : Type*} [Add W] (v : TableGroup T → W) : Prop :=
  letI := hT.group; ∀ a b, v (a * b) = v a + v b

theorem cast_entry (A : FMat) (i j : ℕ) :
    ((FpLA.entry p A i j : ℕ) : ZMod p) = decFp p ((A.getD i []).getD j []) := by
  simp [FpLA.entry, decFp]

theorem cast_pred : ((p - 1 : ℕ) : ZMod p) = -1 := by
  rw [Nat.cast_sub hp.out.one_le, ZMod.natCast_self]; simp

theorem sum_ite_val {M : Type*} [AddCommMonoid M] {n : ℕ} (v : Fin n → M) (c : ℕ) (hc : c < n) :
    ∑ x : Fin n, (if c = (x : ℕ) then v x else 0) = v ⟨c, hc⟩ := by
  rw [Finset.sum_eq_single ⟨c, hc⟩]
  · simp
  · intro x _ hx
    rw [ite_eq_right fun h => hx (Fin.ext h.symm)]
  · simp

/-- The decoded equations of `Hom(G, F_p)`: row `a n + b` evaluates `h(ab) - h(a) - h(b)`. -/
theorem homEqs_mulVec (v : Fin T.length → ZMod p) (a b : Fin T.length) :
    (decMat (decFp p) (T.length * T.length) T.length (homEqs p T) *ᵥ v)
        ⟨b + T.length * a, (finProdFinEquiv (a, b)).2⟩ =
      v ⟨T.mulD a b, mulD_lt hT.rows a.2 b.2⟩ - v a - v b := by
  have hn : 0 < T.length := Fin.pos a
  have hk : (b + T.length * a : ℕ) < T.length * T.length := (finProdFinEquiv (a, b)).2
  have hdiv : (b + T.length * a : ℕ) / T.length = a := by
    rw [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt b.2, zero_add]
  have hmod : (b + T.length * a : ℕ) % T.length = b := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.2]
  have entry : ∀ q : Fin T.length,
      decMat (decFp p) (T.length * T.length) T.length (homEqs p T) ⟨b + T.length * a, hk⟩ q =
        (if T.mulD a b = q then 1 else 0) - (if (a : ℕ) = q then 1 else 0) -
          (if (b : ℕ) = q then 1 else 0) := by
    intro q
    simp only [decMat, homEqs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hk, Option.map_some, Option.getD_some, homRow,
      List.getElem?_range q.2, decFp, List.headD_cons, hdiv, hmod]
    rw [ZMod.natCast_mod]
    push_cast
    rw [cast_pred]
    split_ifs <;> ring
  simp only [mulVec, dotProduct, entry, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib]
  rw [sum_ite_val v _ (mulD_lt hT.rows a.2 b.2), sum_ite_val v a a.2, sum_ite_val v b b.2]

/-- The kernel of the equations is `Hom(G, F_p)`. -/
theorem mem_ker_homEqs_iff (v : Fin T.length → ZMod p) :
    v ∈ LinearMap.ker (decMat (decFp p) (T.length * T.length) T.length (homEqs p T)).mulVecLin ↔
      IsAddHom hT v := by
  let _ := hT.group
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h a b
    have := homEqs_mulVec hT v a b
    rw [h] at this
    have e : v (a * b) = v ⟨T.mulD a.1 b.1, mulD_lt hT.rows a.2 b.2⟩ := rfl
    rw [e]
    have := this.symm
    simp only [Pi.zero_apply] at this
    linear_combination this
  · intro h
    funext k
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [show finProdFinEquiv (a, b) = ⟨b + T.length * a, (finProdFinEquiv (a, b)).2⟩ from rfl,
      homEqs_mulVec hT]
    have e := h a b
    change v ⟨T.mulD a.1 b.1, _⟩ = v a + v b at e
    rw [e, Pi.zero_apply]
    ring

/-- The number `r` of basis homomorphisms. -/
abbrev rk (p : ℕ) (T : CayleyTable) : ℕ := (homBasis p T).length

/-- The basis homomorphism `h_i : G → F_p`. -/
def hvec (p : ℕ) (T : CayleyTable) (i : Fin (rk p T)) : Fin T.length → ZMod p :=
  decVec (decFp p) T.length (homBasis p T)[i]

theorem spanVecs_eq_span_range {K : Type*} [Semiring K] (dec : FElt → K) (n : ℕ) (L : List FVec) :
    spanVecs dec n L = Submodule.span K (Set.range fun i : Fin L.length => decVec dec n L[i]) := by
  rw [spanVecs]
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.getElem_mem i.2, rfl⟩

theorem span_hvec : Submodule.span (ZMod p) (Set.range (hvec p T)) =
    LinearMap.ker (decMat (decFp p) (T.length * T.length) T.length (homEqs p T)).mulVecLin := by
  rw [← FpLA.kernel_span]
  exact (spanVecs_eq_span_range _ _ _).symm

theorem hvec_isAddHom (i : Fin (rk p T)) : IsAddHom hT (hvec p T i) := by
  rw [← mem_ker_homEqs_iff, ← span_hvec]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem hvec_linearIndependent : LinearIndependent (ZMod p) (hvec p T) :=
  FpLA.kernel_linearIndependent _ _ _

/-- Every homomorphism `G → F_p` is a combination of the basis. -/
theorem exists_eq_sum_hvec {v : Fin T.length → ZMod p} (hv : IsAddHom hT v) :
    ∃ c : Fin (rk p T) → ZMod p, ∑ i, c i • hvec p T i = v := by
  rw [← Submodule.mem_span_range_iff_exists_fun, span_hvec, mem_ker_homEqs_iff]
  exact hv

/-- `exists_eq_sum_hvec`, pointwise. -/
theorem exists_eq_sum_hvec' {v : Fin T.length → ZMod p} (hv : IsAddHom hT v) :
    ∃ c : Fin (rk p T) → ZMod p, ∀ x, ∑ i, c i * hvec p T i x = v x := by
  obtain ⟨c, hc⟩ := exists_eq_sum_hvec hT hv
  exact ⟨c, fun x => by
    rw [← hc]
    exact (Finset.sum_apply x Finset.univ fun i => c i • hvec p T i).symm⟩

/-- The coordinates `q ↦ (h_i(q))_i`. -/
def coordFun (p : ℕ) (T : CayleyTable) (q : TableGroup T) : Fin (rk p T) → ZMod p :=
  fun i => hvec p T i q

theorem coordFun_isAddHom : IsAddHom hT (coordFun p T) := by
  intro a b
  funext i
  exact hvec_isAddHom hT i a b

theorem IsAddHom.map_one {W : Type*} [AddGroup W] {g : TableGroup T → W} (hg : IsAddHom hT g) :
    letI := hT.group; g 1 = 0 := by
  let _ := hT.group
  have := hg 1 1
  rw [mul_one] at this
  exact (add_eq_left.1 this.symm)

/-- The coordinates as an additive homomorphism. -/
noncomputable def coordHom :
    letI := hT.group; Additive (TableGroup T) →+ (Fin (rk p T) → ZMod p) :=
  letI := hT.group
  { toFun := fun x => coordFun p T x.toMul
    map_zero' := (coordFun_isAddHom hT).map_one hT
    map_add' := fun x y => coordFun_isAddHom hT x.toMul y.toMul }

theorem span_range_coordFun : Submodule.span (ZMod p) (Set.range (coordFun p T)) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne)
    inferInstance
  apply hf0
  set c : Fin (rk p T) → ZMod p := fun i => f fun j => if i = j then 1 else 0 with hcdef
  have hc : ∑ i, c i • hvec p T i = 0 := by
    funext q
    have h1 : f (coordFun p T q) = 0 := by
      have : f (coordFun p T q) ∈ (Submodule.span (ZMod p) (Set.range (coordFun p T))).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨q, rfl⟩)
      rw [hf] at this
      exact this
    rw [LinearMap.pi_apply_eq_sum_univ] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, coordFun] at h1 ⊢
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h0 := Fintype.linearIndependent_iff.1 (hvec_linearIndependent (p := p) (T := T)) _ hc
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp only [LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun i _ => by
    have : (f fun j => if i = j then 1 else 0) = 0 := h0 i
    rw [this, smul_zero]

include hT in
theorem coordFun_surjective : Function.Surjective (coordFun p T) := by
  let _ := hT.group
  intro v
  have hle : Submodule.span (ZMod p) (Set.range (coordFun p T)) ≤
      AddSubgroup.toZModSubmodule p (coordHom hT).range := by
    rw [Submodule.span_le]
    rintro _ ⟨q, rfl⟩
    exact ⟨Additive.ofMul q, rfl⟩
  rw [span_range_coordFun] at hle
  obtain ⟨x, hx⟩ := (hle (Submodule.mem_top (x := v)) : v ∈ (coordHom hT).range)
  exact ⟨x.toMul, hx⟩

include hT in
/-- `p^r ≤ |G|`. -/
theorem pow_rk_le : p ^ rk p T ≤ T.length := by
  have := Fintype.card_le_of_surjective _ (coordFun_surjective hT (p := p))
  simp only [Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at this
  exact this.trans (Fintype.card_fin T.length).le

theorem hval_cast (i : Fin (rk p T)) (q : Fin T.length) :
    (hval p (homBasis p T) i q : ZMod p) = hvec p T i q := by
  rw [hval, cast_entry, List.getD_eq_getElem _ _ i.2]
  rfl

theorem hval_lt (hs : List FVec) (i q : ℕ) : hval p hs i q < p := Nat.mod_lt _ hp.out.pos

include hT in
/-- The search of `dualElt` succeeds: it finds `s_l` with `h_i(s_l) = δ_il`. -/
theorem dualElt_spec (l : Fin (rk p T)) :
    ∃ h : dualElt p T.length (homBasis p T) l < T.length,
      coordFun p T ⟨dualElt p T.length (homBasis p T) l, h⟩ = Pi.single l 1 := by
  set P : ℕ → Bool := fun q => (List.range (homBasis p T).length).all fun i =>
    hval p (homBasis p T) i q == if i = l then 1 else 0 with hP
  have hP_iff : ∀ q (hq : q < T.length), P q = true ↔ coordFun p T ⟨q, hq⟩ = Pi.single l 1 := by
    intro q hq
    simp only [hP, List.all_eq_true, List.mem_range, beq_iff_eq]
    constructor
    · intro h
      funext i
      have := h i i.2
      simp only [coordFun, ← hval_cast]
      rw [this, Pi.single_apply]
      split_ifs <;> simp_all [Fin.ext_iff]
    · intro h i hi
      have e := congrFun h ⟨i, hi⟩
      simp only [coordFun, ← hval_cast, Pi.single_apply] at e
      have h1 : (if i = (l : ℕ) then 1 else 0 : ℕ) < p := by
        split_ifs
        · exact hp.out.one_lt
        · exact hp.out.pos
      have : ((hval p (homBasis p T) i q : ℕ) : ZMod p) =
          ((if i = (l : ℕ) then 1 else 0 : ℕ) : ZMod p) := by
        rw [e]; split_ifs <;> simp_all [Fin.ext_iff]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hval_lt _ _ _),
        Nat.mod_eq_of_lt h1] at this
      exact this
  obtain ⟨q0, hq0⟩ := coordFun_surjective hT (p := p) (T := T) (Pi.single l 1)
  have hmem : q0.1 ∈ (List.range T.length).filter P :=
    List.mem_filter.2 ⟨List.mem_range.2 q0.2, (hP_iff q0.1 q0.2).2 hq0⟩
  obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  have hd : dualElt p T.length (homBasis p T) l = x := by
    simp only [dualElt]
    rw [show ((List.range T.length).filter fun q => (List.range (homBasis p T).length).all
      fun i => hval p (homBasis p T) i q == if i = l then 1 else 0) = x :: rest from hx]
    rfl
  have hxmem : x ∈ (List.range T.length).filter P := by rw [hx]; exact List.mem_cons_self ..
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hxmem
  have hxn := List.mem_range.1 h1
  subst hd
  exact ⟨hxn, (hP_iff _ hxn).1 h2⟩

/-- The element `s_l` with `h_i(s_l) = δ_il`. -/
def sElt (l : Fin (rk p T)) : TableGroup T :=
  ⟨dualElt p T.length (homBasis p T) l, (dualElt_spec hT l).1⟩

theorem coordFun_sElt (l : Fin (rk p T)) : coordFun p T (sElt hT l) = Pi.single l 1 :=
  (dualElt_spec hT l).2

/-- A homomorphism to an `F_p`-vector space vanishing at `s_1, …, s_r` vanishes. -/
theorem isAddHom_eq_zero {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    {g : TableGroup T → W} (hg : IsAddHom hT g) (h0 : ∀ l : Fin (rk p T), g (sElt hT l) = 0) :
    g = 0 := by
  funext q
  rw [Pi.zero_apply, ← Module.forall_dual_apply_eq_zero_iff (ZMod p)]
  intro φ
  have hφ : IsAddHom hT fun x => φ (g x) := fun a b => by
    simp only
    rw [hg a b, map_add]
  obtain ⟨c, hc⟩ := exists_eq_sum_hvec' hT hφ
  have hc0 : ∀ l, c l = 0 := by
    intro l
    have := hc (sElt hT l)
    have e : ∀ i, hvec p T i (sElt hT l) = (Pi.single l (1 : ZMod p) : Fin (rk p T) → ZMod p) i :=
      fun i => congrFun (coordFun_sElt hT l) i
    simp only [e, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at this
    rw [this]
    exact h0 l ▸ map_zero φ
  have := hc q
  simp only [hc0, zero_mul, Finset.sum_const_zero] at this
  exact this.symm

/-- **Homomorphisms through `V_G`.** A homomorphism `g` from `G` to an `F_p`-vector space
satisfies `g(q) = Σ_l h_l(q) g(s_l)`. -/
theorem isAddHom_expand {W : Type*} [AddCommGroup W] [Module (ZMod p) W]
    {g : TableGroup T → W} (hg : IsAddHom hT g) (q : TableGroup T) :
    g q = ∑ l, coordFun p T q l • g (sElt hT l) := by
  have h := isAddHom_eq_zero (p := p) hT
    (g := fun x => g x - ∑ l, coordFun p T x l • g (sElt hT l))
    (fun a b => by
      simp only
      rw [hg a b, coordFun_isAddHom hT a b]
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel)
    (fun l => by
      simp only [coordFun_sElt, Pi.single_apply, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self])
  exact sub_eq_zero.1 (congrFun h q)

/-- The matrix of a map `φ` of `G` on `V_G = F_p^r`: column `l` is `coordFun (φ s_l)`. -/
def MVmat (φ : TableGroup T → TableGroup T) : Matrix (Fin (rk p T)) (Fin (rk p T)) (ZMod p) :=
  Matrix.of fun i l => coordFun p T (φ (sElt hT l)) i

theorem coordFun_map (φ : (letI := hT.group; TableGroup T →* TableGroup T)) (q : TableGroup T) :
    coordFun p T (φ q) = MVmat hT φ *ᵥ coordFun p T q := by
  let _ := hT.group
  have h := isAddHom_expand (p := p) hT (g := fun x => coordFun p T (φ x))
    (fun a b => by simp only [map_mul]; exact coordFun_isAddHom hT _ _) q
  rw [h]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, MVmat, of_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

theorem MVmat_comp (φ ψ : (letI := hT.group; TableGroup T →* TableGroup T)) :
    MVmat (p := p) hT (fun x => φ (ψ x)) = MVmat hT φ * MVmat hT ψ := by
  ext i l
  rw [Matrix.mul_apply]
  change coordFun p T (φ (ψ (sElt hT l))) i = _
  rw [coordFun_map hT φ]
  rfl

theorem MVmat_id : MVmat (p := p) hT id = 1 := by
  ext i l
  simp only [MVmat, of_apply, id, coordFun_sElt, Pi.single_apply]
  rw [Matrix.one_apply]

/-- The action of `Γ` on `V_G`, through `β : Γ → Aut(G)`. -/
noncomputable def repVHom {H : Type*} [Group H] (β : H →* TableAut hT) :
    H →* Matrix (Fin (rk p T)) (Fin (rk p T)) (ZMod p) where
  toFun g := MVmat hT (β g)
  map_one' := by
    rw [map_one]
    exact MVmat_id hT
  map_mul' g h := by
    let _ := hT.group
    rw [map_mul]
    exact MVmat_comp hT (β g).toMonoidHom (β h).toMonoidHom

theorem coordFun_repVHom {H : Type*} [Group H] (β : H →* TableAut hT) (g : H) (q : TableGroup T) :
    coordFun p T (β g q) = repVHom hT β g *ᵥ coordFun p T q := by
  let _ := hT.group
  exact coordFun_map hT (β g).toMonoidHom q

/-- `repV` computes the matrix of a listed map. -/
theorem decMat_repV {φ : TableGroup T → TableGroup T} {βl : List ℕ} (hφ : Represents βl φ) :
    decMat (decFp p) (rk p T) (rk p T)
      (repV p (homBasis p T) (dualElts p T.length (homBasis p T)) βl) = MVmat hT φ := by
  ext i l
  have hl : (dualElts p T.length (homBasis p T))[(l : ℕ)]?.getD 0 = (sElt hT l).1 := by
    simp [dualElts, sElt]
  have hβ : βl.getD (sElt hT l).1 0 = (φ (sElt hT l)).1 := hφ.2 _
  simp only [decMat, repV, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range i.2, List.getElem?_range l.2, Option.map_some, Option.getD_some, decFp,
    List.headD_cons, MVmat, of_apply, coordFun]
  rw [hl, ← List.getD_eq_getElem?_getD, hβ]
  exact hval_cast i (φ (sElt hT l))

end GroupIso.GroupIsoSec.CohomAlg
