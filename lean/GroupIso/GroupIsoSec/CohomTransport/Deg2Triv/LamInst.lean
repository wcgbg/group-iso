import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.KapInst

/-!
# Degree two with trivial coefficients: the grade through `λ`

`group:degree-two`. With `X = infl M ∩ kapZero M'`, the grade
`lev1 M M' / lev0 M'` of `W = N/P` is `λ(N ∩ X)/λ(P ∩ X)` (`lam_grade`), where
`λ_f(c) = Σ_{i<p} f(c^i, c)` is additive on `M'` for cocycles in `X` (`lamF_mul`). So `λ_f` is
determined by its values at the elements `c_m ∈ M'` dual to a basis of `Hom(M', F_p)`
(`SubHom.lean`), and the map `f ↦ (λ_f(c_m))_{a, m}` into the tensor module `D ⊗ V_{M'}^*`,
`V_{M'} = M'/[M', M']M'^p`, is equivariant. As for `κ`, `V_{M'}` replaces `C = M'/M`: `λ_f`
vanishes on `M` (`lamF_mem`), so it factors through `C`, and `p^{dim V_{M'}} ≤ |R|`.

* `lamA`: the matrix of `f ↦ (λ_f(c_m)_a)` on flattened cochains; `lamS_lam`.
* `lamInst`: the instance, by `gInst` with `X = infl M ∩ kapZero M'` (`inflEqs`, `kzEqs`).
* `lam_hgrade`, `lam_equiv`: the transporter identity in coordinates and equivariance.
* `lamInst_at`, `lamInst_correct`: `def:QTMT-deg3` and the answers.
-/

namespace GroupIso.GroupIsoSec.CohomAlg6

open Turing.MultiTapeTM GroupIso.CayleyTable Matrix GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.GroupIsoSec.CohomAlg4
  GroupIso.Layer

/-! ### Definitions -/

/-- The row of the linear form `v ↦ Σ_{i<p} v_{idx i}` on `F_p^N`. -/
def cntRow (p N : ℕ) (idx : ℕ → ℕ) : FVec :=
  (List.range N).map fun c => [((List.range p).filter fun i => c == idx i).length % p]

/-- The coefficient at the position `col` of the form `Σ_{i<p} f(c^i, c)_a`. -/
def lamCnt (p n D : ℕ) (T : CayleyTable) (c a col : ℕ) : ℕ :=
  ((List.range p).filter fun i => col == kIdx n D (powL T c i) c a).length % p

/-- Row `k = s a + m` of the matrix of `λ`: `Σ_{i<p} f(c_m^i, c_m)_a`. -/
def lamRow (p n L D s : ℕ) (T : CayleyTable) (cs : List ℕ) (k : ℕ) : FVec :=
  (List.range (L * D)).map fun col => [lamCnt p n D T (cs.getD (k % s) 0) (k / s) col]

theorem lamRow_eq (p n L D s : ℕ) (T : CayleyTable) (cs : List ℕ) (k : ℕ) :
    lamRow p n L D s T cs k =
      cntRow p (L * D) fun i =>
        kIdx n D (powL T (cs.getD (k % s) 0) i) (cs.getD (k % s) 0) (k / s) :=
  rfl

/-- The matrix of `λ` on flattened cochains, into `D ⊗ V_{M'}^*`. -/
def lamA (p n L D s : ℕ) (T : CayleyTable) (cs : List ℕ) : FMat :=
  (List.range (D * s)).map (lamRow p n L D s T cs)

/-- The representations on the generator with index `g`: `α_0(g)`, then the action on
`V_{M'}`. -/
def lamRepsAt (I : CohomTransInst) (M : List ℕ) (g : ℕ) : List FMat :=
  [matD I.base.p (gD I) I.alphaΓ g,
    repV I.base.p (hsC I M) (dualElts I.base.p I.base.Q.length (hsC I M)) (I.base.βgens.getD g [])]

/-- The tensor module `D ⊗ V_{M'}^*`. -/
def lamShape : TensorShape := [[⟨0, false, 0⟩, ⟨1, true, 0⟩]]

/-- Spanning vectors of `N ∩ infl M ∩ kapZero M'`, flattened. -/
def lamZN (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (M : List ℕ) :
    List FVec :=
  preimSpan I.base.p (I.base.Q.length * I.base.Q.length * gD I) (gL I * gD I) (kapZN memb I M)
    (kzEqs I.base.p I.base.Q.length (gL I) (gD I) (nextL I.base.Q I.base.p M)) []

/-- Spanning vectors of `P ∩ infl M ∩ kapZero M'`, flattened. -/
def lamZP (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (M : List ℕ) :
    List FVec :=
  preimSpan I.base.p (I.base.Q.length * I.base.Q.length * gD I) (gL I * gD I) (kapZP memb I M)
    (kzEqs I.base.p I.base.Q.length (gL I) (gD I) (nextL I.base.Q I.base.p M)) []

/-- **The instance of the grade through `λ`.** -/
def lamInst (memb : PermGrp × List ℕ → Option SLP) (x : CohomTransInst × List ℕ) : QTMTInst :=
  gInst memb x.1 (lamZN memb x.1 x.2) (lamZP memb x.1 x.2) (gD x.1 * (hsC x.1 x.2).length)
    (lamA x.1.base.p x.1.base.Q.length (gL x.1) (gD x.1) (hsC x.1 x.2).length x.1.base.Q
      (dualElts x.1.base.p x.1.base.Q.length (hsC x.1 x.2)))
    [gD x.1, (hsC x.1 x.2).length]
    ((List.range x.1.base.Γgens.length).map (lamRepsAt x.1 x.2)) lamShape
    (x.1.budget * x.1.base.Q.length)

/-- The coordinate map of `λ`: the linear map of the matrix `lamA`. -/
noncomputable def lamLam (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst)
    (hI : I.Valid) (hQ : IsGroupTable I.base.Q) (M : List ℕ) :
    I.Cochain hQ →ₗ[ZMod I.base.p] (Fin (lamInst memb (I, M)).D → ZMod I.base.p) :=
  lamS I hI hQ (lamInst memb (I, M)).D
    (lamA I.base.p I.base.Q.length (gL I) (gD I) (hsC I M).length I.base.Q
      (dualElts I.base.p I.base.Q.length (hsC I M)))

/-! ### Counting rows -/

theorem cast_count {p : ℕ} (k c : ℕ) (idx : ℕ → ℕ) :
    ((((List.range k).filter fun i => c == idx i).length : ℕ) : ZMod p) =
      ∑ i ∈ Finset.range k, if c = idx i then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Nat.cast_add, ih,
      Finset.sum_range_succ]
    congr 1
    by_cases h : c = idx k <;> simp [h]

/-- The row `cntRow` evaluates `Σ_{i<p} v_{idx i}`. -/
theorem rowVal_cntRow {p N : ℕ} (idx : ℕ → ℕ) (hidx : ∀ i, i < p → idx i < N)
    (u : Fin N → ZMod p) :
    rowVal (cntRow p N idx) u = ∑ i ∈ (Finset.range p).attach,
      u ⟨idx i, hidx i (Finset.mem_range.1 i.2)⟩ := by
  have e : ∀ c : Fin N, decFp p ((cntRow p N idx).getD c []) =
      ∑ i ∈ Finset.range p, if (c : ℕ) = idx i then 1 else 0 := by
    intro c
    simp only [cntRow, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c.2,
      Option.map_some, Option.getD_some, decFp, List.headD_cons]
    rw [ZMod.natCast_mod, cast_count]
  simp only [rowVal, e, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single ⟨idx i, hidx i (Finset.mem_range.1 i.2)⟩]
  · simp
  · intro c _ hc
    rw [ite_eq_right]
    intro h
    exact absurd (Fin.ext h) hc
  · simp

/-! ### Dimensions and coordinates -/

section Coord

variable {memb : PermGrp × List ℕ → Option SLP} {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2)
  {M : List ℕ} {hQ : IsGroupTable I.base.Q} [Fact I.base.p.Prime]
  {K' : letI := hQ.group; Subgroup (TableGroup I.base.Q)}
  (hKl' : ∀ x : TableGroup I.base.Q, x.1 ∈ nextL I.base.Q I.base.p M ↔ x ∈ K')

set_option quotPrecheck false in
local notation "J" => lamInst memb (I, M)

omit [Fact I.base.p.Prime] in
theorem lamInst_d0 : (J).d 0 = gD I := rfl

omit [Fact I.base.p.Prime] in
theorem lamInst_d1 : (J).d 1 = rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) := rfl

omit [Fact I.base.p.Prime] in
theorem lamShape_eq : (J).shape = lamShape := rfl

omit [Fact I.base.p.Prime] in
theorem lamInst_D : (J).D = gD I * rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) := by
  simp [QTMTInst.D, lamInst, gInst, lamShape, shapeDim, compDim, QTMTInst.d]

include hI

omit [Fact I.base.p.Prime] in
theorem lamInst_D' : (J).D = I.D * rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) := by
  rw [lamInst_D, gD_eq hI]

omit [Fact I.base.p.Prime] in
theorem lidx_lt {a m : ℕ} (ha : a < I.D)
    (hm : m < rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) :
    rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m < (J).D := by
  rw [lamInst_D' hI]
  nlinarith

include hj

/-- **The coordinates of `λ`**: coordinate `s a + m` of `Λ f` is `λ_f(c_m)_a`. -/
theorem lamS_lam (f : I.Cochain hQ) (a : Fin I.D)
    (m : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))) :
    vv (lamLam memb I hI hQ M f) (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m) =
      lamF I hQ f (sEltK hQ hKl' m) a := by
  let _ := hQ.group
  have hk := lidx_lt hI (memb := memb) a.2 m.2
  rw [vv, dite_eq_left hk, lamLam, lamS_apply_k]
  obtain ⟨e1, e2⟩ := H1Triv.div_mod_r
    (r := rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) (a := a) m.2
  have hk' : rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m <
      gD I * (hsC I M).length := by
    rw [gD_eq hI]; rw [lamInst_D' hI] at hk; exact hk
  simp only []
  rw [lamA, getD_map_range _ _ hk', lamRow_eq, e1, e2]
  simp only [kIdx]
  have hcs : (dualElts I.base.p I.base.Q.length (hsC I M)).getD m 0 = (sEltK hQ hKl' m).1 :=
    (sEltK_val hQ hKl' m).symm
  rw [hcs, gD_eq hI]
  rw [show gL I * I.D = I.base.Q.length ^ I.j * I.D by rw [gL_eq hI]]
  have hmul : ∀ x y : TableGroup I.base.Q, (x * y).1 = I.base.Q.mulD x.1 y.1 := fun _ _ => rfl
  have hpow : ∀ i, powL I.base.Q (sEltK hQ hKl' m).1 i = ((sEltK hQ hKl' m) ^ i).1 :=
    fun i => powL_eq hmul _ i
  simp only [hpow]
  rw [rowVal_cntRow _ (fun i _ => pair_lt hj _ _ a)]
  simp only [cE_symm_pr hI hj]
  rw [lamF, Finset.sum_apply]
  exact (Finset.sum_attach (Finset.range I.base.p)
    (fun i => f (pr (sEltK hQ hKl' m ^ i) (sEltK hQ hKl' m)) a))

/-- The slices of `Λ f` are the values `λ_f(c_m)`. -/
theorem slice_lam (f : I.Cochain hQ) (m : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))) :
    slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D (lamLam memb I hI hQ M f) m =
      lamF I hQ f (sEltK hQ hKl' m) := by
  funext a
  exact lamS_lam hI hj hKl' f a m

omit hj [Fact I.base.p.Prime] in
/-- Vectors of `D ⊗ V_{M'}^*` are equal when their coordinates `s a + m` are. -/
theorem lam_ext {K : Type*} [Zero K] {v w : Fin (J).D → K}
    (h : ∀ (a : Fin I.D) (m : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))),
      vv v (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m) =
        vv w (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m)) : v = w := by
  funext k
  have hk := lt_of_lt_of_eq k.2 (lamInst_D' hI (memb := memb) (M := M))
  have hs : 0 < rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) := by
    rcases Nat.eq_zero_or_pos (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  have ha : k / rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) < I.D :=
    (Nat.div_lt_iff_lt_mul hs).2 hk
  have e := h ⟨_, ha⟩ ⟨_, Nat.mod_lt k hs⟩
  have hkeq : rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) *
      (k / rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) +
      k % rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) = k := Nat.div_add_mod _ _
  simp only [hkeq] at e
  simpa [vv, k.2] using e

end Coord

/-! ### The transporter identity in coordinates -/

section Grade

variable {memb : PermGrp × List ℕ → Option SLP} {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2)
  (htriv : I.TrivialCoeff) {M : List ℕ} (hM : CharL I.base.Q M) {hQ : IsGroupTable I.base.Q}
  [Fact I.base.p.Prime]
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β)
  {K' : letI := hQ.group; Subgroup (TableGroup I.base.Q)}
  (hKl' : ∀ x : TableGroup I.base.Q, x.1 ∈ nextL I.base.Q I.base.p M ↔ x ∈ K')
include hI hj htriv hM hA hKl'

/-- **`λ_f` through the dual elements** (`group:degree-two`): for a cocycle inflated from `R/M`
in the kernel of `κ`, `λ_f(c) = Σ_m χ_m(c) λ_f(c_m)` for `c ∈ M'`. -/
theorem lamF_expand {f : I.Cochain hQ} (hf : f ∈ infl I hQ M)
    (hk : f ∈ kapZero I hQ (nextL I.base.Q I.base.p M)) (hc : f ∈ cocyc I hQ ρ)
    (c : TableGroup I.base.Q) (hcK : (letI := hQ.group; c ∈ K')) :
    lamF I hQ f c = ∑ m, coordFunK I.base.p I.base.Q (nextL I.base.Q I.base.p M) c m •
      lamF I hQ f (sEltK hQ hKl' m) :=
  isAddHomK_expand (p := I.base.p) hQ hKl' (g := fun c => lamF I hQ f c)
    (fun a ha b hb => lamF_mul hI hj htriv hA hM hf hk hc ((hKl' a).2 ha) ((hKl' b).2 hb)) hcK

omit htriv hM hA in
theorem lamLam_eq_of_lamL {f g : I.Cochain hQ}
    (h : lamL I hQ (nextL I.base.Q I.base.p M) f = lamL I hQ (nextL I.base.Q I.base.p M) g) :
    lamLam memb I hI hQ M f = lamLam memb I hI hQ M g := by
  refine lam_ext hI (fun a m => ?_)
  rw [lamS_lam hI hj hKl', lamS_lam hI hj hKl']
  have hm := (hKl' (sEltK hQ hKl' m)).2 (sEltK_mem hQ hKl' m)
  have := congrFun h (sEltK hQ hKl' m)
  simp only [lamL, LinearMap.coe_mk, AddHom.coe_mk, hm, ↓reduceIte] at this
  exact congrFun this a

theorem lamL_eq_zero {f : I.Cochain hQ} (hf : f ∈ infl I hQ M)
    (hk : f ∈ kapZero I hQ (nextL I.base.Q I.base.p M)) (hc : f ∈ cocyc I hQ ρ)
    (h0 : lamLam memb I hI hQ M f = 0) : lamL I hQ (nextL I.base.Q I.base.p M) f = 0 := by
  funext c
  simp only [lamL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs with hcM
  · rw [lamF_expand hI hj htriv hM hA hKl' hf hk hc c ((hKl' c).1 hcM)]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hz : lamF I hQ f (sEltK hQ hKl' m) = 0 := by
      funext a
      have := lamS_lam hI hj hKl' (memb := memb) f a m
      rw [h0] at this
      simp only [vv, Pi.zero_apply] at this
      rw [← this]
      split_ifs <;> rfl
    rw [hz, smul_zero]
  · rfl

/-- **The transporter identity through `λ`, in coordinates** (`group:degree-two`): for `f ∈ N`
in `X = infl M ∩ kapZero M'`, `f` lies in `lvU (lev0 M')` exactly when `Λ f ∈ Λ(P ∩ X)`. -/
theorem lam_hgrade (f : I.Cochain hQ)
    (hfNX : f ∈ I.Nsp hQ ρ ⊓ (infl I hQ M ⊓ kapZero I hQ (nextL I.base.Q I.base.p M))) :
    f ∈ lvU I hQ ρ (lev0 I hQ ρ (nextL I.base.Q I.base.p M)) ↔
      lamLam memb I hI hQ M f ∈ (I.Psp hQ ρ ⊓ (infl I hQ M ⊓
        kapZero I hQ (nextL I.base.Q I.base.p M))).map (lamLam memb I hI hQ M) := by
  have hPN := (hI.subquotient ρ α β hA).2.1
  rw [lam_grade hI hj htriv hA hM hfNX.1 hfNX.2]
  constructor
  · rintro ⟨g, hg, hgf⟩
    exact ⟨g, hg, lamLam_eq_of_lamL hI hj hKl' hgf⟩
  · rintro ⟨g, hg, hgf⟩
    refine ⟨g, hg, ?_⟩
    have hd : lamLam memb I hI hQ M (g - f) = 0 := by rw [map_sub, hgf, sub_self]
    have hdX : g - f ∈ infl I hQ M := sub_mem hg.2.1 hfNX.2.1
    have hdK : g - f ∈ kapZero I hQ (nextL I.base.Q I.base.p M) := sub_mem hg.2.2 hfNX.2.2
    have hdc : g - f ∈ cocyc I hQ ρ :=
      sub_mem (Nsp_le_cocyc hI hj htriv hA (hPN hg.1)) (Nsp_le_cocyc hI hj htriv hA hfNX.1)
    have := lamL_eq_zero hI hj htriv hM hA hKl' hdX hdK hdc hd
    rw [map_sub, sub_eq_zero] at this
    exact this

end Grade

/-! ### The representations and equivariance -/

section Rep

variable {memb : PermGrp × List ℕ → Option SLP} {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2)
  {M : List ℕ} {hQ : IsGroupTable I.base.Q} [Fact I.base.p.Prime]
  (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))
  (β : I.base.Γ →* TableAut hQ)
  {K' : letI := hQ.group; Subgroup (TableGroup I.base.Q)}
  (hKl' : ∀ x : TableGroup I.base.Q, x.1 ∈ nextL I.base.Q I.base.p M ↔ x ∈ K')
  (hβK' : ∀ g, letI := hQ.group; ∀ x ∈ K', β g x ∈ K')

set_option quotPrecheck false in
local notation "J" => lamInst memb (I, M)

include hI hj in
omit [Fact I.base.p.Prime] in
theorem ld0 : I.d 0 = (J).d 0 := by
  rw [lamInst_d0, gD_eq_d0 hI hj]

/-- The representations of the instance: `α_0` and the action on `V_{M'}`. -/
noncomputable def lRep (i : ℕ) : (J).H →*
    Matrix (Fin ((J).d i)) (Fin ((J).d i)) (ZMod I.base.p) :=
  if h : i = 0 then H1Triv.reindexHom (by subst h; exact ld0 hI hj) (α 0)
  else if h' : i = 1 then
    H1Triv.reindexHom (by subst h'; rfl) (repVHomK (p := I.base.p) hQ hKl' β hβK')
  else 1

theorem lRep_zero : lRep hI hj α β hKl' hβK' (memb := memb) 0 =
    H1Triv.reindexHom (ld0 hI hj) (α 0) := by
  simp only [lRep, ↓reduceDIte]
  rfl

theorem lRep_one : lRep hI hj α β hKl' hβK' (memb := memb) 1 =
    H1Triv.reindexHom (lamInst_d1 (memb := memb) (I := I) (M := M)).symm
      (repVHomK (p := I.base.p) hQ hKl' β hβK') := by
  simp only [lRep, one_ne_zero, ↓reduceDIte]
  rfl

/-- The representations take the listed values on the generators. -/
theorem lRep_repOK {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))} (hA : I.ActionsOK hQ ρ α β) :
    (J).RepOK (decFp I.base.p) (lRep hI hj α β hKl' hβK') := by
  intro i hi r hr σ hσ
  have hr' : r < I.base.Γgens.length := hr
  have hget : ∀ (F : List FMat → Matrix (Fin ((J).d i)) (Fin ((J).d i)) (ZMod I.base.p)),
      ((J).reps.map F).getD r 1 = F (lamRepsAt I M r) := by
    intro F
    show (((List.range I.base.Γgens.length).map (lamRepsAt I M)).map F).getD r 1 = _
    rw [List.getD_eq_getElem _ _ (by simpa using hr')]
    simp
  rw [hget]
  have hi2 : i < 2 := hi
  interval_cases i
  · rw [lRep_zero]
    erw [H1Triv.reindexHom_apply]
    have hd : 0 < I.dims.length := by rw [(hI.single hj).2.1]; omega
    exact (decMat_matD (ld0 hI hj) I.alphaΓ r (hA.2.1 0 hd r hr' σ hσ)).symm
  · rw [lRep_one]
    erw [H1Triv.reindexHom_apply]
    show _ = decMat (decFp I.base.p) (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))
      (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))
      (repV I.base.p (hsC I M) (dualElts I.base.p I.base.Q.length (hsC I M))
        (I.base.βgens.getD r []))
    rw [decMat_repVK hQ hKl' (hA.2.2.1 r hr' σ hσ)]
    rfl

include hI hj in
/-- **The action of the instance, slice by slice**: slice `m` of `L'_g v` is
`Σ_{m'} ρ_C(g⁻¹)_{m' m} α_g (slice m' v)`. -/
theorem slice_L (g : I.base.Γ) (v : Fin (J).D → ZMod I.base.p)
    (m : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))) :
    slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D
        ((J).L (lRep hI hj α β hKl' hβK') g *ᵥ v) m =
      ∑ m' : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)),
        repVHomK (p := I.base.p) hQ hKl' β hβK' g⁻¹ m' m •
          (I.LΓ α g *ᵥ slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D v m') := by
  have hZ : ∀ c ∈ I.shape, ∀ f ∈ c, ∃ h : I.d f.idx = (J).d f.idx,
      lRep hI hj α β hKl' hβK' f.idx g = reindex (finCongr h) (finCongr h) (α f.idx g) := by
    intro c hc f hf
    rw [shape_eq hI hj, List.mem_singleton] at hc
    subst hc
    rw [List.mem_singleton] at hf
    subst hf
    exact ⟨ld0 hI hj, by rw [lRep_zero]; rfl⟩
  have key : slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D
      (shapeMat (J).field.p (J).d (fun i => lRep hI hj α β hKl' hβK' i g) (J).shape *ᵥ v) m =
      ∑ m' : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)),
        mv (factorMat (J).field.p (J).d (fun i => lRep hI hj α β hKl' hβK' i g) ⟨1, true, 0⟩) m m' •
          (I.LΓ α g *ᵥ slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D v m') :=
    slice_mulVec_append' (J).field.p I.d (J).d (fun k => α k g)
      (fun i => lRep hI hj α β hKl' hβK' i g) I.shape (J).shape ⟨1, true, 0⟩
      (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) (by rw [lamShape_eq, shape_eq hI hj]; rfl)
      rfl hZ v m m.2
  have hL : (J).L (lRep hI hj α β hKl' hβK') g =
      shapeMat (J).field.p (J).d (fun i => lRep hI hj α β hKl' hβK' i g) (J).shape := rfl
  rw [hL]
  erw [key]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [mv_dual_hom (J).field.p (J).d (fun i => lRep hI hj α β hKl' hβK' i g) 1
      (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) (lamInst_d1 (memb := memb)).symm
      (repVHomK (p := I.base.p) hQ hKl' β hβK') g (by rw [lRep_one]; rfl) m m' m.2 m'.2]

variable (htriv : I.TrivialCoeff) (hM : CharL I.base.Q M)
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}

include hI hj htriv hM in
/-- **`λ` is equivariant** (`group:degree-two`), in the coordinates of the instance. -/
theorem lam_equiv (hA : I.ActionsOK hQ ρ α β) (g : I.base.Γ) (f : I.Cochain hQ)
    (hfNX : f ∈ I.Nsp hQ ρ ⊓ (infl I hQ M ⊓ kapZero I hQ (nextL I.base.Q I.base.p M))) :
    lamLam memb I hI hQ M (I.act hQ α β g f) =
      (J).L (lRep hI hj α β hKl' hβK') g *ᵥ lamLam memb I hI hQ M f := by
  let _ := hQ.group
  have hc := Nsp_le_cocyc hI hj htriv hA hfNX.1
  refine lam_ext hI (fun a m => ?_)
  rw [lamS_lam hI hj hKl', lamF_act]
  have hrhs : vv ((J).L (lRep hI hj α β hKl' hβK') g *ᵥ lamLam memb I hI hQ M f)
      (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m) =
      slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D
        ((J).L (lRep hI hj α β hKl' hβK') g *ᵥ lamLam memb I hI hQ M f) m a := rfl
  rw [hrhs, slice_L hI hj α β hKl' hβK']
  have hcK : (β g)⁻¹ (sEltK hQ hKl' m) ∈ K' := by
    rw [show (β g)⁻¹ = β g⁻¹ from (map_inv β g).symm]
    exact hβK' g⁻¹ _ (sEltK_mem hQ hKl' m)
  rw [lamF_expand hI hj htriv hM hA hKl' hfNX.2.1 hfNX.2.2 hc _ hcK]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
    slice_lam hI hj hKl', coordFunK_inv_sEltK hQ hKl' β hβK']

end Rep

/-! ### Correctness -/

section Main

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid) (hj : I.j = 2) (htriv : I.TrivialCoeff) {M : List ℕ} (hM : CharL I.base.Q M)
include hmemb hI hj htriv hM

/-- **The instance of the grade through `λ`, for given action data**: it is valid, and its
complete answers are complete answers for the transporter modulo `lev0 M'`. -/
theorem lamInst_at (hfull : Full I M true) (hQ : IsGroupTable I.base.Q)
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
    {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β) {ch : I.base.Γ → I.Cochain hQ}
    (hch : I.CocycleOK hQ ρ α β ch) :
    (lamInst memb (I, M)).ValidOver (decFp I.base.p) 3 ∧
      ∀ out, (lamInst memb (I, M)).SpecFp out →
        TransOutSpec I.base.Γ (TLs I hQ ρ α β ch (nextL I.base.Q I.base.p M) false) out := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  let _ := hQ.group
  obtain ⟨K0, hK0n, hK0φ, hMK⟩ := hM hQ
  have hKl' : ∀ x : TableGroup I.base.Q, x.1 ∈ nextL I.base.Q I.base.p M ↔
      x ∈ nextSub I.base.p K0 := fun x => by
    rw [nextL_eq hQ I.base.p K0 hMK, val_mem_subList]
    rfl
  have hβK' : ∀ g, ∀ x ∈ nextSub I.base.p K0, β g x ∈ nextSub I.base.p K0 :=
    fun g x hx => (nextSub_char (β g) (hK0φ (β g)) x).2 hx
  set X := infl I hQ M ⊓ kapZero I hQ (nextL I.base.Q I.base.p M)
  have hZ : ∀ (S : List FVec) (T : Submodule (ZMod I.base.p) (I.Cochain hQ)),
      (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) S).map (cE hI hQ).toLinearMap = T →
      (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D)
        (preimSpan I.base.p (I.base.Q.length * I.base.Q.length * gD I) (gL I * gD I)
          (preimSpan I.base.p (gL I * gL I * gD I) (gL I * gD I) S
            (inflEqs I.base.p I.base.Q.length (gL I) (gD I) I.base.Q M) [])
          (kzEqs I.base.p I.base.Q.length (gL I) (gD I) (nextL I.base.Q I.base.p M)) [])).map
        (cE hI hQ).toLinearMap = T ⊓ X := by
    intro S T hST
    rw [gL_eq hI, gD_eq hI, map_preimSpan_nil hI _ _ _ (kzEqs_ker hI hj),
      map_preimSpan_nil hI S _ _ (inflEqs_ker hI hj hMK), hST, inf_assoc]
  have hZN := hZ _ _ (span_gNG hmemb hI hA)
  have hZP := hZ _ _ (span_gPG hmemb hI hA)
  have hXact : ∀ g : I.base.Γ, ∀ f ∈ X, I.act hQ α β g f ∈ X :=
    fun g f hf => ⟨infl_act hM g hf.1, kapZero_act (charL_nextL _ hM) g hf.2⟩
  have hfx : FullX I hQ ρ α β ch X := by
    intro g
    obtain ⟨g', hg', hmem⟩ := hfull hQ ρ α β hA ch hch g.1 g.2
    rw [show g' = g from Subtype.ext hg'] at hmem
    have e : lvU I hQ ρ (levS I hQ ρ M true) = (I.Nsp hQ ρ ⊓ X) ⊔ I.Psp hQ ρ := by
      simp only [levS, ↓reduceIte, lev1]
      exact lvU_sup_trivial _
    rw [← e]
    exact hmem
  have hρ' := lRep_repOK hI hj α β hKl' hβK' hA (memb := memb)
  have hequiv : EquivX hI X (lRep hI hj α β hKl' hβK') (ρ := ρ) (α := α) (β := β)
      (memb := memb) (ZN := lamZN memb I M) (ZP := lamZP memb I M) :=
    fun g f hf => lam_equiv hI hj α β hKl' hβK' htriv hM hA g f hf
  have hD' := lamInst_D (memb := memb) (I := I) (M := M)
  refine ⟨gInst_validOver hmemb hI hA X (lRep hI hj α β hKl' hβK') hD' ?_ ?_ ?_ ?_ ?_
    hZN hZP hXact hρ' hequiv hch hfx, fun out hout => ?_⟩
  · intro c hc f hf
    simp only [lamShape, List.mem_singleton] at hc
    subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> simp
  · decide
  · simp
  · intro row hrow
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨g, -, rfl⟩ := hrow
    refine ⟨rfl, fun i hi => ?_⟩
    have hi2 : i < 2 := hi
    interval_cases i
    · exact wf_matD _ _ _
    · exact wf_repV _ _ _
  · show I.base.p ^ (gD I + ((hsC I M).length + 0)) ≤ I.budget * I.base.Q.length
    rw [add_zero, pow_add]
    refine Nat.mul_le_mul ?_ (pow_rkK_le hQ hKl')
    rw [gD_eq_d0 hI hj, ← dims_sum hI hj]
    exact hI.budget
  · have := gInst_spec hmemb hI hA X (lRep hI hj α β hKl' hβK') hD' hZN hZP hXact hρ'
      hequiv hch hfx (lvU I hQ ρ (lev0 I hQ ρ (nextL I.base.Q I.base.p M))) (P_le_lvU _)
      (fun f hf => lam_hgrade hI hj htriv hM hA hKl' f hf) hout
    exact this

/-- **The grade through `λ`** (`group:degree-two`): the instance satisfies
`def:QTMT-deg3`, and its complete answers are complete answers for the transporter modulo
`lev0 M'` (`LSpec I M' false`). -/
theorem lamInst_correct (hfull : Full I M true) :
    ThreeTensor.def_QTMT_deg3 (lamInst memb (I, M)) ∧
      ∀ out, (lamInst memb (I, M)).SpecFp out → LSpec I (nextL I.base.Q I.base.p M) false out := by
  obtain ⟨ρ, α, β, hA⟩ := hI.actions
  obtain ⟨ch, hch⟩ := (hI.subquotient ρ α β hA).2.2.2.2.1
  refine ⟨⟨hI.base.prime, rfl,
    (lamInst_at hmemb hI hj htriv hM hfull hI.base.table hA hch).1⟩, ?_⟩
  intro out hout hQ ρ' α' β' hA' ch' hch'
  exact (lamInst_at hmemb hI hj htriv hM hfull hQ hA' hch').2 out hout

end Main

end GroupIso.GroupIsoSec.CohomAlg6
