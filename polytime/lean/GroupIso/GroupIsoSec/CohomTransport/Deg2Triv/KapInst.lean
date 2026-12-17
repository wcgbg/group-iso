import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.Coords

/-!
# Degree two with trivial coefficients: the grade through `κ`

`group:degree-two`. At the current quotient `R/M`, with
`M' = nextL M` the preimage of `C = Ω_1(Z(R/M))`, the grade `lev0 M / lev1 M M'` of `W = N/P` is
`κ(N ∩ infl M)/κ(P ∩ infl M)` (`kap_grade`), where `κ_f(u, c) = f(u, c) - f(c, u)` is biadditive
on `R × M'` for inflated cocycles (`kapF_mul_left`, `kapF_mul_right`). So `κ_f` is determined by
its values at `(s_l, c_m)`, for `s_l ∈ R` dual to a basis of `Hom(R, F_p)` (`HomBasis.lean`) and
`c_m ∈ M'` dual to a basis of `Hom(M', F_p)` (`SubHom.lean`). With `V_R = R/[R, R]R^p` and
`V_{M'} = M'/[M', M']M'^p` (coordinates `coordFun`, `coordFunK`), the map
`f ↦ (κ_f(s_l, c_m))_{a, m, l}` into the tensor module `(D ⊗ V_{M'}^*) ⊗ V_R^*` is equivariant.

The paper uses `V_{R/M}` and `C = M'/M` in place of `V_R` and `V_{M'}`: since `κ_f` vanishes on
`M` in both arguments, it factors through both. The larger spaces carry the same images (the
coordinates are evaluations of `κ_f`), and still `p^{dim V_R} ≤ |R|` and `p^{dim V_{M'}} ≤ |R|`,
so the budget `budget · |R|^2` suffices.

* `kapA`: the matrix of `f ↦ (κ_f(s_l, c_m)_a)` on flattened cochains; `lamS_kap`.
* `kapInst`: the instance, by `gInst` with `X = infl M` (`inflEqs`).
* `kap_hgrade`: the transporter identity in coordinates, from `kap_grade` and the expansion
  `kapF_expand` of `κ_f` over the dual elements.
* `kRep`, `kRep_repOK`: the representations; `kap_equiv`: equivariance, slice by slice.
* `kapInst_at`, `kapInst_correct`: `def:QTMT-deg3` and the answers.
-/

namespace GroupIso.GroupIsoSec.CohomAlg6

open Turing.MultiTapeTM GroupIso.CayleyTable Matrix GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3 GroupIso.GroupIsoSec.CohomAlg4
  GroupIso.Layer

/-! ### Definitions -/

/-- The position `(u n + c) D + a` of coordinate `a` of the value at `(u, c)` in a flattened
2-cochain. -/
def kIdx (n D u c a : ℕ) : ℕ := (u * n + c) * D + a

/-- Row `k = r (s a + m) + l` of the matrix of `κ`: `f(s_l, c_m)_a - f(c_m, s_l)_a`. -/
def kapRow (p n L D r s : ℕ) (ss cs : List ℕ) (k : ℕ) : FVec :=
  dRow p (L * D) (kIdx n D (ss.getD (k % r) 0) (cs.getD (k / r % s) 0) (k / r / s))
    (kIdx n D (cs.getD (k / r % s) 0) (ss.getD (k % r) 0) (k / r / s))

/-- The matrix of `κ` on flattened cochains, into `(D ⊗ V_{M'}^*) ⊗ V^*`. -/
def kapA (p n L D r s : ℕ) (ss cs : List ℕ) : FMat :=
  (List.range (D * s * r)).map (kapRow p n L D r s ss cs)

/-- The basis of `Hom(M', F_p)`, `M' = nextL M`. -/
abbrev hsC (I : CohomTransInst) (M : List ℕ) : List FVec :=
  homBasisK I.base.p I.base.Q (nextL I.base.Q I.base.p M)

/-- The basis of `Hom(R, F_p)`. -/
abbrev hsV (I : CohomTransInst) : List FVec := homBasis I.base.p I.base.Q

/-- The representations on the generator with index `g`: `α_0(g)`, then the actions on
`V_{M'}` and on `V_R`. -/
def kapRepsAt (I : CohomTransInst) (M : List ℕ) (g : ℕ) : List FMat :=
  [matD I.base.p (gD I) I.alphaΓ g,
    repV I.base.p (hsC I M) (dualElts I.base.p I.base.Q.length (hsC I M)) (I.base.βgens.getD g []),
    repV I.base.p (hsV I) (dualElts I.base.p I.base.Q.length (hsV I)) (I.base.βgens.getD g [])]

/-- The tensor module `(D ⊗ V_{M'}^*) ⊗ V^*`. -/
def kapShape : TensorShape := [[⟨0, false, 0⟩, ⟨1, true, 0⟩, ⟨2, true, 0⟩]]

/-- Spanning vectors of `N ∩ infl M`, flattened. -/
def kapZN (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (M : List ℕ) :
    List FVec :=
  preimSpan I.base.p (gL I * gL I * gD I) (gL I * gD I) (gNG memb I)
    (inflEqs I.base.p I.base.Q.length (gL I) (gD I) I.base.Q M) []

/-- Spanning vectors of `P ∩ infl M`, flattened. -/
def kapZP (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (M : List ℕ) :
    List FVec :=
  preimSpan I.base.p (gL I * gL I * gD I) (gL I * gD I) (gPG memb I)
    (inflEqs I.base.p I.base.Q.length (gL I) (gD I) I.base.Q M) []

/-- **The instance of the grade through `κ`.** -/
def kapInst (memb : PermGrp × List ℕ → Option SLP) (x : CohomTransInst × List ℕ) : QTMTInst :=
  gInst memb x.1 (kapZN memb x.1 x.2) (kapZP memb x.1 x.2)
    (gD x.1 * (hsC x.1 x.2).length * (hsV x.1).length)
    (kapA x.1.base.p x.1.base.Q.length (gL x.1) (gD x.1) (hsV x.1).length (hsC x.1 x.2).length
      (dualElts x.1.base.p x.1.base.Q.length (hsV x.1))
      (dualElts x.1.base.p x.1.base.Q.length (hsC x.1 x.2)))
    [gD x.1, (hsC x.1 x.2).length, (hsV x.1).length]
    ((List.range x.1.base.Γgens.length).map (kapRepsAt x.1 x.2)) kapShape
    (x.1.budget * x.1.base.Q.length * x.1.base.Q.length)

/-! ### Dimensions -/

section Dims

variable (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (M : List ℕ)

theorem kapInst_d0 : (kapInst memb (I, M)).d 0 = gD I := rfl
theorem kapInst_d1 :
    (kapInst memb (I, M)).d 1 = rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) :=
  rfl
theorem kapInst_d2 : (kapInst memb (I, M)).d 2 = rk I.base.p I.base.Q := rfl

/-- The inner tensor module `D ⊗ V_{M'}^*`. -/
def kapZ2 : TensorShape := [[⟨0, false, 0⟩, ⟨1, true, 0⟩]]

theorem kapShape_eq : (kapInst memb (I, M)).shape = kapZ2.map (· ++ [⟨2, true, 0⟩]) := rfl

theorem kapInst_D : (kapInst memb (I, M)).D =
    gD I * rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * rk I.base.p I.base.Q := by
  simp [QTMTInst.D, kapInst, gInst, kapShape, shapeDim, compDim, QTMTInst.d, mul_assoc]

theorem kapZ2_D : shapeDim (kapInst memb (I, M)).d kapZ2 =
    gD I * rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) := by
  simp [kapZ2, shapeDim, compDim, QTMTInst.d, kapInst, gInst]

end Dims

/-! ### The coordinates of `κ` -/

/-- The coordinate map of `κ`: the linear map of the matrix `kapA`. -/
noncomputable def kapLam (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst)
    (hI : I.Valid) (hQ : IsGroupTable I.base.Q) (M : List ℕ) :
    I.Cochain hQ →ₗ[ZMod I.base.p] (Fin (kapInst memb (I, M)).D → ZMod I.base.p) :=
  lamS I hI hQ (kapInst memb (I, M)).D
    (kapA I.base.p I.base.Q.length (gL I) (gD I) (hsV I).length (hsC I M).length
      (dualElts I.base.p I.base.Q.length (hsV I)) (dualElts I.base.p I.base.Q.length (hsC I M)))

section Coord

variable {memb : PermGrp × List ℕ → Option SLP} {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2)
  {M : List ℕ} {hQ : IsGroupTable I.base.Q} [Fact I.base.p.Prime]
  {K' : letI := hQ.group; Subgroup (TableGroup I.base.Q)}
  (hKl' : ∀ x : TableGroup I.base.Q, x.1 ∈ nextL I.base.Q I.base.p M ↔ x ∈ K')

set_option quotPrecheck false in
local notation "J" => kapInst memb (I, M)

include hI hj

omit hj [Fact I.base.p.Prime] in
theorem kapInst_D' : (J).D = I.D * rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) *
    rk I.base.p I.base.Q := by
  rw [kapInst_D, gD_eq hI]

omit hj [Fact I.base.p.Prime] in
theorem kidx_lt {a m l : ℕ} (ha : a < I.D)
    (hm : m < rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))
    (hl : l < rk I.base.p I.base.Q) :
    rk I.base.p I.base.Q * (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m) + l <
      (J).D := by
  rw [kapInst_D' hI]
  have h1 : rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m <
      I.D * rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) := by nlinarith
  nlinarith

/-- **The coordinates of `κ`**: coordinate `r (s a + m) + l` of `Λ f` is `κ_f(s_l, c_m)_a`. -/
theorem lamS_kap (f : I.Cochain hQ) (a : Fin I.D)
    (m : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))) (l : Fin (rk I.base.p I.base.Q)) :
    vv (kapLam memb I hI hQ M f)
        (rk I.base.p I.base.Q * (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m) + l) =
      kapF I hQ f (sElt hQ l) (sEltK hQ hKl' m) a := by
  have hk := kidx_lt hI (memb := memb) a.2 m.2 l.2
  rw [vv, dite_eq_left hk, kapLam, lamS_apply_k]
  obtain ⟨e1, e2⟩ := H1Triv.div_mod_r
    (r := rk I.base.p I.base.Q) (a := rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m) l.2
  obtain ⟨e3, e4⟩ := H1Triv.div_mod_r
    (r := rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) (a := a) m.2
  have hk' : rk I.base.p I.base.Q *
      (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m) + l <
      gD I * (hsC I M).length * (hsV I).length := by
    rw [gD_eq hI]; rw [kapInst_D' hI] at hk; exact hk
  simp only []
  rw [kapA, getD_map_range _ _ hk', kapRow, kIdx, kIdx, e1, e2, e3, e4]
  have hss : (dualElts I.base.p I.base.Q.length (hsV I)).getD l 0 = (sElt hQ l).1 := by
    simp [sElt, dualElts, List.getD_eq_getElem?_getD]
  have hcs : (dualElts I.base.p I.base.Q.length (hsC I M)).getD m 0 = (sEltK hQ hKl' m).1 :=
    (sEltK_val hQ hKl' m).symm
  rw [hss, hcs, gD_eq hI]
  rw [show gL I * I.D = I.base.Q.length ^ I.j * I.D by rw [gL_eq hI]]
  rw [rowVal_dRow (pair_lt hj _ _ a) (pair_lt hj _ _ a), cE_symm_pr hI hj, cE_symm_pr hI hj]
  rfl

omit hj [Fact I.base.p.Prime] in
theorem kapZ2_D' :
    shapeDim (J).d kapZ2 = I.D * rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) := by
  rw [kapZ2_D, gD_eq hI]

/-- The double slices of `Λ f` are the values `κ_f(s_l, c_m)`. -/
theorem slice2_kap (f : I.Cochain hQ) (l : Fin (rk I.base.p I.base.Q))
    (m : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))) :
    slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D
      (slice (rk I.base.p I.base.Q) (shapeDim (J).d kapZ2) (kapLam memb I hI hQ M f) l) m =
      kapF I hQ f (sElt hQ l) (sEltK hQ hKl' m) := by
  funext a
  have h : rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m < shapeDim (J).d kapZ2 := by
    rw [kapZ2_D' hI]
    have := a.2; have := m.2
    nlinarith
  simp only [slice]
  rw [vv, dite_eq_left h]
  exact lamS_kap hI hj hKl' f a m l

omit hj [Fact I.base.p.Prime] in
theorem vv_slice2 {K : Type*} [Zero K] (v : Fin (J).D → K) (a : Fin I.D)
    (m : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))) (l : Fin (rk I.base.p I.base.Q)) :
    vv v (rk I.base.p I.base.Q * (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m) + l) =
      slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D
        (slice (rk I.base.p I.base.Q) (shapeDim (J).d kapZ2) v l) m a := by
  have h : rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m < shapeDim (J).d kapZ2 := by
    rw [kapZ2_D' hI]
    have := a.2; have := m.2
    nlinarith
  simp only [slice]
  conv_rhs => rw [vv, dite_eq_left h]
  rfl

omit hj [Fact I.base.p.Prime] in
/-- Vectors of `(D ⊗ V_{M'}^*) ⊗ V^*` are equal when their coordinates `r (s a + m) + l`
are. -/
theorem kap_ext {K : Type*} [Zero K] {v w : Fin (J).D → K}
    (h : ∀ (a : Fin I.D) (m : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)))
      (l : Fin (rk I.base.p I.base.Q)),
      vv v (rk I.base.p I.base.Q *
        (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m) + l) =
        vv w (rk I.base.p I.base.Q * (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) * a + m) +
          l)) : v = w := by
  funext k
  have hk := lt_of_lt_of_eq k.2 (kapInst_D' hI (memb := memb) (M := M))
  have hr : 0 < rk I.base.p I.base.Q := by
    rcases Nat.eq_zero_or_pos (rk I.base.p I.base.Q) with h0 | h0
    · rw [h0, Nat.mul_zero] at hk; omega
    · exact h0
  have hs : 0 < rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) := by
    rcases Nat.eq_zero_or_pos (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) with h0 | h0
    · rw [h0, Nat.mul_zero, Nat.zero_mul] at hk; omega
    · exact h0
  have ha : k / rk I.base.p I.base.Q / rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) < I.D := by
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]
    calc (k : ℕ) < I.D * rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) *
          rk I.base.p I.base.Q := hk
      _ = I.D * (rk I.base.p I.base.Q * rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) := by
          ring
  have e := h ⟨_, ha⟩ ⟨_, Nat.mod_lt (k / rk I.base.p I.base.Q) hs⟩ ⟨_, Nat.mod_lt k hr⟩
  have hkeq : rk I.base.p I.base.Q * (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) *
      (k / rk I.base.p I.base.Q / rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) +
      k / rk I.base.p I.base.Q % rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) +
      k % rk I.base.p I.base.Q = k := by
    rw [Nat.div_add_mod, Nat.div_add_mod]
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

/-- **`κ_f` through the dual elements** (`group:degree-two`): for an inflated cocycle,
`κ_f(u, c) = Σ_{l, m} h_l(u) χ_m(c) κ_f(s_l, c_m)` for `c ∈ M'`. -/
theorem kapF_expand {f : I.Cochain hQ} (hf : f ∈ infl I hQ M)
    (hc : f ∈ cocyc I hQ ρ) (u c : TableGroup I.base.Q) (hcK : (letI := hQ.group; c ∈ K')) :
    kapF I hQ f u c = ∑ l, ∑ m, (coordFun I.base.p I.base.Q u l *
      coordFunK I.base.p I.base.Q (nextL I.base.Q I.base.p M) c m) •
        kapF I hQ f (sElt hQ l) (sEltK hQ hKl' m) := by
  have hcM : c.1 ∈ nextL I.base.Q I.base.p M := (hKl' c).2 hcK
  rw [isAddHom_expand (p := I.base.p) hQ (g := fun u => kapF I hQ f u c)
    (fun a b => kapF_mul_left hI hj htriv hA hM hf hc a b hcM) u]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [isAddHomK_expand (p := I.base.p) hQ hKl' (g := fun c => kapF I hQ f (sElt hQ l) c)
    (fun a ha b hb => kapF_mul_right hI hj htriv hA hM hf hc _ ((hKl' a).2 ha) ((hKl' b).2 hb))
    hcK, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [smul_smul]

omit htriv hM hA in
theorem kapLam_eq_of_kapL {f g : I.Cochain hQ}
    (h : kapL I hQ (nextL I.base.Q I.base.p M) f = kapL I hQ (nextL I.base.Q I.base.p M) g) :
    kapLam memb I hI hQ M f = kapLam memb I hI hQ M g := by
  refine kap_ext hI (fun a m l => ?_)
  rw [lamS_kap hI hj hKl', lamS_kap hI hj hKl']
  have hm := (hKl' (sEltK hQ hKl' m)).2 (sEltK_mem hQ hKl' m)
  have := congrFun (congrFun h (sElt hQ l)) (sEltK hQ hKl' m)
  simp only [kapL, LinearMap.coe_mk, AddHom.coe_mk, hm, ↓reduceIte] at this
  exact congrFun this a

theorem kapL_eq_zero {f : I.Cochain hQ} (hf : f ∈ infl I hQ M) (hc : f ∈ cocyc I hQ ρ)
    (h0 : kapLam memb I hI hQ M f = 0) : kapL I hQ (nextL I.base.Q I.base.p M) f = 0 := by
  funext u c
  simp only [kapL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
  split_ifs with hcM
  · rw [kapF_expand hI hj htriv hM hA hKl' hf hc u c ((hKl' c).1 hcM)]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => ?_
    have hz : kapF I hQ f (sElt hQ l) (sEltK hQ hKl' m) = 0 := by
      funext a
      have := lamS_kap hI hj hKl' (memb := memb) f a m l
      rw [h0] at this
      simp only [vv, Pi.zero_apply] at this
      rw [← this]
      split_ifs <;> rfl
    rw [hz, smul_zero]
  · rfl

/-- **The transporter identity through `κ`, in coordinates** (`group:degree-two`): for `f ∈ N`
inflated from `R/M`, `f` lies in `lvU (lev1 M M')` exactly when `Λ f ∈ Λ(P ∩ infl M)`. -/
theorem kap_hgrade (f : I.Cochain hQ) (hfNX : f ∈ I.Nsp hQ ρ ⊓ infl I hQ M) :
    f ∈ lvU I hQ ρ (lev1 I hQ ρ M (nextL I.base.Q I.base.p M)) ↔
      kapLam memb I hI hQ M f ∈ (I.Psp hQ ρ ⊓ infl I hQ M).map (kapLam memb I hI hQ M) := by
  have hPN := (hI.subquotient ρ α β hA).2.1
  rw [kap_grade hPN _ hfNX.1 hfNX.2]
  constructor
  · rintro ⟨g, hg, hgf⟩
    exact ⟨g, hg, kapLam_eq_of_kapL hI hj hKl' hgf⟩
  · rintro ⟨g, hg, hgf⟩
    refine ⟨g, hg, ?_⟩
    have hd : kapLam memb I hI hQ M (g - f) = 0 := by rw [map_sub, hgf, sub_self]
    have hdX : g - f ∈ infl I hQ M := sub_mem hg.2 hfNX.2
    have hdc : g - f ∈ cocyc I hQ ρ :=
      sub_mem (Nsp_le_cocyc hI hj htriv hA (hPN hg.1)) (Nsp_le_cocyc hI hj htriv hA hfNX.1)
    have := kapL_eq_zero hI hj htriv hM hA hKl' hdX hdc hd
    rw [map_sub, sub_eq_zero] at this
    exact this

end Grade

/-! ### The representations -/

section Rep

variable {memb : PermGrp × List ℕ → Option SLP} {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2)
  {M : List ℕ} {hQ : IsGroupTable I.base.Q} [Fact I.base.p.Prime]
  (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))
  (β : I.base.Γ →* TableAut hQ)
  {K' : letI := hQ.group; Subgroup (TableGroup I.base.Q)}
  (hKl' : ∀ x : TableGroup I.base.Q, x.1 ∈ nextL I.base.Q I.base.p M ↔ x ∈ K')
  (hβK' : ∀ g, letI := hQ.group; ∀ x ∈ K', β g x ∈ K')

include hI hj in
omit [Fact I.base.p.Prime] in
theorem kd0 : I.d 0 = (kapInst memb (I, M)).d 0 := by
  rw [kapInst_d0, gD_eq_d0 hI hj]

/-- The representations of the instance: `α_0`, the action on `V_{M'}` and the action
on `V_R`, through `β`. -/
noncomputable def kRep (i : ℕ) : (kapInst memb (I, M)).H →*
    Matrix (Fin ((kapInst memb (I, M)).d i)) (Fin ((kapInst memb (I, M)).d i)) (ZMod I.base.p) :=
  if h : i = 0 then H1Triv.reindexHom (by subst h; exact kd0 hI hj) (α 0)
  else if h' : i = 1 then
    H1Triv.reindexHom (by subst h'; rfl) (repVHomK (p := I.base.p) hQ hKl' β hβK')
  else if h'' : i = 2 then H1Triv.reindexHom (by subst h''; rfl) (repVHom (p := I.base.p) hQ β)
  else 1

theorem kRep_zero : kRep hI hj α β hKl' hβK' (memb := memb) 0 =
    H1Triv.reindexHom (kd0 hI hj) (α 0) := by
  simp only [kRep, ↓reduceDIte]
  rfl

theorem kRep_one : kRep hI hj α β hKl' hβK' (memb := memb) 1 =
    H1Triv.reindexHom (kapInst_d1 memb I M).symm (repVHomK (p := I.base.p) hQ hKl' β hβK') := by
  simp only [kRep, one_ne_zero, ↓reduceDIte]
  rfl

theorem kRep_two : kRep hI hj α β hKl' hβK' (memb := memb) 2 =
    H1Triv.reindexHom (kapInst_d2 memb I M).symm (repVHom (p := I.base.p) hQ β) := by
  simp only [kRep, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceDIte]
  rfl

/-- The representations take the listed values on the generators. -/
theorem kRep_repOK {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))} (hA : I.ActionsOK hQ ρ α β) :
    (kapInst memb (I, M)).RepOK (decFp I.base.p) (kRep hI hj α β hKl' hβK') := by
  intro i hi r hr σ hσ
  have hr' : r < I.base.Γgens.length := hr
  have hget : ∀ (F : List FMat → Matrix (Fin ((kapInst memb (I, M)).d i))
      (Fin ((kapInst memb (I, M)).d i)) (ZMod I.base.p)),
      ((kapInst memb (I, M)).reps.map F).getD r 1 = F (kapRepsAt I M r) := by
    intro F
    show (((List.range I.base.Γgens.length).map (kapRepsAt I M)).map F).getD r 1 = _
    rw [List.getD_eq_getElem _ _ (by simpa using hr')]
    simp
  rw [hget]
  have hi3 : i < 3 := hi
  interval_cases i
  · rw [kRep_zero]
    erw [H1Triv.reindexHom_apply]
    have hd : 0 < I.dims.length := by rw [(hI.single hj).2.1]; omega
    exact (decMat_matD (kd0 hI hj) I.alphaΓ r (hA.2.1 0 hd r hr' σ hσ)).symm
  · rw [kRep_one]
    erw [H1Triv.reindexHom_apply]
    show _ = decMat (decFp I.base.p) (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))
      (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))
      (repV I.base.p (hsC I M) (dualElts I.base.p I.base.Q.length (hsC I M))
        (I.base.βgens.getD r []))
    rw [decMat_repVK hQ hKl' (hA.2.2.1 r hr' σ hσ)]
    rfl
  · rw [kRep_two]
    erw [H1Triv.reindexHom_apply]
    show _ = decMat (decFp I.base.p) (rk I.base.p I.base.Q) (rk I.base.p I.base.Q)
      (repV I.base.p (hsV I) (dualElts I.base.p I.base.Q.length (hsV I)) (I.base.βgens.getD r []))
    rw [decMat_repV hQ (hA.2.2.1 r hr' σ hσ)]
    rfl

end Rep

/-! ### Equivariance -/

section Equiv

variable {memb : PermGrp × List ℕ → Option SLP} {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2)
  (htriv : I.TrivialCoeff) {M : List ℕ} (hM : CharL I.base.Q M) {hQ : IsGroupTable I.base.Q}
  [Fact I.base.p.Prime]
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β)
  {K' : letI := hQ.group; Subgroup (TableGroup I.base.Q)}
  (hKl' : ∀ x : TableGroup I.base.Q, x.1 ∈ nextL I.base.Q I.base.p M ↔ x ∈ K')
  (hβK' : ∀ g, letI := hQ.group; ∀ x ∈ K', β g x ∈ K')

set_option quotPrecheck false in
local notation "J" => kapInst memb (I, M)

include hI hj in
/-- **The action of the instance, slice by slice**: slice `(l, m)` of `L'_g v` is
`Σ_{l', m'} ρ_V(g⁻¹)_{l' l} ρ_C(g⁻¹)_{m' m} α_g (slice (l', m') v)`. -/
theorem slice2_L (g : I.base.Γ) (v : Fin (J).D → ZMod I.base.p) (l : Fin (rk I.base.p I.base.Q))
    (m : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M))) :
    slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D
      (slice (rk I.base.p I.base.Q) (shapeDim (J).d kapZ2)
        ((J).L (kRep hI hj α β hKl' hβK') g *ᵥ v) l) m =
      ∑ l' : Fin (rk I.base.p I.base.Q),
        ∑ m' : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)),
        (repVHom (p := I.base.p) hQ β g⁻¹ l' l * repVHomK (p := I.base.p) hQ hKl' β hβK' g⁻¹ m' m) •
          (I.LΓ α g *ᵥ slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D
            (slice (rk I.base.p I.base.Q) (shapeDim (J).d kapZ2) v l') m') := by
  have outer := slice_mulVec_append' (J).field.p (J).d (J).d
    (fun i => kRep hI hj α β hKl' hβK' i g) (fun i => kRep hI hj α β hKl' hβK' i g) kapZ2
    (J).shape ⟨2, true, 0⟩ (rk I.base.p I.base.Q) (kapShape_eq memb I M) rfl
    (fun c _ f _ => ⟨rfl, by simp⟩) v l l.2
  have hL : (J).L (kRep hI hj α β hKl' hβK') g =
      shapeMat (J).field.p (J).d (fun i => kRep hI hj α β hKl' hβK' i g) (J).shape := rfl
  rw [hL]
  erw [outer]
  rw [slice_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [slice_smul]
  have hZ : ∀ c ∈ I.shape, ∀ f ∈ c, ∃ h : I.d f.idx = (J).d f.idx,
      kRep hI hj α β hKl' hβK' f.idx g = reindex (finCongr h) (finCongr h) (α f.idx g) := by
    intro c hc f hf
    rw [shape_eq hI hj, List.mem_singleton] at hc
    subst hc
    rw [List.mem_singleton] at hf
    subst hf
    exact ⟨kd0 hI hj, by rw [kRep_zero]; rfl⟩
  have inner : slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D
      (shapeMat (J).field.p (J).d (fun i => kRep hI hj α β hKl' hβK' i g) kapZ2 *ᵥ
        slice (rk I.base.p I.base.Q) (shapeDim (J).d kapZ2) v l') m =
      ∑ m' : Fin (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)),
        mv (factorMat (J).field.p (J).d (fun i => kRep hI hj α β hKl' hβK' i g) ⟨1, true, 0⟩) m m' •
          (I.LΓ α g *ᵥ slice (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) I.D
            (slice (rk I.base.p I.base.Q) (shapeDim (J).d kapZ2) v l') m') :=
    slice_mulVec_append' (J).field.p I.d (J).d (fun k => α k g)
      (fun i => kRep hI hj α β hKl' hβK' i g) I.shape kapZ2 ⟨1, true, 0⟩
      (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) (by rw [shape_eq hI hj]; rfl) rfl hZ
      (slice (rk I.base.p I.base.Q) (shapeDim (J).d kapZ2) v l') m m.2
  erw [inner]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [smul_smul, mv_dual_hom (J).field.p (J).d (fun i => kRep hI hj α β hKl' hβK' i g) 2
      (rk I.base.p I.base.Q) (kapInst_d2 memb I M).symm (repVHom (p := I.base.p) hQ β) g
      (by rw [kRep_two]; rfl) l l' l.2 l'.2,
    mv_dual_hom (J).field.p (J).d (fun i => kRep hI hj α β hKl' hβK' i g) 1
      (rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)) (kapInst_d1 memb I M).symm
      (repVHomK (p := I.base.p) hQ hKl' β hβK') g (by rw [kRep_one]; rfl) m m' m.2 m'.2]

include hI hj htriv hM hA in
/-- **`κ` is equivariant** (`group:degree-two`), in the coordinates of the instance. -/
theorem kap_equiv (g : I.base.Γ) (f : I.Cochain hQ) (hfNX : f ∈ I.Nsp hQ ρ ⊓ infl I hQ M) :
    kapLam memb I hI hQ M (I.act hQ α β g f) =
      (J).L (kRep hI hj α β hKl' hβK') g *ᵥ kapLam memb I hI hQ M f := by
  let _ := hQ.group
  have hc := Nsp_le_cocyc hI hj htriv hA hfNX.1
  refine kap_ext hI (fun a m l => ?_)
  rw [lamS_kap hI hj hKl', kapF_act, vv_slice2 hI, slice2_L hI hj hKl' hβK']
  have hcK : (β g)⁻¹ (sEltK hQ hKl' m) ∈ K' := by
    rw [show (β g)⁻¹ = β g⁻¹ from (map_inv β g).symm]
    exact hβK' g⁻¹ _ (sEltK_mem hQ hKl' m)
  rw [kapF_expand hI hj htriv hM hA hKl' hfNX.2 hc _ _ hcK]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply,
    slice2_kap hI hj hKl', H1Triv.coordFun_inv_sElt hQ, coordFunK_inv_sEltK hQ hKl' β hβK']

end Equiv

/-! ### Correctness -/

section Main

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {I : CohomTransInst}
  (hI : I.Valid) (hj : I.j = 2) (htriv : I.TrivialCoeff) {M : List ℕ} (hM : CharL I.base.Q M)
include hmemb hI hj htriv hM

/-- **The instance of the grade through `κ`, for given action data**: it is valid, and its
complete answers are complete answers for the transporter modulo `lev1 M M'`. -/
theorem kapInst_at (hfull : Full I M false) (hQ : IsGroupTable I.base.Q)
    {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
    {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
    {β : I.base.Γ →* TableAut hQ} (hA : I.ActionsOK hQ ρ α β) {ch : I.base.Γ → I.Cochain hQ}
    (hch : I.CocycleOK hQ ρ α β ch) :
    (kapInst memb (I, M)).ValidOver (decFp I.base.p) 3 ∧
      ∀ out, (kapInst memb (I, M)).SpecFp out →
        TransOutSpec I.base.Γ (TLs I hQ ρ α β ch M true) out := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  let _ := hQ.group
  obtain ⟨K0, hK0n, hK0φ, hMK⟩ := hM hQ
  have hKl' : ∀ x : TableGroup I.base.Q, x.1 ∈ nextL I.base.Q I.base.p M ↔
      x ∈ nextSub I.base.p K0 := fun x => by
    rw [nextL_eq hQ I.base.p K0 hMK, val_mem_subList]
    rfl
  have hβK' : ∀ g, ∀ x ∈ nextSub I.base.p K0, β g x ∈ nextSub I.base.p K0 :=
    fun g x hx => (nextSub_char (β g) (hK0φ (β g)) x).2 hx
  have hZ : ∀ (S : List FVec) (T : Submodule (ZMod I.base.p) (I.Cochain hQ)),
      (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D) S).map (cE hI hQ).toLinearMap = T →
      (spanVecs (decFp I.base.p) (I.base.Q.length ^ I.j * I.D)
        (preimSpan I.base.p (gL I * gL I * gD I) (gL I * gD I) S
          (inflEqs I.base.p I.base.Q.length (gL I) (gD I) I.base.Q M) [])).map
        (cE hI hQ).toLinearMap = T ⊓ infl I hQ M := by
    intro S T hST
    rw [gL_eq hI, gD_eq hI, map_preimSpan_nil hI S _ _ (inflEqs_ker hI hj hMK), hST]
  have hZN := hZ _ _ (span_gNG hmemb hI hA)
  have hZP := hZ _ _ (span_gPG hmemb hI hA)
  have hXact : ∀ g : I.base.Γ, ∀ f ∈ infl I hQ M, I.act hQ α β g f ∈ infl I hQ M :=
    fun g f hf => infl_act hM g hf
  have hfx : FullX I hQ ρ α β ch (infl I hQ M) := by
    intro g
    obtain ⟨g', hg', hmem⟩ := hfull hQ ρ α β hA ch hch g.1 g.2
    rw [show g' = g from Subtype.ext hg'] at hmem
    have e : lvU I hQ ρ (levS I hQ ρ M false) = (I.Nsp hQ ρ ⊓ infl I hQ M) ⊔ I.Psp hQ ρ := by
      simp only [levS, Bool.false_eq_true, ↓reduceIte, lev0]
      exact lvU_sup_trivial _
    rw [← e]
    exact hmem
  have hρ' := kRep_repOK hI hj α β hKl' hβK' hA (memb := memb)
  have hequiv : EquivX hI (infl I hQ M) (kRep hI hj α β hKl' hβK') (ρ := ρ) (α := α) (β := β)
      (memb := memb) (ZN := kapZN memb I M) (ZP := kapZP memb I M) :=
    fun g f hf => kap_equiv hI hj htriv hM hA hKl' hβK' g f hf
  have hD' := kapInst_D memb I M
  refine ⟨gInst_validOver hmemb hI hA (infl I hQ M) (kRep hI hj α β hKl' hβK') hD' ?_ ?_ ?_ ?_ ?_
    hZN hZP hXact hρ' hequiv hch hfx, fun out hout => ?_⟩
  · intro c hc f hf
    simp only [kapShape, List.mem_singleton] at hc
    subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp
  · decide
  · simp
  · intro row hrow
    simp only [List.mem_map, List.mem_range] at hrow
    obtain ⟨g, -, rfl⟩ := hrow
    refine ⟨rfl, fun i hi => ?_⟩
    have hi3 : i < 3 := hi
    interval_cases i
    · exact wf_matD _ _ _
    · exact wf_repV _ _ _
    · exact wf_repV _ _ _
  · show I.base.p ^ (gD I + ((hsC I M).length + ((hsV I).length + 0))) ≤
      I.budget * I.base.Q.length * I.base.Q.length
    rw [add_zero, pow_add, pow_add, ← mul_assoc]
    refine Nat.mul_le_mul (Nat.mul_le_mul ?_ (pow_rkK_le hQ hKl')) (pow_rk_le hQ)
    rw [gD_eq_d0 hI hj, ← dims_sum hI hj]
    exact hI.budget
  · have := gInst_spec hmemb hI hA (infl I hQ M) (kRep hI hj α β hKl' hβK') hD' hZN hZP hXact hρ'
      hequiv hch hfx (lvU I hQ ρ (lev1 I hQ ρ M (nextL I.base.Q I.base.p M))) (P_le_lvU _)
      (fun f hf => kap_hgrade hI hj htriv hM hA hKl' f hf) hout
    exact this

/-- **The grade through `κ`** (`group:degree-two`): the instance satisfies
`def:QTMT-deg3`, and its complete answers are complete answers for the transporter modulo
`lev1 M M'` (`LSpec I M true`). -/
theorem kapInst_correct (hfull : Full I M false) :
    ThreeTensor.def_QTMT_deg3 (kapInst memb (I, M)) ∧
      ∀ out, (kapInst memb (I, M)).SpecFp out → LSpec I M true out := by
  obtain ⟨ρ, α, β, hA⟩ := hI.actions
  obtain ⟨ch, hch⟩ := (hI.subquotient ρ α β hA).2.2.2.2.1
  refine ⟨⟨hI.base.prime, rfl,
    (kapInst_at hmemb hI hj htriv hM hfull hI.base.table hA hch).1⟩, ?_⟩
  intro out hout hQ ρ' α' β' hA' ch' hch'
  exact (kapInst_at hmemb hI hj htriv hM hfull hQ hA' hch').2 out hout

end Main

end GroupIso.GroupIsoSec.CohomAlg6
