import GroupIso.GroupIsoSec.CohomTransport

/-!
# The argument dimensions of the cubic calls of `group:h1-transport` and `group:h2-transport`

The call-bound clauses of `group:h1-transport` ("Its terminal cubic
transporter calls have total argument dimension at most `C(d + log_p n)`, for an absolute
constant `C`") and `group:h2-transport` ("The algorithm makes polynomially
many cubic transporter calls, each with total argument dimension `O(d + log_p n)`"), with the
cost paragraph of the proof (`group:cost`).

These clauses describe the execution of the algorithms. Their mathematical core is the dimension
count of the degree-3 instances (`def:QTMT-deg3`) that the algorithms pass to `thm:deg3`, which
are constructed explicitly in `GroupIsoSec/CohomTransport/`:

* degree one (`group:degree-one`): `CohomAlg.H1Triv.inst I` on `Z_B ⊗ V_R^*`; its arguments are
  those of the instance followed by `V_R`, of dimension `rk p R ≤ log_p |R|`
  (`h1_call_dims`). The instances `I` are the coefficient grades of the restriction to a Sylow
  subgroup `S`, whose table group is `R = S` with `|S| ≤ n`, and whose arguments are the original
  arguments of `B` (counted once): so the total argument dimension is at most `d + log_p n`
  (`C = 1`).
* degree two (`group:degree-two`, `group:cost`): the grade through `κ`, `CohomAlg6.kapInst`, on
  `(D ⊗ V_{M'}^*) ⊗ V_R^*` with arguments `D, V_{M'}, V_R`, and the grade through `λ`,
  `CohomAlg6.lamInst`, on `D ⊗ V_{M'}^*` (`h2_call_dims`). Here `d = dim D` and
  `p^{dim V_{M'}}, p^{dim V_R} ≤ |R|`, so each call has total argument dimension at most
  `d + 2 log_p |R| ≤ d + 2 log_p n` (the paper's `d + dim V_R + dim C ≤ d + 2 log_p n`; the
  formalization uses `V_{M'}` in place of `C = M'/M`, see the module docstring of
  `Deg2Triv/KapInst.lean`).

The number of calls (at most `n` Sylow cosets, `dim B` coefficient grades, `1 + log_p |S|` group
levels and two calls per level, `group:cost`) is a property of the execution and is not
stated; the time bound it serves is the stated and proved `ComputableInPolyTime` of
`group_h1_transport` and `group_h2_transport`.

Not numbered environments; all proved.
-/

namespace GroupIso.GroupIsoSec

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg3 GroupIso.GroupIsoSec.CohomAlg4
  GroupIso.GroupIsoSec.CohomAlg5 GroupIso.GroupIsoSec.CohomAlg6 GroupIso.Layer
  GroupIso.CayleyTable

/-- **The terminal cubic call in degree one** (`group:degree-one`, `group:cost`): the degree-3
instance `H1Triv.inst I` on `Z_B ⊗ V_R^*` has the arguments of `I` and one more argument `V_R` of
dimension `rk p R` with `p^{rk p R} ≤ |R|`. So its total argument dimension is at most
`Σ dims + log_p |R|`. -/
theorem h1_call_dims (I : CohomTransInst) (hQ : IsGroupTable I.base.Q) (hp : I.base.p.Prime) :
    (H1Triv.inst I).dims.sum = I.dims.sum + rk I.base.p I.base.Q ∧
    I.base.p ^ rk I.base.p I.base.Q ≤ I.base.Q.length ∧
    (H1Triv.inst I).dims.sum ≤ I.dims.sum + Nat.log I.base.p I.base.Q.length := by
  have : Fact I.base.p.Prime := ⟨hp⟩
  have h1 : (H1Triv.inst I).dims.sum = I.dims.sum + rk I.base.p I.base.Q := by
    rw [H1Triv.inst_dims, List.sum_append, List.sum_singleton]
  have h2 : I.base.p ^ rk I.base.p I.base.Q ≤ I.base.Q.length := pow_rk_le hQ
  refine ⟨h1, h2, ?_⟩
  rw [h1]
  exact Nat.add_le_add_left (Nat.le_log_of_pow_le hp.one_lt h2) _

/-- **The terminal cubic calls in degree one, along the reductions** (`group:h1-transport`, `group:cost`): the degree-one instances passed to `thm:deg3` are `H1Triv.inst K` for the
grade instances `K = gradeOne memb (sylowRes memb (J, S)) i a hs` of the restriction of `J` to a
subgroup listed by `S` (the witnesses of `CohomAlg2.gradeInst_exists` and
`CohomAlg2.sylowRestrict_exists`). These keep the original arguments of `B` (counted once) and
pass to a table group of order at most `n = |Q|`, so the total argument dimension of the call is
at most `d + log_p n` with `d = Σ dims`: the bound `C (d + log_p n)` holds with `C = 1`. -/
theorem h1_call_dims_reductions (memb : PermGrp × List ℕ → Option SLP) (J : CohomTransInst)
    (S : List ℕ) (i : ℕ) (a : List ℕ) (hs : List (List ℕ))
    (hQS : IsGroupTable (sylowRes memb (J, S)).base.Q) (hp : J.base.p.Prime) :
    (gradeOne memb (sylowRes memb (J, S)) i a hs).dims = J.dims ∧
    (gradeOne memb (sylowRes memb (J, S)) i a hs).base.Q.length ≤ J.base.Q.length ∧
    (H1Triv.inst (gradeOne memb (sylowRes memb (J, S)) i a hs)).dims.sum ≤
      J.dims.sum + Nat.log J.base.p J.base.Q.length := by
  have hlen : (gradeOne memb (sylowRes memb (J, S)) i a hs).base.Q.length ≤ J.base.Q.length := by
    change (subTable J.base.Q (subL J.base.Q.length S)).length ≤ J.base.Q.length
    simp only [subTable, List.length_map, subL]
    exact (List.length_filter_le _ _).trans (List.length_range).le
  refine ⟨rfl, hlen, ?_⟩
  have h := (h1_call_dims (gradeOne memb (sylowRes memb (J, S)) i a hs) hQS hp).2.2
  refine h.trans (Nat.add_le_add (le_of_eq rfl) (Nat.log_mono_right hlen))

/-- **The cubic calls in degree two** (`group:degree-two`, `group:cost`): for a valid instance of
degree two with table group `R` and a characteristic subgroup `M` of `R` listed by `M` (the
current level), the grade instances through `κ` and `λ` have arguments `D, V_{M'}, V_R` and
`D, V_{M'}` with `dim D = d = Σ dims` and `p^{dim V_{M'}}, p^{dim V_R} ≤ |R|`. So their total
argument dimensions are at most `d + 2 log_p |R|` and `d + log_p |R|`. -/
theorem h2_call_dims (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (M : List ℕ)
    (hI : I.Valid) (hj : I.j = 2) (hM : CharL I.base.Q M) :
    (kapInst memb (I, M)).dims =
        [I.dims.sum, rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M), rk I.base.p I.base.Q] ∧
    (lamInst memb (I, M)).dims =
        [I.dims.sum, rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)] ∧
    I.base.p ^ rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) ≤ I.base.Q.length ∧
    I.base.p ^ rk I.base.p I.base.Q ≤ I.base.Q.length ∧
    (kapInst memb (I, M)).dims.sum ≤ I.dims.sum + 2 * Nat.log I.base.p I.base.Q.length ∧
    (lamInst memb (I, M)).dims.sum ≤ I.dims.sum + Nat.log I.base.p I.base.Q.length := by
  have hp := hI.base.prime
  have : Fact I.base.p.Prime := ⟨hp⟩
  have hQ := hI.base.table
  let _ := hQ.group
  have hgD : gD I = I.dims.sum := by rw [gD_eq_d0 hI hj, dims_sum hI hj]
  obtain ⟨K0, hK0n, -, hMK⟩ := hM hQ
  have hKl' : ∀ x : TableGroup I.base.Q, x.1 ∈ nextL I.base.Q I.base.p M ↔
      x ∈ nextSub I.base.p K0 := fun x => by
    rw [nextL_eq hQ I.base.p K0 hMK, val_mem_subList]
    rfl
  have hK : I.base.p ^ rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M) ≤ I.base.Q.length :=
    pow_rkK_le hQ hKl'
  have hV : I.base.p ^ rk I.base.p I.base.Q ≤ I.base.Q.length := pow_rk_le hQ
  have hdk : (kapInst memb (I, M)).dims =
      [I.dims.sum, rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M), rk I.base.p I.base.Q] := by
    rw [← hgD]; rfl
  have hdl : (lamInst memb (I, M)).dims =
      [I.dims.sum, rkK I.base.p I.base.Q (nextL I.base.Q I.base.p M)] := by
    rw [← hgD]; rfl
  have lK := Nat.le_log_of_pow_le hp.one_lt hK
  have lV := Nat.le_log_of_pow_le hp.one_lt hV
  refine ⟨hdk, hdl, hK, hV, ?_, ?_⟩
  · rw [hdk]; simp only [List.sum_cons, List.sum_nil]; omega
  · rw [hdl]; simp only [List.sum_cons, List.sum_nil]; omega

end GroupIso.GroupIsoSec
