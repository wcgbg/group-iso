import GroupIso.GroupIsoSec.CallDims

/-!
# The cubic calls of `group:h2-transport`, measured in the original instance

`group:h2-transport` ("The algorithm makes polynomially many cubic
transporter calls, each with total argument dimension `O(d + log_p n)`"), with the cost paragraph
of the proof, `group:cost` ("For second cohomology, a cubic call uses at most
`d + dim V_R + dim C ≤ d + 2 log_p n` argument dimensions").

`h2_call_dims` (`GroupIsoSec/CallDims.lean`) bounds the argument dimensions of the two grade
instances `kapInst`, `lamInst` by those of the degree-two instance with trivial coefficients at
the current level. That instance is not the original input: the proof of `group:h2-transport`
first restricts to a Sylow subgroup `S` (`CohomAlg2.sylowRes`), then passes to one coefficient
grade `D_i = B_i/B_{i-1}` (`CohomAlg3.gradeTwo`), and then, inside the loop over the levels `M`,
to the coset `a ⟨hs⟩` found so far (`CohomAlg2.cosetInst`). `h2_call_dims_reductions` follows
this chain back to the original instance `J`: every cubic call of the loop, on the coset instance
of a grade instance of a Sylow restriction of `J`, has total argument dimension at most
`d + 2 log_p n` (through `κ`) and `d + log_p n` (through `λ`), where `d = dim B = Σ dims` and
`n = |Q|` are the parameters of `J`, and its table group has order at most `n`.

* `gD_sylowRes_le`: the coefficient dimension of a Sylow restriction is at most `dim B`.
* `gD_gradeTwo_le`: the dimension of a grade `D_i` is at most the coefficient dimension.
* `h2_call_dims_reductions`: the bound for the calls of the run.

The number of calls is a property of the execution (`group:cost`: at most `n` Sylow cosets,
`dim B` coefficient grades, and at most `2 |R| + 1` rounds of the loop `CohomAlg4.dAlg`, each with
one cubic call); the time bound it serves is the proved `ComputableInPolyTime` of
`group_h2_transport`.
-/

namespace GroupIso.GroupIsoSec.F4Transp

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.CohomAlg3
  GroupIso.GroupIsoSec.CohomAlg4 GroupIso.GroupIsoSec.CohomAlg5 GroupIso.GroupIsoSec.CohomAlg6
  GroupIso.Layer GroupIso.CayleyTable

/-- The coefficient dimension of a Sylow restriction is at most that of the instance. -/
theorem gD_sylowRes_le (memb : PermGrp × List ℕ → Option SLP) (J : CohomTransInst)
    (S : List ℕ) (hJ : J.Valid) : gD (sylowRes memb (J, S)) ≤ J.D := by
  have h := hJ.cochains_wf J.x (by simp)
  show H1Triv.dimZ (resC J.base.Q.length (subL J.base.Q.length S) J.j J.x) ≤ J.D
  unfold H1Triv.dimZ resC
  rcases Nat.eq_zero_or_pos (resLen (subL J.base.Q.length S).length J.j) with h0 | hpos
  · rw [h0]; simp
  · rw [List.getD_eq_getElem _ _ (by simpa using hpos), List.getElem_map, List.getElem_range]
    rcases lt_or_ge (resIdx J.base.Q.length (subL J.base.Q.length S) J.j 0) J.x.length with
      hlt | hge
    · rw [List.getD_eq_getElem _ _ hlt]
      exact le_of_eq (h.2 _ (List.getElem_mem hlt)).1
    · rw [List.getD_eq_default _ _ hge]; simp

/-- The dimension of a coefficient grade `D_i` is at most the coefficient dimension. -/
theorem gD_gradeTwo_le (memb : PermGrp × List ℕ → Option SLP) (I : CohomTransInst) (i : ℕ)
    (a : List ℕ) (hs : List (List ℕ)) (hp : I.base.p.Prime) :
    gD (gradeTwo memb I i a hs) ≤ gD I := by
  have : Fact I.base.p.Prime := ⟨hp⟩
  have h1 : gD (gradeTwo memb I i a hs) ≤ gS memb I i := by
    show H1Triv.dimZ (cochZeroP I.base.p (gS memb I i) (gL I)) ≤ gS memb I i
    unfold H1Triv.dimZ cochZeroP
    rcases Nat.eq_zero_or_pos (gL I) with h0 | hpos
    · rw [h0]; simp
    · rw [List.getD_eq_getElem _ _ (by simpa using hpos), List.getElem_map]
      simp [normVecP]
  have h2 : gS memb I i ≤ (gE memb I i).length := Nat.sub_le _ _
  have h3 : (gE memb I i).length ≤ gD I := by
    have h := (FpLA.spanBasis_linearIndependent (p := I.base.p) (gD I)
      (gBi memb I (i - 1) ++ gBi memb I i)).fintype_card_le_finrank
    simpa [gE] using h
  omega

/-- **The cubic calls of `group:h2-transport`, measured in the original instance** (`group:h2-transport`, `group:cost`). Let `J` be a valid instance of degree two (`d = dim B = Σ dims`,
`n = |Q|`), `S` a list whose restriction `sylowRes memb (J, S)` has a group table (the Sylow
subgroup), `gradeTwo … i a hs` a coefficient grade of that restriction, `C` its coset instance on
`a' ⟨hs'⟩`, and `M` a characteristic subgroup of the table group of `C` (the current level of the
loop `CohomAlg4.dAlg`, which keeps `M` characteristic, `CohomAlg4.DInv`). Then the table group of
`C` has order at most `n`, and the two cubic calls of the level, `kapInst memb (C, M)` (through
`κ`) and `lamInst memb (C, M)` (through `λ`), have total argument dimension at most
`d + 2 log_p n` and `d + log_p n`. -/
theorem h2_call_dims_reductions (memb : PermGrp × List ℕ → Option SLP) (J : CohomTransInst)
    (S : List ℕ) (i : ℕ) (a : List ℕ) (hs : List (List ℕ)) (a' : List ℕ) (hs' : List (List ℕ))
    (M : List ℕ) (hJ : J.Valid) (hj : J.j = 2)
    (hQS : IsGroupTable (sylowRes memb (J, S)).base.Q)
    (hM : CharL (sylowRes memb (J, S)).base.Q M) :
    (cosetInst memb (gradeTwo memb (sylowRes memb (J, S)) i a hs) hs' a').base.Q.length ≤
        J.base.Q.length ∧
      (kapInst memb (cosetInst memb (gradeTwo memb (sylowRes memb (J, S)) i a hs) hs' a',
          M)).dims.sum ≤ J.dims.sum + 2 * Nat.log J.base.p J.base.Q.length ∧
      (lamInst memb (cosetInst memb (gradeTwo memb (sylowRes memb (J, S)) i a hs) hs' a',
          M)).dims.sum ≤ J.dims.sum + Nat.log J.base.p J.base.Q.length := by
  set C := cosetInst memb (gradeTwo memb (sylowRes memb (J, S)) i a hs) hs' a' with hC
  have hp : J.base.p.Prime := hJ.base.prime
  have : Fact J.base.p.Prime := ⟨hp⟩
  have hQ : C.base.Q = (sylowRes memb (J, S)).base.Q := rfl
  have hpC : C.base.p = J.base.p := rfl
  have hlen : C.base.Q.length ≤ J.base.Q.length := by
    rw [hQ]
    change (subTable J.base.Q (subL J.base.Q.length S)).length ≤ J.base.Q.length
    rw [length_subTable]
    exact length_subL_le _ _
  -- the coefficient dimension
  have hgD : gD C ≤ J.dims.sum := by
    have e1 : gD C = gD (gradeTwo memb (sylowRes memb (J, S)) i a hs) := rfl
    rw [e1, dims_sum hJ hj, d0_eq hJ hj]
    exact (gD_gradeTwo_le memb (sylowRes memb (J, S)) i a hs hp).trans (gD_sylowRes_le memb J S hJ)
  -- the dimensions of `V_{M'}` and `V_R`
  let _ := hQS.group
  obtain ⟨K0, hK0n, -, hMK⟩ := hM hQS
  have hKl' : ∀ x : TableGroup (sylowRes memb (J, S)).base.Q,
      x.1 ∈ nextL (sylowRes memb (J, S)).base.Q J.base.p M ↔ x ∈ nextSub J.base.p K0 :=
    fun x => by
      rw [nextL_eq hQS J.base.p K0 hMK, val_mem_subList]
      rfl
  have hK : J.base.p ^ rkK J.base.p (sylowRes memb (J, S)).base.Q
      (nextL (sylowRes memb (J, S)).base.Q J.base.p M) ≤ (sylowRes memb (J, S)).base.Q.length :=
    pow_rkK_le hQS hKl'
  have hV : J.base.p ^ rk J.base.p (sylowRes memb (J, S)).base.Q ≤
      (sylowRes memb (J, S)).base.Q.length := pow_rk_le hQS
  have lK := Nat.le_log_of_pow_le hp.one_lt (hK.trans hlen)
  have lV := Nat.le_log_of_pow_le hp.one_lt (hV.trans hlen)
  have hdk : (kapInst memb (C, M)).dims = [gD C, rkK J.base.p (sylowRes memb (J, S)).base.Q
      (nextL (sylowRes memb (J, S)).base.Q J.base.p M), rk J.base.p
        (sylowRes memb (J, S)).base.Q] := rfl
  have hdl : (lamInst memb (C, M)).dims = [gD C, rkK J.base.p (sylowRes memb (J, S)).base.Q
      (nextL (sylowRes memb (J, S)).base.Q J.base.p M)] := rfl
  refine ⟨hlen, ?_, ?_⟩
  · rw [hdk]; simp only [List.sum_cons, List.sum_nil]; omega
  · rw [hdl]; simp only [List.sum_cons, List.sum_nil]; omega

end GroupIso.GroupIsoSec.F4Transp
