import GroupIso.GroupIsoSec.ModuleTransport.Defs

/-!
# `group:module-transport`: encodings, cleaning and sizes

Bookkeeping for the recursion of `group:module-transport`: polynomial-time certificates for the field
projections and constructors of `ModuleCompatInst` and `SocleOut`, for `cleanInst` and
`quotInst`; cleaning is the identity on valid instances; and an explicit bound on the encoded size
of a cleaned instance, in terms of its group data, its dimension and its budget.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Turing.MultiTapeTM GroupIso.CayleyTable

/-! ### Encodings -/

/-- The encoding of the shared data `(p, Q, qgens, m, Γgens, βgens)`. -/
abbrev encBaseT : ℕ × CayleyTable × List ℕ × ℕ × List (List ℕ) × List (List ℕ) ↪ List Bool :=
  encPair encUnary (encPair encTable (encPair (encList encUnary) (encPair encUnary
    (encPair (encList (encList encUnary)) (encList (encList encUnary))))))

/-- The tuple encoding of `ModuleCompatInst`. -/
abbrev encMCT : ModuleCompatInst.Tuple ↪ List Bool :=
  encPair encBaseT (encPair encUnary (encPair (encList encFMat) (encPair (encList encFMat)
    encUnary)))

/-- The tuple encoding of `SocleOut`. -/
abbrev encSOT : FMat × ℕ × List FMat ↪ List Bool :=
  encPair encFMat (encPair encUnary (encList encFMat))

theorem mc_enc_eq (I : ModuleCompatInst) :
    ModuleCompatInst.enc I = encMCT (ModuleCompatInst.equivTuple I) := rfl

theorem so_enc_eq (o : SocleOut) : SocleOut.enc o = encSOT (SocleOut.equivTuple o) := rfl

theorem mc_equivTuple_polyTime :
    ComputableInPolyTime ModuleCompatInst.equivTuple ModuleCompatInst.enc encMCT :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem mc_equivTuple_symm_polyTime :
    ComputableInPolyTime ModuleCompatInst.equivTuple.symm encMCT ModuleCompatInst.enc :=
  ComputableInPolyTime.of_eq fun t => by
    rw [mc_enc_eq, Equiv.apply_symm_apply]

theorem so_equivTuple_polyTime :
    ComputableInPolyTime SocleOut.equivTuple SocleOut.enc encSOT :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem so_equivTuple_symm_polyTime :
    ComputableInPolyTime SocleOut.equivTuple.symm encSOT SocleOut.enc :=
  ComputableInPolyTime.of_eq fun t => by
    rw [so_enc_eq, Equiv.apply_symm_apply]

section Projections

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem mc_ofTuple_polyTime' {f : γ → ModuleCompatInst.Tuple}
    (hf : ComputableInPolyTime f enc encMCT) :
    ComputableInPolyTime (fun x => ModuleCompatInst.equivTuple.symm (f x)) enc
      ModuleCompatInst.enc :=
  mc_equivTuple_symm_polyTime.comp hf

theorem mc_p_polyTime : ComputableInPolyTime (fun I : ModuleCompatInst => I.base.p)
    ModuleCompatInst.enc encUnary := by
  have h : ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.1.1) encMCT encUnary := by
    polytime
  exact h.comp mc_equivTuple_polyTime

theorem mc_qn_polyTime : ComputableInPolyTime (fun I : ModuleCompatInst => I.base.qgens.length)
    ModuleCompatInst.enc encUnary := by
  have h : ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.1.2.2.1.length) encMCT
      encUnary := by
    polytime
  exact h.comp mc_equivTuple_polyTime

theorem mc_a_polyTime : ComputableInPolyTime (fun I : ModuleCompatInst => I.a)
    ModuleCompatInst.enc encUnary := by
  have h : ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.2.1) encMCT encUnary := by
    polytime
  exact h.comp mc_equivTuple_polyTime

theorem mc_θ_polyTime : ComputableInPolyTime (fun I : ModuleCompatInst => I.θ)
    ModuleCompatInst.enc (encList encFMat) := by
  have h : ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.2.2.1) encMCT
      (encList encFMat) := by
    polytime
  exact h.comp mc_equivTuple_polyTime

theorem mc_θ'_polyTime : ComputableInPolyTime (fun I : ModuleCompatInst => I.θ')
    ModuleCompatInst.enc (encList encFMat) := by
  have h : ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.2.2.2.1) encMCT
      (encList encFMat) := by
    polytime
  exact h.comp mc_equivTuple_polyTime

theorem so_s_polyTime : ComputableInPolyTime (fun o : SocleOut => o.s) SocleOut.enc encUnary := by
  have h : ComputableInPolyTime (fun t : FMat × ℕ × List FMat => t.2.1) encSOT encUnary := by
    polytime
  exact h.comp so_equivTuple_polyTime

theorem so_θV_polyTime : ComputableInPolyTime (fun o : SocleOut => o.θV) SocleOut.enc
    (encList encFMat) := by
  have h : ComputableInPolyTime (fun t : FMat × ℕ × List FMat => t.2.2) encSOT
      (encList encFMat) := by
    polytime
  exact h.comp so_equivTuple_polyTime

@[fun_prop]
theorem mc_p_polyTime' {f : γ → ModuleCompatInst}
    (hf : ComputableInPolyTime f enc ModuleCompatInst.enc) :
    ComputableInPolyTime (fun x => (f x).base.p) enc encUnary := mc_p_polyTime.comp hf

@[fun_prop]
theorem mc_qn_polyTime' {f : γ → ModuleCompatInst}
    (hf : ComputableInPolyTime f enc ModuleCompatInst.enc) :
    ComputableInPolyTime (fun x => (f x).base.qgens.length) enc encUnary := mc_qn_polyTime.comp hf

@[fun_prop]
theorem mc_a_polyTime' {f : γ → ModuleCompatInst}
    (hf : ComputableInPolyTime f enc ModuleCompatInst.enc) :
    ComputableInPolyTime (fun x => (f x).a) enc encUnary := mc_a_polyTime.comp hf

@[fun_prop]
theorem mc_θ_polyTime' {f : γ → ModuleCompatInst}
    (hf : ComputableInPolyTime f enc ModuleCompatInst.enc) :
    ComputableInPolyTime (fun x => (f x).θ) enc (encList encFMat) := mc_θ_polyTime.comp hf

@[fun_prop]
theorem mc_θ'_polyTime' {f : γ → ModuleCompatInst}
    (hf : ComputableInPolyTime f enc ModuleCompatInst.enc) :
    ComputableInPolyTime (fun x => (f x).θ') enc (encList encFMat) := mc_θ'_polyTime.comp hf

@[fun_prop]
theorem so_s_polyTime' {f : γ → SocleOut} (hf : ComputableInPolyTime f enc SocleOut.enc) :
    ComputableInPolyTime (fun x => (f x).s) enc encUnary := so_s_polyTime.comp hf

@[fun_prop]
theorem so_θV_polyTime' {f : γ → SocleOut} (hf : ComputableInPolyTime f enc SocleOut.enc) :
    ComputableInPolyTime (fun x => (f x).θV) enc (encList encFMat) := so_θV_polyTime.comp hf

/-- Replacing the dimension and the two lists of matrices of an instance. -/
def withData (I : ModuleCompatInst) (a : ℕ) (θ θ' : List FMat) : ModuleCompatInst :=
  ⟨I.base, a, θ, θ', I.budget⟩

theorem withData_polyTime : ComputableInPolyTime
    (fun x : ModuleCompatInst × ℕ × List FMat × List FMat => withData x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair ModuleCompatInst.enc (encPair encUnary (encPair (encList encFMat) (encList encFMat))))
    ModuleCompatInst.enc := by
  have h : ComputableInPolyTime
      (fun x : ModuleCompatInst.Tuple × ℕ × List FMat × List FMat =>
        ((x.1.1, x.2.1, x.2.2.1, x.2.2.2, x.1.2.2.2.2) : ModuleCompatInst.Tuple))
      (encPair encMCT (encPair encUnary (encPair (encList encFMat) (encList encFMat)))) encMCT := by
    polytime
  have h2 := mc_equivTuple_symm_polyTime.comp (h.comp (g := fun x : ModuleCompatInst × ℕ ×
      List FMat × List FMat => (ModuleCompatInst.equivTuple x.1, x.2))
    ((mc_equivTuple_polyTime.comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)))
  exact h2

@[fun_prop]
theorem withData_polyTime' {I : γ → ModuleCompatInst} {a : γ → ℕ} {θ θ' : γ → List FMat}
    (hI : ComputableInPolyTime I enc ModuleCompatInst.enc) (ha : ComputableInPolyTime a enc encUnary)
    (hθ : ComputableInPolyTime θ enc (encList encFMat))
    (hθ' : ComputableInPolyTime θ' enc (encList encFMat)) :
    ComputableInPolyTime (fun x => withData (I x) (a x) (θ x) (θ' x)) enc ModuleCompatInst.enc :=
  withData_polyTime.comp (g := fun x => (I x, a x, θ x, θ' x)) (hI.prod (ha.prod (hθ.prod hθ')))

end Projections

/-! ### Cleaning -/

theorem cleanMat_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat => cleanMat x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encFMat)) encFMat := by
  unfold cleanMat
  polytime

section CleanPoly

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem cleanMat_polyTime' {p k : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun x => cleanMat (p x) (k x) (A x)) enc encFMat :=
  cleanMat_polyTime.comp (g := fun x => (p x, k x, A x)) (hp.prod (hk.prod hA))

end CleanPoly

theorem cleanInst_polyTime : ComputableInPolyTime cleanInst ModuleCompatInst.enc
    ModuleCompatInst.enc := by
  have := mc_p_polyTime; have := mc_a_polyTime; have := mc_θ_polyTime; have := mc_θ'_polyTime
  have := mc_qn_polyTime
  have h : ComputableInPolyTime (fun I : ModuleCompatInst => withData I I.a
      ((I.θ.take I.base.qgens.length).map (cleanMat I.base.p I.a))
      ((I.θ'.take I.base.qgens.length).map (cleanMat I.base.p I.a))) ModuleCompatInst.enc
      ModuleCompatInst.enc := by
    polytime
  exact h

theorem quotInst_eq (I : ModuleCompatInst) (d : SocleOut × SocleOut) :
    quotInst I d = cleanInst (withData I (I.a - d.1.s) d.1.θV d.2.θV) := rfl

theorem quotInst_polyTime : ComputableInPolyTime (fun x : ModuleCompatInst × (SocleOut × SocleOut) =>
    quotInst x.1 x.2) (encPair ModuleCompatInst.enc SocleOut.encPair') ModuleCompatInst.enc := by
  have := cleanInst_polyTime
  have := so_s_polyTime; have := so_θV_polyTime
  simp only [quotInst_eq]
  polytime

/-! ### Cleaning is the identity on valid instances -/

theorem cleanMat_eq_of_wf {p k : ℕ} {A : FMat} (h : WellFormedMat p 1 k k A) :
    cleanMat p k A = A := by
  obtain ⟨hlen, hrows⟩ := h
  apply List.ext_getElem
  · simp [cleanMat, hlen]
  intro i h1 h2
  have hi : i < k := by simpa [cleanMat] using h1
  obtain ⟨hrl, hent⟩ := hrows (A[i]) (List.getElem_mem _)
  simp only [cleanMat, List.getElem_map, List.getElem_range]
  apply List.ext_getElem
  · simp [hrl]
  intro j h3 h4
  have hj : j < k := by simpa using h3
  simp only [List.getElem_map, List.getElem_range, FpLA.entry]
  have hiA : i < A.length := by omega
  have hjA : j < A[i].length := by omega
  rw [List.getD_eq_getElem _ _ hiA, List.getD_eq_getElem _ _ hjA]
  obtain ⟨hel, hlt⟩ := hent (A[i][j]) (List.getElem_mem _)
  match he : A[i][j], hel, hlt with
  | [x], _, hlt =>
    have hx : x < p := hlt x (by simp)
    simp [Nat.mod_eq_of_lt (by omega : x < p + 1)]

theorem cleanList_eq_of_wf {I : ModuleCompatInst} {ts : List FMat}
    (hlen : ts.length = I.base.qgens.length) (hwf : ∀ A ∈ ts, WellFormedMat I.base.p 1 I.a I.a A) :
    cleanList I ts = ts := by
  unfold cleanList
  rw [List.take_of_length_le (by omega)]
  conv_rhs => rw [← List.map_id ts]
  exact List.map_congr_left fun A hA => cleanMat_eq_of_wf (hwf A hA)

theorem cleanInst_eq_of_valid {I : ModuleCompatInst} (hI : I.Valid) : cleanInst I = I := by
  obtain ⟨-, hwf, ⟨hl, hl'⟩, -, -, -⟩ := hI
  rw [cleanInst, cleanList_eq_of_wf hl fun A hA => hwf A (List.mem_append_left _ hA),
    cleanList_eq_of_wf hl' fun A hA => hwf A (List.mem_append_right _ hA)]

/-! ### Sizes of cleaned instances -/

/-- The encoded size of a cleaned matrix. -/
def cleanMatSize (p k : ℕ) : ℕ := k * (2 * (k * (2 * (2 * p + 1) + 1)) + 1)

theorem length_cleanMat_le (p k : ℕ) (A : FMat) :
    (encFMat (cleanMat p k A)).length ≤ cleanMatSize p k := by
  unfold cleanMatSize encFMat
  refine (length_encList_le _ _ (b := k * (2 * (2 * p + 1) + 1)) fun row hrow => ?_).trans
    (by simp [cleanMat])
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
  refine (length_encList_le _ _ (b := 2 * p + 1) fun e he => ?_).trans (by simp)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  simp only [encFElt, encList_cons, encList_nil, List.length_append, length_frame, encUnary_apply,
    List.length_replicate, List.length_nil, FpLA.entry]
  have := Nat.mod_lt ((((A.getD i []).getD j []).headD 0)) (by omega : 0 < p + 1)
  omega

theorem cleanMatSize_mono {p k k' : ℕ} (h : k ≤ k') : cleanMatSize p k ≤ cleanMatSize p k' := by
  unfold cleanMatSize
  have h1 : k * (2 * (2 * p + 1) + 1) ≤ k' * (2 * (2 * p + 1) + 1) := Nat.mul_le_mul_right _ h
  exact Nat.mul_le_mul h (by omega)

theorem length_cleanList_le (I : ModuleCompatInst) (ts : List FMat) :
    (encList encFMat (cleanList I ts)).length ≤
      I.base.qgens.length * (2 * cleanMatSize I.base.p I.a + 1) := by
  refine (length_encList_le _ _ (b := cleanMatSize I.base.p I.a) fun A hA => ?_).trans ?_
  · obtain ⟨B, -, rfl⟩ := List.mem_map.1 hA
    exact length_cleanMat_le _ _ _
  · refine Nat.mul_le_mul_right _ ?_
    simp [cleanList]

/-- The encoded size of an instance, from its components. -/
theorem length_mc_enc (I : ModuleCompatInst) :
    (ModuleCompatInst.enc I).length =
      2 * (encBaseT (I.base.p, I.base.Q, I.base.qgens, I.base.m, I.base.Γgens, I.base.βgens)).length +
        1 + (2 * I.a + 1 + (2 * (encList encFMat I.θ).length + 1 +
          (2 * (encList encFMat I.θ').length + 1 + I.budget))) := by
  rw [mc_enc_eq]
  simp only [ModuleCompatInst.equivTuple, Equiv.coe_fn_mk, length_encPair, encUnary_apply,
    List.length_replicate]

/-- The size bound of a cleaned instance with the given group data, dimension and budget. -/
def cleanSize (I : ModuleCompatInst) : ℕ :=
  2 * (encBaseT (I.base.p, I.base.Q, I.base.qgens, I.base.m, I.base.Γgens, I.base.βgens)).length +
    1 + (2 * I.a + 1 + (2 * (I.base.qgens.length * (2 * cleanMatSize I.base.p I.a + 1)) + 1 +
      (2 * (I.base.qgens.length * (2 * cleanMatSize I.base.p I.a + 1)) + 1 + I.budget)))

theorem length_cleanInst_le (I : ModuleCompatInst) :
    (ModuleCompatInst.enc (cleanInst I)).length ≤ cleanSize I := by
  rw [length_mc_enc]
  have h1 := length_cleanList_le I I.θ
  have h2 := length_cleanList_le I I.θ'
  simp only [cleanInst, cleanSize] at *
  omega

theorem cleanSize_mono {I J : ModuleCompatInst} (hb : I.base = J.base) (ha : I.a ≤ J.a)
    (hB : I.budget = J.budget) : cleanSize I ≤ cleanSize J := by
  unfold cleanSize
  rw [hb, hB]
  have := cleanMatSize_mono (p := J.base.p) ha
  have h3 : J.base.qgens.length * (2 * cleanMatSize J.base.p I.a + 1) ≤
      J.base.qgens.length * (2 * cleanMatSize J.base.p J.a + 1) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The components of an instance are no larger than its encoding. -/
theorem le_length_mc_enc (I : ModuleCompatInst) :
    (encBaseT (I.base.p, I.base.Q, I.base.qgens, I.base.m, I.base.Γgens, I.base.βgens)).length ≤
        (ModuleCompatInst.enc I).length ∧ I.a ≤ (ModuleCompatInst.enc I).length ∧
      I.budget ≤ (ModuleCompatInst.enc I).length ∧ I.base.p ≤ (ModuleCompatInst.enc I).length ∧
      I.base.qgens.length ≤ (ModuleCompatInst.enc I).length := by
  have h := length_mc_enc I
  have hp : I.base.p ≤ (encBaseT (I.base.p, I.base.Q, I.base.qgens, I.base.m, I.base.Γgens,
      I.base.βgens)).length := by
    simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hq : I.base.qgens.length ≤ (encBaseT (I.base.p, I.base.Q, I.base.qgens, I.base.m,
      I.base.Γgens, I.base.βgens)).length := by
    have := length_le_length_encList (enc := encUnary) I.base.qgens
    simp only [length_encPair]; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

end GroupIso.GroupIsoSec.ModAlg
