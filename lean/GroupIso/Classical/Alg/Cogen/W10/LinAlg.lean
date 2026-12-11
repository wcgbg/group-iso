import GroupIso.Classical.Alg.Cogen.W10.LinOut

/-!
# The degree-one case of the characteristic-two target model: the test

A helper for `W9Cogen.twoEnvCover_alg`, namespace `GroupIso.W10Cogen`: the polynomial-time test
`linB` whether every component of the shape has at most one factor (`linB_iff`), and the fact
that a valid shape failing it has degree two (`degree_eq_two_of_not_linB`).
-/

namespace GroupIso.W10Cogen

open GroupIso.Classical GroupIso.Classical.Alg Turing.MultiTapeTM ComputableInPolyTime

/-- The degree-one test on tuples: every component has at most one factor. -/
def linT (x : ReprRedInst.Tuple) : Bool :=
  x.2.2.2.1.all fun c => decide (c.length < 2)

theorem linT_polyTime : ComputableInPolyTime linT encTI encBool := by
  unfold linT
  polytime

/-- The degree-one test: every component of the shape has at most one factor. -/
def linB (I : ReprRedInst) : Bool := linT (ReprRedInst.equivTuple I)

theorem linB_iff (I : ReprRedInst) : linB I = true ↔ ∀ c ∈ I.shape, c.length ≤ 1 := by
  simp only [linB, linT, ReprRedInst.equivTuple, Equiv.coe_fn_mk, List.all_eq_true,
    List.mem_map, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    List.length_map]
  exact forall₂_congr fun c _ => Nat.lt_succ_iff

theorem linB_polyTime : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData => linB x.1)
    (encPair ReprRedInst.enc W4Cogen.encFD) encBool := by
  have hI : ComputableInPolyTime ReprRedInst.equivTuple ReprRedInst.enc encTI :=
    ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]
  exact linT_polyTime.comp (hI.comp (ComputableInPolyTime.fst _ _))

/-- A shape that is not of degree at most one has degree two (the shape has degree at most two). -/
theorem degree_eq_two_of_not_linB (I : ReprRedInst) (hI : I.Valid) (h : linB I = false) :
    I.shape.degree = 2 := by
  have h' : ¬ ∀ c ∈ I.shape, c.length ≤ 1 := by
    rw [← linB_iff, h]
    exact Bool.false_ne_true
  push Not at h'
  obtain ⟨c, hc, hlen⟩ := h'
  have := TensorShape.length_le_degree hc
  have := hI.degree
  omega

end GroupIso.W10Cogen
