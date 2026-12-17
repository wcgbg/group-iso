import GroupIso.MTC.Alg.W7.FlagAlg
import GroupIso.MTC.Alg.W7.Inst

/-!
# The radical powers and the obstruction flag of one layer: spans of the computed lists

For a valid instance: `redP` keeps the span (`spanP_redP`), `prodsP` spans the product of the
spans (`spanP_prodsP`), hence `powL` spans `J^k` when its argument spans `J` (`spanP_powL`), and
`imSL` spans `ImS` (`spanP_imSL`).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix

variable {x : NormInst}

theorem spanP_eq (L : List FPair) :
    spanP x L = Submodule.span x.field.K {v | ∃ b ∈ L, decPair x.field.dec x.n b = v} := by
  rw [spanP, range_getElem_eq]

theorem mem_spanP_of_mem {L : List FPair} {b : FPair} (hb : b ∈ L) :
    decPair x.field.dec x.n b ∈ spanP x L := by
  rw [spanP_eq]
  exact Submodule.subset_span ⟨b, hb, rfl⟩

theorem spanP_append (L L' : List FPair) : spanP x (L ++ L') = spanP x L ⊔ spanP x L' := by
  simp only [spanP_eq, ← Submodule.span_union]
  congr 1
  ext v
  simp only [List.mem_append, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb | hb, rfl⟩
    · exact Or.inl ⟨b, hb, rfl⟩
    · exact Or.inr ⟨b, hb, rfl⟩
  · rintro (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact ⟨b, Or.inl hb, rfl⟩
    · exact ⟨b, Or.inr hb, rfl⟩

theorem spanP_nil : spanP x [] = ⊥ := by
  rw [spanP_eq]
  simp

theorem spanP_cons (b : FPair) (L : List FPair) :
    spanP x (b :: L) = (x.field.K ∙ decPair x.field.dec x.n b) ⊔ spanP x L := by
  rw [show b :: L = [b] ++ L from rfl, spanP_append, spanP_eq [b]]
  congr 1
  congr 1
  ext v
  simp [eq_comm]

theorem spanP_le_iff {L : List FPair} {U : Submodule x.field.K (E x.n x.field.K)} :
    spanP x L ≤ U ↔ ∀ b ∈ L, decPair x.field.dec x.n b ∈ U := by
  rw [spanP_eq, Submodule.span_le]
  constructor
  · intro h b hb
    exact h ⟨b, hb, rfl⟩
  · rintro h _ ⟨b, hb, rfl⟩
    exact h b hb

/-- The span of the decoded vectors of a list, mapped back to `E`. -/
theorem spanP_map_vecToPair (hF : x.field.Valid) (vs : List FVec) :
    spanP x (vs.map fun v => nrmP x.field x.n (vecToPair x.n v)) =
      (spanVecs x.field.dec (NN x.n) vs).map (ιE x).symm.toLinearMap := by
  rw [spanP_eq, spanVecs, Submodule.map_span]
  congr 1
  ext z
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rw [nrmP, decPair, decMat_normMat hF, decMat_normMat hF, ← decPair, decPair_vecToPair]
    rfl
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    rw [nrmP, decPair, decMat_normMat hF, decMat_normMat hF, ← decPair, decPair_vecToPair]
    rfl

theorem length_spanBasis_le (hF : x.field.Valid) (vs : List FVec) :
    (spanBasis x.field (NN x.n) vs).length ≤ NN x.n := by
  have := Fact.mk hF.irreducible
  have := Fact.mk hF.prime
  have h := (spanBasis_linearIndependent hF (NN x.n) vs).fintype_card_le_finrank
  simpa using h

/-- `redP` keeps the span. -/
theorem spanP_redP (hF : x.field.Valid) (L : List FPair) :
    spanP x (redP x.field x.n L) = spanP x L := by
  rw [redP, List.take_of_length_le (length_spanBasis_le hF _), spanP_map_vecToPair hF,
    spanBasis_span hF, spanVecs_map_pairToVec, ← Submodule.map_comp]
  ext z
  simp

/-- `prodsP` spans the product of the spans. -/
theorem spanP_prodsP (hF : x.field.Valid) (G H : List FPair) :
    spanP x (prodsP x.field x.n G H) = spanP x G * spanP x H := by
  rw [spanP_eq, spanP_eq G, spanP_eq H, Submodule.span_mul_span]
  congr 1
  ext z
  simp only [prodsP, List.mem_flatMap, List.mem_map, Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (decPair_mulP hF a b).symm⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, b, hb, rfl⟩, decPair_mulP hF a b⟩

/-- **`powL` spans `J^k`** when its argument spans `J`. -/
theorem spanP_powL (hF : x.field.Valid) {Jg : List FPair} (hJ : spanP x Jg = x.JJ) (k : ℕ) :
    spanP x (powL x.field x.n Jg k) = x.JJ ^ k := by
  induction k with
  | zero =>
    rw [powL, Function.iterate_zero, id_eq, spanP_cons, spanP_nil, sup_bot_eq, pow_zero,
      Submodule.one_eq_span, nrmP, decPair, decMat_normMat hF, decMat_normMat hF, ← decPair,
      decPair_oneP hF]
  | succ k ih =>
    rw [powL, Function.iterate_succ_apply', ← powL, powStep, spanP_redP hF, spanP_prodsP hF, ih,
      hJ, pow_succ]

/-- **`imSL` spans `ImS`.** -/
theorem spanP_imSL (hF : x.field.Valid) {i : ℕ} {Ji Ji1 : List FPair}
    (hJi : spanP x Ji = x.JJ ^ i) (hJi1 : spanP x Ji1 = x.JJ ^ (i + 1)) :
    spanP x (imSL x.field x.n Ji Ji1) = ImS x i := by
  rw [imSL, spanP_append, hJi1, ImS, ← hJi, spanP_eq, spanP_eq, Submodule.map_span]
  congr 2
  ext z
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
    rw [decPair_addP hF, decPair_starPairL]
    rfl
  · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨_, ⟨b, hb, rfl⟩, ?_⟩
    rw [decPair_addP hF, decPair_starPairL]
    rfl

end GroupIso.W7MTC
