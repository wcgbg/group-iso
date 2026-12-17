import GroupIso.Classical.Alg.Cogen.W14.FacAlg
import GroupIso.Classical.Alg.Cogen.W14.FacStep
import GroupIso.Classical.Alg.Cogen.W13.BlkRest

/-!
# Gluing the blocks of the factors

A helper for `W13Cogen.blockEnvCover_alg` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W14Cogen`. "Disjoint composition types separate by the two-sided Chinese remainder
argument. For blocks sharing only the trivial type, apply the annihilator-product construction
[...] That construction separates their full defining-field augmentation ideals `J_i`, even for
blocks of the same group. Thus their joint algebra is exactly `𝒜 = F_2 I + ⊕_i J_i`, with zero
cross-products and one common scalar character" (`family:binary-images`). If every component of the
shape is single-factor, the shape is the union of the blocks of the factors `a < t`
(`W12Cogen.blockB a`). The block of `a` is separated from the blocks of the other factors by the
augmentation ideal (`W12Cogen.matSep_block`), so the answers for the blocks, which kill the fixed
vectors (`family:representation-reduction`), glue to an answer for the whole shape (`W12Cogen.envCover0_glue`,
`W11Cogen.twoTargetFacts_sumOut`); the answers are summed one factor at a time (`sumFold`).

* `preB`: the components of the blocks of the factors below `k`, and its filters.
* `envCover0_emptyOut`: the empty answer for a degree-one shape.
* `fold_facts`: the repeated direct sum of the answers for the blocks below `k`.
* `blockEnvCover_of_factor`: `W13Cogen.blockEnvCover_alg` from an algorithm for one factor.
-/

namespace GroupIso.W14Cogen

open GroupIso.Classical GroupIso.W9Cogen GroupIso.W11Cogen GroupIso.W12Cogen GroupIso.W13Cogen
  Turing.MultiTapeTM

/-! ### The blocks below `k` -/

/-- The component `c` lies in the block of some factor `a < k`. -/
def preB (k : ℕ) (c : Component) : Bool := (List.range k).any fun a => blockB a c

theorem blockB_unique {a b : ℕ} {c : Component} (ha : blockB a c = true) (hb : blockB b c = true) :
    a = b := by
  obtain ⟨hne, ha'⟩ := (blockB_iff a c).1 ha
  obtain ⟨-, hb'⟩ := (blockB_iff b c).1 hb
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil c hne
  rw [← ha' f hf, hb' f hf]

theorem preB_succ (k : ℕ) (c : Component) : preB (k + 1) c = (preB k c || blockB k c) := by
  simp [preB, List.range_succ, List.any_append]

theorem filter_preB_block (Z : TensorShape) (k : ℕ) :
    (Z.filter (preB (k + 1))).filter (blockB k) = Z.filter (blockB k) := by
  rw [List.filter_filter]
  refine List.filter_congr fun c _ => ?_
  rw [preB_succ]
  cases blockB k c <;> simp

theorem filter_preB_rest (Z : TensorShape) (k : ℕ) :
    (Z.filter (preB (k + 1))).filter (fun c => !blockB k c) = Z.filter (preB k) := by
  rw [List.filter_filter]
  refine List.filter_congr fun c _ => ?_
  rw [preB_succ]
  cases hb : blockB k c
  · simp
  · cases hp : preB k c
    · simp
    · exfalso
      obtain ⟨a, ha, hac⟩ := List.any_eq_true.1 hp
      have := blockB_unique hac hb
      simp only [List.mem_range] at ha
      omega

theorem filter_preB_zero (Z : TensorShape) : Z.filter (preB 0) = [] := by
  simp [preB]

/-! ### The glue -/

variable {I : ReprRedInst} [Fact I.p.Prime]

/-- **The empty answer for a degree-one shape**: no maps; the whole of `D(A_ρ)` lies in the span of
the type images (`W10Cogen.dualA_mem_closure_of_lin`), and there are no maps to check on fixed
vectors. -/
theorem envCover0_emptyOut (hZ : ∀ c ∈ I.shape, c.length ≤ 1 ∧ ∀ f ∈ c, f.idx < I.t) :
    EnvCover0 I W10Cogen.emptyOut :=
  ⟨0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
    fun w _ => W10Cogen.dualA_mem_closure_of_lin I hZ w, fun k => k.elim0⟩

/-- **One gluing step** (`family:binary-images`, `family:representation-reduction`): if the shape of `J` is split into the
block of the factor `k` and the rest, an answer `o₁` for the rest and an answer `o₂` for the block,
both target models with maps from the duals of the enveloping algebras that kill the fixed vectors,
glue to the direct sum `sumOut o₁ o₂` for `J`. -/
theorem glue_step {J : ReprRedInst} [Fact J.p.Prime] (hJ : J.Valid) (hp : J.p = 2) (k : ℕ)
    (o₁ o₂ : ReprRedOut) (h₁ : W8Cogen.TwoTargetFacts J o₁)
    (h₁' : EnvCover0 (subInst J (J.shape.filter fun c => !blockB k c)) o₁)
    (h₂ : W8Cogen.TwoTargetFacts J o₂) (h₂' : EnvCover0 (subInst J (J.shape.filter (blockB k))) o₂) :
    W8Cogen.TwoTargetFacts J (sumOut o₁ o₂) ∧ EnvCover0 J (sumOut o₁ o₂) := by
  refine ⟨twoTargetFacts_sumOut J hp o₁ o₂ h₁ h₂, ?_⟩
  obtain ⟨b₁, b₂, hsum⟩ := exists_blks (I := J) (blockB k)
  have hsep : SepE J b₁ b₂ := sepE_of_matSep J b₁ b₂ (matSep_block hJ k J.shape fun c hc =>
    ⟨(TensorShape.length_le_degree hc).trans hJ.degree, hJ.factors c hc⟩)
  exact envCover0_glue J hJ b₂ b₁ (fun y => by rw [add_comm]; exact hsum y) (sepE_symm J b₁ b₂ hsep)
    o₁ o₂ h₁.1 h₂.1 h₁' h₂'

/-- **The repeated direct sum of the answers for the blocks below `k`** (`family:binary-images`, `family:representation-reduction`): if every answer `ans a` is a target model for the block of `a` with maps that kill
the fixed vectors, the direct sum of `ans 0, …, ans (k - 1)` is one for the components of the
blocks below `k`. -/
theorem fold_facts (hI : I.Valid) (hp : I.p = 2) (ans : ℕ → ReprRedOut)
    (hans : ∀ a, W8Cogen.TwoTargetFacts I (ans a) ∧
      EnvCover0 (subInst I (I.shape.filter (blockB a))) (ans a)) (k : ℕ) :
    W8Cogen.TwoTargetFacts I (sumFold ((List.range k).map ans)) ∧
      EnvCover0 (subInst I (I.shape.filter (preB k))) (sumFold ((List.range k).map ans)) := by
  induction k with
  | zero =>
    refine ⟨W10Cogen.twoTargetFacts_emptyOut I hp, ?_⟩
    rw [filter_preB_zero]
    exact envCover0_emptyOut fun c hc => by simp at hc
  | succ k ih =>
    have hsplit : sumFold ((List.range (k + 1)).map ans) =
        sumOut (sumFold ((List.range k).map ans)) (ans k) := by
      simp [sumFold, List.range_succ, List.foldl_append]
    rw [hsplit]
    set J := subInst I (I.shape.filter (preB (k + 1)))
    have hJ : J.Valid := subInst_valid hI _ fun c hc => List.mem_of_mem_filter hc
    have h₁' : EnvCover0 (subInst J (J.shape.filter fun c => !blockB k c))
        (sumFold ((List.range k).map ans)) := by
      change EnvCover0 (subInst I ((I.shape.filter (preB (k + 1))).filter fun c => !blockB k c)) _
      rw [filter_preB_rest]
      exact ih.2
    have h₂' : EnvCover0 (subInst J (J.shape.filter (blockB k))) (ans k) := by
      change EnvCover0 (subInst I ((I.shape.filter (preB (k + 1))).filter (blockB k))) _
      rw [filter_preB_block]
      exact (hans k).2
    exact glue_step (J := J) hJ hp k _ _ ih.1 h₁' (hans k).1 h₂'

/-- **The answer for a shape of single-factor components from an algorithm for one factor**
(`family:binary-images`, `family:representation-reduction`): if `tgt` computes the characteristic-two target model for the
components of one factor (the conclusion of `factorEnvCover_alg`), then `allAns tgt`, the direct
sum over the factors of the answers for their blocks, computes it for every shape of single-factor
components. -/
theorem blockEnvCover_of_factor {tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut}
    (ht : ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc)
    (hS : ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
      haveI : Fact I.p.Prime := ⟨hI.prime⟩;
      W4Cogen.FieldDataOK I fd → I.p = 2 → ∀ a : ℕ,
        (∀ c ∈ I.shape, blockB a c = true) → (∃ c ∈ I.shape, c.length = 2) →
        W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ EnvCover0 I (tgt (I, fd))) :
    ∃ tgt : ReprRedInst × W4Cogen.FieldData → ReprRedOut,
      ComputableInPolyTime tgt (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc ∧
        ∀ (I : ReprRedInst) (fd : W4Cogen.FieldData), ∀ hI : I.Valid,
          haveI : Fact I.p.Prime := ⟨hI.prime⟩;
          W4Cogen.FieldDataOK I fd → I.p = 2 →
            (∀ c ∈ I.shape, blkB c = true) →
            W8Cogen.TwoTargetFacts I (tgt (I, fd)) ∧ EnvCover0 I (tgt (I, fd)) := by
  refine ⟨allAns tgt, allAns_polyTime ht, fun I fd hI => ?_⟩
  have := Fact.mk hI.prime
  intro hfd hp hblk
  have hans : ∀ a, W8Cogen.TwoTargetFacts I (facAns tgt (I, fd) a) ∧
      EnvCover0 (subInst I (I.shape.filter (blockB a))) (facAns tgt (I, fd) a) := by
    intro a
    have hJ : (facInst I a).Valid := subInst_valid hI _ fun c hc => List.mem_of_mem_filter hc
    unfold facAns
    split_ifs with hl
    · refine ⟨W10Cogen.twoTargetFacts_emptyOut I hp, envCover0_emptyOut fun c hc => ?_⟩
      exact ⟨(W10Cogen.linB_iff _).1 hl c hc, hJ.factors c hc⟩
    · have h2 : ∃ c ∈ (facInst I a).shape, c.length = 2 := by
        have h' : ¬ ∀ c ∈ (facInst I a).shape, c.length ≤ 1 := by
          rw [← W10Cogen.linB_iff]
          simpa using hl
        push Not at h'
        obtain ⟨c, hc, hlen⟩ := h'
        have := (TensorShape.length_le_degree hc).trans hJ.degree
        exact ⟨c, hc, by omega⟩
      exact hS (facInst I a) fd hJ hfd hp a (fun c hc => List.of_mem_filter hc) h2
  have hall : I.shape.filter (preB I.t) = I.shape := by
    refine List.filter_eq_self.2 fun c hc => ?_
    have hlen := (TensorShape.length_le_degree hc).trans hI.degree
    obtain ⟨a, hne, ha⟩ := idx_eq_of_blkB hlen (hblk c hc)
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil c hne
    have hat : a < I.t := ha f hf ▸ hI.factors c hc f hf
    exact List.any_eq_true.2 ⟨a, List.mem_range.2 hat, (blockB_iff a c).2 ⟨hne, ha⟩⟩
  obtain ⟨h1, h2⟩ := fold_facts hI hp (facAns tgt (I, fd)) hans I.t
  rw [hall] at h2
  exact ⟨h1, h2⟩

end GroupIso.W14Cogen
