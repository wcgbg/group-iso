import GroupIso.F2SLP.SLPRep
import GroupIso.W4DMisc.SDLemmas

/-!
# Straight-line programs for the closure of translations under conjugation

Supporting lemmas for `transport:local-size` (i) (`transport:local-size`: "a basis of `S ∩ M` with
words in the generators of `S`"), following the computation of `S ∩ M` in `transport:local-size`
("compute this closure by enlarging a linear span inside `B`; at most `dim_{F_p} B` strict
enlargements occur").

In `M⁺ ⋊ G` with `M = F_p^n`, let `gens` be a list of elements and `l` a program representing the
translations `inl(v)`, `v ∈ vs` (`RepVecs`). While the span of `vs` is not invariant under the
images of the generators and their inverses, conjugation by a generator gives a translation outside
the span, with four more instructions (`conj_rep`, `conj_inl`); at most `n` such steps occur
(`closure_rep`). Every vector of the final span is then a sum of multiples of the represented
vectors, and its translation is a product of represented values (`span_rep`).
-/

namespace GroupIso.F2SLP

open GroupIso GroupIso.Deg2 GroupIso.W4DMisc Matrix

variable {p n : ℕ} {G : Type*} [Group G] {ρ : G →* Matrix (Fin n) (Fin n) (ZMod p)}

local notation "SDG" => Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G

/-- The translation by `v`. -/
abbrev inlV (v : Fin n → ZMod p) : SDG := SemidirectProduct.inl (Multiplicative.ofAdd v)

theorem inlV_add (v w : Fin n → ZMod p) : (inlV (ρ := ρ) (v + w)) = inlV v * inlV w := by
  rw [inlV, ofAdd_add, map_mul]

theorem inlV_nsmul (k : ℕ) (v : Fin n → ZMod p) : (inlV (ρ := ρ) (k • v)) = inlV v ^ k := by
  rw [inlV, ofAdd_nsmul, map_pow]

variable (gens : List (Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G))

/-- The program `l` represents the translations by the vectors `vs`. -/
def RepVecs (l : List SLPInstr) (vs : List (Fin n → ZMod p)) : Prop :=
  ∀ v ∈ vs, RepBy gens l (inlV (ρ := ρ) v)

/-- The subspace `W` is invariant under the images of the generators and of their inverses. -/
def Closed (W : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  ∀ g ∈ gens, ∀ w ∈ W, (ρ g.right).mulVec w ∈ W ∧ (ρ g.right⁻¹).mulVec w ∈ W

/-- The span of a list of vectors. -/
abbrev spanL (vs : List (Fin n → ZMod p)) : Submodule (ZMod p) (Fin n → ZMod p) :=
  Submodule.span (ZMod p) {v | v ∈ vs}

variable {gens}

theorem RepVecs.mono {l l' : List SLPInstr} {vs : List (Fin n → ZMod p)} (h : l <+: l')
    (hv : RepVecs gens l vs) : RepVecs gens l' vs := fun v hv' => (hv v hv').mono h

/-- A linear map sending a spanning family into the span preserves the span. -/
theorem map_mem_spanL {vs : List (Fin n → ZMod p)} (A : Matrix (Fin n) (Fin n) (ZMod p))
    (h : ∀ v ∈ vs, A.mulVec v ∈ spanL vs) : ∀ w ∈ spanL vs, A.mulVec w ∈ spanL vs := by
  intro w hw
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
  | smul c x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hx

theorem finrank_spanL_le [Fact p.Prime] (vs : List (Fin n → ZMod p)) :
    Module.finrank (ZMod p) (spanL vs) ≤ n := by
  have := Submodule.finrank_le (spanL vs)
  simpa using this

variable {base : List SLPInstr} (hbase : base.head? = some SLPInstr.one)

/-- **The closure under conjugation** (`transport:local-size`): from a program representing the
translations by `vs`, at most `m ≥ n - dim span(vs)` conjugation steps of four instructions each
give a program representing the translations by `vs ++ ws`, whose span is invariant under the
generators and their inverses. -/
theorem closure_rep [Fact p.Prime] : ∀ (m : ℕ) (l : List SLPInstr) (vs : List (Fin n → ZMod p)),
    Good gens base l → RepVecs gens l vs →
    n - Module.finrank (ZMod p) (spanL vs) ≤ m →
    ∃ (l' : List SLPInstr) (ws : List (Fin n → ZMod p)), l <+: l' ∧ Good gens base l' ∧
      RepVecs gens l' (vs ++ ws) ∧ l'.length ≤ l.length + 4 * m ∧ ws.length ≤ m ∧
      Closed gens (spanL (vs ++ ws)) := by
  intro m
  induction m with
  | zero =>
    intro l vs hl hvs hm
    have htop : spanL vs = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have := finrank_spanL_le vs
      simp only [Module.finrank_fin_fun]
      omega
    refine ⟨l, [], List.prefix_refl l, hl, by simpa using hvs, by omega, by simp, ?_⟩
    intro g _ w _
    simp [htop]
  | succ m ih =>
    intro l vs hl hvs hm
    by_cases hC : Closed gens (spanL vs)
    · exact ⟨l, [], List.prefix_refl l, hl, by simpa using hvs, by omega, by simp,
        by simpa using hC⟩
    · -- a generator moves a spanning vector out of the span
      obtain ⟨g, hg, u, hu, hnot⟩ : ∃ g ∈ gens, ∃ u ∈ vs,
          (ρ g.right).mulVec u ∉ spanL vs ∨ (ρ g.right⁻¹).mulVec u ∉ spanL vs := by
        by_contra hno
        push Not at hno
        exact hC fun g hg w hw =>
          ⟨map_mem_spanL _ (fun v hv => (hno g hg v hv).1) w hw,
            map_mem_spanL _ (fun v hv => (hno g hg v hv).2) w hw⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      have hstep : ∃ (l₁ : List SLPInstr) (u' : Fin n → ZMod p), l <+: l₁ ∧ Good gens base l₁ ∧
          l₁.length = l.length + 4 ∧ RepBy gens l₁ (inlV (ρ := ρ) u') ∧ u' ∉ spanL vs := by
        rcases hnot with hn | hn
        · obtain ⟨l₁, h1, h2, h3, h4⟩ := conj_rep hl (hvs u hu) hi
          refine ⟨l₁, _, h1, h2, h3, ?_, hn⟩
          rwa [conj_inl] at h4
        · obtain ⟨l₁, h1, h2, h3, h4⟩ := conjInv_rep hl (hvs u hu) hi
          refine ⟨l₁, _, h1, h2, h3, ?_, hn⟩
          rw [show gens[i]⁻¹ * inlV u * gens[i] = gens[i]⁻¹ * inlV u * gens[i]⁻¹⁻¹ by
            rw [inv_inv], conj_inl] at h4
          exact h4
      obtain ⟨l₁, u', h1, h2, h3, h4, h5⟩ := hstep
      have hlt : spanL vs < spanL (vs ++ [u']) := by
        refine lt_of_le_of_ne (Submodule.span_mono fun v hv => (List.mem_append_left _ hv :
          v ∈ vs ++ [u'])) fun he => h5 ?_
        rw [he]
        exact Submodule.subset_span (by simp)
      have hfin := Submodule.finrank_lt_finrank_of_lt hlt
      have hm' : n - Module.finrank (ZMod p) (spanL (vs ++ [u'])) ≤ m := by
        have := finrank_spanL_le (vs ++ [u'])
        omega
      have hvs' : RepVecs gens l₁ (vs ++ [u']) := by
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · exact (hvs v hv).mono h1
        · rw [List.mem_singleton.1 hv]; exact h4
      obtain ⟨l', ws, h1', h2', h3', h4', h5', h6'⟩ := ih l₁ (vs ++ [u']) h2 hvs' hm'
      refine ⟨l', u' :: ws, h1.trans h1', h2', by simpa using h3', by omega, by simp; omega, ?_⟩
      simpa using h6'

include hbase in
/-- **Translations by the span** (`transport:local-size`): the translation by a vector of the span of
represented vectors is represented after appending at most `|vs| · p` instructions. -/
theorem span_rep [Fact p.Prime] {l : List SLPInstr} {vs : List (Fin n → ZMod p)}
    (hl : Good gens base l)
    (hvs : RepVecs gens l vs) {v : Fin n → ZMod p} (hv : v ∈ spanL vs) :
    ∃ l', l <+: l' ∧ Good gens base l' ∧ l'.length ≤ l.length + vs.length * p ∧
      RepBy gens l' (inlV (ρ := ρ) v) := by
  have hset : {v | v ∈ vs} = Set.range fun i : Fin vs.length => vs[i] := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_range, List.mem_iff_getElem]
    exact ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩
  rw [spanL, hset, Submodule.mem_span_range_iff_exists_fun] at hv
  obtain ⟨c, hc⟩ := hv
  have hq : ∀ i : Fin vs.length, ∃ q < l.length, (vals gens l).getD q 1 = inlV (ρ := ρ) vs[i] :=
    fun i => hvs _ (List.getElem_mem _)
  choose q hql hqv using hq
  let qs : List ℕ := (List.finRange vs.length).flatMap fun i => List.replicate (c i).val (q i)
  obtain ⟨l', h1, h2, h3, h4⟩ := prod_rep hbase hl (qs := qs) fun x hx => by
    obtain ⟨i, -, hx⟩ := List.mem_flatMap.1 hx
    rw [List.eq_of_mem_replicate hx]; exact hql i
  have hlen : qs.length ≤ vs.length * p := by
    simp only [qs, List.length_flatMap, List.length_replicate]
    calc ((List.finRange vs.length).map fun i => (c i).val).sum
        ≤ ((List.finRange vs.length).map fun _ => p).sum :=
          List.sum_le_sum fun i _ => (ZMod.val_lt (c i)).le
      _ = vs.length * p := by simp
  refine ⟨l', h1, h2, by omega, ?_⟩
  have hgen : ∀ L : List (Fin vs.length),
      ((L.flatMap fun i => List.replicate (c i).val (q i)).map
        fun q => (vals gens l).getD q 1).prod =
        inlV (ρ := ρ) (L.map fun i => (c i).val • vs[i]).sum := by
    intro L
    induction L with
    | nil => simp [inlV]
    | cons i L ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_replicate,
        List.prod_replicate, hqv, List.map_cons, List.sum_cons, inlV_add, inlV_nsmul]
  have hprod : (qs.map fun q => (vals gens l).getD q 1).prod = inlV (ρ := ρ) v := by
    rw [hgen, ← hc, Fin.sum_univ_def]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rwa [hprod] at h4

end GroupIso.F2SLP
