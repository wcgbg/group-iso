import GroupIso.F2Enc.Span
import GroupIso.F2Enc.Sem
import GroupIso.F2Enc.SpanMath

/-!
# The additive kernel as a linear span: correctness

Correctness of `sel` and `kerB` (`GroupIso/F2Enc/Span.lean`) for carried elements of an instance
`I : QTMTSymInst S` (`transport:local-size`). The additive coordinates of carried elements of
`A = ker π` are those given by `η` (`EtaOK`), so

* `sel_span`: the greedy selection has the same span of coordinates as its input;
* `kerB_spec`: the closure returns elements of a given normal subgroup `M ≤ ker π` whose
  coordinates span a subspace `W` that contains the coordinates of the input and is a fixed point
  of the enlargement `phi` by the given generators.
-/

namespace GroupIso.F2Enc

open GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA Submodule

variable {S : GrpEncScheme}

/-! ### The greedy selection -/

section Sel

variable {par : CPar S} {a : ℕ} [Fact par.2.1.Prime]

/-- The span of the coordinates of a list of carried elements. -/
noncomputable def spanE (par : CPar S) (a : ℕ) (L : List (Car S)) :
    Submodule (ZMod par.2.1) (Fin a → ZMod par.2.1) :=
  spanVecs (decFp par.2.1) a (L.map (cEta par))

theorem spanE_append (L L' : List (Car S)) :
    spanE par a (L ++ L') = spanE par a L ⊔ spanE par a L' := by
  unfold spanE spanVecs
  rw [← span_union]
  congr 1
  ext w
  simp only [List.map_append, List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

theorem spanE_singleton (x : Car S) :
    spanE par a [x] = span (ZMod par.2.1) {decVec (decFp par.2.1) a (cEta par x)} := by
  unfold spanE spanVecs
  congr 1
  ext w
  simp [eq_comm]

omit [Fact par.2.1.Prime] in
theorem spanE_nil : spanE par a [] = ⊥ := by
  unfold spanE spanVecs
  simp

/-- The invariant of the selection: the span is that of the processed elements, and its dimension
is the number of selected elements. -/
theorem selFold_spec (L : List (Car S)) :
    ∀ B : List (Car S), Module.finrank (ZMod par.2.1) (spanE par a B) = B.length →
      spanE par a (L.foldl (selStep par a) B) = spanE par a B ⊔ spanE par a L ∧
      Module.finrank (ZMod par.2.1) (spanE par a (L.foldl (selStep par a) B)) =
        (L.foldl (selStep par a) B).length := by
  induction L with
  | nil => intro B hB; exact ⟨by simp [spanE_nil], hB⟩
  | cons x L ih =>
    intro B hB
    rw [List.foldl_cons]
    set v := decVec (decFp par.2.1) a (cEta par x)
    have hcons : spanE par a (x :: L) = spanE par a [x] ⊔ spanE par a L := by
      rw [show x :: L = [x] ++ L from rfl, spanE_append]
    -- the step either keeps `B` (when `v ∈ span B`) or appends `x` (when `v ∉ span B`)
    have hstep : (selStep par a B x = B ∧ v ∈ spanE par a B) ∨
        (selStep par a B x = B ++ [x] ∧ v ∉ spanE par a B) := by
      unfold selStep
      by_cases hlen : B.length < a
      · simp only [hlen, ↓reduceIte]
        by_cases hm : FpLA.memSpan par.2.1 a (B.map (cEta par)) (cEta par x) = true
        · exact Or.inl ⟨by simp only [hm, ↓reduceIte], (FpLA.memSpan_iff a _ _).1 hm⟩
        · refine Or.inr ⟨by simp only [hm, Bool.false_eq_true, ↓reduceIte],
            fun h => hm ((FpLA.memSpan_iff a _ _).2 h)⟩
      · simp only [hlen, ↓reduceIte]
        refine Or.inl ⟨trivial, ?_⟩
        have htop : spanE par a B = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have := Submodule.finrank_le (spanE par a B)
          simp only [Module.finrank_fin_fun] at this ⊢
          omega
        rw [htop]; exact mem_top
    rcases hstep with ⟨h, hv⟩ | ⟨h, hv⟩
    · rw [h]
      obtain ⟨h1, h2⟩ := ih B hB
      refine ⟨?_, h2⟩
      rw [h1, hcons, spanE_singleton, ← sup_assoc, sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 hv)]
    · rw [h]
      have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ zero_mem _)
      have hfr : Module.finrank (ZMod par.2.1) (spanE par a (B ++ [x])) = (B ++ [x]).length := by
        rw [spanE_append, spanE_singleton, List.length_append, List.length_singleton, ← hB]
        have hdis : Disjoint (spanE par a B) (span (ZMod par.2.1) {v}) :=
          (Submodule.disjoint_span_singleton' hv0).2 hv
        have := Submodule.finrank_sup_add_finrank_inf_eq (spanE par a B) (span (ZMod par.2.1) {v})
        rw [hdis.eq_bot, finrank_bot, finrank_span_singleton hv0] at this
        omega
      obtain ⟨h1, h2⟩ := ih (B ++ [x]) hfr
      refine ⟨?_, h2⟩
      rw [h1, spanE_append, hcons, sup_assoc]

/-- **The selection has the span of its input.** -/
theorem sel_span (L : List (Car S)) : spanE par a (sel par a L) = spanE par a L := by
  have := (selFold_spec (par := par) (a := a) L [] (by rw [spanE_nil]; simp)).1
  rwa [spanE_nil, bot_sup_eq] at this

end Sel

/-! ### Carried elements of the kernel -/

section Ker

variable {I : QTMTSymInst S}
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p)}
  {ch : I.H → Fin I.B.D → ZMod I.B.field.p} {k : ℕ}
  (hv : I.ValidOver (decFp I.B.field.p) k) (hρ : I.RepOK (decFp I.B.field.p) ρ)
  (hch : I.CocycleOK (decFp I.B.field.p) ρ ch)
  {π : I.H →* GL (Fin I.enc.c) I.enc.ef.K × Equiv.Perm (Fin I.B.m)}
  {η : π.ker →* Multiplicative (Fin I.a → ZMod I.B.field.p)} (hη : I.EtaOK π η)

theorem forall₂_mem_left'' {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp at hx
  | cons hab _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem forall₂_mem_right'' {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {y : β} (hy : y ∈ l₂) : ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => simp at hy
  | cons hab _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

/-- The elements of `H` represented by a list of carried elements. -/
def imgS (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) (ZMod I.B.field.p))
    (ch : I.H → Fin I.B.D → ZMod I.B.field.p) (L : List (Car S)) : Set I.H :=
  {h | ∃ x ∈ L, CRel ρ ch x h}

include hη in
theorem cEta_eq {x : Car S} {h : I.H} (hx : CRel ρ ch x h) (hh : h ∈ π.ker) :
    decVec (decFp I.B.field.p) I.a (cEta (par I) x) = ηv π.ker η h := by
  rw [ηv_of_mem hh]
  have hxH : I.de x.1 ∈ I.H := by rw [hx.1]; exact h.2
  have e : (⟨I.de x.1, hxH⟩ : I.H) = h := Subtype.ext hx.1
  subst e
  exact hη.2 x.1 hxH hh

include hη in
/-- The span of the coordinates of carried elements of `ker π` is `spanOf` of their elements. -/
theorem spanE_eq {L : List (Car S)} (hL : ∀ x ∈ L, ∃ h, CRel ρ ch x h ∧ h ∈ π.ker) :
    spanE (par I) I.a L = spanOf π.ker η (imgS ρ ch L) := by
  unfold spanE spanVecs spanOf
  congr 1
  ext w
  simp only [Set.mem_ofPred_eq, List.mem_map, imgS]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨h, hxh, hh⟩ := hL x hx
    exact ⟨h, ⟨x, hx, hxh⟩, (cEta_eq hη hxh hh).symm⟩
  · rintro ⟨h, ⟨x, hx, hxh⟩, rfl⟩
    obtain ⟨h', hxh', hh'⟩ := hL x hx
    have : h = h' := Subtype.ext (hxh.1.symm.trans hxh'.1)
    subst this
    exact ⟨_, ⟨x, hx, rfl⟩, cEta_eq hη hxh hh'⟩

theorem imgS_append (L L' : List (Car S)) :
    imgS ρ ch (L ++ L') = imgS ρ ch L ∪ imgS ρ ch L' := by
  ext h
  simp only [imgS, List.mem_append, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx | hx, hxh⟩
    · exact Or.inl ⟨x, hx, hxh⟩
    · exact Or.inr ⟨x, hx, hxh⟩
  · rintro (⟨x, hx, hxh⟩ | ⟨x, hx, hxh⟩)
    · exact ⟨x, Or.inl hx, hxh⟩
    · exact ⟨x, Or.inr hx, hxh⟩

variable [Fact I.B.field.p.Prime]

instance instFactParP : Fact (par I).2.1.Prime := by
  show Fact (parQ I.B).1.Prime
  exact ‹Fact I.B.field.p.Prime›

include hv hρ hch in
theorem imgS_conjs {gs : List (Car S)} {gsH : List I.H} (hgs : List.Forall₂ (CRel ρ ch) gs gsH)
    {B : List (Car S)} (hB : ∀ x ∈ B, ∃ h, CRel ρ ch x h) :
    imgS ρ ch (conjs (par I) gs B) = ⋃ g ∈ gsH, (fun k => g * k * g⁻¹) '' imgS ρ ch B := by
  ext h
  simp only [Set.mem_iUnion, Set.mem_image, imgS, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, hx, hxh⟩
    obtain ⟨g', hg', b, hb, rfl⟩ := mem_conjs hx
    obtain ⟨g, hgH, hgg⟩ := forall₂_mem_left'' hgs hg'
    obtain ⟨k', hbk⟩ := hB b hb
    have hc := cConj_rel hv hρ hch hgg hbk
    have : h = g * k' * g⁻¹ := Subtype.ext (hxh.1.symm.trans hc.1)
    exact ⟨g, hgH, k', ⟨b, hb, hbk⟩, this.symm⟩
  · rintro ⟨g, hgH, k', ⟨b, hb, hbk⟩, rfl⟩
    obtain ⟨g', hg', hgg⟩ := forall₂_mem_right'' hgs hgH
    refine ⟨cConj (par I) g' b, ?_, cConj_rel hv hρ hch hgg hbk⟩
    unfold conjs
    exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨g', hg', rfl⟩, List.mem_map.2 ⟨b, hb, rfl⟩⟩

variable (M : Subgroup I.H) [M.Normal] (hM : M ≤ π.ker)

include hv hρ hch hη hM in
/-- **The span closure** (`transport:local-size`): the returned elements lie in `M`, and the span
`W` of their coordinates contains the coordinates of the input and is a fixed point of the
enlargement by the given generators. -/
theorem kerB_spec (hinj : Function.Injective η) {gs : List (Car S)} {gsH : List I.H}
    (hgs : List.Forall₂ (CRel ρ ch) gs gsH) {K0 : List (Car S)}
    (hK0 : ∀ x ∈ K0, ∃ h, CRel ρ ch x h ∧ h ∈ M) :
    let B := kerB (par I) I.a gs K0
    (∀ x ∈ B, ∃ h, CRel ρ ch x h ∧ h ∈ M) ∧
      spanOf π.ker η (imgS ρ ch K0) ≤ spanOf π.ker η (imgS ρ ch B) ∧
      phi π.ker η gsH (spanOf π.ker η (imgS ρ ch B)) = spanOf π.ker η (imgS ρ ch B) := by
  intro B
  -- the invariant of the rounds
  have hround : ∀ B' : List (Car S), (∀ x ∈ B', ∃ h, CRel ρ ch x h ∧ h ∈ M) →
      (∀ x ∈ round (par I) I.a gs B', ∃ h, CRel ρ ch x h ∧ h ∈ M) ∧
      spanOf π.ker η (imgS ρ ch (round (par I) I.a gs B')) =
        phi π.ker η gsH (spanOf π.ker η (imgS ρ ch B')) := by
    intro B' hB'
    have hconj : ∀ x ∈ B' ++ conjs (par I) gs B', ∃ h, CRel ρ ch x h ∧ h ∈ M := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hB' x hx
      · obtain ⟨g', hg', b, hb, rfl⟩ := mem_conjs hx
        obtain ⟨g, -, hgg⟩ := forall₂_mem_left'' hgs hg'
        obtain ⟨k', hbk, hk'⟩ := hB' b hb
        exact ⟨_, cConj_rel hv hρ hch hgg hbk, (inferInstance : M.Normal).conj_mem _ hk' g⟩
    have hsel : ∀ x ∈ round (par I) I.a gs B', ∃ h, CRel ρ ch x h ∧ h ∈ M := fun x hx =>
      hconj x ((sel_spec_shape _ _ _).2 x hx)
    refine ⟨hsel, ?_⟩
    have hker : ∀ {L : List (Car S)}, (∀ x ∈ L, ∃ h, CRel ρ ch x h ∧ h ∈ M) →
        ∀ x ∈ L, ∃ h, CRel ρ ch x h ∧ h ∈ π.ker := fun hL x hx => by
      obtain ⟨h, h1, h2⟩ := hL x hx
      exact ⟨h, h1, hM h2⟩
    rw [← spanE_eq hη (hker hsel), round, sel_span, spanE_eq hη (hker hconj), imgS_append,
      imgS_conjs hv hρ hch hgs (fun x hx => (hB' x hx).imp fun _ h => h.1)]
    refine spanOf_round hinj ?_ gsH
    rintro h ⟨x, hx, hxh⟩
    obtain ⟨h', hxh', hh'⟩ := hB' x hx
    rw [show h = h' from Subtype.ext (hxh.1.symm.trans hxh'.1)]
    exact hM hh'
  have hsel0 : ∀ x ∈ sel (par I) I.a K0, ∃ h, CRel ρ ch x h ∧ h ∈ M := fun x hx =>
    hK0 x ((sel_spec_shape _ _ _).2 x hx)
  have hiter : ∀ n : ℕ,
      let Bn := (List.range n).foldl (fun B _ => round (par I) I.a gs B) (sel (par I) I.a K0)
      (∀ x ∈ Bn, ∃ h, CRel ρ ch x h ∧ h ∈ M) ∧
        spanOf π.ker η (imgS ρ ch Bn) =
          (phi π.ker η gsH)^[n] (spanOf π.ker η (imgS ρ ch (sel (par I) I.a K0))) := by
    intro n
    induction n with
    | zero => exact ⟨hsel0, rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      obtain ⟨h3, h4⟩ := hround _ h1
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact ⟨h3, by rw [h4, h2, Function.iterate_succ_apply']⟩
  obtain ⟨hB, hW⟩ := hiter (I.a + 1)
  have hkerK0 : ∀ x ∈ K0, ∃ h, CRel ρ ch x h ∧ h ∈ π.ker := fun x hx => by
    obtain ⟨h, h1, h2⟩ := hK0 x hx
    exact ⟨h, h1, hM h2⟩
  have hkerS : ∀ x ∈ sel (par I) I.a K0, ∃ h, CRel ρ ch x h ∧ h ∈ π.ker := fun x hx => by
    obtain ⟨h, h1, h2⟩ := hsel0 x hx
    exact ⟨h, h1, hM h2⟩
  have hS0 : spanOf π.ker η (imgS ρ ch (sel (par I) I.a K0)) = spanOf π.ker η (imgS ρ ch K0) := by
    rw [← spanE_eq hη hkerS, sel_span, spanE_eq hη hkerK0]
  refine ⟨hB, ?_, ?_⟩
  · show _ ≤ spanOf π.ker η (imgS ρ ch ((List.range (I.a + 1)).foldl _ _))
    rw [hW, ← hS0]
    clear hW hB hiter
    generalize spanOf π.ker η (imgS ρ ch (sel (par I) I.a K0)) = W
    induction I.a + 1 with
    | zero => exact le_rfl
    | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_phi _ _)
  · change phi π.ker η gsH (spanOf π.ker η (imgS ρ ch ((List.range (I.a + 1)).foldl
      (fun B _ => round (par I) I.a gs B) (sel (par I) I.a K0)))) = spanOf π.ker η (imgS ρ ch
      ((List.range (I.a + 1)).foldl (fun B _ => round (par I) I.a gs B) (sel (par I) I.a K0)))
    rw [hW, Function.iterate_succ_apply', phi_iterate_fixed]
    exact phi_iterate_fixed _ _

end Ker

end GroupIso.F2Enc
