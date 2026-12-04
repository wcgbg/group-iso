import GroupIso.Classical.Alg.Cogen.W7.KerSol

/-!
# The kernel presentation: the greedy choice

`family:representation-reduction`: "successively choose maps whose images are not contained in the sum
already constructed. Simplicity makes each new image disjoint from that sum. Gaussian elimination
therefore computes the direct-sum isomorphism in the statement." The invariant of the greedy
choice (`Inv`): the chosen summands satisfy the first clause of the kernel presentation, the span
of the kept vectors is `den(I)` plus the images of the chosen summands (`Rng`), and these images
form a direct sum modulo `den(I)` (`Indep`); every processed candidate has its image in that span.

* `Rng`, `Indep`: images and independence of a list of summands;
* `kerStep_inv`: one step of the greedy choice preserves the invariant;
* `fold_inv`: the invariant after all candidates.
-/

namespace GroupIso.W7Cogen

open GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg Matrix

variable (I : ReprRedInst) [Fact I.p.Prime] (o : ReprRedOut)

local notation "M[" r ", " n "] " A => decMat (decFp I.p) r n A

/-- The vectors `y` with `y ≡ Σ_e X_e x_e` modulo `den(I)` for summands `e` of `L`. -/
def Rng (L : List (Option (ℕ × Bool) × ℕ × FMat)) : Set (Fin o.modI.dim → ZMod I.p) :=
  {y | ∃ xs : ∀ e : Fin L.length, Fin (I.kerDim L[e]) → ZMod I.p,
    y - ∑ e, I.kerEmb o.modI.dim L[e] (xs e) ∈ I.denOf o.modI}

/-- The images of the summands of `L` form a direct sum modulo `den(I)`. -/
def Indep (L : List (Option (ℕ × Bool) × ℕ × FMat)) : Prop :=
  ∀ xs : ∀ e : Fin L.length, Fin (I.kerDim L[e]) → ZMod I.p,
    ∑ e, I.kerEmb o.modI.dim L[e] (xs e) ∈ I.denOf o.modI → ∀ e, xs e = 0

theorem mem_rng_nil (y : Fin o.modI.dim → ZMod I.p) : y ∈ Rng I o [] ↔ y ∈ I.denOf o.modI := by
  simp only [Rng, Set.mem_ofPred_eq, List.length_nil, Finset.univ_eq_empty, Finset.sum_empty,
    sub_zero]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun e => e.elim0, h⟩⟩

theorem sum_cons {M : Type*} [AddCommMonoid M] (e : Option (ℕ × Bool) × ℕ × FMat)
    (L : List (Option (ℕ × Bool) × ℕ × FMat)) (f : Fin (e :: L).length → M) :
    ∑ i, f i = f ⟨0, Nat.succ_pos _⟩ + ∑ i : Fin L.length, f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ :=
  Fin.sum_univ_succ (n := L.length) f

/-- The family on `e :: L` with first member `v` and then `xs`. -/
def consFam (e : Option (ℕ × Bool) × ℕ × FMat) (L : List (Option (ℕ × Bool) × ℕ × FMat))
    (v : Fin (I.kerDim e) → ZMod I.p) (xs : ∀ i : Fin L.length, Fin (I.kerDim L[i]) → ZMod I.p) :
    ∀ i : Fin (e :: L).length, Fin (I.kerDim (e :: L)[i]) → ZMod I.p
  | ⟨0, _⟩ => v
  | ⟨k + 1, hk⟩ => xs ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem mem_rng_cons (e : Option (ℕ × Bool) × ℕ × FMat) (L : List (Option (ℕ × Bool) × ℕ × FMat))
    (y : Fin o.modI.dim → ZMod I.p) :
    y ∈ Rng I o (e :: L) ↔ ∃ v, y - I.kerEmb o.modI.dim e v ∈ Rng I o L := by
  constructor
  · rintro ⟨xs, hxs⟩
    refine ⟨xs ⟨0, Nat.succ_pos _⟩, fun i => xs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ?_⟩
    rw [sum_cons] at hxs
    rw [sub_sub]
    exact hxs
  · rintro ⟨v, xs, hxs⟩
    refine ⟨consFam I e L v xs, ?_⟩
    rw [sum_cons]
    rw [sub_sub] at hxs
    exact hxs

theorem indep_nil : Indep I o [] := fun _ _ e => e.elim0

theorem indep_cons (e : Option (ℕ × Bool) × ℕ × FMat) (L : List (Option (ℕ × Bool) × ℕ × FMat))
    (hL : Indep I o L) (he : ∀ v, I.kerEmb o.modI.dim e v ∈ Rng I o L → v = 0) :
    Indep I o (e :: L) := by
  intro xs hxs
  rw [sum_cons] at hxs
  have h0 : xs ⟨0, Nat.succ_pos _⟩ = 0 := by
    refine he _ ⟨fun i => -xs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, ?_⟩
    simp only [map_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hxs
  have hrest := hL (fun i => xs ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) (by
    have h0' : I.kerEmb o.modI.dim (e :: L)[(⟨0, Nat.succ_pos _⟩ : Fin (e :: L).length)]
        (xs ⟨0, Nat.succ_pos _⟩) = 0 := by rw [h0, map_zero]
    rw [h0', zero_add] at hxs
    exact hxs)
  rintro ⟨_ | k, hk⟩
  · exact h0
  · exact hrest ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- The invariant of the greedy choice. -/
def Inv (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (st : List (Option (ℕ × Bool) × ℕ × FMat) × List FVec) : Prop :=
  (∀ e ∈ st.1, EntryOK I o ρI e ∧ e.2.1 = 1) ∧
    (∀ y, y ∈ spanVecs (decFp I.p) o.modI.dim st.2 ↔ y ∈ Rng I o st.1) ∧ Indep I o st.1

/-- `den(I) ⊆ Rng L`. -/
theorem den_le_rng (L : List (Option (ℕ × Bool) × ℕ × FMat)) {y : Fin o.modI.dim → ZMod I.p}
    (hy : y ∈ I.denOf o.modI) : y ∈ Rng I o L :=
  ⟨fun _ => 0, by simpa using hy⟩

/-- `Rng L` is invariant under `D` when the summands are equivariant. -/
theorem rng_inv (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (hinv : IsInv (matRepZ ρI) (I.denOf o.modI)) (L : List (Option (ℕ × Bool) × ℕ × FMat))
    (hL : ∀ e ∈ L, EntryOK I o ρI e) (g : I.grp) {y : Fin o.modI.dim → ZMod I.p}
    (hy : y ∈ Rng I o L) : matRepZ ρI g y ∈ Rng I o L := by
  obtain ⟨xs, hxs⟩ := hy
  refine ⟨fun e => I.kerRep L[e] g (xs e), ?_⟩
  have hb : ∀ e : Fin L.length, I.kerEmb o.modI.dim L[e] (I.kerRep L[e] g (xs e)) -
      matRepZ ρI g (I.kerEmb o.modI.dim L[e] (xs e)) ∈ I.denOf o.modI :=
    fun e => (hL _ (List.getElem_mem e.2)).2.1.2.2 g _ trivial
  have hsum := AddSubgroup.sum_mem _ fun e (_ : e ∈ Finset.univ) => hb e
  have h2 := hinv g _ hxs
  rw [map_sub, map_sum] at h2
  have := AddSubgroup.sub_mem _ h2 hsum
  convert this using 1
  rw [Finset.sum_sub_distrib]
  abel

theorem colOfR_mem_of_all {n u : ℕ} {S : List FVec} {Y : FMat}
    (h : ((List.range u).all fun c => FpLA.memSpan I.p n S (colOfR n Y c)) = true) :
    ∀ x, (M[n, u] Y) *ᵥ x ∈ spanVecs (decFp I.p) n S := by
  rw [List.all_eq_true] at h
  intro x
  rw [pi_eq_sum_univ x, Matrix.mulVec_sum]
  refine Submodule.sum_mem _ fun c _ => ?_
  rw [Matrix.mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  have := (FpLA.memSpan_iff n S _).1 (h c (List.mem_range.2 c.2))
  rw [colOfR_dec] at this
  convert this using 2
  funext i
  simp [Pi.single_apply, eq_comm]

theorem spanVecs_append (n : ℕ) (S T : List FVec) :
    spanVecs (decFp I.p) n (S ++ T) = spanVecs (decFp I.p) n S ⊔ spanVecs (decFp I.p) n T := by
  simp only [spanVecs, ← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_append, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

theorem mem_spanVecs_cols {n u : ℕ} (Y : FMat) (y : Fin n → ZMod I.p) :
    y ∈ spanVecs (decFp I.p) n ((List.range u).map (colOfR n Y)) ↔ ∃ x, (M[n, u] Y) *ᵥ x = y := by
  constructor
  · intro hy
    refine Submodule.span_induction (p := fun y _ => ∃ x, (M[n, u] Y) *ᵥ x = y) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
      rw [List.mem_range] at hc
      refine ⟨Pi.single ⟨c, hc⟩ 1, ?_⟩
      rw [← colOfR_dec (p := I.p) n Y ⟨c, hc⟩]
    · exact ⟨0, by simp⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
      exact ⟨x + x', by rw [Matrix.mulVec_add]⟩
    · rintro c _ _ ⟨x, rfl⟩
      exact ⟨c • x, by rw [Matrix.mulVec_smul]⟩
  · rintro ⟨x, rfl⟩
    refine colOfR_mem_of_all I (S := (List.range u).map (colOfR n Y)) ?_ x
    rw [List.all_eq_true]
    intro c hc
    rw [FpLA.memSpan_iff]
    exact Submodule.subset_span ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩

/-- **One step of the greedy choice preserves the invariant**, and afterwards the image of the
processed candidate lies in the span of the kept vectors. -/
theorem kerStep_inv (hI : I.Valid) (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (hP : I.PresRep o.modI ρI) (hinv : IsInv (matRepZ ρI) (I.denOf o.modI))
    (st : List (Option (ℕ × Bool) × ℕ × FMat) × List FVec) (hst : Inv I o ρI st)
    (τ : Option (ℕ × Bool)) (hτ : ∀ u, τ = some u → u.1 < I.t) (Y : FMat)
    (hY : Y ∈ solMats I.p o.modI.dim (I.udim τ) (condsTy I o τ)) :
    Inv I o ρI (kerStep I.p o.modI.dim st (τ, I.udim τ, Y)) ∧
      (∀ x, (M[o.modI.dim, I.udim τ] Y) *ᵥ x ∈
        spanVecs (decFp I.p) o.modI.dim (kerStep I.p o.modI.dim st (τ, I.udim τ, Y)).2) ∧
      spanVecs (decFp I.p) o.modI.dim st.2 ≤
        spanVecs (decFp I.p) o.modI.dim (kerStep I.p o.modI.dim st (τ, I.udim τ, Y)).2 := by
  obtain ⟨ha, hb, hc⟩ := hst
  have hhom : HomK I o ρI τ (M[o.modI.dim, I.udim τ] Y) :=
    (solTy_iff_homK I o hI ρI hP hinv τ hτ _).1 (solMats_sol hY)
  unfold kerStep
  split_ifs with hall
  · exact ⟨⟨ha, hb, hc⟩, colOfR_mem_of_all I hall, le_rfl⟩
  · -- the new summand
    set e : Option (ℕ × Bool) × ℕ × FMat := (τ, 1, Y)
    have hemb : ∀ v, I.kerEmb o.modI.dim e v =
        (M[o.modI.dim, I.udim τ] Y) *ᵥ (v ∘ (e1 (I.udim τ)).symm) :=
      fun v => decMat_mul_one_mulVec I _ _ Y v
    have hspan : ∀ y, y ∈ spanVecs (decFp I.p) o.modI.dim
        (st.2 ++ (List.range (I.udim τ)).map (colOfR o.modI.dim Y)) ↔
        ∃ x, y - (M[o.modI.dim, I.udim τ] Y) *ᵥ x ∈ spanVecs (decFp I.p) o.modI.dim st.2 := by
      intro y
      rw [spanVecs_append, Submodule.mem_sup]
      constructor
      · rintro ⟨a, ha', b, hb', rfl⟩
        obtain ⟨x, rfl⟩ := (mem_spanVecs_cols I Y b).1 hb'
        exact ⟨x, by simpa using ha'⟩
      · rintro ⟨x, hx⟩
        exact ⟨_, hx, _, (mem_spanVecs_cols I Y _).2 ⟨x, rfl⟩, by abel⟩
    -- the span of the kept vectors is invariant and contains `den(I)`
    have hSinv : ∀ (g : I.grp) y, y ∈ spanVecs (decFp I.p) o.modI.dim st.2 →
        rM I o ρI g *ᵥ y ∈ spanVecs (decFp I.p) o.modI.dim st.2 := by
      intro g y hy
      rw [hb] at hy ⊢
      exact rng_inv I o ρI hinv st.1 (fun e he => (ha e he).1) g hy
    have hSden : ∀ y ∈ I.denOf o.modI, y ∈ spanVecs (decFp I.p) o.modI.dim st.2 :=
      fun y hy => (hb y).2 (den_le_rng I o st.1 hy)
    -- simplicity: a vector of `U` mapped into the span is zero
    have hzero : ∀ x, (M[o.modI.dim, I.udim τ] Y) *ᵥ x ∈ spanVecs (decFp I.p) o.modI.dim st.2 →
        x = 0 := by
      let Pre : AddSubgroup (Fin (I.udim τ) → ZMod I.p) :=
        (spanVecs (decFp I.p) o.modI.dim st.2).toAddSubgroup.comap
          (Matrix.mulVecLin (M[o.modI.dim, I.udim τ] Y)).toAddMonoidHom
      have hPre : ∀ g : I.grp, ∀ w ∈ Pre, uM I τ g *ᵥ w ∈ Pre := by
        intro g w hw
        have h1 := hhom.2.2 g w
        have h2 := hSinv g _ hw
        show (M[o.modI.dim, I.udim τ] Y) *ᵥ (uM I τ g *ᵥ w) ∈ spanVecs (decFp I.p) o.modI.dim st.2
        have := Submodule.add_mem _ (hSden _ h1) h2
        simpa using this
      rcases kerType_simple I hI τ hτ Pre hPre with h | h
      · intro x hx
        have : x ∈ Pre := hx
        rwa [h, AddSubgroup.mem_bot] at this
      · exfalso
        apply hall
        rw [List.all_eq_true]
        intro c hc
        rw [FpLA.memSpan_iff, colOfR_dec (p := I.p) _ Y ⟨c, List.mem_range.1 hc⟩]
        have : (Pi.single ⟨c, List.mem_range.1 hc⟩ 1 : Fin (I.udim τ) → ZMod I.p) ∈ Pre := by
          rw [h]; trivial
        exact this
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact ⟨entryOK_of_homK I o ρI τ hτ Y hhom, rfl⟩
      · exact ha e' he'
    · intro y
      rw [hspan, mem_rng_cons]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x ∘ e1 (I.udim τ), ?_⟩
        rw [← hb, hemb]
        convert hx using 3
        funext t
        simp
      · rintro ⟨v, hv⟩
        refine ⟨v ∘ (e1 (I.udim τ)).symm, ?_⟩
        rw [← hb, hemb] at hv
        exact hv
    · refine indep_cons I o e st.1 hc fun v hv => ?_
      rw [← hb, hemb] at hv
      have := hzero _ hv
      funext t
      have := congrFun this (e1 (I.udim τ) t)
      simpa using this
    · intro x
      exact (hspan _).2 ⟨x, by simp⟩
    · intro y hy
      exact (hspan y).2 ⟨0, by simpa using hy⟩

/-- **The invariant after all candidates**, and every candidate has its image in the final
span. -/
theorem fold_inv (hI : I.Valid) (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (hP : I.PresRep o.modI ρI) (hinv : IsInv (matRepZ ρI) (I.denOf o.modI))
    (L : List (Option (ℕ × Bool) × ℕ × FMat))
    (hL : ∀ it ∈ L, ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
      ∃ Y ∈ solMats I.p o.modI.dim (I.udim τ) (condsTy I o τ), it = (τ, I.udim τ, Y)) :
    ∀ st, Inv I o ρI st → Inv I o ρI (L.foldl (kerStep I.p o.modI.dim) st) ∧
      (∀ it ∈ L, ∀ x, (M[o.modI.dim, it.2.1] it.2.2) *ᵥ x ∈
        spanVecs (decFp I.p) o.modI.dim (L.foldl (kerStep I.p o.modI.dim) st).2) ∧
      spanVecs (decFp I.p) o.modI.dim st.2 ≤
        spanVecs (decFp I.p) o.modI.dim (L.foldl (kerStep I.p o.modI.dim) st).2 := by
  induction L with
  | nil => intro st hst; exact ⟨hst, by simp, le_rfl⟩
  | cons it L ih =>
    intro st hst
    obtain ⟨τ, hτ, Y, hY, rfl⟩ := hL it (List.mem_cons_self ..)
    obtain ⟨hst', hit, hle⟩ := kerStep_inv I o hI ρI hP hinv st hst τ hτ Y hY
    obtain ⟨hfin, hall, hle'⟩ := ih (fun it' h => hL it' (List.mem_cons_of_mem _ h)) _ hst'
    refine ⟨hfin, ?_, hle.trans hle'⟩
    intro it' hit'
    rcases List.mem_cons.1 hit' with rfl | hit'
    · exact fun x => hle' (hit x)
    · exact hall it' hit'

end GroupIso.W7Cogen
