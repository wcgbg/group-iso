import GroupIso.MatrixGroup.Alg.SysSpec

/-!
# Primitive blocks of a flag factor, and `thm:group-1`: correctness

* `sysBlk_*`: the blocks of the system of a seed decompose the factor, are permuted transitively
  by `H`, contain the seed, lie in one part of every two-part decomposition covering the orbit of
  the seed, and have the dimension computed by `crit`.
* `bestSeed_spec`: the chosen seed has least `crit` among the seeds in `U \ L`.
* `layerBlocks_spec`: the blocks of a factor are permuted transitively, and their stabilisers act
  irreducibly and linearly primitively (`thm:group-1`), by `primitive_of_min`.
* `flagAlg_spec`: the output of the algorithm meets `FlagOut.Spec`.
-/

namespace GroupIso.MatrixGroup.Alg

open GroupIso.GroupIsoSec.ModAlg Module Matrix

variable {p : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

section Sys

variable [Fact p.Prime] {d : ℕ} {budget : ℕ} {gens : List FMat} {Ll Ul : List FVec} {u : FVec}

/-- The block `a` of the system of the seed `u`. -/
def sysBlk (p d budget : ℕ) (gens : List FMat) (Ll : List FVec) (u : FVec) (a : ℕ) :
    Submodule (ZMod p) (Vec p d) :=
  vecSpan p d Ll ⊔ vecSpan p d ((sysOf p d budget gens Ll u).getD a [])

omit [Fact p.Prime] in
theorem sysOf_getD (a : ℕ) (ha : a < (sysOf p d budget gens Ll u).length) :
    (sysOf p d budget gens Ll u).getD a [] =
      (comp (Ss (p := p) (d := d) budget gens Ll u) (Bs (p := p) (d := d) budget gens Ll u).length
        ((reps (Ss (p := p) (d := d) budget gens Ll u)
          (Bs (p := p) (d := d) budget gens Ll u).length).getD a 0)).map fun j =>
            (Bs (p := p) (d := d) budget gens Ll u).getD j [] := by
  have ha' := lt_of_lt_of_eq ha (sysOf_length budget gens Ll u)
  rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ ha']
  simp only [sysOf_eq, List.getElem_map]

theorem sysBlk_eq (a : Fin (sysOf p d budget gens Ll u).length) :
    sysBlk p d budget gens Ll u a = blk (vecSpan p d Ll) (bvec budget gens Ll u) (clsv budget gens Ll u) a := by
  unfold sysBlk blk
  rw [sysOf_getD _ a.2]
  congr 1
  rw [vecSpan, spanVecs]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, List.mem_map, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have hjn := comp_lt _ _ hj
    exact ⟨⟨j, hjn⟩, hj, by simp only [bvec]; rw [List.getD_eq_getElem _ _ hjn]; rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, by simp only [bvec]; rw [List.getD_eq_getElem _ _ k.2]; rfl⟩

theorem sysBlk_fun : (fun a : Fin (sysOf p d budget gens Ll u).length =>
    sysBlk p d budget gens Ll u a) =
      blk (vecSpan p d Ll) (bvec budget gens Ll u) (clsv budget gens Ll u) :=
  funext sysBlk_eq

variable (hs : SeedHyp (p := p) (d := d) budget gens Ll Ul u)
include hs

theorem SeedHyp.hΩ : ∀ g ∈ matGroup p d gens, ∀ j, ∃ j',
    (g : Vec p d →ₗ[ZMod p] Vec p d) (ωvec budget gens u j) = ωvec budget gens u j' := by
  intro g hg j
  obtain ⟨w, hw, e⟩ := orbit_closed gens hs.hgens hs.hbudget hs.mem hg (List.getElem_mem j.2)
  obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hw
  exact ⟨⟨j', hj'⟩, e.symm⟩

theorem SeedHyp.hΩL : ∀ j, ωvec budget gens u j ∉ vecSpan p d Ll :=
  fun j => hs.orbit_notL (List.getElem_mem j.2)

theorem SeedHyp.horb : ∀ j j', ∃ g ∈ matGroup p d gens,
    (g : Vec p d →ₗ[ZMod p] Vec p d) (ωvec budget gens u j) = ωvec budget gens u j' := by
  intro j j'
  obtain ⟨g1, hg1, e1⟩ := hs.orbit_mem (List.getElem_mem j.2)
  obtain ⟨g2, hg2, e2⟩ := hs.orbit_mem (List.getElem_mem j'.2)
  refine ⟨g2 * g1⁻¹, Subgroup.mul_mem _ hg2 (Subgroup.inv_mem _ hg1), ?_⟩
  have e1' : ωvec budget gens u j = _ := e1
  have e2' : ωvec budget gens u j' = _ := e2
  rw [e1', e2', ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← Units.val_mul,
    inv_mul_cancel_right]

theorem sysBlk_decomp : IsDecompRel (vecSpan p d Ll) (vecSpan p d Ul)
    (fun a : Fin (sysOf p d budget gens Ll u).length => sysBlk p d budget gens Ll u a) := by
  rw [sysBlk_fun]
  exact (sys_clsHyp hs).decomp

theorem sysBlk_permuted : IsPermutedBy (matGroup p d gens)
    (fun a : Fin (sysOf p d budget gens Ll u).length => sysBlk p d budget gens Ll u a) := by
  rw [sysBlk_fun]
  exact (sys_clsHyp hs).permuted _ hs.invL hs.hΩ hs.hΩL

theorem sysBlk_transitive : IsTransitiveOn (matGroup p d gens)
    (fun a : Fin (sysOf p d budget gens Ll u).length => sysBlk p d budget gens Ll u a) := by
  rw [sysBlk_fun]
  exact (sys_clsHyp hs).transitive _ hs.invL hs.hΩ hs.hΩL hs.horb

theorem sysBlk_seed : ∃ a : Fin (sysOf p d budget gens Ll u).length,
    (V[d] u) ∈ sysBlk p d budget gens Ll u a := by
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem (orbit_spec gens hs.hgens hs.hbudget hs.mem).2.1
  obtain ⟨a, ha⟩ := (sys_clsHyp hs).mem_some_blk ⟨j, hj⟩ (hs.hΩL ⟨j, hj⟩)
  refine ⟨a, ?_⟩
  have he : ωvec budget gens u ⟨j, hj⟩ = V[d] u := by simp only [ωvec]; exact congrArg _ e
  rw [sysBlk_eq, ← he]
  exact ha

theorem sysBlk_two (Z₀ Z₁ : Submodule (ZMod p) (Vec p d)) (h0 : vecSpan p d Ll ≤ Z₀)
    (h1 : vecSpan p d Ll ≤ Z₁) (h01 : Z₀ ⊓ Z₁ ≤ vecSpan p d Ll)
    (hcov : ∀ g ∈ matGroup p d gens,
      (g : Vec p d →ₗ[ZMod p] Vec p d) (V[d] u) ∈ Z₀ ∨ (g : Vec p d →ₗ[ZMod p] Vec p d) (V[d] u) ∈ Z₁)
    (a : Fin (sysOf p d budget gens Ll u).length) :
    sysBlk p d budget gens Ll u a ≤ Z₀ ∨ sysBlk p d budget gens Ll u a ≤ Z₁ := by
  rw [sysBlk_eq]
  have hcov' : ∀ j, ∃ c : Bool, ωvec budget gens u j ∈ (if c then Z₀ else Z₁) := by
    intro j
    obtain ⟨g, hg, e⟩ := hs.orbit_mem (List.getElem_mem j.2)
    have e' : ωvec budget gens u j = _ := e
    rcases hcov g hg with h | h
    · exact ⟨true, by rw [e']; simpa using h⟩
    · exact ⟨false, by rw [e']; simpa using h⟩
  obtain ⟨c, hc⟩ := (sys_clsHyp hs).refine (fun c : Bool => if c then Z₀ else Z₁)
    (fun c => by cases c <;> simpa) (isIndepRel_bool h0 h1 h01) hcov' a
  cases c
  · exact Or.inr (by simpa using hc)
  · exact Or.inl (by simpa using hc)

theorem sysOf_pos : 0 < (sysOf p d budget gens Ll u).length := by
  obtain ⟨a, -⟩ := sysBlk_seed hs
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) a.2

theorem sysBlk_finrank (a a' : Fin (sysOf p d budget gens Ll u).length) :
    finrank (ZMod p) (sysBlk p d budget gens Ll u a) =
      finrank (ZMod p) (sysBlk p d budget gens Ll u a') :=
  finrank_eq_of_transitive (sysBlk_transitive hs) a a'

omit hs in
theorem crit_eq : crit p d budget gens Ll u = finrank (ZMod p) (sysBlk p d budget gens Ll u 0) := by
  have hh : (sysOf p d budget gens Ll u).headD [] = (sysOf p d budget gens Ll u).getD 0 [] := by
    cases sysOf p d budget gens Ll u <;> rfl
  rw [crit, hh]
  have hB : IsBasisL (p := p) d (FpLA.spanBasis p d (Ll ++ (sysOf p d budget gens Ll u).getD 0 [])) :=
    ⟨FpLA.spanBasis_linearIndependent d _, FpLA.spanBasis_wellFormed d _⟩
  rw [← hB.finrank_eq, vecSpan, FpLA.spanBasis_span, ← vecSpan, vecSpan_append, sysBlk]

theorem sysOf_wf : ∀ l ∈ sysOf p d budget gens Ll u, ∀ v ∈ l, WellFormedVec p 1 d v := by
  intro l hl v hv
  rw [sysOf_eq] at hl
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hl
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
  have hjn := comp_lt _ _ hj
  rw [List.getD_eq_getElem _ _ hjn]
  have hΩ := (selB_spec (p := p) (d := d) Ll (Ωs (p := p) (d := d) budget gens u)).1.subset
    (List.getElem_mem hjn)
  have := (orbit_spec gens hs.hgens hs.hbudget hs.mem).1 _ hΩ
  exact isDigitVec_wf ((mem_allVecs_iff hs.hbudget _).1 this)

end Sys

/-! ### The choice of seed -/

section Seed

variable [Fact p.Prime] {d : ℕ} {budget : ℕ} {gens : List FMat} {Ll Ul : List FVec}

/-- The invariant of the choice of seed. -/
def SeedInv (p d budget : ℕ) (gens : List FMat) (Ll : List FVec) (pre : List FVec)
    (st : ℕ × FVec) : Prop :=
  (∀ c ∈ pre, st.1 ≤ crit p d budget gens Ll c) ∧ (pre = [] → st.1 = d + 1) ∧
    (pre ≠ [] → st.2 ∈ pre ∧ st.1 = crit p d budget gens Ll st.2)

theorem crit_le (u : FVec) : crit p d budget gens Ll u ≤ d := spanBasis_length_le d _

theorem seedInv_fold : ∀ (l pre : List FVec) (st : ℕ × FVec),
    SeedInv p d budget gens Ll pre st →
      SeedInv p d budget gens Ll (pre ++ l) (l.foldl (seedStep p d budget gens Ll) st)
  | [], pre, st, h => by simpa using h
  | c :: l, pre, st, h => by
    rw [List.foldl_cons, show pre ++ c :: l = (pre ++ [c]) ++ l by simp]
    refine seedInv_fold l _ _ ?_
    obtain ⟨hmin, hnil, hne⟩ := h
    unfold seedStep
    split_ifs with hlt
    · refine ⟨fun c' hc' => ?_, fun h => absurd h (by simp), fun _ => ⟨by simp, rfl⟩⟩
      rcases List.mem_append.1 hc' with hc' | hc'
      · exact hlt.le.trans (hmin c' hc')
      · rw [List.mem_singleton.1 hc']
    · refine ⟨fun c' hc' => ?_, fun h => absurd h (by simp), fun _ => ?_⟩
      · rcases List.mem_append.1 hc' with hc' | hc'
        · exact hmin c' hc'
        · rw [List.mem_singleton.1 hc']; omega
      · by_cases hpre : pre = []
        · have := hnil hpre
          have := crit_le (p := p) (d := d) (budget := budget) (gens := gens) (Ll := Ll) c
          omega
        · obtain ⟨h1, h2⟩ := hne hpre
          exact ⟨List.mem_append_left _ h1, h2⟩

/-- **The choice of seed**: a seed of `U \ L` with least `crit`. -/
theorem bestSeed_spec (hne : cands p d budget Ll Ul ≠ []) :
    bestSeed p d budget gens Ll Ul ∈ cands p d budget Ll Ul ∧
      ∀ c ∈ cands p d budget Ll Ul,
        crit p d budget gens Ll (bestSeed p d budget gens Ll Ul) ≤ crit p d budget gens Ll c := by
  have h := seedInv_fold (p := p) (d := d) (budget := budget) (gens := gens) (Ll := Ll)
    (cands p d budget Ll Ul) [] (d + 1, []) ⟨fun _ h => absurd h List.not_mem_nil, fun _ => rfl,
      fun h => absurd rfl h⟩
  rw [List.nil_append] at h
  obtain ⟨hmin, -, hmem⟩ := h
  obtain ⟨h1, h2⟩ := hmem hne
  have hbs : bestSeed p d budget gens Ll Ul =
      ((cands p d budget Ll Ul).foldl (seedStep p d budget gens Ll) (d + 1, [])).2 := rfl
  rw [hbs]
  refine ⟨h1, fun c hc => ?_⟩
  rw [← h2]
  exact hmin c hc

theorem mem_cands {v : FVec} :
    v ∈ cands p d budget Ll Ul ↔ v ∈ allVecs p d budget ∧ (V[d] v) ∈ vecSpan p d Ul ∧
      (V[d] v) ∉ vecSpan p d Ll := by
  have h1 := FpLA.memSpan_iff (p := p) d Ul v
  have h2 := FpLA.memSpan_iff (p := p) d Ll v
  simp only [cands, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
  rw [vecSpan, vecSpan, ← h1, ← h2]
  simp

end Seed

/-! ### The blocks of a factor -/

section Layer

variable [Fact p.Prime] {d : ℕ} {budget : ℕ} {gens : List FMat} {Ll Ul : List FVec}

/-- **The blocks of a flag factor** (item 2 of `thm:group-1`). -/
theorem layerBlocks_spec (hgens : ∀ M ∈ gens, MatOK p d M) (hb : p ^ d ≤ budget)
    (hL : IsInvariant (matGroup p d gens) (vecSpan p d Ll))
    (hU : IsInvariant (matGroup p d gens) (vecSpan p d Ul))
    (hirr : IsIrreducibleRel (matGroup p d gens) (vecSpan p d Ll) (vecSpan p d Ul)) :
    IsDecompRel (k := (layerBlocks p d budget gens Ll Ul).length) (vecSpan p d Ll)
      (vecSpan p d Ul)
      (fun a => vecSpan p d Ll ⊔ vecSpan p d ((layerBlocks p d budget gens Ll Ul).getD a [])) ∧
    IsPermutedBy (matGroup p d gens) (k := (layerBlocks p d budget gens Ll Ul).length)
      (fun a => vecSpan p d Ll ⊔ vecSpan p d ((layerBlocks p d budget gens Ll Ul).getD a [])) ∧
    IsTransitiveOn (matGroup p d gens) (k := (layerBlocks p d budget gens Ll Ul).length)
      (fun a => vecSpan p d Ll ⊔ vecSpan p d ((layerBlocks p d budget gens Ll Ul).getD a [])) ∧
    (∀ a < (layerBlocks p d budget gens Ll Ul).length, IsLinearlyPrimitiveRel
      (stabSub (matGroup p d gens)
        (vecSpan p d Ll ⊔ vecSpan p d ((layerBlocks p d budget gens Ll Ul).getD a [])))
      (vecSpan p d Ll) (vecSpan p d Ll ⊔ vecSpan p d ((layerBlocks p d budget gens Ll Ul).getD a []))) ∧
    ∀ l ∈ layerBlocks p d budget gens Ll Ul, ∀ v ∈ l, WellFormedVec p 1 d v := by
  -- every seed of `U \ L` gives a system
  have hseed : ∀ {v : FVec}, v ∈ cands p d budget Ll Ul →
      SeedHyp (p := p) (d := d) budget gens Ll Ul v := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := mem_cands.1 hv
    exact ⟨hgens, hb, hL, hirr, hU, h1, h2, h3⟩
  have hne : cands p d budget Ll Ul ≠ [] := by
    obtain ⟨x, hxU, hxL⟩ := IsConcreteLE.exists_of_lt hirr.1
    obtain ⟨v, hv, rfl⟩ := allVecs_complete (p := p) hb x
    exact List.ne_nil_of_mem (mem_cands.2 ⟨hv, hxU, hxL⟩)
  obtain ⟨hbest, hmin⟩ := bestSeed_spec (gens := gens) hne
  have hs := hseed hbest
  set u := bestSeed p d budget gens Ll Ul
  have hfun : (fun a : Fin (layerBlocks p d budget gens Ll Ul).length =>
      vecSpan p d Ll ⊔ vecSpan p d ((layerBlocks p d budget gens Ll Ul).getD a [])) =
      fun a : Fin (sysOf p d budget gens Ll u).length => sysBlk p d budget gens Ll u a := rfl
  have hD := sysBlk_decomp hs
  have hP := sysBlk_permuted hs
  have hT := sysBlk_transitive hs
  refine ⟨hfun ▸ hD, hfun ▸ hP, hfun ▸ hT, fun a ha => ?_, sysOf_wf hs⟩
  -- primitivity, by the least seed
  have hpos := sysOf_pos hs
  have hc : ∀ j : Fin (sysOf p d budget gens Ll u).length,
      finrank (ZMod p) (sysBlk p d budget gens Ll u j) = crit p d budget gens Ll u := by
    intro j
    rw [crit_eq, sysBlk_finrank hs j ⟨0, hpos⟩]
  have hY : ∀ x ∈ vecSpan p d Ul, x ∉ vecSpan p d Ll → ∃ Y : Submodule (ZMod p) (Vec p d),
      x ∈ Y ∧ crit p d budget gens Ll u ≤ finrank (ZMod p) Y ∧
      ∀ Z₀ Z₁ : Submodule (ZMod p) (Vec p d), vecSpan p d Ll ≤ Z₀ → vecSpan p d Ll ≤ Z₁ →
        Z₀ ⊓ Z₁ ≤ vecSpan p d Ll →
        (∀ g ∈ matGroup p d gens, (g : Vec p d →ₗ[ZMod p] Vec p d) x ∈ Z₀ ∨
          (g : Vec p d →ₗ[ZMod p] Vec p d) x ∈ Z₁) → Y ≤ Z₀ ∨ Y ≤ Z₁ := by
    intro x hxU hxL
    obtain ⟨v, hv, rfl⟩ := allVecs_complete (p := p) hb x
    have hvc : v ∈ cands p d budget Ll Ul := mem_cands.2 ⟨hv, hxU, hxL⟩
    have hsv := hseed hvc
    obtain ⟨a', ha'⟩ := sysBlk_seed hsv
    refine ⟨sysBlk p d budget gens Ll v a', ha', ?_, fun Z₀ Z₁ h0 h1 h01 hcov =>
      sysBlk_two hsv Z₀ Z₁ h0 h1 h01 hcov a'⟩
    calc crit p d budget gens Ll u ≤ crit p d budget gens Ll v := hmin v hvc
      _ = finrank (ZMod p) (sysBlk p d budget gens Ll v a') := by
        rw [crit_eq, sysBlk_finrank hsv a' ⟨0, sysOf_pos hsv⟩]
  exact primitive_of_min (matGroup p d gens) hD hP (crit p d budget gens Ll u) hc hY ⟨a, ha⟩

end Layer

end GroupIso.MatrixGroup.Alg
