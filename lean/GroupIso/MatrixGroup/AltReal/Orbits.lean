import GroupIso.MatrixGroup.AltReal.Letters
import GroupIso.MatrixGroup.AltReal.HomLemma

/-!
# `app:matrix-alternating-realization`: the orbits of the genuine candidate

`app:matrix-alternating-realization`. The orbit of a coordinate difference is the set of all coordinate differences
(`mem_orbO`), and the orbit of a pair `(root j₀ k₀, root j₀ l₀)` is the set of the pairs
`(root j k, root j l)` with `j, k, l` distinct (`mem_orbG`), by the `2`- and `3`-transitivity
of `Alt_a`.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

section Genuine

variable {n a m : ℕ} {gS : List FMat} {ι : matGroup p n gS ≃* alternatingGroup (Fin a)}
  {ε : Tens p a m →ₗ[ZMod p] Vec p n}

theorem mem_allVecs_encV {bud : ℕ} (hb : p ^ n ≤ bud) (x : Vec p n) :
    encV x ∈ allVecs p n bud :=
  (Alg.mem_allVecs_iff hb _).2 (encV_digit x)

omit [Fact p.Prime] in
theorem iota_symm_mem {t : Equiv.Perm (Fin a)} (ht : t ∈ alternatingGroup (Fin a)) :
    ((ι.symm ⟨t, ht⟩ : matGroup p n gS) : GLin (ZMod p) (Vec p n)) ∈ matGroup p n gS :=
  (ι.symm ⟨t, ht⟩).2

/-- **The orbit of a coordinate difference** is the set of coordinate differences. -/
theorem mem_orbO (hgS : ∀ M ∈ gS, MatOK p n M) (h : GenPres (matGroup p n gS) ι ε) (ha : 8 ≤ a)
    (hm : 0 < m) {bud : ℕ} (hb : p ^ n ≤ bud) {j0 k0 : Fin a} (h0 : j0 ≠ k0) (z : FVec) :
    z ∈ Alg.orbit p n bud gS (encV (root ε hm j0 k0)) ↔
      ∃ j k, j ≠ k ∧ z = encV (root ε hm j k) := by
  have hu := mem_allVecs_encV hb (root ε hm j0 k0)
  obtain ⟨hall, hself, hrep, -⟩ := Alg.orbit_spec gS hgS hb hu
  constructor
  · intro hz
    obtain ⟨g, hg, hgz⟩ := hrep z hz
    have hdig := (Alg.mem_allVecs_iff hb z).1 (hall z hz)
    rw [decVec_encV] at hgz
    have := root_smul h hm ⟨g, hg⟩ j0 k0
    refine ⟨_, _, (ι ⟨g, hg⟩ : Equiv.Perm (Fin a)).injective.ne h0, ?_⟩
    rw [← encV_dec hdig, hgz]
    exact congrArg encV this
  · rintro ⟨j, k, hjk, rfl⟩
    obtain ⟨t, ht, ht0, ht1⟩ := alt_two (by omega) h0 hjk
    obtain ⟨w, hw, hwe⟩ := Alg.orbit_closed gS hgS hb hu (iota_symm_mem (ι := ι) ht) hself
    rw [decVec_encV] at hwe
    have := root_smul h hm (ι.symm ⟨t, ht⟩) j0 k0
    rw [iota_symm_apply, ht0, ht1] at this
    have hdig := (Alg.mem_allVecs_iff hb w).1 (hall w hw)
    have : w = encV (root ε hm j k) := by rw [← encV_dec hdig, hwe]; exact congrArg encV this
    rw [← this]; exact hw

/-- **The orbit of a pair of coordinate differences with a common first letter.** -/
theorem mem_orbG (hgS : ∀ M ∈ gS, MatOK p n M) (h : GenPres (matGroup p n gS) ι ε) (ha : 8 ≤ a)
    (hm : 0 < m) {bud : ℕ} (hb : p ^ n ≤ bud) {j0 k0 l0 : Fin a} (h1 : j0 ≠ k0) (h2 : j0 ≠ l0)
    (h3 : k0 ≠ l0) (z : FVec) :
    z ∈ orbG p n bud gS (encV (root ε hm j0 k0)) (encV (root ε hm j0 l0)) ↔
      ∃ j k l, j ≠ k ∧ j ≠ l ∧ k ≠ l ∧ z = encV (root ε hm j k) ++ encV (root ε hm j l) := by
  have hgS' : ∀ M ∈ gS.map (dmat p n), MatOK p (n + n) M := fun M hM => by
    obtain ⟨M₀, hM₀, rfl⟩ := List.mem_map.1 hM; exact dmat_ok hgS hM₀
  have hb' : p ^ (n + n) ≤ bud * bud := by rw [pow_add]; exact Nat.mul_le_mul hb hb
  have hdec : ∀ x y : Vec p n, (V[n + n] (encV x ++ encV y)) = Fin.append x y := fun x y => by
    rw [decVec_append (length_encV x), decVec_encV, decVec_encV]
  have hdig2 : ∀ x y : Vec p n, IsDigitVec p (n + n) (encV x ++ encV y) := fun x y =>
    digit_append (encV_digit x) (encV_digit y)
  have hu : encV (root ε hm j0 k0) ++ encV (root ε hm j0 l0) ∈ allVecs p (n + n) (bud * bud) :=
    (Alg.mem_allVecs_iff hb' _).2 (hdig2 _ _)
  obtain ⟨hall, hself, hrep, -⟩ := Alg.orbit_spec _ hgS' hb' hu
  unfold orbG
  constructor
  · intro hz
    obtain ⟨g', hg', hgz⟩ := hrep z hz
    rw [matGroup_dmat hgS] at hg'
    obtain ⟨g, hg, rfl⟩ := hg'
    have hdig := (Alg.mem_allVecs_iff hb' z).1 (hall z hz)
    rw [hdec, diagHom_apply, dlin_append] at hgz
    have e1 := root_smul h hm ⟨g, hg⟩ j0 k0
    have e2 := root_smul h hm ⟨g, hg⟩ j0 l0
    set σ := (ι ⟨g, hg⟩ : Equiv.Perm (Fin a))
    refine ⟨σ j0, σ k0, σ l0, σ.injective.ne h1, σ.injective.ne h2, σ.injective.ne h3, ?_⟩
    apply digit_eq_of_dec hdig (hdig2 _ _)
    rw [hgz, hdec]
    rw [e1, e2]
  · rintro ⟨j, k, l, hjk, hjl, hkl, rfl⟩
    obtain ⟨t, ht, ht0, ht1, ht2⟩ := alt_three (by omega) h1 h2 h3 hjk hjl hkl
    have hmem : diagHom ((ι.symm ⟨t, ht⟩ : matGroup p n gS) : GLin (ZMod p) (Vec p n)) ∈
        matGroup p (n + n) (gS.map (dmat p n)) := by
      rw [matGroup_dmat hgS]; exact Subgroup.mem_map_of_mem _ (iota_symm_mem ht)
    obtain ⟨w, hw, hwe⟩ := Alg.orbit_closed _ hgS' hb' hu hmem hself
    rw [hdec, diagHom_apply, dlin_append] at hwe
    have e1 := root_smul h hm (ι.symm ⟨t, ht⟩) j0 k0
    have e2 := root_smul h hm (ι.symm ⟨t, ht⟩) j0 l0
    rw [iota_symm_apply, ht0, ht1] at e1
    rw [iota_symm_apply, ht0, ht2] at e2
    have hdig := (Alg.mem_allVecs_iff hb' w).1 (hall w hw)
    have : w = encV (root ε hm j k) ++ encV (root ε hm j l) := by
      apply digit_eq_of_dec hdig (hdig2 _ _)
      rw [hwe, hdec, e1, e2]
    rw [← this]; exact hw

end Genuine

end GroupIso.W4AltDom
