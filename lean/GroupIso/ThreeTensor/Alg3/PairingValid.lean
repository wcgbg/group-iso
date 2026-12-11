import GroupIso.ThreeTensor.Alg3.PairingSpec

/-!
# Transport modulo pairing insertions: validity of the augmented instance

`buildL_valid'`: the instance of `tensor:three-tensor` built from a valid `PairingInst`
(`cubic:pairing-transport`) is valid: a valid presentation of `F_p`, well-formed arrays
and generator matrices, invertible generators (`δ(s)` and the shears `σ(r)`), and
`p^(Σ_i (d_i + b_i)) ≤ budget`, since `b_i = dim B_{i+1}` (`PairingInst.Valid.budget`).
-/

namespace GroupIso.ThreeTensor.Alg3

open Matrix GroupIso.GroupIsoSec.CohomAlg2

theorem prime_valid {p : ℕ} (hp : p.Prime) : (FieldPres.prime p).Valid where
  prime := hp
  deg_pos := by simp [FieldPres.deg, FieldPres.prime]
  monic := rfl
  reduced := by
    intro a ha
    simp only [FieldPres.prime, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact hp.pos
    · exact hp.one_lt
  irreducible := by
    rw [show (FieldPres.prime p) = ⟨p, [0, 1]⟩ from rfl, MTC.primePres_toPoly]
    have : Fact p.Prime := ⟨hp⟩
    exact Polynomial.irreducible_X

theorem prime_deg (p : ℕ) : (FieldPres.prime p).deg = 1 := rfl

theorem prime_q (p : ℕ) : (FieldPres.prime p).q = p := by
  simp [FieldPres.q, prime_deg]
  rfl

theorem wf_grid {p : ℕ} (hp : 0 < p) (n : ℕ) (f : ℕ → ℕ → ℕ) :
    WellFormedMat p 1 n n ((List.range n).map fun x => (List.range n).map fun y => [md p (f x y)]) := by
  refine ⟨by simp, fun r hr => ?_⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  simp only [md, hp, ite_true]
  exact Nat.mod_lt _ hp

theorem wf_arr3 {p : ℕ} (hp : 0 < p) (n₀ n₁ n₂ : ℕ) (f : ℕ → ℕ → ℕ → ℕ) :
    WellFormedArr3 p 1 n₀ n₁ n₂ ((List.range n₀).map fun i => (List.range n₁).map fun j =>
      (List.range n₂).map fun k => [md p (f i j k)]) := by
  refine ⟨by simp, fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun v hv => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hv
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  simp only [md, hp, ite_true]
  exact Nat.mod_lt _ hp

theorem sum_three_le (l : List ℕ) (h : 3 ≤ l.length) : l.getD 0 0 + l.getD 1 0 + l.getD 2 0 ≤ l.sum := by
  match l, h with
  | a :: b :: c :: rest, _ => simp; omega

section Inst

variable {I : PairingInst} [hp : Fact I.p.Prime]

theorem len_eq_finrank₀ :
    (Bs I 0).length = Module.finrank (ZMod I.p) (I.Bsp 0 (I.d 1) (I.d 2)) := by
  rw [← span₀, finrank_span_eq_card (li₀ I), Fintype.card_fin]

theorem len_eq_finrank₁ :
    (Bs I 1).length = Module.finrank (ZMod I.p) (I.Bsp 1 (I.d 0) (I.d 2)) := by
  rw [← span₁, finrank_span_eq_card (li₁ I), Fintype.card_fin]

theorem len_eq_finrank₂ :
    (Bs I 2).length = Module.finrank (ZMod I.p) (I.Bsp 2 (I.d 0) (I.d 1)) := by
  rw [← span₂, finrank_span_eq_card (li₂ I), Fintype.card_fin]

theorem budget_le (hI : I.Valid) :
    (FieldPres.prime I.p).q ^ ((I.d 0 + (Bs I 0).length) + (I.d 1 + (Bs I 1).length) +
      (I.d 2 + (Bs I 2).length)) ≤ I.base.budget := by
  rw [prime_q]
  refine le_trans (Nat.pow_le_pow_right hp.out.pos ?_) hI.budget
  rw [len_eq_finrank₀, len_eq_finrank₁, len_eq_finrank₂]
  have := sum_three_le I.base.dims hI.three
  simp only [PairingInst.d, QTMTInst.d] at this ⊢
  omega

include hp in
theorem codes_exist (hI : I.Valid) : ∀ t ∈ (buildL I).gens, ∃ g, (buildL I).Codes t g := by
  obtain ⟨rp, hrp⟩ := hI.base.2.2.rep
  intro t ht
  have hlen : I.base.reps.length = I.base.gens.length := hI.base.2.2.reps_len
  rcases List.mem_append.1 ht with ht' | ht'
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.1 ht'
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hR
    have hj' : j < I.base.gens.length := hlen ▸ hj
    obtain ⟨σ, hσ⟩ := hI.base.2.2.perms _ (List.getElem_mem hj')
    obtain ⟨e1, e2, e3⟩ := decode_tripD rp hI hrp hj' hσ
    rw [List.getD_eq_getElem _ _ hj] at e1 e2 e3
    exact ⟨_, (codes_gamI _ _).2 ⟨e1.symm, e2.symm, e3.symm⟩⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht'
    obtain ⟨e1, e2, e3⟩ := decode_tripS (I := I) e
    exact ⟨_, (codes_gamI _ _).2 ⟨e1.symm, e2.symm, e3.symm⟩⟩

end Inst

/-- **The augmented instance is valid** (`cubic:pairing-transport`). -/
theorem buildL_valid' (I : PairingInst) (hI : I.Valid) : (buildL I).Valid := by
  have : Fact I.p.Prime := ⟨hI.base.1⟩
  have hp0 : 0 < I.p := hI.base.1.pos
  refine ⟨prime_valid hI.base.1, ?_, ?_, codes_exist hI, ?_, budget_le hI⟩
  · exact wf_arr3 hp0 _ _ _ _
  · exact wf_arr3 hp0 _ _ _ _
  · intro t ht
    rcases List.mem_append.1 ht with ht' | ht'
    · obtain ⟨R, -, rfl⟩ := List.mem_map.1 ht'
      exact ⟨wf_grid hp0 _ _, wf_grid hp0 _ _, wf_grid hp0 _ _⟩
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 ht'
      exact ⟨wf_grid hp0 _ _, wf_grid hp0 _ _, wf_grid hp0 _ _⟩

end GroupIso.ThreeTensor.Alg3
