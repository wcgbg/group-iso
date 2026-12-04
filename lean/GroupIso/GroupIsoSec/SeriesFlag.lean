import GroupIso.GroupIsoSec.Cohomology

/-!
# The degree-one flag from a supplied subgroup series (`group:degree-one`)

The proof step of `group:h1-transport` at `group:degree-one`, which supports the supplied-series
clause of the theorem (`group:h1-transport`): "If a characteristic subgroup series for `Q` is
supplied, its intersections with `S` induce a flag by their images in `V_S`. One may compare
restrictions along this flag by the same fibre operation. Its length is at most `1 + log_p |S|`
after repetitions are removed."

With trivial coefficients `D`, `H^1(S, D) = Z^1(S, D) = Hom(V_S, D)` (`h1_trivial_coeff`). For the
intersections `K_i = N_i ∩ S` of the series (an increasing chain of subgroups of `S`), the images
`U_i` of `K_i` in `V_S` form a flag, and comparing restrictions along it is the filtration of
`H^1(S, D)` by the kernels of restriction to `K_i`,
`F_i(D) = {z ∈ Z^1(S, D) : z|_{K_i} = 0} = Hom(V_S / U_i, D)` (`restrFlag`). For `D = F_p` the
spaces `F_i(F_p)` are the annihilators of the `U_i` in `V_S^* = Hom(S, F_p)`, so they determine
the flag `(U_i)`. Here:

* `restrFlag_antitone`, `restrFlag_bot`, `restrFlag_top`: the filtration descends from
  `Z^1(S, D)` (at `K_i = 1`) to `0` (at `K_i = S`);
* `restrFlag_act`: it is invariant under every compatible pair `(α, β)` whose automorphism `β` of
  `S` preserves each `K_i`. (For a characteristic series of `Q` and `β` the restriction of an
  automorphism of `Q` fixing `S`, as for the group `K` of the proof, this holds.)
* `finrank_homFp_le_log`: `dim V_S^* ≤ log_p |S|`, from the surjection `S → (V_S^*)^*`;
* `series_flag_length`: after repetitions are removed, the flag has at most `1 + log_p |S|`
  distinct terms, for every coefficient space `D`.

The last sentence of the paragraph ("The argument also applies starting at any quotient in the
supplied series, with its induced coefficient action") is the same statement for the instance at
the quotient `Q / N_i`.

Not a numbered environment; all proved.
-/

namespace GroupIso.GroupIsoSec

open Module

section SeriesFlag

variable {p : ℕ} [Fact p.Prime] {S : Type*} [Group S]

/-- `V_S^* = Hom(S, F_p) = H^1(S, F_p)`, as the 1-cocycles with trivial coefficients. -/
abbrev homFp (p : ℕ) (S : Type*) [Group S] : Submodule (ZMod p) (S → ZMod p) :=
  Z1 (Representation.trivial (ZMod p) S (ZMod p))

theorem mem_homFp {z : S → ZMod p} : z ∈ homFp p S ↔ ∀ a b, z (a * b) = z a + z b := by
  simp [homFp, mem_Z1]

/-- Evaluation `S → (V_S^*)^*`, `s ↦ (h ↦ h(s))`. -/
def evDual (p : ℕ) (S : Type*) [Group S] : S → Dual (ZMod p) (homFp p S) := fun s =>
  { toFun := fun z => z.1 s
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem evDual_mul (a b : S) : evDual p S (a * b) = evDual p S a + evDual p S b := by
  ext z
  exact mem_homFp.1 z.2 a b

theorem evDual_one : evDual p S 1 = 0 := by
  have h := evDual_mul (p := p) (1 : S) 1
  rw [mul_one] at h
  have : evDual p S 1 + evDual p S 1 - evDual p S 1 = evDual p S 1 - evDual p S 1 := by rw [← h]
  simpa using this

theorem evDual_pow (a : S) (n : ℕ) : evDual p S (a ^ n) = n • evDual p S a := by
  induction n with
  | zero => simp [evDual_one]
  | succ n ih => rw [pow_succ, evDual_mul, ih, succ_nsmul]

variable [Finite S]

/-- The evaluation `S → (V_S^*)^*` is onto: its image is a subspace (it is closed under addition)
whose annihilator in `V_S^*` is zero. -/
theorem evDual_surjective : Function.Surjective (evDual p S) := by
  have hspan : ∀ φ ∈ Submodule.span (ZMod p) (Set.range (evDual p S)), ∃ s, evDual p S s = φ := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem φ h => exact h
    | zero => exact ⟨1, evDual_one⟩
    | add φ ψ _ _ hφ hψ =>
      obtain ⟨a, rfl⟩ := hφ
      obtain ⟨b, rfl⟩ := hψ
      exact ⟨a * b, evDual_mul a b⟩
    | smul c φ _ hφ =>
      obtain ⟨a, rfl⟩ := hφ
      refine ⟨a ^ c.val, ?_⟩
      rw [evDual_pow]
      conv_rhs => rw [← ZMod.natCast_zmod_val c]
      exact (Nat.cast_smul_eq_nsmul (ZMod p) c.val _).symm
  by_cases htop : Submodule.span (ZMod p) (Set.range (evDual p S)) = ⊤
  · intro φ
    exact hspan φ (htop ▸ Submodule.mem_top)
  · exfalso
    obtain ⟨f, hf0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 htop)
    set z := (evalEquiv (ZMod p) (homFp p S)).symm f
    have hz : z = 0 := by
      apply Subtype.ext
      funext s
      have h1 : f (evDual p S s) = 0 := hle (Submodule.subset_span ⟨s, rfl⟩)
      rw [← apply_evalEquiv_symm_apply (ZMod p) (homFp p S) (evDual p S s) f] at h1
      exact h1
    apply hf0
    have : f = evalEquiv (ZMod p) (homFp p S) z := by simp [z]
    rw [this, hz, map_zero]

/-- **`dim V_S ≤ log_p |S|`** (`group:degree-one`): `p^{dim V_S^*} ≤ |S|`. -/
theorem pow_finrank_homFp_le : p ^ finrank (ZMod p) (homFp p S) ≤ Nat.card S := by
  have h := Nat.card_le_card_of_surjective _ (evDual_surjective (p := p) (S := S))
  rwa [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Subspace.dual_finrank_eq] at h

theorem finrank_homFp_le_log : finrank (ZMod p) (homFp p S) ≤ Nat.log p (Nat.card S) :=
  Nat.le_log_of_pow_le (Fact.out : p.Prime).one_lt pow_finrank_homFp_le

end SeriesFlag

section Flag

variable {p : ℕ} [Fact p.Prime] {S : Type*} [Group S]
  (D : Type*) [AddCommGroup D] [Module (ZMod p) D] (K : ℕ → Subgroup S)

/-- The flag of `H^1(S, D) = Z^1(S, D)` (trivial coefficients) induced by the chain `K_i`: the
kernels of restriction to `K_i`, `F_i(D) = {z ∈ Z^1(S, D) : z|_{K_i} = 0}`. -/
def restrFlag (i : ℕ) : Submodule (ZMod p) (S → D) :=
  Z1 (Representation.trivial (ZMod p) S D) ⊓
    { carrier := {z | ∀ s ∈ K i, z s = 0}
      add_mem' := fun hz hw s hs => by simp [hz s hs, hw s hs]
      zero_mem' := fun _ _ => rfl
      smul_mem' := fun c z hz s hs => by simp [hz s hs] }

variable {D K}

theorem mem_restrFlag {i : ℕ} {z : S → D} :
    z ∈ restrFlag (p := p) D K i ↔ (∀ a b, z (a * b) = z a + z b) ∧ ∀ s ∈ K i, z s = 0 := by
  simp [restrFlag, mem_Z1]

/-- The flag descends along an increasing chain. -/
theorem restrFlag_antitone (hK : Monotone K) : Antitone (restrFlag (p := p) D K) :=
  fun _ _ hij _ hz => mem_restrFlag.2 ⟨(mem_restrFlag.1 hz).1,
    fun s hs => (mem_restrFlag.1 hz).2 s (hK hij hs)⟩

/-- At `K_i = 1` the flag is all of `Z^1(S, D)`. -/
theorem restrFlag_bot {i : ℕ} (h : K i = ⊥) :
    restrFlag (p := p) D K i = Z1 (Representation.trivial (ZMod p) S D) := by
  refine le_antisymm inf_le_left fun z hz => ⟨hz, fun s hs => ?_⟩
  rw [h, Subgroup.mem_bot] at hs
  subst hs
  exact Z1_map_one hz

/-- At `K_i = S` the flag is `0`. -/
theorem restrFlag_top {i : ℕ} (h : K i = ⊤) : restrFlag (p := p) D K i = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Submodule.mem_bot]
  funext s
  exact (mem_restrFlag.1 hz).2 s (h ▸ Subgroup.mem_top s)

/-- **The flag is invariant under compatible pairs** (`group:problem-and-main-results`, `group:degree-one`): for an
automorphism `β` of `S` preserving every `K_i` and any linear `α` of `D` (compatibility is automatic
for trivial coefficients), the action `z ↦ α ∘ z ∘ β⁻¹` preserves every `F_i(D)`. -/
theorem restrFlag_act (α : D →ₗ[ZMod p] D) (β : S ≃* S) (hβ : ∀ i s, s ∈ K i ↔ β s ∈ K i)
    (i : ℕ) {z : S → D} (hz : z ∈ restrFlag (p := p) D K i) :
    act1 α β z ∈ restrFlag (p := p) D K i := by
  refine ⟨(act1_mem (ρ := Representation.trivial (ZMod p) S D) α β (fun g v => by simp)).1 hz.1,
    fun s hs => ?_⟩
  have hs' : β.symm s ∈ K i := (hβ i _).2 (by simpa using hs)
  change α (z (β.symm s)) = 0
  rw [(mem_restrFlag.1 hz).2 _ hs', map_zero]

/-- The flag for `D` is determined by the flag for `F_p`: if `F_i(F_p) = F_j(F_p)` then
`F_i(D) = F_j(D)` (restriction kernels are detected by the functionals of `D`). -/
theorem restrFlag_eq_of_eq {i j : ℕ}
    (h : restrFlag (p := p) (ZMod p) K i = restrFlag (ZMod p) K j) :
    restrFlag (p := p) D K i = restrFlag D K j := by
  have key : ∀ {i j : ℕ}, restrFlag (p := p) (ZMod p) K i = restrFlag (ZMod p) K j →
      restrFlag (p := p) D K i ≤ restrFlag D K j := by
    intro i j h z hz
    refine mem_restrFlag.2 ⟨(mem_restrFlag.1 hz).1, fun s hs => ?_⟩
    refine (Module.forall_dual_apply_eq_zero_iff (ZMod p) (z s)).1 fun φ => ?_
    have hφ : (fun x => φ (z x)) ∈ restrFlag (p := p) (ZMod p) K i :=
      mem_restrFlag.2 ⟨fun a b => by rw [(mem_restrFlag.1 hz).1 a b, map_add],
        fun s hs => by rw [(mem_restrFlag.1 hz).2 s hs, map_zero]⟩
    rw [h] at hφ
    exact (mem_restrFlag.1 hφ).2 s hs
  exact le_antisymm (key h) (key h.symm)

variable [Finite S]

/-- **The length of the flag** (`group:degree-one`): after repetitions are removed, the flag
induced by an increasing chain of subgroups `K_i` of `S` has at most `1 + log_p |S|` distinct
terms, for every coefficient space `D`. -/
theorem series_flag_length (hK : Monotone K) :
    (Set.range (restrFlag (p := p) D K)).ncard ≤ Nat.log p (Nat.card S) + 1 := by
  -- the `F_p`-flag: a chain inside `V_S^*`, counted by dimension
  have hFp : (Set.range (restrFlag (p := p) (ZMod p) K)).ncard ≤
      Nat.log p (Nat.card S) + 1 := by
    have hle : ∀ i, restrFlag (p := p) (ZMod p) K i ≤ homFp p S := fun i => inf_le_left
    have hfin : ∀ i, finrank (ZMod p) (restrFlag (p := p) (ZMod p) K i) ≤ Nat.log p (Nat.card S) :=
      fun i => (Submodule.finrank_mono (hle i)).trans finrank_homFp_le_log
    calc (Set.range (restrFlag (p := p) (ZMod p) K)).ncard
        ≤ ((Finset.range (Nat.log p (Nat.card S) + 1) : Finset ℕ) : Set ℕ).ncard := by
          refine Set.ncard_le_ncard_of_injOn (fun W => finrank (ZMod p) W) ?_ ?_
          · rintro _ ⟨i, rfl⟩
            simpa using Nat.lt_succ_of_le (hfin i)
          · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
            rcases le_total i j with h | h
            · exact (Submodule.eq_of_le_of_finrank_eq (restrFlag_antitone hK h) hij.symm).symm
            · exact Submodule.eq_of_le_of_finrank_eq (restrFlag_antitone hK h) hij
      _ = Nat.log p (Nat.card S) + 1 := by rw [Set.ncard_coe_finset, Finset.card_range]
  -- the `D`-flag is a function of the `F_p`-flag
  classical
  refine le_trans ?_ hFp
  refine Set.ncard_le_ncard_of_injOn
    (fun W => if h : ∃ i, restrFlag (p := p) D K i = W then
      restrFlag (p := p) (ZMod p) K (Classical.choose h) else ⊥) ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    have hi' : ∃ i', restrFlag (p := p) D K i' = restrFlag D K i := ⟨i, rfl⟩
    simp only [hi', ↓reduceDIte]
    exact ⟨_, rfl⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hi' : ∃ i', restrFlag (p := p) D K i' = restrFlag D K i := ⟨i, rfl⟩
    have hj' : ∃ j', restrFlag (p := p) D K j' = restrFlag D K j := ⟨j, rfl⟩
    simp only [hi', hj', ↓reduceDIte] at hij
    rw [← Classical.choose_spec hi', ← Classical.choose_spec hj']
    exact restrFlag_eq_of_eq hij
  · -- the `F_p`-flag takes finitely many values (subspaces of a finite space)
    exact Set.toFinite _

end Flag

end GroupIso.GroupIsoSec
