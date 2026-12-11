import GroupIso.Deg2.Alg.Sem
import GroupIso.Deg2.Alg.Algorithm
import GroupIso.Algo.FpLinAlg.Spec
import GroupIso.Cited.Algorithmic.Sims71

/-!
# Correctness of the recursive transporter

`rewrite:common-algorithm`, `sec:deg2` (`transport:tree`) and `prelim:transporter-unions`
(`transport:union`). The local steps `startF`, `resumeF` satisfy the rules of the machine
(`GroupIso.Deg2.Alg.Rules`) for the invariants of the calls, given the specifications of the steps
(`AlgsOK`), so `run_correct` applies. The potential is the weight of the proof of `transport:tree`:
a call with parameters `b, v, m` has potential `4 p^{k₀(b + λ v)} (2m - 1)` with `k₀ = 12 r`; a
quotient call and its fibre have dimensions adding to `m`, and a split into at most `2^b` cosets
lowers `b` by a factor `(3r - 1)/(3r)` in both children, which pays for all cosets.

This file: lists of permutations, the base case B1 and succinct generating sets.
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-! ### Lists of permutations -/

section Perms

variable {m : ℕ}

theorem map_decPerm_of_forall₂ {gs : List (List ℕ)} {gs' : List (Equiv.Perm (Fin m))}
    (h : List.Forall₂ (PermRep m) gs gs') : gs.map (decPerm m) = gs' := by
  induction h with
  | nil => rfl
  | cons hab _ ih => simp [decPerm_eq hab, ih]

theorem forall₂_decPerm {gs : List (List ℕ)} (h : PermsOK m gs) :
    List.Forall₂ (PermRep m) gs (gs.map (decPerm m)) := by
  induction gs with
  | nil => exact List.Forall₂.nil
  | cons l gs ih =>
    obtain ⟨σ, hσ⟩ := h l (List.mem_cons_self ..)
    exact List.Forall₂.cons (by rw [decPerm_eq hσ]; exact hσ)
      (ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl'))

theorem closure_eq_genGroup {gs : List (List ℕ)} {gs' : List (Equiv.Perm (Fin m))}
    (h : List.Forall₂ (PermRep m) gs gs') : Subgroup.closure {g | g ∈ gs'} = genGroup m gs := by
  rw [genGroup_eq_closure_decPerm (permsOK_of_forall₂ h), map_decPerm_of_forall₂ h]

theorem decPerm_permRep {l : List ℕ} (h : ∃ σ, PermRep m l σ) : PermRep m l (decPerm m l) := by
  obtain ⟨σ, hσ⟩ := h
  rw [decPerm_eq hσ]; exact hσ

theorem decPerm_mem_genGroup {gs : List (List ℕ)} {l : List ℕ} (hl : l ∈ gs)
    (h : ∃ σ, PermRep m l σ) : decPerm m l ∈ genGroup m gs :=
  mem_genGroup_of_permRep hl (decPerm_permRep h)

theorem genGroup_le {gs : List (List ℕ)} {K : Subgroup (Equiv.Perm (Fin m))}
    (h : ∀ l ∈ gs, ∀ σ, PermRep m l σ → σ ∈ K) : genGroup m gs ≤ K := by
  rw [genGroup, Subgroup.closure_le]
  rintro σ ⟨l, hl, hσ⟩
  exact h l hl σ hσ

theorem genGroup_mono {gs gs' : List (List ℕ)} (h : ∀ l ∈ gs, l ∈ gs') :
    genGroup m gs ≤ genGroup m gs' :=
  genGroup_le fun l hl _ hσ => mem_genGroup_of_permRep (h l hl) hσ

theorem permInvL_decPerm {σl : List ℕ} (hσ : ∃ σ, PermRep m σl σ) :
    PermRep m (permInvL m σl) (decPerm m σl)⁻¹ :=
  permRep_permInvL (decPerm_permRep hσ)

/-- `log₂ |G| ≤ m²` for a group of permutations of `Fin m`. -/
theorem log_card_le {G : Subgroup (Equiv.Perm (Fin m))} : Nat.log 2 (Nat.card G) ≤ m * m := by
  have h1 : Nat.card G ≤ m ^ m := by
    calc Nat.card G ≤ Nat.card (Equiv.Perm (Fin m)) := Subgroup.card_le_card_group G
      _ = m.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
      _ ≤ m ^ m := Nat.factorial_le_pow m
  have h2 : m ^ m ≤ 2 ^ (m * m) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le m
  calc Nat.log 2 (Nat.card G) ≤ Nat.log 2 (2 ^ (m * m)) := Nat.log_mono_right (h1.trans h2)
    _ = m * m := Nat.log_pow (by norm_num) _

end Perms

theorem getD_mem_of_lt {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

/-! ### Succinct generating sets -/

/-- The specification of `sims71_succinctGens` on tuples. -/
def SgOK (sg : ℕ × List (List ℕ) → List ℕ) : Prop :=
  ∀ m gs, PermsOK m gs → (PermGrp.mk m gs).SuccinctSpec (sg (m, gs))

theorem compress_spec {sg : ℕ × List (List ℕ) → List ℕ} (hsg : SgOK sg) {m : ℕ}
    {gs : List (List ℕ)} (hgs : PermsOK m gs) :
    (∀ l ∈ compress sg m gs, l ∈ gs) ∧ genGroup m (compress sg m gs) = genGroup m gs ∧
      (compress sg m gs).length ≤ m * m := by
  obtain ⟨hidx, hlen, hcl⟩ := hsg m gs hgs
  have hmem : ∀ l ∈ compress sg m gs, l ∈ gs := by
    intro l hl
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
    exact getD_mem_of_lt (hidx i hi) []
  refine ⟨hmem, le_antisymm (genGroup_mono hmem) ?_, ?_⟩
  · have : PermGrp.G ⟨m, gs⟩ = genGroup m gs := rfl
    rw [← this, ← hcl, Subgroup.closure_le]
    rintro σ ⟨i, hi, rfl⟩
    exact decPerm_mem_genGroup (List.mem_map.2 ⟨i, hi, rfl⟩) (hgs _ (getD_mem_of_lt (hidx i hi) []))
  · rw [compress, List.length_map]
    exact hlen.trans log_card_le

/-! ### Base case B1 -/

variable {R : RootPar} {f : CallSt}

theorem zeroQ_iff_le (hf : Pre f R) :
    zeroQ f = true ↔ f.1.Nsp (decFp (pOf f)) ≤ f.1.Psp (decFp (pOf f)) := by
  have hv := pre_validM hf
  have := fact_prime hf
  have hlen : (cxOf f).length = f.1.D :=
    (hv.vecs_wf f.1.x (List.mem_append_right _ (List.mem_cons_self ..))).1
  unfold zeroQ
  rw [List.all_eq_true, QTMTInst.Nsp, spanVecs, Submodule.span_le]
  simp only [cNOf, cPOf, cpOf, hlen]
  constructor
  · rintro h _ ⟨v, hv, rfl⟩; exact (FpLA.memSpan_iff _ _ _).1 (h v hv)
  · intro h v hv; exact (FpLA.memSpan_iff _ _ _).2 (h ⟨v, hv, rfl⟩)

theorem mOf_eq_zero_iff (hf : Pre f R) :
    mOf f = 0 ↔ f.1.Nsp (decFp (pOf f)) ≤ f.1.Psp (decFp (pOf f)) := by
  have hPN : f.1.Psp (decFp (pOf f)) ≤ f.1.Nsp (decFp (pOf f)) := (pre_validM hf).P_le_N
  have := fact_prime hf
  rw [mOf]
  constructor
  · intro h0
    exact (Submodule.eq_of_le_of_finrank_le hPN (by omega)).symm.le
  · intro hle
    rw [le_antisymm hle hPN]; simp

/-- **Base case B1** (`rewrite:common-algorithm`): when `Q = 0` the answer is `H` itself. -/
theorem post_zero (hf : Pre f R) (hz : zeroQ f = true) :
    Post f R (some (idL (cmOf f), cgensOf f)) := by
  have htr := tr_eq_grp hf ((zeroQ_iff_le hf).1 hz)
  have hperm : PermsOK R.m f.1.gens := (pre_validM hf).perms
  rw [show cmOf f = R.m from hf.m_eq]
  refine ⟨⟨1, permRep_idL, (grp f R.m).one_mem, htr ▸ (grp f R.m).one_mem,
    f.1.gens.map (decPerm R.m), forall₂_decPerm hperm, fun g hg => ?_, fun h => ?_⟩, ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
    exact decPerm_mem_genGroup hl (hperm l hl)
  · rw [one_mul, htr, ← genGroup_eq_closure_decPerm hperm]
    exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
  · intro w gs hout
    cases hout
    exact hf.size.gens

end GroupIso.Deg2.Alg
