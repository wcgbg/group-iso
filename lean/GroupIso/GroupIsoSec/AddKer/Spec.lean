import GroupIso.GroupIsoSec.AddKer.Lists
import GroupIso.GroupIsoSec.AddKer.Luks
import GroupIso.Cited.Algorithmic.Sims71

/-!
# `struct:additive-kernel`: correctness

`prelim:homomorphism-kernels`. `addKerAlg_spec`: for a valid instance and a correct normal closure
algorithm, `addKerAlg` returns a basis of `η(H)` (Gaussian elimination on the generator
values), lifts of the basis vectors (the corresponding generators), and generators of `ker η`:
the normal closure in `H` of the relators `h_i^p`, `[h_i, h_j]` and `u w_u⁻¹`
(`ker_le_of_relators`, [Luks92, Lemma 4.2]).
-/

namespace GroupIso.GroupIsoSec.AddKer

open Equiv GroupIso.GroupIsoSec.SmallSubsetAlg

theorem sum_range_eq_sum_fin {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ j : Fin n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

theorem sum_fin_congr {M : Type*} [AddCommMonoid M] {n N : ℕ} (h : n = N) (f : ℕ → M) :
    ∑ i : Fin n, f i = ∑ i : Fin N, f i := by
  subst h; rfl

variable {I : AddKerInst}

/-! ### The generators as elements of `H` -/

/-- The decoded generator `s_k` lies in `H` (it is `1` past the end of the list). -/
theorem decPerm_getD_mem (hP : PermsOK I.m I.gens) (k : ℕ) :
    decPerm I.m (I.gens.getD k []) ∈ genGroup I.m I.gens := by
  by_cases hk : k < I.gens.length
  · rw [List.getD_eq_getElem _ _ hk]
    obtain ⟨σ, hσ⟩ := hP _ (List.getElem_mem hk)
    rw [decPerm_eq hσ]
    exact mem_genGroup_of_permRep (List.getElem_mem hk) hσ
  · rw [List.getD_eq_default _ _ (not_lt.1 hk)]
    unfold decPerm
    split
    · next h =>
      have hm : I.m = 0 := by simpa using h.choose_spec.1.symm
      have : h.choose = 1 := Equiv.ext fun i => absurd i.isLt (by omega)
      rw [this]
      exact Subgroup.one_mem _
    · exact Subgroup.one_mem _

/-- The generator `s_k` as an element of `H`. -/
noncomputable def gen (hP : PermsOK I.m I.gens) (k : ℕ) : genGroup I.m I.gens :=
  ⟨decPerm I.m (I.gens.getD k []), decPerm_getD_mem hP k⟩

theorem permRep_gen (hP : PermsOK I.m I.gens) {k : ℕ} (hk : k < I.gens.length) :
    PermRep I.m (I.gens.getD k []) (gen hP k).1 := by
  rw [List.getD_eq_getElem _ _ hk]
  obtain ⟨σ, hσ⟩ := hP _ (List.getElem_mem hk)
  show PermRep I.m _ (decPerm I.m (I.gens.getD k []))
  rw [List.getD_eq_getElem _ _ hk, decPerm_eq hσ]
  exact hσ

theorem eta_gen (hP : PermsOK I.m I.gens) (hlen : I.eta.length = I.gens.length)
    {η : genGroup I.m I.gens →* Multiplicative (Fin I.mB → ZMod I.p)} (hη : I.EtaOK η)
    {k : ℕ} (hk : k < I.gens.length) :
    (η (gen hP k)).toAdd = decVec (decFp I.p) I.mB (I.eta.getD k []) := by
  have hσ := permRep_gen hP hk
  rw [List.getD_eq_getElem _ _ hk] at hσ
  have := hη k hk _ hσ
  rw [getD_map_of_lt _ _ _ (by rw [hlen]; exact hk)] at this
  rw [show gen hP k = ⟨(gen hP k).1, _⟩ from rfl, this, List.getD_eq_getElem _ _ (by omega)]
  rfl

/-- The listed generators generate `H`. -/
theorem closure_gen (hP : PermsOK I.m I.gens) :
    Subgroup.closure (Set.range fun k : Fin I.gens.length => gen hP k) = ⊤ := by
  rw [eq_top_iff]
  change (⊤ : Subgroup (Subgroup.closure {σ | ∃ l ∈ I.gens, PermRep I.m l σ})) ≤ _
  rw [← Subgroup.closure_closure_coe_preimage]
  refine Subgroup.closure_mono ?_
  rintro x ⟨l, hl, hx⟩
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
  refine ⟨⟨k, hk⟩, Subtype.ext ?_⟩
  have := permRep_gen hP hk
  rw [List.getD_eq_getElem _ _ hk] at this
  exact (hx.unique this).symm

/-! ### The relators -/

section Relators

variable (hP : PermsOK I.m I.gens) (hlen : I.eta.length = I.gens.length)
  {η : genGroup I.m I.gens →* Multiplicative (Fin I.mB → ZMod I.p)}

include hlen in
theorem lt_of_mem_sel {k : ℕ} (hk : k ∈ selIdx I.p I.mB I.eta) : k < I.gens.length :=
  hlen ▸ mem_selIdx hk

/-- The word `w_u = Π_i h_i^{c_i}` for the generator `u = s_k`, as an element of `H`. -/
noncomputable def wordG (k : ℕ) : genGroup I.m I.gens :=
  ((List.range (liftsOf I).length).map fun i =>
    gen hP ((selIdx I.p I.mB I.eta).getD i 0) ^
      (coefK I.p I.mB (basisOf I) (I.eta.getD k [])).getD i 0).prod

include hlen in
theorem permRep_wordG (k : ℕ) :
    PermRep I.m (wordN I.m (liftsOf I) (coefK I.p I.mB (basisOf I) (I.eta.getD k [])))
      (wordG hP k).1 := by
  have h := permRep_wordN (n := I.m) (hs := liftsOf I)
    (f := fun i => (gen hP ((selIdx I.p I.mB I.eta).getD i 0)).1) (fun i hi => by
      have hi' : i < (selIdx I.p I.mB I.eta).length := by simpa [liftsOf] using hi
      rw [liftsOf, getD_map_of_lt _ _ _ hi', List.getD_eq_getElem _ _ hi']
      exact permRep_gen hP (lt_of_mem_sel hlen (List.getElem_mem hi')))
    (coefK I.p I.mB (basisOf I) (I.eta.getD k []))
  rw [wordG, Subgroup.val_list_prod, List.map_map]
  exact h

variable [Fact I.p.Prime]

include hlen in
/-- `η(w_u) = η(u)`: the coefficients solve `η(u) = Σ_i c_i b_i`. -/
theorem eta_wordG (hη : I.EtaOK η) {k : ℕ} (hk : k < I.gens.length) :
    η (wordG hP k) = η (gen hP k) := by
  apply Multiplicative.toAdd.injective
  rw [eta_gen hP hlen hη hk, wordG, map_list_prod, toAdd_list_sum, List.map_map, List.map_map]
  have hmem : decVec (decFp I.p) I.mB (I.eta.getD k []) ∈
      spanVecs (decFp I.p) I.mB (basisOf I) := by
    rw [show basisOf I = selVecs I.p I.mB I.eta from rfl, selVecs_span]
    refine Submodule.subset_span ⟨_, ?_, rfl⟩
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  rw [← coefK_spec I.mB (basisOf I) _ hmem, sum_range_eq_sum_fin]
  simp only [Function.comp_def]
  have hl : (liftsOf I).length = (basisOf I).length := by simp [liftsOf, basisOf]
  rw [sum_fin_congr hl (fun i => Multiplicative.toAdd (η (gen hP ((selIdx I.p I.mB I.eta).getD i 0) ^
      (coefK I.p I.mB (basisOf I) (I.eta.getD k [])).getD i 0)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (i : ℕ) < (selIdx I.p I.mB I.eta).length := by simpa [basisOf] using i.isLt
  rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod I.p),
    eta_gen hP hlen hη (lt_of_mem_sel hlen (List.getD_eq_getElem _ 0 hi ▸ List.getElem_mem hi)),
    List.getD_eq_getElem _ _ hi]
  rw [Fin.getElem_fin]
  simp only [basisOf, List.getElem_map]

include hP hlen in
/-- Every relator lists a permutation of `H` in the kernel of `η`. -/
theorem relators_spec (hη : I.EtaOK η) :
    ∀ r ∈ relators I, ∃ σ : genGroup I.m I.gens, PermRep I.m r σ.1 ∧ η σ = 1 := by
  intro r hr
  simp only [relators, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range] at hr
  rcases hr with (⟨h, hh, rfl⟩ | ⟨h, hh, h', hh', rfl⟩) | ⟨k, hk, rfl⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hh
    refine ⟨gen hP k ^ I.p, ?_, ?_⟩
    · rw [Subgroup.coe_pow]
      exact permRep_powN (permRep_gen hP (lt_of_mem_sel hlen hk)) _
    · apply Multiplicative.toAdd.injective
      rw [map_pow, toAdd_pow, toAdd_one]
      funext x
      simp
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hh
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hh'
    refine ⟨gen hP k * gen hP k' * (gen hP k' * gen hP k)⁻¹, ?_, ?_⟩
    · exact permRep_commN (permRep_gen hP (lt_of_mem_sel hlen hk))
        (permRep_gen hP (lt_of_mem_sel hlen hk'))
    · rw [map_mul, map_inv, map_mul, map_mul, mul_comm (η (gen hP k')), mul_inv_cancel]
  · refine ⟨gen hP k * (wordG hP k)⁻¹, ?_, ?_⟩
    · exact permRep_mulN (permRep_gen hP hk) (permRep_invN (permRep_wordG hP hlen k))
    · rw [map_mul, map_inv, eta_wordG hP hlen hη hk, mul_inv_cancel]

end Relators

/-! ### Correctness -/

/-- The specification of a normal closure algorithm, as in
`GroupIso.Cited.sims71_normalClosure`. -/
def NCSpec (nc : PermGrp × List (List ℕ) → ElemsOut) : Prop :=
  ∀ (G : PermGrp) (T : List (List ℕ)), G.Valid → PermsOK G.m T →
    (∀ t ∈ T, decPerm G.m t ∈ G.G) →
      GensOutSpec G.m G.gens (nc (G, T)) (conjClosureIn G.G {x | ∃ t ∈ T, decPerm G.m t = x})

/-- **Correctness of the algorithm of `struct:additive-kernel`** (`prelim:homomorphism-kernels`). -/
theorem addKerAlg_spec {nc : PermGrp × List (List ℕ) → ElemsOut} (hnc : NCSpec nc)
    (I : AddKerInst) (hI : I.Valid) : I.Spec (addKerAlg nc I) := by
  obtain ⟨hp, hP, hlen, -, -⟩ := hI
  have := Fact.mk hp
  intro η hη
  have hrel := relators_spec hP hlen hη
  let T : Set (Equiv.Perm (Fin I.m)) := {x | ∃ t ∈ relators I, decPerm I.m t = x}
  have hTG : ∀ x ∈ T, ∃ σ : genGroup I.m I.gens, σ.1 = x ∧ η σ = 1 := by
    rintro x ⟨r, hr, rfl⟩
    obtain ⟨σ, hσ, hησ⟩ := hrel r hr
    exact ⟨σ, (decPerm_eq hσ).symm, hησ⟩
  -- the span of `η(H)`
  have hspan : spanVecs (decFp I.p) I.mB I.eta =
      Submodule.span (ZMod I.p) (Set.range fun h : genGroup I.m I.gens => (η h).toAdd) := by
    apply le_antisymm
    · rw [spanVecs, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      have hk' : k < I.gens.length := hlen ▸ hk
      refine Submodule.subset_span ⟨gen hP k, ?_⟩
      show Multiplicative.toAdd (η (gen hP k)) = _
      rw [eta_gen hP hlen hη hk', List.getD_eq_getElem _ _ hk]
    · rw [Submodule.span_le]
      rintro _ ⟨h, rfl⟩
      have key : ∀ x (hx : x ∈ Subgroup.closure {σ | ∃ l ∈ I.gens, PermRep I.m l σ}),
          (η ⟨x, hx⟩).toAdd ∈ spanVecs (decFp I.p) I.mB I.eta := by
        intro x hx
        induction hx using Subgroup.closure_induction with
        | mem y hy =>
          obtain ⟨l, hl, hly⟩ := hy
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
          have hy' : (⟨y, Subgroup.subset_closure ⟨_, hl, hly⟩⟩ : genGroup I.m I.gens) =
              gen hP k := by
            refine Subtype.ext ?_
            have := permRep_gen hP hk
            rw [List.getD_eq_getElem _ _ hk] at this
            exact hly.unique this
          rw [hy', eta_gen hP hlen hη hk]
          refine Submodule.subset_span ⟨_, ?_, rfl⟩
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem _
        | one =>
          rw [show (⟨1, _⟩ : genGroup I.m I.gens) = 1 from rfl, map_one, toAdd_one]
          exact Submodule.zero_mem _
        | mul x y hx hy ihx ihy =>
          rw [show (⟨x * y, _⟩ : genGroup I.m I.gens) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul,
            toAdd_mul]
          exact Submodule.add_mem _ ihx ihy
        | inv x hx ih =>
          rw [show (⟨x⁻¹, _⟩ : genGroup I.m I.gens) = (⟨x, hx⟩)⁻¹ from rfl, map_inv, toAdd_inv]
          exact Submodule.neg_mem _ ih
      exact key h.1 h.2
  refine ⟨selVecs_linearIndependent I.mB I.eta, ?_, ?_, ?_⟩
  · show spanVecs (decFp I.p) I.mB (selVecs I.p I.mB I.eta) = _
    rw [selVecs_span, hspan]
  · refine ⟨(selIdx I.p I.mB I.eta).map (gen hP), ?_, ?_⟩
    · show List.Forall₂ _ ((selIdx I.p I.mB I.eta).map fun k => I.gens.getD k []) _
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun k hk => permRep_gen hP (lt_of_mem_sel hlen hk)
    · show List.Forall₂ _ ((selIdx I.p I.mB I.eta).map fun k => I.eta.getD k []) _
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact List.forall₂_same.2 fun k hk => (eta_gen hP hlen hη (lt_of_mem_sel hlen hk)).symm
  · -- the kernel
    have hTperm : PermsOK I.m (relators I) := fun r hr => by
      obtain ⟨σ, hσ, -⟩ := hrel r hr
      exact ⟨σ.1, hσ⟩
    have hTmem : ∀ t ∈ relators I, decPerm I.m t ∈ (⟨I.m, I.gens⟩ : PermGrp).G := by
      intro r hr
      obtain ⟨σ, hσ, -⟩ := hrel r hr
      rw [decPerm_eq hσ]
      exact σ.2
    obtain ⟨⟨-, ks, hks, heval⟩, hcl⟩ := hnc ⟨I.m, I.gens⟩ (relators I) hP hTperm hTmem
    refine ⟨ks, hks, fun g => ?_⟩
    have hcl' : g ∈ Subgroup.closure {x | x ∈ ks} ↔ g ∈ conjClosureIn (genGroup I.m I.gens) T := by
      have := congrArg (g ∈ ·) hcl
      simp only [eq_iff_iff] at this
      rw [← heval]
      exact this
    rw [hcl']
    let G := genGroup I.m I.gens
    let C := conjClosureIn G T
    have hCG : C ≤ G := conjClosureIn_le (fun x hx => by
        obtain ⟨σ, rfl, -⟩ := hTG x hx
        exact σ.2)
      (fun g hg x hx => G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg))
    let L : Subgroup (Equiv.Perm (Fin I.m)) := η.ker.map G.subtype
    have hCL : C ≤ L := by
      refine conjClosureIn_le (fun x hx => ?_) (fun g hg x hx => ?_)
      · obtain ⟨σ, rfl, hσ⟩ := hTG x hx
        exact ⟨σ, hσ, rfl⟩
      · obtain ⟨y, hy, rfl⟩ := hx
        refine ⟨⟨g, hg⟩ * y * ⟨g, hg⟩⁻¹, ?_, rfl⟩
        rw [SetLike.mem_coe, MonoidHom.mem_ker] at hy ⊢
        rw [map_mul, map_mul, hy, mul_one, map_inv, mul_inv_cancel]
    have hCker : ∀ x (hx : x ∈ G), x ∈ C → η ⟨x, hx⟩ = 1 := by
      intro x hx hxC
      obtain ⟨y, hy, hyx⟩ := hCL hxC
      have : y = ⟨x, hx⟩ := Subtype.ext hyx
      rw [← this]
      exact hy
    let N : Subgroup G := C.subgroupOf G
    have hN : N.Normal := ⟨fun n hn g => by
      rw [Subgroup.mem_subgroupOf] at hn ⊢
      exact normalIn_conjClosureIn G T g.1 g.2 n.1 hn⟩
    -- the hypotheses of the presentation identity
    set sel := selIdx I.p I.mB I.eta with hsel
    let hfun : Fin sel.length → G := fun i => gen hP sel[i]
    have hTmem' : ∀ r ∈ relators I, ∀ σ : G, PermRep I.m r σ.1 → σ ∈ N := by
      intro r hr σ hσ
      rw [Subgroup.mem_subgroupOf]
      exact subset_conjClosureIn G T ⟨r, hr, decPerm_eq hσ⟩
    have hsl : sel.length = (selVecs I.p I.mB I.eta).length := by simp [selVecs, hsel]
    have hli : LinearIndependent (ZMod I.p) fun i => (η (hfun i)).toAdd := by
      have := (selVecs_linearIndependent (p := I.p) I.mB I.eta).comp (Fin.cast hsl)
        (Fin.cast_injective hsl)
      convert this using 1
      funext i
      simp only [Function.comp_apply, hfun]
      show Multiplicative.toAdd (η (gen hP sel[(i : ℕ)])) = _
      rw [eta_gen hP hlen hη (lt_of_mem_sel hlen (List.getElem_mem i.isLt)), Fin.getElem_fin]
      simp only [selVecs, List.getElem_map, hsel]
      rfl
    have hNker : N ≤ η.ker := fun x hx => by
      rw [Subgroup.mem_subgroupOf] at hx
      exact hCker x.1 x.2 hx
    have hpow : ∀ i, hfun i ^ I.p ∈ N := by
      intro i
      have hi := lt_of_mem_sel hlen (List.getElem_mem i.isLt)
      refine hTmem' (powN I.m (I.gens.getD sel[i] []) I.p) ?_ _ ?_
      · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2
          ⟨_, List.mem_map.2 ⟨sel[i], List.getElem_mem i.isLt, rfl⟩, rfl⟩))
      · rw [Subgroup.coe_pow]
        exact permRep_powN (permRep_gen hP hi) _
    have hcomm : ∀ i j, hfun i * hfun j * (hfun j * hfun i)⁻¹ ∈ N := by
      intro i j
      have hi := lt_of_mem_sel hlen (List.getElem_mem i.isLt)
      have hj := lt_of_mem_sel hlen (List.getElem_mem j.isLt)
      refine hTmem' (commN I.m (I.gens.getD sel[i] []) (I.gens.getD sel[j] [])) ?_ _
        (permRep_commN (permRep_gen hP hi) (permRep_gen hP hj))
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
        ⟨_, List.mem_map.2 ⟨sel[i], List.getElem_mem i.isLt, rfl⟩, List.mem_map.2
          ⟨_, List.mem_map.2 ⟨sel[j], List.getElem_mem j.isLt, rfl⟩, rfl⟩⟩))
    have hu : ∀ k : Fin I.gens.length, ∃ w ∈ Subgroup.closure (Set.range hfun),
        gen hP k * w⁻¹ ∈ N := by
      intro k
      refine ⟨wordG hP k, ?_, ?_⟩
      · refine Subgroup.list_prod_mem _ fun x hx => ?_
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have hi' : i < sel.length := by simpa [liftsOf, hsel] using List.mem_range.1 hi
        have hmem : gen hP ((selIdx I.p I.mB I.eta).getD i 0) ∈
            Subgroup.closure (Set.range hfun) :=
          Subgroup.subset_closure ⟨⟨i, hi'⟩, by
            show gen hP sel[i] = gen hP (sel.getD i 0)
            rw [List.getD_eq_getElem _ _ hi']⟩
        exact Subgroup.pow_mem _ hmem _
      · refine hTmem' (mulN I.m (I.gens.getD k []) (invN I.m (wordN I.m (liftsOf I)
          (coefK I.p I.mB (basisOf I) (I.eta.getD k []))))) ?_ _
          (permRep_mulN (permRep_gen hP k.isLt) (permRep_invN (permRep_wordG hP hlen k)))
        exact List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 k.isLt, rfl⟩)
    have hle := ker_le_of_relators η hfun (fun k : Fin I.gens.length => gen hP k)
      (closure_gen hP) hli N hNker hpow hcomm hu
    constructor
    · intro hgC
      have hg := hCG hgC
      exact ⟨⟨g, hg⟩, rfl, hCker g hg hgC⟩
    · rintro ⟨h, rfl, hh⟩
      have := hle hh
      rw [Subgroup.mem_subgroupOf] at this
      exact this

end GroupIso.GroupIsoSec.AddKer
