import GroupIso.ThreeTensor.TTI2.Deep.G4.Half
import GroupIso.Deg2.W4Cl.Bfs

/-!
# Step G4: the orbit of the balanced subspace and its stabilizer

Step G4 of Algorithm `tensor:algorithm` (`tensor:G5`: "enumerate `H · L` in the original
action on `A_k`. Compute `K = Stab_H(L)` and a representative `u` for each image"), with the orbit
bound of `tensor:balanced-subspace` (`tensor:G4-proof`).

The orbit is enumerated by the breadth-first search over right cosets of `W4Cl.orbit`
(`Deg2/W4Cl/Bfs.lean`), on listed permutations, with the stabilizer membership test `inD4`: the
matrix of `h` on `V_k` (by its membership program, `Deg2.Alg2.elemData`, with
`GroupIso.Cited.sims71_membership`) maps the basis of `L` into `L`. The images of `L` are sums of
blocks, so there are at most `2^s ≤ budget` right cosets of `K`.

* `orbL I k`: representatives `t_j` of the right cosets `K t_j` (so `t_j⁻¹ L` runs over the
  orbit); `schL I k`: the Schreier generators of `K`; `gensKL I k`: a succinct subset of them
  (`GroupIso.Cited.sims71_succinctGens`, via `Deg2.Alg.compress`).
* `orbit_spec`: at most `2^s` representatives, the first is `1`, they lie in `H`, and every
  `g ∈ H` lies in some `K t_j`; `gensKL_spec`: `⟨gensKL⟩ = K`, with at most `m²` generators.
-/

namespace GroupIso.W5Deep

open Matrix Module
open GroupIso.MatrixGroup (vecSpan GLin stabSub)
open GroupIso.MatrixGroup.Alg (IsBasisL vecSpan_le_iff mem_vecSpan_of_mem)
open GroupIso.Deg2.Alg (CallSt pOf idL permMulL permInvL permRep_permMulL permRep_permInvL
  permRep_idL compress compress_spec SgOK closure_eq_genGroup forall₂_decPerm decPerm_permRep
  decPerm_mem_genGroup permsOK_of_forall₂)
open GroupIso.Deg2.Alg2 (elemData elemData_rel MembOK')
open GroupIso.Deg2.Alg2.FpA (matVecP decVec_matVecP)
open GroupIso.W4Cl (orbit filt pairsN same img repIdx OrbInv orbInv_orbit orbit_closed FiltSpec
  filt_spec mem_submonoid_closure_of_mem_closure forall₂_getD same_iff)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (membA membA_spec dims_pos' pd_le_budget parOK_of_tinv)

/-! ### The algorithm -/

/-- The product of listed permutations, with entries reduced modulo `m` (a normal form, which
bounds the size of the listed representatives). -/
def mulN (m : ℕ) (σ τ : List ℕ) : List ℕ := (permMulL m σ τ).map (· % m)

/-- **The stabilizer test**: the matrix of `l` on `V_k` maps the basis of `L` into `L`. -/
noncomputable def inD4 (I : QTMTInst) (k : ℕ) (l : List ℕ) : Bool :=
  (subL I k).all fun v => FpLA.memSpan I.field.p (I.d k) (subL I k)
    (matVecP I.field.p (I.d k) ((elemData membA I l).1.getD k []) v)

/-- **The orbit of `L`**: representatives of the right cosets of `K = Stab_H(L)`. -/
noncomputable def orbL (I : QTMTInst) (k : ℕ) : List (List ℕ) :=
  orbit (mulN I.m) (permInvL I.m) (inD4 I k) I.budget (idL I.m) I.gens

/-- **The Schreier generators** of `K = Stab_H(L)`. -/
noncomputable def schL (I : QTMTInst) (k : ℕ) : List (List ℕ) :=
  (filt (mulN I.m) (permInvL I.m) (inD4 I k) I.budget (idL I.m) I.gens).elim [] Prod.snd

/-- The succinct generating set algorithm (`GroupIso.Cited.sims71_succinctGens`), on pairs. -/
noncomputable def sgT : ℕ × List (List ℕ) → List ℕ :=
  fun x => Classical.choose GroupIso.Cited.sims71_succinctGens ⟨x.1, x.2⟩

theorem sgT_ok : SgOK sgT := fun m gs h =>
  (Classical.choose_spec GroupIso.Cited.sims71_succinctGens).2 ⟨m, gs⟩ h

/-- **A succinct generating set of `K = Stab_H(L)`.** -/
noncomputable def gensKL (I : QTMTInst) (k : ℕ) : List (List ℕ) := compress sgT I.m (schL I k)

/-! ### The stabilizer -/

section Stab

variable (I : QTMTInst) (k : ℕ)

/-- The listed permutations of `H`. -/
def Rep4 (l : List ℕ) (σ : Equiv.Perm (Fin I.m)) : Prop := PermRep I.m l σ ∧ σ ∈ I.H

variable {I} [Fact I.field.p.Prime]
  (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))

/-- **The stabilizer `K = Stab_H(L)`** of `L = span(subL)`, as a subgroup of `Sym(m)`. -/
noncomputable def stabD : Subgroup (Equiv.Perm (Fin I.m)) :=
  ((stabSub ⊤ (vecSpan I.field.p (I.d k) (subL I k))).comap (rhoU ρ k)).map I.H.subtype

theorem mem_stabD (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ stabD k ρ ↔ ∃ hσ : σ ∈ I.H,
      (vecSpan I.field.p (I.d k) (subL I k)).map (Matrix.toLin' (ρ k ⟨σ, hσ⟩)) =
        vecSpan I.field.p (I.d k) (subL I k) := by
  constructor
  · rintro ⟨h, ⟨-, hh⟩, rfl⟩
    refine ⟨h.2, ?_⟩
    rw [← rhoU_apply]; exact hh
  · rintro ⟨hσ, hmap⟩
    refine ⟨⟨σ, hσ⟩, ⟨Subgroup.mem_top _, ?_⟩, rfl⟩
    have e := rhoU_apply ρ k ⟨σ, hσ⟩
    show (vecSpan I.field.p (I.d k) (subL I k)).map
      ((rhoU ρ k ⟨σ, hσ⟩ : GLin (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p)) :
        (Fin (I.d k) → ZMod I.field.p) →ₗ[ZMod I.field.p] (Fin (I.d k) → ZMod I.field.p)) = _
    rw [e]; exact hmap

theorem stabD_le : stabD k ρ ≤ I.H := by
  rintro σ ⟨h, -, rfl⟩
  exact h.2

theorem toLin_injective (h : I.H) (k : ℕ) : Function.Injective (Matrix.toLin' (ρ k h)) := by
  intro u v huv
  have e : ρ k h⁻¹ * ρ k h = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have := congrArg (Matrix.toLin' (ρ k h⁻¹)) huv
  simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, e] using this

theorem map_eq_of_le {h : I.H} {W : Submodule (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p)}
    (hle : W.map (Matrix.toLin' (ρ k h)) ≤ W) : W.map (Matrix.toLin' (ρ k h)) = W :=
  Submodule.eq_of_le_of_finrank_eq hle
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (toLin_injective ρ h k) W)).symm

variable {ρ} (hv : I.ValidOver (decFp I.field.p) 3) (hρ : I.RepOK (decFp I.field.p) ρ)
include hv hρ

/-- **The stabilizer test is correct.** -/
theorem inD4_iff {l : List ℕ} {σ : Equiv.Perm (Fin I.m)} (hl : PermRep I.m l σ) (hσ : σ ∈ I.H) :
    inD4 I k l = true ↔ σ ∈ stabD k ρ := by
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  obtain ⟨g, hg, hrel⟩ := elemData_rel hv rfl hρ hch membA_spec hl hσ
  have hM : decMat (decFp I.field.p) (I.d k) (I.d k) ((elemData membA I l).1.getD k []) =
      ρ k g := (hrel.1 k).1
  obtain rfl : g = ⟨σ, hσ⟩ := Subtype.ext hg
  rw [mem_stabD]
  simp only [exists_prop_of_true hσ]
  unfold inD4
  rw [List.all_eq_true]
  constructor
  · intro h
    refine map_eq_of_le k ρ ?_
    rw [Submodule.map_le_iff_le_comap, vecSpan_le_iff]
    intro v hv'
    have := (FpLA.memSpan_iff (p := I.field.p) _ _ _).1 (h v hv')
    rw [decVec_matVecP, hM] at this
    exact this
  · intro h v hv'
    rw [FpLA.memSpan_iff, decVec_matVecP, hM]
    show _ ∈ vecSpan I.field.p (I.d k) (subL I k)
    rw [← h]
    exact ⟨_, mem_vecSpan_of_mem hv', rfl⟩

/-- The listed permutations of `H` are compatible with the search. -/
theorem repOK4 : GroupIso.W4Cl.RepOK (mulN I.m) (permInvL I.m) (inD4 I k) (Rep4 I) (stabD k ρ) where
  mul a b x y ha hb := by
    refine ⟨⟨by simp [mulN, permMulL], fun i => ?_⟩, I.H.mul_mem ha.2 hb.2⟩
    have h := (permRep_permMulL ha.1 hb.1).2 i
    have hlen : (permMulL I.m a b).length = I.m := by simp [permMulL]
    rw [mulN, List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map,
      ← List.getD_eq_getElem _ 0 (by simp [hlen]), h]
    exact Nat.mod_eq_of_lt ((x * y) i).2
  inv a x ha := ⟨permRep_permInvL ha.1, I.H.inv_mem ha.2⟩
  memD a x ha := inD4_iff k hv hρ ha.1 ha.2

end Stab

/-! ### The orbit and the stabilizer -/

section Orbit

variable {R : TRoot} {f : CallSt} (hf : TInv R f) (hz : ¬ ZeroN f) (hirr : ∀ k < 3, IrredArg f k)
  {k : ℕ} (hk4 : findK4 f.1 = some k)
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
  (hρ : f.1.RepOK (decFp (pOf f)) ρ) [Fact (pOf f).Prime]

omit [Fact (pOf f).Prime] in
include hk4 in
theorem k4_lt : k < 3 := ((findK4_spec f.1).2 k hk4).1

omit [Fact (pOf f).Prime] in
include hk4 in
theorem k4_two : 2 ≤ (blocksK f.1 k).length := by
  have := ((findK4_spec f.1).2 k hk4).2
  simpa [imprimB] using this

include hf hz hirr hk4 hρ

/-- **The orbit bound** (`tensor:balanced-subspace`, `tensor:G4-proof`): a list of elements of
`H` in distinct right cosets of `K` has at most `2^s` members. -/
theorem card_cosets (l : List (Equiv.Perm (Fin f.1.m))) (hl : ∀ x ∈ l, x ∈ f.1.H)
    (hP : l.Pairwise fun x y => x * y⁻¹ ∉ stabD k ρ) :
    l.length ≤ 2 ^ (blocksK f.1 k).length := by
  have hk := k4_lt hk4
  classical
  set Lsp := vecSpan (pOf f) (f.1.d k) (subL f.1 k)
  let W : Equiv.Perm (Fin f.1.m) → Submodule (ZMod (pOf f)) (Fin (f.1.d k) → ZMod (pOf f)) :=
    fun x => if hx : x ∈ f.1.H then Lsp.map (Matrix.toLin' (ρ k (⟨x, hx⟩ : f.1.H)⁻¹)) else ⊥
  have hW : ∀ x (hx : x ∈ f.1.H), W x = Lsp.map (Matrix.toLin' (ρ k (⟨x, hx⟩ : f.1.H)⁻¹)) :=
    fun x hx => by simp only [W, hx, dite_true]
  have hnd : (l.map W).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hP.imp_of_mem fun {x y} hx hy hxy hWe => hxy ?_
    rw [hW x (hl x hx), hW y (hl y hy)] at hWe
    have hxyH : x * y⁻¹ ∈ f.1.H := f.1.H.mul_mem (hl x hx) (f.1.H.inv_mem (hl y hy))
    refine (mem_stabD k ρ _).2 ⟨hxyH, ?_⟩
    have e : (⟨x * y⁻¹, hxyH⟩ : f.1.H) = ⟨x, hl x hx⟩ * (⟨y, hl y hy⟩ : f.1.H)⁻¹ := rfl
    have h1 := congrArg (Submodule.map (Matrix.toLin' (ρ k ⟨x, hl x hx⟩))) hWe
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.toLin'_one,
      Submodule.map_id] at h1
    rw [e]
    exact h1.symm
  refine (length_le_of_nodup (f := f) (sumT f.1 k) hnd fun V hV => ?_).trans_eq'
    (List.length_map _)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hV
  rw [hW x (hl x hx)]
  have := map_L_mem hf hk hz (hirr k hk) ρ hρ (⟨x, hl x hx⟩ : f.1.H)⁻¹
  rwa [← span_subL hf] at this

theorem card_cosets_budget (l : List (Equiv.Perm (Fin f.1.m))) (hl : ∀ x ∈ l, x ∈ f.1.H)
    (hP : l.Pairwise fun x y => x * y⁻¹ ∉ stabD k ρ) : l.length ≤ f.1.budget := by
  have hk := k4_lt hk4
  refine (card_cosets hf hz hirr hk4 hρ l hl hP).trans ?_
  obtain ⟨-, -, -, -, hs⟩ := half_dims hf hk hz (hirr k hk) (k4_two hk4)
  have hp2 : 2 ≤ pOf f := hf.ok.1.1.two_le
  calc 2 ^ (blocksK f.1 k).length ≤ 2 ^ f.1.d k := Nat.pow_le_pow_right (by norm_num) hs
    _ ≤ pOf f ^ f.1.d k := Nat.pow_le_pow_left hp2 _
    _ ≤ f.1.budget := pd_le_budget hf hk

omit hz hirr hk4 hρ [Fact (pOf f).Prime] in
/-- The decoded generators of `H`. -/
theorem gens_rep4 : List.Forall₂ (Rep4 f.1) f.1.gens (f.1.gens.map (decPerm f.1.m)) := by
  have hv := hf.ok.1.2.2
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  intro l hl
  exact ⟨decPerm_permRep (hv.perms l hl), decPerm_mem_genGroup hl (hv.perms l hl)⟩

/-- **The orbit of `L`** (`tensor:G5`): the representatives `t_j` list elements of `H`
in distinct right cosets of `K = Stab_H(L)`, the first is `1`, there are at most `2^s` of them,
and every `g ∈ H` lies in some `K t_j`. -/
theorem orbit_spec : ∃ L' : List (Equiv.Perm (Fin f.1.m)),
    List.Forall₂ (Rep4 f.1) (orbL f.1 k) L' ∧ (L'.Pairwise fun x y => x * y⁻¹ ∉ stabD k ρ) ∧
      0 < L'.length ∧ L'.length ≤ 2 ^ (blocksK f.1 k).length ∧
      ∀ g ∈ f.1.H, ∃ j < L'.length, g * (L'.getD j 1)⁻¹ ∈ stabD k ρ := by
  have hv := hf.ok.1.2.2
  have hR := repOK4 k hv hρ
  have ha : Rep4 f.1 (idL f.1.m) 1 := ⟨permRep_idL, f.1.H.one_mem⟩
  have hS := gens_rep4 hf
  have hS𝒢 : ∀ g ∈ f.1.gens.map (decPerm f.1.m), g ∈ f.1.H := by
    intro g hg
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
    exact decPerm_mem_genGroup hl (hv.perms l hl)
  have hcard := card_cosets_budget hf hz hirr hk4 hρ
  obtain ⟨L', hL', -, hP, hhd⟩ := orbInv_orbit hR ha hS f.1.budget
  obtain ⟨-, hclo⟩ := orbit_closed (𝒢 := f.1.H) hR ha f.1.H.one_mem hS hS𝒢 hcard
  set L := orbL f.1 k with hLdef
  have hlen : L.length = L'.length := hL'.length_eq
  set S' := f.1.gens.map (decPerm f.1.m)
  have hL0 : 0 < L'.length := by
    cases L' with
    | nil => simp at hhd
    | cons _ _ => simp
  have ha0 : L'.getD 0 1 = 1 := by
    cases L' with
    | nil => simp at hhd
    | cons x _ => simp only [List.head?_cons, Option.some.injEq] at hhd; simp [hhd]
  -- the representative of the image of a representative under a generator
  have hrep : ∀ k' < L.length, ∀ r < f.1.gens.length,
      repIdx (mulN f.1.m) (permInvL f.1.m) (inD4 f.1 k) L
          (img (mulN f.1.m) f.1.gens L (k', r)) < L.length ∧
        L'.getD k' 1 * S'.getD r 1 *
          (L'.getD (repIdx (mulN f.1.m) (permInvL f.1.m) (inD4 f.1 k) L
            (img (mulN f.1.m) f.1.gens L (k', r))) 1)⁻¹ ∈ stabD k ρ := by
    intro k' hk' r hr
    obtain ⟨t, ht, hs⟩ := hclo k' hk' r hr
    have hlt : repIdx (mulN f.1.m) (permInvL f.1.m) (inD4 f.1 k) L
        (img (mulN f.1.m) f.1.gens L (k', r)) < L.length :=
      List.findIdx_lt_length.2 ⟨t, ht, hs⟩
    refine ⟨hlt, ?_⟩
    have hsame : same (mulN f.1.m) (permInvL f.1.m) (inD4 f.1 k)
        (img (mulN f.1.m) f.1.gens L (k', r))
        (L.getD (repIdx (mulN f.1.m) (permInvL f.1.m) (inD4 f.1 k) L
          (img (mulN f.1.m) f.1.gens L (k', r))) default) = true := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.findIdx_getElem (w := hlt)
    have hx : Rep4 f.1 (img (mulN f.1.m) f.1.gens L (k', r)) (L'.getD k' 1 * S'.getD r 1) := by
      rw [List.getD_eq_getElem _ _ (hlen ▸ hk'), List.getD_eq_getElem _ _ (hS.length_eq ▸ hr)]
      exact hR.mul _ _ _ _ (forall₂_getD hL' hk') (forall₂_getD hS hr)
    have ht' := forall₂_getD hL' hlt
    rw [← List.getD_eq_getElem _ 1] at ht'
    exact (same_iff hR hx ht').1 hsame
  -- the right cosets of the representatives are permuted by the generators
  have hQ : ∀ u ∈ Submonoid.closure {g | g ∈ S'}, ∀ i < L.length, ∃ k' < L.length,
      L'.getD i 1 * u * (L'.getD k' 1)⁻¹ ∈ stabD k ρ := by
    intro u hu
    induction hu using Submonoid.closure_induction_right with
    | one => exact fun i hi => ⟨i, hi, by rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _⟩
    | mul_right u _ s hs ih =>
      intro i hi
      obtain ⟨k', hk', hD⟩ := ih i hi
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hs
      have hr' : r < f.1.gens.length := hS.length_eq ▸ hr
      obtain ⟨hlt, hD'⟩ := hrep k' hk' r hr'
      refine ⟨_, hlt, ?_⟩
      rw [List.getD_eq_getElem _ 1 hr] at hD'
      have := Subgroup.mul_mem _ hD hD'
      simpa only [mul_assoc, inv_mul_cancel_left] using this
  have hH : Subgroup.closure {g | g ∈ S'} = f.1.H :=
    closure_eq_genGroup (forall₂_decPerm hv.perms)
  refine ⟨L', hL', hP, hL0, card_cosets hf hz hirr hk4 hρ L' (fun x hx => ?_) hP,
    fun g hg => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    exact ((List.forall₂_iff_get.1 hL').2 i (hlen ▸ hi) hi).2
  · rw [← hH] at hg
    obtain ⟨j, hj, hD⟩ := hQ g (mem_submonoid_closure_of_mem_closure hg) 0 (hlen ▸ hL0)
    rw [ha0, one_mul] at hD
    exact ⟨j, hlen ▸ hj, hD⟩

/-- **The Schreier generators generate `K = Stab_H(L)`** (`tensor:G5`). -/
theorem schL_spec : ∃ gs' : List (Equiv.Perm (Fin f.1.m)),
    List.Forall₂ (Rep4 f.1) (schL f.1 k) gs' ∧ Subgroup.closure {g | g ∈ gs'} = stabD k ρ := by
  have hv := hf.ok.1.2.2
  have hR := repOK4 k hv hρ
  have ha : Rep4 f.1 (idL f.1.m) 1 := ⟨permRep_idL, f.1.H.one_mem⟩
  have hS := gens_rep4 hf
  have hS𝒢 : ∀ g ∈ f.1.gens.map (decPerm f.1.m), g ∈ f.1.H := by
    intro g hg
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
    exact decPerm_mem_genGroup hl (hv.perms l hl)
  have hspec := filt_spec (𝒢 := f.1.H) hR ha f.1.H.one_mem hS hS𝒢
    (card_cosets_budget hf hz hirr hk4 hρ)
  have hH : Subgroup.closure {g | g ∈ f.1.gens.map (decPerm f.1.m)} = f.1.H :=
    closure_eq_genGroup (forall₂_decPerm hv.perms)
  unfold schL
  cases hfl : filt (mulN f.1.m) (permInvL f.1.m) (inD4 f.1 k) f.1.budget (idL f.1.m) f.1.gens with
  | none =>
    rw [hfl] at hspec
    exact absurd (by rw [one_mul]; exact Subgroup.one_mem _) (hspec 1 (Subgroup.one_mem _))
  | some wg =>
    rw [hfl] at hspec
    obtain ⟨w, gs⟩ := wg
    obtain ⟨-, -, -, -, gs', hgs', hcl⟩ := hspec
    refine ⟨gs', hgs', ?_⟩
    rw [hcl, hH]
    exact inf_eq_right.2 (stabD_le k ρ)

/-- **A succinct generating set of `K = Stab_H(L)`** (`GroupIso.Cited.sims71_succinctGens`): listed
permutations of `H` generating `K`, at most `m²` of them. -/
theorem gensKL_spec : PermsOK f.1.m (gensKL f.1 k) ∧ genGroup f.1.m (gensKL f.1 k) = stabD k ρ ∧
    (gensKL f.1 k).length ≤ f.1.m * f.1.m ∧
    ∀ l ∈ gensKL f.1 k, ∀ σ, PermRep f.1.m l σ → σ ∈ f.1.H := by
  obtain ⟨gs', hgs', hcl⟩ := schL_spec hf hz hirr hk4 hρ
  have hP : List.Forall₂ (PermRep f.1.m) (schL f.1 k) gs' := hgs'.imp fun _ _ h => h.1
  have hperms : PermsOK f.1.m (schL f.1 k) := permsOK_of_forall₂ hP
  obtain ⟨hsub, hgen, hlen⟩ := compress_spec sgT_ok hperms
  have hgK : genGroup f.1.m (gensKL f.1 k) = stabD k ρ := by
    rw [gensKL, hgen, ← closure_eq_genGroup hP, hcl]
  refine ⟨fun l hl => hperms l (hsub l hl), hgK, hlen, fun l hl σ hσ => ?_⟩
  exact stabD_le k ρ (hgK ▸ mem_genGroup_of_permRep hl hσ)

end Orbit

end GroupIso.W5Deep
