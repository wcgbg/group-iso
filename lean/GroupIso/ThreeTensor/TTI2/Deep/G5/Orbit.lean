import GroupIso.ThreeTensor.TTI2.Deep.G4.Orbit
import GroupIso.ThreeTensor.TTI2.Deep.G5.Bfs

/-!
# Step G5: the orbit of a listed subspace and its stabilizer

`tensor:G5` ("In either step enumerate `H · L` in the original action on `A_k`. Compute
`K = Stab_H(L)` and a representative `u` for each image"), for Step G5 (`tensor:G5`).

The orbit search of Step G4 (`TTI2/Deep/G4/Orbit.lean`), for an arbitrary listed subspace
`L = span(Ls)` of `V_k` in place of the sum of the first half of the blocks: the breadth-first
search over right cosets of `K = Stab_H(L)` (`W4Cl.orbit`), with the stabilizer membership test
`inD5` (the matrix of `h` on `V_k` maps the listed vectors into `L`), processing at most `budget`
cosets. Its correctness is stated when the search lists at most `budget` representatives
(`W6Deep.orbit_closed_len`), which Step G5 tests.

* `orbL5 I k Ls`: representatives `t_j` of the right cosets `K t_j`; `schL5 I k Ls`: the Schreier
  generators of `K`; `gensKL5 I k Ls`: a succinct subset of them
  (`GroupIso.Cited.sims71_succinctGens`, via `Deg2.Alg.compress`).
* `orbit_spec5`: if at most `budget` representatives are listed, they lie in `H`, in distinct
  right cosets of `K`, the first is `1`, and every `g ∈ H` lies in some `K t_j`; `gensKL5_spec`:
  `⟨gensKL5⟩ = K`, with at most `m²` generators.
-/

namespace GroupIso.W6Deep

open Matrix Module
open GroupIso.MatrixGroup (vecSpan GLin stabSub)
open GroupIso.MatrixGroup.Alg (IsBasisL vecSpan_le_iff mem_vecSpan_of_mem)
open GroupIso.Deg2.Alg (CallSt pOf idL permMulL permInvL permRep_permMulL permRep_permInvL
  permRep_idL compress compress_spec SgOK closure_eq_genGroup forall₂_decPerm decPerm_permRep
  decPerm_mem_genGroup permsOK_of_forall₂)
open GroupIso.Deg2.Alg2 (elemData elemData_rel MembOK')
open GroupIso.Deg2.Alg2.FpA (matVecP decVec_matVecP)
open GroupIso.W4Cl (orbit filt pairsN same img repIdx OrbInv orbInv_orbit FiltSpec
  mem_submonoid_closure_of_mem_closure forall₂_getD same_iff)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (membA membA_spec)
open GroupIso.W5Deep (mulN rhoU rhoU_apply Rep4 map_eq_of_le sgT sgT_ok gens_rep4)

/-! ### The algorithm -/

/-- **The stabilizer test** for `L = span(Ls)`: the matrix of `l` on `V_k` maps the listed
vectors into `L`. -/
noncomputable def inD5 (I : QTMTInst) (k : ℕ) (Ls : List FVec) (l : List ℕ) : Bool :=
  Ls.all fun v => FpLA.memSpan I.field.p (I.d k) Ls
    (matVecP I.field.p (I.d k) ((elemData membA I l).1.getD k []) v)

/-- **The orbit of `L`**: representatives of the right cosets of `K = Stab_H(L)`, at most
`budget` of them processed. -/
noncomputable def orbL5 (I : QTMTInst) (k : ℕ) (Ls : List FVec) : List (List ℕ) :=
  orbit (mulN I.m) (permInvL I.m) (inD5 I k Ls) I.budget (idL I.m) I.gens

/-- **The Schreier generators** of `K = Stab_H(L)`. -/
noncomputable def schL5 (I : QTMTInst) (k : ℕ) (Ls : List FVec) : List (List ℕ) :=
  (filt (mulN I.m) (permInvL I.m) (inD5 I k Ls) I.budget (idL I.m) I.gens).elim [] Prod.snd

/-- **A succinct generating set of `K = Stab_H(L)`.** -/
noncomputable def gensKL5 (I : QTMTInst) (k : ℕ) (Ls : List FVec) : List (List ℕ) :=
  compress sgT I.m (schL5 I k Ls)

/-! ### The stabilizer -/

section Stab

variable {I : QTMTInst} (k : ℕ) (Ls : List FVec) [Fact I.field.p.Prime]
  (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))

/-- **The stabilizer `K = Stab_H(L)`** of `L = span(Ls)`, as a subgroup of `Sym(m)`. -/
noncomputable def stabD5 : Subgroup (Equiv.Perm (Fin I.m)) :=
  ((stabSub ⊤ (vecSpan I.field.p (I.d k) Ls)).comap (rhoU ρ k)).map I.H.subtype

theorem mem_stabD5 (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ stabD5 k Ls ρ ↔ ∃ hσ : σ ∈ I.H,
      (vecSpan I.field.p (I.d k) Ls).map (Matrix.toLin' (ρ k ⟨σ, hσ⟩)) =
        vecSpan I.field.p (I.d k) Ls := by
  constructor
  · rintro ⟨h, ⟨-, hh⟩, rfl⟩
    refine ⟨h.2, ?_⟩
    rw [← rhoU_apply]; exact hh
  · rintro ⟨hσ, hmap⟩
    refine ⟨⟨σ, hσ⟩, ⟨Subgroup.mem_top _, ?_⟩, rfl⟩
    have e := rhoU_apply ρ k ⟨σ, hσ⟩
    show (vecSpan I.field.p (I.d k) Ls).map
      ((rhoU ρ k ⟨σ, hσ⟩ : GLin (ZMod I.field.p) (Fin (I.d k) → ZMod I.field.p)) :
        (Fin (I.d k) → ZMod I.field.p) →ₗ[ZMod I.field.p] (Fin (I.d k) → ZMod I.field.p)) = _
    rw [e]; exact hmap

theorem stabD5_le : stabD5 k Ls ρ ≤ I.H := by
  rintro σ ⟨h, -, rfl⟩
  exact h.2

variable {ρ} (hv : I.ValidOver (decFp I.field.p) 3) (hρ : I.RepOK (decFp I.field.p) ρ)
include hv hρ

/-- **The stabilizer test is correct.** -/
theorem inD5_iff {l : List ℕ} {σ : Equiv.Perm (Fin I.m)} (hl : PermRep I.m l σ) (hσ : σ ∈ I.H) :
    inD5 I k Ls l = true ↔ σ ∈ stabD5 k Ls ρ := by
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  obtain ⟨g, hg, hrel⟩ := elemData_rel hv rfl hρ hch membA_spec hl hσ
  have hM : decMat (decFp I.field.p) (I.d k) (I.d k) ((elemData membA I l).1.getD k []) =
      ρ k g := (hrel.1 k).1
  obtain rfl : g = ⟨σ, hσ⟩ := Subtype.ext hg
  rw [mem_stabD5]
  simp only [exists_prop_of_true hσ]
  unfold inD5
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
    show _ ∈ vecSpan I.field.p (I.d k) Ls
    rw [← h]
    exact ⟨_, mem_vecSpan_of_mem hv', rfl⟩

/-- The listed permutations of `H` are compatible with the search. -/
theorem repOK5 :
    GroupIso.W4Cl.RepOK (mulN I.m) (permInvL I.m) (inD5 I k Ls) (Rep4 I) (stabD5 k Ls ρ) where
  mul a b x y ha hb := by
    refine ⟨⟨by simp [mulN, permMulL], fun i => ?_⟩, I.H.mul_mem ha.2 hb.2⟩
    have h := (permRep_permMulL ha.1 hb.1).2 i
    have hlen : (permMulL I.m a b).length = I.m := by simp [permMulL]
    rw [mulN, List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map,
      ← List.getD_eq_getElem _ 0 (by simp [hlen]), h]
    exact Nat.mod_eq_of_lt ((x * y) i).2
  inv a x ha := ⟨permRep_permInvL ha.1, I.H.inv_mem ha.2⟩
  memD a x ha := inD5_iff k Ls hv hρ ha.1 ha.2

end Stab

/-! ### The orbit and the stabilizer -/

section Orbit

variable {R : TRoot} {f : CallSt} (hf : TInv R f) (k : ℕ) (Ls : List FVec)
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
  (hρ : f.1.RepOK (decFp (pOf f)) ρ) [Fact (pOf f).Prime]
  (hN : (orbL5 f.1 k Ls).length ≤ f.1.budget)

include hf hρ hN

/-- **The orbit of `L`** (`tensor:G5`), when the search lists at most `budget`
representatives: they list elements of `H` in distinct right cosets of `K = Stab_H(L)`, the first
is `1`, and every `g ∈ H` lies in some `K t_j`. -/
theorem orbit_spec5 : ∃ L' : List (Equiv.Perm (Fin f.1.m)),
    List.Forall₂ (Rep4 f.1) (orbL5 f.1 k Ls) L' ∧
      (L'.Pairwise fun x y => x * y⁻¹ ∉ stabD5 k Ls ρ) ∧
      0 < L'.length ∧ L'.length ≤ f.1.budget ∧
      ∀ g ∈ f.1.H, ∃ j < L'.length, g * (L'.getD j 1)⁻¹ ∈ stabD5 k Ls ρ := by
  have hv := hf.ok.1.2.2
  have hR := repOK5 k Ls hv hρ
  have ha : Rep4 f.1 (idL f.1.m) 1 := ⟨permRep_idL, f.1.H.one_mem⟩
  have hS := gens_rep4 hf
  obtain ⟨L', hL', -, hP, hhd⟩ := orbInv_orbit hR ha hS f.1.budget
  have hclo := orbit_closed_len hR ha hS hN
  set L := orbL5 f.1 k Ls with hLdef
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
      repIdx (mulN f.1.m) (permInvL f.1.m) (inD5 f.1 k Ls) L
          (img (mulN f.1.m) f.1.gens L (k', r)) < L.length ∧
        L'.getD k' 1 * S'.getD r 1 *
          (L'.getD (repIdx (mulN f.1.m) (permInvL f.1.m) (inD5 f.1 k Ls) L
            (img (mulN f.1.m) f.1.gens L (k', r))) 1)⁻¹ ∈ stabD5 k Ls ρ := by
    intro k' hk' r hr
    obtain ⟨t, ht, hs⟩ := hclo k' hk' r hr
    have hlt : repIdx (mulN f.1.m) (permInvL f.1.m) (inD5 f.1 k Ls) L
        (img (mulN f.1.m) f.1.gens L (k', r)) < L.length :=
      List.findIdx_lt_length.2 ⟨t, ht, hs⟩
    refine ⟨hlt, ?_⟩
    have hsame : same (mulN f.1.m) (permInvL f.1.m) (inD5 f.1 k Ls)
        (img (mulN f.1.m) f.1.gens L (k', r))
        (L.getD (repIdx (mulN f.1.m) (permInvL f.1.m) (inD5 f.1 k Ls) L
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
      L'.getD i 1 * u * (L'.getD k' 1)⁻¹ ∈ stabD5 k Ls ρ := by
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
  refine ⟨L', hL', hP, hL0, hlen ▸ hN, fun g hg => ?_⟩
  rw [← hH] at hg
  obtain ⟨j, hj, hD⟩ := hQ g (mem_submonoid_closure_of_mem_closure hg) 0 (hlen ▸ hL0)
  rw [ha0, one_mul] at hD
  exact ⟨j, hlen ▸ hj, hD⟩

/-- **The Schreier generators generate `K = Stab_H(L)`** (`tensor:G5`), when the search
lists at most `budget` representatives. -/
theorem schL5_spec : ∃ gs' : List (Equiv.Perm (Fin f.1.m)),
    List.Forall₂ (Rep4 f.1) (schL5 f.1 k Ls) gs' ∧
      Subgroup.closure {g | g ∈ gs'} = stabD5 k Ls ρ := by
  have hv := hf.ok.1.2.2
  have hR := repOK5 k Ls hv hρ
  have ha : Rep4 f.1 (idL f.1.m) 1 := ⟨permRep_idL, f.1.H.one_mem⟩
  have hS := gens_rep4 hf
  have hspec := filt_spec_len hR ha hS hN
  have hH : Subgroup.closure {g | g ∈ f.1.gens.map (decPerm f.1.m)} = f.1.H :=
    closure_eq_genGroup (forall₂_decPerm hv.perms)
  unfold schL5
  cases hfl : filt (mulN f.1.m) (permInvL f.1.m) (inD5 f.1 k Ls) f.1.budget (idL f.1.m)
      f.1.gens with
  | none =>
    rw [hfl] at hspec
    exact absurd (by rw [one_mul]; exact Subgroup.one_mem _) (hspec 1 (Subgroup.one_mem _))
  | some wg =>
    rw [hfl] at hspec
    obtain ⟨w, gs⟩ := wg
    obtain ⟨-, -, -, -, gs', hgs', hcl⟩ := hspec
    refine ⟨gs', hgs', ?_⟩
    rw [hcl, hH]
    exact inf_eq_right.2 (stabD5_le k Ls ρ)

/-- **A succinct generating set of `K = Stab_H(L)`** (`GroupIso.Cited.sims71_succinctGens`):
listed permutations of `H` generating `K`, at most `m²` of them, when the search lists at most
`budget` representatives. -/
theorem gensKL5_spec : PermsOK f.1.m (gensKL5 f.1 k Ls) ∧
    genGroup f.1.m (gensKL5 f.1 k Ls) = stabD5 k Ls ρ ∧
    (gensKL5 f.1 k Ls).length ≤ f.1.m * f.1.m ∧
    ∀ l ∈ gensKL5 f.1 k Ls, ∀ σ, PermRep f.1.m l σ → σ ∈ f.1.H := by
  obtain ⟨gs', hgs', hcl⟩ := schL5_spec hf k Ls hρ hN
  have hP : List.Forall₂ (PermRep f.1.m) (schL5 f.1 k Ls) gs' := hgs'.imp fun _ _ h => h.1
  have hperms : PermsOK f.1.m (schL5 f.1 k Ls) := permsOK_of_forall₂ hP
  obtain ⟨hsub, hgen, hlen⟩ := compress_spec sgT_ok hperms
  have hgK : genGroup f.1.m (gensKL5 f.1 k Ls) = stabD5 k Ls ρ := by
    rw [gensKL5, hgen, ← closure_eq_genGroup hP, hcl]
  refine ⟨fun l hl => hperms l (hsub l hl), hgK, hlen, fun l hl σ hσ => ?_⟩
  exact stabD5_le k Ls ρ (hgK ▸ mem_genGroup_of_permRep hl hσ)

end Orbit

end GroupIso.W6Deep
