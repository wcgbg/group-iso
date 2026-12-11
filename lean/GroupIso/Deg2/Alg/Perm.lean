import GroupIso.Repr.PermSLP
import GroupIso.Prelim.QTMT

/-!
# Permutations as image lists: products, inverses and answers

Not a section of the paper: list operations used by the recursion of `rewrite:common-algorithm`
(`rewrite:common-algorithm`) to combine coset answers (`transport:union`, `prelim:transporter-unions`) and to
multiply witnesses. The definitions repeat those of `GroupIsoSec/CohomTransport/Union.lean`,
which cannot be imported here (it depends on §8, which depends on `thm:deg2`).

* `permMulL m σ τ`, `permInvL m σ`: product and inverse of listed permutations of `Fin m`.
* `mulOut m w out`: the answer `out` with its witness multiplied on the left by `w`.
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-- The product `σ τ` (first `τ`) of listed permutations of `Fin m`. -/
def permMulL (m : ℕ) (σ τ : List ℕ) : List ℕ := (List.range m).map fun i => σ.getD (τ.getD i 0) 0

/-- The inverse of a listed permutation of `Fin m`. -/
def permInvL (m : ℕ) (σ : List ℕ) : List ℕ :=
  (List.range m).map fun i => ((List.range m).filter fun j => σ.getD j 0 == i).headD 0

/-- The identity of `Fin m`, listed. -/
def idL (m : ℕ) : List ℕ := List.range m

/-- Multiply the witness of an answer on the left by `w`. -/
def mulOut (m : ℕ) (w : List ℕ) (out : TransOut) : TransOut :=
  out.elim none fun x => some (permMulL m w x.1, x.2)

variable {m : ℕ}

theorem permRep_permMulL {σl τl : List ℕ} {σ τ : Equiv.Perm (Fin m)} (hσ : PermRep m σl σ)
    (hτ : PermRep m τl τ) : PermRep m (permMulL m σl τl) (σ * τ) := by
  refine ⟨by simp [permMulL], fun i => ?_⟩
  rw [permMulL, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    hτ.2 i, hσ.2 (τ i)]
  rfl

theorem permRep_permInvL {σl : List ℕ} {σ : Equiv.Perm (Fin m)} (hσ : PermRep m σl σ) :
    PermRep m (permInvL m σl) σ⁻¹ := by
  refine ⟨by simp [permInvL], fun i => ?_⟩
  rw [permInvL, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  have hmem : ((σ⁻¹ i : Fin m) : ℕ) ∈ (List.range m).filter fun j => σl.getD j 0 == i := by
    simp only [List.mem_filter, List.mem_range, beq_iff_eq]
    refine ⟨(σ⁻¹ i).2, ?_⟩
    rw [hσ.2 (σ⁻¹ i)]
    simp
  obtain ⟨x, rest, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hmem)
  rw [hx, List.headD_cons]
  have hxm : x ∈ (List.range m).filter fun j => σl.getD j 0 == i := by
    rw [hx]; exact List.mem_cons_self ..
  simp only [List.mem_filter, List.mem_range, beq_iff_eq] at hxm
  have e : ((σ ⟨x, hxm.1⟩ : Fin m) : ℕ) = i := (hσ.2 ⟨x, hxm.1⟩).symm.trans hxm.2
  have : σ ⟨x, hxm.1⟩ = i := Fin.ext e
  rw [← this]
  simp

theorem permRep_idL : PermRep m (idL m) 1 := ⟨by simp [idL], fun i => by simp [idL]⟩

theorem permMulL_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List ℕ => permMulL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) (encList encUnary))) (encList encUnary) := by
  unfold permMulL; polytime

theorem permInvL_polyTime : ComputableInPolyTime (fun x : ℕ × List ℕ => permInvL x.1 x.2)
    (encPair encUnary (encList encUnary)) (encList encUnary) := by
  unfold permInvL; polytime

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem permMulL_polyTime' {m : γ → ℕ} {σ τ : γ → List ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hσ : ComputableInPolyTime σ enc (encList encUnary))
    (hτ : ComputableInPolyTime τ enc (encList encUnary)) :
    ComputableInPolyTime (fun x => permMulL (m x) (σ x) (τ x)) enc (encList encUnary) :=
  permMulL_polyTime.comp (g := fun x => (m x, σ x, τ x)) (hm.prod (hσ.prod hτ))

@[fun_prop]
theorem permInvL_polyTime' {m : γ → ℕ} {σ : γ → List ℕ}
    (hm : ComputableInPolyTime m enc encUnary) (hσ : ComputableInPolyTime σ enc (encList encUnary)) :
    ComputableInPolyTime (fun x => permInvL (m x) (σ x)) enc (encList encUnary) :=
  permInvL_polyTime.comp (g := fun x => (m x, σ x)) (hm.prod hσ)

end PolyTime

end GroupIso.Deg2.Alg
