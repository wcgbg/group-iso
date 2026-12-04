import GroupIso.ThreeTensor.TTI2.Deep.W16T3b.Cands
import GroupIso.ThreeTensor.TTI2.Deep.W18Bal.FCov

/-!
# The balanced one-pair pattern: candidate actions from field-value maps modulo `𝕂`

The first part of the injective case of `tensor:g7-field-value-exits`:
"enumerate the at most `[𝕂 : F_p]` Frobenius automorphisms `θ` and `|𝔽| - 1` scalars `κ`"; for
each pair, the condition `λ_y ∘ h_{A_i} = κ θ λ_x` is a linear condition on the action of `h` on
`A_i`, here in the additive quotient by `𝔽` (the values of the balanced pattern are taken modulo
the defining field, `tensor:affine-reduction`), and injectivity of `λ_y` modulo `𝔽` determines the
action.

The field `𝕂` is represented by `L × L` matrices over `F_p`, the field-value maps by the listed
images of the unit vectors (`W16T3b.lamM`), and the embedded defining field by the list `es` of
the images of all its elements. For each `κ ∈ es` and `j < L²`, the candidate action solves, for
each unit vector `e_t`, the linear system `λ_y(w) + Σ_r c_r e_r = κ λ_x(e_t)^{p^j}` in the
unknowns `(w, c)` (`W16T3b.candOf` with the matrices `λ_y(e_s)` followed by `es`), and keeps `w`.

* `normM`, `lamM_append`: the combined linear map of the listed matrices `λ_y(e_s)` and `es`;
* `candsG`: the candidates; `candsG_spec`: if `λ_y` is injective modulo the embedded field and
  `w_t` satisfies `λ_y(w_t) = ε(b) λ_x(e_t)^{p^j} + ε(s_t)`, then `(w_t)_t` is a listed candidate;
* `candsG_polyTime`: polynomial time.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Bal

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.W16T3b (lamM candOf candsOf targ colsM flatM sys_iff candsOf_polyTime)
open GroupIso.Deg2.Alg2.FpA (decMat_matMulP getD_map_range)
open QTMTInst (encFMat encFVec)

/-- The first `d` listed matrices, padded with empty matrices. -/
def normM (d : ℕ) (Ls : List FMat) : List FMat := (List.range d).map fun k => Ls.getD k []

theorem length_normM (d : ℕ) (Ls : List FMat) : (normM d Ls).length = d := by simp [normM]

/-- **The candidate actions modulo the embedded field**: for each listed `κ` and each `j < L²`,
the solutions `w` of `λ_y(w) + Σ_r c_r e_r = κ λ_x(e_t)^{p^j}` for the unit vectors `e_t`. -/
noncomputable def candsG (p L d : ℕ) (es lx ly : List FMat) : List (List FVec) :=
  candsOf p L (L * L) (d + es.length) es lx (normM d ly ++ es)

section Spec

variable {p : ℕ} [Fact p.Prime]

/-- **The combined linear map**: on `(w, c)`, the linear map of `normM d ly ++ es` is
`λ_y(w) + Σ_r c_r e_r`. -/
theorem lamM_append (L d : ℕ) (ly es : List FMat) (x : Fin (d + es.length) → ZMod p) :
    lamM p L (d + es.length) (normM d ly ++ es) x =
      lamM p L d ly (fun k => x (Fin.castAdd es.length k)) +
        ∑ r : Fin es.length, x (Fin.natAdd d r) • decMat (decFp p) L L (es.getD r []) := by
  rw [lamM, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 2
    rw [Fin.val_castAdd, List.getD_append _ _ _ _ (by rw [length_normM]; exact k.2), normM,
      getD_map_range _ _ k.2]
  · refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    rw [Fin.val_natAdd, List.getD_append_right _ _ _ _ (by rw [length_normM]; omega),
      length_normM, Nat.add_sub_cancel_left]

/-- A ring map of `F_p`-algebras commutes with the scalars. -/
theorem ringHom_smul {A B : Type*} [Ring A] [Ring B] [Algebra (ZMod p) A] [Algebra (ZMod p) B]
    (φ : A →+* B) (r : ZMod p) (x : A) : φ (r • x) = r • φ x := by
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  exact congrArg (fun ψ : ZMod p →+* B => ψ r) (RingHom.ext_zmod (φ.comp (algebraMap _ _)) _)

variable {n L : ℕ} {Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
  {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))} {ε : Fd →+* K}

/-- A combination of listed elements of `ε(𝔽)` lies in `ε(𝔽)`. -/
theorem sum_mem_eps {es : List FMat}
    (hes : ∀ e ∈ es, ∃ c : Fd, decMat (decFp p) L L e = ((ε c : K) : Matrix (Fin L) (Fin L) (ZMod p)))
    (co : Fin es.length → ZMod p) :
    ∃ c : Fd, ∑ r : Fin es.length, co r • decMat (decFp p) L L (es.getD r []) =
      ((ε c : K) : Matrix (Fin L) (Fin L) (ZMod p)) := by
  have hr : ∀ r : Fin es.length, ∃ c : Fd, decMat (decFp p) L L (es.getD r []) =
      ((ε c : K) : Matrix (Fin L) (Fin L) (ZMod p)) := fun r => by
    rw [List.getD_eq_getElem _ _ r.2]
    exact hes _ (List.getElem_mem r.2)
  choose cs hcs using hr
  refine ⟨∑ r, co r • cs r, ?_⟩
  rw [map_sum]
  change _ = K.val (∑ x, ε (co x • cs x))
  rw [map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ringHom_smul, map_smul, hcs]
  rfl

/-- **The candidates contain every action covariant modulo the embedded field** (`tensor:g7-field-value-exits`): if `es` lists exactly the elements of `ε(𝔽)`, `λ_y = lamM ly` is injective modulo
`ε(𝔽)`, and the vectors `w_t` satisfy `λ_y(w_t) = ε(b) λ_x(e_t)^{p^j} + ε(s_t)` with `b, s_t ∈ 𝔽`
and `j < L²`, then the list `(w_t)_t` is a listed candidate. -/
theorem candsG_spec {d : ℕ} {es lx ly : List FMat}
    (hes1 : ∀ c : Fd, ∃ e ∈ es,
      decMat (decFp p) L L e = ((ε c : K) : Matrix (Fin L) (Fin L) (ZMod p)))
    (hes2 : ∀ e ∈ es, ∃ c : Fd,
      decMat (decFp p) L L e = ((ε c : K) : Matrix (Fin L) (Fin L) (ZMod p)))
    (hinj : ∀ (u : Fin d → ZMod p) (c : Fd),
      lamM p L d ly u = ((ε c : K) : Matrix (Fin L) (Fin L) (ZMod p)) → u = 0)
    (w : Fin d → Fin d → ZMod p) (b : Fd) {j : ℕ} (hj : j < L * L)
    (hw : ∀ t : Fin d, ∃ s : Fd, lamM p L d ly (w t) =
      ((ε b : K) : Matrix (Fin L) (Fin L) (ZMod p)) * decMat (decFp p) L L (lx.getD t []) ^ (p ^ j) +
        ((ε s : K) : Matrix (Fin L) (Fin L) (ZMod p))) :
    ∃ c ∈ candsG p L d es lx ly, ∀ t : Fin d, decVec (decFp p) d (c.getD t []) = w t := by
  obtain ⟨κ, hκ, hκe⟩ := hes1 b
  refine ⟨candOf p L (d + es.length) lx (normM d ly ++ es) κ j, List.mem_flatMap.2 ⟨κ, hκ,
    List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩⟩, fun t => ?_⟩
  obtain ⟨s, hs⟩ := hw t
  obtain ⟨e0, he0, he0e⟩ := hes1 s
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem he0
  set Y := targ p L κ (lx.getD t []) j with hY
  have hYd : decMat (decFp p) L L Y =
      ((ε b : K) : Matrix (Fin L) (Fin L) (ZMod p)) * decMat (decFp p) L L (lx.getD t []) ^ (p ^ j) := by
    rw [hY, targ, decMat_matMulP, GroupIso.W16T3b.decMat_frobL, hκe]
  -- a solution of the system: `(w_t, -e_r)`
  set x0 : Fin (d + es.length) → ZMod p :=
    Fin.append (w t) (-(Pi.single (⟨r, hr⟩ : Fin es.length) 1)) with hx0
  have hsol0 : lamM p L (d + es.length) (normM d ly ++ es) x0 = decMat (decFp p) L L Y := by
    rw [lamM_append]
    have e1 : (fun k => x0 (Fin.castAdd es.length k)) = w t := funext fun k => by
      rw [hx0, Fin.append_left]
    have e2 : ∑ r' : Fin es.length, x0 (Fin.natAdd d r') • decMat (decFp p) L L (es.getD r' []) =
        -((ε s : K) : Matrix (Fin L) (Fin L) (ZMod p)) := by
      simp only [hx0, Fin.append_right, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
      rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin es.length)
        (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_smul,
        List.getD_eq_getElem _ _ hr, he0e]
    rw [e1, e2, hs, hYd, add_neg_cancel_right]
  have hsol := (sys_iff (p := p) L (d + es.length) (normM d ly ++ es) Y x0).2 hsol0
  rcases hsolve : FpLA.solve p (L * L) (d + es.length) (colsM L (normM d ly ++ es)) (flatM L Y)
    with _ | m
  · exact absurd ⟨_, hsol⟩ ((FpLA.solve_eq_none_iff _ _ _ _).1 hsolve)
  · have hm := (sys_iff (p := p) L (d + es.length) (normM d ly ++ es) Y _).1
      (FpLA.solve_some hsolve).1
    have hc : (candOf p L (d + es.length) lx (normM d ly ++ es) κ j).getD t [] = m := by
      rw [candOf, getD_map_range _ _ (by omega : (t : ℕ) < d + es.length), ← hY, hsolve,
        Option.getD_some]
    rw [hc]
    rw [lamM_append] at hm
    obtain ⟨c1, hc1⟩ := sum_mem_eps hes2
      (fun r' => decVec (decFp p) (d + es.length) m (Fin.natAdd d r'))
    rw [hc1] at hm
    have hu : decVec (decFp p) d m = fun k => decVec (decFp p) (d + es.length) m
        (Fin.castAdd es.length k) := rfl
    have key := hinj (decVec (decFp p) d m - w t) (-(c1 + s)) (by
      rw [GroupIso.W16T3b.lamM_sub, hs, hu, ← hYd, ← hm, map_neg, map_add,
        Subalgebra.coe_neg, Subalgebra.coe_add]
      abel)
    exact sub_eq_zero.1 key

end Spec

/-! ### Polynomial time -/

theorem normM_polyTime : ComputableInPolyTime (fun z : ℕ × List FMat => normM z.1 z.2)
    (encPair encUnary (encList encFMat)) (encList encFMat) := by
  unfold normM
  refine mapWithInput (f := fun (z : ℕ × List FMat) (k : ℕ) => z.2.getD k []) (by polytime) ?_
  polytime

/-- **The candidates are computed in polynomial time.** -/
theorem candsG_polyTime : ComputableInPolyTime
    (fun z : ℕ × ℕ × ℕ × List FMat × List FMat × List FMat =>
      candsG z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
      (encPair (encList encFMat) (encList encFMat))))))
    (encList (encList encFVec)) := by
  have hn := normM_polyTime
  have hN : ComputableInPolyTime (fun z : ℕ × ℕ × ℕ × List FMat × List FMat × List FMat =>
      normM z.2.2.1 z.2.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
        (encPair (encList encFMat) (encList encFMat)))))) (encList encFMat) :=
    hn.comp (g := fun z : ℕ × ℕ × ℕ × List FMat × List FMat × List FMat =>
      (z.2.2.1, z.2.2.2.2.2)) (by polytime)
  unfold candsG
  exact candsOf_polyTime.comp (g := fun z : ℕ × ℕ × ℕ × List FMat × List FMat × List FMat =>
    (z.1, z.2.1, z.2.1 * z.2.1, z.2.2.1 + z.2.2.2.1.length, z.2.2.2.1, z.2.2.2.2.1,
      normM z.2.2.1 z.2.2.2.2.2 ++ z.2.2.2.1)) (by polytime)

end GroupIso.W18Bal
