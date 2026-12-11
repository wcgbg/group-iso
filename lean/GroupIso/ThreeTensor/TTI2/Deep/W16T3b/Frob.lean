import GroupIso.Deg2.Alg2.FpArithPolyTime
import GroupIso.Prelim.QTMT

/-!
# Step T3(b): Frobenius powers of listed matrices

The maps `ψ : z ↦ κ z^{p^j}` of Step T3(b) of Algorithm `tensor:algorithm` (`tensor:T3`),
for field elements represented by matrices over `F_p` (the regular representation of the field
`𝕂` of `tensor:ordinary-field-maps`): the power `X^e` by `e` multiplications (`powL`), and
`X^{p^j}` by `j` such powers with `e = p` (`frobL`). Both are iterations of matrix products in
normal form (`Deg2.Alg2.FpA.matMulP`), so their states have bounded size and the iterations are
polynomial-time (`powL_polyTime`, `frobL_polyTime`; `p` is unary).

Not a numbered environment; all proved.
-/

namespace GroupIso.W16T3b

open Matrix Turing.MultiTapeTM ComputableInPolyTime
open GroupIso.Deg2.Alg2.FpA (md matMulP idMatP normMatP dotP dotStep elt md_le decMat_matMulP
  decMat_idMatP decMat_normMatP)
open QTMTInst (encFMat encFVec encElt)

/-- `X^e` for a listed `L × L` matrix, by `e` multiplications. -/
def powL (p L : ℕ) (X : FMat) (e : ℕ) : FMat := (fun Z => matMulP p L Z X)^[e] (idMatP p L)

/-- `X^{p^j}` for a listed `L × L` matrix, by `j` powers with exponent `p`. -/
def frobL (p L : ℕ) (X : FMat) (j : ℕ) : FMat := (fun Y => powL p L Y p)^[j] (normMatP p L X)

/-! ### Decoding -/

section Decode

variable {p : ℕ} [Fact p.Prime]

theorem decMat_powL (L : ℕ) (X : FMat) (e : ℕ) :
    decMat (decFp p) L L (powL p L X e) = (decMat (decFp p) L L X) ^ e := by
  induction e with
  | zero => exact decMat_idMatP L
  | succ e ih =>
    rw [powL, Function.iterate_succ_apply', decMat_matMulP, ← powL, ih, pow_succ]

theorem decMat_frobL (L : ℕ) (X : FMat) (j : ℕ) :
    decMat (decFp p) L L (frobL p L X j) = (decMat (decFp p) L L X) ^ (p ^ j) := by
  induction j with
  | zero => rw [frobL, Function.iterate_zero_apply, decMat_normMatP, pow_zero, pow_one]
  | succ j ih =>
    rw [frobL, Function.iterate_succ_apply', ← frobL, decMat_powL, ih, ← pow_mul, pow_succ]

end Decode

/-! ### Sizes -/

/-- A bound on the encoded size of an `L × L` matrix in normal form. -/
def matB (p L : ℕ) : ℕ := L * (2 * (L * (2 * (2 * p + 1) + 1)) + 1)

theorem length_encList_le_mul' {F : Type} {encF : F ↪ List Bool} {l : List F} {c : ℕ}
    (h : ∀ k ∈ l, (encF k).length ≤ c) : (encList encF l).length ≤ l.length * (2 * c + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have := ih fun k hk => h k (List.mem_cons_of_mem _ hk)
    simp only [encList_cons, List.length_append, length_frame, List.length_cons]
    nlinarith

/-- An `L × L` matrix of entries `[f i j]` with `f i j ≤ p` has encoded size at most `matB p L`. -/
theorem length_normal_le (p L : ℕ) (f : ℕ → ℕ → ℕ) (hf : ∀ i j, f i j ≤ p) :
    (encFMat ((List.range L).map fun i => (List.range L).map fun j => [f i j])).length ≤
      matB p L := by
  unfold matB
  refine (length_encList_le_mul' (c := L * (2 * (2 * p + 1) + 1)) fun r hr => ?_).trans
    (by simp)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine (length_encList_le_mul' (c := 2 * p + 1) fun e he => ?_).trans (by simp)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  refine (length_encList_le_mul' (c := p) fun x hx => ?_).trans (by simp)
  rw [List.mem_singleton.1 hx]
  simp only [encUnary_apply, List.length_replicate]
  exact hf i j

theorem dotP_le (p n : ℕ) (r v : FVec) : dotP p n r v ≤ p := by
  unfold dotP
  have key : ∀ (l : List ℕ) (a : ℕ), a ≤ p → l.foldl (dotStep p r v) a ≤ p := by
    intro l
    induction l with
    | nil => exact fun a h => h
    | cons x l ih => exact fun a _ => ih _ (md_le p _)
  exact key _ 0 (Nat.zero_le _)

theorem length_matMulP_le (p L : ℕ) (A B : FMat) : (encFMat (matMulP p L A B)).length ≤ matB p L :=
  length_normal_le p L _ fun _ _ => dotP_le _ _ _ _

theorem length_idMatP_le (p L : ℕ) : (encFMat (idMatP p L)).length ≤ matB p L :=
  length_normal_le p L _ fun _ _ => md_le _ _

theorem length_normMatP_le (p L : ℕ) (A : FMat) : (encFMat (normMatP p L A)).length ≤ matB p L :=
  length_normal_le p L _ fun _ _ => md_le _ _

theorem length_powL_le (p L : ℕ) (X : FMat) (e : ℕ) : (encFMat (powL p L X e)).length ≤ matB p L := by
  cases e with
  | zero => exact length_idMatP_le p L
  | succ e =>
    rw [powL, Function.iterate_succ_apply']
    exact length_matMulP_le _ _ _ _

theorem length_frobL_le (p L : ℕ) (X : FMat) (j : ℕ) :
    (encFMat (frobL p L X j)).length ≤ matB p L := by
  cases j with
  | zero => exact length_normMatP_le p L X
  | succ j =>
    rw [frobL, Function.iterate_succ_apply']
    exact length_powL_le _ _ _ _

/-! ### Polynomial time -/

theorem polyBounded_matB {α : Type} {enc : α ↪ List Bool} {p L : α → ℕ}
    (hp : PolyBounded (fun x => (enc x).length) p) (hL : PolyBounded (fun x => (enc x).length) L) :
    PolyBounded (fun x => (enc x).length) (fun x => matB (p x) (L x)) := by
  unfold matB
  exact hL.mul (((PolyBounded.const 2).mul (hL.mul (((PolyBounded.const 2).mul
    (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1))).add (PolyBounded.const 1)))).add
    (PolyBounded.const 1))

theorem powL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × ℕ => powL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encUnary))) encFMat := by
  have hp : PolyBounded (fun x : ℕ × ℕ × FMat × ℕ =>
      (encPair encUnary (encPair encUnary (encPair encFMat encUnary)) x).length) (fun x => x.1) :=
    PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hL : PolyBounded (fun x : ℕ × ℕ × FMat × ℕ =>
      (encPair encUnary (encPair encUnary (encPair encFMat encUnary)) x).length)
      (fun x => x.2.1) :=
    PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hmul := GroupIso.Deg2.Alg2.FpA.matMulP_polyTime
  exact iterateWith (encIn := encPair encUnary (encPair encUnary (encPair encFMat encUnary)))
    (encState := encFMat) (encPar := encPair encUnary (encPair encUnary encFMat))
    (par := fun x : ℕ × ℕ × FMat × ℕ => (x.1, x.2.1, x.2.2.1)) (count := fun x => x.2.2.2)
    (init := fun x => idMatP x.1 x.2.1) (step := fun q Z => matMulP q.1 q.2.1 Z q.2.2)
    (by polytime) (by polytime) (by polytime) (by polytime)
    (bound := fun x => matB x.1 x.2.1) (polyBounded_matB hp hL)
    (fun x i _ => length_powL_le x.1 x.2.1 x.2.2.1 i)

theorem frobL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FMat × ℕ => frobL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encFMat encUnary))) encFMat := by
  have hp : PolyBounded (fun x : ℕ × ℕ × FMat × ℕ =>
      (encPair encUnary (encPair encUnary (encPair encFMat encUnary)) x).length) (fun x => x.1) :=
    PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hL : PolyBounded (fun x : ℕ × ℕ × FMat × ℕ =>
      (encPair encUnary (encPair encUnary (encPair encFMat encUnary)) x).length)
      (fun x => x.2.1) :=
    PolyBounded.mono PolyBounded.self fun x => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
  have hpow := powL_polyTime
  have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × FMat => powL q.1.1 q.1.2 q.2 q.1.1)
      (encPair (encPair encUnary encUnary) encFMat) encFMat :=
    hpow.comp (g := fun q : (ℕ × ℕ) × FMat => (q.1.1, q.1.2, q.2, q.1.1)) (by polytime)
  exact iterateWith (encIn := encPair encUnary (encPair encUnary (encPair encFMat encUnary)))
    (encState := encFMat) (encPar := encPair encUnary encUnary)
    (par := fun x : ℕ × ℕ × FMat × ℕ => (x.1, x.2.1)) (count := fun x => x.2.2.2)
    (init := fun x => normMatP x.1 x.2.1 x.2.2.1) (step := fun q Y => powL q.1 q.2 Y q.1)
    (by polytime) (by polytime) (by polytime) hstep
    (bound := fun x => matB x.1 x.2.1) (polyBounded_matB hp hL)
    (fun x i _ => length_frobL_le x.1 x.2.1 x.2.2.1 i)

end GroupIso.W16T3b
