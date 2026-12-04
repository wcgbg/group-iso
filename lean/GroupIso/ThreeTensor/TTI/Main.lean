import GroupIso.ThreeTensor.TTI.Initial
import GroupIso.ThreeTensor.TTI.PolyTime
import GroupIso.Deg2.Alg.Size
import GroupIso.Deg2.Alg.Root
import GroupIso.Cited.Algorithmic.Sims71
import GroupIso.ThreeTensor.TTI2.Assembly

/-!
# The complete 3-tensor isomorphism algorithm: assembly

`tensor:three-tensor` and its proof of `tensor:three-tensor`: apply
`tensor:algorithm-correctness` and `tensor:algorithm-running-time` to the initial call
`(tensor:initial-call)` with the prescribed group `Γ_in`.

* `runT`: the machine of `TTI/Machine.lean` run from a call, with the fuel `(L + 1)^K + 1` and
  the watchdog bound `100 (L + 1)^{K+4}`, where `L` is the encoded length of the call.
* `runT_polyTime`: it is polynomial-time (`GroupIso.Deg2.Alg.run_polyTime`).
* `runT_correct`: on an initial call it returns the complete transporter, given the local
  reductions (`StepsOK`, `SizeHyp` from the bounds of `tensor_local_reductions`).
* `tensor_three_tensor_alg`: the statement of `tensor:three-tensor`, from `initial_call`
  (proved), the local reductions `tensor_local_reductions` (reduced to the steps of
  `TTI2/Steps.lean` in `TTI2/Assembly.lean`) and `sims71_succinctGens`.
-/

namespace GroupIso.ThreeTensor.TTI

open Turing.MultiTapeTM
open GroupIso.Deg2.Alg (CallSt encCallSt grp tr run_polyTime SgOK len_perm len_list len_unary
  le_encLen)

/-- The watchdog bound of a run from the call `f`. -/
noncomputable def capOf (K : ℕ) (f : CallSt) : ℕ := 100 * ((encCallSt f).length + 1) ^ (K + 4)

/-- The fuel of a run from the call `f`. -/
noncomputable def fuelOf (K : ℕ) (f : CallSt) : ℕ := ((encCallSt f).length + 1) ^ K + 1

/-- **The run from a call**, with the fuel and the watchdog bound of the exponent `K`. -/
noncomputable def runT (S : Steps) (K : ℕ) (f : CallSt) : TransOut :=
  solve S (capOf K f) (fuelOf K f) f

theorem encLenC_polyTime : ComputableInPolyTime (fun f : CallSt => (encCallSt f).length)
    encCallSt encUnary := GroupIso.Deg2.Alg.encLen_polyTime encCallSt

/-- **The run is polynomial-time** when the local work is. -/
theorem runT_polyTime {S : Steps} (h : StepsPT S) (K : ℕ) :
    ComputableInPolyTime (runT S K) encCallSt QTMTInst.encOut := by
  obtain ⟨hst, hres⟩ := steps_polyTime h
  clear h
  have hl := encLenC_polyTime
  have hp1 : ComputableInPolyTime (fun n : ℕ => 100 * (n + 1) ^ (K + 4)) encUnary encUnary := by
    clear hst hres hl; polytime
  have hp2 : ComputableInPolyTime (fun n : ℕ => (n + 1) ^ K + 1) encUnary encUnary := by
    clear hst hres hl hp1; polytime
  have hcap : ComputableInPolyTime (capOf K) encCallSt encUnary :=
    hp1.comp (g := fun f : CallSt => (encCallSt f).length) hl
  have hfuel : ComputableInPolyTime (fuelOf K) encCallSt encUnary :=
    hp2.comp (g := fun f : CallSt => (encCallSt f).length) hl
  have hinit : ComputableInPolyTime (fun f : CallSt => ((f, none) : TFrame)) encCallSt
      encTFrame := by clear hst hres hl hp1 hp2 hcap hfuel; polytime
  have hpb : PolyBounded (fun f => (encCallSt f).length) (capOf K) := by
    unfold capOf
    exact (PolyBounded.const 100).mul ((PolyBounded.self.add (.const 1)).pow (K + 4))
  exact run_polyTime (fun _ => startF S) (fun _ => resumeF S) okFr okAns none
    (par := capOf K) (fuel := fuelOf K) (init := fun f => ((f, none) : TFrame))
    hcap hfuel hinit hst hres okFr_polyTime okAns_polyTime (cap := capOf K) hpb
    (fun f fr hok => by
      simp only [okFr, decide_eq_true_eq] at hok
      unfold frameLen at hok; exact hok)
    (fun f out hok => by
      simp only [okAns, decide_eq_true_eq] at hok
      unfold ansLen at hok; exact hok)

/-! ### Sizes -/

section Sizes

variable {R : TRoot}

/-- Encoded answers with at most `L²` generators, of degree `m ≤ L`. -/
theorem len_ansT {out : TransOut} (h : SmallAnsT R out) (hmL : R.m ≤ R.L) :
    (QTMTInst.encOut out).length ≤ 20 * (R.L + 1) ^ 4 := by
  set M := R.L + 1
  rcases out with _ | ⟨w, gs⟩
  · simp [QTMTInst.encOut, encOption_none]
  · obtain ⟨hperm, hlen⟩ := h w gs rfl
    have hm : R.m ≤ M := by omega
    have hLL : R.L * R.L ≤ M ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    have cw := len_perm (hperm w (List.mem_cons_self ..)) hm
    have cg : (encList (encList encUnary) gs).length ≤ M ^ 2 * (2 * (M * (2 * M + 1)) + 1) :=
      len_list (hlen.trans hLL) fun l hl => len_perm (hperm l (List.mem_cons_of_mem _ hl)) hm
    have hM1 : 1 ≤ M := by omega
    have p2 : M ^ 1 ≤ M ^ 2 := Nat.pow_le_pow_right hM1 (by norm_num)
    have p3 : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by norm_num)
    have p4 : M ^ 3 ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by norm_num)
    have e1 : M ^ 1 = M := pow_one M
    have w' : M * (2 * M + 1) = 2 * M ^ 2 + M := by ring
    have g' : M ^ 2 * (2 * (M * (2 * M + 1)) + 1) = 4 * M ^ 4 + 2 * M ^ 3 + M ^ 2 := by ring
    simp only [QTMTInst.encOut, encOption_some, List.length_cons, length_encPair]
    omega

/-- **The watchdog accepts the frames and answers of a run** whose calls have encodings and
potentials at most `(L + 1)^K`. -/
theorem sizeHyp_of {Inv : CallSt → Prop} {pot : CallSt → ℕ} {K : ℕ} (hmL : R.m ≤ R.L)
    (hb : ∀ f, Inv f → (encCallSt f).length ≤ (R.L + 1) ^ K ∧ pot f ≤ (R.L + 1) ^ K) :
    SizeHyp R Inv pot (100 * (R.L + 1) ^ (K + 4)) := by
  have hM1 : 1 ≤ R.L + 1 := by omega
  have hK : (R.L + 1) ^ K ≤ (R.L + 1) ^ (K + 4) := Nat.pow_le_pow_right hM1 (by omega)
  have h4 : (R.L + 1) ^ 4 ≤ (R.L + 1) ^ (K + 4) := Nat.pow_le_pow_right hM1 (by omega)
  have h2 : (R.L + 1) ^ 2 ≤ (R.L + 1) ^ 4 := Nat.pow_le_pow_right hM1 (by norm_num)
  have h1 : (R.L + 1) ^ 1 ≤ (R.L + 1) ^ 2 := Nat.pow_le_pow_right hM1 (by norm_num)
  have e1 : (R.L + 1) ^ 1 = R.L + 1 := pow_one _
  have hans : ∀ out, SmallAnsT R out → ansLen out ≤ 100 * (R.L + 1) ^ (K + 4) := fun out h => by
    have := len_ansT h hmL
    unfold ansLen; omega
  refine ⟨fun f hf => ?_, hans, fun f j ph acc hf hj hph hacc => ?_⟩
  · obtain ⟨hl, -⟩ := hb f hf
    unfold frameLen
    have h1 : (encTFrame (f, none)).length = 2 * (encCallSt f).length + 1 +
        (encOption encTK none).length := length_encPair _
    rw [encOption_none, List.length_nil] at h1
    omega
  · obtain ⟨hl, hp⟩ := hb f hf
    have ha := len_ansT hacc hmL
    have hm : R.m ≤ R.L + 1 := by omega
    have hph' : (encOption encPermL ph).length ≤ 1 + (R.L + 1) * (2 * (R.L + 1) + 1) := by
      rcases ph with _ | a
      · simp [encOption_none]
      · simp only [encOption_some, List.length_cons]
        have : (encPermL a).length ≤ (R.L + 1) * (2 * (R.L + 1) + 1) := len_perm (hph a rfl) hm
        omega
    have e2 : (R.L + 1) * (2 * (R.L + 1) + 1) = 2 * (R.L + 1) ^ 2 + (R.L + 1) := by ring
    unfold frameLen
    have h1 : (encTFrame (f, some (j, ph, acc))).length = 2 * (encCallSt f).length + 1 +
        (encOption encTK (some (j, ph, acc))).length := length_encPair _
    have h3 : (encOption encTK (some (j, ph, acc))).length =
        1 + (2 * j + 1 + (2 * (encOption encPermL ph).length + 1 +
          (QTMTInst.encOut acc).length)) := by
      simp only [encTK, encOption_some, List.length_cons, length_encPair, len_unary]; ring
    omega

/-- The permutation degree of a call is at most its encoded length. -/
theorem m_le_encCallSt (f : CallSt) : f.1.m ≤ (encCallSt f).length := by
  have := (le_encLen f.1).2.1
  have : (encCallSt f).length = 2 * (QTMTInst.enc f.1).length + 1 +
      (GroupIso.Deg2.Alg.encBook f.2).length := length_encPair _
  omega

end Sizes

/-- **Correctness of the run on an initial call** (`tensor:cost-recursion`): given the
local reductions of `tensor_local_reductions`, the run from an initial call returns its complete
transporter. -/
theorem runT_correct {S : Steps} {K : ℕ} {Inv : TRoot → CallSt → Prop}
    {pot : TRoot → CallSt → ℕ} (hsg : SgOK S.sg)
    (hspec : ∀ R : TRoot,
      (∀ f, IsRoot R f → Inv R f) ∧
      (∀ f, Inv R f → CallOK R f ∧ (encCallSt f).length ≤ (R.L + 1) ^ K ∧
        pot R f ≤ (R.L + 1) ^ K) ∧
      (∀ f, Inv R f → LocOK R (Inv R) (pot R) S.fib f (S.loc f)))
    {f : CallSt} (hf : IsRoot ⟨f.1.m, (encCallSt f).length⟩ f) :
    PostT ⟨f.1.m, (encCallSt f).length⟩ f (runT S K f) := by
  set R : TRoot := ⟨f.1.m, (encCallSt f).length⟩ with hR
  obtain ⟨hroot, hinv, hloc⟩ := hspec R
  have hmL : R.m ≤ R.L := m_le_encCallSt f
  have hok : StepsOK R S (Inv R) (pot R) :=
    ⟨fun g hg => (hinv g hg).1, hloc, hsg, hmL⟩
  have hsz := sizeHyp_of (K := K) hmL fun g hg => ⟨(hinv g hg).2.1, (hinv g hg).2.2⟩
  have hf' := hroot f hf
  have hp : pot R f ≤ ((encCallSt f).length + 1) ^ K := (hinv f hf').2.2
  exact solve_correct hok hsz hf' (by unfold fuelOf; omega)

/-- **`tensor:three-tensor`, assembled** (`tensor:three-tensor`; proof of `tensor:three-tensor`): Algorithm
`tensor:algorithm`, run as a fuelled machine on the initial call (`initial_call`), from the local
reductions `tensor_local_reductions` and the cited `sims71_succinctGens`. -/
theorem tensor_three_tensor_alg : ∃ alg : TI3CosetInst → TI3CosetInst.Out,
    ComputableInPolyTime alg TI3CosetInst.enc TI3CosetInst.encOut ∧
      ∀ I : TI3CosetInst, I.Valid → I.Spec (alg I) := by
  obtain ⟨root, recover, hrootPT, hrecPT, hroot⟩ := initial_call
  obtain ⟨loc, fib, K, Inv, pot, hlocPT, hfibPT, hspec⟩ := tensor_local_reductions
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  let sg : ℕ × List (List ℕ) → List ℕ := fun p => sgA ⟨p.1, p.2⟩
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  let S : Steps := ⟨loc, fib, sg⟩
  have hPT : StepsPT S := ⟨hlocPT, hfibPT, hsgPT.comp hmkSg⟩
  have hsg : SgOK S.sg := fun m gs h => hsgS ⟨m, gs⟩ h
  refine ⟨fun I => recover (I, runT S K (root I)), ?_, fun I hI => ?_⟩
  · have hrun := (runT_polyTime hPT K).comp hrootPT
    exact hrecPT.comp (g := fun I => (I, runT S K (root I)))
      ((ComputableInPolyTime.id' (encIn := TI3CosetInst.enc)).prod hrun)
  · obtain ⟨hR, hrec⟩ := hroot I hI
    exact hrec _ (runT_correct (K := K) hsg hspec hR).1

end GroupIso.ThreeTensor.TTI
