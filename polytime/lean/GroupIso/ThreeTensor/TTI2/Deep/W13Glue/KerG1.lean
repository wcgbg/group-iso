import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.KerChild
import GroupIso.ThreeTensor.TTI2.Deep.G1.Main

/-!
# The action through the original spaces: the children of Step G1

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`, `tensor:G1-proof`): the quotient call
`W4Deep.qCall f k` is the layer comparison on `V_k/L`, and the fibre call `W4Deep.fCall` is the
layer comparison on `L` of the fibre instance of `transport:fiber` after the quotient answer
(`transport:fiber`). Both preserve the invariant `KerI` (`kerOut_g1`).
-/

namespace GroupIso.W13Glue

open Matrix GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.Deg2.Alg (CallSt Book grp tr pOf instM rep_unique)
open GroupIso.Deg2.Alg2 (fibInst MembOK' FibIn resRep_ok fibInst_valid)
open GroupIso.MatrixGroup.Alg (selB)
open GroupIso.GroupIsoSec.ModAlg (units)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep

/-- **The children of a local output carry the invariant `KerI`**: the quotient calls of a plan of
the output `o` at `f`, and the fibre calls after their complete answers. -/
def KerOut (R : TRoot) (fib : GroupIso.ThreeTensor.TTI.FibIn → CallSt) (f : CallSt) (o : TLoc) :
    Prop :=
  ∀ pl, o.1 = some pl →
    (∀ j < pl.1.length, KerI (plQ f pl j)) ∧
    ∀ j < pl.1.length, ∀ a gs, PostT R (plQ f pl j) (some (a, gs)) → KerI (fib (f, j, (a, gs)))

variable {R : TRoot}

section Split

variable {f : CallSt} {k : ℕ} (hs : SplitData R f k)
include hs

/-- **The quotient call of Step G1 preserves the invariant.** -/
theorem kerI_qCall (hk : KerI f) : KerI (qCall f k) := by
  have := hs.fact
  have hl := hs.hl
  have hbox : (f.1.d k - (subK f.1 k).length) + (subK f.1 k).length ≤ f.1.d k := by omega
  have hmode : (subK f.1 k).length + (f.1.d k - (subK f.1 k).length) = f.1.d k := by omega
  exact kerI_childInst (J := f.1) hs.par hs.k_lt hbox (mode_top hmode) hs.hinv hs.htri
    (fun ρ hρ g u _ => Phi_L_top rfl hs.par.shape hs.k_lt hbox hmode hs.hinv (hs.htri ρ hρ) g u)
    f.2 f.2 (kerI_frame rfl hk)

/-- **The fibre call of Step G1 preserves the invariant**, after a complete answer `a ⟨gs⟩` of the
quotient call. -/
theorem kerI_fCall (hk : KerI f) {a : List ℕ} {gs : List (List ℕ)}
    (hpost : PostT R (qCall f k) (some (a, gs))) : KerI (fCall membA (f, 0, (a, gs)) k) := by
  have := hs.fact
  have hm : f.1.m = R.m := hs.tinv.ok.2
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  obtain ⟨hpost1, -⟩ := hpost
  have hF := hs.fibIn hpost1
  have hv := hs.tinv.ok.1.2.2
  have hfield : f.1.field = FieldPres.prime (pOf f) := hs.par.field
  have hvJ : (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs).ValidOver (decFp (pOf f)) 3 :=
    fibInst_valid hv hfield membA_spec hF
  have hJ : ParOK (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) (pOf f) :=
    ⟨hfield, hvJ, hs.par.shape, hs.par.P_nil, hs.par.mods⟩
  have hlenB := (colsK_spec (I := f.1) (k := k) (p := pOf f) rfl hs.hd hs.hb).2
  have htriJ : ∀ ρJ, (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs).RepOK (decFp (pOf f)) ρJ →
      TriK (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) k (bK f.1 k) (biK f.1 k) hs.hinv ρJ
        (subK f.1 k).length := by
    intro ρJ hρJ
    obtain ⟨ρ, hρ⟩ := hv.rep
    obtain rfl := rep_unique hρJ (resRep_ok hv hfield membA_spec hF hρ)
    exact triK_of (J := fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) (subK f.1 k)
      (selB f.1.field.p (f.1.d k) (subK f.1 k) (units (f.1.d k))) hlenB hs.hinv _
      (fun g u hu => hs.invar hρ _ u hu)
  have hl0 : (subK f.1 k).length + 0 ≤ f.1.d k := by have := hs.hl; omega
  have hN : ∀ u ∈ (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs).Nsp (decFp (pOf f)),
      Supp (childBox (J := fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) (B := bK f.1 k)
        (Bi := biK f.1 k) (off := 0) (mk := (subK f.1 k).length) hs.k_lt hl0)
        (Tm (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) k (biK f.1 k) *ᵥ
          castL (D_root hJ.shape) u) := by
    intro u hu
    have hu' : u ∈ spanVecs (decFp (pOf f)) f.1.D (fibF f.1 k (biK f.1 k)) := hu
    rw [span_fibF hs.par hs.k_lt hs.hl (bK f.1 k)] at hu'
    exact supp_of_top (J := fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) hJ.shape hs.k_lt
      hs.hl u (LinearMap.mem_ker.1 hu'.2)
  have hkJ : KerI (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs, f.2) :=
    kerI_fibInst hv hfield hs.par.shape membA_spec hF hk f.2
  have : Fact (fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs).field.p.Prime := hs.fact
  exact kerI_childInst (J := fibInst membA f.1 (fibF f.1 k (biK f.1 k)) a gs) hJ hs.k_lt hl0
    mode_bot hs.hinv htriJ
    (fun ρ hρ g u hu => Phi_L_bot rfl hJ.shape hs.k_lt hl0 hs.hinv (htriJ ρ hρ) g u (hN u hu))
    f.2 f.2 hkJ

end Split

/-- **The children of Step G1 carry the invariant** (`tensor:G1`). -/
theorem kerOut_g1 {f : CallSt} (hf : TInv R f) (hi : Initialized f) (hz : ¬ ZeroN f)
    (hk : KerI f) {o : TLoc} (ho : g1A f = some o) : KerOut R (fib1A membA) f o := by
  cases hfk : findK f.1 with
  | none => simp [g1A, hfk] at ho
  | some k =>
    simp only [g1A, hfk, Option.elim_some, Option.some.injEq] at ho
    subst ho
    have hs := SplitData.of_findK hf hi hz hfk
    intro pl hpl
    simp only [oneLoc, Option.some.injEq] at hpl
    subst hpl
    refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
    · have : j = 0 := by simpa using hj
      subst this
      exact kerI_qCall hs hk
    · have : j = 0 := by simpa using hj
      subst this
      have hfib : fib1A membA (f, 0, (a, gs)) = fCall membA (f, 0, (a, gs)) k := by
        simp [fib1A, hfk]
      rw [hfib]
      exact kerI_fCall hs hk hpost

end GroupIso.W13Glue
