import GroupIso.ThreeTensor.TTI2.Deep.G7.Main
import GroupIso.ThreeTensor.TTI2.Deep.W12Glue.G7

/-!
# The action through the original spaces: the invariant

`tensor:state`: in Algorithm `tensor:algorithm` the group `H ≤ Γ` is a matrix group on the
original spaces, the arguments are subquotients of the original spaces with the induced action,
and the translations of a call are induced from its data by the element of `H` acting there. The
Lean root group is a permutation group that may act on the original spaces with a kernel, so this
is an invariant of the calls of a run.

* `KerI f`: every element `κ` of the group of `f` acting trivially on the original spaces (the
  modules `origIdx f i`) acts trivially on the three arguments, and its translation lies in `P`
  (for every representation and translation lift consistent with the listed data).
* `kerI_root`: it holds at an initial call (the arguments are the original spaces, and the
  translations vanish).
* `kerI_argFactorAll`, `kerI_transFactor`: on a call satisfying the invariant `TInv`, it gives
  `W12Glue.ArgFactorAll` and `W12G7.TransFactor` (the actions on the arguments and the translations
  are determined by the action on the original spaces).
* `kerI_trivFib`, `kerI_fibT`: it holds at the trivial fibres (zero arguments).
* `kerI_frame`: it depends only on the instance of the call, not on its bookkeeping.
-/

namespace GroupIso.W13Glue

open GroupIso.Deg2.Alg (CallSt grp tr pOf instM rep_unique cocycle_unique)
open GroupIso.ThreeTensor.TTI (TRoot IsRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (origRep origRep_apply)

/-- **Elements acting trivially on the original spaces act trivially on the arguments and have
translations in `P`** (`tensor:state`), for every representation `ρ` and translation lift `ĉ`
consistent with the listed data of the call `f`. -/
def KerI (f : CallSt) : Prop :=
  ∀ ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)),
    f.1.RepOK (decFp (pOf f)) ρ → ∀ ch, f.1.CocycleOK (decFp (pOf f)) ρ ch →
    ∀ κ : f.1.H, (∀ i < 3, ρ (origIdx f i) κ = 1) →
      (∀ k < 3, ρ k κ = 1) ∧ ch κ ∈ f.1.Psp (decFp (pOf f))

/-- The invariant depends only on the instance of the call. -/
theorem kerI_frame {f g : CallSt} (h : g.1 = f.1) (hf : KerI f) : KerI g := by
  obtain ⟨I, b⟩ := g
  obtain ⟨J, b'⟩ := f
  dsimp only at h
  subst h
  exact hf

/-- A cocycle modulo `P` that is one at the identity lies in `P` there. -/
theorem ch_one_mem {I : QTMTInst} [Fact I.field.p.Prime]
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    {ch : I.H → Fin I.D → ZMod I.field.p} (hch : I.CocycleOK (decFp I.field.p) ρ ch) :
    ch 1 ∈ I.Psp (decFp I.field.p) := by
  have e := hch.2.1 1 1
  have hL : I.L ρ 1 = 1 := by
    unfold QTMTInst.L
    simp only [map_one]
    exact shapeMat_one _
  rw [hL, Matrix.one_mulVec, mul_one] at e
  have : ch 1 - (ch 1 + ch 1) = - ch 1 := by abel
  rw [this] at e
  simpa using e

/-- **The invariant holds at an initial call**: the arguments are the original spaces, and the
listed translations vanish, so every translation lift lies in `P`. -/
theorem kerI_root {R : TRoot} {f : CallSt} (hf : IsRoot R f) : KerI f := by
  have hv : f.1.ValidOver (decFp (pOf f)) 3 := hf.valid.2.2
  have : Fact (pOf f).Prime := ⟨hf.valid.1⟩
  intro ρ hρ ch hch κ hκ
  have ho : ∀ i, origIdx f i = i := fun i => by simp [origIdx, hf.dims]
  refine ⟨fun k hk => by have := hκ k hk; rwa [ho] at this, ?_⟩
  have h0 : f.1.CocycleOK (decFp (pOf f)) ρ 0 := by
    refine ⟨fun _ => Submodule.zero_mem _, fun g h => by simp, fun j hj σ' hσ' => ?_⟩
    have hz : decVec (decFp (pOf f)) f.1.D (f.1.c.getD j []) = 0 := by
      by_cases hjc : j < f.1.c.length
      · rw [List.getD_eq_getElem _ _ hjc]
        exact hf.c_zero _ (List.getElem_mem hjc)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hjc)]
        funext z; simp [decVec, decFp]
    rw [hz, sub_zero]; exact Submodule.zero_mem _
  have e := cocycle_unique hv rfl hρ hch h0 κ
  simpa using e

section Factor

variable {R : TRoot} {f : CallSt}

/-- **The invariant at the level of the instance**: on a call with `P = 0`, two elements acting
alike on the original spaces act alike on the arguments and have the same translation. -/
theorem kerI_eq (hk : KerI f) (hP : f.1.Psp (decFp (pOf f)) = ⊥)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) {ch : f.1.H → Fin f.1.D → ZMod (pOf f)}
    (hch : f.1.CocycleOK (decFp (pOf f)) ρ ch) (σ τ : f.1.H)
    (h : ∀ i < 3, ρ (origIdx f i) σ = ρ (origIdx f i) τ) :
    (∀ k < 3, ρ k σ = ρ k τ) ∧ ch σ = ch τ := by
  have hκ : ∀ i < 3, ρ (origIdx f i) (σ⁻¹ * τ) = 1 := by
    intro i hi
    rw [map_mul, ← h i hi, ← map_mul, inv_mul_cancel, map_one]
  obtain ⟨h1, h2⟩ := hk ρ hρ ch hch (σ⁻¹ * τ) hκ
  have e0 : τ = σ * (σ⁻¹ * τ) := by group
  refine ⟨fun k hk3 => by rw [e0, map_mul, h1 k hk3, mul_one], ?_⟩
  rw [hP, Submodule.mem_bot] at h2
  have e := hch.2.1 σ (σ⁻¹ * τ)
  rw [hP, Submodule.mem_bot, h2, Matrix.mulVec_zero, add_zero, ← e0] at e
  exact (sub_eq_zero.1 e).symm

/-- On a call with the invariant `TInv`, the invariant `KerI` gives `W12Glue.ArgFactorAll`. -/
theorem kerI_argFactorAll (hf : TInv R f) (hk : KerI f) : GroupIso.W12Glue.ArgFactorAll R f := by
  have hm : f.1.m = R.m := hf.ok.2
  have hv := hf.ok.1.2.2
  have hP : f.1.Psp (decFp (pOf f)) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hf.P_nil _
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  intro k hk3 ρ hρ σ τ hστ
  have hρ' : ∃ ρ, (instM f f.1.m).RepOK (decFp (pOf f)) ρ := ⟨ρ, hρ⟩
  have hc : Classical.choose hρ' = ρ := rep_unique (Classical.choose_spec hρ') hρ
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have h : ∀ i < 3, ρ (origIdx f i) σ = ρ (origIdx f i) τ := by
    intro i hi
    have e := congrFun hστ ⟨i, hi⟩
    rw [origRep_apply hρ', origRep_apply hρ', hc] at e
    exact e
  exact (kerI_eq hk hP hρ hch σ τ h).1 k hk3

/-- On a call with the invariant `TInv`, the invariant `KerI` gives `W12G7.TransFactor`. -/
theorem kerI_transFactor (hf : TInv R f) (hk : KerI f) : GroupIso.W12G7.TransFactor R f := by
  have hm : f.1.m = R.m := hf.ok.2
  have hP : f.1.Psp (decFp (pOf f)) = ⊥ := GroupIso.W4Deep.Psp_eq_bot hf.P_nil _
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  intro ρ hρ ch hch σ τ hστ
  have hρ' : ∃ ρ, (instM f f.1.m).RepOK (decFp (pOf f)) ρ := ⟨ρ, hρ⟩
  have hc : Classical.choose hρ' = ρ := rep_unique (Classical.choose_spec hρ') hρ
  have h : ∀ i < 3, ρ (origIdx f i) σ = ρ (origIdx f i) τ := by
    intro i hi
    have e := congrFun hστ ⟨i, hi⟩
    rw [origRep_apply hρ', origRep_apply hρ', hc] at e
    exact e
  have e := (kerI_eq hk hP hρ hch σ τ h).2
  change ch σ - ch τ ∈ f.1.Psp (decFp (pOf f))
  rw [e, sub_self]
  exact Submodule.zero_mem _

end Factor

/-! ### The trivial fibres -/

/-- The invariant holds at a call with zero arguments. -/
theorem kerI_of_dims {f : CallSt} (hd : ∀ i < 3, f.1.d i = 0) (hD : f.1.D = 0) : KerI f := by
  intro ρ _ ch _ κ _
  refine ⟨fun k hk => ?_, ?_⟩
  · have h0 := hd k hk
    ext a
    exact absurd a.2 (by omega)
  · have : ch κ = 0 := funext fun a => absurd a.2 (by omega)
    rw [this]; exact Submodule.zero_mem _

theorem kerI_trivInst (I : QTMTInst) (gs : List (List ℕ)) (b : GroupIso.Deg2.Alg.Book) :
    KerI (trivInst I gs, b) := by
  have hd : ∀ i < 3, (trivInst I gs).d i = 0 := fun i hi => by
    simp only [trivInst, QTMTInst.d]
    interval_cases i <;> rfl
  refine kerI_of_dims hd ?_
  show shapeDim (trivInst I gs).d rootShape = 0
  rw [GroupIso.W4Deep.shapeDim_root, hd 0 (by norm_num)]
  simp

theorem kerI_trivFib (x : GroupIso.ThreeTensor.TTI.FibIn) : KerI (trivFib x) :=
  kerI_trivInst _ _ _

theorem kerI_fibT (x : GroupIso.ThreeTensor.TTI.FibIn) : KerI (GroupIso.W11DeepT.fibT x) :=
  kerI_trivInst _ _ _

end GroupIso.W13Glue
