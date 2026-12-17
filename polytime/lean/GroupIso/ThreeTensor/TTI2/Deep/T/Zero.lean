import GroupIso.ThreeTensor.TTI2.Basic

/-!
# The tensor reductions: zero tensors

The first test of the tensor reductions of Algorithm `tensor:algorithm` (`tensor:tensor-reductions`):
the input is an ordinary comparison `C(gH; A; Z, ρ; Z; 0; T, T')`
(`tensor:G7`: `N = Z`, no translations, `x = T`, `y = T'`); "If either tensor is zero,
return `gH` when both are zero and emptiness otherwise. If both are nonzero, start at Step T0."

* `Ordinary f`: the listed translations of the call decode to zero (`c = 0`).
* `trans_ordinary`: on an ordinary call, every lift of the translations vanishes, so the
  transporter is `{h ∈ H : ρ_h(x) = y}`.
* `zeroT f`: the answer if one of the tensors is zero (`some`), `none` if both are nonzero.
* `zeroT_spec`, `zeroT_none`: on an ordinary call satisfying the invariant, the answer is the
  complete transporter; if it is `none`, both tensors are nonzero.
-/

namespace GroupIso.W11DeepT

open Matrix
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM permRep_idL closure_eq_genGroup
  forall₂_decPerm decPerm_mem_genGroup L_one L_mul)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT rootShape callOK_valid tr_subsetT)
open GroupIso.ThreeTensor.TTI2

/-! ### Ordinary comparisons -/

/-- **An ordinary comparison** (`tensor:G7`): the listed
translations of the generators decode to zero. -/
def Ordinary (f : CallSt) : Prop :=
  ∀ j < f.1.gens.length, decVec (decFp (pOf f)) f.1.D (f.1.c.getD j []) = 0

section Inst

variable {I : QTMTInst} {p : ℕ} [Fact p.Prime]

/-- On an instance with `P = 0` whose listed translations vanish, every lift of the translations
vanishes. -/
theorem ch_eq_zero (hp : I.field.p = p) (hP : I.Psp (decFp p) = ⊥)
    (hc : ∀ j < I.gens.length, decVec (decFp p) I.D (I.c.getD j []) = 0)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch) (h : I.H) : ch h = 0 := by
  have hco : ∀ g h : I.H, ch (g * h) = ch g + I.L ρ g *ᵥ ch h := fun g h => by
    have e := hch.2.1 g h
    rw [hP, Submodule.mem_bot] at e
    exact sub_eq_zero.1 e
  have h1 : ch 1 = 0 := by
    have e := hco 1 1
    rw [mul_one, L_one I ρ hp, one_mulVec] at e
    have : ch 1 + ch 1 - ch 1 = ch 1 - ch 1 := by rw [← e]
    simpa using this
  let T : Subgroup (Equiv.Perm (Fin I.m)) :=
    { carrier := {σ | ∃ hσ : σ ∈ I.H, ch ⟨σ, hσ⟩ = 0}
      one_mem' := ⟨I.H.one_mem, h1⟩
      mul_mem' := by
        rintro a b ⟨ha, ea⟩ ⟨hb, eb⟩
        refine ⟨I.H.mul_mem ha hb, ?_⟩
        have := hco ⟨a, ha⟩ ⟨b, hb⟩
        rw [ea, eb, mulVec_zero, add_zero] at this
        exact this
      inv_mem' := by
        rintro a ⟨ha, ea⟩
        refine ⟨I.H.inv_mem ha, ?_⟩
        have := hco ⟨a⁻¹, I.H.inv_mem ha⟩ ⟨a, ha⟩
        have e1 : (⟨a⁻¹, I.H.inv_mem ha⟩ : I.H) * ⟨a, ha⟩ = 1 := Subtype.ext (inv_mul_cancel a)
        rw [e1, h1, ea, mulVec_zero, add_zero] at this
        exact this.symm }
  have hle : I.H ≤ T := by
    show Subgroup.closure _ ≤ T
    rw [Subgroup.closure_le]
    rintro σ ⟨l, hl, hσ⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    refine ⟨mem_genGroup_of_permRep (List.getElem_mem hj) hσ, ?_⟩
    have e := hch.2.2 j hj σ hσ
    rw [hP, Submodule.mem_bot, hc j hj, sub_zero] at e
    exact e
  obtain ⟨_, e⟩ := hle h.2
  exact e

end Inst

variable {R : TRoot} {f : CallSt}

/-- **The transporter of an ordinary comparison** is `{h ∈ H : ρ_h(x) = y}` (read with the
permutation degree of the call). -/
theorem trans_ordinary [Fact (pOf f).Prime] (hv : f.1.ValidOver (decFp (pOf f)) 3)
    (hP0 : f.1.P = []) (ho : Ordinary f) {σ : Equiv.Perm (Fin f.1.m)}
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) :
    σ ∈ tr f f.1.m ↔ ∃ h : f.1.H, h.1 = σ ∧
      f.1.L ρ h *ᵥ decVec (decFp (pOf f)) f.1.D f.1.x = decVec (decFp (pOf f)) f.1.D f.1.y := by
  have hP : f.1.Psp (decFp (pOf f)) = ⊥ := by
    show spanVecs _ _ f.1.P = ⊥
    rw [hP0]; simp [spanVecs]
  have hP' : (instM f f.1.m).Psp (decFp (pOf f)) = ⊥ := hP
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  constructor
  · intro hσ
    obtain ⟨h, rfl, e⟩ := hσ ρ ch hρ hch
    rw [hP', Submodule.mem_bot, ch_eq_zero (I := instM f f.1.m) (p := pOf f) rfl hP' ho hch h, add_zero,
      sub_eq_zero] at e
    exact ⟨h, rfl, e⟩
  · rintro ⟨h, rfl, e⟩ ρ' ch' hρ' hch'
    obtain rfl := GroupIso.Deg2.Alg.rep_unique hρ hρ'
    refine ⟨h, rfl, ?_⟩
    rw [hP', Submodule.mem_bot, ch_eq_zero (I := instM f f.1.m) (p := pOf f) rfl hP' ho hch' h, add_zero]
    exact sub_eq_zero.2 e

/-! ### The zero test -/

/-- A listed vector is zero modulo `p`. -/
def vzB (p : ℕ) (v : FVec) : Bool := v.all fun e => e.headD 0 % p == 0

theorem vzB_iff {p D : ℕ} {v : FVec} (hl : v.length = D) :
    vzB p v = true ↔ decVec (decFp p) D v = 0 := by
  simp only [vzB, List.all_eq_true, beq_iff_eq]
  constructor
  · intro h
    funext i
    simp only [decVec, Pi.zero_apply]
    rw [GroupIso.ThreeTensor.TTI2.decFp_eq_zero_iff]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact h _ (List.getElem_mem _)
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have := congrFun h ⟨i, hl ▸ hi⟩
    simp only [decVec, Pi.zero_apply, List.getD_eq_getElem _ _ hi] at this
    exact (GroupIso.ThreeTensor.TTI2.decFp_eq_zero_iff _ _).1 this

/-- **The tensor reductions on zero tensors** (`tensor:tensor-reductions`): if both tensors are zero, the
answer `gH` (witness `1` and the generators of `H`); if exactly one is zero, emptiness; if both
are nonzero, `none` (continue at Step T0). -/
def zeroT (f : CallSt) : Option TransOut :=
  if vzB f.1.field.p f.1.x then
    (if vzB f.1.field.p f.1.y then some (some (idL f.1.m, f.1.gens)) else some none)
  else (if vzB f.1.field.p f.1.y then some none else none)

theorem wf_x (hf : TInv R f) : f.1.x.length = f.1.D :=
  (hf.ok.1.2.2.vecs_wf f.1.x (by simp)).1

theorem wf_y (hf : TInv R f) : f.1.y.length = f.1.D :=
  (hf.ok.1.2.2.vecs_wf f.1.y (by simp)).1

/-- **The zero test answers correctly** (`tensor:tensor-reductions`): on an ordinary comparison satisfying
the invariant, an answer of `zeroT` is the complete transporter. -/
theorem zeroT_spec (hf : TInv R f) (ho : Ordinary f) {ans : TransOut}
    (h : zeroT f = some ans) : PostT R f ans := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv : f.1.ValidOver (decFp (pOf f)) 3 := hf.ok.1.2.2
  have hm : f.1.m = R.m := hf.ok.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hx := vzB_iff (p := pOf f) (wf_x hf)
  have hy := vzB_iff (p := pOf f) (wf_y hf)
  have hL : ∀ h : f.1.H, f.1.L ρ h⁻¹ * f.1.L ρ h = 1 := fun h => by
    rw [← L_mul _ ρ rfl, inv_mul_cancel, L_one _ ρ rfl]
  have htr := fun {σ} => trans_ordinary (f := f) (σ := σ) hv hf.P_nil ho hρ
  have hgl := hf.gens_le
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hgl ⊢
  subst hm
  unfold zeroT at h
  by_cases bx : vzB f.1.field.p f.1.x = true <;> by_cases by' : vzB f.1.field.p f.1.y = true <;>
    simp only [bx, by', ↓reduceIte, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · -- both zero: the whole group
    have ex := hx.1 bx
    have ey := hy.1 by'
    have htrG : tr f f.1.m = grp f f.1.m := by
      refine Set.Subset.antisymm (tr_subsetT hf.ok) fun σ hσ => ?_
      exact htr.2 ⟨⟨σ, hσ⟩, rfl, by rw [ex, ey, mulVec_zero]⟩
    have hpg : PermsOK f.1.m f.1.gens := hv.perms
    refine ⟨⟨1, permRep_idL, one_mem _, htrG ▸ one_mem _, f.1.gens.map (decPerm f.1.m),
      forall₂_decPerm hpg, fun g hg => ?_, fun h => ?_⟩, fun w gs e => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact decPerm_mem_genGroup hl (hpg l hl)
    · rw [closure_eq_genGroup (forall₂_decPerm hpg), one_mul, htrG]
      exact ⟨fun h => ⟨h, h⟩, fun h => h.1⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨-, rfl⟩ := e
      exact hgl
  · -- `x = 0`, `y ≠ 0`
    refine ⟨fun σ _ hσ => ?_, fun w gs e => by simp at e⟩
    obtain ⟨h, -, e⟩ := htr.1 hσ
    rw [hx.1 bx, mulVec_zero] at e
    exact by' (hy.2 e.symm)
  · -- `x ≠ 0`, `y = 0`
    refine ⟨fun σ _ hσ => ?_, fun w gs e => by simp at e⟩
    obtain ⟨h, -, e⟩ := htr.1 hσ
    rw [hy.1 by'] at e
    have : decVec (decFp (pOf f)) f.1.D f.1.x = 0 := by
      rw [← one_mulVec (decVec _ _ f.1.x), ← hL h, ← mulVec_mulVec, e, mulVec_zero]
    exact bx (hx.2 this)

/-- **If the zero test passes, both tensors are nonzero** (`tensor:tensor-reductions`: "If both are nonzero,
start at Step T0"). -/
theorem zeroT_none (hf : TInv R f) (h : zeroT f = none) :
    decVec (decFp (pOf f)) f.1.D f.1.x ≠ 0 ∧ decVec (decFp (pOf f)) f.1.D f.1.y ≠ 0 := by
  have hx := vzB_iff (p := pOf f) (wf_x hf)
  have hy := vzB_iff (p := pOf f) (wf_y hf)
  unfold zeroT at h
  by_cases bx : vzB f.1.field.p f.1.x = true <;> by_cases by' : vzB f.1.field.p f.1.y = true <;>
    simp only [bx, by', ↓reduceIte, reduceCtorEq] at h
  exact ⟨fun e => bx (hx.2 e), fun e => by' (hy.2 e)⟩

end GroupIso.W11DeepT
