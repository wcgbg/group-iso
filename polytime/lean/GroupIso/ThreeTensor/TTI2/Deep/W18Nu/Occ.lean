import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.JH
import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.Kappa
import GroupIso.ThreeTensor.TTI2.Deep.W18Nu.Perf
import GroupIso.ThreeTensor.TTI2.Deep.W12Glue.G7

/-!
# The occurrences of an input of the tensor reductions and their types

For the measure `ν` of `tensor:tensor-details` (the six occurrences: the three arguments and their
formal duals, with the types of `tensor:g7-image-budget`): on an input `g` of the tensor reductions
(`W12Glue.TIn`, `tensor:tensor-reductions`):

* `occHom`: the action of `H` on the occurrence `a` (`W14Run.occMat`) as a homomorphism;
* `Dh_normal`: the preimage `D̂` of the selected classical product is normal in `H`
  (`thm:large-component`(3), `DSpec.normal`);
* `occ_irr`, `occ_nontriv`: every occurrence is irreducible and nontrivial under `D̂`
  (`W13Cover.arg_D`, and by orthogonality for the duals, `W17Nu.dual_irr`);
* `occ_opc`: the elements acting jointly in `O_p` act trivially on the occurrences
  (`W10Deep.opc_blocks`);
* `sameType_derived`: an isomorphism of two occurrences of the same type intertwines the actions of
  every element of the second derived subgroup of `H` (`kappa`; the proof of
  `tensor:g7-centralizer-progress`).

Not a numbered environment.
-/

namespace GroupIso.W18Nu

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.MatrixGroup (GLin Vec liftGroup opc)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.W14Run (occIdx occMat SameType)
open GroupIso.W12Cubic (Dh)

section Hom

variable (f : CallSt)
  (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f)))

/-- **The action of `H` on the occurrence `a`**, as a homomorphism to the linear maps. -/
noncomputable def occHom (a : Fin 6) :
    f.1.H →* Module.End (ZMod (pOf f)) (Fin (f.1.d (occIdx a)) → ZMod (pOf f)) where
  toFun h := Matrix.toLin' (occMat f ρ a h)
  map_one' := by
    by_cases ha : a.val < 3 <;> simp [occMat, ha] <;> rfl
  map_mul' g h := by
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
    by_cases ha : a.val < 3
    · simp [occMat, ha]
    · simp [occMat, ha, Matrix.transpose_mul]

theorem occHom_apply (a : Fin 6) (h : f.1.H) (v : Fin (f.1.d (occIdx a)) → ZMod (pOf f)) :
    occHom f ρ a h v = occMat f ρ a h *ᵥ v := Matrix.toLin'_apply _ _

end Hom

variable {R : TRoot} {f : CallSt}

/-- **The preimage of the selected classical product is normal in `H`** (`DSpec.normal`). -/
theorem Dh_normal (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C) [Fact f.1.field.p.Prime]
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
    (hρ : f.1.RepOK (decFp f.1.field.p) ρ) : (Dh C f ρ).Normal := by
  have hv := hf.ok.1.2.2
  have hspec := lcAlg_spec hC (jLC f.1) (jLC_valid hf)
  refine ⟨fun x hx h => ?_⟩
  show rhoJ ρ (h * x * h⁻¹) ∈ liftGroup (GJ f.1) (dG C f.1)
  rw [map_mul, map_mul, map_inv]
  exact hspec.item3.normal _ (rhoJ_mem hρ hv.reps_len hv.perms (dims3 hf) h) _ hx

section TIn

variable {C : ℕ} {g : CallSt} (hT : GroupIso.W12Glue.TIn R C g) (hC : lcC1 ≤ C)
  [Fact g.1.field.p.Prime]
  {ρ : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)}
  (hρ : g.1.RepOK (decFp g.1.field.p) ρ)
include hT hC hρ

/-- The arguments of an input of the tensor reductions are irreducible and nontrivial under `D̂`
(`W13Cover.arg_D`). -/
theorem arg_D_tIn {k : ℕ} (hk : k < 3) :
    (∀ W : Submodule (ZMod g.1.field.p) (Fin (g.1.d k) → ZMod g.1.field.p),
      (∀ h, h ∈ Dh C g ρ → ∀ v ∈ W, ρ k h *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
    ∃ h, h ∈ Dh C g ρ ∧ ∃ v, ρ k h *ᵥ v ≠ v := by
  have hmult : ∀ sg w, GroupIso.W6Deep.locK g.1 k = some (sg, w) → w.length < 2 := by
    intro sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hT.exit k hk
    exact hT.np k hk ⟨sg, w, hloc, hcls, hbig, by omega⟩
  exact GroupIso.W13Cover.arg_D hT.tinv hk (hT.irr k hk) (hT.prim k hk) hC hT.init
    (hT.exit k hk) hmult hρ

/-- **Every occurrence is irreducible under `D̂`** (for the duals by orthogonality). -/
theorem occ_irr (a : Fin 6) :
    ∀ N : Submodule (ZMod (pOf g)) (Fin (g.1.d (occIdx a)) → ZMod (pOf g)),
      (∀ d ∈ Dh C g ρ, ∀ v ∈ N, occHom g ρ a d v ∈ N) → N = ⊥ ∨ N = ⊤ := by
  intro N hN
  have hA := (arg_D_tIn hT hC hρ (GroupIso.W17Nu.occIdx_lt a)).1
  by_cases ha : a.val < 3
  · refine hA N fun h hh v hv => ?_
    have := hN h hh v hv
    rwa [occHom_apply, GroupIso.W14Run.occMat, ite_eq_left_of_eq_true _ _ (eq_true ha)] at this
  · refine GroupIso.W17Nu.dual_irr (fun j : Dh C g ρ => ρ (occIdx a) j.1)
      (fun j : Dh C g ρ => (ρ (occIdx a) j.1⁻¹)ᵀ)
      (fun j => ⟨⟨j.1⁻¹, (Dh C g ρ).inv_mem j.2⟩, by simp⟩)
      (fun W hW => hA W fun h hh v hv => hW ⟨h, hh⟩ v hv) N fun j v hv => ?_
    have := hN j.1 j.2 v hv
    rwa [occHom_apply, GroupIso.W14Run.occMat, ite_eq_right_of_eq_false _ _ (eq_false ha)] at this

/-- **An isomorphism of two occurrences of the same type intertwines the second derived subgroup
of `H`** (`kappa`). -/
theorem sameType_derived {a b : Fin 6} (hab : SameType C g a b) :
    ∃ e : (Fin (g.1.d (occIdx a)) → ZMod (pOf g)) ≃ₗ[ZMod (pOf g)]
        (Fin (g.1.d (occIdx b)) → ZMod (pOf g)),
      ∀ h : g.1.H, h ∈ ⁅⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆,
          ⁅(⊤ : Subgroup g.1.H), (⊤ : Subgroup g.1.H)⁆⁆ →
        ∀ v, e (occMat g ρ a h *ᵥ v) = occMat g ρ b h *ᵥ e v := by
  obtain ⟨e, he⟩ := hab inferInstance ρ hρ
  refine ⟨e, fun h hh v => ?_⟩
  have := kappa (occHom g ρ a) (occHom g ρ b) (Dh C g ρ) (Dh_normal hT.tinv hC hρ)
    (occ_irr hT hC hρ b) e (fun d hd v => by
      rw [occHom_apply, occHom_apply]; exact he d hd v) h hh v
  rwa [occHom_apply, occHom_apply] at this

omit hC in
/-- **The elements acting jointly in `O_p` act trivially on the occurrences**
(`W10Deep.opc_blocks`: `O_p(H)` acts trivially on the irreducible arguments). -/
theorem occ_opc {n : g.1.H} (hn : rhoJ ρ n ∈ opc (GJ g.1)) (a : Fin 6) :
    occMat g ρ a n = 1 := by
  have hv := hT.tinv.ok.1.2.2
  have hirr : ∀ k < 3, ∀ W : Submodule (ZMod g.1.field.p) (Fin (g.1.d k) → ZMod g.1.field.p),
      (∀ h : g.1.H, W.map (Matrix.toLin' (ρ k h)) ≤ W) → W = ⊥ ∨ W = ⊤ :=
    fun k hk => hT.irr k hk ρ hρ
  have hn' : rhoJ ρ n⁻¹ ∈ opc (GJ g.1) := by rw [map_inv]; exact (opc (GJ g.1)).inv_mem hn
  have h1 : ∀ {z : g.1.H}, rhoJ ρ z ∈ opc (GJ g.1) → ρ (occIdx a) z = 1 := fun hz =>
    opc_blocks hρ hv.reps_len hv.perms (dims3 hT.tinv) (GroupIso.W17Nu.occIdx_lt a)
      (hirr _ (GroupIso.W17Nu.occIdx_lt a)) hz
  by_cases ha : a.val < 3
  · rw [GroupIso.W14Run.occMat, ite_eq_left_of_eq_true _ _ (eq_true ha)]; exact h1 hn
  · rw [GroupIso.W14Run.occMat, ite_eq_right_of_eq_false _ _ (eq_false ha), h1 hn', Matrix.transpose_one]

end TIn

end GroupIso.W18Nu
