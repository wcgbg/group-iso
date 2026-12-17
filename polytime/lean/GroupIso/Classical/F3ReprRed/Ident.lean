import GroupIso.Classical.F3ReprRed.FullFp
import GroupIso.Classical.F3ReprRed.FormsK
import GroupIso.Classical.F3ReprRed.SqFull
import GroupIso.Deg2.W10Shifts.ShBasic
import GroupIso.Classical.F3ReprRed.Dual
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The transported full classical groups lie in `FullFp`

For every classical witness `(Fs, Φ, ψ)` of an instance of `family:representation-reduction`, the
containing full classical group of the factor `i` (`GL`, `Sp`, `U`, and for an orthogonal factor
even the polar symplectic group `Sp(b_Q) ⊇ O(Q)`, `ClForm.fullPolar`), transported to the input
coordinates by `ψ_i`, lies in `FullFp I i` (`fullPolar_le_fullFp`). So the actions of
`F3ReprRed.FullActOK` include the actions of the containing full classical groups
(`family:representation-reduction`, `family:binary-target-models`).

Proof: the commutant of `D_i` is `K_i` (`comm_scalar`), which `h` commutes with; a `D_i`-invariant
`F_p`-bilinear form is `(v, w) ↦ Tr(v · f(w))` for an additive `f` (`exists_trace_pair`), whose
invariance under the derived group extends to the full group (`dual_zero_sl`, `dual_full_form`).
-/

namespace GroupIso.F3ReprRed

open GroupIso.Classical Matrix

noncomputable section

/-- The trace `K → F_p`. -/
def trK (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Fintype K] [CharP K p] : K →+ ZMod p :=
  letI := ZMod.algebra K p
  (Algebra.trace (ZMod p) K).toAddMonoidHom

section Trace

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}

/-- The trace pairing on `K^n` is nondegenerate. -/
theorem trace_pair_inj (x : Fin n → K) (hx : ∀ v : Fin n → K, trK p K (v ⬝ᵥ x) = 0) : x = 0 := by
  let := ZMod.algebra K p
  have : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  have hnd := traceForm_nondegenerate (ZMod p) K
  funext j
  refine hnd.1 (x j) fun c => ?_
  have := hx (Pi.single j c)
  rw [single_dotProduct] at this
  simpa [trK, Algebra.traceForm_apply, mul_comm] using this

/-- **Every `F_p`-bilinear pairing on `K^n` is a trace pairing**: `β v w = Tr(v · f w)`. -/
theorem exists_trace_pair (β : (Fin n → K) → (Fin n → K) → ZMod p)
    (hβl : ∀ v v' w, β (v + v') w = β v w + β v' w)
    (hβr : ∀ v w w', β v (w + w') = β v w + β v w') :
    ∃ f : (Fin n → K) →+ (Fin n → K), ∀ v w, β v w = trK p K (v ⬝ᵥ f w) := by
  let := ZMod.algebra K p
  have : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  let Θ : (Fin n → K) →ₗ[ZMod p] Module.Dual (ZMod p) (Fin n → K) :=
    LinearMap.mk₂ (ZMod p) (fun x v => trK p K (v ⬝ᵥ x))
      (fun x y v => by rw [dotProduct_add, map_add])
      (fun c x v => by
        rw [dotProduct_smul]; exact (Algebra.trace (ZMod p) K).map_smul c _)
      (fun x v v' => by rw [add_dotProduct, map_add])
      (fun c x v => by
        rw [smul_dotProduct]; exact (Algebra.trace (ZMod p) K).map_smul c _)
  have hΘinj : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    exact trace_pair_inj x fun v => LinearMap.congr_fun hx v
  have hdim : Module.finrank (ZMod p) (Fin n → K) =
      Module.finrank (ZMod p) (Module.Dual (ZMod p) (Fin n → K)) := by
    rw [Subspace.dual_finrank_eq]
  have hΘ : Function.Bijective Θ :=
    ⟨hΘinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1 hΘinj⟩
  let e := LinearEquiv.ofBijective Θ hΘ
  let φ : (Fin n → K) → Module.Dual (ZMod p) (Fin n → K) := fun w =>
    ({ toFun := fun v => β v w, map_zero' := by
        have := hβl 0 0 w; simp only [add_zero] at this
        have h := congrArg (· - β 0 w) this
        simp only [sub_self, add_sub_cancel_right] at h
        exact h.symm
       map_add' := fun v v' => hβl v v' w } : (Fin n → K) →+ ZMod p).toZModLinearMap p
  have hφ : ∀ w w', φ (w + w') = φ w + φ w' := fun w w' => LinearMap.ext fun v => hβr v w w'
  refine ⟨{ toFun := fun w => e.symm (φ w)
            map_zero' := by
              have := hφ 0 0
              rw [add_zero] at this
              have h0 : φ 0 = 0 := by
                have := congrArg (fun z => z - φ 0) this; simpa using this.symm
              rw [h0, map_zero]
            map_add' := fun w w' => by rw [hφ, map_add] }, fun v w => ?_⟩
  change β v w = trK p K (v ⬝ᵥ e.symm (φ w))
  have := LinearMap.congr_fun (e.apply_symm_apply (φ w)) v
  exact this.symm

end Trace

/-- `(x u) · B (x u') = u · (xᵀ B x) u'`. -/
theorem dot_conj {R : Type*} [CommRing R] {m : ℕ} (x B : Matrix (Fin m) (Fin m) R)
    (u u' : Fin m → R) : (x *ᵥ u) ⬝ᵥ (B *ᵥ (x *ᵥ u')) = u ⬝ᵥ ((xᵀ * B * x) *ᵥ u') := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec u xᵀ, vecMul_transpose]

variable (I : ReprRedInst) [Fact I.p.Prime]

omit [Fact I.p.Prime] in
/-- **Invariant pairings of the derived group are invariant under the full (polar) group**, for a
valid stable classical form. -/
theorem pair_full {K : Type} [Field K] [Fintype K] [CharP K I.p] {n : ℕ} (F : ClForm K n)
    (hV : F.Valid) (hS : F.Stable) (f : (Fin n → K) →+ (Fin n → K))
    (hf : ∀ g ∈ F.derived, ∀ w, (g : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ f ((g : Matrix _ _ K) *ᵥ w) = f w)
    {h : GL (Fin n) K} (hh : h ∈ F.fullPolar) (w : Fin n → K) :
    (h : Matrix (Fin n) (Fin n) K)ᵀ *ᵥ f ((h : Matrix _ _ K) *ᵥ w) = f w := by
  have hcomm : ∀ f' : (Fin n → K) →+ (Fin n → K),
      (∀ g ∈ F.derived, ∀ v, f' ((g : Matrix (Fin n) (Fin n) K) *ᵥ v) = (g : Matrix _ _ K) *ᵥ f' v) →
        ∃ κ : K, ∀ v, f' v = κ • v := fun f' hf' =>
    GroupIso.W10Shifts.comm_scalar F hV hS f' fun g v => hf' g g.2 v
  cases F with
  | linear =>
    have : f = 0 := dual_zero_sl (by have := hS.1; omega) f fun g hg w => hf g (by
      show g ∈ (Matrix.GeneralLinearGroup.det).ker
      rw [MonoidHom.mem_ker]; exact Units.ext hg) w
    simp [this]
  | symplectic J => exact hf h hh w
  | unitary σ H =>
    obtain ⟨-, hσσ, -, hHu⟩ := hV
    exact dual_full_form (suG σ H) (uG σ H) inf_le_left (σ : K →+* K) hσσ H hHu
      (fun g hg => hg) hcomm f hf hh w
  | orthogonal Q =>
    exact dual_full_form (omegaG Q) (spG (polarMat Q))
      ((ClForm.orthogonal Q).derived_le_fullPolar) (RingHom.id K) (fun _ => rfl) (polarMat Q)
      (isUnit_iff_ne_zero.2 (polarMat_det_ne_zero Q hV)) (fun g hg => hg) hcomm f hf hh w

/-- **The transported full (polar) classical groups lie in `FullFp`** (`family:representation-reduction`, `family:binary-target-models`): for a classical witness `(Fs, Φ, ψ)` and an element `h` of the
containing full classical group of the factor `i` (or of the polar symplectic group of an
orthogonal factor), the `F_p`-matrix `g` with `g ψ_i(v) = ψ_i(h v)` lies in `FullFp I i`. -/
theorem fullPolar_le_fullFp {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hS : ClProd.Stable Fs) (hsurj : Function.Surjective Φ)
    (ψ : ∀ i : Fin I.t, (Fin (Fs i).n → (Fs i).K) ≃+ (Fin (I.d i) → ZMod I.p))
    (hψ : ∀ g i v, ((((Φ g : I.Amb) i : GL _ _) : Matrix _ _ (ZMod I.p))).mulVec (ψ i v) =
        ψ i (((ClProd.nat Fs i g : GL _ _) : Matrix _ _ (Fs i).K).mulVec v))
    (i : Fin I.t) {h : GL (Fin (Fs i).n) (Fs i).K} (hh : h ∈ (Fs i).form.fullPolar)
    {g : GL (Fin (I.d i)) (ZMod I.p)} (hg : ∀ v, g.1 *ᵥ ψ i v = ψ i (h.1 *ᵥ v)) :
    g ∈ FullFp I i := by
  -- elements of `facGrp` act through `ψ` by elements of the derived group, and conversely
  have hfac : ∀ x ∈ facGrp I i, ∃ y ∈ (Fs i).form.derived,
      ∀ v, x.1 *ᵥ ψ i v = ψ i ((y : Matrix _ _ (Fs i).K) *ᵥ v) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨z, rfl⟩ := hsurj z
    exact ⟨ClProd.nat Fs i z, (z i).2, fun v => by
      rw [natGL_Phi I ψ hψ i z (ψ i v), AddEquiv.symm_apply_apply]⟩
  have hder : ∀ y ∈ (Fs i).form.derived, ∃ x ∈ facGrp I i,
      ∀ v, x.1 *ᵥ ψ i v = ψ i ((y : Matrix _ _ (Fs i).K) *ᵥ v) := by
    intro y hy
    refine ⟨I.natGL i (Φ (Pi.mulSingle i ⟨y, hy⟩)), ⟨_, rfl⟩, fun v => ?_⟩
    have := hψ (Pi.mulSingle i ⟨y, hy⟩) i v
    simp only [ClProd.nat, MonoidHom.coe_comp, Function.comp_apply, Pi.evalMonoidHom_apply,
      Pi.mulSingle_eq_same, Subgroup.coe_subtype] at this
    rw [← this]
    simp [ReprRedInst.natGL, i.2]
  have hgψ : ∀ w, g.1 *ᵥ w = ψ i (h.1 *ᵥ (ψ i).symm w) := fun w => by
    rw [← hg, AddEquiv.apply_symm_apply]
  refine ⟨fun C hC => ?_, fun B hB => ?_⟩
  · -- the commutant is `K_i`, and `h` is `K_i`-linear
    let c : (Fin (Fs i).n → (Fs i).K) →+ (Fin (Fs i).n → (Fs i).K) :=
      ((ψ i).symm.toAddMonoidHom.comp (Matrix.mulVecLin C).toAddMonoidHom).comp
        (ψ i).toAddMonoidHom
    obtain ⟨κ, hκ⟩ := GroupIso.W10Shifts.comm_scalar (Fs i).form (hS i).1 (hS i).2 c
      fun y v => by
        obtain ⟨x, hx, hxv⟩ := hder y y.2
        change (ψ i).symm (C *ᵥ ψ i _) = _ *ᵥ (ψ i).symm (C *ᵥ ψ i v)
        rw [← hxv v, Matrix.mulVec_mulVec, ← hC x hx, ← Matrix.mulVec_mulVec]
        have := hxv ((ψ i).symm (C *ᵥ ψ i v))
        rw [AddEquiv.apply_symm_apply] at this
        rw [this, AddEquiv.symm_apply_apply]
    have hCψ : ∀ v, C *ᵥ ψ i v = ψ i (κ • v) := fun v => by
      rw [← hκ v]; simp [c]
    refine mat_ext_mulVec fun w => ?_
    obtain ⟨v, rfl⟩ := (ψ i).surjective w
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hCψ, hg, hg, hCψ, Matrix.mulVec_smul]
  · -- invariant bilinear forms
    obtain ⟨f, hf⟩ := exists_trace_pair (p := I.p) (K := (Fs i).K)
      (fun v w => ψ i v ⬝ᵥ (B *ᵥ ψ i w))
      (fun v v' w => by rw [map_add, add_dotProduct])
      (fun v w w' => by rw [map_add, Matrix.mulVec_add, dotProduct_add])
    -- invariance under the derived group
    have hfD : ∀ y ∈ (Fs i).form.derived, ∀ w,
        (y : Matrix _ _ (Fs i).K)ᵀ *ᵥ f ((y : Matrix _ _ (Fs i).K) *ᵥ w) = f w := by
      intro y hy w
      obtain ⟨x, hx, hxv⟩ := hder y hy
      have hinv := hB x hx
      have e : ∀ v, trK I.p (Fs i).K (v ⬝ᵥ ((y : Matrix _ _ (Fs i).K)ᵀ *ᵥ
          f ((y : Matrix _ _ (Fs i).K) *ᵥ w) - f w)) = 0 := by
        intro v
        rw [dotProduct_sub, map_sub, sub_eq_zero, dotProduct_mulVec, vecMul_transpose, ← hf, ← hf,
          ← hxv, ← hxv, dot_conj, hinv]
      exact sub_eq_zero.1 (trace_pair_inj _ e)
    have hfG := pair_full I (Fs i).form (hS i).1 (hS i).2 f hfD hh
    refine mat_ext_mulVec fun w => ?_
    obtain ⟨w', rfl⟩ := (ψ i).surjective w
    funext j
    obtain ⟨v, hv⟩ := (ψ i).surjective (Pi.single j 1)
    have key : ψ i v ⬝ᵥ ((g.1ᵀ * B * g.1) *ᵥ ψ i w') = ψ i v ⬝ᵥ (B *ᵥ ψ i w') := by
      rw [← dot_conj, hg, hg, hf, hf, ← hfG w', dotProduct_mulVec, vecMul_transpose]
    rw [hv, single_dotProduct, single_dotProduct, one_mul, one_mul] at key
    exact key

end

end GroupIso.F3ReprRed
