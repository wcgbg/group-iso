import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Dec
import GroupIso.ThreeTensor.TTI2.Deep.W18Unbal.Inst
import GroupIso.ThreeTensor.TTI2.Deep.W17Unbal.Cov
import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Facts

/-!
# The high-rank marked family: the listed basis of the invariant pairings

On a call `f` of the tensor recursion satisfying the invariant, with irreducible arguments, the
listed basis `η_1, …, η_n` of `B_i` (`W16Jz.bB`, decoded by `W17Unbal.etaF`) gives a basis
`N_m = vmat η_m` of the invariant pairings `W16Jz.pairSp` of the selected product `D̂`
(`W16Jz.span_bB`, `tensor:pairing-map-its-parameters`):

* `nB_mem`, `nB_li`, `nB_span`: the `N_m` are invariant pairings, linearly independent, and span;
* `pair_inv`: the invariant pairings are preserved by `H` (`W16Jz.BInv`, `tensor:pairing-map-its-parameters`);
* `qmat_eq`: `Q(v, -) = (vᵀ N_m)_m` (`W17Unbal.qmat`);
* `decVec_pairV_A`, `partM_pairV`: the summands of the listed vector `(v, D_{v,w}(T))`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18Unbal

open Matrix Module
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W9Deep (othJ othL lcC1)
open GroupIso.W12Cubic (Dh vmat vmat_kron)
open GroupIso.W16Jz (bB pairSp BInv nB span_bB)
open GroupIso.W17Unbal (etaF qmat qrow)

section Basis

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {C : ℕ} (hC : lcC1 ≤ C)
  [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod f.1.field.p)}
  (hρ : f.1.RepOK (decFp f.1.field.p) ρ) (hirr : ∀ k < 3, IrredArg f k) (i : ℕ)
include hf hC hρ hirr

omit hf hC hρ hirr in
theorem etaF_mem (m : Fin (bB C f.1 i).length) :
    etaF (p := f.1.field.p) f.1 i (bB C f.1 i) m ∈
      spanVecs (decFp f.1.field.p) (nB f.1 i) (bB C f.1 i) := by
  rw [GroupIso.W17Unbal.etaF_eq]
  exact Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩

/-- The `N_m` are invariant pairings. -/
theorem nB_mem (m : Fin (bB C f.1 i).length) :
    vmat (etaF (p := f.1.field.p) f.1 i (bB C f.1 i) m) ∈
      pairSp (Dh C f ρ) (ρ (othJ i)) (ρ (othL i)) :=
  (span_bB hf hC hρ hirr i _).1 (etaF_mem i m)

omit hf hC hρ hirr in
/-- The `N_m` are linearly independent. -/
theorem nB_li : LinearIndependent (ZMod f.1.field.p)
    (fun m : Fin (bB C f.1 i).length => vmat (etaF (p := f.1.field.p) f.1 i (bB C f.1 i) m)) := by
  have hli := FpLA.kernel_linearIndependent (p := f.1.field.p)
    (GroupIso.W9Deep.bRows C f.1 (othJ i) (othL i)).length
    (f.1.d (othJ i) * f.1.d (othL i)) (GroupIso.W9Deep.bRows C f.1 (othJ i) (othL i))
  have e : (fun m : Fin (bB C f.1 i).length => etaF (p := f.1.field.p) f.1 i (bB C f.1 i) m) =
      fun m : Fin (bB C f.1 i).length =>
        decVec (decFp f.1.field.p) (f.1.d (othJ i) * f.1.d (othL i)) (bB C f.1 i)[(m : ℕ)] := by
    funext m; exact GroupIso.W17Unbal.etaF_eq _ _ _ _
  have hli' : LinearIndependent (ZMod f.1.field.p)
      (fun m : Fin (bB C f.1 i).length => etaF (p := f.1.field.p) f.1 i (bB C f.1 i) m) := by
    rw [e]; exact hli
  exact hli'.map' (vmat.toLinearMap) vmat.ker

/-- The `N_m` span the invariant pairings. -/
theorem nB_span (M : Matrix (Fin (f.1.d (othJ i))) (Fin (f.1.d (othL i))) (ZMod f.1.field.p))
    (hM : M ∈ pairSp (Dh C f ρ) (ρ (othJ i)) (ρ (othL i))) :
    ∃ c : Fin (bB C f.1 i).length → ZMod f.1.field.p,
      M = ∑ m, c m • vmat (etaF (p := f.1.field.p) f.1 i (bB C f.1 i) m) := by
  have h1 : vmat.symm M ∈ spanVecs (decFp f.1.field.p) (nB f.1 i) (bB C f.1 i) :=
    (span_bB hf hC hρ hirr i _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hM)
  have hset : {w | ∃ v ∈ bB C f.1 i, decVec (decFp f.1.field.p) (nB f.1 i) v = w} =
      Set.range fun m : Fin (bB C f.1 i).length => etaF (p := f.1.field.p) f.1 i (bB C f.1 i) m := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
      exact ⟨⟨k, hk⟩, (GroupIso.W17Unbal.etaF_eq _ _ _ _)⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, List.getElem_mem k.2, (GroupIso.W17Unbal.etaF_eq _ _ _ _).symm⟩
  rw [spanVecs, hset] at h1
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
  refine ⟨c, ?_⟩
  rw [← LinearEquiv.apply_symm_apply vmat M, ← hc, map_sum]
  simp only [map_smul]

omit hf hC hρ hirr in
/-- **The invariant pairings are preserved by `H`** (`tensor:pairing-map-its-parameters`). -/
theorem pair_inv (hB : BInv ρ C) (h : f.1.H)
    (hspan : ∀ (η : Fin (nB f.1 i) → ZMod f.1.field.p), η ∈ spanVecs (decFp f.1.field.p) (nB f.1 i)
      (bB C f.1 i) ↔ vmat η ∈ pairSp (Dh C f ρ) (ρ (othJ i)) (ρ (othL i)))
    (M : Matrix (Fin (f.1.d (othJ i))) (Fin (f.1.d (othL i))) (ZMod f.1.field.p))
    (hM : M ∈ pairSp (Dh C f ρ) (ρ (othJ i)) (ρ (othL i))) :
    ρ (othJ i) h * M * (ρ (othL i) h)ᵀ ∈ pairSp (Dh C f ρ) (ρ (othJ i)) (ρ (othL i)) := by
  have h1 : vmat.symm M ∈ spanVecs (decFp f.1.field.p) (nB f.1 i) (bB C f.1 i) :=
    (hspan _).2 (by rw [LinearEquiv.apply_symm_apply]; exact hM)
  have h2 := (hspan _).1 (hB i h _ h1)
  rwa [GroupIso.W16Jz.kzB_apply, vmat_kron, LinearEquiv.apply_symm_apply] at h2

end Basis

/-- `Q(v, -)` in terms of the pairing matrices. -/
theorem qmat_eq {K : Type} [Field K] {d : ℕ → ℕ} {i nB : ℕ}
    (η : Fin nB → Fin (d (othJ i) * d (othL i)) → K) (v : Fin (d (othJ i)) → K) :
    qmat η v = Matrix.of fun m c => (v ᵥ* vmat (η m)) c := by
  ext m c
  simp only [qmat, qrow, Matrix.of_apply, vecMul, dotProduct, GroupIso.W12Cubic.vmat_apply]

/-! ### The summands of the listed vectors -/

variable {p : ℕ} [Fact p.Prime]

theorem partA_pairV {C k : ℕ} {I : QTMTInst} (hp : I.field.p = p) (v w T : FVec) :
    partA (p := p) k I (pairV C k I v w T) = decVec (decFp p) (I.d (othJ k)) v := by
  funext a
  subst hp
  exact GroupIso.W11DeepT.vec2_inl (dU I.d k) v _ a

theorem partM_pairV {C k : ℕ} {I : QTMTInst} (hp : I.field.p = p) (v w T : FVec) :
    partM (p := p) k I (pairV C k I v w T) =
      decMat (decFp p) (I.d k) (I.d (othL k)) (GroupIso.W17Unbal.conM I k v T) *
        decMat (decFp p) (I.d (othL k)) (I.d (othL k)) (projL I.field.p (I.d (othL k))
          (bB C I k).length (GroupIso.W17Unbal.qM I k (bB C I k) v)
            (xVs I.field.p (I.d (othJ k)) (I.d (othL k)) (bB C I k) w)) := by
  ext b c
  subst hp
  simp only [partM, Matrix.of_apply]
  exact (GroupIso.W11DeepT.vec2_inr (p := I.field.p) (dU I.d k) v (obsK C k I v w T) b c).trans
    (decFp_oVec (I.d k) (I.d (othL k)) _ _ b c)

end GroupIso.W18Unbal
