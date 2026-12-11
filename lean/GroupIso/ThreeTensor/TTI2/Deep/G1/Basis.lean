import GroupIso.ThreeTensor.TTI2.Deep.G1.ChildOK
import GroupIso.MatrixGroup.Alg.OrbitSpec

/-!
# Step G1: an invariant subspace of an argument and an adapted basis

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`), with `thm:group-1`(1) (`thm:group-1`: the first term of an invariant composition flag of the joint image).

* `subK I k`: a basis of an invariant subspace `L ≠ 0` of the argument `V_k` of least dimension
  among the cyclic submodules (`MatrixGroup.Alg.nextSub` from `0`); it is proper exactly when
  `V_k` is reducible (`irredArg_iff`).
* `colsK`, `bK`, `biK`: the basis of `V_k` extending it by unit vectors (`MatrixGroup.Alg.selB`),
  its matrix and the inverse; `bK_mul_biK`; `triK`: in this basis the matrices of the argument
  `k` are block upper triangular for the split point `l = dim L`.
-/

namespace GroupIso.W4Deep

open Matrix Module GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.GroupIsoSec.ModAlg (velt colsMatR invL invL_dec units spanVecs_units)
open GroupIso.MatrixGroup.Alg (nextSub nextSub_spec extSub extSub_le IsBasisL isBasisL_nil
  isBasisL_clean vecSpan_nil selB selB_spec decMat_colsMatR mem_vecSpan_of_mem)
open GroupIso.MatrixGroup (vecSpan)
open GroupIso.ThreeTensor.TTI (rootShape)

/-! ### Definitions -/

/-- The generator matrices of the argument `k`. -/
def gensK (I : QTMTInst) (k : ℕ) : List FMat := I.reps.map fun r => r.getD k []

/-- A basis of an invariant subspace `L ≠ 0` of `V_k` of least dimension among the cyclic
submodules (`thm:group-1`(1), `thm:group-1`). -/
def subK (I : QTMTInst) (k : ℕ) : List FVec :=
  nextSub I.field.p (I.d k) I.budget (gensK I k) []

/-- The argument `k` is split: `L` is proper. -/
def splitB (I : QTMTInst) (k : ℕ) : Bool := decide ((subK I k).length < I.d k)

/-- The first reducible argument. -/
def findK (I : QTMTInst) : Option ℕ :=
  if splitB I 0 then some 0 else if splitB I 1 then some 1 else if splitB I 2 then some 2 else none

/-- The basis of `V_k` adapted to `L`: the basis of `L`, then unit vectors. -/
def colsK (I : QTMTInst) (k : ℕ) : List FVec :=
  subK I k ++ selB I.field.p (I.d k) (subK I k) (units (I.d k))

/-- The matrix of the adapted basis (its columns). -/
def bK (I : QTMTInst) (k : ℕ) : FMat := colsMatR (I.d k) (colsK I k)

/-- The inverse of the matrix of the adapted basis. -/
def biK (I : QTMTInst) (k : ℕ) : FMat := invL I.field.p (I.d k) (bK I k)

theorem findK_spec (I : QTMTInst) :
    (findK I = none ↔ ∀ k < 3, splitB I k = false) ∧
      ∀ k, findK I = some k → k < 3 ∧ splitB I k = true := by
  unfold findK
  refine ⟨?_, fun k hk => ?_⟩
  · constructor
    · intro h i hi
      interval_cases i <;> (split_ifs at h; simp_all)
    · intro h
      simp [h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num)]
  · split_ifs at hk with h0 h1 h2
    · cases hk; exact ⟨by norm_num, h0⟩
    · cases hk; exact ⟨by norm_num, h1⟩
    · cases hk; exact ⟨by norm_num, h2⟩

/-! ### The invariant subspace -/

section Sub

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "Mt[" n "] " A => decMat (decFp p) n n A

/-- Invariance under the generator matrices is invariance under the group. -/
theorem inv_of_gens {I : QTMTInst} {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) (hlen : I.reps.length = I.gens.length) (hperms : PermsOK I.m I.gens)
    {k : ℕ} (hk : k < I.dims.length) (W : Submodule (ZMod p) (Fin (I.d k) → ZMod p)) :
    (∀ h : I.H, W.map (Matrix.toLin' (ρ k h)) ≤ W) ↔
      GroupIso.GroupIsoSec.ModAlg.GInv (p := p) (I.d k) (gensK I k) W := by
  constructor
  · intro h M hM w hw
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hM
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hr
    have hj' : j < I.gens.length := by omega
    obtain ⟨σ, hσ⟩ := hperms _ (List.getElem_mem hj')
    have e := repOK_apply hρ hlen hk hj' hσ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj') hσ⟩ rfl
    rw [List.getD_eq_getElem _ _ hj] at e
    have := h ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj') hσ⟩ ⟨w, hw, rfl⟩
    rwa [Matrix.toLin'_apply, e] at this
  · intro hG h
    obtain ⟨σ, hσ⟩ := h
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨l, hl, hxl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
      rintro _ ⟨w, hw, rfl⟩
      rw [Matrix.toLin'_apply, repOK_apply hρ hlen hk hj hxl _ rfl]
      refine hG _ (List.mem_map.2 ⟨I.reps.getD j [], ?_, rfl⟩) w hw
      rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    | one =>
      rintro _ ⟨w, hw, rfl⟩
      have : ρ k (⟨1, I.H.one_mem⟩ : I.H) = 1 := map_one (ρ k)
      rw [Matrix.toLin'_apply, this, Matrix.one_mulVec]; exact hw
    | mul x y hx hy ihx ihy =>
      rintro _ ⟨w, hw, rfl⟩
      have : ρ k (⟨x * y, I.H.mul_mem hx hy⟩ : I.H) = ρ k ⟨x, hx⟩ * ρ k ⟨y, hy⟩ :=
        map_mul (ρ k) ⟨x, hx⟩ ⟨y, hy⟩
      rw [Matrix.toLin'_apply, this, ← Matrix.mulVec_mulVec]
      exact ihx ⟨_, ihy ⟨w, hw, rfl⟩, rfl⟩
    | inv x hx ih =>
      have hinj : Function.Injective (Matrix.toLin' (ρ k ⟨x, hx⟩)) := by
        intro u v huv
        have e : ρ k ⟨x⁻¹, I.H.inv_mem hx⟩ * ρ k ⟨x, hx⟩ = 1 := by
          rw [← map_mul, ← map_one (ρ k)]; congr 1; ext1; simp
        have := congrArg (Matrix.toLin' (ρ k ⟨x⁻¹, I.H.inv_mem hx⟩)) huv
        simpa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, e] using this
      have heq : W.map (Matrix.toLin' (ρ k ⟨x, hx⟩)) = W :=
        Submodule.eq_of_le_of_finrank_eq ih
          (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj W)).symm
      intro z hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [← heq] at hw
      obtain ⟨u, hu, rfl⟩ := hw
      have e : ρ k ⟨x⁻¹, I.H.inv_mem hx⟩ * ρ k ⟨x, hx⟩ = 1 := by
        rw [← map_mul, ← map_one (ρ k)]; congr 1; ext1; simp
      simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
      exact hu

theorem subK_spec {I : QTMTInst} (hp : I.field.p = p) {k : ℕ} (hd : 0 < I.d k)
    (hb : p ^ I.d k ≤ I.budget) :
    IsBasisL (p := p) (I.d k) (subK I k) ∧
      GroupIso.GroupIsoSec.ModAlg.GInv (p := p) (I.d k) (gensK I k) (vecSpan p (I.d k) (subK I k)) ∧
      ⊥ < vecSpan p (I.d k) (subK I k) ∧
      ∀ x : Fin (I.d k) → ZMod p, x ≠ 0 → ∃ v : FVec, (V[I.d k] v) = x ∧
        (subK I k).length ≤ (extSub p (I.d k) (gensK I k) [] v).length := by
  have h := nextSub_spec (p := p) (gensK I k) hb isBasisL_nil
    (by rw [vecSpan_nil]; exact GroupIso.MatrixGroup.Alg.ginv_bot _) (by simpa using hd)
  unfold subK
  rw [hp]
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, by rwa [vecSpan_nil] at h3, fun x hx => h4 x ?_⟩
  rw [vecSpan_nil, Submodule.mem_bot]; exact hx

/-- **The argument `k` is irreducible exactly when `L` is not proper.** -/
theorem irred_iff {I : QTMTInst} (hp : I.field.p = p) {k : ℕ} (hd : 0 < I.d k)
    (hb : p ^ I.d k ≤ I.budget) {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) (hlen : I.reps.length = I.gens.length)
    (hperms : PermsOK I.m I.gens) (hk : k < I.dims.length) :
    (∀ ρ', I.RepOK (decFp p) ρ' → ∀ W : Submodule (ZMod p) (Fin (I.d k) → ZMod p),
      (∀ h : I.H, W.map (Matrix.toLin' (ρ' k h)) ≤ W) → W = ⊥ ∨ W = ⊤) ↔
      ¬ (subK I k).length < I.d k := by
  obtain ⟨hB, hG, hlt, hmin⟩ := subK_spec hp hd hb
  constructor
  · intro h hl
    rcases h ρ hρ _ ((inv_of_gens hρ hlen hperms hk _).2 hG) with h0 | h0
    · exact absurd h0 (ne_of_gt hlt)
    · have := hB.finrank_eq
      rw [h0, finrank_top] at this
      simp at this; omega
  · intro hl ρ' hρ' W hW
    have hGW := (inv_of_gens hρ' hlen hperms hk W).1 hW
    by_cases hW0 : W = ⊥
    · exact Or.inl hW0
    · right
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
      obtain ⟨v, rfl, hv⟩ := hmin x hx0
      have hle := extSub_le (gensK I k) hGW (by rw [vecSpan_nil]; exact bot_le) hx
      have hE : IsBasisL (p := p) (I.d k) (extSub p (I.d k) (gensK I k) [] v) := isBasisL_clean _
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      calc finrank (ZMod p) (Fin (I.d k) → ZMod p) = I.d k := by simp
        _ ≤ (extSub p (I.d k) (gensK I k) [] v).length := by omega
        _ = finrank (ZMod p) (vecSpan p (I.d k) (extSub p (I.d k) (gensK I k) [] v)) :=
          hE.finrank_eq.symm
        _ ≤ finrank (ZMod p) W := Submodule.finrank_mono hle

end Sub

/-! ### The adapted basis -/

section Basis

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "Mt[" n "] " A => decMat (decFp p) n n A

/-- **Concatenation of independent lists** (as `Deg2.R1.linIndep_append_mod`). -/
theorem linIndep_append_mod' {d : ℕ} (L S : List FVec)
    (hL : LinearIndependent (ZMod p) fun i : Fin L.length => V[d] L[i])
    (hS : LinearIndependent (ZMod p) fun i : Fin S.length => (vecSpan p d L).mkQ (V[d] S[i])) :
    LinearIndependent (ZMod p) fun i : Fin (L ++ S).length => V[d] (L ++ S)[i] := by
  set M' := vecSpan p d L
  let f : Fin L.length → M' := fun i => ⟨V[d] L[i], mem_vecSpan_of_mem (List.getElem_mem _)⟩
  have hf : LinearIndependent (ZMod p) f := LinearIndependent.of_comp M'.subtype hL
  have h := hf.sumElim_of_quotient (fun i : Fin S.length => V[d] S[i]) hS
  let e : Fin (L ++ S).length ≃ Fin L.length ⊕ Fin S.length :=
    (finCongr (List.length_append)).trans finSumFinEquiv.symm
  have he : (fun i : Fin (L ++ S).length => V[d] (L ++ S)[i]) =
      (Sum.elim (fun i => (f i : Fin d → ZMod p)) fun i : Fin S.length => V[d] S[i]) ∘ e := by
    funext i
    obtain ⟨i, hi⟩ := i
    have hi' : i < L.length + S.length := by simpa using hi
    simp only [Function.comp_apply, e, Equiv.trans_apply, finCongr_apply]
    by_cases h1 : i < L.length
    · have : (Fin.cast List.length_append ⟨i, hi⟩ : Fin (L.length + S.length)) =
          Fin.castAdd S.length ⟨i, h1⟩ := rfl
      rw [this, finSumFinEquiv_symm_apply_castAdd]
      simp only [Sum.elim_inl, f, Fin.getElem_fin]
      rw [List.getElem_append_left h1]
    · have : (Fin.cast List.length_append ⟨i, hi⟩ : Fin (L.length + S.length)) =
          Fin.natAdd L.length ⟨i - L.length, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [this, finSumFinEquiv_symm_apply_natAdd]
      simp only [Sum.elim_inr, Fin.getElem_fin]
      rw [List.getElem_append_right (by omega)]
  rw [he]
  exact h.comp e e.injective

variable {I : QTMTInst} {k : ℕ}

theorem cols_aux {d : ℕ} (L S cols : List FVec) (hc : cols = L ++ S)
    (hL : IsBasisL (p := p) d L)
    (hS : LinearIndependent (ZMod p) fun i : Fin S.length => (vecSpan p d L).mkQ (V[d] S[i]))
    (hsp : ∀ x ∈ units d, (V[d] x) ∈ vecSpan p d L ⊔ vecSpan p d S) :
    (LinearIndependent (ZMod p) fun i : Fin cols.length => V[d] cols[i]) ∧ cols.length = d := by
  subst hc
  have hli := linIndep_append_mod' (p := p) (d := d) _ _ hL.indep hS
  refine ⟨hli, ?_⟩
  have htop : vecSpan p d (L ++ S) = ⊤ := by
    rw [eq_top_iff, ← spanVecs_units (p := p) d]
    refine (GroupIso.GroupIsoSec.ModAlg.spanVecs_le_iff).2 fun x hx => ?_
    rw [GroupIso.MatrixGroup.Alg.vecSpan_append]
    exact hsp x hx
  have h1 : finrank (ZMod p) (vecSpan p d (L ++ S)) = (L ++ S).length := by
    rw [vecSpan, GroupIso.GroupIsoSec.ModAlg.spanVecs_eq_span_range, finrank_span_eq_card hli,
      Fintype.card_fin]
  rw [htop, finrank_top] at h1
  simp only [finrank_fin_fun] at h1
  exact h1.symm

theorem colsK_spec (hp : I.field.p = p) (hd : 0 < I.d k) (hb : p ^ I.d k ≤ I.budget) :
    (LinearIndependent (ZMod p) fun i : Fin (colsK I k).length => V[I.d k] (colsK I k)[i]) ∧
      (colsK I k).length = I.d k := by
  have hc : colsK I k = subK I k ++ selB p (I.d k) (subK I k) (units (I.d k)) := by
    unfold colsK; rw [hp]
  obtain ⟨hB, -, -, -⟩ := subK_spec hp hd hb
  obtain ⟨-, hind, hsp⟩ := selB_spec (p := p) (d := I.d k) (subK I k) (units (I.d k))
  exact cols_aux _ _ _ hc hB hind hsp

theorem bK_isUnit (hp : I.field.p = p) (hd : 0 < I.d k) (hb : p ^ I.d k ≤ I.budget) :
    IsUnit (Mt[I.d k] bK I k) := by
  obtain ⟨hli, hlen⟩ := colsK_spec hp hd hb
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro y z hyz
  have key : ∀ w : Fin (I.d k) → ZMod p, (Mt[I.d k] bK I k) *ᵥ w =
      ∑ t : Fin (colsK I k).length, w (Fin.cast hlen t) • V[I.d k] (colsK I k)[t] := by
    intro w
    have := decMat_colsMatR (p := p) (I.d k) (colsK I k) (fun t => w (Fin.cast hlen t))
    rw [← this]
    unfold bK
    rw [show (fun t : Fin (colsK I k).length => w (Fin.cast hlen t)) = w ∘ Fin.cast hlen from rfl]
    ext i
    simp only [Matrix.mulVec, dotProduct, decMat, Function.comp]
    rw [← (finCongr hlen).sum_comp]
    rfl
  rw [key, key] at hyz
  have := (Fintype.linearIndependent_iff.1 hli) (fun t => y (Fin.cast hlen t) - z (Fin.cast hlen t))
    (by simp only [sub_smul, Finset.sum_sub_distrib]; rw [hyz, sub_self])
  funext i
  have := this (Fin.cast hlen.symm i)
  simpa [sub_eq_zero] using this

theorem bK_mul_biK (hp : I.field.p = p) (hd : 0 < I.d k) (hb : p ^ I.d k ≤ I.budget) :
    (Mt[I.d k] bK I k) * (Mt[I.d k] biK I k) = 1 := by
  have hu := bK_isUnit hp hd hb
  unfold biK
  rw [hp, (invL_dec (p := p) _ _ hu).1]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)

end Basis

end GroupIso.W4Deep
