import GroupIso.Classical.Alg.Cogen.W20.AdjMain
import GroupIso.Classical.Alg.Cogen.W20.SqBlock

/-!
# The adjoint block of a special linear factor

The proof of `W17Cogen.envCoverK_fqOut_adjoint` (`family:binary-adjoint`, `family:combined-characteristic-two-action`, `family:representation-reduction`),
namespace `GroupIso.W20CogenSL`. Every component of the block is `V_a^e ⊗ V_a^{!e}` with some
Frobenius twists, which act trivially on `F_2`-coordinates, and `V^{!e} ⊗ V^e` is `V^e ⊗ V^{!e}`
with the two tensor factors exchanged (`compRep_adj_swap`), so every element of `F_2[D]` acting as
`0` on the first component acts as `0` on all of them ("isomorphic occurrences have the same
operators", `family:binary-adjoint`) and the problem reduces to the first one (`envCovM_of_head`); for
it, the field data of the factor give `SqData`, and `envCovM_adj` applies.

* `adj_comp_form`: the components of an adjoint block.
* `swI`, `compRep_adj_swap`, `actM_adj_swap`: the exchange of the tensor factors.
* `adjoint_block`: the result, in the form of `W17Cogen.envCoverK_fqOut_adjoint`.

All proved; the cited inputs are those of `AdjElem.lean`, `AdjSep.lean` and `AdjSemi.lean`.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W4Cogen GroupIso.MatrixGroup GroupIso.W11Cogen

variable {I : ReprRedInst} [Fact I.p.Prime]

/-- The components of an adjoint block are `[V_a^e{[t₁]}, V_a^{!e}{[t₂]}]`. -/
theorem adj_comp_form {a : ℕ} {c : Component}
    (hc : W12Cogen.blockB a c = true ∧ c.length = 2) (hs : adjB c = true) :
    ∃ e t₁ t₂, c = [⟨a, e, t₁⟩, ⟨a, !e, t₂⟩] := by
  obtain ⟨hcb, hc2⟩ := hc
  obtain ⟨-, hidx⟩ := (W12Cogen.blockB_iff a c).1 hcb
  rcases c with _ | ⟨⟨i₁, d₁, t₁⟩, _ | ⟨⟨i₂, d₂, t₂⟩, _ | ⟨f, c⟩⟩⟩
  · simp at hc2
  · simp at hc2
  · have e1 : i₁ = a := hidx ⟨i₁, d₁, t₁⟩ (by simp)
    have e2 : i₂ = a := hidx ⟨i₂, d₂, t₂⟩ (by simp)
    simp only [adjB, dualAt, List.getD_cons_zero, List.getD_cons_succ] at hs
    have hd : d₂ = !d₁ := by cases d₁ <;> cases d₂ <;> simp_all
    subst e1 e2 hd
    exact ⟨d₁, t₁, t₂, rfl⟩
  · simp at hc2

/-- The exchange of the two tensor factors of `F^{n (n 1)}`. -/
def swI {n : ℕ} (k : Fin (n * (n * 1))) : Fin (n * (n * 1)) :=
  finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1,
    finProdFinEquiv ((finProdFinEquiv.symm k).1,
      (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2))

theorem swI_fpf {n : ℕ} (i j : Fin n) (z : Fin 1) :
    swI (finProdFinEquiv (i, finProdFinEquiv (j, z))) =
      finProdFinEquiv (j, finProdFinEquiv (i, z)) := by
  simp [swI]

theorem exists_fpf {n : ℕ} (k : Fin (n * (n * 1))) :
    ∃ i j z, k = finProdFinEquiv (i, finProdFinEquiv ((j : Fin n), (z : Fin 1))) :=
  ⟨(finProdFinEquiv.symm k).1, (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1,
    (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2, by
      simp only [Prod.mk.eta, Equiv.apply_symm_apply]⟩

theorem kron3_swap {R : Type*} [CommRing R] {n : ℕ} (A B : Matrix (Fin n) (Fin n) R)
    (C : Matrix (Fin 1) (Fin 1) R) :
    kron B (kron A C) = (kron A (kron B C)).submatrix swI swI := by
  ext k l
  obtain ⟨i, j, z, rfl⟩ := exists_fpf (n := n) k
  obtain ⟨i', j', z', rfl⟩ := exists_fpf (n := n) l
  simp only [Matrix.submatrix_apply, swI_fpf, kron_apply_fpf]
  ring

/-- **The exchanged adjoint component**: `V^{!e} ⊗ V^e` is `V^e ⊗ V^{!e}` with the tensor
factors exchanged (the twists act trivially). -/
theorem compRep_adj_swap (a : ℕ) (e : Bool) (t₁ t₂ s₁ s₂ : ℕ) (g : I.grp) :
    compRep I [⟨a, !e, s₁⟩, ⟨a, e, s₂⟩] g =
      (compRep I [⟨a, e, t₁⟩, ⟨a, !e, t₂⟩] g).submatrix swI swI := by
  rw [compRep_cons, compRep_cons, compRep_cons, compRep_cons]
  exact kron3_swap (n := I.d a) _ _ _

theorem actM_adj_swap (a : ℕ) (e : Bool) (t₁ t₂ s₁ s₂ : ℕ) (x : kD I) :
    actM I (compRep I [⟨a, !e, s₁⟩, ⟨a, e, s₂⟩]) x =
      (actM I (compRep I [⟨a, e, t₁⟩, ⟨a, !e, t₂⟩]) x).submatrix swI swI := by
  induction x using MonoidAlgebra.induction_on with
  | of g => rw [actM_of, actM_of, compRep_adj_swap a e t₁ t₂ s₁ s₂ g]
  | add x y hx hy => rw [map_add, map_add, hx, hy]; rfl
  | smul r x hx => rw [map_smul, map_smul, hx]; rfl

theorem compRep_adj_eq (a : ℕ) (e : Bool) (t₁ t₂ s₁ s₂ : ℕ) (g : I.grp) :
    compRep I [⟨a, e, t₁⟩, ⟨a, !e, t₂⟩] g = compRep I [⟨a, e, s₁⟩, ⟨a, !e, s₂⟩] g := by
  rw [compRep_cons, compRep_cons, compRep_cons, compRep_cons]
  rfl

/-- **The adjoint block** (`family:binary-adjoint`, `family:combined-characteristic-two-action`, `family:representation-reduction`): the statement of
`W17Cogen.envCoverK_fqOut_adjoint`. -/
theorem adjoint_block (hI : I.Valid) (hp : I.p = 2) (a : ℕ)
    (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hlin : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, W16Cogen.clKind (Fs ⟨a, ha⟩).form = .SL)
    (hadj : ∀ c ∈ I.shape, adjB c = true) :
    W18Cogen.EnvCoverK I (W17Cogen.fqOut I) := by
  classical
  rw [envCoverK_fqOut_iff I hI (List.filter_eq_self.2 fun c hc => by
    simp [W17Cogen.deg2B, (hZ c hc).2])]
  obtain ⟨c₁, hc₁, -⟩ := h2
  obtain ⟨c₀, Z, hsh⟩ : ∃ c₀ Z, I.shape = c₀ :: Z := by
    cases h : I.shape with
    | nil => rw [h] at hc₁; exact absurd hc₁ List.not_mem_nil
    | cons c₀ Z => exact ⟨c₀, Z, rfl⟩
  have hc₀ : c₀ ∈ I.shape := by rw [hsh]; exact List.mem_cons_self
  obtain ⟨δ, s₁, s₂, rfl⟩ := adj_comp_form (hZ c₀ hc₀) (hadj c₀ hc₀)
  have ha : a < I.t := by
    have := hI.factors _ hc₀ ⟨a, δ, s₁⟩ (by simp)
    exact this
  -- all components act alike
  refine envCovM_of_head _ Z hsh (fun x hx c hc => ?_) ?_
  · obtain ⟨e, t₁, t₂, rfl⟩ := adj_comp_form (hZ c hc) (hadj c hc)
    by_cases he : e = δ
    · subst he
      have h' : compRep I [⟨a, e, t₁⟩, ⟨a, !e, t₂⟩] = compRep I [⟨a, e, s₁⟩, ⟨a, !e, s₂⟩] :=
        MonoidHom.ext fun g => compRep_adj_eq a e t₁ t₂ s₁ s₂ g
      rw [h']
      exact hx
    · have he' : e = !δ := by cases e <;> cases δ <;> simp_all
      subst he'
      rw [Bool.not_not, actM_adj_swap a δ s₁ s₂ t₁ t₂ x, hx]
      rfl
  -- the first component
  have hJ : (adjJ I a δ s₁ s₂).Valid :=
    W13Cogen.subInst_valid hI _ fun c hc => by
      rw [List.mem_singleton] at hc
      rw [hc]
      exact hc₀
  -- the field data of the factor
  set F := coordField I.p (iPoly I a) with hFdef
  have hFv : F.Valid := field_valid I hI ha
  have : Fact (Irreducible F.toPoly) := ⟨hFv.irreducible⟩
  let _ : Fintype F.K := Module.fintypeOfFintype (FqLA.powBasis hFv)
  have hcard : Fintype.card F.K = I.p ^ F.deg := card_K hFv
  have hdeg : 1 ≤ F.deg := hFv.deg_pos
  have : CharP F.K I.p := W3Cogen.charP_K F rfl
  have : CharP F.K (adjJ I a δ s₁ s₂).p := W3Cogen.charP_K F rfl
  let _ : Algebra (ZMod I.p) F.K := ZMod.algebra F.K I.p
  set n := iN I a with hndef
  set ρ := natRep I hI ha with hρdef
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  have hn : 64 ≤ n := by
    let _ : Algebra (ZMod I.p) (Fs ⟨a, ha⟩).K := ZMod.algebra (Fs ⟨a, ha⟩).K I.p
    obtain ⟨-, -, -, -, hn', -⟩ := witness_key I hI hw ha
    rw [hndef, hn']
    exact (hw.1 ⟨a, ha⟩).2.1
  have htyped := W16Cogen.natRep_typed I hI ha hw
  rw [hlin Fs Φ hw ha] at htyped
  have hmem : ∀ g, ρ g ∈ slG F.K n := fun g => by
    have h1 : ρ g ∈ (ρ.range : Set (GL (Fin n) F.K)) := ⟨g, rfl⟩
    rw [htyped] at h1
    exact MonoidHom.mem_ker.2 (Units.ext h1)
  have hsurj : ∀ h ∈ slG F.K n, ∃ g, ρ g = h := by
    intro h hh
    have h1 : h ∈ (ρ.range : Set (GL (Fin n) F.K)) := by
      rw [htyped]
      exact congrArg Units.val (MonoidHom.mem_ker.1 hh)
    exact h1
  have hB : ∀ d : Bool, ∃ E : FMat, I.BasicOK F n (some (a, d)) E
      ((if d then (dualHom n).comp ρ else ρ : I.grp →* GL (Fin n) F.K)) := by
    intro d
    cases d
    · exact ⟨_, basicOK_nat I hI ha⟩
    · exact ⟨_, basicOK_dual I hI ha⟩
  choose E hE using hB
  have hU : ∀ d, CoordBij (p := I.p) (coordMat F n (I.d a) (E d)) := fun d =>
    coordBij_of_bijective (hE d).2.1
  have hint : ∀ d g, coordMat F n (I.d a) (E d) * (natMat I a d g).map cL =
      rhoM I ρ d g * coordMat F n (I.d a) (E d) := by
    intro d g
    refine coordMat_intertwine _ _ fun v => ?_
    have := (hE d).2.2 g v
    cases d <;> simpa [natMat, rhoM] using this
  let S : SqData (adjJ I a δ s₁ s₂) a F.K :=
    { f := F.deg
      n := n
      hf := hcard
      hf1 := hdeg
      hn := hn
      ρ := ρ
      hmem := hmem
      hsurj := hsurj
      U := fun d => coordMat F n (I.d a) (E d)
      hU := hU
      hint := hint }
  exact envCovM_adj hp S hJ

end GroupIso.W20CogenSL
