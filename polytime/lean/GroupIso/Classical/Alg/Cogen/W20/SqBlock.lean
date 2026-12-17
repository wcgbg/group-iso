import GroupIso.Classical.Alg.Cogen.W20.SqMain
import GroupIso.Classical.Alg.Cogen.W20.Bridge

/-!
# The square block of a special linear factor

The proof of `W17Cogen.envCoverK_fqOut_square` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. Every component of the block is `V_a^δ ⊗ V_a^δ` with some Frobenius twists,
which act trivially on `F_2`-coordinates, so all components are the same module and the problem
reduces to the first one (`envCovM_of_head`); for it, the field data of the factor (`natRep`, image
`SL_n(K)` by `W16Cogen.natRep_typed`, and the coordinates of `W4Cogen.basicOK_nat`/`basicOK_dual`)
give `SqData`, and `envCovM_sq` applies.

* `sq_comp_form`: the components of a square block.
* `square_block`: the result, in the form of `W17Cogen.envCoverK_fqOut_square`.

All proved; the cited inputs are those of `SLPieces.lean`.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W4Cogen GroupIso.MatrixGroup GroupIso.W11Cogen

variable {I : ReprRedInst} [Fact I.p.Prime]

/-- The components of a square block are `[V_a^δ{[t₁]}, V_a^δ{[t₂]}]`. -/
theorem sq_comp_form {a : ℕ} {δ : Bool} {c : Component}
    (hc : W12Cogen.blockB a c = true ∧ c.length = 2) (hs : sqB δ c = true) :
    ∃ t₁ t₂, c = [⟨a, δ, t₁⟩, ⟨a, δ, t₂⟩] := by
  obtain ⟨hcb, hc2⟩ := hc
  obtain ⟨-, hidx⟩ := (W12Cogen.blockB_iff a c).1 hcb
  rcases c with _ | ⟨⟨i₁, d₁, t₁⟩, _ | ⟨⟨i₂, d₂, t₂⟩, _ | ⟨f, c⟩⟩⟩
  · simp at hc2
  · simp at hc2
  · have e1 : i₁ = a := hidx ⟨i₁, d₁, t₁⟩ (by simp)
    have e2 : i₂ = a := hidx ⟨i₂, d₂, t₂⟩ (by simp)
    simp only [sqB, dualAt, List.getD_cons_zero, List.getD_cons_succ, Bool.and_eq_true,
      beq_iff_eq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    subst e1 e2
    exact ⟨t₁, t₂, rfl⟩
  · simp at hc2

theorem compRep_sq_eq (a : ℕ) (δ : Bool) (t₁ t₂ s₁ s₂ : ℕ) (g : I.grp) :
    compRep I [⟨a, δ, t₁⟩, ⟨a, δ, t₂⟩] g = compRep I [⟨a, δ, s₁⟩, ⟨a, δ, s₂⟩] g := by
  rw [compRep_cons, compRep_cons, compRep_cons, compRep_cons]
  rfl

/-- **The square block** (`family:combined-characteristic-two-action`, `family:representation-reduction`): the statement of
`W17Cogen.envCoverK_fqOut_square`. -/
theorem square_block (hI : I.Valid) (hp : I.p = 2) (a : ℕ)
    (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hlin : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, W16Cogen.clKind (Fs ⟨a, ha⟩).form = .SL) (δ : Bool)
    (hsq : ∀ c ∈ I.shape, sqB δ c = true) :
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
  obtain ⟨s₁, s₂, rfl⟩ := sq_comp_form (hZ c₀ hc₀) (hsq c₀ hc₀)
  have ha : a < I.t := by
    have := hI.factors _ hc₀ ⟨a, δ, s₁⟩ (by simp)
    exact this
  -- all components act alike
  refine envCovM_of_head _ Z hsh (fun x hx c hc => ?_) ?_
  · obtain ⟨t₁, t₂, rfl⟩ := sq_comp_form (hZ c hc) (hsq c hc)
    have e : compRep I [⟨a, δ, t₁⟩, ⟨a, δ, t₂⟩] = compRep I [⟨a, δ, s₁⟩, ⟨a, δ, s₂⟩] :=
      MonoidHom.ext fun g => compRep_sq_eq a δ t₁ t₂ s₁ s₂ g
    rw [e]
    exact hx
  -- the first component
  have hJ : (sqJ I a δ s₁ s₂).Valid :=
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
  have : CharP F.K (sqJ I a δ s₁ s₂).p := W3Cogen.charP_K F rfl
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
  let S : SqData (sqJ I a δ s₁ s₂) a F.K :=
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
  exact envCovM_sq hp S hJ ha

end GroupIso.W20CogenSL
