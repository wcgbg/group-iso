import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.Next
import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.Cochains
import GroupIso.GroupIsoSec.CohomTransport.Filtration.Levels

/-!
# Degree two with trivial coefficients: cochains

`group:degree-two` (the paragraph "Degree two" of the proof of `group:h2-transport`). For an
instance of `group:cohomology-problem` of degree `j = 2` (`CohomTransInst`), the coefficient
module is the single argument `B = F_p^d` (`Valid.single`); when the table group `R` acts
trivially on it (`CohomTransInst.TrivialCoeff`), the coboundaries are
`(δu)(a, b) = u(b) - u(ab) + u(a)` and the cocycle identity is
`f(b, c) - f(ab, c) + f(a, bc) - f(a, b) = 0`.

* `pr u v`, `tri a b c`: the arguments `(u, v)` and `(a, b, c)` of cochains of degrees two and
  three, written for `Fin j` with `j = 2`, so that no cast of `Fin` is needed.
* `cobdry_two`: the coboundary of a 2-cochain in these coordinates.
* `LQ_triv`: the table group acts as the identity on `Z_B`.
* `cocyc`: the 2-cocycles, a subspace; `trivial_le_cocyc` (`δ ∘ δ = 0` on the coboundaries) and
  `Nsp_le_cocyc`: the subspaces `N` and `P` consist of cocycles.
* `const_mem_trivial`: constant 2-cochains are coboundaries.
* `cocyc_eq_of_one`: a 2-cocycle takes the value `f(1, 1)` at every `(u, 1)` and `(1, u)`.
* `actL`: the action of `g ∈ Γ` on cochains as a linear map; `act_trivial`: it preserves the
  coboundaries.
-/

namespace GroupIso.GroupIsoSec.CohomAlg4

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable Matrix

/-! ### Arguments of cochains -/

section Tuples

variable {X Y : Type*} {j : ℕ}

/-- The pair `(u, v)`, as a tuple of length `j` (meant for `j = 2`). -/
def pr (u v : X) : Fin j → X := fun t => if (t : ℕ) = 0 then u else v

/-- The triple `(a, b, c)`, as a tuple of length `j` (meant for `j = 3`). -/
def tri (a b c : X) : Fin j → X := fun t => if (t : ℕ) = 0 then a else if (t : ℕ) = 1 then b else c

theorem pr_eta (hj : j = 2) (q : Fin j → X) : q = pr (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) := by
  subst hj
  funext t
  fin_cases t <;> rfl

theorem tri_eta (hj : j = 3) (q : Fin j → X) :
    q = tri (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) (q ⟨2, by omega⟩) := by
  subst hj
  funext t
  fin_cases t <;> rfl

theorem map_pr (φ : X → Y) (u v : X) :
    (fun t => φ ((pr u v : Fin j → X) t)) = (pr (φ u) (φ v) : Fin j → Y) := by
  funext t
  simp only [pr]
  split_ifs <;> rfl

end Tuples

section Cobdry

variable {G V : Type*} [Group G] [AddCommGroup V]

/-- **The coboundary of a 2-cochain**: `(δf)(a, b, c) = a f(b, c) - f(ab, c) + f(a, bc) -
f(a, b)`. -/
theorem cobdry_two (L : G → V →+ V) {j : ℕ} (hj : j = 2) (f : (Fin j → G) → V) (a b c : G) :
    cobdry L f (tri a b c) =
      L a (f (pr b c)) - f (pr (a * b) c) + f (pr a (b * c)) - f (pr a b) := by
  subst hj
  have e1 : (fun i : Fin 2 => (tri a b c : Fin 3 → G) i.succ) = pr b c := by
    funext i; fin_cases i <;> rfl
  have e2 : Fin.contractNth (0 : Fin 2).castSucc (· * ·) (tri a b c : Fin 3 → G) =
      pr (a * b) c := by
    funext i; fin_cases i <;> rfl
  have e3 : Fin.contractNth (1 : Fin 2).castSucc (· * ·) (tri a b c : Fin 3 → G) =
      pr a (b * c) := by
    funext i; fin_cases i <;> rfl
  have e4 : (fun i : Fin 2 => (tri a b c : Fin 3 → G) i.castSucc) = pr a b := by
    funext i; fin_cases i <;> rfl
  simp only [cobdry, Fin.sum_univ_two]
  rw [e1, e2, e3, e4]
  have e0 : (tri a b c : Fin 3 → G) 0 = a := rfl
  rw [e0]
  norm_num
  abel

/-- The coboundary of a 1-cochain, at the pair `(a, b)`. -/
theorem cobdry_one (L : G → V →+ V) {i j : ℕ} (hi : i = 1) (u : (Fin i → G) → V)
    (e : i + 1 = j) (a b : G) :
    cobdry L u (fun t => (pr a b : Fin j → G) (Fin.cast e t)) =
      L a (u fun _ => b) - u (fun _ => a * b) + u (fun _ => a) := by
  have h : (fun t => (pr a b : Fin j → G) (Fin.cast e t)) =
      fun t : Fin (i + 1) => if (t : ℕ) = 0 then a else b := by
    funext t
    simp [pr]
  rw [h, cobdry_deg_one L hi]

end Cobdry

/-! ### Trivial coefficients in degree two -/

section Inst

variable {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

include hI hj

theorem PBsp_eq_bot : I.PBsp = ⊥ := by
  rw [CohomTransInst.PBsp, (hI.single hj).2.2.1, spanVecs]
  simp

theorem NBsp_eq_top : I.NBsp = ⊤ := (hI.single hj).2.2.2

/-- With trivial coefficients in degree two, the table group acts as the identity on `Z_B`. -/
theorem LQ_triv (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) (q : TableGroup I.base.Q)
    (v : I.Vec) : I.LQ hQ ρ q *ᵥ v = v := by
  have h := htriv hQ ρ α β hA q v (by rw [NBsp_eq_top hI hj]; trivial)
  rw [PBsp_eq_bot hI hj, Submodule.mem_bot, sub_eq_zero] at h
  exact h

omit hI in
theorem delta_two (f : I.Cochain hQ) (a b c : TableGroup I.base.Q) :
    I.δ hQ ρ f (tri a b c) = I.LQ hQ ρ a *ᵥ f (pr b c) - f (letI := hQ.group; pr (a * b) c) +
      f (letI := hQ.group; pr a (b * c)) - f (letI := hQ.group; pr a b) := by
  let _ := hQ.group
  simp only [CohomTransInst.δ]
  rw [cobdry_two _ hj]
  rfl

/-- The 2-cocycles: `δf = 0`. -/
def cocyc (I : CohomTransInst) (hQ : IsGroupTable I.base.Q)
    (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
      Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))) :
    Submodule (ZMod I.base.p) (I.Cochain hQ) where
  carrier := {f | ∀ q, I.δ hQ ρ f q = 0}
  add_mem' {f f'} hf hf' q := by rw [Filt.delta_add, Pi.add_apply, hf q, hf' q, add_zero]
  zero_mem' q := by rw [Filt.delta_zero]; rfl
  smul_mem' c f hf q := by rw [Filt.delta_smul, Pi.smul_apply, hf q, smul_zero]

omit hI hj in
theorem mem_cocyc {f : I.Cochain hQ} : f ∈ cocyc I hQ ρ ↔ ∀ q, I.δ hQ ρ f q = 0 := Iff.rfl

theorem mem_cocyc_iff (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) {f : I.Cochain hQ} :
    f ∈ cocyc I hQ ρ ↔ ∀ a b c : TableGroup I.base.Q,
      (letI := hQ.group; f (pr b c) - f (pr (a * b) c) + f (pr a (b * c)) - f (pr a b)) = 0 := by
  let _ := hQ.group
  rw [mem_cocyc]
  constructor
  · intro h a b c
    have := h (tri a b c)
    rwa [delta_two hj, LQ_triv hI hj htriv hA] at this
  · intro h q
    rw [tri_eta (by omega) q, delta_two hj, LQ_triv hI hj htriv hA]
    exact h _ _ _

/-- A 2-cocycle takes the value `f(1, 1)` at `(u, 1)` and at `(1, u)` (normalization, `group:extension`). -/
theorem cocyc_eq_of_one (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) {f : I.Cochain hQ}
    (hf : f ∈ cocyc I hQ ρ) (u : TableGroup I.base.Q) :
    (letI := hQ.group; f (pr u 1) = f (pr 1 1) ∧ f (pr 1 u) = f (pr 1 1)) := by
  let _ := hQ.group
  have h := (mem_cocyc_iff hI hj htriv hA).1 hf
  constructor
  · have := h u 1 1
    rw [mul_one, mul_one, sub_add_cancel] at this
    exact (sub_eq_zero.1 this).symm
  · have := h 1 1 u
    rw [one_mul, one_mul, sub_self, zero_add] at this
    exact sub_eq_zero.1 this

/-- `δ ∘ δ = 0` on the coboundaries: the zero subspace consists of cocycles. -/
theorem trivial_le_cocyc (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) :
    I.Trivial hQ ρ ≤ cocyc I hQ ρ := by
  let _ := hQ.group
  rw [CohomTransInst.Trivial, Submodule.span_le]
  rintro f (⟨i, e, u, hu, hf⟩ | hf)
  · have hi : i = 1 := by omega
    have hval : ∀ a b, f (pr a b) = u (fun _ => b) - u (fun _ => a * b) + u (fun _ => a) := by
      intro a b
      rw [hf]
      simp only [CohomTransInst.δ]
      rw [cobdry_one _ hi u e a b]
      simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply]
      rw [LQ_triv hI hj htriv hA]
    refine (mem_cocyc_iff hI hj htriv hA).2 fun a b c => ?_
    rw [hval, hval, hval, hval, mul_assoc]
    abel
  · have h0 : f = 0 := by
      funext q
      have := hf q
      rwa [PBsp_eq_bot hI hj, Submodule.mem_bot] at this
    rw [h0]
    exact zero_mem _

/-- The numerator `N` consists of cocycles. -/
theorem Nsp_le_cocyc (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) :
    I.Nsp hQ ρ ≤ cocyc I hQ ρ := by
  refine sup_le ?_ (trivial_le_cocyc hI hj htriv hA)
  rw [Submodule.span_le]
  rintro _ ⟨g, hg, rfl⟩ q
  have h := ((hI.subquotient ρ α β hA).1 g (by simp [hg])).2 q
  rwa [PBsp_eq_bot hI hj, Submodule.mem_bot] at h

/-- Constant 2-cochains are coboundaries: `c = δu` for the constant 1-cochain `u = c`. -/
theorem const_mem_trivial (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) {f : I.Cochain hQ}
    (hf : ∀ q q', f q = f q') : f ∈ I.Trivial hQ ρ := by
  let _ := hQ.group
  refine Submodule.subset_span (Or.inl ⟨1, by omega, fun _ => f (pr 1 1),
    fun _ => by rw [NBsp_eq_top hI hj]; trivial, fun q => ?_⟩)
  simp only [CohomTransInst.δ]
  rw [pr_eta hj q, cobdry_one _ rfl _ (by omega)]
  simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply]
  rw [LQ_triv hI hj htriv hA, sub_add_cancel]
  exact hf _ _

end Inst

/-! ### The action of `Γ` -/

section Act

variable {I : CohomTransInst} {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

variable (hQ α β) in
/-- The action `(g f)(q) = α_g f(β_g⁻¹ q)` of `g ∈ Γ` on cochains, as a linear map. -/
noncomputable def actL (g : I.base.Γ) : I.Cochain hQ →ₗ[ZMod I.base.p] I.Cochain hQ where
  toFun := I.act hQ α β g
  map_add' := act_add hQ g
  map_smul' c f := by
    funext q
    simp [CohomTransInst.act, Matrix.mulVec_smul]

theorem actL_apply (g : I.base.Γ) (f : I.Cochain hQ) : actL hQ α β g f = I.act hQ α β g f := rfl

/-- **The action preserves the coboundaries** (`group:problem-and-main-results`). -/
theorem act_trivial (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (g : I.base.Γ) {f : I.Cochain hQ}
    (hf : f ∈ I.Trivial hQ ρ) : I.act hQ α β g f ∈ I.Trivial hQ ρ := by
  let _ := hQ.group
  have key : I.Trivial hQ ρ ≤ (I.Trivial hQ ρ).comap (actL hQ α β g) := by
    rw [CohomTransInst.Trivial, Submodule.span_le]
    rintro f (⟨i, e, u, hu, hf⟩ | hf)
    · refine Submodule.subset_span (Or.inl ⟨i, e,
        fun q => I.LΓ α g *ᵥ u fun t => (β g)⁻¹ (q t), fun q => ?_, fun q => ?_⟩)
      · exact (mulVec_mem_of_coeff hI hA g).1 (hu _)
      · have h := cobdry_equivariant (fun q => (Matrix.toLin' (I.LQ hQ ρ q)).toAddMonoidHom)
          (Matrix.toLin' (I.LΓ α g)).toAddMonoidHom ((β g)⁻¹ : TableAut hQ).toMonoidHom
          (fun q v => by
            simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply, MulEquiv.coe_toMonoidHom,
              Matrix.mulVec_mulVec]
            rw [LΓ_mul_LQ hQ hI.base.prime hA g q]) u
        simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply,
          MulEquiv.coe_toMonoidHom] at h
        show I.LΓ α g *ᵥ f (fun t => (β g)⁻¹ (q t)) = _
        rw [hf]
        simp only [CohomTransInst.δ]
        rw [h]
    · exact Submodule.subset_span (Or.inr fun q => (mulVec_mem_of_coeff hI hA g).2 (hf _))
  exact key hf

end Act

end GroupIso.GroupIsoSec.CohomAlg4
