import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.PSys

/-!
# The patterns with at least two pairs: covariance of the projected field-value systems

The covariance `λ_y ∘ h = κ θ λ_x` modulo `𝕂` (`tensor:g7-field-value-exits`,
hypothesis `tensor:g7-field-value-exits`) for the compatible field-value systems of the projected operators
(`W20PNoFail.PSys`), in the abstract setting of `TTI2/Deep/W18Paired/TupMath.lean`: conjugation by
`A(h)` identifies the projected tuple algebras of `T` with those of `h·T` (`W18Paired.tAlgP_act`,
`tensor:scalar-pairing-extraction`: "This conjugacy, together with the common field automorphism, carries the
algebra and its unique quotient to those of the transformed tensor"), the pairing translations move
a projected operator by `s P_v` with `s ∈ 𝕂` (`(tensor:g7-projected-shift)`, `tensor:g7-projected-shift`),
and the uniqueness of compatible systems up to one Frobenius power (`W20PNoFail.psys_unique`) gives
one `θ`.

* `pv_idem`: `P_v² = P_v`;
* `pull_rel`: `A(h)⁻¹ (P' X' P') A(h) = P X P β + s P` for the projected operators of `T` at `v` and
  of `h·T + j` at `h·v`;
* `psys_pull`: a system for `T` gives one for `h·T + j`;
* `psys_cov`: two systems for `T` and `h·T + j` in the same field over the same embedding satisfy
  `λ'(h·ξ) = ε(β') λ(ξ)^{p^e} + ε(s_ξ)`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W20PNoFail

open Matrix Module
open GroupIso.W16Jz (commSub pairSp IrrOn mul_inv_hom inv_mul_hom)
open GroupIso.W17Bal (Ten con act Setting InJ exists_kappa conj_mem_comm exists_scalar con_mem_pair
  con_act mark_surj conjAH conjAH_apply con_add)
open GroupIso.W18Paired (MP Uv Xv Adm AdmV pv tAlgP isProj_pv pv_comm pv_null actV pv_act adm_act
  tAlgP_act tAlgP_addJ InJ2 Oth exists_op op_cancel isProj_X mat_ext_mulVec)
open GroupIso.W17FMaps (conjHom finrank_annKer_comp s1)
open GroupIso.W14T23 (annKer)

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {m a b L : ℕ}
  {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {B : G →* Matrix (Fin b) (Fin b) (ZMod p)} {Cm : G →* Matrix (Fin m) (Fin m) (ZMod p)}
  {Jl Jj : Set (Ten (ZMod p) m a b)} {N₀ : Matrix (Fin a) (Fin b) (ZMod p)}

/-- **`P_v` is idempotent** for an admissible mark. -/
theorem pv_idem {v : MP (ZMod p) m} (hv : Adm D A Jl Jj N₀ v) :
    pv Jl Jj N₀ v * pv Jl Jj N₀ v = pv Jl Jj N₀ v := by
  have hP := isProj_pv hv
  refine mat_ext_mulVec fun w => ?_
  rw [← Matrix.mulVec_mulVec]
  exact isProj_X hv.disj hP (hP w).1

theorem conj_comm_mem (hS : Setting D A B N₀) (h : G) {c : Matrix (Fin a) (Fin a) (ZMod p)}
    (hc : c ∈ commSub D A) : A h⁻¹ * c * A h ∈ commSub D A := by
  have := conj_mem_comm hS h⁻¹ hc
  rwa [inv_inv] at this

theorem actV_inv (h : G) (v : MP (ZMod p) m) : actV Cm h (actV Cm h⁻¹ v) = v := by
  have e1 := mark_surj Cm h v.1
  have e2 := mark_surj Cm h v.2
  simp only [actV, inv_inv] at e1 e2 ⊢
  exact Prod.ext e1 e2

theorem actV_inv_fst (h : G) (v : MP (ZMod p) m) : (actV Cm h⁻¹ v).1 = (Cm h)ᵀ *ᵥ v.1 := by
  simp only [actV, inv_inv]

section Pull

variable (hS : Setting D A B N₀)
  (hJl : ∀ h, ∀ T ∈ Jl, act Cm A B h T ∈ Jl) (hJj : ∀ h, ∀ T ∈ Jj, act Cm A B h T ∈ Jj)
include hS hJl hJj

/-- **The projected operators under the action and a pairing translation** (`tensor:g7-projected-shift`, `tensor:scalar-pairing-extraction`): for an admissible mark `v`, `X N₀ = T(ξ_v)`, `X' N₀ = (h·T + j₁ + j₂)(ξ_{h v})` with
`j₁` a main pairing insertion (`con j₁ ξ' = s₁ N₀`) and `j₂` an insertion of the other pairs,
`A(h)⁻¹ P_{h v} X' P_{h v} A(h) = P_v X P_v β + s P_v`, where `A(h) N₀ B(h)ᵀ = κ N₀`,
`β = A(h)⁻¹ κ A(h)` and `s = A(h)⁻¹ s₁ A(h)`. -/
theorem pull_rel (h : G) (T j₁ j₂ : Ten (ZMod p) m a b) (h₂ : Oth Jl Jj j₂) {v : MP (ZMod p) m}
    (hv : Adm D A Jl Jj N₀ v) {X X' κ s₁ : Matrix (Fin a) (Fin a) (ZMod p)}
    (hX : X * N₀ = con T v.1) (hX' : X' * N₀ = con (act Cm A B h T + (j₁ + j₂)) (actV Cm h v).1)
    (hκ : A h * N₀ * (B h)ᵀ = κ * N₀) (hκm : κ ∈ commSub D A) (hs₁ : s₁ ∈ commSub D A)
    (he₁ : con j₁ (actV Cm h v).1 = s₁ * N₀) :
    A h⁻¹ * (pv Jl Jj N₀ (actV Cm h v) * X' * pv Jl Jj N₀ (actV Cm h v)) * A h =
      pv Jl Jj N₀ v * X * pv Jl Jj N₀ v * (A h⁻¹ * κ * A h) +
        (A h⁻¹ * s₁ * A h) * pv Jl Jj N₀ v := by
  have hv' := adm_act hJl hJj hS h hv
  have hA1 : A h⁻¹ * A h = 1 := inv_mul_hom A h
  have hA2 : A h * A h⁻¹ = 1 := mul_inv_hom A h
  set P := pv Jl Jj N₀ v with hPdef
  have hP' : pv Jl Jj N₀ (actV Cm h v) = A h * P * A h⁻¹ := pv_act hJl hJj hS h hv
  -- the operator `X'` up to the other pairs
  have hY : (X' - A h * X * A h⁻¹ * κ - s₁) * N₀ = con j₂ (actV Cm h v).1 := by
    have e1 : con (act Cm A B h T) (actV Cm h v).1 = A h * X * A h⁻¹ * κ * N₀ := by
      show con (act Cm A B h T) ((Cm h⁻¹)ᵀ *ᵥ v.1) = _
      rw [con_act, ← hX]
      calc A h * (X * N₀) * (B h)ᵀ = A h * X * (A h⁻¹ * (A h * N₀ * (B h)ᵀ)) := by
            simp only [← Matrix.mul_assoc, hA1, Matrix.mul_one]
        _ = A h * X * A h⁻¹ * κ * N₀ := by rw [hκ]; simp only [Matrix.mul_assoc]
    rw [Matrix.sub_mul, Matrix.sub_mul, hX', con_add, con_add, e1, he₁]
    abel
  have h0 := pv_null hv' h₂ hY
  have hX'e : pv Jl Jj N₀ (actV Cm h v) * X' * pv Jl Jj N₀ (actV Cm h v) =
      pv Jl Jj N₀ (actV Cm h v) * (A h * X * A h⁻¹ * κ + s₁) * pv Jl Jj N₀ (actV Cm h v) := by
    have e : X' = (X' - A h * X * A h⁻¹ * κ - s₁) + (A h * X * A h⁻¹ * κ + s₁) := by abel
    conv_lhs => rw [e]
    rw [Matrix.mul_add, Matrix.add_mul, h0, zero_add]
  rw [hX'e, hP']
  have hβ : A h⁻¹ * κ * A h ∈ commSub D A := conj_comm_mem hS h hκm
  have hs : A h⁻¹ * s₁ * A h ∈ commSub D A := conj_comm_mem hS h hs₁
  have cβ := pv_comm hv hβ
  have cs := pv_comm hv hs
  have hPP := pv_idem hv
  -- expand the conjugation
  have e2 : A h⁻¹ * (A h * P * A h⁻¹ * (A h * X * A h⁻¹ * κ + s₁) * (A h * P * A h⁻¹)) * A h =
      P * X * (A h⁻¹ * κ * A h) * P + P * (A h⁻¹ * s₁ * A h) * P := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    congr 1
    · simp only [← Matrix.mul_assoc, hA1, Matrix.one_mul]
      simp only [Matrix.mul_assoc, Matrix.mul_one]
    · simp only [← Matrix.mul_assoc, hA1, Matrix.one_mul]
      simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [e2]
  congr 1
  · rw [Matrix.mul_assoc (P * X), cβ, ← Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, cs, ← Matrix.mul_assoc, hPP, ← cs]

/-- **A compatible system of `T` gives one of `h·T + j`** (`tensor:scalar-pairing-extraction`, `tensor:g7-projected-shift`): with the embedding `c ↦ ε(A(h)⁻¹ c A(h))` of `𝕂` and the values
`ξ' ↦ λ(Cm(h)ᵀ ξ') ε(β) + ε(s_{ξ'})`, `β, s_{ξ'} ∈ 𝕂`. -/
theorem psys_pull {need : ℕ} (h : G) {T j : Ten (ZMod p) m a b} (hj : InJ2 A B D Jl Jj j)
    {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))} {ε : commSub D A →+* K}
    {lam : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)}
    (hsys : PSys D A Jl Jj N₀ need T K ε lam) :
    ∃ (ε' : commSub D A →+* K) (lam' : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)),
      PSys D A Jl Jj N₀ need (act Cm A B h T + j) K ε' lam' ∧
      ∃ β : commSub D A, ∀ ξ', ∃ s : commSub D A,
        lam' ξ' = lam ((Cm h)ᵀ *ᵥ ξ') * ((ε β : K) : Matrix (Fin L) (Fin L) (ZMod p)) +
          ((ε s : K) : Matrix (Fin L) (Fin L) (ZMod p)) := by
  classical
  obtain ⟨j₁, j₂, h₁, h₂, rfl⟩ := hj
  obtain ⟨κ, hκm, hκ⟩ := exists_kappa hS h
  have hA1 : A h⁻¹ * A h = 1 := inv_mul_hom A h
  have hA2 : A h * A h⁻¹ = 1 := mul_inv_hom A h
  have hβ : A h⁻¹ * κ * A h ∈ commSub D A := conj_comm_mem hS h hκm
  -- the scalars of the main pairing insertion
  choose s₁ hs₁ he₁ using fun ξ' => exists_scalar hS (con_mem_pair h₁ ξ')
  have hs : ∀ ξ', A h⁻¹ * s₁ ξ' * A h ∈ commSub D A := fun ξ' => conj_comm_mem hS h (hs₁ ξ')
  let cK : commSub D A →+* commSub D A :=
    conjHom hA1 hA2 (fun x hx => conj_comm_mem hS h hx)
  refine ⟨ε.comp cK, fun ξ' => lam ((Cm h)ᵀ *ᵥ ξ') * ((ε ⟨_, hβ⟩ : K) :
      Matrix (Fin L) (Fin L) (ZMod p)) + ((ε ⟨_, hs ξ'⟩ : K) : Matrix (Fin L) (Fin L) (ZMod p)),
    ?_, ⟨_, hβ⟩, fun ξ' => ⟨⟨_, hs ξ'⟩, rfl⟩⟩
  intro V' hV'
  set V : Fin 3 → MP (ZMod p) m := fun k => actV Cm h⁻¹ (V' k) with hVdef
  have hV : AdmV D A Jl Jj N₀ V := fun k => adm_act hJl hJj hS h⁻¹ (hV' k)
  have hVV : V' = fun k => actV Cm h (V k) := funext fun k => (actV_inv h (V' k)).symm
  have hle : ∀ x ∈ tAlgP D A Jl Jj N₀ (act Cm A B h T + (j₁ + j₂)) V',
      A h⁻¹ * x * A h ∈ tAlgP D A Jl Jj N₀ T V := by
    intro x hx
    rw [tAlgP_addJ hS ⟨j₁, j₂, h₁, h₂, rfl⟩ hV', hVV, tAlgP_act hJl hJj hS h T hV] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    show A h⁻¹ * (A h * y * A h⁻¹) * A h ∈ _
    have e : A h⁻¹ * (A h * y * A h⁻¹) * A h = y := by
      simp only [← Matrix.mul_assoc, hA1, Matrix.one_mul]
      rw [Matrix.mul_assoc, hA1, Matrix.mul_one]
    rw [e]
    exact hy
  obtain ⟨ψ, hF, hP, hD, hcd⟩ := hsys V hV
  refine ⟨ψ.comp (conjHom hA1 hA2 hle), fun x hx => ?_, fun x k hx => ?_,
    fun x k X' hX' hx => ?_, hcd.trans (finrank_annKer_comp hA1 hA2 hle ψ)⟩
  · rw [RingHom.comp_apply, hF _ (conj_comm_mem hS h hx)]
    rfl
  · rw [RingHom.comp_apply]
    refine hP _ k ?_
    show A h⁻¹ * x * A h = _
    rw [hx, show V' k = actV Cm h (V k) from congrFun hVV k, pv_act hJl hJj hS h (hV k)]
    simp only [← Matrix.mul_assoc, hA1, Matrix.one_mul]
    rw [Matrix.mul_assoc, hA1, Matrix.mul_one]
  · rw [RingHom.comp_apply]
    obtain ⟨X, hX⟩ := exists_op hS (con T (V k).1)
    have hVk : V' k = actV Cm h (V k) := congrFun hVV k
    have hX'' : X' * N₀ = con (act Cm A B h T + (j₁ + j₂)) (actV Cm h (V k)).1 := by
      rw [← hVk]; exact hX'
    have hrel := pull_rel hS hJl hJj h T j₁ j₂ h₂ (hV k) hX hX'' hκ hκm (hs₁ (V' k).1)
      (by rw [← hVk]; exact he₁ _)
    have hval : (conjHom hA1 hA2 hle x : tAlgP D A Jl Jj N₀ T V) =
        ⟨pv Jl Jj N₀ (V k) * X * pv Jl Jj N₀ (V k), d_mem k hX⟩ * ⟨_, comm_mem hβ⟩ +
          ⟨_, comm_mem (hs (V' k).1)⟩ * ⟨pv Jl Jj N₀ (V k), pv_mem k⟩ := by
      apply Subtype.ext
      show A h⁻¹ * x * A h = _
      rw [hx, ← hVk] at *
      rw [hx]
      rw [hVk] at hrel ⊢
      exact hrel
    rw [hval, RingHom.map_add, RingHom.map_mul, RingHom.map_mul,
      hP ⟨pv Jl Jj N₀ (V k), pv_mem k⟩ k rfl,
      hF ⟨_, comm_mem hβ⟩ hβ, hF ⟨_, comm_mem (hs (V' k).1)⟩ (hs (V' k).1), mul_one,
      Subalgebra.coe_add, Subalgebra.coe_mul, hD _ k X hX rfl]
    simp only [V, actV_inv_fst]

/-- **The covariance of the projected field-value systems** (`tensor:g7-field-value-exits`, `tensor:compatible-field-quotients`, `tensor:scalar-pairing-extraction`): if `a < 2 need` and `λ`, `λ'` are compatible systems of the projected operators of
`T` and of `h·T + j` (`j` in the pairing submodule) in the same field `K` over the same embedding
`ε` of `𝕂`, there are `β' ∈ 𝕂` and `e < L²` such that every mark `ξ'` with an admissible mark
`(ξ', η')` has `λ'(ξ') = ε(β') λ(Cm(h)ᵀ ξ')^{p^e} + ε(s)` for some `s ∈ 𝕂`. -/
theorem psys_cov {need : ℕ} (hc : a < 2 * need) (h : G) {T j : Ten (ZMod p) m a b}
    (hj : InJ2 A B D Jl Jj j) {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))}
    (hK : IsField K) {ε : commSub D A →+* K}
    {lam lam' : (Fin m → ZMod p) → Matrix (Fin L) (Fin L) (ZMod p)}
    (hx : PSys D A Jl Jj N₀ need T K ε lam)
    (hy : PSys D A Jl Jj N₀ need (act Cm A B h T + j) K ε lam') :
    ∃ β' : commSub D A, ∃ e < L * L, ∀ v : MP (ZMod p) m, Adm D A Jl Jj N₀ v →
      ∃ s : commSub D A, lam' v.1 = ((ε β' : K) : Matrix (Fin L) (Fin L) (ZMod p)) *
        lam ((Cm h)ᵀ *ᵥ v.1) ^ (p ^ e) + ((ε s : K) : Matrix (Fin L) (Fin L) (ZMod p)) := by
  obtain ⟨ε', lp, hP, β, hβ⟩ := psys_pull hS hJl hJj h hj hx
  obtain ⟨e, he, hu⟩ := psys_unique hS hc hK hP hy
  refine ⟨β ^ (p ^ e), e, he, fun v hv => ?_⟩
  obtain ⟨s, hs⟩ := hβ v.1
  refine ⟨s ^ (p ^ e), ?_⟩
  rw [hu v hv, hs]
  have hv0 : Adm D A Jl Jj N₀ (actV Cm h⁻¹ v) := adm_act hJl hJj hS h⁻¹ hv
  obtain ⟨ψ, -, -, hD, -⟩ := hx (s1 (actV Cm h⁻¹ v)) (admV_s1 hS hv0)
  obtain ⟨X, hX⟩ := exists_op hS (con T (actV Cm h⁻¹ v).1)
  have hl : lam ((Cm h)ᵀ *ᵥ v.1) = ((ψ ⟨_, d_mem (V := s1 (actV Cm h⁻¹ v)) 0 hX⟩ : K) :
      Matrix (Fin L) (Fin L) (ZMod p)) := by
    rw [← actV_inv_fst]
    exact (hD _ 0 X hX rfl).symm
  rw [hl, map_pow, map_pow]
  let _ : Field K := hK.toField
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  set Xk : K := ψ ⟨_, d_mem (V := s1 (actV Cm h⁻¹ v)) 0 hX⟩
  set Bk : K := ε β
  set Tk : K := ε s
  have e1 : (Xk * Bk + Tk) ^ (p ^ e) = Bk ^ (p ^ e) * Xk ^ (p ^ e) + Tk ^ (p ^ e) := by
    rw [add_pow_char_pow, mul_pow, mul_comm]
  have e2 := congrArg (fun z : K => (z : Matrix (Fin L) (Fin L) (ZMod p))) e1
  simp only [Subalgebra.coe_pow, Subalgebra.coe_add, Subalgebra.coe_mul] at e2
  exact e2

end Pull

end GroupIso.W20PNoFail
