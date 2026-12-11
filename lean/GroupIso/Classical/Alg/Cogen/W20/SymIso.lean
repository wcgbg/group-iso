import GroupIso.Classical.Alg.Cogen.W20.SymAct
import GroupIso.Classical.C2BA.SpSymLevi
import GroupIso.Classical.C2BA.Transfer

/-!
# The symmetric-square model over the defining field

A helper for `W19CogenTy.twoTargetFacts_symOut` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:binary-acyclic`), namespace
`GroupIso.W20CogenSpO`. Let `τ : L → K` be a field isomorphism of characteristic two and `P` an
invertible matrix over `K` with `P ρ_L(g)^τ = ρ_K(g) P`. Then `A ↦ P A^τ Pᵀ` carries `T/A` over `L`
for `ρ_L` onto `T/A` over `K` for `ρ_K` (`A = im(1 + τ)`, the alternating matrices,
`P6bC2BA.mem_altSub_iff`). For a presented module `W` with an additive bijection
`U : W → Mat(n, L)²` carrying its action to `A ↦ ρ_L A ρ_Lᵀ` on both copies, with numerator the
first copy and denominator its alternating matrices, this gives an isomorphism of subquotients
`W_num/W_den ≅ Mat(n, K)/A` (`isoAdd_presented`).
-/

namespace GroupIso.W20CogenSpO

open Matrix GroupIso.Classical

/-- The action `X ↦ ρ(g) X ρ(g)ᵀ` on `Mat(n, K)`, as a representation over `ℤ`. -/
noncomputable def conjRepZ {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    (ρ : G →* GL (Fin n) K) : Representation ℤ G (Matrix (Fin n) (Fin n) K) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun X => ((ρ g : GL _ _) : Matrix _ _ K) * X * ((ρ g : GL _ _) : Matrix _ _ K)ᵀ
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [Matrix.mul_assoc, Matrix.transpose_mul]

theorem conjRepZ_apply {G K : Type*} [Group G] [CommRing K] {n : ℕ} (ρ : G →* GL (Fin n) K)
    (g : G) (X : Matrix (Fin n) (Fin n) K) :
    conjRepZ ρ g X = ((ρ g : GL _ _) : Matrix _ _ K) * X * ((ρ g : GL _ _) : Matrix _ _ K)ᵀ := rfl

section Field

variable {L K : Type} [Field L] [Field K] [CharP L 2] [CharP K 2] (τ : L →+* K) {m n : ℕ}
  (P : Matrix (Fin m) (Fin n) K)

/-- `A ↦ P A^τ Pᵀ`. -/
def sandTau (A : Matrix (Fin n) (Fin n) L) : Matrix (Fin m) (Fin m) K := P * A.map τ * Pᵀ

omit [CharP L 2] [CharP K 2] in
theorem sandTau_add (A B : Matrix (Fin n) (Fin n) L) :
    sandTau τ P (A + B) = sandTau τ P A + sandTau τ P B := by
  simp [sandTau, Matrix.map_add, Matrix.mul_add, Matrix.add_mul]

omit [CharP L 2] [CharP K 2] in
theorem map_mem_altM_iff (hτ : Function.Injective τ) (A : Matrix (Fin n) (Fin n) L) :
    A.map τ ∈ P6bC2BA.altM K (Fin n) ↔ A ∈ P6bC2BA.altM L (Fin n) := by
  simp only [P6bC2BA.mem_altM]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun i => ?_⟩
    · ext i j
      have := congrFun (congrFun h1 i) j
      simp only [Matrix.transpose_apply, Matrix.map_apply] at this
      exact hτ this
    · have := h2 i
      simp only [Matrix.map_apply] at this
      exact hτ (by rw [this, map_zero])
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun i => ?_⟩
    · rw [← Matrix.transpose_map, h1]
    · simp [h2 i]

theorem sandTau_mem_altSub_iff (hτ : Function.Injective τ) (Q : Matrix (Fin n) (Fin m) K)
    (hQP : Q * P = 1) (A : Matrix (Fin n) (Fin n) L) :
    sandTau τ P A ∈ (altSub : Submodule K (Matrix (Fin m) (Fin m) K)) ↔
      A ∈ (altSub : Submodule L (Matrix (Fin n) (Fin n) L)) := by
  rw [P6bC2BA.mem_altSub_iff, P6bC2BA.mem_altSub_iff, ← map_mem_altM_iff τ hτ]
  constructor
  · intro h
    have := P6bC2BA.sandwich_mem_altM Q h
    rwa [sandTau, show Q * (P * A.map τ * Pᵀ) * Qᵀ = A.map τ by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, Matrix.one_mul,
        Matrix.mul_assoc, ← Matrix.transpose_mul, hQP,
        Matrix.transpose_one, Matrix.mul_one]] at this
  · exact fun h => P6bC2BA.sandwich_mem_altM P h

omit [CharP L 2] [CharP K 2] in
theorem sandTau_surjective (hτ : Function.Bijective τ) (Q : Matrix (Fin n) (Fin m) K)
    (hPQ : P * Q = 1) : Function.Surjective (sandTau τ P) := by
  intro Y
  obtain ⟨σ, hσ⟩ : ∃ σ : K → L, ∀ x, τ (σ x) = x := ⟨fun x => (hτ.2 x).choose,
    fun x => (hτ.2 x).choose_spec⟩
  refine ⟨(Q * Y * Qᵀ).map σ, ?_⟩
  have hm : ((Q * Y * Qᵀ).map σ).map τ = Q * Y * Qᵀ := by
    ext i j; simp [hσ]
  rw [sandTau, hm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ,
    Matrix.one_mul, Matrix.mul_assoc, ← Matrix.transpose_mul, hPQ,
    Matrix.transpose_one, Matrix.mul_one]

omit [CharP L 2] [CharP K 2] in
theorem sandTau_equivariant (ρL : Matrix (Fin n) (Fin n) L) (ρK : Matrix (Fin m) (Fin m) K)
    (hrel : P * ρL.map τ = ρK * P) (A : Matrix (Fin n) (Fin n) L) :
    sandTau τ P (ρL * A * ρLᵀ) = ρK * sandTau τ P A * ρKᵀ := by
  have hrel' : (ρL.map τ)ᵀ * Pᵀ = Pᵀ * ρKᵀ := by
    rw [← Matrix.transpose_mul, hrel, Matrix.transpose_mul]
  simp only [sandTau, Matrix.map_mul, Matrix.transpose_map]
  calc P * (ρL.map τ * A.map τ * ρLᵀ.map τ) * Pᵀ
      = (P * ρL.map τ) * A.map τ * ((ρL.map τ)ᵀ * Pᵀ) := by
        rw [Matrix.transpose_map]; simp only [Matrix.mul_assoc]
    _ = ρK * (P * A.map τ * Pᵀ) * ρKᵀ := by
        rw [hrel, hrel']; simp only [Matrix.mul_assoc]

end Field

/-- **Composition of isomorphisms of subquotients.** -/
theorem isoAdd_trans {D W₁ W₂ W₃ : Type*} [Group D] [AddCommGroup W₁] [AddCommGroup W₂]
    [AddCommGroup W₃] {ρ₁ : Representation ℤ D W₁} {ρ₂ : Representation ℤ D W₂}
    {ρ₃ : Representation ℤ D W₃} {N₁ P₁ : AddSubgroup W₁} {N₂ P₂ : AddSubgroup W₂}
    {N₃ P₃ : AddSubgroup W₃} (h₁ : IsoAdd ρ₁ N₁ P₁ ρ₂ N₂ P₂) (h₂ : IsoAdd ρ₂ N₂ P₂ ρ₃ N₃ P₃) :
    IsoAdd ρ₁ N₁ P₁ ρ₃ N₃ P₃ := by
  obtain ⟨f, ⟨hfN, hfP, hfe⟩, hfi, hfs⟩ := h₁
  obtain ⟨h, ⟨hhN, hhP, hhe⟩, hhi, hhs⟩ := h₂
  refine ⟨h.comp f, ⟨fun x hx => hhN _ (hfN x hx), fun x hx => hhP _ (hfP x hx),
    fun g x hx => ?_⟩, fun x hx h0 => hfi x hx (hhi _ (hfN x hx) h0), fun y hy => ?_⟩
  · have e : h (f (ρ₁ g x)) - ρ₃ g (h (f x)) =
        h (f (ρ₁ g x) - ρ₂ g (f x)) + (h (ρ₂ g (f x)) - ρ₃ g (h (f x))) := by
      rw [map_sub]; abel
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [e]
    exact P₃.add_mem (hhP _ (hfe g x hx)) (hhe g _ (hfN x hx))
  · obtain ⟨z, hz, hzy⟩ := hhs y hy
    obtain ⟨x, hx, hxz⟩ := hfs z hz
    refine ⟨x, hx, ?_⟩
    have e : h (f x) - y = h (f x - z) + (h z - y) := by rw [map_sub]; abel
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [e]
    exact P₃.add_mem (hhP _ hxz) hzy

section Presented

variable {L K : Type} [Field L] [Field K] [CharP L 2] [CharP K 2] (τ : L →+* K) {m n : ℕ}
  (P : Matrix (Fin m) (Fin n) K) (Q : Matrix (Fin n) (Fin m) K)

/-- **The presented symmetric-square module is `T/A` over the defining field.** Let
`U : W → Mat(n, L)²` be an additive bijection carrying the action on `W` to `A ↦ ρ_L A ρ_Lᵀ` on
both copies, `N` the vectors whose second copy vanishes and `P_d` those of `N` whose first copy is
alternating. If `τ : L → K` is a field isomorphism and `P ρ_L(g)^τ = ρ_K(g) P` with `P` invertible,
then `v ↦ P (U v)₁^τ Pᵀ` is an isomorphism `N/P_d ≅ Mat(m, K)/A` (`P` is `m × n` with a two-sided
inverse `Q`). -/
theorem isoAdd_presented {G W : Type*} [Group G] [AddCommGroup W]
    (U : W →+ Matrix (Fin n) (Fin n) L × Matrix (Fin n) (Fin n) L) (hU : Function.Bijective U)
    (ρW : Representation ℤ G W) (ρL : G →* GL (Fin n) L) (ρK : G →* GL (Fin m) K)
    (hρW : ∀ g v, U (ρW g v) = (((ρL g : GL _ _) : Matrix _ _ L) * (U v).1 *
      ((ρL g : GL _ _) : Matrix _ _ L)ᵀ, ((ρL g : GL _ _) : Matrix _ _ L) * (U v).2 *
      ((ρL g : GL _ _) : Matrix _ _ L)ᵀ))
    (Nn Pd : AddSubgroup W) (hN : ∀ v, v ∈ Nn ↔ (U v).2 = 0)
    (hPd : ∀ v, v ∈ Pd ↔ (U v).1 ∈ (altSub : Submodule L (Matrix (Fin n) (Fin n) L)) ∧ (U v).2 = 0)
    (hτ : Function.Bijective τ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (hrel : ∀ g, P * ((ρL g : GL _ _) : Matrix _ _ L).map τ = ((ρK g : GL _ _) : Matrix _ _ K) * P) :
    IsoAdd ρW Nn Pd (conjRepZ ρK) ⊤ (altSub : Submodule K (Matrix (Fin m) (Fin m) K)).toAddSubgroup := by
  let f : W →+ Matrix (Fin m) (Fin m) K :=
    AddMonoidHom.mk' (fun v => sandTau τ P (U v).1) (fun v w => by
      rw [map_add, Prod.fst_add, sandTau_add])
  refine ⟨f, ⟨fun x _ => AddSubgroup.mem_top _, fun x hx => ?_, fun g x _ => ?_⟩,
    fun x hx h0 => ?_, fun y _ => ?_⟩
  · exact (sandTau_mem_altSub_iff τ P hτ.1 Q hQP _).2 ((hPd x).1 hx).1
  · have e : f (ρW g x) = conjRepZ ρK g (f x) := by
      change sandTau τ P (U (ρW g x)).1 = _
      rw [hρW, conjRepZ_apply]
      exact sandTau_equivariant τ P _ _ (hrel g) _
    rw [e, sub_self]
    exact zero_mem _
  · exact (hPd x).2 ⟨(sandTau_mem_altSub_iff τ P hτ.1 Q hQP _).1 h0, (hN x).1 hx⟩
  · obtain ⟨A, hA⟩ := sandTau_surjective τ P hτ Q hPQ y
    obtain ⟨x, hx⟩ := hU.2 (A, 0)
    refine ⟨x, (hN x).2 (by rw [hx]), ?_⟩
    change sandTau τ P (U x).1 - y ∈ _
    rw [hx, hA, sub_self]
    exact zero_mem _

end Presented

end GroupIso.W20CogenSpO
