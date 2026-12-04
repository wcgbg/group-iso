import GroupIso.Classical.OddCharBase
import Mathlib.Algebra.Module.ZMod
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The dual of the enveloping algebra as an injective cogenerator, over `F_p`

Helpers for `binary_injective_cogenerator` and `binary_embed_of_cogenerator`
(`family:binary-images`, `family:combined-characteristic-two-action`), in the `F_p`-level language of `IsAInjective`
(`OddCharBase.lean`).

* `piRep`: the diagonal action on a power `ι → W`; `isAInjective_pi`: a power of an injective
  subquotient is injective; `isAInjective_of_equiv`: injectivity transports along an equivariant
  additive isomorphism.
* `exists_dualReg_model`: for a finite `F_p[D]`-module `W` with action `ρ`, the dual
  `D(A) = Hom_{F_p}(A, F_p)` of the enveloping algebra `A = Span_{F_p} ρ(D) ≤ End(W)` is a quotient
  `W^m / Cr` of `m = dim_{F_p} W` copies of `W` (`family:cogenerators`: `D(A)` is the dual of the right
  regular module, which embeds into `D(W)^m`), it is injective over `A` (`family:cogenerators`,
  extension of functionals), and it cogenerates the invariant subquotients of `W`
  (`family:cogenerators`). This is the argument of `Duality.lean` (`dualReg_injective`,
  `dualReg_cogenerator`), redone for subquotients of a representation over `ℤ`.
-/

namespace GroupIso.Classical.P6bC2Img

open GroupIso.Classical

section Pi

variable {D W : Type*} [Group D] [AddCommGroup W]

/-- The diagonal action `(ρ g y) i = ρ g (y i)` on `ι → W`. -/
def piRep (ι : Type*) (ρ : Representation ℤ D W) : Representation ℤ D (ι → W) where
  toFun g := LinearMap.pi fun i => (ρ g).comp (LinearMap.proj i)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp

@[simp] theorem piRep_apply (ι : Type*) (ρ : Representation ℤ D W) (g : D) (y : ι → W) (i : ι) :
    piRep ι ρ g y i = ρ g (y i) := rfl

/-- A power of an injective subquotient is injective (with the same enveloping algebra). -/
theorem isAInjective_pi {WA : Type*} [AddCommGroup WA] (ρA : Representation ℤ D WA)
    (ρ : Representation ℤ D W) (N P : AddSubgroup W) (ι : Type*) (h : IsAInjective ρA ρ N P) :
    IsAInjective ρA (piRep ι ρ) (AddSubgroup.pi Set.univ fun _ => N)
      (AddSubgroup.pi Set.univ fun _ => P) := by
  intro U _ σ hσ U₀ hU₀ f hfN hfeq
  have hi : ∀ i : ι, ∃ f' : U →+ W, (∀ u, f' u ∈ N) ∧ (∀ g u, f' (σ g u) - ρ g (f' u) ∈ P) ∧
      ∀ u ∈ U₀, f' u - f u i ∈ P := fun i =>
    h U σ hσ U₀ hU₀ ((Pi.evalAddMonoidHom _ i).comp f) (fun u hu => hfN u hu i trivial)
      (fun g u hu => hfeq g u hu i trivial)
  choose F hF using hi
  refine ⟨AddMonoidHom.pi F, fun u i _ => (hF i).1 u, fun g u i _ => (hF i).2.1 g u,
    fun u hu i _ => (hF i).2.2 u hu⟩

/-- Injectivity transports along an equivariant additive isomorphism. -/
theorem isAInjective_of_equiv {W' WA : Type*} [AddCommGroup W'] [AddCommGroup WA]
    (ρA : Representation ℤ D WA) (ρ : Representation ℤ D W) (ρ' : Representation ℤ D W')
    (N P : AddSubgroup W) (N' P' : AddSubgroup W') (e : W ≃+ W')
    (he : ∀ g w, e (ρ g w) = ρ' g (e w)) (hN : ∀ w, e w ∈ N' ↔ w ∈ N)
    (hP : ∀ w, e w ∈ P' ↔ w ∈ P) (h : IsAInjective ρA ρ N P) : IsAInjective ρA ρ' N' P' := by
  intro U _ σ hσ U₀ hU₀ f hfN hfeq
  have hee : ∀ w', e (e.symm w') = w' := e.apply_symm_apply
  have hsub : ∀ g u, e (e.symm (f (σ g u)) - ρ g (e.symm (f u))) = f (σ g u) - ρ' g (f u) := by
    intro g u; rw [map_sub, he, hee, hee]
  obtain ⟨f₀, hf₀N, hf₀eq, hf₀U⟩ := h U σ hσ U₀ hU₀ (e.symm.toAddMonoidHom.comp f)
    (fun u hu => (hN _).1 (by simpa [hee] using hfN u hu))
    (fun g u hu => (hP _).1 (by simpa [hsub] using hfeq g u hu))
  refine ⟨e.toAddMonoidHom.comp f₀, fun u => (hN _).2 (hf₀N u), fun g u => ?_, fun u hu => ?_⟩
  · have := (hP _).2 (hf₀eq g u)
    simpa [map_sub, he] using this
  · have := (hP _).2 (hf₀U u hu)
    simpa [map_sub, hee] using this

end Pi

section PowPi

/-- `(Fin k → ∀ j : Fin m, P j) ≃+ (∀ l : Fin (k m), P (copy index of l))`: summand `l` of the
power is the copy `(finProdFinEquiv.symm l).1` of summand `(finProdFinEquiv.symm l).2`. -/
def powPiEquiv (k : ℕ) {m : ℕ} (P : Fin m → Type*) [∀ j, AddCommGroup (P j)] :
    (Fin k → ∀ j, P j) ≃+ (∀ l : Fin (k * m), P (finProdFinEquiv.symm l).2) :=
  AddEquiv.mk'
    ((Equiv.mk (fun (y : Fin k → ∀ j, P j) (x : Fin k × Fin m) => y x.1 x.2)
      (fun z i j => z (i, j)) (fun _ => rfl) (fun _ => rfl)).trans
      (Equiv.piCongrLeft' (fun x : Fin k × Fin m => P x.2) finProdFinEquiv))
    (fun _ _ => rfl)

theorem powPiEquiv_apply (k : ℕ) {m : ℕ} (P : Fin m → Type*) [∀ j, AddCommGroup (P j)]
    (y : Fin k → ∀ j, P j) (l : Fin (k * m)) :
    powPiEquiv k P y l = y (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 := rfl

/-- Membership of a power in a product of subgroups, read on the copies. -/
theorem powPiEquiv_mem_pi (k : ℕ) {m : ℕ} (P : Fin m → Type*) [∀ j, AddCommGroup (P j)]
    (H : ∀ j, AddSubgroup (P j)) (y : Fin k → ∀ j, P j) :
    powPiEquiv k P y ∈ AddSubgroup.pi Set.univ (fun l => H (finProdFinEquiv.symm l).2) ↔
      ∀ i, y i ∈ AddSubgroup.pi Set.univ H := by
  simp only [AddSubgroup.mem_pi, Set.mem_univ, true_implies, powPiEquiv_apply]
  constructor
  · intro h i j
    have := h (finProdFinEquiv (i, j))
    rwa [Equiv.symm_apply_apply] at this
  · intro h l
    exact h _ _

end PowPi

section DualReg

variable {p : ℕ} [Fact p.Prime] {D W : Type} [Group D] [AddCommGroup W] [Module (ZMod p) W]
  (ρ : Representation ℤ D W)

/-- The enveloping algebra `Span ρ(D) ≤ End(W)`, the image of the group algebra, as an
`F_p`-subspace. -/
noncomputable def envSubP : Submodule (ZMod p) (Module.End ℤ W) where
  carrier := Set.range ρ.asAlgebraHom
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  zero_mem' := ⟨0, map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl⟩
    refine ⟨c.val • x, ?_⟩
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

variable {ρ}

theorem mem_envSubP {a : Module.End ℤ W} : a ∈ envSubP (p := p) ρ ↔ ∃ z, ρ.asAlgebraHom z = a :=
  Iff.rfl

theorem algHom_mem_envSubP (z : MonoidAlgebra ℤ D) : ρ.asAlgebraHom z ∈ envSubP (p := p) ρ :=
  ⟨z, rfl⟩

theorem mul_mem_envSubP {a : Module.End ℤ W} (ha : a ∈ envSubP (p := p) ρ)
    (z : MonoidAlgebra ℤ D) : a * ρ.asAlgebraHom z ∈ envSubP (p := p) ρ := by
  obtain ⟨y, rfl⟩ := ha
  exact ⟨y * z, map_mul _ _ _⟩

theorem asAlgebraHom_eq_sum {V : Type*} [AddCommGroup V] (σ : Representation ℤ D V)
    (z : MonoidAlgebra ℤ D) : σ.asAlgebraHom z = z.coeff.sum fun g k => k • σ g := by
  rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]

/-- An invariant subgroup is stable under the group algebra. -/
theorem asAlgebraHom_mem {V : Type*} [AddCommGroup V] (σ : Representation ℤ D V)
    {U : AddSubgroup V} (hU : IsInv σ U) (z : MonoidAlgebra ℤ D) {u : V} (hu : u ∈ U) :
    σ.asAlgebraHom z u ∈ U := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply]; exact U.add_mem hx hy
  | single g r =>
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
    exact U.zsmul_mem (hU g u hu) r

/-- An additive endomorphism of an `F_p`-space is `F_p`-linear. -/
theorem end_smul (a : Module.End ℤ W) (c : ZMod p) (w : W) : a (c • w) = c • a w :=
  ZMod.map_smul a c w

/-- An additive functional on a subgroup of an `F_p`-space extends to the whole space. -/
theorem exists_extend_addHom {U : Type} [AddCommGroup U] [Module (ZMod p) U] (U₀ : AddSubgroup U)
    (t : U →+ ZMod p) : ∃ t' : U →+ ZMod p, ∀ u ∈ U₀, t' u = t u := by
  let S := AddSubgroup.toZModSubmodule p U₀
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((t.toZModLinearMap p).comp S.subtype)
  exact ⟨g.toAddMonoidHom, fun u hu => LinearMap.congr_fun hg (⟨u, hu⟩ : S)⟩

/-- Every `F_p`-linear functional on `End(W)` is `a ↦ Σ_k b_k^*(a y_k)` for some `y ∈ W^m`, `b` a
basis of `W` and `b^*` its dual basis. -/
theorem exists_rep_functional {ι : Type} [Fintype ι] (b : Module.Basis ι (ZMod p) W)
    (T : Module.Dual (ZMod p) (Module.End ℤ W)) :
    ∃ y : ι → W, ∀ a : Module.End ℤ W, ∑ k, b.coord k (a (y k)) = T a := by
  -- the elementary endomorphisms `w ↦ b_l^*(w) b_k`
  let E : ι → ι → Module.End ℤ W := fun k l =>
    ((LinearMap.smulRight (b.coord l) (b k)).toAddMonoidHom).toIntLinearMap
  have hE : ∀ k l w, E k l w = b.coord l w • b k := fun _ _ _ => rfl
  refine ⟨fun k => ∑ l, T (E k l) • b l, fun a => ?_⟩
  -- `a = Σ_{k,l} b_k^*(a b_l) E_{kl}`
  have hexp : a = ∑ k, ∑ l, b.coord k (a (b l)) • E k l := by
    have hlin : ∀ f : Module.End ℤ W, ∀ w, f w = ∑ l, b.coord l w • f (b l) := by
      intro f w
      conv_lhs => rw [← b.sum_repr w]
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [end_smul]; rfl
    ext w
    rw [hlin a w, LinearMap.sum_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hE, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs => rw [← b.sum_repr (a (b l))]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]; rfl
  have lhs : ∑ k, b.coord k (a (∑ l, T (E k l) • b l)) =
      ∑ k, ∑ l, T (E k l) * b.coord k (a (b l)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [end_smul, map_smul, smul_eq_mul]
  rw [lhs]
  conv_rhs => rw [hexp]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]


/-- **`D(A)` as a quotient of a power of `W`** (`family:cogenerators`). For a finite `F_p[D]`-module
`W` with action `ρ` (over `ℤ`), there is an invariant `Cr ≤ W^m` such that `W^m / Cr ≅ D(A)`
(`A` the enveloping algebra) is injective over `A` and cogenerates the invariant subquotients
of `W`: for `x ∉ P`, `P` invariant, some map `W → W^m`, equivariant modulo `Cr` and sending `P`
into `Cr`, does not send `x` into `Cr`. The number of copies is `m = dim_{F_p} W` (recorded in wave
F1 for the size bound of `family:binary-images`). -/
theorem exists_dualReg_model_finrank [Module.Finite (ZMod p) W] :
    ∃ (m : ℕ) (Cr : AddSubgroup (Fin m → W)), m = Module.finrank (ZMod p) W ∧
      IsAInjective ρ (piRep (Fin m) ρ) ⊤ Cr ∧
      ∀ P : AddSubgroup W, IsInv ρ P → ∀ x, x ∉ P → ∃ f : W →+ (Fin m → W),
        (∀ y ∈ P, f y ∈ Cr) ∧ (∀ g y, f (ρ g y) - piRep (Fin m) ρ g (f y) ∈ Cr) ∧ f x ∉ Cr := by
  set A := envSubP (p := p) ρ
  set b := Module.finBasis (ZMod p) W
  set m := Module.finrank (ZMod p) W
  -- `Ψ(y)(a) = Σ_k b_k^*(a y_k)`
  let Ψ : (Fin m → W) →ₗ[ZMod p] Module.Dual (ZMod p) A :=
    LinearMap.mk₂ (ZMod p) (fun y a => ∑ k, b.coord k ((a : Module.End ℤ W) (y k)))
      (fun y y' a => by simp [Finset.sum_add_distrib])
      (fun c y a => by simp [end_smul, Finset.mul_sum])
      (fun y a a' => by simp [Finset.sum_add_distrib])
      (fun c y a => by simp [Finset.mul_sum])
  have hΨ : ∀ y a, Ψ y a = ∑ k, b.coord k ((a : Module.End ℤ W) (y k)) := fun _ _ => rfl
  have hsurj : LinearMap.range Ψ = ⊤ := by
    rw [eq_top_iff]
    intro T _
    obtain ⟨Tb, hTb⟩ := LinearMap.exists_extend T
    obtain ⟨y, hy⟩ := exists_rep_functional b Tb
    refine ⟨y, LinearMap.ext fun a => ?_⟩
    rw [hΨ]
    exact (hy (a : Module.End ℤ W)).trans (LinearMap.congr_fun hTb a)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective Ψ hsurj
  have hΨs : ∀ T, Ψ (s T) = T := fun T => LinearMap.congr_fun hs T
  -- elements of `A` and right multiplication
  have h1 : (1 : Module.End ℤ W) ∈ A := ⟨1, map_one _⟩
  let rmul : MonoidAlgebra ℤ D → A → A := fun z a => ⟨a * ρ.asAlgebraHom z, mul_mem_envSubP a.2 z⟩
  have hequiv : ∀ g y a, Ψ (piRep (Fin m) ρ g y) a = Ψ y (rmul (MonoidAlgebra.single g 1) a) := by
    intro g y a
    simp only [hΨ, rmul, Representation.asAlgebraHom_single_one, piRep_apply, mul_apply_eq_comp]
  have hmemker : ∀ v : Fin m → W, v ∈ (LinearMap.ker Ψ).toAddSubgroup ↔ Ψ v = 0 :=
    fun v => LinearMap.mem_ker
  refine ⟨m, (LinearMap.ker Ψ).toAddSubgroup, rfl, ?_, ?_⟩
  · -- injectivity
    intro U _ σ hσ U₀ hU₀ f _ hfeq
    have hrel : ∀ z : MonoidAlgebra ℤ D, ρ.asAlgebraHom z = 0 → σ.asAlgebraHom z = 0 := by
      intro z hz
      rw [asAlgebraHom_eq_sum] at hz ⊢
      exact hσ z.coeff hz
    have hU : ∀ u : U, p • u = 0 := by
      have hp : ρ.asAlgebraHom ((p : ℕ) • (1 : MonoidAlgebra ℤ D)) = 0 := by
        ext w
        rw [map_nsmul, map_one, LinearMap.smul_apply, one_apply_eq_self, LinearMap.zero_apply,
          ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
      intro u
      have := LinearMap.congr_fun (hrel _ hp) u
      rwa [map_nsmul, map_one, LinearMap.smul_apply, one_apply_eq_self] at this
    -- the action of `A` on `U`
    let act : A → Module.End ℤ U := fun a => σ.asAlgebraHom (Classical.choose a.2)
    have hact : ∀ (a : A) z, ρ.asAlgebraHom z = a → act a = σ.asAlgebraHom z := by
      intro a z hz
      have hc : ρ.asAlgebraHom (Classical.choose a.2) = a := Classical.choose_spec a.2
      have : σ.asAlgebraHom (Classical.choose a.2 - z) = 0 :=
        hrel _ (by rw [map_sub, hc, hz, sub_self])
      rw [map_sub, sub_eq_zero] at this
      exact this
    have hactmem : ∀ (a : A) u, u ∈ U₀ → act a u ∈ U₀ := fun a u hu =>
      asAlgebraHom_mem σ hU₀ _ hu
    -- `Ψ(f(z u)) = Ψ(f u)(· z)` on `U₀`
    have hfz : ∀ z : MonoidAlgebra ℤ D, ∀ u ∈ U₀, ∀ a : A,
        Ψ (f (σ.asAlgebraHom z u)) a = Ψ (f u) (rmul z a) := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero =>
        intro u _ a
        have : rmul 0 a = 0 := Subtype.ext (by simp [rmul])
        simp [this]
      | add x y hx hy =>
        intro u hu a
        have : rmul (x + y) a = rmul x a + rmul y a := Subtype.ext (by simp [rmul, mul_add])
        rw [map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, hx u hu,
          hy u hu, this, map_add]
      | single g r =>
        intro u hu a
        have hg : Ψ (f (σ g u)) = Ψ (piRep (Fin m) ρ g (f u)) := by
          have := (hmemker _).1 (hfeq g u hu)
          rwa [map_sub, sub_eq_zero] at this
        have : rmul (MonoidAlgebra.single g r) a = r • rmul (MonoidAlgebra.single g 1) a := by
          apply Subtype.ext
          show (a : Module.End ℤ W) * ρ.asAlgebraHom (MonoidAlgebra.single g r) =
            r • ((a : Module.End ℤ W) * ρ.asAlgebraHom (MonoidAlgebra.single g 1))
          rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single, one_smul,
            mul_smul_comm]
        rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_zsmul, map_zsmul,
          LinearMap.smul_apply, hg, hequiv, this, map_zsmul]
    -- the functional `u ↦ Ψ(f u)(1)` on `U₀`, extended to `U`
    let ev1 : Module.Dual (ZMod p) A →+ ZMod p :=
      { toFun := fun T => T ⟨1, h1⟩, map_zero' := rfl, map_add' := fun _ _ => rfl }
    obtain ⟨lam, hlamU⟩ := @exists_extend_addHom p _ U _ (AddCommGroup.zmodModule hU) U₀
      (ev1.comp (Ψ.toAddMonoidHom.comp f))
    -- `h'(u)(a) = λ(a u)`
    have hact_add : ∀ a a' : A, act (a + a') = act a + act a' := by
      intro a a'
      obtain ⟨z, hz⟩ := a.2
      obtain ⟨z', hz'⟩ := a'.2
      rw [hact a z hz, hact a' z' hz', hact (a + a') (z + z') (by rw [map_add, hz, hz']; rfl),
        map_add]
    have hact_smul : ∀ (c : ZMod p) (a : A), act (c • a) = c.val • act a := by
      intro c a
      obtain ⟨z, hz⟩ := a.2
      rw [hact a z hz, hact (c • a) (c.val • z) (by
        rw [map_nsmul, hz, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]; rfl),
        map_nsmul]
    let h' : U →+ Module.Dual (ZMod p) A :=
      { toFun := fun u =>
          { toFun := fun a => lam (act a u)
            map_add' := fun a a' => by rw [hact_add, LinearMap.add_apply, map_add]
            map_smul' := fun c a => by
              rw [hact_smul, LinearMap.smul_apply, map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
                ZMod.natCast_zmod_val]; rfl }
        map_zero' := by ext a; simp
        map_add' := fun u u' => by ext a; simp }
    have hh' : ∀ u a, h' u a = lam (act a u) := fun _ _ => rfl
    refine ⟨s.toAddMonoidHom.comp h', fun _ => AddSubgroup.mem_top _, fun g u => ?_,
      fun u hu => ?_⟩
    · rw [hmemker, map_sub]
      simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply]
      rw [sub_eq_zero]
      refine LinearMap.ext fun a => ?_
      rw [hequiv, hΨs, hΨs, hh', hh']
      congr 1
      obtain ⟨z, hz⟩ := a.2
      rw [hact a z hz, hact (rmul (MonoidAlgebra.single g 1) a) (z * MonoidAlgebra.single g 1)
        (by simp [rmul, hz]), map_mul, mul_apply_eq_comp,
        Representation.asAlgebraHom_single_one]
    · rw [hmemker, map_sub]
      simp only [AddMonoidHom.coe_comp, LinearMap.toAddMonoidHom_coe, Function.comp_apply]
      rw [sub_eq_zero, hΨs]
      refine LinearMap.ext fun a => ?_
      obtain ⟨z, hz⟩ := a.2
      rw [hh', hlamU _ (hactmem a u hu), hact a z hz]
      change Ψ (f (σ.asAlgebraHom z u)) ⟨1, h1⟩ = _
      rw [hfz z u hu]
      congr 1
      exact Subtype.ext (by simp [rmul, hz])
  · -- cogeneration
    intro P hP x hx
    obtain ⟨ℓ, hℓx, hℓP⟩ := Submodule.exists_le_ker_of_notMem
      (p := AddSubgroup.toZModSubmodule p P) (v := x) hx
    let h : W →ₗ[ZMod p] Module.Dual (ZMod p) A :=
      LinearMap.mk₂ (ZMod p) (fun y a => ℓ ((a : Module.End ℤ W) y))
        (fun y y' a => by simp)
        (fun c y a => by simp [end_smul])
        (fun y a a' => by simp)
        (fun c y a => by simp)
    have hh : ∀ y a, h y a = ℓ ((a : Module.End ℤ W) y) := fun _ _ => rfl
    refine ⟨(s ∘ₗ h).toAddMonoidHom, fun y hy => ?_, fun g y => ?_, fun hmem => ?_⟩
    · rw [hmemker]
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply, hΨs]
      refine LinearMap.ext fun a => ?_
      rw [hh, LinearMap.zero_apply]
      obtain ⟨z, hz⟩ := a.2
      rw [← hz]
      exact hℓP (asAlgebraHom_mem ρ hP z hy)
    · rw [hmemker, map_sub]
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply]
      rw [sub_eq_zero]
      refine LinearMap.ext fun a => ?_
      rw [hequiv, hΨs, hΨs, hh, hh]
      simp [rmul]
    · rw [hmemker] at hmem
      simp only [LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Function.comp_apply,
        hΨs] at hmem
      have := LinearMap.congr_fun hmem ⟨1, h1⟩
      rw [hh] at this
      exact hℓx (by simpa using this)

/-- **`D(A)` as a quotient of a power of `W`** (`family:cogenerators`): `exists_dualReg_model_finrank`
without the number of copies `m = dim_{F_p} W`. -/
theorem exists_dualReg_model [Module.Finite (ZMod p) W] :
    ∃ (m : ℕ) (Cr : AddSubgroup (Fin m → W)), IsAInjective ρ (piRep (Fin m) ρ) ⊤ Cr ∧
      ∀ P : AddSubgroup W, IsInv ρ P → ∀ x, x ∉ P → ∃ f : W →+ (Fin m → W),
        (∀ y ∈ P, f y ∈ Cr) ∧ (∀ g y, f (ρ g y) - piRep (Fin m) ρ g (f y) ∈ Cr) ∧ f x ∉ Cr :=
  let ⟨m, Cr, _, h⟩ := exists_dualReg_model_finrank (p := p) (ρ := ρ)
  ⟨m, Cr, h⟩

end DualReg

end GroupIso.Classical.P6bC2Img
