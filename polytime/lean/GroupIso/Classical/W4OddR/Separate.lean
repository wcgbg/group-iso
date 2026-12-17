import GroupIso.Cited.Structural.SteinbergLectures
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Separating an absolutely irreducible summand from a simple subquotient

A helper for `chain_injectives_injective` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`): the
two-sided Chinese remainder step of `family:odd-image` ("composition-disjoint nontrivial simple
types separate ... the sum of their annihilator ideals is the whole algebra"), for one
absolutely irreducible submodule `S` and one absolutely irreducible subquotient `N/P` of
different dimensions over the defining field `K`.

* `exists_spread`: if the enveloping algebra `A = Span_K ρ(G)` induces every `K`-linear map of
  `N/P` (`Cited.IsAbsIrredSubquot`), and `t` acts nontrivially on `N/P`, then a sum
  `Σ_k a_k t b_k` (`a_k, b_k ∈ A`) acts as the identity on `N/P`: rank-one operators spread over
  a full matrix algebra.
* `exists_sep`: if `S` and `N/P` are absolutely irreducible of different dimensions, some
  `a ∈ A` is the identity on `S` and kills `N/P` (`a N ≤ P`). Otherwise the kernels of the
  restrictions `A → End_K(S)` and `A → End_K(N/P)` coincide (both are onto), so
  `(dim S)² = (dim N/P)²`.

All proved, without cited axioms.
-/

namespace GroupIso.Classical.W4OddR

open GroupIso.Classical

variable {K G W : Type*} [Field K] [Group G] [AddCommGroup W] [Module K W]

theorem envAlg_mul_mem {ρ : Representation K G W} {a b : Module.End K W} (ha : a ∈ envAlg ρ)
    (hb : b ∈ envAlg ρ) : a * b ∈ envAlg ρ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hx
      obtain ⟨h, rfl⟩ := hy
      exact Submodule.subset_span ⟨g * h, map_mul ρ g h⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

theorem one_mem_envAlg (ρ : Representation K G W) : (1 : Module.End K W) ∈ envAlg ρ :=
  Submodule.subset_span ⟨1, map_one ρ⟩

/-- An invariant subspace is invariant under the enveloping algebra. -/
theorem envAlg_apply_mem {ρ : Representation K G W} {U : Submodule K W}
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) {a : Module.End K W} (ha : a ∈ envAlg ρ) {x : W}
    (hx : x ∈ U) : a x ∈ U := by
  induction ha using Submodule.span_induction with
  | mem y hy => obtain ⟨g, rfl⟩ := hy; exact hU g x hx
  | zero => simp
  | add y z _ _ hy hz => rw [LinearMap.add_apply]; exact add_mem hy hz
  | smul c y _ hy => rw [LinearMap.smul_apply]; exact U.smul_mem c hy

theorem sum_mul_mem {ρ : Representation K G W} {m : ℕ} {a b : Fin m → Module.End K W}
    (ha : ∀ k, a k ∈ envAlg ρ) (hb : ∀ k, b k ∈ envAlg ρ) {t : Module.End K W}
    (ht : t ∈ envAlg ρ) : (∑ k, a k * t * b k) ∈ envAlg ρ :=
  sum_mem fun k _ => envAlg_mul_mem (envAlg_mul_mem (ha k) ht) (hb k)

/-- **Spreading over a full matrix algebra.** If `Span_K ρ(G)` induces every `K`-linear map of
the subquotient `N/P`, and `t` (preserving `N` and `P`) moves some `x₀ ∈ N` outside `P`, then some
`Σ_k a_k t b_k` with `a_k, b_k ∈ Span_K ρ(G)` is the identity on `N/P`: with a basis `(c_k)` of
`N/P`, coordinates `f_k` and a functional `ψ` killing `P` with `ψ(t x₀) = 1`, take `b_k ≡ f_k(·) x₀`
and `a_k ≡ ψ(·) c_k`. -/
theorem exists_spread [FiniteDimensional K W] {ρ : Representation K G W} {N P : Submodule K W}
    (hH : Cited.IsAbsIrredSubquot ρ N P) {t : Module.End K W} (htN : ∀ x ∈ N, t x ∈ N)
    (htP : ∀ x ∈ P, t x ∈ P) {x₀ : W} (hx₀ : x₀ ∈ N) (htx₀ : t x₀ ∉ P) :
    ∃ (m : ℕ) (a b : Fin m → Module.End K W), (∀ k, a k ∈ envAlg ρ) ∧ (∀ k, b k ∈ envAlg ρ) ∧
      ∀ x ∈ N, (∑ k, a k * t * b k) x - x ∈ P := by
  classical
  obtain ⟨hlt, -, hPinv, hB⟩ := hH
  set P' : Submodule K N := P.comap N.subtype
  obtain ⟨q, hq⟩ := LinearMap.exists_extend P'.mkQ
  have hqx : ∀ x (hx : x ∈ N), q x = P'.mkQ ⟨x, hx⟩ := fun x hx =>
    LinearMap.congr_fun hq ⟨x, hx⟩
  have hqP : ∀ x ∈ P, q x = 0 := fun x hx => by
    rw [hqx x (hlt.le hx), Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hx
  obtain ⟨σ, hσ⟩ := P'.mkQ.exists_rightInverse_of_surjective P'.range_mkQ
  have hσx : ∀ z, P'.mkQ (σ z) = z := fun z => LinearMap.congr_fun hσ z
  let bH := Module.finBasis K (N ⧸ P')
  let c : Fin (Module.finrank K (N ⧸ P')) → W := fun k => (σ (bH k) : W)
  have hcN : ∀ k, c k ∈ N := fun k => (σ (bH k)).2
  let f : Fin (Module.finrank K (N ⧸ P')) → (W →ₗ[K] K) := fun k => (bH.coord k).comp q
  have hfP : ∀ k, ∀ x ∈ P, f k x = 0 := fun k x hx => by
    simp [f, hqP x hx]
  -- the functional `ψ`
  obtain ⟨ψ₀, hψ₀, hPψ₀⟩ := Submodule.exists_le_ker_of_notMem htx₀
  let ψ : W →ₗ[K] K := (ψ₀ (t x₀))⁻¹ • ψ₀
  have hψ1 : ψ (t x₀) = 1 := by simp [ψ, inv_mul_cancel₀ hψ₀]
  have hψP : ∀ x ∈ P, ψ x = 0 := fun x hx => by
    have : ψ₀ x = 0 := hPψ₀ hx
    simp [ψ, this]
  -- the two families of operators
  let gk : Fin (Module.finrank K (N ⧸ P')) → Module.End K W := fun k => (f k).smulRight x₀
  let hk : Fin (Module.finrank K (N ⧸ P')) → Module.End K W := fun k => ψ.smulRight (c k)
  have hb : ∀ k, ∃ b ∈ envAlg ρ, ∀ x ∈ N, b x - gk k x ∈ P := fun k =>
    hB (gk k) (fun x _ => N.smul_mem _ hx₀) (fun x hx => by
      simp only [gk, LinearMap.smulRight_apply, hfP k x hx, zero_smul]; exact zero_mem _)
  have ha : ∀ k, ∃ a ∈ envAlg ρ, ∀ x ∈ N, a x - hk k x ∈ P := fun k =>
    hB (hk k) (fun x _ => N.smul_mem _ (hcN k)) (fun x hx => by
      simp only [hk, LinearMap.smulRight_apply, hψP x hx, zero_smul]; exact zero_mem _)
  choose b hbA hbx using hb
  choose a haA hax using ha
  refine ⟨_, a, b, haA, hbA, fun x hx => ?_⟩
  -- each term is `f_k(x) c_k` modulo `P`
  have hterm : ∀ k, (a k * t * b k) x - f k x • c k ∈ P := by
    intro k
    have h1 : b k x = f k x • x₀ + (b k x - gk k x) := by
      simp [gk]
    have h2 : a k (t x₀) = c k + (a k (t x₀) - hk k (t x₀)) := by
      simp [hk, hψ1]
    have hp1 : b k x - gk k x ∈ P := hbx k x hx
    have hp2 : a k (t x₀) - hk k (t x₀) ∈ P := hax k _ (htN x₀ hx₀)
    have e : (a k * t * b k) x = f k x • a k (t x₀) + a k (t (b k x - gk k x)) := by
      simp only [mul_apply_eq_comp]
      conv_lhs => rw [h1]
      rw [map_add, map_smul, map_add, map_smul]
    rw [e, h2, smul_add, add_assoc, add_sub_cancel_left]
    exact add_mem (P.smul_mem _ hp2) (envAlg_apply_mem hPinv (haA k) (htP _ hp1))
  -- and `Σ_k f_k(x) c_k ≡ x`
  have hsum : (∑ k, f k x • c k) - x ∈ P := by
    have hmem : (∑ k, f k x • σ (bH k)) - ⟨x, hx⟩ ∈ P' := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
      change P'.mkQ (∑ k, f k x • σ (bH k)) - P'.mkQ ⟨x, hx⟩ = 0
      rw [map_sum]
      simp only [map_smul, hσx, f, LinearMap.comp_apply, hqx x hx, Module.Basis.coord_apply]
      rw [Module.Basis.sum_repr, sub_self]
    have := Submodule.mem_comap.1 hmem
    simpa [c] using this
  have e : (∑ k, a k * t * b k) x - x =
      (∑ k, ((a k * t * b k) x - f k x • c k)) + ((∑ k, f k x • c k) - x) := by
    rw [LinearMap.sum_apply, Finset.sum_sub_distrib]
    abel
  rw [e]
  exact add_mem (sum_mem fun k _ => hterm k) hsum

/-- **Separation of an absolutely irreducible submodule from a simple subquotient of another
dimension** (the two-sided Chinese remainder theorem of `family:odd-image`). If `S` and `N/P` are
absolutely irreducible (`Span_K ρ(G)` induces every `K`-linear map of each) and
`dim S ≠ dim N/P`, some element of `Span_K ρ(G)` is the identity on `S` and maps `N` into `P`. -/
theorem exists_sep [FiniteDimensional K W] {ρ : Representation K G W} {S N P : Submodule K W}
    (hS : Cited.IsAbsIrredSubquot ρ S ⊥) (hH : Cited.IsAbsIrredSubquot ρ N P)
    (hdim : Module.finrank K S + Module.finrank K P ≠ Module.finrank K N) :
    ∃ a ∈ envAlg ρ, (∀ x ∈ N, a x ∈ P) ∧ ∀ x ∈ S, a x = x := by
  classical
  by_contra hno
  have hno' : ∀ a ∈ envAlg ρ, (∀ x ∈ N, a x ∈ P) → ∃ x ∈ S, a x ≠ x := by
    intro a ha hN
    by_contra h
    push Not at h
    exact hno ⟨a, ha, hN, h⟩
  have hSinv := hS.2.1
  have hNinv := hH.2.1
  have hPinv := hH.2.2.1
  have hPN : P ≤ N := hH.1.le
  -- Step 1: an element killing `N/P` kills `S`
  have h1 : ∀ t ∈ envAlg ρ, (∀ x ∈ N, t x ∈ P) → ∀ x ∈ S, t x = 0 := by
    intro t ht htNP
    by_contra hx
    push Not at hx
    obtain ⟨x₀, hx₀, htx₀⟩ := hx
    obtain ⟨m, a, b, ha, hb, hab⟩ := exists_spread hS (fun x hx => envAlg_apply_mem hSinv ht hx)
      (fun x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]) hx₀
      (by rwa [Submodule.mem_bot])
    obtain ⟨x, hxS, hux⟩ := hno' _ (sum_mul_mem ha hb ht) (fun x hx => by
      rw [LinearMap.sum_apply]
      exact sum_mem fun k _ => envAlg_apply_mem hPinv (ha k)
        (htNP _ (envAlg_apply_mem hNinv (hb k) hx)))
    exact hux (sub_eq_zero.1 ((Submodule.mem_bot K).1 (hab x hxS)))
  -- Step 2: an element killing `S` kills `N/P`
  have h2 : ∀ t ∈ envAlg ρ, (∀ x ∈ S, t x = 0) → ∀ x ∈ N, t x ∈ P := by
    intro t ht htS
    by_contra hx
    push Not at hx
    obtain ⟨x₀, hx₀, htx₀⟩ := hx
    obtain ⟨m, a, b, ha, hb, hab⟩ := exists_spread hH (fun x hx => envAlg_apply_mem hNinv ht hx)
      (fun x hx => envAlg_apply_mem hPinv ht hx) hx₀ htx₀
    set u := ∑ k, a k * t * b k
    have hu : u ∈ envAlg ρ := sum_mul_mem ha hb ht
    have huS : ∀ x ∈ S, u x = 0 := fun x hx => by
      simp only [u, LinearMap.sum_apply, mul_apply_eq_comp,
        htS _ (envAlg_apply_mem hSinv (hb _) hx), map_zero, Finset.sum_const_zero]
    obtain ⟨x, hxS, hx⟩ := hno' (1 - u) (sub_mem (one_mem_envAlg ρ) hu) (fun x hx => by
      have := neg_mem (hab x hx)
      rwa [neg_sub] at this)
    apply hx
    rw [LinearMap.sub_apply, huS x hxS, sub_zero, one_apply_eq_self]
  -- the two restriction maps
  set A := envAlg ρ
  set P' : Submodule K N := P.comap N.subtype
  let rS : A →ₗ[K] Module.End K S :=
    { toFun := fun a => (a : Module.End K W).restrict fun x hx => envAlg_apply_mem hSinv a.2 hx
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  have hrS : ∀ (a : A) (x : S), (rS a x : W) = (a : Module.End K W) x := fun _ _ => rfl
  let resN : A → Module.End K N := fun a =>
    (a : Module.End K W).restrict fun x hx => envAlg_apply_mem hNinv a.2 hx
  have hresP : ∀ a : A, P' ≤ P'.comap (resN a) := fun a x hx => by
    simp only [Submodule.mem_comap] at hx ⊢
    exact envAlg_apply_mem hPinv a.2 hx
  let rH : A →ₗ[K] Module.End K (N ⧸ P') :=
    { toFun := fun a => P'.mapQ P' (resN a) (hresP a)
      map_add' := fun a b => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
        simp only [LinearMap.comp_apply, LinearMap.add_apply, Submodule.mkQ_apply,
          Submodule.mapQ_apply]
        rw [← Submodule.Quotient.mk_add]
        congr 1
      map_smul' := fun c a => by
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, Submodule.mkQ_apply,
          Submodule.mapQ_apply, RingHom.id_apply]
        rw [← Submodule.Quotient.mk_smul]
        congr 1 }
  have hrH : ∀ (a : A) (x : N), rH a (P'.mkQ x) =
      P'.mkQ ⟨(a : Module.End K W) x, envAlg_apply_mem hNinv a.2 x.2⟩ := fun _ _ => rfl
  -- both are onto
  have hrS_surj : LinearMap.range rS = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ψ => ?_
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (S.subtype ∘ₗ ψ)
    have hφx : ∀ x (hx : x ∈ S), φ x = ψ ⟨x, hx⟩ := fun x hx => LinearMap.congr_fun hφ ⟨x, hx⟩
    obtain ⟨a, ha, hax⟩ := hS.2.2.2 φ (fun x hx => by rw [hφx x hx]; exact (ψ _).2)
      (fun x hx => by rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero])
    refine ⟨⟨a, ha⟩, LinearMap.ext fun x => Subtype.ext ?_⟩
    rw [hrS, ← hφx x x.2]
    exact sub_eq_zero.1 ((Submodule.mem_bot K).1 (hax x x.2))
  have hrH_surj : LinearMap.range rH = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ψ => ?_
    obtain ⟨σ, hσ⟩ := P'.mkQ.exists_rightInverse_of_surjective P'.range_mkQ
    have hσx : ∀ z, P'.mkQ (σ z) = z := fun z => LinearMap.congr_fun hσ z
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (N.subtype ∘ₗ σ ∘ₗ ψ ∘ₗ P'.mkQ)
    have hφx : ∀ x (hx : x ∈ N), φ x = σ (ψ (P'.mkQ ⟨x, hx⟩)) := fun x hx =>
      LinearMap.congr_fun hφ ⟨x, hx⟩
    obtain ⟨a, ha, hax⟩ := hH.2.2.2 φ (fun x hx => by rw [hφx x hx]; exact (σ _).2)
      (fun x hx => by
        rw [hφx x (hPN hx), show P'.mkQ ⟨x, hPN hx⟩ = 0 from
          (Submodule.Quotient.mk_eq_zero _).2 hx, map_zero, map_zero]
        exact zero_mem _)
    refine ⟨⟨a, ha⟩, Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)⟩
    simp only [LinearMap.comp_apply]
    rw [hrH]
    have hd : (⟨a x, envAlg_apply_mem hNinv ha x.2⟩ : N) - σ (ψ (P'.mkQ x)) ∈ P' := by
      rw [Submodule.mem_comap]
      have := hax x x.2
      rw [hφx x x.2] at this
      simpa using this
    rw [← hσx (ψ (P'.mkQ x)), ← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2 hd
  -- the kernels coincide
  have hker : LinearMap.ker rS = LinearMap.ker rH := by
    ext a
    simp only [LinearMap.mem_ker]
    constructor
    · intro h
      have hS0 : ∀ x ∈ S, (a : Module.End K W) x = 0 := fun x hx => by
        have := congrArg (fun f => (f ⟨x, hx⟩ : W)) h
        simpa [hrS] using this
      have hN := h2 a a.2 hS0
      refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
      rw [LinearMap.comp_apply, hrH]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hN x x.2)
    · intro h
      have hN : ∀ x ∈ N, (a : Module.End K W) x ∈ P := fun x hx => by
        have := congrArg (fun f => f (P'.mkQ ⟨x, hx⟩)) h
        rw [hrH, LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
        exact this
      have h0 := h1 a a.2 hN
      ext x
      simp [hrS, h0 x x.2]
  have e1 := LinearMap.finrank_range_add_finrank_ker rS
  have e2 := LinearMap.finrank_range_add_finrank_ker rH
  rw [hrS_surj, finrank_top, Module.finrank_linearMap] at e1
  rw [hrH_surj, finrank_top, Module.finrank_linearMap, ← hker] at e2
  have hsq : Module.finrank K S * Module.finrank K S =
      Module.finrank K (N ⧸ P') * Module.finrank K (N ⧸ P') := by omega
  have hs := Nat.mul_self_inj.1 hsq
  have e3 := Submodule.finrank_quotient_add_finrank P'
  have e4 : Module.finrank K P' = Module.finrank K P :=
    (Submodule.comapSubtypeEquivOfLe hPN).finrank_eq
  omega

end GroupIso.Classical.W4OddR
