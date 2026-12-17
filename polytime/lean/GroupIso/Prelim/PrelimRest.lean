import GroupIso.Prelim.AffineCocycle
import GroupIso.Prelim.QTMT
import GroupIso.Cited.Algorithmic.Ron90
import GroupIso.Cited.Algorithmic.Sims71
import GroupIso.Cited.Algorithmic.KantorLuks90
import GroupIso.GroupIsoSec.AddKer.Inst
import GroupIso.GroupIsoSec.AddKer.Spec
import GroupIso.F1Prelim.AddKerFull
import GroupIso.F1Prelim.SpanClosure
import GroupIso.F1Prelim.TKSpec
import GroupIso.F1Prelim.TKPoly
import Mathlib

/-!
# Remaining preliminaries of §3

* `def:enveloping-algebra`: `envAlg`, `envAlg_eq_adjoin`,
  `invariant_iff_envAlg`.
* `struct:permutation-operations`: cited. The permutation-group tasks
  (i)–(vi) are the axioms `GroupIso.Cited.sims71_*` (`Cited/Algorithmic/Sims71.lean`), the
  quotient-group tasks (i)–(viii) the axioms `GroupIso.Cited.kl90_*`
  (`Cited/Algorithmic/KantorLuks90.lean`), with straight-line programs from `Repr/SLP.lean`.
* `struct:additive-kernel`: `AddKerInst` (`GroupIsoSec/AddKer/Inst.lean`),
  `struct_additive_kernel`, proved from the normal closure of
  `struct:permutation-operations` (`GroupIsoSec/AddKer/`). The whole statement, with `p` and the
  vector entries in binary (time polynomial in `|X|, |S|, m, log p`) and the straight-line
  programs in `S`, is `struct_additive_kernel_full` (`GroupIso/F1Prelim/AddKerFull.lean`).
* `struct:algebra`: cited, `GroupIso.Cited.ron90_radical` and
  `GroupIso.Cited.ron90_unitGenerators`; `struct_algebra` collects them. The quotient map `π` is
  the axiom `GroupIso.Cited.ron90_quotient`. The last sentence (matrix-span closure, `struct:algebra`) is `struct_algebra_span_closure` (proved, `GroupIso/F1Prelim/SpanClosure.lean`).
* `transport:translation-kernel` (Appendix A, `app:preliminary-translation-kernel`), the reconstruction
  step: `translationKernel_reconstruct`. Its first three claims are proved in
  `GroupIso/Prelim/AffineCocycle.lean`. The algorithmic claim is
  `transport_translation_kernel_alg` (`GroupIso/F1Prelim/TK*.lean`).
* `struct:flag-translations` (Appendix A, `app:preliminary-flag-translations`): the filtration of a flag
  kernel, `flagFilt_*`, and `struct_flag_translations` (`E` is an `F_p[G/R]`-module; the graded
  pieces of `R` embed equivariantly in `I^k / I^{k+1}`). The composition-factor clause in the
  paper's form (every composition factor of `E` occurs among those of
  `⊕_a ⊕_{i<j} Hom(X_{a,j}, X_{a,i})`) is `struct_flag_translations_factors` and
  `struct_flag_translations_factors_kerGr` (`GroupIsoSec/FlagFactors.lean`).
-/

namespace GroupIso.GroupIsoSec

open Turing.MultiTapeTM

/-! ## The enveloping algebra (`def:enveloping-algebra`) -/

section Enveloping

variable {k G U : Type*} [CommRing k] [Monoid G] [AddCommGroup U] [Module k U]

/-- **`def:enveloping-algebra`**. The enveloping algebra
`A_ρ = Span_k {ρ(g) : g ∈ G} ≤ End_k(U)`. -/
def envAlg (ρ : Representation k G U) : Submodule k (Module.End k U) :=
  Submodule.span k (Set.range ρ)

/-- `A_ρ` is the smallest unital subalgebra of `End_k(U)` containing `ρ(G)`. -/
theorem envAlg_eq_adjoin (ρ : Representation k G U) :
    envAlg ρ = Subalgebra.toSubmodule (Algebra.adjoin k (Set.range ρ)) := by
  rw [Algebra.adjoin_eq_span, envAlg]
  congr 1
  have : Submonoid.closure (Set.range ρ) = MonoidHom.mrange ρ := by
    rw [MonoidHom.mrange_eq_map, ← Submonoid.closure_univ, MonoidHom.map_mclosure,
      Set.image_univ]
  rw [this]
  rfl

/-- A subspace is `G`-invariant exactly when it is invariant under `A_ρ` (`def:enveloping-algebra`). -/
theorem invariant_iff_envAlg (ρ : Representation k G U) (W : Submodule k U) :
    (∀ g, ∀ x ∈ W, ρ g x ∈ W) ↔ ∀ f ∈ envAlg ρ, ∀ x ∈ W, f x ∈ W := by
  constructor
  · intro h f hf x hx
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨g, rfl⟩ := hf; exact h g x hx
    | zero => simp
    | add f f' _ _ hf hf' => simpa using add_mem hf hf'
    | smul a f _ hf => simpa using W.smul_mem a hf
  · intro h g x hx
    exact h (ρ g) (Submodule.subset_span ⟨g, rfl⟩) x hx

end Enveloping

/-! ## Kernels of additive homomorphisms (`struct:additive-kernel`) -/

/-- **`struct:additive-kernel`**. A basis of `η(H)`, lifts of its vectors and
generators of `ker η` are computable in polynomial time (from [Luks92, Lemma 4.2], Gaussian
elimination and normal closure). This form writes `p` and the vector entries in unary and returns
no straight-line programs; the whole statement is `struct_additive_kernel_full`.

The algorithm is `AddKer.addKerAlg` (`GroupIsoSec/AddKer/Alg.lean`), with the normal closure of
`GroupIso.Cited.sims71_normalClosure`; correctness is `AddKer.addKerAlg_spec`
(`GroupIsoSec/AddKer/Spec.lean`), from the presentation identity `AddKer.ker_le_of_relators`. -/
theorem struct_additive_kernel : ∃ alg : AddKerInst → AddKerInst.Out,
    ComputableInPolyTime alg AddKerInst.enc AddKerInst.encOut ∧
      ∀ I : AddKerInst, I.Valid → I.Spec (alg I) := by
  obtain ⟨nc, hncP, hnc⟩ := GroupIso.Cited.sims71_normalClosure
  exact ⟨AddKer.addKerAlg nc, AddKer.addKerAlg_polyTime hncP,
    fun I hI => AddKer.addKerAlg_spec hnc I hI⟩

/-- **`struct:additive-kernel`**, the whole statement. Let `H = ⟨S⟩ ≤ Sym(X)`,
`B = F_p^m`, and let `η : S → B` extend to a homomorphism `H → (B, +)`. A basis `b_i` of `η(H)`,
lifts `h_i ∈ H` with `η(h_i) = b_i`, and generators of `ker η` are computable deterministically in
time polynomial in `|X|, |S|, m` and `log p`, together with straight-line programs in `S` for the
lifts and the kernel generators.

The input encoding `F1Prelim.encAddKerBin` writes `p` and the entries of the values `η(s)` in
binary (`|X|`, the permutations and `m` in unary), so its length is polynomial in
`|X|, |S|, m, log p`; the output is `AddKerInst.Spec` with the two programs
(`F1Prelim.SpecFull`). The proof: if all values vanish the answer is trivial; otherwise `η(H)` is
a nontrivial `p`-group quotient of `H ≤ Sym(X)`, so `p ≤ |X|` (`F1Prelim.prime_le_degree`), and
the unary algorithm runs within the bound (`F1Prelim.addKerFull`). The programs come from the
generators (lifts) and from the normal closure (`GroupIso.Cited.sims71_normalClosure`). -/
theorem struct_additive_kernel_full : ∃ alg : AddKerInst → F1Prelim.OutFull,
    ComputableInPolyTime alg F1Prelim.encAddKerBin F1Prelim.encOutFull ∧
      ∀ I : AddKerInst, I.Valid → F1Prelim.SpecFull I (alg I) := by
  obtain ⟨nc, hncP, hnc⟩ := GroupIso.Cited.sims71_normalClosure
  exact ⟨F1Prelim.addKerFull nc, F1Prelim.addKerFull_polyTime hncP,
    fun I hI => F1Prelim.addKerFull_spec hnc I hI⟩

/-- **`struct:algebra`**, the formalized parts: a basis of the radical of a
matrix algebra over `F_p`, and generators of its unit group, deterministically (cited). -/
theorem struct_algebra :
    (∃ alg : AlgInst → List FMat,
      ComputableInPolyTime alg AlgInst.enc AlgInst.encMats ∧
        ∀ I : AlgInst, I.Valid → I.RadSpec (alg I)) ∧
    (∃ alg : AlgInst → List FMat,
      ComputableInPolyTime alg AlgInst.enc AlgInst.encMats ∧
        ∀ I : AlgInst, I.Valid → I.UnitsSpec (alg I)) :=
  ⟨GroupIso.Cited.ron90_radical, GroupIso.Cited.ron90_unitGenerators⟩

/-- **`struct:algebra`**, last sentence: "For input given by algebra
generators, matrix-span closure first computes a basis." From matrices over `F_p` (`p` in unary,
the convention for `F_p`), a linearly independent list spanning the unital algebra they generate
is computable in polynomial time; with a unary budget `b ≥ p` it is a valid input of the other
parts of `struct:algebra`. The closure is `ThreeTensor.Alg2.envBasis`. -/
theorem struct_algebra_span_closure : ∃ alg : ℕ × ℕ × List FMat → List FMat,
    ComputableInPolyTime alg (encPair encUnary (encPair encUnary (encList QTMTInst.encFMat)))
      (encList QTMTInst.encFMat) ∧
    ∀ (p m : ℕ) (gens : List FMat), p.Prime →
      (∀ A ∈ alg (p, m, gens), WellFormedMat p 1 m m A) ∧
      LinearIndependent (ZMod p)
        (fun i : Fin (alg (p, m, gens)).length => decMat (decFp p) m m (alg (p, m, gens))[i]) ∧
      Submodule.span (ZMod p) {x | ∃ A ∈ alg (p, m, gens), decMat (decFp p) m m A = x} =
        Subalgebra.toSubmodule
          (Algebra.adjoin (ZMod p) {x | ∃ g ∈ gens, decMat (decFp p) m m g = x}) ∧
      ∀ b, p ≤ b → (⟨p, m, alg (p, m, gens), b⟩ : AlgInst).Valid := by
  refine ⟨fun x => GroupIso.ThreeTensor.Alg2.envBasis x.1 x.2.1 x.2.2,
    GroupIso.ThreeTensor.Alg2.envBasis_polyTime, fun p m gens hp => ?_⟩
  have := Fact.mk hp
  exact ⟨GroupIso.ThreeTensor.Alg2.envBasis_wellFormed gens,
    F1Prelim.envBasis_linearIndependent m gens, F1Prelim.envBasis_span m gens,
    fun b hb => F1Prelim.envBasis_algInst_valid m gens hb⟩

/-! ## Removing translations of a linear kernel: the reconstruction -/

section TranslationKernel

variable {k G W J : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W] [Group J]
  {L : Representation k G W} {c : G → W} (lam : G →* J)

/-- A subgroup is generated by its intersection with a kernel together with elements whose
images generate its image. -/
theorem subgroup_eq_closure_of_map {S : Subgroup G} (X : Set G) (hX : X ⊆ S)
    (hmap : S.map lam ≤ (Subgroup.closure X).map lam) :
    S = Subgroup.closure ((S ⊓ lam.ker : Subgroup G) ∪ X) := by
  apply le_antisymm
  · intro s hs
    obtain ⟨x, hx, hxs⟩ := hmap ⟨s, hs, rfl⟩
    have hxS : x ∈ S := (Subgroup.closure_le S).2 hX hx
    have hk : x⁻¹ * s ∈ S ⊓ lam.ker :=
      Subgroup.mem_inf.2 ⟨S.mul_mem (S.inv_mem hxS) hs, MonoidHom.mem_ker.2 (by simp [hxs])⟩
    rw [show s = x * (x⁻¹ * s) by group]
    exact mul_mem (Subgroup.closure_mono Set.subset_union_right hx)
      (Subgroup.subset_closure (Or.inl hk))
  · rw [Subgroup.closure_le]
    rintro x (hx | hx)
    · exact hx.1
    · exact hX hx

/-- **`transport:translation-kernel`**, reconstruction (`transport:translation-kernel`). Assume
`L_u = 1` on `K_lin = ker λ` and put `E = τ(K_lin)`, `τ(u) = c_u`.

1. If `a` transports `0 + E` to `y + E` (`c_a - y ∈ E`), then some `u₀ ∈ K_lin` gives
   `g₀ = u₀ a ∈ Trans_G(0, y)`;
2. every `h` with `c_h ∈ E` has a correction `u ∈ K_lin` with `u h ∈ Stab_G(0)`, so `λ` maps
   `Stab_G(0)` onto `Stab_J(0 + E)`;
3. `Stab_G(0) ∩ K_lin = ker τ`;
4. `Trans_G(0, y) = g₀ Stab_G(0)`, and `Stab_G(0) = ⟨ker τ, X⟩` for any `X ⊆ Stab_G(0)` whose
   image generates `λ(Stab_G(0))`. -/
theorem translationKernel_reconstruct (hc : AffCocycle L c)
    (hlin : ∀ u ∈ lam.ker, L u = 1) :
    (∀ a y, (∃ u ∈ lam.ker, c u = y - c a) → ∃ u₀ ∈ lam.ker, u₀ * a ∈ ATrans L c 0 y) ∧
    (∀ h, (∃ u ∈ lam.ker, c u = c h) → ∃ u ∈ lam.ker, u * h ∈ ATrans L c 0 0 ∧
      lam (u * h) = lam h) ∧
    (∀ u ∈ lam.ker, u ∈ ATrans L c 0 0 ↔ c u = 0) ∧
    (∀ y g₀, g₀ ∈ ATrans L c 0 y →
      ATrans L c 0 y = (fun h => g₀ * h) '' ATrans L c 0 0) ∧
    (∀ (S : Subgroup G), (S : Set G) = ATrans L c 0 0 → ∀ X ⊆ (S : Set G),
      S.map lam ≤ (Subgroup.closure X).map lam →
      S = Subgroup.closure ({u | u ∈ lam.ker ∧ c u = 0} ∪ X)) := by
  have hAT : ∀ h y, h ∈ ATrans L c 0 y ↔ c h = y := fun h y => by
    simp [ATrans, affAct]
  refine ⟨fun a y ⟨u, hu, hcu⟩ => ⟨u, hu, ?_⟩, fun h ⟨u, hu, hcu⟩ => ⟨u⁻¹, inv_mem hu, ?_, ?_⟩,
    fun u hu => hAT u 0, fun y g₀ hg₀ => ?_, fun S hS X hX hmap => ?_⟩
  · rw [hAT, hc, hlin u hu, one_apply_eq_self, hcu, sub_add_cancel]
  · have hcinv : c u⁻¹ = -c u := by
      have := hc u⁻¹ u
      rw [inv_mul_cancel, hc.map_one, hlin _ (inv_mem hu), one_apply_eq_self] at this
      exact eq_neg_of_add_eq_zero_left this.symm
    rw [hAT, hc, hlin _ (inv_mem hu), one_apply_eq_self, hcinv, hcu, neg_add_cancel]
  · rw [map_mul, map_inv, MonoidHom.mem_ker.1 hu, inv_one, one_mul]
  · ext h
    constructor
    · intro hh
      refine ⟨g₀⁻¹ * h, ?_, by group⟩
      rw [hAT] at hh hg₀ ⊢
      have := hc g₀⁻¹ h
      rw [this, hh, ← hg₀]
      have h0 := hc g₀⁻¹ g₀
      rw [inv_mul_cancel, hc.map_one] at h0
      exact h0.symm
    · rintro ⟨h', hh', rfl⟩
      rw [hAT] at hh' hg₀ ⊢
      rw [hc, hh', map_zero, add_zero, hg₀]
  · have hker : (S ⊓ lam.ker : Subgroup G) = {u | u ∈ lam.ker ∧ c u = 0} := by
      ext u
      simp only [Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, Set.mem_ofPred_eq]
      rw [← SetLike.mem_coe, hS, hAT]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [← hker]
    exact subgroup_eq_closure_of_map lam X hX hmap

end TranslationKernel

/-- **`transport:translation-kernel`** (proof of `transport:translation-kernel`), the algorithmic
claim: "Given the complete transporter from `0 + E` to `y + E` in `J`, linear algebra and the
group operations of `struct:additive-kernel` compute `Trans_{G,α}(0, y)` with its full source
stabilizer." The input (`F1Prelim.TKInst`, `app:preliminary-translation-kernel`) consists of the affine action and
`λ` on the generators of `G = ⟨S⟩ ≤ Sym(m)`, generators of `K_lin = ker λ`, lifts in `G` of the
generators of `J ≤ Sym(mJ)`, the point `y`, and the complete transporter
`Trans_J(0 + E, y + E)` in the `TransOut` format; `Valid` holds the hypotheses of the lemma
(`c` a 1-cocycle, `λ` onto `J`, `ρ̂` trivial on `K_lin`). The output is `Trans_{G,α}(0, y)`, empty
or `g₀ Stab_{G,α}(0)` with generators of the stabilizer. The algorithm (`F1Prelim.tkAlg`) uses the
cited membership test and normal closure of `struct:permutation-operations` and
`struct:additive-kernel` (`GroupIso.GroupIsoSec.AddKer.addKerAlg`). -/
theorem transport_translation_kernel_alg : ∃ alg : F1Prelim.TKInst → TransOut,
    ComputableInPolyTime alg F1Prelim.TKInst.enc QTMTInst.encOut ∧
      ∀ I : F1Prelim.TKInst, I.Valid → I.Spec (alg I) := by
  obtain ⟨memb, hmP, hm⟩ := GroupIso.Cited.sims71_membership
  obtain ⟨nc, hncP, hnc⟩ := GroupIso.Cited.sims71_normalClosure
  exact ⟨F1Prelim.tkAlg memb nc, F1Prelim.tkAlg_polyTime hmP hncP,
    fun I hI => F1Prelim.tkAlg_spec (fun P σ hP hσ => hm P σ hP hσ) hnc I hI⟩

/-! ## Translations from a flag kernel (`struct:flag-translations`) -/

section Flag

variable {k Y : Type*} [CommRing k] [AddCommGroup Y] [Module k Y]
  (F : ℕ → Submodule k Y)

/-- The `k`-th filtration term of the flag algebra: `I_k = {f : f(Y_i) ⊆ Y_{i-k}}`, with
`Y_j = Y_0 = 0` for `j ≤ 0` (ℕ-subtraction). For the flag `0 = Y_0 < ⋯ < Y_ℓ = Y`, `I_1 = I`
is the nilpotent algebra of the proof and `I_k ⊇ I^k`. -/
def flagFilt (n : ℕ) : Set (Module.End k Y) := {f | ∀ i, ∀ x ∈ F i, f x ∈ F (i - n)}

variable {F}

/-- `I_m I_n ⊆ I_{m+n}`. -/
theorem flagFilt_mul {m n : ℕ} {f g : Module.End k Y} (hf : f ∈ flagFilt F m)
    (hg : g ∈ flagFilt F n) : f * g ∈ flagFilt F (m + n) := by
  intro i x hx
  have := hf (i - n) _ (hg i x hx)
  rwa [Nat.sub_sub, Nat.add_comm n m] at this

/-- The filtration is descending when the flag is increasing. -/
theorem flagFilt_anti (hF : Monotone F) {m n : ℕ} (hmn : m ≤ n) :
    flagFilt F n ⊆ flagFilt F m := fun f hf i x hx => hF (by omega) (hf i x hx)

theorem flagFilt_sub {n : ℕ} {f g : Module.End k Y} (hf : f ∈ flagFilt F n)
    (hg : g ∈ flagFilt F n) : f - g ∈ flagFilt F n := fun i x hx => by
  simpa using sub_mem (hf i x hx) (hg i x hx)

theorem flagFilt_add {n : ℕ} {f g : Module.End k Y} (hf : f ∈ flagFilt F n)
    (hg : g ∈ flagFilt F n) : f + g ∈ flagFilt F n := fun i x hx => by
  simpa using add_mem (hf i x hx) (hg i x hx)

/-- **The leading-term map is additive** (`struct:flag-translations`): for `k ≥ 1` and
`r - 1, r' - 1 ∈ I_k`, `rr' - 1 ≡ (r - 1) + (r' - 1) mod I_{k+1}`. Hence `r ↦ [r - 1]` is a
homomorphism `R_k → I_k / I_{k+1}` with kernel `R_{k+1}`. -/
theorem flagFilt_leading_add (hF : Monotone F) {n : ℕ} (hn : 1 ≤ n) {r r' : Module.End k Y}
    (hr : r - 1 ∈ flagFilt F n) (hr' : r' - 1 ∈ flagFilt F n) :
    r * r' - 1 ∈ flagFilt F n ∧ (r * r' - 1) - ((r - 1) + (r' - 1)) ∈ flagFilt F (n + 1) := by
  have key : (r * r' - 1) - ((r - 1) + (r' - 1)) = (r - 1) * (r' - 1) := by noncomm_ring
  have hprod : (r - 1) * (r' - 1) ∈ flagFilt F (n + 1) :=
    flagFilt_anti hF (by omega) (flagFilt_mul hr hr')
  refine ⟨?_, key ▸ hprod⟩
  have : r * r' - 1 = (r * r' - 1 - ((r - 1) + (r' - 1))) + ((r - 1) + (r' - 1)) := by abel
  rw [this]
  exact flagFilt_add (flagFilt_anti hF (by omega) (key ▸ hprod)) (flagFilt_add hr hr')

/-- **Equivariance** (`struct:flag-translations`): conjugation by a flag-preserving `g` preserves every
`I_k`, and `g r g⁻¹ - 1 = g (r - 1) g⁻¹`. -/
theorem flagFilt_conj {n : ℕ} {g g' f : Module.End k Y} (hg : g ∈ flagFilt F 0)
    (hg' : g' ∈ flagFilt F 0) (hf : f ∈ flagFilt F n) : g * f * g' ∈ flagFilt F n := by
  have := flagFilt_mul (flagFilt_mul hg hf) hg'
  simpa using this

/-- **`[1 + I, 1 + I^k] ≤ 1 + I^{k+1}`** (`struct:flag-translations`): for flag-preserving invertible
`x = 1 + a`, `y = 1 + b` with `a ∈ I_1`, `b ∈ I_k`, the commutator `x y x⁻¹ y⁻¹ - 1` lies in
`I_{k+1}`. -/
theorem flagFilt_commutator {n : ℕ} {x y xi yi : Module.End k Y} (hxi : x * xi = 1)
    (hyi : y * yi = 1) (hx : x - 1 ∈ flagFilt F 1) (hy : y - 1 ∈ flagFilt F n)
    (hxi0 : xi ∈ flagFilt F 0) (hyi0 : yi ∈ flagFilt F 0) :
    x * y * xi * yi - 1 ∈ flagFilt F (n + 1) := by
  have key : x * y * xi * yi - 1 = ((x - 1) * (y - 1) - (y - 1) * (x - 1)) * xi * yi := by
    have e1 : (x - 1) * (y - 1) - (y - 1) * (x - 1) = x * y - y * x := by noncomm_ring
    rw [e1, sub_mul, sub_mul, show y * x * xi * yi = 1 by
      rw [mul_assoc y x xi, hxi, mul_one, hyi]]
  rw [key]
  have h1 := flagFilt_mul hx hy
  have h2 := flagFilt_mul hy hx
  rw [Nat.add_comm 1 n] at h1
  have := flagFilt_mul (flagFilt_mul (flagFilt_sub h1 h2) hxi0) hyi0
  simpa using this

variable {G W J : Type*} [Group G] [AddCommGroup W] [Module k W] [Group J]
  {L : Representation k G W} {c : G → W}

/-- **`struct:flag-translations`** (proof of `struct:flag-translations`), the module structure:
with `R = ker λ` acting trivially, `τ(r) = c_r` is additive on `R`, its image `E` is
`L(G)`-invariant, and `R` acts trivially on `E`, so `E` is an `F_p[G/R]`-module. The
composition-factor claim rests on the filtration `R_k = R ∩ (1 + I^k)`, whose leading-term
maps are additive (`flagFilt_leading_add`), equivariant (`flagFilt_conj`), and satisfy
`[1 + I, 1 + I^k] ≤ 1 + I^{k+1}` (`flagFilt_commutator`); it is
`struct_flag_translations_factors` (`GroupIsoSec/FlagFactors.lean`). -/
theorem struct_flag_translations (lam : G →* J) (hc : AffCocycle L c)
    (hlin : ∀ u ∈ lam.ker, L u = 1) :
    (∀ u ∈ lam.ker, ∀ u' ∈ lam.ker, c (u * u') = c u + c u') ∧
    (∀ g, ∀ u ∈ lam.ker, g * u * g⁻¹ ∈ lam.ker ∧ L g (c u) = c (g * u * g⁻¹)) ∧
    (∀ r ∈ lam.ker, ∀ u ∈ lam.ker, L r (c u) = c u) :=
  ⟨fun u hu u' _ => translationKernel_add lam hc hlin hu,
    fun g u hu => ⟨translationKernel_mem_ker lam g hu, (translationKernel_conj lam hc hlin g hu).symm⟩,
    fun r hr u _ => by rw [hlin r hr, one_apply_eq_self]⟩

end Flag

end GroupIso.GroupIsoSec
