import GroupIso.Classical.Basic
import GroupIso.Classical.W23DV.Defs
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# [DjamentVespa2010] Stable cohomology of symplectic groups with twisted coefficients

Aurélien Djament and Christine Vespa, *Sur l'homologie des groupes orthogonaux et symplectiques à
coefficients tordus*, Ann. Sci. Éc. Norm. Supér. (4) 43(3) (2010) 395–459 (arXiv:0808.4035). Cited
at `tensor:sp-cubic-cohomology`, in the proof of `tensor:sp-cubic-cohomology`.

**Status.** [DV10, Cor 3.32–3.33] (labels `crf-os`, `corco` in the arXiv source; counting the
theorem environments of its Section 3, which share one counter, gives Thm 3.21 = `thf-o`,
Cor 3.31 = `crf-o`, Cor 3.32 = `crf-os`, Cor 3.33 = `corco`): for a finite field `k`, an analytic
functor `F ∈ 𝓕(k)` that is polynomial of degree `≤ d`, and `n ≥ 2i + d + 6`,
`H_i(Sp_{2n}(k); F(k^{2n}))^* ≅ Ext^i_𝓕(F, I ∘ Λ²)` and
`H^i(Sp_{2n}(k); F(k^{2n})) ≅ Ext^i_𝓕(k[Λ²], F)`, naturally in `F`; the range comes from
Charney's stability theorem through the stable comparison [DV10, Thm 3.21, Cor 3.31].

* `djamentVespa10_sp_h1_ext` (**cited**, since wave 23): Cor 3.33 itself in degree `1` for
  `F = I_{tw 0} ⊗ ⋯ ⊗ I_{tw (r-1)}`, stated in the functor category `KFun K (FinV K)` with `Ext1`
  (`GroupIso/Classical/W23DV/Defs.lean`).
  Until wave 22 it was bundled with the manuscript's own functor computation (display
  (tensor:sp-functor), `tensor:sp-cubic-cohomology`) in the derived-form axiom
  `djamentVespa10_sp_cubic_h1_finrank`, now removed; that computation is proved in Lean
  (`W23DV.tensor_sp_functor_le`, `GroupIso/Classical/W23DV/Final.lean`).
* `djamentVespa10_sp_stabilization` (**cited (derived form)**): the stabilization maps
  `H^i(Sp(V), V^{[a]}) → H^i(Sp(W), W^{[a]})`, `i = 1, 2`, are bijective (Cor 3.32 at two ranks).

The functor computation and everything after it in the proof of `tensor:sp-cubic-cohomology` (the
pairing maps, the maps `D_i`, the comparison of dimensions, `family:quotient-cocycles`) is the
manuscript's own reasoning and is proved in Lean.
-/

namespace GroupIso.Cited

open GroupIso.Classical CategoryTheory Matrix

section SpTwist

variable {K : Type} [Field K] [CharP K 2] {N : ℕ}

/-- The Frobenius-twisted natural module `V^{[r]}` of `Sp(J)`, `V = K^N`, as in
`tensor_sp_cubic_cohomology`. -/
noncomputable abbrev spTwistRep (J : Matrix (Fin N) (Fin N) K) (r : ℕ) :
    Representation K (spG J) (Fin N → K) :=
  (matRep (twistHom 2 N r)).comp (spG J).subtype

/-- The pointwise stabilizer in `Sp(J)` of two vectors `u, u'`. For a hyperbolic pair it is
`Sp(W)`, `W = ⟨u, u'⟩^⊥`, acting trivially on `⟨u, u'⟩` (`tensor:sp-cubic-cohomology`). -/
def spPairStab (J : Matrix (Fin N) (Fin N) K) (u u' : Fin N → K) : Subgroup (spG J) where
  carrier := {g | ((g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ u = u ∧
    ((g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ u' = u'}
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Units.val_mul, ← Matrix.mulVec_mulVec] at *
    rw [hh.1, hh.2, hg.1, hg.2]
    exact ⟨rfl, rfl⟩
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at *
    have e : ((g⁻¹ : spG J) : GL (Fin N) K).1 * ((g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) =
        1 := by
      rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; rfl
    constructor
    · conv_lhs => rw [← hg.1]
      rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
    · conv_lhs => rw [← hg.2]
      rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

/-- The entrywise Frobenius twist `u^{[r]}` of a vector. -/
def twVec (r : ℕ) (u : Fin N → K) : Fin N → K := fun i => u i ^ 2 ^ r

/-- `U^{[r]} = ⟨u^{[r]}, u'^{[r]}⟩ ≤ V^{[r]}`, the twist of the plane `U = ⟨u, u'⟩`. -/
def twPlane (r : ℕ) (u u' : Fin N → K) : Submodule K (Fin N → K) :=
  Submodule.span K {twVec r u, twVec r u'}

theorem twistHom_mulVec_twVec (r : ℕ) (g : GL (Fin N) K) (u : Fin N → K) :
    ((twistHom 2 N r g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ twVec r u =
      twVec r (((g : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) *ᵥ u) := by
  funext i
  simp only [twVec]
  exact (RingHom.map_mulVec (iterateFrobenius K 2 r) _ _ i).symm

theorem twPlane_invariant (J : Matrix (Fin N) (Fin N) K) (r : ℕ) (u u' : Fin N → K)
    (h : spPairStab J u u') :
    twPlane r u u' ≤
      (twPlane r u u').comap (((spTwistRep J r).comp (spPairStab J u u').subtype) h) := by
  rw [twPlane, Submodule.span_le]
  rintro v hv
  rw [SetLike.mem_coe, Submodule.mem_comap]
  simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype, matRep_apply]
  rcases hv with rfl | rfl
  · rw [twistHom_mulVec_twVec, h.2.1]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · rw [twistHom_mulVec_twVec, h.2.2]
    exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-- `W^{[r]} ≅ V^{[r]} / U^{[r]}` as a representation of `Sp(W) = spPairStab J u u'`. -/
noncomputable def spQuotRep (J : Matrix (Fin N) (Fin N) K) (r : ℕ) (u u' : Fin N → K) :
    Representation K (spPairStab J u u') ((Fin N → K) ⧸ twPlane r u u') :=
  Representation.quotient ((spTwistRep J r).comp (spPairStab J u u').subtype) (twPlane r u u')
    (twPlane_invariant J r u u')

/-- The projection `V^{[r]} → V^{[r]} / U^{[r]} ≅ W^{[r]}`, equivariant for `Sp(W)`. -/
noncomputable def spQuotProj (J : Matrix (Fin N) (Fin N) K) (r : ℕ) (u u' : Fin N → K) :
    Representation.IntertwiningMap ((spTwistRep J r).comp (spPairStab J u u').subtype)
      (spQuotRep J r u u') where
  toLinearMap := (twPlane r u u').mkQ
  isIntertwining' _ := rfl

end SpTwist

section Axioms

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

open GroupIso.W23DV in
/-- **[DV10, Cor 3.33]** (arXiv:0808.4035, `\cor{corco}`; `tensor:sp-cubic-cohomology`; used in
`tensor:sp-cubic-cohomology`), for the functors used there.

Let `k = K` be a finite field (here of characteristic `2`), `F ∈ 𝓕(K)` an analytic functor that
is polynomial of degree `≤ d` (for instance one with finite-dimensional values), and `i, n` with
`n ≥ 2i + d + 6`. Then
`H^i(Sp_{2n}(K); F(K^{2n})) ≅ Ext^i_{𝓕(K)}(K[Λ²], F)` (naturally in `F`). The statement here is the
case `i = 1` for `F = I_{tw 0} ⊗ ⋯ ⊗ I_{tw (r-1)}` (`twT K tw`), a tensor product of `r` Frobenius
twists of the identity functor, which is polynomial of degree `r` with finite-dimensional values,
so the range is `m ≥ r + 8`.

*Notation.* `𝓕(K)` is the category of functors from finite-dimensional `K`-spaces to `K`-spaces,
here functors `KFun K (FinV K)` on the equivalent category `FinV K` of coordinate spaces; `Ext¹`
is `Ext1` (derivations modulo inner derivations, which is the Yoneda `Ext¹` of this abelian
category, see `GroupIso/Classical/W23DV/Defs.lean`); `K[Λ²]` is `altA K`; `Sp_{2m}(K)` acts on
`F(K^{2m})` through `F` (`evalRep`). The source states the result for the standard symplectic
group; every nondegenerate alternating Gram matrix `J` is congruent to the standard one, so `Sp(J)`
is conjugate to it in `GL(2m, K)` and `F(g)` transports the action. Naturality in `F` is dropped.

*Why it holds.* [DV10, Thm 3.21 (`thf-o`)] identifies the stable homology with
`Tor^{𝓔^f × Sp_∞}(K[Λ²]^∨, F)`; with the triviality of the stable homology of `Sp(K)` with
coefficients in `K` (Quillen, Fiedorowicz–Priddy) this gives [DV10, Cor 3.31 (`crf-o`)]; Charney's
stability theorem gives the unstable range [DV10, Cor 3.32 (`crf-os`)], and duality between
homology and cohomology of finite groups gives Cor 3.33. The hypotheses of Cor 3.31–3.33 are:
`k` a finite field, `F` analytic and polynomial of degree `≤ d`, `n ≥ 2i + d + 6`. The functor
`twT K tw` has finite-dimensional values, so it is finite, hence analytic, and it is polynomial of
degree `r`; this instance is a special case, transported from the standard symplectic group to
`Sp(J)` by the conjugation explained above. Does not depend on CFSG.

Consumers: `W23DV.finrank_h1_twist` and `W23DV.finrank_h1_cube`
(`GroupIso/Classical/W23DV/Group.lean`, used for the dimension count of `tensor:sp-cubic-cohomology`) and
`W23DV.finiteDimensional_ext_twist` (`GroupIso/Classical/W23DV/Main.lean`). -/
axiom djamentVespa10_sp_h1_ext {m r : ℕ} (hm : r + 8 ≤ m)
    (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hJ : (ClForm.symplectic J).Valid) (tw : Fin r → ℕ) :
    Nonempty (groupCohomology (Rep.of (evalRep (twT K tw) (spG J))) 1 ≃ₗ[K]
      Ext1 (altA K) (twT K tw))

/-- **[DV10, Cor 3.32–3.33]** (stability range from Charney's theorem), derived form (`tensor:sp-cubic-cohomology`; used in `tensor:sp-cubic-cohomology`).

Let `K` be a finite field of characteristic `2`, `V = K^{2m}` with `m ≥ 18`, `G = Sp(J)` for a
nondegenerate alternating Gram matrix `J`, and `u, u'` a hyperbolic pair (`u · J u' = 1`), so that
`V = W ⊥ U` with `U = ⟨u, u'⟩` and `Sp(W)` is the pointwise stabilizer `spPairStab J u u'` of `U`.
For `a ≥ 0` and `i ∈ {1, 2}`, the restriction/projection map
`H^i(Sp(V), V^{[a]}) → H^i(Sp(W), V^{[a]} / U^{[a]})`, `V^{[a]} / U^{[a]} ≅ W^{[a]}`, is bijective.

*Derivation (trusted).* [DV10, Cor 3.32] is obtained from Charney's stability: in the range
`n ≥ 2i + d + 6` the canonical map `H_i(Sp_{2n}(K); F(K^{2n})) → colim_N H_i(Sp_{2N}(K); F(K^{2N}))`
is an isomorphism, and DV identify the colimit with `Ext`. For `F = I_a` (`d = 1`) and `i ≤ 2`
this holds at both `n = m - 1` and `n = m` once `m ≥ 12`. The stabilization map
`H_i(Sp(W); W^{[a]}) → H_i(Sp(V); V^{[a]})` (inclusions of groups and of modules) commutes with
these two maps to the colimit, so it is a bijection. Its `K`-dual is the displayed cohomology
map: the Sp-invariant twisted form identifies `V^{[a]}` with its dual, and under this
identification restriction of functionals to `W^{[a]}` is the orthogonal projection, i.e. the
quotient by `U^{[a]}` (`tensor:sp-cubic-cohomology`: "the natural-coefficient restriction/projection
stabilization maps ... are isomorphisms"). The manuscript applies only `m ≥ 18` (`m - 1 ≥ 17`).

Consumer: `tensor_sp_cubic_cohomology` (`GroupIso/Classical/Pairing.lean`), for the injectivity of
`H^i(G, J(T)) → H^i(G, T)`, `i = 1, 2` (`tensor:sp-cubic-cohomology`).

*Not stated as in the source:* the source identifies the cohomology with `Ext` in the functor
category `𝓕(K)`, which Lean does not have (module docstring). -/
axiom djamentVespa10_sp_stabilization {m : ℕ} (hm : 18 ≤ m)
    (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hJ : (ClForm.symplectic J).Valid)
    (u u' : Fin (2 * m) → K) (huu' : u ⬝ᵥ J *ᵥ u' = 1) (a i : ℕ) (hi : i = 1 ∨ i = 2) :
    Function.Bijective (groupCohomology.map (A := Rep.of (spTwistRep J a))
      (B := Rep.of (spQuotRep J a u u')) (spPairStab J u u').subtype
      (Rep.ofHom (spQuotProj J a u u')) i).hom

end Axioms

end GroupIso.Cited
