import GroupIso.Classical.W4OddR.Emb.Local
import GroupIso.Classical.W4OddR.ChainInjSep

/-!
# The chain injectives as target models of the whole product

Helpers for `chain_injectives_embedding` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`),
namespace `GroupIso.Classical.W4OddR`. For an injective `ι : Fin t' → Fin t` (in the application:
the factors with `p ∣ n_i`), the subfamily `F_{ι j}` and the restriction `D → D'` to its factors
(`subProj`, surjective):

* `isAInjective_comp`: injectivity over an enveloping algebra pulls back along a surjection of
  the acting groups (a module on which `D` acts through the algebra is a `D'`-module);
* `chainN`, `chainP`: the chain injectives `(⊕_j M_j)/P_*` and `M_j/K_j I` of `family:chain-injectives`
  for the subfamily, injective over the enveloping algebra of `⊕_j Mat(n_j, K_j)`
  (`isAInjective_chain`, from `W4OddR.atIdx_injective_sep` and `W4OddR.jN_injective_sep`, the
  proof of `chain_injectives_injective`);
* `natHomSum`, `chainModel`: these are odd-characteristic target models `B'/C'` with
  `B' = ⊕_j Hom(V_j, V_j)` (`family:odd-target-models`, `family:chain-injectives`: "each `M_i` is a submodule of a full
  matrix module on a natural representation with its scalar line fixed").

All proved, from the cited facts passed as hypotheses.
-/

namespace GroupIso.Classical.W4OddR

open Matrix

section Transfer

variable {D D' W WA : Type*} [Group D] [Group D'] [AddCommGroup W] [AddCommGroup WA]

/-- **Pulling back injectivity along a surjection** `π : D → D'` of the acting groups. -/
theorem isAInjective_comp (π : D →* D') (hπ : Function.Surjective π)
    {ρA : Representation ℤ D' WA} {ρ : Representation ℤ D' W} {N P : AddSubgroup W}
    (h : IsAInjective ρA ρ N P) : IsAInjective (ρA.comp π) (ρ.comp π) N P := by
  intro U _ σ hrel U₀ hU₀ f hfN hfeq
  have hfib : ∀ a b, π a = π b → σ a = σ b := by
    intro a b hab
    have hc := hrel (Finsupp.single a 1 - Finsupp.single b 1) (by
      rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)]
      simp [hab])
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _)] at hc
    simpa [sub_eq_zero] using hc
  let sec := Function.surjInv hπ
  have hsec : ∀ g', π (sec g') = g' := Function.surjInv_eq hπ
  let σ' : Representation ℤ D' U :=
    { toFun := fun g' => σ (sec g')
      map_one' := by
        change σ (sec 1) = 1
        rw [hfib (sec 1) 1 (by rw [hsec, map_one]), map_one]
      map_mul' := fun g' h' => by
        change σ (sec (g' * h')) = σ (sec g') * σ (sec h')
        rw [← map_mul, hfib (sec (g' * h')) (sec g' * sec h') (by rw [map_mul, hsec, hsec, hsec])] }
  have hσ' : ∀ g, σ' (π g) = σ g := fun g => hfib _ _ (hsec _)
  have hrel' : ∀ c : D' →₀ ℤ, (c.sum fun g k => k • ρA g) = 0 →
      (c.sum fun g k => k • σ' g) = 0 := by
    intro c hc
    have := hrel (c.mapDomain sec) (by
      rw [Finsupp.sum_mapDomain_index (h := fun g k => k • (ρA.comp π) g)
        (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
      simpa [hsec] using hc)
    rwa [Finsupp.sum_mapDomain_index (h := fun g k => k • σ g) (fun _ => zero_smul _ _)
      (fun _ _ _ => add_smul _ _ _)] at this
  have hU₀' : IsInv σ' U₀ := fun g' u hu => hU₀ (sec g') u hu
  have hfeq' : ∀ g', ∀ u ∈ U₀, f (σ' g' u) - ρ g' (f u) ∈ P := fun g' u hu => by
    have := hfeq (sec g') u hu
    rw [MonoidHom.comp_apply, hsec] at this
    exact this
  obtain ⟨f', h1, h2, h3⟩ := h U σ' hrel' U₀ hU₀' f hfN hfeq'
  refine ⟨f', h1, fun g u => ?_, h3⟩
  have := h2 (π g) u
  rw [hσ'] at this
  exact this

end Transfer

section Sub

variable {p t t' : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) (ι : Fin t' → Fin t)

/-- The subfamily `(F_{ι j})_j`. -/
abbrev subFam : Fin t' → ClFactor p := fun j => Fs (ι j)

/-- The restriction `D → D'` to the factors of the subfamily. -/
def subProj : ClProd Fs →* ClProd (subFam Fs ι) where
  toFun g j := g (ι j)
  map_one' := rfl
  map_mul' _ _ := rfl

omit [Fact p.Prime] in
@[simp] theorem subProj_apply (g : ClProd Fs) (j : Fin t') : subProj Fs ι g j = g (ι j) := rfl

omit [Fact p.Prime] in
theorem subProj_surjective (hι : Function.Injective ι) : Function.Surjective (subProj Fs ι) := by
  classical
  intro g'
  have key : ∀ (j j' : Fin t') (e : ι j' = ι j),
      cast (congrArg (fun k => ↥(Fs k).form.derived) e) (g' j') = g' j := by
    intro j j' e
    obtain rfl := hι e
    rfl
  refine ⟨fun i => if h : ∃ j, ι j = i then
    cast (congrArg (fun k => ↥(Fs k).form.derived) h.choose_spec) (g' h.choose) else 1, ?_⟩
  funext j
  rw [subProj_apply, dite_eq_left ⟨j, rfl⟩]
  generalize_proofs h
  exact key j h.choose h.choose_spec

/-- The representation `⊕_j Mat(n_{ι j}, K_{ι j})` of `D`, by conjugation. -/
noncomputable abbrev chainRep : Representation ℤ (ClProd Fs) (P6bC2Adj.JW (subFam Fs ι)) :=
  (jointConjRep (subFam Fs ι)).comp (subProj Fs ι)

omit [Fact p.Prime] in
theorem chainRep_apply (g : ClProd Fs) (X : P6bC2Adj.JW (subFam Fs ι)) (j : Fin t') :
    chainRep Fs ι g X j = conjRep (Fs (ι j)).form (g (ι j)) (X j) := rfl

/-- The numerators of the chain injectives: `⊕_j M_j` (`none`) and `M_j` (`some j`). -/
noncomputable def chainN : Option (Fin t') → AddSubgroup (P6bC2Adj.JW (subFam Fs ι))
  | none => P6bC2Adj.jN (subFam Fs ι)
  | some j => atIdx (subFam Fs ι) j (adjM (Fs (ι j)).form)

/-- The denominators of the chain injectives: `P_*` (`none`) and `K_j I` (`some j`). -/
noncomputable def chainP : Option (Fin t') → AddSubgroup (P6bC2Adj.JW (subFam Fs ι))
  | none => traceDen (subFam Fs ι)
  | some j => atIdx (subFam Fs ι) j (scalM (Fs (ι j)).form)

theorem chainP_le_fixed (e : Option (Fin t')) :
    ∀ x ∈ chainP Fs ι e, ∀ g, chainRep Fs ι g x = x := by
  intro x hx g
  cases e with
  | none => exact traceDen_le_fixedSub (subFam Fs ι) hx (subProj Fs ι g)
  | some j =>
    funext j'
    rw [chainRep_apply]
    by_cases hj : j' = j
    · subst hj
      exact scalM_le_fixedSub _ ((P6bC2Adj.mem_atIdx (subFam Fs ι)).1 hx).1 _
    · rw [((P6bC2Adj.mem_atIdx (subFam Fs ι)).1 hx).2 j' hj, map_zero]

theorem isInv_chainP (e : Option (Fin t')) : IsInv (chainRep Fs ι) (chainP Fs ι e) :=
  fun g x hx => by rw [chainP_le_fixed Fs ι e x hx g]; exact hx

theorem chainP_le (hF : ClProd.Stable Fs) (e : Option (Fin t')) :
    chainP Fs ι e ≤ chainN Fs ι e := by
  intro x hx
  cases e with
  | none =>
    obtain ⟨c, hc, -, rfl⟩ := P6bC2Adj.exists_of_mem_traceDen (subFam Fs ι) hx
    exact P6bC2Adj.traceDen_le_jN' (subFam Fs ι) (fun j => hF (ι j)) fun j => ⟨c j, hc j, rfl⟩
  | some j =>
    obtain ⟨h1, h2⟩ := (P6bC2Adj.mem_atIdx (subFam Fs ι)).1 hx
    exact (P6bC2Adj.mem_atIdx (subFam Fs ι)).2 ⟨h1.1, h2⟩

omit [Fact p.Prime] in
theorem chainW_p (x : P6bC2Adj.JW (subFam Fs ι)) : p • x = 0 := P6bC2Adj.jW_p _ x

/-- **The chain injectives of the subfamily are injective** over the enveloping algebra of
`⊕_j Mat(n_{ι j}, K_{ι j})` (`family:matrix-enveloping-algebras-injective-quotients`; the proof of `chain_injectives_injective`),
pulled back to `D`. -/
theorem isAInjective_chain (hp : p ≠ 2) (hF : ClProd.Stable Fs) (hι : Function.Injective ι)
    (hdiv : ∀ j, p ∣ (Fs (ι j)).n) (hf : ∀ j, OddFactorFacts p (Fs (ι j)).form)
    (hc : ∀ j, ChainProps (Fs (ι j)).form (p ∣ (Fs (ι j)).n))
    (hs : ∀ j, SingleChainAlgebra (Fs (ι j)).form) (e : Option (Fin t')) :
    IsAInjective (chainRep Fs ι) (chainRep Fs ι) (chainN Fs ι e) (chainP Fs ι e) := by
  have hF' : ClProd.Stable (subFam Fs ι) := fun j => hF (ι j)
  obtain ⟨z, hzE, hzN, hz0⟩ := exists_joint_sep (subFam Fs ι) hp hF' hdiv hf
  have hj : JointChainAlgebra (subFam Fs ι) := jointChainAlgebra_of_single (subFam Fs ι) hs
  have hsc : ∀ j, scalM (Fs (ι j)).form < adjM0 (Fs (ι j)).form := fun j =>
    ((hc j).1 (hdiv j)).1
  refine isAInjective_comp _ (subProj_surjective Fs ι hι) ?_
  cases e with
  | none => exact jN_injective_sep (subFam Fs ι) hp hF' hj z hzE hzN hz0 hsc
  | some j => exact atIdx_injective_sep (subFam Fs ι) hp hF' hj z hzE hzN hz0 j (hsc j)

theorem twistDualHom_zero_false {K : Type*} [Field K] [CharP K p] (n : ℕ) (g : GL (Fin n) K) :
    twistDualHom p n 0 false g = g := by
  ext a b
  simp [twistDualHom, twistHom]

/-- The natural module of a factor is a basic module. -/
theorem isBasicRep_nat (i : Fin t) : IsBasicRep Fs (ClProd.nat Fs i) := by
  refine Or.inr ⟨i, RingHom.id _, 0, false, ?_⟩
  let _ : Module (Fs i).K (Fin (Fs i).n → (Fs i).K) := Module.compHom _ (RingHom.id (Fs i).K)
  refine ⟨Pi.basisFun _ _, fun g c => ?_⟩
  have h1 : ∀ v : Fin (Fs i).n → (Fs i).K,
      ∑ k, v k • (Pi.basisFun (Fs i).K (Fin (Fs i).n) k) = v := fun v => by
    simpa [Pi.basisFun_repr] using (Pi.basisFun (Fs i).K (Fin (Fs i).n)).sum_repr v
  rw [h1, h1, twistDualHom_zero_false]

/-- `B' = ⊕_j Hom(V_{ι j}, V_{ι j}) = ⊕_j Mat(n_{ι j}, K_{ι j})`, the natural modules. -/
noncomputable def natHomSum : HomSum Fs where
  s := t'
  L j := (Fs (ι j)).K
  a j := (Fs (ι j)).n
  b j := (Fs (ι j)).n
  ρX j := ClProd.nat Fs (ι j)
  ρY j := ClProd.nat Fs (ι j)
  basicX j := isBasicRep_nat Fs (ι j)
  basicY j := isBasicRep_nat Fs (ι j)

theorem natHomSum_rep (g : ClProd Fs) (A : (natHomSum Fs ι).B) :
    (natHomSum Fs ι).rep g A = chainRep Fs ι g A := by
  funext j
  simp only [HomSum.rep, twoSidedRep_apply, MonoidHom.coe_comp, Function.comp_apply, dualHom,
    MonoidHom.coe_mk, OneHom.coe_mk, Matrix.transpose_transpose]
  rfl

theorem chainP_le_sigma (e : Option (Fin t')) : chainP Fs ι e ≤ (natHomSum Fs ι).sigma := by
  intro x hx
  refine AddSubgroup.mem_inf.2 ⟨fun j _ => ?_, fun g => ?_⟩
  · change x j ∈ scalarSub (L := (Fs (ι j)).K) (Fs (ι j)).n (Fs (ι j)).n
    simp only [scalarSub, ↓reduceIte]
    have hsc : ∃ c : (Fs (ι j)).K, x j = Matrix.scalar _ c := by
      cases e with
      | none =>
        obtain ⟨c, -, -, rfl⟩ := P6bC2Adj.exists_of_mem_traceDen (subFam Fs ι) hx
        exact ⟨c j, P6bC2Adj.smul_one_eq_scalar (c j)⟩
      | some j' =>
        obtain ⟨h1, h2⟩ := (P6bC2Adj.mem_atIdx (subFam Fs ι)).1 hx
        by_cases hj : j = j'
        · subst hj
          obtain ⟨c, hc⟩ := h1.2
          exact ⟨c, hc.symm⟩
        · exact ⟨0, by rw [h2 j hj, map_zero]⟩
    obtain ⟨c, hc⟩ := hsc
    refine ⟨c, ?_⟩
    rw [hc]
    ext a b
    simp [scalarRectHom, scalarRect, Matrix.scalar_apply, Matrix.diagonal_apply, Fin.val_inj]
  · change (natHomSum Fs ι).rep g x = x
    exact (natHomSum_rep Fs ι g x).trans (chainP_le_fixed Fs ι e x hx g)

/-- The chain injective `chainN e / chainP e` as an odd-characteristic target model. -/
noncomputable def chainModel (e : Option (Fin t')) : OddTargetModel Fs :=
  ⟨natHomSum Fs ι, chainP Fs ι e, chainP_le_sigma Fs ι e⟩

end Sub

end GroupIso.Classical.W4OddR
