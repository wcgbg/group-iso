import GroupIso.Classical.F4Inj.IntTypes

/-!
# The trivial-type injective when no nonsimple chain is present (wave F4, `Inj`)

The no-chain clause of `family:chain-injectives`: "If none is present but the
joint module under consideration has a trivial constituent, take `F_p` as its trivial-type
injective; if there is no trivial constituent, omit that injective." Its proof (`family:chain-injectives`): "If the chain index set is empty, the algebra is semisimple, and its trivial factor,
when present, has injective module `F_p`."

For a finite module `W` of exponent `p` over a finite group `D`, with enveloping algebra `𝒜`
(modules: representations satisfying the relations of `ρ`):

* `trivial_injective_of_semisimple`: if `W` is semisimple (the no-chain case) and has a trivial
  simple subquotient, then `F_p` with the trivial action is an `𝒜`-module and is injective over
  `𝒜`; it is simple with trivial action (so it is the trivial-type injective).
* `no_fixed_of_no_trivial`: if `W` has no trivial simple subquotient, then no `𝒜`-module has a
  nonzero fixed vector; in particular `F_p` is not an `𝒜`-module, and the trivial-type injective
  is omitted.
* `family_chain_injectives_noChain`: both, as the clause of the lemma.

Proof: the trivial isotypic part `W^D` and an invariant complement `C` are composition-disjoint
(a trivial composition factor of the semisimple `C` would be a fixed vector of `C`), so the
separation `F2ClMod.exists_sep` gives `e = Σ_g c_g ρ(g) ∈ 𝒜`, the identity on `W^D` and zero on
`C`; then `e ρ(h) = e`, and `Σ_g c_g ≡ 1 (mod p)` because `W^D ≠ 0`. For an `𝒜`-module `U`, a
functional `f` on `U₀ ≤ U` that is invariant extends to the invariant functional `u ↦ f̃(e u)`.
For the second item, separate `W` from the trivial module `F_p` in `W ⊕ F_p`.

All proved; no axioms beyond Lean's core.
-/

namespace GroupIso.F4Inj

open GroupIso.Classical GroupIso.F2ClMod

section NoChain

variable {D W : Type*} [Group D] [AddCommGroup W]

theorem opOf_mapDomain_right (ρ : Representation ℤ D W) (c : D →₀ ℤ) (g : D) :
    opOf ρ (c.mapDomain (· * g)) = opOf ρ c * ρ g := by
  rw [opOf, Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => add_smul _ _ _,
    opOf, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_mul, smul_mul_assoc]

theorem opOf_sub (ρ : Representation ℤ D W) (c c' : D →₀ ℤ) :
    opOf ρ (c - c') = opOf ρ c - opOf ρ c' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem opOf_single (ρ : Representation ℤ D W) (g : D) (k : ℤ) :
    opOf ρ (Finsupp.single g k) = k • ρ g :=
  Finsupp.sum_single_index (by simp)

/-- On a fixed vector, `Σ_g c_g ρ(g)` acts by the scalar `Σ_g c_g`. -/
theorem opOf_fixed (ρ : Representation ℤ D W) (c : D →₀ ℤ) {w : W} (hw : ∀ g, ρ g w = w) :
    opOf ρ c w = (c.sum fun _ k => k) • w := by
  rw [opOf, W4OddR.finsupp_sum_apply, Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun g _ => by rw [hw]

/-- Every element of the prime-field enveloping algebra is `Σ_g c_g ρ(g)`. -/
theorem exists_opOf_of_mem_envFp (ρ : Representation ℤ D W) {e : Module.End ℤ W}
    (he : e ∈ envFp ρ) : ∃ c, e = opOf ρ c := by
  induction he using AddSubgroup.closure_induction with
  | mem a ha =>
    obtain ⟨g, rfl⟩ := ha
    exact ⟨Finsupp.single g 1, by rw [opOf_single, one_smul]⟩
  | zero => exact ⟨0, (opOf_zero ρ).symm⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨c', rfl⟩ := hb
    exact ⟨c + c', (opOf_add ρ c c').symm⟩
  | neg a _ ha =>
    obtain ⟨c, rfl⟩ := ha
    refine ⟨-c, ?_⟩
    unfold opOf
    rw [Finsupp.sum_neg_index (fun _ => by simp)]
    simp only [neg_smul, Finsupp.sum, Finset.sum_neg_distrib]

/-- The fixed vectors `W^D`. -/
def fixAdd (ρ : Representation ℤ D W) : AddSubgroup W where
  carrier := {x | ∀ g, ρ g x = x}
  zero_mem' g := map_zero _
  add_mem' hx hy g := by simp [hx g, hy g]
  neg_mem' hx g := by simp [hx g]

theorem isInv_fixAdd (ρ : Representation ℤ D W) : IsInv ρ (fixAdd ρ) := fun g x hx h => by
  show ρ h (ρ g x) = ρ g x
  rw [hx g, hx h]

/-- A trivial simple subquotient of a semisimple module gives a nonzero fixed vector in its
numerator. -/
theorem exists_fixed_of_trivial (ρ : Representation ℤ D W) (hss : IsSemisimpleAdd ρ ⊤)
    {N P : AddSubgroup W} (hs : IsSimpleAdd ρ N P) (ht : ∀ g, ∀ x ∈ N, ρ g x - x ∈ P) :
    ∃ w ∈ N, w ≠ 0 ∧ ∀ g, ρ g w = w := by
  obtain ⟨X, hX, -, hXP, hXP'⟩ := hss P le_top hs.invP
  -- `X ⊓ N` complements `P` in `N`
  obtain ⟨n, hn, hnP⟩ := IsConcreteLE.exists_of_lt hs.lt
  have hnX : n ∈ X ⊔ P := by rw [hXP']; trivial
  obtain ⟨x, hx, q, hq, hxq⟩ := AddSubgroup.mem_sup.1 hnX
  have hxN : x ∈ N := by
    have : x = n - q := by rw [← hxq]; abel
    rw [this]; exact N.sub_mem hn (hs.lt.le hq)
  refine ⟨x, hxN, fun h0 => hnP ?_, fun g => ?_⟩
  · rw [← hxq, h0, zero_add]; exact hq
  · have h1 : ρ g x - x ∈ X ⊓ P := ⟨X.sub_mem (hX g x hx) hx, ht g x hxN⟩
    rw [hXP, AddSubgroup.mem_bot, sub_eq_zero] at h1
    exact h1

/-- **The trivial-type injective in the semisimple case** (`family:chain-injectives`): if the
finite module `W` of exponent `p` is semisimple and has a trivial simple subquotient, then `F_p`
with the trivial action satisfies the relations of `ρ` (it is a module over the enveloping algebra
`𝒜`) and is injective over `𝒜`. -/
theorem trivial_injective_of_semisimple [Finite D] [Finite W] {p : ℕ} [Fact p.Prime]
    (hp : ∀ x : W, p • x = 0) (ρ : Representation ℤ D W) (hss : IsSemisimpleAdd ρ ⊤)
    (htriv : ∃ N P : AddSubgroup W, IsSimpleAdd ρ N P ∧ ∀ g, ∀ x ∈ N, ρ g x - x ∈ P) :
    (∀ c : D →₀ ℤ, (c.sum fun g k => k • ρ g) = 0 →
      (c.sum fun g k => k • (1 : Representation ℤ D (ZMod p)) g) = 0) ∧
    IsAInjective ρ (1 : Representation ℤ D (ZMod p)) ⊤ ⊥ := by
  classical
  obtain ⟨N₀, P₀, hs₀, ht₀⟩ := htriv
  obtain ⟨w, -, hw0, hwfix⟩ := exists_fixed_of_trivial ρ hss hs₀ ht₀
  have hcast : ∀ k : ℤ, k • w = 0 → (k : ZMod p) = 0 := by
    intro k hk
    by_contra hne
    let _ := AddCommGroup.zmodModule hp
    apply hw0
    have : ((k : ZMod p)) • w = 0 := by
      rw [← Int.cast_smul_eq_zsmul (ZMod p) k w] at hk; exact hk
    have h3 : ((k : ZMod p)⁻¹ * (k : ZMod p)) • w = 0 := by rw [mul_smul, this, smul_zero]
    rwa [inv_mul_cancel₀ hne, one_smul] at h3
  refine ⟨fun c hc => ?_, ?_⟩
  · -- the relations hold on `F_p`: evaluate at the fixed vector `w`
    have h1 : opOf ρ c w = 0 := by rw [opOf, hc]; rfl
    rw [opOf_fixed ρ c hwfix] at h1
    have h2 := hcast _ h1
    ext z
    rw [W4OddR.finsupp_sum_apply]
    simp only [MonoidHom.one_apply, one_apply_eq_self, LinearMap.zero_apply]
    rw [Finsupp.sum, ← Finset.sum_smul, zsmul_eq_mul]
    simp only [Finsupp.sum] at h2
    rw [h2, zero_mul]
  -- the separating element
  obtain ⟨C, hC, -, hCF, hCF'⟩ := hss (fixAdd ρ) le_top (isInv_fixAdd ρ)
  have hdisj : CompDisjZ ρ (fixAdd ρ) C := by
    intro N P N' P' hN hN' hs hs' hq
    have ht : ∀ g, ∀ x ∈ N, ρ g x - x ∈ P := fun g x hx => by
      rw [hN hx g, sub_self]; exact P.zero_mem
    have ht' := hq.trivial hs.invN hs'.invN ht
    obtain ⟨v, hvN, hv0, hvfix⟩ := exists_fixed_of_trivial ρ hss hs' ht'
    have : v ∈ C ⊓ fixAdd ρ := ⟨hN' hvN, hvfix⟩
    rw [hCF, AddSubgroup.mem_bot] at this
    exact hv0 this
  obtain ⟨e, he, heF, heC⟩ := exists_sep p hp ρ (fixAdd ρ) C (isInv_fixAdd ρ) hC
    (by rw [inf_comm]; exact hCF) hdisj
  obtain ⟨c, rfl⟩ := exists_opOf_of_mem_envFp ρ he
  -- `e ρ(h) = e`
  have hrel : ∀ h : D, opOf ρ (c.mapDomain (· * h) - c) = 0 := by
    intro h
    rw [opOf_sub, opOf_mapDomain_right, sub_eq_zero]
    ext x
    have hx : x ∈ C ⊔ fixAdd ρ := by rw [hCF']; trivial
    obtain ⟨b, hb, a, ha, rfl⟩ := AddSubgroup.mem_sup.1 hx
    simp only [mul_apply_eq_comp, map_add]
    rw [ha h, heC _ (hC h b hb), heC b hb]
  -- `Σ c_g ≡ 1`
  have hε : ((c.sum fun _ k => k : ℤ) : ZMod p) = 1 := by
    have h1 := heF w hwfix
    rw [opOf_fixed ρ c hwfix] at h1
    have h2 : ((c.sum fun _ k => k) - 1 : ℤ) • w = 0 := by rw [sub_smul, h1, one_smul, sub_self]
    have := hcast _ h2
    rw [Int.cast_sub, Int.cast_one, sub_eq_zero] at this
    exact this
  intro U _ σ hσ U₀ hU₀ f _ hfeq
  have hU : ∀ u : U, p • u = 0 := by
    have h1 : opOf ρ (Finsupp.single 1 (p : ℤ)) = 0 := by
      rw [opOf_single, map_one]; ext x; simp [hp]
    have h2 := hσ _ h1
    intro u
    have := LinearMap.congr_fun h2 u
    simpa using this
  have hfix : ∀ g, ∀ u ∈ U₀, f (σ g u) = f u := fun g u hu => by
    have := hfeq g u hu
    rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  have hZp : ∀ z : ZMod p, p • z = 0 := fun z => by simp
  obtain ⟨F, hF⟩ := exists_extend_hom hU hZp U₀ (f.comp U₀.subtype)
  refine ⟨F.comp (opOf σ c).toAddMonoidHom, fun _ => trivial, fun h u => ?_, fun u hu => ?_⟩
  · have h1 := hσ _ (by rw [← opOf]; exact hrel h)
    rw [← opOf, opOf_sub, opOf_mapDomain_right, sub_eq_zero] at h1
    have e1 : opOf σ c (σ h u) = opOf σ c u := by
      rw [show opOf σ c (σ h u) = (opOf σ c * σ h) u from rfl, h1]
    show F (opOf σ c (σ h u)) - F (opOf σ c u) ∈ (⊥ : AddSubgroup (ZMod p))
    rw [e1, sub_self]
    exact AddSubgroup.zero_mem _
  · have hmem : opOf σ c u ∈ U₀ := by
      rw [opOf, W4OddR.finsupp_sum_apply, Finsupp.sum]
      exact sum_mem fun g _ => AddSubgroup.zsmul_mem _ (hU₀ g u hu) _
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe]
    rw [hF ⟨_, hmem⟩]
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype]
    rw [opOf, W4OddR.finsupp_sum_apply, map_finsuppSum]
    have : (c.sum fun g k => f (k • σ g u)) = (c.sum fun _ k => k : ℤ) • f u := by
      rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun g _ => by rw [map_zsmul, hfix g u hu]
    rw [this, ← Int.cast_smul_eq_zsmul (ZMod p), hε, one_smul, sub_self]
    exact AddSubgroup.zero_mem _

/-- **No trivial constituent, no trivial-type injective** (`family:chain-injectives`): if the finite module
`W` of exponent `p` has no trivial simple subquotient, then no module over its enveloping algebra
has a nonzero fixed vector (in particular `F_p` with the trivial action is not such a module). -/
theorem no_fixed_of_no_trivial [Finite D] [Finite W] {p : ℕ} [Fact p.Prime]
    (hp : ∀ x : W, p • x = 0) (ρ : Representation ℤ D W)
    (hno : ∀ N P : AddSubgroup W, IsSimpleAdd ρ N P → ¬∀ g, ∀ x ∈ N, ρ g x - x ∈ P)
    {U : Type*} [AddCommGroup U] (σ : Representation ℤ D U)
    (hσ : ∀ c : D →₀ ℤ, (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0)
    (u : U) (hu : ∀ g, σ g u = u) : u = 0 := by
  classical
  -- `W ⊕ F_p`, with `F_p` trivial
  let ρ₂ : Representation ℤ D (W × ZMod p) := Representation.prod ρ 1
  have hp₂ : ∀ x : W × ZMod p, p • x = 0 := fun x => Prod.ext (hp x.1) (by simp)
  let U₁ : AddSubgroup (W × ZMod p) := (⊤ : AddSubgroup W).prod ⊥
  let S₁ : AddSubgroup (W × ZMod p) := (⊥ : AddSubgroup W).prod ⊤
  have hU₁ : IsInv ρ₂ U₁ := fun g x hx =>
    ⟨trivial, by
      have h2 := AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 hx).2
      show ((1 : Representation ℤ D (ZMod p)) g) x.2 ∈ (⊥ : AddSubgroup (ZMod p))
      rw [h2, map_zero]; exact AddSubgroup.zero_mem _⟩
  have hS₁ : IsInv ρ₂ S₁ := fun g x hx =>
    ⟨by
      show ρ g x.1 ∈ (⊥ : AddSubgroup W)
      rw [AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 hx).1, map_zero]
      exact AddSubgroup.zero_mem _, trivial⟩
  have hdisj : CompDisjZ ρ₂ U₁ S₁ := by
    intro N P N' P' hN hN' hs hs' hq
    -- `N'/P'` is trivial
    have ht' : ∀ g, ∀ x ∈ N', ρ₂ g x - x ∈ P' := fun g x hx => by
      have hx1 : x.1 = 0 := AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 (hN' hx)).1
      have : ρ₂ g x = x := Prod.ext (by show ρ g x.1 = x.1; rw [hx1, map_zero]) rfl
      rw [this, sub_self]; exact P'.zero_mem
    have ht := hq.symm.trivial hs'.invN hs.invN ht'
    -- push `N/P` to `W` along the first projection
    have hinj : ∀ x ∈ U₁, ∀ y ∈ U₁, AddMonoidHom.fst W (ZMod p) x =
        AddMonoidHom.fst W (ZMod p) y → x = y := fun x hx y hy hxy =>
      Prod.ext hxy ((AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 hx).2).trans
        (AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 hy).2).symm)
    obtain ⟨hs₁, hq₁⟩ := simple_map_of_injOn (ρ := ρ₂) (ρ' := ρ) (AddMonoidHom.fst W (ZMod p))
      (fun g x => rfl) hN hinj hs
    exact hno _ _ hs₁ (hq₁.trivial hs.invN hs₁.invN ht)
  obtain ⟨e, he, heU, heS⟩ := exists_sep p hp₂ ρ₂ U₁ S₁ hU₁ hS₁ (by
    rw [eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    exact AddSubgroup.mem_bot.2 (Prod.ext (AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 hx2).1)
      (AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 hx1).2))) hdisj
  obtain ⟨c, rfl⟩ := exists_opOf_of_mem_envFp ρ₂ he
  -- `Σ c_g ρ(g) = 1` on `W` and `Σ c_g ≡ 0`
  have hW : opOf ρ c = 1 := by
    ext x
    have := heU (x, 0) ⟨trivial, AddSubgroup.mem_bot.2 rfl⟩
    have h1 := congrArg Prod.fst this
    rw [opOf, W4OddR.finsupp_sum_apply] at h1
    rw [opOf, W4OddR.finsupp_sum_apply]
    simpa [ρ₂, Finsupp.sum, Prod.fst_sum] using h1
  have hε : ((c.sum fun _ k => k : ℤ) : ZMod p) = 0 := by
    have := heS (0, 1) ⟨AddSubgroup.mem_bot.2 rfl, trivial⟩
    have h1 := congrArg Prod.snd this
    rw [opOf, W4OddR.finsupp_sum_apply] at h1
    simp only [ρ₂, Finsupp.sum, Prod.snd_sum, Prod.snd_zero] at h1
    rw [Finsupp.sum, Int.cast_sum]
    rw [← h1]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp
  -- the relation `1 - Σ c_g g`
  have hrel : opOf ρ (Finsupp.single 1 1 - c) = 0 := by
    rw [opOf_sub, opOf_single, map_one, one_smul, hW, sub_self]
  have h1 := hσ _ (by rw [← opOf]; exact hrel)
  rw [← opOf, opOf_sub, opOf_single, map_one, one_smul, sub_eq_zero] at h1
  have h2 := LinearMap.congr_fun h1 u
  rw [one_apply_eq_self, opOf_fixed σ c hu] at h2
  -- `p ∣ Σ c_g` and `p u = 0`
  have hU : p • u = 0 := by
    have h3 : opOf ρ (Finsupp.single 1 (p : ℤ)) = 0 := by
      rw [opOf_single, map_one]; ext x; simp [hp]
    have h4 := hσ _ h3
    have := LinearMap.congr_fun h4 u
    simpa using this
  obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hε
  rw [h2, hm, mul_comm, mul_smul, natCast_zsmul, hU, smul_zero]

/-- **`family:chain-injectives`, the no-chain clause** (`family:chain-injectives`, proof of `family:chain-injectives`): for
a finite module `W` of exponent `p` (the joint module under consideration) on which no nonsimple
chain is present, so that its action is semisimple:

1. if `W` has a trivial constituent, `F_p` with the trivial action is a module over the enveloping
   algebra, injective over it, and simple with trivial action (its own trivial socle): it is the
   trivial-type injective;
2. if `W` has no trivial constituent, no module over the enveloping algebra has a nonzero fixed
   vector, so there is no trivial type and that injective is omitted. -/
theorem family_chain_injectives_noChain [Finite D] [Finite W] {p : ℕ} [Fact p.Prime]
    (hp : ∀ x : W, p • x = 0) (ρ : Representation ℤ D W) (hss : IsSemisimpleAdd ρ ⊤) :
    ((∃ N P : AddSubgroup W, IsSimpleAdd ρ N P ∧ ∀ g, ∀ x ∈ N, ρ g x - x ∈ P) →
      (∀ c : D →₀ ℤ, (c.sum fun g k => k • ρ g) = 0 →
        (c.sum fun g k => k • (1 : Representation ℤ D (ZMod p)) g) = 0) ∧
      IsAInjective ρ (1 : Representation ℤ D (ZMod p)) ⊤ ⊥ ∧
      IsSimpleAdd (1 : Representation ℤ D (ZMod p)) ⊤ ⊥ ∧
      ∀ g (z : ZMod p), (1 : Representation ℤ D (ZMod p)) g z = z) ∧
    ((∀ N P : AddSubgroup W, IsSimpleAdd ρ N P → ¬∀ g, ∀ x ∈ N, ρ g x - x ∈ P) →
      ∀ (U : Type*) [AddCommGroup U] (σ : Representation ℤ D U),
        (∀ c : D →₀ ℤ, (c.sum fun g k => k • ρ g) = 0 → (c.sum fun g k => k • σ g) = 0) →
        ∀ u : U, (∀ g, σ g u = u) → u = 0) := by
  refine ⟨fun htriv => ?_, fun hno U _ σ hσ u hu => no_fixed_of_no_trivial hp ρ hno σ hσ u hu⟩
  obtain ⟨h1, h2⟩ := trivial_injective_of_semisimple hp ρ hss htriv
  refine ⟨h1, h2, ⟨bot_lt_iff_ne_bot.2 fun h => ?_, fun _ _ _ => trivial, fun g x hx => ?_,
    fun X _ _ _ => ?_⟩, fun g z => by simp⟩
  · have : (1 : ZMod p) ∈ (⊤ : AddSubgroup (ZMod p)) := trivial
    rw [h] at this
    exact one_ne_zero (AddSubgroup.mem_bot.1 this)
  · rw [AddSubgroup.mem_bot] at hx ⊢; rw [hx, map_zero]
  · have : Fact (Nat.card (ZMod p)).Prime := ⟨by rw [Nat.card_zmod]; exact Fact.out⟩
    exact X.eq_bot_or_eq_top_of_prime_card

end NoChain

end GroupIso.F4Inj
