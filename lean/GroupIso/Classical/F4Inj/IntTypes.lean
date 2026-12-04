import GroupIso.Classical.F2ClMod.Chain
import GroupIso.Classical.W4OddR.Emb.ChainGood
import GroupIso.Classical.CharTwo.P6bC2Img.DualRegular

/-!
# Indecomposable injectives through their socles, for `ℤ`-representations (wave F4, `Inj`)

Helpers for the classification clause of `family:binary-adjoint` ("The
indecomposable injective modules are the quotient models of Lemma `family:chain-injectives`"), in
the framework of `OddCharBase.lean` (`IsAInjective`, `IsSimpleAdd`, `QIso`): a module over the
prime-field enveloping algebra `𝒜` of `ρA` is a `ℤ`-representation `σ` satisfying the relations
`Σ c_g ρA(g) = 0`.

* `exists_extend_hom`, `exists_section_hom`: additive maps between groups of exponent `p` extend
  from subgroups, and have additive sections on their images (linear algebra over `F_p`).
* `exists_simple_sub`: a nonzero invariant subgroup of a finite module contains a simple one.
* `QIso.exists_map_bot`: an isomorphism `N/P ≅ S` onto a submodule is induced by an additive map.
* `types_of_socles`: **the comparison argument of `family:cogenerators`**. If each listed model
  `N_j/P_j` is injective over `𝒜` with essential socle `E_j/P_j`, and every simple submodule of a
  finite indecomposable injective `𝒜`-module `U` is isomorphic to some `E_j/P_j`, then `U` is
  isomorphic to some `N_j/P_j`. (Extend `E_j/P_j ≅ S ≤ U` to `N_j/P_j → U` by injectivity of `U`;
  essentiality makes it injective; injectivity of `N_j/P_j` gives a retraction; indecomposability
  of `U` makes it an isomorphism.)
* `simple_map_of_ker`, `good_of_qIso'`, `intGood_pi`: Jordan–Hölder steps; the composition
  factors of a finite power `W^τ` are those of `W`.
* `simple_subquot_pow`: a simple module over the enveloping algebra of `ρ` on an invariant `N` is
  isomorphic to a simple subquotient of the power `W^N` lying in `N^N` (the image of `𝒜` under
  `a ↦ (a x)_{x ∈ N}` maps onto it).

All proved; no axioms beyond Lean's core.
-/

namespace GroupIso.F4Inj

open GroupIso.Classical GroupIso.F2ClMod

/-! ## Linear algebra over `F_p` for groups of exponent `p` -/

section Hom

variable {W U : Type*} [AddCommGroup W] [AddCommGroup U]

theorem exists_extend_aux {p : ℕ} [Fact p.Prime] [Module (ZMod p) W] [Module (ZMod p) U]
    (X : AddSubgroup W) (f : X →+ U) : ∃ F : W →+ U, ∀ x : X, F x = f x := by
  let S : Submodule (ZMod p) W := AddSubgroup.toZModSubmodule p X
  let f' : S →+ U :=
    { toFun := fun x => f ⟨x.1, x.2⟩
      map_zero' := map_zero f
      map_add' := fun x y => map_add f ⟨x.1, x.2⟩ ⟨y.1, y.2⟩ }
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (f'.toZModLinearMap p)
  exact ⟨g.toAddMonoidHom, fun x => LinearMap.congr_fun hg ⟨x.1, x.2⟩⟩

/-- **Additive maps between groups of exponent `p` extend from subgroups.** -/
theorem exists_extend_hom {p : ℕ} [Fact p.Prime] (hW : ∀ x : W, p • x = 0)
    (hU : ∀ x : U, p • x = 0) (X : AddSubgroup W) (f : X →+ U) :
    ∃ F : W →+ U, ∀ x : X, F x = f x := by
  let _ := AddCommGroup.zmodModule hW
  let _ := AddCommGroup.zmodModule hU
  exact exists_extend_aux (p := p) X f

theorem exists_section_aux {p : ℕ} [Fact p.Prime] [Module (ZMod p) W] [Module (ZMod p) U]
    (φ : W →+ U) : ∃ s : U →+ W, ∀ w, φ (s (φ w)) = φ w := by
  let φ' : W →ₗ[ZMod p] U := φ.toZModLinearMap p
  obtain ⟨g, hg⟩ := φ'.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict φ')
  obtain ⟨g', hg'⟩ := LinearMap.exists_extend g
  refine ⟨g'.toAddMonoidHom, fun w => ?_⟩
  have h1 := LinearMap.congr_fun hg' ⟨φ w, ⟨w, rfl⟩⟩
  have h2 := LinearMap.congr_fun hg ⟨φ w, ⟨w, rfl⟩⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h1 h2
  change φ' (g' (φ w)) = φ w
  rw [h1]
  exact congrArg Subtype.val h2

/-- **An additive map between groups of exponent `p` has an additive section on its image.** -/
theorem exists_section_hom {p : ℕ} [Fact p.Prime] (hW : ∀ x : W, p • x = 0)
    (hU : ∀ x : U, p • x = 0) (φ : W →+ U) : ∃ s : U →+ W, ∀ w, φ (s (φ w)) = φ w := by
  let _ := AddCommGroup.zmodModule hW
  let _ := AddCommGroup.zmodModule hU
  exact exists_section_aux (p := p) φ

end Hom

section Generic

variable {D W W' U : Type*} [Group D] [AddCommGroup W] [AddCommGroup W'] [AddCommGroup U]

/-- `U` is an indecomposable module: nonzero, and not the direct sum of two nonzero invariant
subgroups. -/
def IsIndecAdd (σ : Representation ℤ D U) : Prop :=
  (⊥ : AddSubgroup U) ≠ ⊤ ∧ ∀ X Y : AddSubgroup U, IsInv σ X → IsInv σ Y → X ⊓ Y = ⊥ →
    X ⊔ Y = ⊤ → X = ⊥ ∨ Y = ⊥

/-- Every nonzero invariant subgroup of a finite module contains a simple invariant subgroup (one
of least order). -/
theorem exists_simple_sub [Finite U] (σ : Representation ℤ D U) (X : AddSubgroup U)
    (hX : IsInv σ X) (hX0 : X ≠ ⊥) : ∃ S ≤ X, IsSimpleAdd σ S ⊥ := by
  classical
  have hex : ∃ n, ∃ S ≤ X, IsInv σ S ∧ S ≠ ⊥ ∧ Nat.card S = n := ⟨_, X, le_rfl, hX, hX0, rfl⟩
  obtain ⟨S, hSX, hS, hS0, hcard⟩ := Nat.find_spec hex
  refine ⟨S, hSX, ⟨bot_lt_iff_ne_bot.2 hS0, hS, fun g x hx => ?_, fun Y _ hYS hYinv => ?_⟩⟩
  · rw [AddSubgroup.mem_bot] at hx ⊢; rw [hx, map_zero]
  · by_cases hY0 : Y = ⊥
    · exact Or.inl hY0
    · right
      have hmin := Nat.find_min' hex ⟨Y, hYS.trans hSX, hYinv, hY0, rfl⟩
      rw [← hcard] at hmin
      exact AddSubgroup.eq_of_le_of_card_ge hYS hmin

/-- An isomorphism `N/P ≅ S/0` onto a submodule `S` is induced by an additive map `h`: `h` maps
`N` onto `S`, its kernel on `N` is `P`, and it is equivariant on `N`. -/
theorem QIso.exists_map_bot {p : ℕ} [Fact p.Prime] (hW' : ∀ x : W', p • x = 0)
    (hU : ∀ x : U, p • x = 0) {ρ' : Representation ℤ D W'} {σ : Representation ℤ D U}
    {N P : AddSubgroup W'} {S : AddSubgroup U} (hN : IsInv ρ' N) (hS : IsInv σ S)
    (h : QIso ρ' N P σ S ⊥) :
    ∃ f : W' →+ U, (∀ x ∈ N, f x ∈ S) ∧ (∀ x ∈ N, f x = 0 ↔ x ∈ P) ∧
      (∀ y ∈ S, ∃ x ∈ N, f x = y) ∧ ∀ g, ∀ x ∈ N, f (ρ' g x) = σ g (f x) := by
  obtain ⟨e, he⟩ := h
  -- `S ⧸ 0 ≃ S`
  let e₀ : (S ⧸ (⊥ : AddSubgroup U).addSubgroupOf S) ≃+ S :=
    (QuotientAddGroup.quotientAddEquivOfEq (AddSubgroup.bot_addSubgroupOf S)).trans
      (QuotientAddGroup.quotientBot)
  have he₀ : ∀ y : S, e₀ (QuotientAddGroup.mk y) = y := fun y => rfl
  have he₀' : ∀ q, QuotientAddGroup.mk (e₀ q) = q := fun q => by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [he₀]
  let h₀ : N →+ U := S.subtype.comp (e₀.toAddMonoidHom.comp
    (e.toAddMonoidHom.comp (QuotientAddGroup.mk' (P.addSubgroupOf N))))
  have hh₀ : ∀ x : N, h₀ x = (e₀ (e (QuotientAddGroup.mk x)) : U) := fun _ => rfl
  obtain ⟨f, hf⟩ := exists_extend_hom hW' hU N h₀
  have hfx : ∀ x (hx : x ∈ N), f x = (e₀ (e (QuotientAddGroup.mk ⟨x, hx⟩)) : U) :=
    fun x hx => hf ⟨x, hx⟩
  refine ⟨f, fun x hx => by rw [hfx x hx]; exact (e₀ _).2, fun x hx => ?_, fun y hy => ?_,
    fun g x hx => ?_⟩
  · rw [hfx x hx]
    constructor
    · intro h0
      have h1 : e₀ (e (QuotientAddGroup.mk ⟨x, hx⟩)) = 0 := Subtype.ext h0
      rw [AddEquiv.map_eq_zero_iff, AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff,
        AddSubgroup.mem_addSubgroupOf] at h1
      exact h1
    · intro hP
      have : (QuotientAddGroup.mk ⟨x, hx⟩ : N ⧸ P.addSubgroupOf N) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 ((AddSubgroup.mem_addSubgroupOf).2 hP)
      rw [this, map_zero, map_zero]; rfl
  · obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (e.symm (QuotientAddGroup.mk ⟨y, hy⟩))
    refine ⟨x, x.2, ?_⟩
    rw [hfx x x.2]
    have : (QuotientAddGroup.mk ⟨(x : W'), x.2⟩ : N ⧸ P.addSubgroupOf N) =
        e.symm (QuotientAddGroup.mk ⟨y, hy⟩) := hx
    rw [this, AddEquiv.apply_symm_apply, he₀]
  · rw [hfx x hx, hfx _ (hN g x hx)]
    set y : S := e₀ (e (QuotientAddGroup.mk ⟨x, hx⟩))
    have h1 : e (QuotientAddGroup.mk ⟨x, hx⟩) = QuotientAddGroup.mk y := (he₀' _).symm
    have h2 := he g ⟨x, hx⟩ ⟨ρ' g x, hN g x hx⟩ y ⟨σ g y, hS g y y.2⟩ rfl rfl h1
    rw [h2, he₀]

/-! ## The comparison argument -/

/-- **Every indecomposable injective is a listed model** (the comparison argument of
`family:cogenerators`, for `ℤ`-representations of exponent `p`). Let `N_j/P_j` (`j ∈ ι`) be invariant
subquotients of `ρ'` on which the relations of `ρA` hold, each injective over the enveloping algebra
`𝒜` of `ρA`, with essential socle `E_j/P_j` (every invariant `X` with `P_j < X ≤ N_j` contains
`E_j`). Let `U` be a finite indecomposable injective `𝒜`-module of exponent `p` whose simple
submodules are each isomorphic to some `E_j/P_j`. Then `U ≅ N_j/P_j` for some `j`. -/
theorem types_of_socles {W' WA : Type} [AddCommGroup W'] [AddCommGroup WA] {ι : Type*}
    {p : ℕ} [Fact p.Prime] (ρA : Representation ℤ D WA) (ρ' : Representation ℤ D W')
    (hW' : ∀ x : W', p • x = 0) (N P E : ι → AddSubgroup W')
    (hN : ∀ j, IsInv ρ' (N j)) (hP : ∀ j, IsInv ρ' (P j)) (hE : ∀ j, IsInv ρ' (E j))
    (hPE : ∀ j, P j ≤ E j) (hEN : ∀ j, E j ≤ N j)
    (hess : ∀ j (X : AddSubgroup W'), IsInv ρ' X → P j < X → X ≤ N j → E j ≤ X)
    (hrel : ∀ j, W4OddR.RelOn ρ' ρA (N j)) (hinj : ∀ j, IsAInjective ρA ρ' (N j) (P j))
    {U : Type} [AddCommGroup U] [Finite U] (σ : Representation ℤ D U)
    (hU : ∀ x : U, p • x = 0)
    (hσ : ∀ c : D →₀ ℤ, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • σ g) = 0)
    (hUinj : IsAInjective ρA σ ⊤ ⊥) (hind : IsIndecAdd σ)
    (hsimple : ∀ S : AddSubgroup U, IsSimpleAdd σ S ⊥ → ∃ j, QIso ρ' (E j) (P j) σ S ⊥) :
    ∃ j, QIso σ ⊤ ⊥ ρ' (N j) (P j) := by
  classical
  obtain ⟨S, -, hS⟩ := exists_simple_sub σ ⊤ (fun _ _ _ => trivial) hind.1.symm
  obtain ⟨j, hq⟩ := hsimple S hS
  obtain ⟨h, hhS, hh0, hhsurj, hheq⟩ := QIso.exists_map_bot hW' hU (hE j) hS.invN hq
  -- a nonzero element of `S` and a preimage in `E_j \ P_j`
  obtain ⟨s, hsS, hs0⟩ : ∃ s ∈ S, s ≠ 0 := by
    obtain ⟨s, hs, hs0⟩ := IsConcreteLE.exists_of_lt hS.lt
    exact ⟨s, hs, fun h => hs0 (by rw [h]; exact AddSubgroup.zero_mem _)⟩
  obtain ⟨y, hyE, hys⟩ := hhsurj s hsS
  -- the source `N_j` as a module over `𝒜`
  set V := N j
  let σV : Representation ℤ D V := W4OddR.subRep ρ' (hN j)
  have hσV : ∀ c : D →₀ ℤ, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • σV g) = 0 :=
    fun c hc => W4OddR.subRep_rel (hN j) (hrel j) c hc
  let V₀ : AddSubgroup V := (E j).addSubgroupOf V
  have hV₀ : IsInv σV V₀ := fun g x hx => hE j g x hx
  -- extend `E_j → S ≤ U` to `φ : N_j → U`
  obtain ⟨φ, -, hφeq, hφE⟩ := hUinj V σV hσV V₀ hV₀ (h.comp V.subtype) (fun _ _ => trivial)
    (fun g x hx => by
      rw [AddSubgroup.mem_bot, sub_eq_zero]
      exact hheq g x hx)
  have hφeq' : ∀ g v, φ (σV g v) = σ g (φ v) := fun g v => by
    have := hφeq g v; rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  have hφE' : ∀ v : V, (v : W') ∈ E j → φ v = h v := fun v hv => by
    have := hφE v hv; rwa [AddSubgroup.mem_bot, sub_eq_zero] at this
  have hφP : ∀ v : V, (v : W') ∈ P j → φ v = 0 := fun v hv => by
    rw [hφE' v (hPE j hv)]; exact (hh0 v (hPE j hv)).2 hv
  -- `φ` is injective modulo `P_j` (essential socle)
  have hker : ∀ v : V, φ v = 0 → (v : W') ∈ P j := by
    let X : AddSubgroup W' := P j ⊔ φ.ker.map V.subtype
    have hXinv : IsInv ρ' X := isInv_sup (hP j) (by
      rintro g _ ⟨v, hv, rfl⟩
      refine ⟨σV g v, ?_, rfl⟩
      have hv' : φ v = 0 := hv
      show φ (σV g v) = 0
      rw [hφeq', hv', map_zero])
    have hXle : X ≤ P j := by
      by_contra hne
      have hlt : P j < X := lt_of_le_of_ne le_sup_left fun heq => hne heq.ge
      have hXN : X ≤ N j := sup_le ((hPE j).trans (hEN j)) (by
        rintro _ ⟨v, -, rfl⟩; exact v.2)
      have hyX := hess j X hXinv hlt hXN hyE
      obtain ⟨q, hq, _, ⟨k, hk, rfl⟩, hqk⟩ := AddSubgroup.mem_sup.1 hyX
      have hqN : q ∈ N j := hEN j (hPE j hq)
      have e1 : (⟨y, hEN j hyE⟩ : V) = ⟨q, hqN⟩ + k := Subtype.ext (by simp [← hqk])
      have h1 : φ ⟨y, hEN j hyE⟩ = 0 := by
        rw [e1, map_add, hφP ⟨q, hqN⟩ hq, (AddMonoidHom.mem_ker).1 hk, add_zero]
      rw [hφE' ⟨y, hEN j hyE⟩ hyE] at h1
      exact hs0 (by rw [← hys]; exact h1)
    intro v hv
    exact hXle (AddSubgroup.mem_sup_right ⟨v, hv, rfl⟩)
  -- a retraction `r : U → N_j/P_j` from injectivity of `N_j/P_j`
  have hVp : ∀ v : V, p • v = 0 := fun v => Subtype.ext (by simp [hW'])
  obtain ⟨sct, hsct⟩ := exists_section_hom hVp hU φ
  have hsct' : ∀ v : V, ((sct (φ v) : V) : W') - v ∈ P j := fun v => by
    apply hker (sct (φ v) - v)
    rw [map_sub, hsct, sub_self]
  let r₀ : U →+ W' := V.subtype.comp sct
  have hrange : IsInv σ φ.range := by
    rintro g _ ⟨v, rfl⟩; exact ⟨σV g v, hφeq' g v⟩
  obtain ⟨r, hrN, hreq, hrφ⟩ := hinj j U σ hσ φ.range hrange r₀ (fun u _ => (sct u).2)
    (by
      rintro g _ ⟨v, rfl⟩
      rw [← hφeq']
      have h1 := hsct' (σV g v)
      have h2 : ρ' g ((sct (φ v) : V) : W') - ρ' g v ∈ P j := by
        rw [← map_sub]; exact hP j g _ (hsct' v)
      have : r₀ (φ (σV g v)) - ρ' g (r₀ (φ v)) =
          (((sct (φ (σV g v)) : V) : W') - (σV g v : W')) -
            (ρ' g ((sct (φ v) : V) : W') - ρ' g v) := by
        simp only [r₀, AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype]
        rw [W4OddR.subRep_apply]; abel
      rw [this]
      exact (P j).sub_mem h1 h2)
  have hrv : ∀ v : V, r (φ v) - v ∈ P j := fun v => by
    have h1 := hrφ (φ v) ⟨v, rfl⟩
    have : r (φ v) - v = (r (φ v) - r₀ (φ v)) + (((sct (φ v) : V) : W') - v) := by
      simp only [r₀, AddMonoidHom.coe_comp, Function.comp_apply, AddSubgroup.coe_subtype]; abel
    rw [this]; exact (P j).add_mem h1 (hsct' v)
  -- `U = φ(N_j) ⊕ ker r`
  let K : AddSubgroup U := (P j).comap r
  have hKinv : IsInv σ K := fun g u hu => by
    show r (σ g u) ∈ P j
    have : r (σ g u) = (r (σ g u) - ρ' g (r u)) + ρ' g (r u) := by abel
    rw [this]; exact (P j).add_mem (hreq g u) (hP j g _ hu)
  have hK0 : K = ⊥ := by
    rcases hind.2 K φ.range hKinv hrange (by
        rw [eq_bot_iff]
        rintro u ⟨hu, v, rfl⟩
        have hvP : (v : W') ∈ P j := by
          have : (v : W') = r (φ v) - (r (φ v) - v) := by abel
          rw [this]; exact (P j).sub_mem hu (hrv v)
        rw [AddSubgroup.mem_bot, hφP v hvP])
      (by
        rw [eq_top_iff]
        intro u _
        set v : V := ⟨r u, hrN u⟩
        have hu : u = (u - φ v) + φ v := by abel
        rw [hu]
        refine AddSubgroup.add_mem_sup ?_ ⟨v, rfl⟩
        show r (u - φ v) ∈ P j
        have : r (u - φ v) = -(r (φ v) - v) := by rw [map_sub]; simp [v]
        rw [this]; exact (P j).neg_mem (hrv v)) with h1 | h2
    · exact h1
    · exfalso
      have : φ ⟨y, hEN j hyE⟩ ∈ φ.range := ⟨_, rfl⟩
      rw [h2, AddSubgroup.mem_bot, hφE' _ hyE] at this
      exact hs0 (by rw [← hys]; exact this)
  refine ⟨j, qIso_of_map (hP j) r (fun u _ => hrN u) (fun u _ => ⟨fun hu => ?_, fun hu => ?_⟩)
    (fun x hx => ⟨φ ⟨x, hx⟩, trivial, hrv ⟨x, hx⟩⟩) (fun g u _ => hreq g u)⟩
  · have : u ∈ K := hu
    rw [hK0] at this; exact this
  · rw [AddSubgroup.mem_bot.1 hu, map_zero]; exact (P j).zero_mem

/-! ## Composition factors of powers -/

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  {Hρ : ∀ i, Representation ℤ D (V i)} {HN HP : ∀ i, AddSubgroup (V i)}

/-- A simple subquotient along an equivariant additive map whose kernel on `N` lies in `P`. -/
theorem simple_map_of_ker {ρ : Representation ℤ D W} {ρ' : Representation ℤ D W'}
    (f : W →+ W') (hf : ∀ g x, f (ρ g x) = ρ' g (f x)) {N P : AddSubgroup W}
    (hker : ∀ x ∈ N, f x = 0 → x ∈ P) (hs : IsSimpleAdd ρ N P) :
    IsSimpleAdd ρ' (N.map f) (P.map f) ∧ QIso ρ N P ρ' (N.map f) (P.map f) := by
  have hPN := hs.lt.le
  have hmemP : ∀ x ∈ N, f x ∈ P.map f → x ∈ P := by
    rintro x hx ⟨q, hq, he⟩
    have h1 : x - q ∈ P := hker _ (N.sub_mem hx (hPN hq)) (by rw [map_sub, he, sub_self])
    have : x = (x - q) + q := by abel
    rw [this]; exact P.add_mem h1 hq
  have hinvP : IsInv ρ' (P.map f) := by
    rintro g _ ⟨q, hq, rfl⟩
    exact ⟨ρ g q, hs.invP g q hq, hf g q⟩
  refine ⟨⟨lt_of_le_of_ne (AddSubgroup.map_mono hPN) fun heq => ?_, ?_, hinvP,
    fun Z hPZ hZN hZ => ?_⟩, ?_⟩
  · refine hs.lt.not_ge fun n hn => hmemP n hn ?_
    rw [heq]; exact ⟨n, hn, rfl⟩
  · rintro g _ ⟨n, hn, rfl⟩
    exact ⟨ρ g n, hs.invN g n hn, hf g n⟩
  · set Z' := Z.comap f ⊓ N
    have h1 : P ≤ Z' := fun q hq => ⟨hPZ ⟨q, hq, rfl⟩, hPN hq⟩
    have h3 : IsInv ρ Z' := fun g x hx => ⟨by
      change f (ρ g x) ∈ Z
      rw [hf]; exact hZ g _ hx.1, hs.invN g x hx.2⟩
    have hZe : Z = Z'.map f := by
      refine le_antisymm (fun z hz => ?_) ?_
      · obtain ⟨n, hn, rfl⟩ := hZN hz
        exact ⟨n, ⟨hz, hn⟩, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩; exact hx.1
    rcases hs.simple Z' h1 inf_le_right h3 with h | h
    · left; rw [hZe, h]
    · right; rw [hZe, h]
  · refine qIso_of_map hinvP f (fun x hx => ⟨x, hx, rfl⟩)
      (fun x hx => ⟨hmemP x hx, fun h => ⟨x, h, rfl⟩⟩) ?_ (fun g x _ => by simp [hf])
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n, hn, by simp⟩

/-- `Good` transfers along isomorphisms of subquotients of different representations. -/
theorem good_of_qIso' {ρ : Representation ℤ D W} {ρ' : Representation ℤ D W'}
    {N P : AddSubgroup W} {N' P' : AddSubgroup W'} (hq : QIso ρ N P ρ' N' P') (hN : IsInv ρ N)
    (hN' : IsInv ρ' N') (hg : Good Hρ HN HP ρ' N' P') : Good Hρ HN HP ρ N P := by
  rcases hg with ht | ⟨i, hi⟩
  · exact Or.inl (hq.symm.trivial hN' hN ht)
  · exact Or.inr ⟨i, hq.trans hi hN'⟩

/-- `IntGood` between equal endpoints. -/
theorem intGood_refl {ρ : Representation ℤ D W} (L : AddSubgroup W) :
    IntGood Hρ HN HP ρ L L :=
  fun _ _ hLP hNH hs => absurd (hNH.trans hLP) hs.lt.not_ge

/-- **The composition factors of a finite power are those of the factor**: if every simple
subquotient between `L` and `H` is `Good`, so is every simple subquotient between `L^τ` and `H^τ`
in the power `W^τ` (diagonal action). -/
theorem intGood_pi {τ : Type*} [Finite τ] {ρ : Representation ℤ D W} {L H : AddSubgroup W}
    (hL : IsInv ρ L) (hH : IsInv ρ H) (hLH : L ≤ H) (h : IntGood Hρ HN HP ρ L H) :
    IntGood Hρ HN HP (P6bC2Img.piRep τ ρ) (AddSubgroup.pi Set.univ fun _ => L)
      (AddSubgroup.pi Set.univ fun _ => H) := by
  classical
  have := Fintype.ofFinite τ
  let Y : Finset τ → AddSubgroup (τ → W) := fun F =>
    AddSubgroup.pi Set.univ fun x => if x ∈ F then H else L
  have hmemY : ∀ F y, y ∈ Y F ↔ ∀ x, y x ∈ (if x ∈ F then H else L) :=
    fun _ _ => ⟨fun h x => h x trivial, fun h x _ => h x⟩
  have hY : ∀ F, IsInv (P6bC2Img.piRep τ ρ) (Y F) := fun F g y hy => by
    refine (hmemY F _).2 fun x => ?_
    have := (hmemY F y).1 hy x
    rw [P6bC2Img.piRep_apply]
    split_ifs at this ⊢
    · exact hH g _ this
    · exact hL g _ this
  have hstep : ∀ F, ∀ a ∉ F, IntGood Hρ HN HP (P6bC2Img.piRep τ ρ) (Y F) (Y (insert a F)) := by
    intro F a ha N P hFP hNF hs
    let ev : (τ → W) →+ W := Pi.evalAddMonoidHom (fun _ => W) a
    have hev : ∀ g y, ev (P6bC2Img.piRep τ ρ g y) = ρ g (ev y) := fun _ _ => rfl
    have hker : ∀ y ∈ N, ev y = 0 → y ∈ P := fun y hy hy0 => by
      refine hFP ((hmemY F y).2 fun x => ?_)
      by_cases hxa : x = a
      · subst hxa
        have : y x = 0 := hy0
        rw [this]; split_ifs; exact AddSubgroup.zero_mem _
      · have := (hmemY _ y).1 (hNF hy) x
        simp only [Finset.mem_insert, hxa, false_or] at this
        exact this
    obtain ⟨hs', hq⟩ := simple_map_of_ker ev hev hker hs
    refine good_of_qIso' hq hs.invN hs'.invN (h _ _ (fun l hl => ?_) (fun w hw => ?_) hs')
    · refine ⟨Pi.single a l, hFP ((hmemY F _).2 fun x => ?_), by simp [ev]⟩
      by_cases hxa : x = a
      · subst hxa; simp [ha, hl]
      · rw [Pi.single_eq_of_ne hxa]; split_ifs <;> exact AddSubgroup.zero_mem _
    · obtain ⟨y, hy, rfl⟩ := hw
      have := (hmemY _ y).1 (hNF hy) a
      simp only [Finset.mem_insert, true_or, ite_true] at this
      exact this
  have hmono : ∀ F, AddSubgroup.pi Set.univ (fun _ => L) ≤ Y F := fun F y hy =>
    (hmemY F y).2 fun x => by
    have : y x ∈ L := hy x trivial
    split_ifs
    · exact hLH this
    · exact this
  have hall : ∀ F : Finset τ, IntGood Hρ HN HP (P6bC2Img.piRep τ ρ)
      (AddSubgroup.pi Set.univ fun _ => L) (Y F) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      have : Y ∅ = AddSubgroup.pi Set.univ fun _ => L := by
        simp only [Y, Finset.notMem_empty, ite_false]
      rw [this]; exact intGood_refl _
    | insert a F ha ih =>
      refine intGood_trans (hmono F) (fun y hy => (hmemY _ y).2 fun x => ?_) (hY F) ih
        (hstep F a ha)
      have := (hmemY F y).1 hy x
      by_cases hx : x ∈ F
      · simp only [hx, ite_true] at this
        simp [hx, this]
      · simp only [hx, ite_false] at this
        split_ifs
        · exact hLH this
        · exact this
  have : Y Finset.univ = AddSubgroup.pi Set.univ fun _ => H := by
    simp only [Y, Finset.mem_univ, ite_true]
  rw [← this]; exact hall _

/-! ## Simple modules over the enveloping algebra -/

/-- The operator `Σ_g c_g ρ(g)`. -/
def opOf (ρ : Representation ℤ D W) (c : D →₀ ℤ) : Module.End ℤ W := c.sum fun g k => k • ρ g

theorem opOf_add (ρ : Representation ℤ D W) (c c' : D →₀ ℤ) :
    opOf ρ (c + c') = opOf ρ c + opOf ρ c' :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => add_smul _ _ _

theorem opOf_zero (ρ : Representation ℤ D W) : opOf ρ 0 = 0 := Finsupp.sum_zero_index

theorem opOf_mapDomain (ρ : Representation ℤ D W) (c : D →₀ ℤ) (g : D) :
    opOf ρ (c.mapDomain (g * ·)) = ρ g * opOf ρ c := by
  rw [opOf, Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => add_smul _ _ _,
    opOf, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [map_mul, mul_smul_comm]

/-- **A simple module over the enveloping algebra of `ρ` on `N` is a composition factor of a
power of `N`**: it is isomorphic to a simple subquotient `N'/P'` of the diagonal action on
`W^N` with `N' ≤ N^N` (the image of the cyclic submodule `𝒜 · (x)_{x ∈ N}`). -/
theorem simple_subquot_pow {p : ℕ} [Fact p.Prime] (ρ : Representation ℤ D W)
    (hW : ∀ x : W, p • x = 0) {N : AddSubgroup W} (hN : IsInv ρ N) (σ : Representation ℤ D U)
    (hU : ∀ x : U, p • x = 0)
    (hσ : ∀ c : D →₀ ℤ, (c.sum fun g k => k • W4OddR.subRep ρ hN g) = 0 →
      (c.sum fun g k => k • σ g) = 0)
    {S : AddSubgroup U} (hS : IsSimpleAdd σ S ⊥) :
    ∃ N' P' : AddSubgroup (N → W), N' ≤ AddSubgroup.pi Set.univ (fun _ => N) ∧
      IsSimpleAdd (P6bC2Img.piRep N ρ) N' P' ∧ QIso (P6bC2Img.piRep N ρ) N' P' σ S ⊥ := by
  classical
  obtain ⟨s, hsS, hs0⟩ : ∃ s ∈ S, s ≠ 0 := by
    obtain ⟨s, hs, hs0⟩ := IsConcreteLE.exists_of_lt hS.lt
    exact ⟨s, hs, fun h => hs0 (by rw [h]; exact AddSubgroup.zero_mem _)⟩
  let Ψ : (D →₀ ℤ) →+ (N → W) :=
    { toFun := fun c x => opOf ρ c x
      map_zero' := by funext x; simp [opOf_zero]
      map_add' := fun c c' => by funext x; simp [opOf_add] }
  let ΨS : (D →₀ ℤ) →+ U :=
    { toFun := fun c => opOf σ c s
      map_zero' := by simp [opOf_zero]
      map_add' := fun c c' => by simp [opOf_add] }
  have hΨ : ∀ c x, Ψ c x = opOf ρ c x := fun _ _ => rfl
  have hΨS : ∀ c, ΨS c = opOf σ c s := fun _ => rfl
  have hΨg : ∀ g c, P6bC2Img.piRep N ρ g (Ψ c) = Ψ (c.mapDomain (g * ·)) := fun g c => by
    funext x; rw [P6bC2Img.piRep_apply, hΨ, hΨ, opOf_mapDomain]; rfl
  have hΨSg : ∀ g c, σ g (ΨS c) = ΨS (c.mapDomain (g * ·)) := fun g c => by
    rw [hΨS, hΨS, opOf_mapDomain]; rfl
  -- the relations of `𝒜` hold on `σ`
  have hkerle : Ψ.ker ≤ ΨS.ker := by
    intro c hc
    rw [AddMonoidHom.mem_ker] at hc ⊢
    have h1 : (c.sum fun g k => k • W4OddR.subRep ρ hN g) = 0 := by
      ext x
      have := congrFun hc x
      rw [hΨ] at this
      rw [W4OddR.finsupp_sum_apply]
      change N.subtype (c.sum fun g k => k • W4OddR.subRep ρ hN g x) = 0
      rw [map_finsuppSum]
      simp only [map_zsmul, AddSubgroup.coe_subtype, W4OddR.subRep_apply]
      rw [← W4OddR.finsupp_sum_apply]
      exact this
    have h2 := hσ c h1
    rw [hΨS, opOf, h2]
    rfl
  -- the map `Θ : 𝒜 · ι → U`, extended to `W^N`
  let Θ : Ψ.range →+ U := (QuotientAddGroup.lift Ψ.ker ΨS hkerle).comp
    (QuotientAddGroup.quotientKerEquivRange Ψ).symm.toAddMonoidHom
  have hΘ : ∀ c, Θ ⟨Ψ c, c, rfl⟩ = ΨS c := fun c => by
    have : (QuotientAddGroup.quotientKerEquivRange Ψ).symm ⟨Ψ c, c, rfl⟩ =
        QuotientAddGroup.mk c := by
      rw [AddEquiv.symm_apply_eq]; rfl
    simp only [Θ, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.coe_toAddMonoidHom, this]
    rfl
  have hWN : ∀ y : N → W, p • y = 0 := fun y => by funext x; simp [hW]
  obtain ⟨f, hf⟩ := exists_extend_hom hWN hU Ψ.range Θ
  have hfΨ : ∀ c, f (Ψ c) = ΨS c := fun c => by rw [hf ⟨Ψ c, c, rfl⟩, hΘ]
  -- `ΨS` maps onto `S`
  have hSrange : ∀ y ∈ S, ∃ c, ΨS c = y := by
    have hRinv : IsInv σ ΨS.range := by
      rintro g _ ⟨c, rfl⟩; exact ⟨_, (hΨSg g c).symm⟩
    have hRS : ΨS.range ≤ S := by
      rintro _ ⟨c, rfl⟩
      rw [hΨS, opOf, W4OddR.finsupp_sum_apply, Finsupp.sum]
      exact sum_mem fun g _ => AddSubgroup.zsmul_mem _ (hS.invN g s hsS) _
    rcases hS.simple ΨS.range bot_le hRS hRinv with h0 | hR
    · exfalso
      have : ΨS (Finsupp.single 1 1) ∈ ΨS.range := ⟨_, rfl⟩
      rw [h0, AddSubgroup.mem_bot, hΨS, opOf, Finsupp.sum_single_index (by simp), one_smul,
        map_one] at this
      exact hs0 this
    · intro y hy; rw [← hR] at hy; exact hy
  set N' := Ψ.range
  set P' := ΨS.ker.map Ψ
  have hN'inv : IsInv (P6bC2Img.piRep N ρ) N' := by
    rintro g _ ⟨c, rfl⟩; exact ⟨_, (hΨg g c).symm⟩
  have hP'inv : IsInv (P6bC2Img.piRep N ρ) P' := by
    rintro g _ ⟨c, hc, rfl⟩
    refine ⟨c.mapDomain (g * ·), ?_, (hΨg g c).symm⟩
    have hc' : ΨS c = 0 := hc
    show ΨS _ = 0
    rw [← hΨSg, hc', map_zero]
  have hfP : ∀ y ∈ N', f y = 0 ↔ y ∈ P' := by
    rintro _ ⟨c, rfl⟩
    rw [hfΨ]
    constructor
    · intro h; exact ⟨c, h, rfl⟩
    · rintro ⟨c', hc', he⟩
      have hc'' : ΨS c' = 0 := hc'
      rw [← hfΨ, ← he, hfΨ]; exact hc''
  have hfeq : ∀ g, ∀ y ∈ N', f (P6bC2Img.piRep N ρ g y) = σ g (f y) := by
    rintro g _ ⟨c, rfl⟩
    rw [hΨg, hfΨ, hfΨ, hΨSg]
  have hfS : ∀ y ∈ N', f y ∈ S := by
    rintro _ ⟨c, rfl⟩
    rw [hfΨ, hΨS, opOf, W4OddR.finsupp_sum_apply, Finsupp.sum]
    exact sum_mem fun g _ => AddSubgroup.zsmul_mem _ (hS.invN g s hsS) _
  refine ⟨N', P', ?_, ⟨lt_of_le_of_ne ?_ ?_, hN'inv, hP'inv, fun Z hPZ hZN hZ => ?_⟩, ?_⟩
  · rintro _ ⟨c, rfl⟩ x _
    rw [hΨ, opOf, W4OddR.finsupp_sum_apply, Finsupp.sum]
    exact sum_mem fun g _ => AddSubgroup.zsmul_mem _ (hN g x x.2) _
  · rintro _ ⟨c, -, rfl⟩; exact ⟨c, rfl⟩
  · intro heq
    have h1 : Ψ (Finsupp.single 1 1) ∈ P' := by rw [heq]; exact ⟨_, rfl⟩
    have h2 := (hfP _ ⟨_, rfl⟩).2 h1
    rw [hfΨ, hΨS, opOf, Finsupp.sum_single_index (by simp), one_smul, map_one] at h2
    exact hs0 h2
  · -- simplicity through `f`
    have hfZ : IsInv σ (Z.map f) := by
      rintro g _ ⟨z, hz, rfl⟩
      exact ⟨_, hZ g z hz, hfeq g z (hZN hz)⟩
    rcases hS.simple (Z.map f) bot_le (by rintro _ ⟨z, hz, rfl⟩; exact hfS z (hZN hz)) hfZ
      with h | h
    · left
      refine le_antisymm (fun z hz => (hfP z (hZN hz)).1 ?_) hPZ
      have : f z ∈ Z.map f := ⟨z, hz, rfl⟩
      rw [h] at this; exact this
    · right
      refine le_antisymm hZN fun y hy => ?_
      have : f y ∈ Z.map f := by rw [h]; exact hfS y hy
      obtain ⟨z, hz, hzy⟩ := this
      have hyz : y - z ∈ P' := (hfP _ (N'.sub_mem hy (hZN hz))).1 (by rw [map_sub, hzy, sub_self])
      have : y = (y - z) + z := by abel
      rw [this]; exact Z.add_mem (hPZ hyz) hz
  · refine qIso_of_map (fun g x hx => by
      rw [AddSubgroup.mem_bot] at hx ⊢; rw [hx, map_zero]) f hfS
      (fun y hy => by rw [AddSubgroup.mem_bot]; exact hfP y hy) (fun y hy => ?_)
      (fun g y hy => by rw [hfeq g y hy, sub_self]; exact AddSubgroup.zero_mem _)
    obtain ⟨c, rfl⟩ := hSrange y hy
    exact ⟨Ψ c, ⟨c, rfl⟩, by rw [hfΨ, sub_self]; exact AddSubgroup.zero_mem _⟩

end Generic

end GroupIso.F4Inj
