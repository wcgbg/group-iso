import GroupIso.Classical.W4OddR.Emb.Chain

/-!
# Copies of the matrix modules `M_i` are good, and the algebra relations on them

Helpers for `chain_injectives_embedding` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`),
namespace `GroupIso.Classical.W4OddR`. Let `ρ` be a representation of `D` on a finite group `W`
of exponent `p`, and let the targets be the chain injectives of the subfamily `ι`
(`chainN`, `chainP`).

* `trivial_linked`: a subquotient `(Z + ℤ z)/Z` with trivial action embeds in `(⊕_j M_j)/P_*`,
  through a functional and a scalar `c I` with `Tr_{K_j/F_p}(c) ≠ 0` (the trivial-type
  injective, `family:chain-injectives`).
* `good_chain`: an invariant `R ≤ W` equivariantly isomorphic to `M_{ι j}` is good. A nonzero
  subquotient of `R` meets one of the layers of the chain `K I < M₀ < M` (`family:odd-image`):
  the bottom and top layers are trivial; the middle layer `H = M₀/K I` is simple
  (`socle_one`, from `P6bOddImg.socle_single`), and embeds in `M_{ι j}/K I`.
* `RelOn`: the relations of the enveloping algebra of the targets hold on a subgroup; they hold
  on copies of `M_{ι j}` (`relOn_chain`), on linked simple subgroups (`relOn_linked`) and on sums
  (`relOn_sup`, `relOn_iSup`); `subRep` and `subRep_rel` make an invariant subgroup with these
  relations into a module over the algebra, as `IsAInjective` requires.

All proved, from the cited facts passed as hypotheses.
-/

namespace GroupIso.Classical.W4OddR

open Matrix

section Rel

variable {D W WA : Type*} [Group D] [AddCommGroup W] [AddCommGroup WA]

theorem finsupp_sum_apply (ρ : Representation ℤ D W) (c : D →₀ ℤ) (x : W) :
    (c.sum fun g k => k • ρ g) x = c.sum fun g k => k • ρ g x := by
  simp [Finsupp.sum, LinearMap.sum_apply]

/-- The relations `Σ c_g ρ_A(g) = 0` of the enveloping algebra of `ρ_A` hold on `Q`. -/
def RelOn (ρ : Representation ℤ D W) (ρA : Representation ℤ D WA) (Q : AddSubgroup W) : Prop :=
  ∀ c : D →₀ ℤ, (c.sum fun g k => k • ρA g) = 0 → ∀ x ∈ Q, (c.sum fun g k => k • ρ g) x = 0

variable {ρ : Representation ℤ D W} {ρA : Representation ℤ D WA}

theorem relOn_sup {Q₁ Q₂ : AddSubgroup W} (h₁ : RelOn ρ ρA Q₁) (h₂ : RelOn ρ ρA Q₂) :
    RelOn ρ ρA (Q₁ ⊔ Q₂) := by
  intro c hc x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hx
  rw [map_add, h₁ c hc a ha, h₂ c hc b hb, add_zero]

theorem relOn_iSup {ι : Type*} {Q : ι → AddSubgroup W} (h : ∀ i, RelOn ρ ρA (Q i)) :
    RelOn ρ ρA (⨆ i, Q i) := by
  intro c hc x hx
  exact AddSubgroup.iSup_induction Q (C := fun x => (c.sum fun g k => k • ρ g) x = 0) hx
    (fun i x hx => h i c hc x hx) (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero])

/-- A simple subgroup that embeds in a target satisfies the relations. -/
theorem relOn_linked {ε : Type*} {NE PE : ε → AddSubgroup WA} {Y : AddSubgroup W}
    (hY : IsInv ρ Y) (hl : Linked ρ ρA NE PE Y ⊥) : RelOn ρ ρA Y := by
  obtain ⟨e, f, -, hfP, -, hfeq⟩ := hl
  intro c hc x hx
  have hyY : (c.sum fun g k => k • ρ g) x ∈ Y := by
    rw [finsupp_sum_apply, Finsupp.sum]
    exact sum_mem fun g _ => zsmul_mem (hY g x hx) _
  have hP : f ((c.sum fun g k => k • ρ g) x) - (c.sum fun g k => k • ρA g) (f x) ∈ PE e := by
    rw [finsupp_sum_apply, finsupp_sum_apply, map_finsuppSum, ← Finsupp.sum_sub, Finsupp.sum]
    exact sum_mem fun g _ => by
      rw [map_zsmul, ← smul_sub]
      exact zsmul_mem (hfeq g x hx) _
  rw [hc, LinearMap.zero_apply, sub_zero] at hP
  exact (AddSubgroup.mem_bot).1 (hfP _ hyY hP)

/-- An invariant subgroup as a representation. -/
def subRep (ρ : Representation ℤ D W) {X : AddSubgroup W} (hX : IsInv ρ X) :
    Representation ℤ D X where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun x => ⟨ρ g x, hX g x x.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

@[simp] theorem subRep_apply (ρ : Representation ℤ D W) {X : AddSubgroup W} (hX : IsInv ρ X)
    (g : D) (x : X) : (subRep ρ hX g x : W) = ρ g x := rfl

theorem subRep_rel {X : AddSubgroup W} (hX : IsInv ρ X) (h : RelOn ρ ρA X) (c : D →₀ ℤ)
    (hc : (c.sum fun g k => k • ρA g) = 0) : (c.sum fun g k => k • subRep ρ hX g) = 0 := by
  ext x
  have := h c hc x x.2
  rw [finsupp_sum_apply] at this ⊢
  rw [LinearMap.zero_apply, AddSubgroup.coe_zero, ← this]
  change X.subtype (c.sum fun g k => k • subRep ρ hX g x) = _
  rw [map_finsuppSum]
  simp

end Rel

variable {p t t' : ℕ} {Fs : Fin t → ClFactor p} {ι : Fin t' → Fin t}
  {W : Type*} [AddCommGroup W] {ρ : Representation ℤ (ClProd Fs) W}

theorem chainRep_single (g : ClProd Fs) (j : Fin t')
    (Y : Matrix (Fin (Fs (ι j)).n) (Fin (Fs (ι j)).n) (Fs (ι j)).K) :
    chainRep Fs ι g (Pi.single j Y : P6bC2Adj.JW (subFam Fs ι)) =
      Pi.single j (conjRep (Fs (ι j)).form (g (ι j)) Y) := by
  funext j'
  rw [chainRep_apply]
  by_cases hj : j' = j
  · subst hj
    simp
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, map_zero]

/-- The relations of the enveloping algebra of `⊕_j Mat(n_{ι j}, K_{ι j})` hold on a copy of
`M_{ι j}`. -/
theorem relOn_chain (j : Fin t') {R : AddSubgroup W} (hR : IsInv ρ R)
    (f : W →+ Matrix (Fin (Fs (ι j)).n) (Fin (Fs (ι j)).n) (Fs (ι j)).K)
    (hinj : ∀ x ∈ R, f x = 0 → x = 0)
    (heq : ∀ g, ∀ x ∈ R, f (ρ g x) = conjRep (Fs (ι j)).form (g (ι j)) (f x)) :
    RelOn ρ (chainRep Fs ι) R := by
  intro c hc x hx
  have hyR : (c.sum fun g k => k • ρ g) x ∈ R := by
    rw [finsupp_sum_apply, Finsupp.sum]
    exact sum_mem fun g _ => zsmul_mem (hR g x hx) _
  refine hinj _ hyR ?_
  have h0 := congrFun (congrArg (fun T => T (Pi.single j (f x))) hc) j
  simp only [LinearMap.zero_apply, Pi.zero_apply] at h0
  rw [finsupp_sum_apply] at h0 ⊢
  rw [map_finsuppSum]
  rw [← h0, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_zsmul, heq g x hx, Pi.smul_apply, chainRep_single, Pi.single_eq_same]

variable [Fact p.Prime] [Finite W] (hp : p ≠ 2) (hF : ClProd.Stable Fs) (hW : ∀ x : W, p • x = 0)
include hp hF hW

omit [Finite W] in
/-- **A trivial one-dimensional subquotient embeds in `(⊕_j M_j)/P_*`.** -/
theorem trivial_linked (j₀ : Fin t') {Z : AddSubgroup W} (hZ : IsInv ρ Z) {z : W} (hz : z ∉ Z)
    (htriv : ∀ g, ρ g z - z ∈ Z) :
    IsInv ρ (Z ⊔ AddSubgroup.zmultiples z) ∧
      Linked ρ (chainRep Fs ι) (chainN Fs ι) (chainP Fs ι) (Z ⊔ AddSubgroup.zmultiples z) Z := by
  have hdec : ∀ x ∈ Z ⊔ AddSubgroup.zmultiples z, ∃ a ∈ Z, ∃ k : ℤ, x = a + k • z := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hx
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hb
    exact ⟨a, ha, k, rfl⟩
  have hinv : IsInv ρ (Z ⊔ AddSubgroup.zmultiples z) := by
    intro g x hx
    obtain ⟨a, ha, k, rfl⟩ := hdec x hx
    have e : ρ g (a + k • z) = (ρ g a + k • (ρ g z - z)) + k • z := by
      rw [map_add, map_zsmul, smul_sub]; abel
    rw [e]
    exact AddSubgroup.add_mem_sup (add_mem (hZ g a ha) (zsmul_mem (htriv g) k))
      (zsmul_mem (AddSubgroup.mem_zmultiples z) k)
  refine ⟨hinv, none, ?_⟩
  obtain ⟨c, hc, htr⟩ := exists_trDef_ne_zero' hp (Fs (ι j₀)) (hF (ι j₀)).1
  obtain ⟨ℓ, hℓZ, hℓz⟩ := exists_functional hW hz
  set s : P6bC2Adj.JW (subFam Fs ι) :=
    Pi.single j₀ (c • (1 : Matrix (Fin (Fs (ι j₀)).n) (Fin (Fs (ι j₀)).n) (Fs (ι j₀)).K)) with hs
  have hps : (zmultiplesHom _ s) (p : ℤ) = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact chainW_p Fs ι s
  set lift : ZMod p →+ P6bC2Adj.JW (subFam Fs ι) := ZMod.lift p ⟨zmultiplesHom _ s, hps⟩
  have hlift : ∀ k : ℤ, lift (k : ZMod p) = k • s := fun k => by
    rw [ZMod.lift_coe]
    rfl
  set F := lift.comp ℓ with hF'
  have hFdec : ∀ a ∈ Z, ∀ k : ℤ, F (a + k • z) = k • s := fun a ha k => by
    rw [hF', AddMonoidHom.coe_comp, Function.comp_apply, map_add, map_zsmul, hℓZ a ha, hℓz,
      zero_add, zsmul_eq_mul, mul_one, hlift]
  have hsN : s ∈ chainN Fs ι none := by
    refine P6bC2Adj.single_mem_jN (subFam Fs ι) j₀ ?_
    rw [P6bC2Adj.smul_one_eq_scalar]
    exact scalar_mem_adjM _ (hF (ι j₀)).1 hc
  have hsfix : ∀ g, chainRep Fs ι g s = s := fun g => by
    rw [hs, chainRep_single, P6bC2Adj.smul_one_eq_scalar, conjRep_scalar]
  have hn : 0 < (Fs (ι j₀)).n := P6bC2Adj.hn_pos Fs hF (ι j₀)
  -- `k • s ∈ P_*` forces `p ∣ k`
  have hkey : ∀ k : ℤ, k • s ∈ chainP Fs ι none → (k : ZMod p) = 0 := by
    intro k hk
    obtain ⟨c', -, hsum, he⟩ := P6bC2Adj.exists_of_mem_traceDen (subFam Fs ι) hk
    have hentry : ∀ j, c' j = (k • s) j ⟨0, P6bC2Adj.hn_pos Fs hF (ι j)⟩
        ⟨0, P6bC2Adj.hn_pos Fs hF (ι j)⟩ := fun j => by
      rw [he]
      simp
    have hc₀ : c' j₀ = k • c := by
      rw [hentry, hs]
      simp
    have hc₁ : ∀ j, j ≠ j₀ → c' j = 0 := fun j hj => by
      rw [hentry, hs]
      simp [Pi.single_eq_of_ne hj]
    rw [Finset.sum_eq_single j₀ (fun j _ hj => by rw [hc₁ j hj, map_zero])
      (fun h => absurd (Finset.mem_univ _) h), hc₀, map_zsmul, zsmul_eq_mul] at hsum
    exact (mul_eq_zero.1 hsum).resolve_right htr
  refine ⟨F, fun x hx => ?_, fun x hx hFx => ?_, fun x hx => ?_, fun g x hx => ?_⟩
  · obtain ⟨a, ha, k, rfl⟩ := hdec x hx
    rw [hFdec a ha k]
    exact zsmul_mem hsN k
  · obtain ⟨a, ha, k, rfl⟩ := hdec x hx
    rw [hFdec a ha k] at hFx
    have hk := hkey k hFx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hk
    obtain ⟨m, rfl⟩ := hk
    rw [mul_comm, mul_zsmul, natCast_zsmul, hW, zsmul_zero, add_zero]
    exact ha
  · have := hFdec x hx 0
    rw [zero_smul, add_zero, zero_smul] at this
    rw [this]
    exact zero_mem _
  · obtain ⟨a, ha, k, rfl⟩ := hdec x hx
    have e : ρ g (a + k • z) = (ρ g a + k • (ρ g z - z)) + k • z := by
      rw [map_add, map_zsmul, smul_sub]; abel
    rw [e, hFdec _ (add_mem (hZ g a ha) (zsmul_mem (htriv g) k)) k, hFdec a ha k, map_zsmul,
      hsfix, sub_self]
    exact zero_mem _

omit hW [Finite W] in
/-- The essential simple socle of `M_i/K_i I` in one summand: an invariant subgroup strictly
above `K_i I` inside `M_i` contains `M_{i,0}` (from `P6bOddImg.socle_single`). -/
theorem socle_one (i : Fin t) (hs : SingleChainAlgebra (Fs i).form)
    (X : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K))
    (hX : ∀ g : ClProd Fs, ∀ x ∈ X, conjRep (Fs i).form (g i) x ∈ X)
    (hlt : scalM (Fs i).form < X) (hle : X ≤ adjM (Fs i).form) : adjM0 (Fs i).form ≤ X := by
  classical
  have hXinv : IsInv (jointConjRep Fs) (atIdx Fs i X) := by
    refine P6bC2Adj.isInv_atIdx Fs i fun g x hx => ?_
    have := hX (Pi.mulSingle i g) x hx
    rwa [Pi.mulSingle_eq_same] at this
  have hmono : ∀ {S T : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)}, S ≤ T →
      atIdx Fs i S ≤ atIdx Fs i T := fun hST x hx =>
    (P6bC2Adj.mem_atIdx Fs).2 ⟨hST ((P6bC2Adj.mem_atIdx Fs).1 hx).1,
      ((P6bC2Adj.mem_atIdx Fs).1 hx).2⟩
  have hlt' : atIdx Fs i (scalM (Fs i).form) < atIdx Fs i X := by
    refine lt_of_le_of_ne (hmono hlt.le) fun heq => ?_
    obtain ⟨x, hxX, hxS⟩ := IsConcreteLE.exists_of_lt hlt
    have : (Pi.single i x : P6bC2Adj.JW Fs) ∈ atIdx Fs i (scalM (Fs i).form) := by
      rw [heq]
      exact P6bC2Adj.single_mem_atIdx Fs hxX
    have := ((P6bC2Adj.mem_atIdx Fs).1 this).1
    rw [Pi.single_eq_same] at this
    exact hxS this
  have h := P6bOddImg.socle_single Fs hp hF i hs (atIdx Fs i X) hXinv hlt' (hmono hle)
  intro y hy
  have := ((P6bC2Adj.mem_atIdx Fs).1 (h (P6bC2Adj.single_mem_atIdx Fs hy))).1
  rwa [Pi.single_eq_same] at this

/-- **A copy of `M_{ι j}` is good** (`family:odd-image`, `family:matrix-enveloping-algebras-injective-quotients`): every nonzero subquotient of
`R ≅ M_{ι j}` contains a nonzero subquotient that embeds in `M_{ι j}/K I` or in
`(⊕_j M_j)/P_*`. -/
theorem good_chain (j : Fin t') (hs : SingleChainAlgebra (Fs (ι j)).form) {R : AddSubgroup W}
    (hR : IsInv ρ R) (f : W →+ Matrix (Fin (Fs (ι j)).n) (Fin (Fs (ι j)).n) (Fs (ι j)).K)
    (hinj : ∀ x ∈ R, f x = 0 → x = 0) (himg : R.map f = adjM (Fs (ι j)).form)
    (heq : ∀ g, ∀ x ∈ R, f (ρ g x) = conjRep (Fs (ι j)).form (g (ι j)) (f x)) :
    Good ρ (chainRep Fs ι) (chainN Fs ι) (chainP Fs ι) R := by
  have hV := (hF (ι j)).1
  have hfR : ∀ x ∈ R, f x ∈ adjM (Fs (ι j)).form := fun x hx => by
    rw [← himg]; exact ⟨x, hx, rfl⟩
  set F₁ := R ⊓ (scalM (Fs (ι j)).form).comap f with hF₁
  set F₂ := R ⊓ (adjM0 (Fs (ι j)).form).comap f with hF₂
  have hF₂inv : IsInv ρ F₂ := fun g x hx => AddSubgroup.mem_inf.2 ⟨hR g x hx.1, by
    rw [AddSubgroup.mem_comap, heq g x hx.1]
    exact P6bC2Adj.conjRep_mem_adjM0 _ hV _ hx.2⟩
  intro Z₁ Z₂ hZ₁ hZ₂ h21 h1 hn
  by_cases hc1 : Z₁ ⊓ F₁ ≤ Z₂
  · by_cases hc2 : Z₁ ⊓ F₂ ≤ Z₂
    · -- the top layer `M/M₀` is trivial
      obtain ⟨z, hz1, hz2⟩ := IsConcreteLE.not_le_iff_exists.1 hn
      have hzR := h1 hz1
      have htriv : ∀ g, ρ g z - z ∈ Z₂ := fun g => by
        refine hc2 (AddSubgroup.mem_inf.2 ⟨sub_mem (hZ₁ g z hz1) hz1,
          AddSubgroup.mem_inf.2 ⟨sub_mem (hR g z hzR) hzR, AddSubgroup.mem_comap.2 ?_⟩⟩)
        rw [map_sub, heq g z hzR]
        refine (P6bOddImg.mem_adjM0 _).2
          ⟨sub_mem (conjRep_mem_adjM _ hV _ (hfR z hzR)) (hfR z hzR), ?_⟩
        rw [Matrix.trace_sub, P6bOddImg.trace_conjRep, sub_self]
      obtain ⟨hinv, hl⟩ := trivial_linked hp hF hW j hZ₂ hz2 htriv
      exact ⟨_, _, hinv, hZ₂, le_rfl, le_sup_left,
        sup_le h21 ((AddSubgroup.zmultiples_le).2 hz1),
        fun hle => hz2 (hle (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples z))), hl⟩
    · -- the middle layer `H = M₀/K I`
      have hA₂ : ∀ x ∈ Z₂ ⊓ F₂, f x ∈ scalM (Fs (ι j)).form := by
        set X := (Z₂ ⊓ F₂).map f ⊔ scalM (Fs (ι j)).form with hX
        have hXle : X ≤ adjM (Fs (ι j)).form := sup_le (by
          rintro _ ⟨x, hx, rfl⟩
          exact (AddSubgroup.mem_inf.1 hx).2.2.1) inf_le_left
        have hXinv : ∀ g : ClProd Fs, ∀ x ∈ X, conjRep (Fs (ι j)).form (g (ι j)) x ∈ X := by
          intro g x hx
          obtain ⟨_, ⟨y, hy, rfl⟩, s, hsS, rfl⟩ := AddSubgroup.mem_sup.1 hx
          rw [map_add, ← heq g y (AddSubgroup.mem_inf.1 hy).2.1]
          exact AddSubgroup.add_mem_sup ⟨ρ g y, P6bOddImg.isInv_inf ρ hZ₂ hF₂inv g y hy, rfl⟩
            (P6bC2Adj.conjRep_mem_scalM _ _ hsS)
        by_cases hlt : scalM (Fs (ι j)).form < X
        · exfalso
          apply hc2
          intro x hx
          obtain ⟨hxZ, hxR, hx0⟩ := AddSubgroup.mem_inf.1 hx
          obtain ⟨_, ⟨y, hy, rfl⟩, s, hsS, hfs⟩ :=
            AddSubgroup.mem_sup.1 (socle_one hp hF (ι j) hs X hXinv hlt hXle hx0)
          have hyZ := (AddSubgroup.mem_inf.1 hy).1
          have hyR := (AddSubgroup.mem_inf.1 hy).2.1
          have hd : x - y ∈ Z₁ ⊓ F₁ := by
            refine AddSubgroup.mem_inf.2 ⟨sub_mem hxZ (h21 hyZ),
              AddSubgroup.mem_inf.2 ⟨sub_mem hxR hyR, AddSubgroup.mem_comap.2 ?_⟩⟩
            rw [map_sub, ← hfs, add_sub_cancel_left]
            exact hsS
          have : x = (x - y) + y := by abel
          rw [this]
          exact add_mem (hc1 hd) hyZ
        · have hXeq : X = scalM (Fs (ι j)).form :=
            (eq_of_le_of_not_lt (le_sup_right : scalM (Fs (ι j)).form ≤ X) hlt).symm
          intro x hx
          rw [← hXeq]
          exact AddSubgroup.mem_sup_left ⟨x, hx, rfl⟩
      have hA₁inv : IsInv ρ (Z₁ ⊓ F₂) := P6bOddImg.isInv_inf ρ hZ₁ hF₂inv
      let G : W →+ P6bC2Adj.JW (subFam Fs ι) :=
        (AddMonoidHom.single (fun j => Matrix (Fin (Fs (ι j)).n) (Fin (Fs (ι j)).n)
          (Fs (ι j)).K) j).comp f
      have hG : ∀ x, G x = Pi.single j (f x) := fun _ => rfl
      have hE : EmbedsAdd ρ (Z₁ ⊓ F₂) (Z₂ ⊓ F₂) (chainRep Fs ι) (chainN Fs ι (some j))
          (chainP Fs ι (some j)) := by
        refine ⟨G, fun x hx => ?_, fun x hx hGx => ?_, fun x hx => ?_, fun g x hx => ?_⟩
        · rw [hG]
          exact P6bC2Adj.single_mem_atIdx (subFam Fs ι) (hfR x (AddSubgroup.mem_inf.1 hx).2.1)
        · rw [hG] at hGx
          have hs' := ((P6bC2Adj.mem_atIdx (subFam Fs ι)).1 hGx).1
          rw [Pi.single_eq_same] at hs'
          obtain ⟨hxZ, hxR, -⟩ := AddSubgroup.mem_inf.1 hx
          exact AddSubgroup.mem_inf.2 ⟨hc1 (AddSubgroup.mem_inf.2 ⟨hxZ,
            AddSubgroup.mem_inf.2 ⟨hxR, hs'⟩⟩), (AddSubgroup.mem_inf.1 hx).2⟩
        · rw [hG]
          exact P6bC2Adj.single_mem_atIdx (subFam Fs ι) (hA₂ x hx)
        · rw [hG, hG, heq g x (AddSubgroup.mem_inf.1 hx).2.1, chainRep_single, sub_self]
          exact zero_mem _
      have hE' := EmbedsAdd.sup hW (chainW_p Fs ι) (isInv_chainP Fs ι _) (chainP_le Fs ι hF _)
        hA₁inv hZ₂ hE (inf_le_inf_right _ h21) (fun x hx => AddSubgroup.mem_inf.2
          ⟨(AddSubgroup.mem_inf.1 hx).2, (AddSubgroup.mem_inf.1 (AddSubgroup.mem_inf.1 hx).1).2⟩)
      rw [sup_eq_right.2 (inf_le_left : Z₂ ⊓ F₂ ≤ Z₂)] at hE'
      exact ⟨_, _, P6bOddImg.isInv_sup ρ hA₁inv hZ₂, hZ₂, le_rfl, le_sup_right,
        sup_le inf_le_left h21, fun hle => hc2 (le_sup_left.trans hle), some j, hE'⟩
  · -- the bottom layer `K I` is trivial
    obtain ⟨z, hz, hz2⟩ := IsConcreteLE.not_le_iff_exists.1 hc1
    obtain ⟨hz1, hzR, hzS⟩ := AddSubgroup.mem_inf.1 hz
    have htriv : ∀ g, ρ g z - z ∈ Z₂ := fun g => by
      have : ρ g z - z = 0 := hinj _ (sub_mem (hR g z hzR) hzR) (by
        rw [map_sub, heq g z hzR, scalM_le_fixedSub _ hzS, sub_self])
      rw [this]
      exact zero_mem _
    obtain ⟨hinv, hl⟩ := trivial_linked hp hF hW j hZ₂ hz2 htriv
    exact ⟨_, _, hinv, hZ₂, le_rfl, le_sup_left, sup_le h21 ((AddSubgroup.zmultiples_le).2 hz1),
      fun hle => hz2 (hle (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples z))), hl⟩

end GroupIso.Classical.W4OddR
