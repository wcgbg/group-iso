import GroupIso.Classical.Alg.Cogen.W20SU.Crit
import GroupIso.Classical.Alg.Cogen.W20SU.HomH1
import GroupIso.Classical.Alg.Cogen.W11.BasicOf
import GroupIso.Classical.Alg.Cogen.W19.UnitH1
import GroupIso.Classical.Alg.Cogen.W16.TypeCore

/-!
# No type submodule in `D(A)/K` for one special unitary factor

A helper for `W19CogenTy.envCoverK_fqOut_unitary` (`family:combined-characteristic-two-action`, `family:representation-reduction`, `family:binary-acyclic`), namespace `GroupIso.W20CogenSU`.

For `p = 2`, an ambient module `M` all of whose components are products of natural modules and
duals of one factor `a`, of special unitary type: `D(A)/K` contains no image of the trivial line,
a natural module or a dual (`noTypeSub_dualA`), where `K` is the span of these images in `D(A)`.
This is the part of `family:binary-images` that concerns the type modules: "the only natural,
dual or trivial simple submodules of the injectives are their socles". The proof is the
splitting of extensions of a type module by `K`:

* the types of the other factors `b ≠ a` have no image in `D(A)` modulo any invariant subgroup,
  since the factor `b` acts trivially on `M`, hence on `D(A)`, and nontrivially on its own natural
  module (`typeMap_mem_of_ne`);
* for the types of the factor `a` and the trivial type, `H^1(D, Hom(U_τ, U_τ')) = 0`
  (`h1_type_pair`: `family:odd-whole-hom` for the factor `a`, from `family:binary-acyclic` for
  `SU_n`, `W19CogenTy.factorH1_unitary_two`), so every map `U_τ → D(A)` that is equivariant modulo
  `K` differs from an equivariant one by a map into `K` (`h1_NS_KY`: induction over the invariant
  subgroups of `K`, which are direct sums of type images, with `h1_NS_sup` and `h1_NS_range`);
  an equivariant map from a type module has its image in `K`.

All proved.
-/

namespace GroupIso.W20CogenSU

open GroupIso.Classical GroupIso.W9Cogen GroupIso.W10Cogen GroupIso.Deg2 GroupIso.W16Cogen Matrix

variable (I : ReprRedInst) [Fact I.p.Prime]

/-! ### The factor `a` alone acts on `M` -/

theorem compMat_eq_one (M : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) :
    ∀ c : Component, (∀ f ∈ c, M f.idx = 1) → compMat I.p I.d M c = 1
  | [], _ => rfl
  | f :: c, h => by
    have hf : factorMat I.p I.d M f = 1 := by
      unfold factorMat
      rw [h f (List.mem_cons_self ..)]
      have : (1 : Matrix (Fin (I.d f.idx)) (Fin (I.d f.idx)) (ZMod I.p)).map
          (· ^ (I.p ^ f.twist)) = 1 :=
        Matrix.map_one _ (by simp) (by simp)
      simp only [this]
      split <;> simp
    change kron (factorMat I.p I.d M f) (compMat I.p I.d M c) = 1
    rw [hf, compMat_eq_one M c fun f' hf' => h f' (List.mem_cons_of_mem _ hf'), kron_one]

theorem shapeMat_eq_one (M : (i : ℕ) → Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) :
    ∀ Z : TensorShape, (∀ c ∈ Z, ∀ f ∈ c, M f.idx = 1) → shapeMat I.p I.d M Z = 1
  | [], _ => rfl
  | c :: Z, h => by
    change blockSum (compMat I.p I.d M c) (shapeMat I.p I.d M Z) = 1
    rw [compMat_eq_one I M c (h c (List.mem_cons_self ..)),
      shapeMat_eq_one M Z fun c' hc' => h c' (List.mem_cons_of_mem _ hc'), blockSum_one]

/-- An element acting trivially on the natural module of `a` acts trivially on `M` when all
components involve only the factor `a`. -/
theorem repM_eq_self {a : ℕ} (hZa : ∀ c ∈ I.shape, ∀ f ∈ c, f.idx = a) (g : I.grp)
    (hg : I.natGL a g = 1) (y : Fin I.D → ZMod I.p) : I.repM g y = y := by
  change (tensorRep (p := I.p) (d := I.d) (fun i => (Units.coeHom _).comp (I.natGL i))
    I.shape g) *ᵥ y = y
  have : tensorRep (p := I.p) (d := I.d) (fun i => (Units.coeHom _).comp (I.natGL i))
      I.shape g = 1 := by
    refine shapeMat_eq_one I _ I.shape fun c hc f hf => ?_
    have h := hZa c hc f hf
    change ((I.natGL f.idx g : GL (Fin (I.d f.idx)) (ZMod I.p)) :
      Matrix (Fin (I.d f.idx)) (Fin (I.d f.idx)) (ZMod I.p)) = 1
    rw [h, hg]
    rfl
  rw [this, Matrix.one_mulVec]

/-- Such an element acts trivially on `D(A)`. -/
theorem σA_eq_self {a : ℕ} (hZa : ∀ c ∈ I.shape, ∀ f ∈ c, f.idx = a) (g : I.grp)
    (hg : I.natGL a g = 1) (w : DualA I) : σA I g w = w := by
  have : envOf I g = 1 := by
    apply Subtype.ext
    refine LinearMap.ext fun y => ?_
    exact repM_eq_self I hZa g hg y
  rw [σA_apply, this, one_smul]

/-- The natural module of a stable factor has dimension at least two over `F_2`. -/
theorem two_le_d (hI : I.Valid) (hp : I.p = 2) {b : ℕ} (hb : b < I.t) : 2 ≤ I.d b := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  obtain ⟨hst, -, -, ψ, -⟩ := hw
  have hn : 64 ≤ (Fs ⟨b, hb⟩).n := ((hst ⟨b, hb⟩).2).1
  have hcard := Fintype.card_congr (ψ ⟨b, hb⟩).toEquiv
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card] at hcard
  have hp' : I.p ^ I.d b = 2 ^ I.d b := by rw [hp]
  replace hcard := hcard.trans hp'
  have hK : 2 ≤ Fintype.card (Fs ⟨b, hb⟩).K := Fintype.one_lt_card
  by_contra h
  push Not at h
  have h1 : 2 ^ I.d b ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ 2 ≤ Fintype.card (Fs ⟨b, hb⟩).K ^ (Fs ⟨b, hb⟩).n :=
    (Nat.pow_le_pow_left hK 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  omega

/-- **The types of another factor have no image modulo an invariant subgroup**: for `b ≠ a`,
every map from the natural module of `b` or its dual into `D(A)` that is equivariant modulo `S`
has values in `S`. The elements acting trivially on the factor `a` act trivially on `D(A)`, and
the differences `g x - x` for such `g` span the natural module of `b` (it is simple, of dimension
at least two, and the factor `b` acts on it through the classical witness). -/
theorem typeMap_mem_of_ne (hI : I.Valid) (hp : I.p = 2) {a : ℕ} (ha : a < I.t)
    (hZa : ∀ c ∈ I.shape, ∀ f ∈ c, f.idx = a) {b : ℕ} (hb : b < I.t) (hba : b ≠ a) (δ : Bool)
    (S : AddSubgroup (DualA I)) (T : (Fin (I.udim (some (b, δ))) → ZMod I.p) →+ DualA I)
    (hT : ∀ (g : I.grp) x, T (((I.kerTypeRep (some (b, δ)) g : GL _ _) :
      Matrix _ _ (ZMod I.p)) *ᵥ x) - σA I g (T x) ∈ S) : ∀ x, T x ∈ S := by
  have hτ : ∀ u, some (b, δ) = some u → u.1 < I.t := by
    rintro u hu
    rw [Option.some.injEq] at hu
    rw [← hu]
    exact hb
  set uM : I.grp → Matrix (Fin (I.udim (some (b, δ)))) (Fin (I.udim (some (b, δ)))) (ZMod I.p) :=
    fun g => ((I.kerTypeRep (some (b, δ)) g : GL _ _) : Matrix _ _ (ZMod I.p))
  have huM_mul : ∀ g h x, uM (g * h) *ᵥ x = uM g *ᵥ (uM h *ᵥ x) := fun g h x => by
    simp only [uM, map_mul, Units.val_mul, Matrix.mulVec_mulVec]
  set L : AddSubgroup (Fin (I.udim (some (b, δ))) → ZMod I.p) := AddSubgroup.closure
    {v | ∃ (g : I.grp) (x : Fin (I.udim (some (b, δ))) → ZMod I.p),
      I.natGL a g = 1 ∧ v = uM g *ᵥ x - x}
  have hTL : ∀ v ∈ L, T v ∈ S := by
    intro v hv
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨g, x, hg, rfl⟩ := hv
      have := hT g x
      rwa [σA_eq_self I hZa g hg, ← map_sub] at this
    | zero => rw [map_zero]; exact S.zero_mem
    | add v w _ _ hv hw => rw [map_add]; exact S.add_mem hv hw
    | neg v _ hv => rw [map_neg]; exact S.neg_mem hv
  have hLinv : ∀ h : I.grp, ∀ v ∈ L, uM h *ᵥ v ∈ L := by
    intro h v hv
    induction hv using AddSubgroup.closure_induction with
    | mem v hv =>
      obtain ⟨g, x, hg, rfl⟩ := hv
      refine AddSubgroup.subset_closure ⟨h * g * h⁻¹, uM h *ᵥ x, ?_, ?_⟩
      · rw [map_mul, map_mul, hg, mul_one, ← map_mul, mul_inv_cancel, map_one]
      · rw [Matrix.mulVec_sub, huM_mul, huM_mul, ← huM_mul h⁻¹, inv_mul_cancel]
        simp [uM]
    | zero => rw [Matrix.mulVec_zero]; exact L.zero_mem
    | add v w _ _ hv hw => rw [Matrix.mulVec_add]; exact L.add_mem hv hw
    | neg v _ hv => rw [Matrix.mulVec_neg]; exact L.neg_mem hv
  rcases GroupIso.W7Cogen.kerType_simple I hI (some (b, δ)) hτ L hLinv with hL | hL
  swap
  · intro x
    exact hTL x (hL ▸ AddSubgroup.mem_top x)
  -- otherwise every element acts trivially on `U_τ`: a contradiction
  exfalso
  have htriv1 : ∀ g : I.grp, I.natGL a g = 1 → ∀ x, uM g *ᵥ x = x := by
    intro g hg x
    have : uM g *ᵥ x - x ∈ L := AddSubgroup.subset_closure ⟨g, x, hg, rfl⟩
    rw [hL, AddSubgroup.mem_bot, sub_eq_zero] at this
    exact this
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  obtain ⟨-, -, hsurj, ψ, hψ⟩ := hw
  have hmat_eq : ∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod I.p)),
      (∀ w, A *ᵥ w = B *ᵥ w) → A = B := by
    intro n A B h
    ext i j
    have := congrFun (h (Pi.single j 1)) i
    simpa [Matrix.mulVec_single] using this
  have htriv : ∀ g : I.grp, ∀ x, uM g *ᵥ x = x := by
    intro g x
    obtain ⟨y, rfl⟩ := hsurj g
    set y' : ClProd Fs := Function.update y ⟨a, ha⟩ 1
    have hya : (ClProd.nat Fs ⟨a, ha⟩ y' : GL _ _) = 1 := by
      simp [y', ClProd.nat]
    have hyb : ClProd.nat Fs ⟨b, hb⟩ y' = ClProd.nat Fs ⟨b, hb⟩ y := by
      have hne : (⟨b, hb⟩ : Fin I.t) ≠ ⟨a, ha⟩ := fun h => hba (Fin.mk.inj_iff.1 h)
      simp [y', ClProd.nat, Function.update_of_ne hne]
    have hga : I.natGL a (Φ y') = 1 := by
      rw [ReprRedInst.natGL] at *
      apply Units.ext
      refine hmat_eq _ _ fun w => ?_
      obtain ⟨v, rfl⟩ := (ψ ⟨a, ha⟩).surjective w
      have h := hψ y' ⟨a, ha⟩ v
      rw [hya] at h
      simp only [dite_eq_left ha, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
        Pi.evalMonoidHom_apply, Units.val_one, Matrix.one_mulVec]
      simpa using h
    have hgb : I.natGL b (Φ y') = I.natGL b (Φ y) := by
      rw [W5Cogen.natGL_apply' I hb, W5Cogen.natGL_apply' I hb]
      apply Units.ext
      refine hmat_eq _ _ fun w => ?_
      obtain ⟨v, rfl⟩ := (ψ ⟨b, hb⟩).surjective w
      rw [hψ y' ⟨b, hb⟩ v, hψ y ⟨b, hb⟩ v, hyb]
    have hk : I.kerTypeRep (some (b, δ)) (Φ y) = I.kerTypeRep (some (b, δ)) (Φ y') := by
      simp only [ReprRedInst.kerTypeRep]
      split <;> simp [hgb]
    have := htriv1 (Φ y') hga x
    simp only [uM] at this ⊢
    rw [hk]
    exact this
  have h2 := two_le_d I hI hp hb
  set e0 : Fin (I.udim (some (b, δ))) → ZMod I.p := Pi.single ⟨0, by change 0 < I.d b; omega⟩ 1
  set e1 : Fin (I.udim (some (b, δ))) → ZMod I.p := Pi.single ⟨1, by change 1 < I.d b; omega⟩ 1
  set W0 : AddSubgroup (Fin (I.udim (some (b, δ))) → ZMod I.p) := AddSubgroup.closure {e0}
  have hp1 : (1 : ZMod I.p) ≠ 0 := one_ne_zero
  rcases GroupIso.W7Cogen.kerType_simple I hI (some (b, δ)) hτ W0 (fun g w hw => by
      change uM g *ᵥ w ∈ W0; rw [htriv]; exact hw) with h | h
  · have : e0 ∈ W0 := AddSubgroup.subset_closure rfl
    rw [h, AddSubgroup.mem_bot] at this
    have := congrFun this ⟨0, by change 0 < I.d b; omega⟩
    simp [e0] at this
  · have : e1 ∈ W0 := h ▸ AddSubgroup.mem_top e1
    obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.1 this
    have := congrFun hk ⟨1, by change 1 < I.d b; omega⟩
    simp [e0, e1] at this

/-! ### `H^1` between the type modules of the factor `a` -/

theorem dualHomR_eq_dualHom (n : ℕ) :
    (dualHomR n : GL (Fin n) (ZMod I.p) →* GL (Fin n) (ZMod I.p)) = dualHom n :=
  MonoidHom.ext fun _ => Units.ext rfl

/-- The trivial line and the natural module of the factor `a` and its dual. -/
def IsTypeA (a : ℕ) (τ : Option (ℕ × Bool)) : Prop := τ = none ∨ ∃ δ, τ = some (a, δ)

/-- These type modules are trivial or basic modules of the factor `a`. -/
theorem isBasic_type {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) {a : ℕ} (ha : a < I.t) {τ : Option (ℕ × Bool)}
    (hτ : IsTypeA a τ) :
    (∀ g, ((I.kerTypeRep τ).comp Φ) g = 1) ∨ IsBasicOf Fs ⟨a, ha⟩ ((I.kerTypeRep τ).comp Φ) := by
  rcases hτ with rfl | ⟨δ, rfl⟩
  · left
    intro g
    rfl
  · right
    have e : I.kerTypeRep (some (a, δ)) = W5Cogen.facRep I ⟨a, δ, 0⟩ := by
      cases δ <;> simp [ReprRedInst.kerTypeRep, W5Cogen.facRep, dualHomR_eq_dualHom]
    rw [e]
    exact W11Cogen.isBasicOf_facRep I hw (f := ⟨a, δ, 0⟩) ha

/-- **`H^1(D, Hom(U_τ, U_τ')) = 0`** for the trivial line and the natural module of a special
unitary factor `a` and its dual (`family:odd-whole-hom` for one factor, `family:odd-whole-hom`, with `family:binary-acyclic` for `SU_n`, `family:binary-acyclic`:
`W19CogenTy.factorH1_unitary_two`). -/
theorem h1_type_pair (hI : I.Valid) (hp : I.p = 2) {a : ℕ} (ha : a < I.t)
    (hsu : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SU)
    {τ τ' : Option (ℕ × Bool)} (hτ : IsTypeA a τ) (hτ' : IsTypeA a τ') :
    H1Zero (sideRep (I.kerTypeRep τ') ((dualHom (I.udim τ)).comp (I.kerTypeRep τ))) := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  have hk := hsu Fs Φ hw ha
  have hfac : FactorH1 (Fs ⟨a, ha⟩) := by
    rcases hF : (Fs ⟨a, ha⟩).form with _ | J | ⟨σ, H⟩ | Q
    all_goals rw [hF] at hk
    all_goals simp [clKind] at hk
    exact W19CogenTy.factorH1_unitary_two hp _ σ H hF (hw.1 ⟨a, ha⟩).1 (hw.1 ⟨a, ha⟩).2
  have hperf := stablePerfect I.p (Fs ⟨a, ha⟩).K (Fs ⟨a, ha⟩).n (Fs ⟨a, ha⟩).form
    (hw.1 ⟨a, ha⟩).1 (hw.1 ⟨a, ha⟩).2
  have h := odd_whole_hom_oneFactor Fs ⟨a, ha⟩ ((I.kerTypeRep τ').comp Φ)
    ((I.kerTypeRep τ).comp Φ) (isBasic_type I hw ha hτ') (isBasic_type I hw ha hτ) hfac hperf
    (family_trivial_h2 Fs hw.1).1
  exact h1QuotZero_of_comp_surj _ Φ hw.2.2.1 h

/-! ### Invariant subgroups of `K` -/

/-- The images of type maps are simple relative to invariant subgroups. -/
theorem range_typeMap_simple (hI : I.Valid) {W : Type} [AddCommGroup W]
    (σ : Representation ℤ I.grp W) {τ : Option (ℕ × Bool)} (hτ : ∀ u, τ = some u → u.1 < I.t)
    (X : (Fin (I.udim τ) → ZMod I.p) →+ W)
    (hX : ∀ (g : I.grp) x, X (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
      σ g (X x)) (Z : AddSubgroup W) (hZ : IsInv σ Z) : X.range ⊓ Z = ⊥ ∨ X.range ≤ Z := by
  rcases GroupIso.W7Cogen.kerType_simple I hI τ hτ (Z.comap X) (fun g w hw => by
      change X _ ∈ Z
      rw [hX]
      exact hZ g _ hw) with h | h
  · left
    rw [eq_bot_iff]
    rintro _ ⟨⟨x, rfl⟩, hxZ⟩
    have : x ∈ Z.comap X := hxZ
    rw [h, AddSubgroup.mem_bot] at this
    rw [this, map_zero]
    exact zero_mem _
  · right
    rintro _ ⟨x, rfl⟩
    have : x ∈ Z.comap X := by rw [h]; trivial
    exact this

/-- **An invariant subgroup of the span of the type images is spanned by the type images inside
it**: project the type maps onto it along an invariant complement in the span. -/
theorem le_closure_typeIn (hI : I.Valid) {W : Type} [AddCommGroup W] [Finite W]
    (σ : Representation ℤ I.grp W) (S : AddSubgroup W) (hS : IsInv σ S)
    (hSK : S ≤ AddSubgroup.closure (typeImgs I σ)) :
    S ≤ AddSubgroup.closure {v | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
      ∃ X : (Fin (I.udim τ) → ZMod I.p) →+ W,
        (∀ (g : I.grp) x, X (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
          σ g (X x)) ∧ (∀ x, X x ∈ S) ∧ ∃ x, v = X x} := by
  set T : Set (AddSubgroup W) := {Y | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
    ∃ X : (Fin (I.udim τ) → ZMod I.p) →+ W,
      (∀ (g : I.grp) x, X (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
        σ g (X x)) ∧ Y = X.range}
  have hTi : ∀ Y ∈ T, IsInv σ Y := by
    rintro _ ⟨τ, hτ, X, hX, rfl⟩ g _ ⟨x, rfl⟩
    exact ⟨_, hX g x⟩
  have hT : ∀ Y ∈ T, ∀ Z, IsInv σ Z → Y ⊓ Z = ⊥ ∨ Y ≤ Z := by
    rintro _ ⟨τ, hτ, X, hX, rfl⟩ Z hZ
    exact range_typeMap_simple I hI σ hτ X hX Z hZ
  obtain ⟨C, hCi, hSC, hYC⟩ := exists_compl_of_simple σ T hTi hT S hS
  have hK_SC : AddSubgroup.closure (typeImgs I σ) ≤ S ⊔ C := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨τ, hτ, X, hX, x, rfl⟩
    exact hYC _ ⟨τ, hτ, X, hX, rfl⟩ ⟨x, rfl⟩
  have hpr : ∀ w ∈ AddSubgroup.closure (typeImgs I σ),
      pr S C w ∈ AddSubgroup.closure {v | ∃ τ : Option (ℕ × Bool),
        (∀ u, τ = some u → u.1 < I.t) ∧ ∃ X : (Fin (I.udim τ) → ZMod I.p) →+ W,
          (∀ (g : I.grp) x, X (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
            σ g (X x)) ∧ (∀ x, X x ∈ S) ∧ ∃ x, v = X x} := by
    intro w hw
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨τ, hτ, X, hX, x, rfl⟩ := hw
      have hXSC : ∀ x, X x ∈ S ⊔ C := fun x => hYC _ ⟨τ, hτ, X, hX, rfl⟩ ⟨x, rfl⟩
      refine AddSubgroup.subset_closure ⟨τ, hτ, prMap hSC X hXSC, fun g x => ?_,
        fun x => pr_mem (hXSC x), x, rfl⟩
      rw [prMap_apply, prMap_apply, hX, pr_rep σ hSC hS hCi g (hXSC x)]
    | zero => rw [pr_zero hSC]; exact zero_mem _
    | add a b ha hb iha ihb =>
      rw [pr_add hSC (hK_SC ha) (hK_SC hb)]
      exact add_mem iha ihb
    | neg a ha iha =>
      rw [pr_neg hSC (hK_SC ha)]
      exact neg_mem iha
  intro s hs
  rw [← pr_self hSC hs]
  exact hpr s (hSK hs)

/-- **`H^1(D, Hom(U_τ, S)) = 0` for every invariant `S ≤ K`**, for the trivial line and the
natural module of the special unitary factor `a` and its dual: by induction on `S`, splitting off
the image `R` of a nonzero type map (which is of type `a` or trivial, `typeMap_mem_of_ne`) with an
invariant complement (`h1_NS_sup`, `h1_NS_range`, `h1_type_pair`). -/
theorem h1_NS_KY (hI : I.Valid) (hp : I.p = 2) {a : ℕ} (ha : a < I.t)
    (hZa : ∀ c ∈ I.shape, ∀ f ∈ c, f.idx = a)
    (hsu : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SU)
    {τ : Option (ℕ × Bool)} (hτ : IsTypeA a τ) :
    ∀ S : AddSubgroup (DualA I), IsInv (σA I) S → S ≤ KY I →
      H1QuotZero (homRep (I.kerTypeRep τ) (σA I)) (NS S) ⊥ := by
  have : Finite (AddSubgroup (DualA I)) :=
    Finite.of_injective (fun H : AddSubgroup (DualA I) => (H : Set (DualA I)))
      SetLike.coe_injective
  intro S
  induction S using WellFoundedLT.induction with
  | _ S ih =>
  intro hS hSK
  by_cases hS0 : S = ⊥
  · subst hS0
    intro c hc _
    refine ⟨0, fun x => zero_mem _, fun g => ?_⟩
    rw [map_zero, sub_zero]
    rw [AddSubgroup.mem_bot]
    refine AddMonoidHom.ext fun x => ?_
    simpa using AddSubgroup.mem_bot.1 (hc g x)
  -- a nonzero type map into `S`
  have hcl := le_closure_typeIn I hI (σA I) S hS hSK
  obtain ⟨s, hsS, hs0⟩ : ∃ s ∈ S, s ≠ 0 := by
    by_contra h
    push Not at h
    exact hS0 (eq_bot_iff.2 fun s hs => AddSubgroup.mem_bot.2 (h s hs))
  obtain ⟨τ', hτ', X, hX, hXS, x₀, hx₀⟩ : ∃ τ' : Option (ℕ × Bool),
      (∀ u, τ' = some u → u.1 < I.t) ∧ ∃ X : (Fin (I.udim τ') → ZMod I.p) →+ DualA I,
        (∀ (g : I.grp) x, X (((I.kerTypeRep τ' g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
          σA I g (X x)) ∧ (∀ x, X x ∈ S) ∧ ∃ x, X x ≠ 0 := by
    by_contra h
    push Not at h
    have : AddSubgroup.closure {v | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
        ∃ X : (Fin (I.udim τ) → ZMod I.p) →+ DualA I,
          (∀ (g : I.grp) x, X (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
            σA I g (X x)) ∧ (∀ x, X x ∈ S) ∧ ∃ x, v = X x} ≤ ⊥ := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨τ, hτ, X, hX, hXS, x, rfl⟩
      exact AddSubgroup.mem_bot.2 (h τ hτ X hX hXS x)
    exact hs0 (AddSubgroup.mem_bot.1 (this (hcl hsS)))
  -- its type is trivial or of the factor `a`
  have hτ'A : IsTypeA a τ' := by
    rcases τ' with _ | ⟨b, δ⟩
    · exact Or.inl rfl
    · by_cases hba : b = a
      · exact Or.inr ⟨δ, by rw [hba]⟩
      · exfalso
        exact hx₀ (AddSubgroup.mem_bot.1 (typeMap_mem_of_ne I hI hp ha hZa (hτ' _ rfl) hba δ ⊥ X
          (fun g x => by rw [hX, sub_self]; exact zero_mem _) x₀))
  -- it is injective
  have hXinj : Function.Injective X := by
    rcases GroupIso.W7Cogen.kerType_simple I hI τ' hτ' X.ker (fun g w hw => by
        change X _ = 0
        rw [hX, show X w = 0 from hw, map_zero]) with h | h
    · exact (injective_iff_map_eq_zero X).2 fun x hx => by
        have : x ∈ X.ker := hx
        rwa [h, AddSubgroup.mem_bot] at this
    · have : x₀ ∈ X.ker := by rw [h]; exact AddSubgroup.mem_top x₀
      exact absurd this hx₀
  -- an invariant complement of `R = X(U_τ')` in `S`
  set R := X.range
  have hRinv : IsInv (σA I) R := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨_, hX g x⟩
  have hRS : R ≤ S := by rintro _ ⟨x, rfl⟩; exact hXS x
  set T : Set (AddSubgroup (DualA I)) := {Y | ∃ τ : Option (ℕ × Bool),
    (∀ u, τ = some u → u.1 < I.t) ∧ ∃ Y' : (Fin (I.udim τ) → ZMod I.p) →+ DualA I,
      (∀ (g : I.grp) x, Y' (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
        σA I g (Y' x)) ∧ (∀ x, Y' x ∈ S) ∧ Y = Y'.range}
  obtain ⟨C, hCi, hRC, hYC⟩ := exists_compl_of_simple (σA I) T
    (by rintro _ ⟨τ, hτ, Y', hY', -, rfl⟩ g _ ⟨x, rfl⟩; exact ⟨_, hY' g x⟩)
    (by rintro _ ⟨τ, hτ, Y', hY', -, rfl⟩ Z hZ; exact range_typeMap_simple I hI _ hτ Y' hY' Z hZ)
    R hRinv
  have hSRC : S ≤ R ⊔ C := by
    refine hcl.trans ((AddSubgroup.closure_le _).2 ?_)
    rintro _ ⟨τ, hτ, Y', hY', hY'S, x, rfl⟩
    exact hYC _ ⟨τ, hτ, Y', hY', hY'S, rfl⟩ ⟨x, rfl⟩
  set S' := S ⊓ C
  have hS'inv : IsInv (σA I) S' := fun g w hw => ⟨hS g w hw.1, hCi g w hw.2⟩
  have hRS' : R ⊓ S' = ⊥ := eq_bot_iff.2 fun w hw => hRC ▸ ⟨hw.1, hw.2.2⟩
  have hSeq : S = R ⊔ S' := by
    refine le_antisymm (fun s hs => ?_) (sup_le hRS inf_le_left)
    obtain ⟨r, hr, c, hc, rfl⟩ := AddSubgroup.mem_sup.1 (hSRC hs)
    refine AddSubgroup.add_mem_sup hr ⟨?_, hc⟩
    have : c = (r + c) - r := by abel
    rw [this]
    exact S.sub_mem hs (hRS hr)
  have hS'lt : S' < S := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have hx : X x₀ ∈ R ⊓ S' := ⟨⟨x₀, rfl⟩, h ▸ hXS x₀⟩
    rw [hRS', AddSubgroup.mem_bot] at hx
    exact hx₀ hx
  have h1S' := ih S' hS'lt hS'inv (inf_le_left.trans hSK)
  have h1R := h1_NS_range (I.kerTypeRep τ) (σA I) (I.kerTypeRep τ') X hXinj hX
    (h1_type_pair I hI hp ha hsu hτ hτ'A)
  rw [hSeq]
  exact h1_NS_sup (I.kerTypeRep τ) (σA I) R S' hRinv hS'inv hRS' h1R h1S'

/-- **No type submodule in `D(A)/K`** (`family:combined-characteristic-two-action`, `family:representation-reduction`) for `p = 2`, an ambient
module all of whose components involve only the factor `a`, and a factor `a` of special unitary
type for every classical witness. -/
theorem noTypeSub_dualA (hI : I.Valid) (hp : I.p = 2) {a : ℕ} (ha : a < I.t)
    (hZa : ∀ c ∈ I.shape, ∀ f ∈ c, f.idx = a)
    (hsu : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .SU) :
    NoTypeSub I (σA I) ⊤ (KY I) := by
  intro τ hτ T _ hT
  have hτA : IsTypeA a τ ∨ ∃ b δ, τ = some (b, δ) ∧ b ≠ a := by
    rcases τ with _ | ⟨b, δ⟩
    · exact Or.inl (Or.inl rfl)
    · by_cases hba : b = a
      · exact Or.inl (Or.inr ⟨δ, by rw [hba]⟩)
      · exact Or.inr ⟨b, δ, rfl, hba⟩
  rcases hτA with hτA | ⟨b, δ, rfl, hba⟩
  · obtain ⟨b, hbK, hb⟩ := exists_equivariant_of_h1 (I.kerTypeRep τ) (σA I) (KY I)
      (closure_typeImgs_inv I (σA I))
      (h1_NS_KY I hI hp ha hZa hsu hτA (KY I) (closure_typeImgs_inv I (σA I)) le_rfl) T hT
    intro x
    have h1 : (T - b) x ∈ KY I := AddSubgroup.subset_closure ⟨τ, hτ, T - b, hb, x, rfl⟩
    have := (KY I).add_mem h1 (hbK x)
    simpa using this
  · exact typeMap_mem_of_ne I hI hp ha hZa (hτ _ rfl) hba δ (KY I) T hT

end GroupIso.W20CogenSU
