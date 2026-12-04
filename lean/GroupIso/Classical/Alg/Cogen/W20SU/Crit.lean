import GroupIso.Classical.Alg.Cogen.W18.DegOne
import GroupIso.Classical.Alg.Cogen.W10.LinDual
import GroupIso.Classical.Alg.Cogen.W20SU.Lin

/-!
# Maps from the dual of the enveloping algebra into an injective target

A helper for `W19CogenTy.envCoverK_fqOut_unitary` (`family:combined-characteristic-two-action`, `family:representation-reduction`),
namespace `GroupIso.W20CogenSU`.

Write `A` for the enveloping algebra of `M` over `F_p`, `D(A)` for its dual (`W9Cogen.DualA`) and
`K ≤ D(A)` for the span of the images of the trivial line, the natural modules and their duals
(`KY`). The paper identifies the indecomposable injective summands of `D(A)` with explicit models
and maps each of them to the target (`family:combined-characteristic-two-action`, `family:representation-reduction`). This file proves an
abstract form of that step (`envCoverK_of_injective`): the conclusion `W18Cogen.EnvCoverK` holds
for a target `E₀ = N/P` (with a representation presenting it) as soon as

* `N/P` is injective over `A` (`ReprRedInst`-level `IsAInjective`);
* every simple subquotient of `M` that contains no image of the trivial line, a natural module or
  a dual (`NoTypeSub`) embeds into `N/P`;
* `D(A)/K` contains no image of the trivial line, a natural module or a dual (`NoTypeSub` for
  `⊤/K`).

Proof. Take all additive maps `D(A) → N` that are equivariant modulo `P` and send `K` into `P`
(finitely many). Their common kernel `C` contains `K`; if `C ≠ K`, a minimal invariant `Z` with
`K < Z ≤ C` is a simple extension of `K`. Since `D(A)` is the sum of the lifts of the coordinate
functionals of `M` (`W10Cogen.dualA_eq_sum_liftB`), there is a first lift `liftB b` with
`Z ≤ K + Σ_{b' ≤ b} liftB b' (M)`; then `liftB b` identifies a simple subquotient `X₁/X₀` of `M`
with `Z/K` (`exists_good_of_simple`), which contains no type image by the third hypothesis. Its
embedding into `N/P` extends to `M` (injectivity), factors through the sum map
`(y, x) ↦ y + liftB b x` (`exists_factor`), and extends again from `K + Σ_{b' ≤ b} liftB b' (M)` to
`D(A)` (injectivity): this map sends `K` into `P` but not `Z`, a contradiction.

* `NoTypeSub`: a subquotient without images of the type modules.
* `KY`: the span of the type images in `D(A)`.
* `rel_dualA`: `D(A)` is an `A`-module (every relation of `M` holds on it).
* `exists_good_of_simple`, `envCoverK_of_injective`: the criterion.

All proved.
-/

namespace GroupIso.W20CogenSU

open GroupIso.Classical GroupIso.W9Cogen GroupIso.W10Cogen Matrix

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- `X₁/X₀` contains no image of the trivial line, a natural module or a dual: every additive map
`T : U_τ → X₁` from a type module, equivariant modulo `X₀`, lands in `X₀`. -/
def NoTypeSub {W : Type} [AddCommGroup W] (σ : Representation ℤ I.grp W)
    (X₁ X₀ : AddSubgroup W) : Prop :=
  ∀ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) →
    ∀ T : (Fin (I.udim τ) → ZMod I.p) →+ W, (∀ x, T x ∈ X₁) →
      (∀ (g : I.grp) x, T (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) -
        σ g (T x) ∈ X₀) → ∀ x, T x ∈ X₀

/-- The span `K` of the images of the trivial line, the natural modules and their duals in
`D(A)`. -/
noncomputable abbrev KY : AddSubgroup (DualA I) := AddSubgroup.closure (typeImgs I (σA I))

/-- The span of the type images is invariant. -/
theorem closure_typeImgs_inv {W : Type} [AddCommGroup W] (σ : Representation ℤ I.grp W) :
    IsInv σ (AddSubgroup.closure (typeImgs I σ)) := by
  intro g x hx
  induction hx using AddSubgroup.closure_induction with
  | mem v hv =>
    obtain ⟨τ, hτ, X, hX, x, rfl⟩ := hv
    exact AddSubgroup.subset_closure ⟨τ, hτ, X, hX, _, (hX g x).symm⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact neg_mem ha

/-- **`D(A)` is an `A`-module**: every `ℤ`-relation among the operators of `D` on `M` holds on
`D(A)`, since `D` acts on `D(A)` through `A`. -/
theorem rel_dualA (c : I.grp →₀ ℤ) (hc : (c.sum fun g k => k • I.repM g) = 0) :
    (c.sum fun g k => k • σA I g) = 0 := by
  have ha : (c.sum fun g k => k • envOf I g) = 0 := by
    apply Subtype.ext
    refine LinearMap.ext fun y => ?_
    have := congrArg (fun F => F y) hc
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.zero_apply] at this
    simp only [Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply,
      ZeroMemClass.coe_zero, LinearMap.zero_apply]
    rw [← this]
    exact Finset.sum_congr rfl fun g _ => rfl
  refine LinearMap.ext fun f => ?_
  have e : (c.sum fun g k => k • σA I g) f = (c.sum fun g k => k • envOf I g) • f := by
    simp only [Finsupp.sum, LinearMap.sum_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [LinearMap.smul_apply, σA_apply]
    refine DualReg.ext fun b => ?_
    rw [← Int.cast_smul_eq_zsmul (ZMod I.p), DualReg.fsmul_apply, DualReg.smul_apply,
      DualReg.smul_apply, ← Int.cast_smul_eq_zsmul (ZMod I.p) (c g) (envOf I g),
      Algebra.mul_smul_comm, map_smul, smul_eq_mul]
  rw [e, ha, zero_smul, LinearMap.zero_apply]

/-- The partial sums `K + Σ_{b < k} liftB b (M)`. -/
noncomputable def lowY (k : ℕ) : AddSubgroup (DualA I) :=
  AddSubgroup.closure (typeImgs I (σA I) ∪ {w | ∃ (b : Fin I.D) (y : Fin I.D → ZMod I.p),
    b.val < k ∧ w = liftB I b y})

theorem KY_le_lowY (k : ℕ) : KY I ≤ lowY I k :=
  AddSubgroup.closure_mono Set.subset_union_left

theorem lowY_mono {k k' : ℕ} (h : k ≤ k') : lowY I k ≤ lowY I k' := by
  refine AddSubgroup.closure_mono (Set.union_subset_union_right _ ?_)
  rintro w ⟨b, y, hb, rfl⟩
  exact ⟨b, y, lt_of_lt_of_le hb h, rfl⟩

theorem lowY_inv (k : ℕ) : IsInv (σA I) (lowY I k) := by
  intro g x hx
  induction hx using AddSubgroup.closure_induction with
  | mem v hv =>
    rcases hv with ⟨τ, hτ, X, hX, x, rfl⟩ | ⟨b, y, hb, rfl⟩
    · exact AddSubgroup.subset_closure (Or.inl ⟨τ, hτ, X, hX, _, (hX g x).symm⟩)
    · rw [← liftB_equivariant]
      exact AddSubgroup.subset_closure (Or.inr ⟨b, _, hb, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | neg a _ ha => rw [map_neg]; exact neg_mem ha

theorem lowY_zero : lowY I 0 = KY I := by
  refine le_antisymm (AddSubgroup.closure_le _ |>.2 ?_) (KY_le_lowY I 0)
  rintro w (hw | ⟨b, y, hb, rfl⟩)
  · exact AddSubgroup.subset_closure hw
  · exact absurd hb (Nat.not_lt_zero _)

theorem liftB_mem_lowY {k : ℕ} (b : Fin I.D) (hb : b.val < k) (y : Fin I.D → ZMod I.p) :
    liftB I b y ∈ lowY I k :=
  AddSubgroup.subset_closure (Or.inr ⟨b, y, hb, rfl⟩)

theorem lowY_top : lowY I I.D = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨y, rfl⟩ := dualA_eq_sum_liftB I f
  exact AddSubgroup.sum_mem _ fun b _ => liftB_mem_lowY I b b.2 (y b)

theorem mem_lowY_succ {k : ℕ} (hk : k < I.D) {w : DualA I} (hw : w ∈ lowY I (k + 1)) :
    ∃ y ∈ lowY I k, ∃ x, w = y + liftB I ⟨k, hk⟩ x := by
  induction hw using AddSubgroup.closure_induction with
  | mem v hv =>
    rcases hv with hv | ⟨b, y, hb, rfl⟩
    · exact ⟨v, AddSubgroup.subset_closure (Or.inl hv), 0, by rw [map_zero, add_zero]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hb with hb | hb
      · exact ⟨_, liftB_mem_lowY I b hb y, 0, by rw [map_zero, add_zero]⟩
      · refine ⟨0, zero_mem _, y, ?_⟩
        rw [zero_add]
        have hb' : b = ⟨k, hk⟩ := Fin.ext hb
        rw [hb']
  | zero => exact ⟨0, zero_mem _, 0, by rw [map_zero, add_zero]⟩
  | add a b _ _ ha hb =>
    obtain ⟨y, hy, x, rfl⟩ := ha
    obtain ⟨y', hy', x', rfl⟩ := hb
    exact ⟨y + y', add_mem hy hy', x + x', by rw [map_add]; abel⟩
  | neg a _ ha =>
    obtain ⟨y, hy, x, rfl⟩ := ha
    exact ⟨-y, neg_mem hy, -x, by rw [map_neg, neg_add]⟩

variable {I}

/-- **A simple extension of `K` in `D(A)` is detected by a map to an injective target** (`family:representation-reduction`): under the hypotheses of `envCoverK_of_injective`, for every invariant `Z` with `Z/K`
simple there is an additive map `f : D(A) → N`, equivariant modulo `P`, sending `K` into `P` and
some element of `Z` outside `P`. -/
theorem exists_good_of_simple (o : ReprRedOut) (ρ : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (hden : IsInv (matRepZ ρ) (I.denOf o.modI))
    (hinj : IsAInjective I.repM (matRepZ ρ) (I.numOf o.modI) (I.denOf o.modI))
    (hemb : ∀ X₁ X₀ : AddSubgroup (Fin I.D → ZMod I.p), IsSimpleAdd I.repM X₁ X₀ →
      NoTypeSub I I.repM X₁ X₀ →
        EmbedsAdd I.repM X₁ X₀ (matRepZ ρ) (I.numOf o.modI) (I.denOf o.modI))
    (hext : NoTypeSub I (σA I) ⊤ (KY I))
    (Z : AddSubgroup (DualA I)) (hZ : IsSimpleAdd (σA I) Z (KY I)) :
    ∃ f : DualA I →+ (Fin o.modI.dim → ZMod I.p), (∀ w, f w ∈ I.numOf o.modI) ∧
      (∀ g w, f (σA I g w) - matRepZ ρ g (f w) ∈ I.denOf o.modI) ∧
      (∀ w ∈ KY I, f w ∈ I.denOf o.modI) ∧ ∃ z ∈ Z, f z ∉ I.denOf o.modI := by
  set Nn := I.numOf o.modI
  set P := I.denOf o.modI
  set σN := matRepZ ρ
  set K := KY I with hK
  have hKinv : IsInv (σA I) K := closure_typeImgs_inv I (σA I)
  have hKZ : K ≤ Z := hZ.lt.le
  -- the first partial sum containing `Z`
  set Wk : ℕ → AddSubgroup (DualA I) := fun k => (Z ⊓ lowY I k) ⊔ K with hWk
  have hWinv : ∀ k, IsInv (σA I) (Wk k) := fun k =>
    isInv_sup _ (fun g x hx => ⟨hZ.invN g x hx.1, lowY_inv I k g x hx.2⟩) hKinv
  have hWle : ∀ k, Wk k ≤ Z := fun k => sup_le inf_le_left hKZ
  have hWge : ∀ k, K ≤ Wk k := fun k => le_sup_right
  have hWD : Wk I.D = Z := by
    simp only [hWk, lowY_top, inf_top_eq]
    exact sup_eq_left.2 hKZ
  have hW0 : Wk 0 = K := by
    simp only [hWk, lowY_zero]
    exact sup_eq_right.2 inf_le_right
  have hex : ∃ k, Wk k = Z := ⟨I.D, hWD⟩
  classical
  set k₀ := Nat.find hex with hk₀
  have hk₀Z : Wk k₀ = Z := Nat.find_spec hex
  have hk₀pos : k₀ ≠ 0 := by
    intro h
    rw [h, hW0] at hk₀Z
    exact hZ.lt.ne hk₀Z
  obtain ⟨m, hm⟩ : ∃ m, k₀ = m + 1 := Nat.exists_eq_succ_of_ne_zero hk₀pos
  have hWm : Wk m = K := by
    rcases hZ.simple (Wk m) (hWge m) (hWle m) (hWinv m) with h | h
    · exact h
    · exact absurd h (Nat.find_min hex (by omega))
  have hWm1 : Wk (m + 1) = Z := hm ▸ hk₀Z
  have hmD : m < I.D := by
    by_contra h
    have : lowY I m = ⊤ := eq_top_iff.2 ((lowY_top I).symm.le.trans (lowY_mono I (by omega)))
    rw [show Wk m = (Z ⊓ lowY I m) ⊔ K from rfl, this, inf_top_eq, sup_eq_left.2 hKZ] at hWm
    exact hZ.lt.ne hWm.symm
  have hZlow : ∀ z ∈ Z, z ∈ lowY I m → z ∈ K := by
    intro z hz hz'
    have : z ∈ Wk m := AddSubgroup.mem_sup_left ⟨hz, hz'⟩
    rwa [hWm] at this
  have hZup : Z ≤ lowY I (m + 1) := by
    rw [← hWm1]
    exact sup_le inf_le_right ((KY_le_lowY I _))
  set b₀ : Fin I.D := ⟨m, hmD⟩
  set L := lowY I m
  have hLinv : IsInv (σA I) L := lowY_inv I m
  have hKL : K ≤ L := KY_le_lowY I m
  -- the simple subquotient `X₁/X₀` of `M`
  set X₁ : AddSubgroup (Fin I.D → ZMod I.p) := (Z ⊔ L).comap (liftB I b₀)
  set X₀ : AddSubgroup (Fin I.D → ZMod I.p) := L.comap (liftB I b₀)
  have hX₀₁ : X₀ ≤ X₁ := AddSubgroup.comap_mono le_sup_right
  have hZsplit : ∀ z ∈ Z, ∃ y ∈ L, ∃ x ∈ X₁, z = y + liftB I b₀ x := by
    intro z hz
    obtain ⟨y, hy, x, rfl⟩ := mem_lowY_succ I hmD (hZup hz)
    refine ⟨y, hy, x, ?_, rfl⟩
    change liftB I b₀ x ∈ Z ⊔ L
    have : liftB I b₀ x = (y + liftB I b₀ x) + -y := by abel
    rw [this]
    exact add_mem (AddSubgroup.mem_sup_left hz) (AddSubgroup.mem_sup_right (neg_mem hy))
  obtain ⟨z₀, hz₀Z, hz₀K⟩ := IsConcreteLE.exists_of_lt hZ.lt
  have hX₁inv : IsInv I.repM X₁ := fun g x hx => by
    change liftB I b₀ (I.repM g x) ∈ Z ⊔ L
    rw [liftB_equivariant]
    exact isInv_sup _ hZ.invN hLinv g _ hx
  have hX₀inv : IsInv I.repM X₀ := fun g x hx => by
    change liftB I b₀ (I.repM g x) ∈ L
    rw [liftB_equivariant]
    exact hLinv g _ hx
  have hsimp : IsSimpleAdd I.repM X₁ X₀ := by
    refine ⟨lt_of_le_of_ne hX₀₁ fun h => ?_, hX₁inv, hX₀inv, fun X hX₀X hXX₁ hXinv => ?_⟩
    · obtain ⟨y, hy, x, hx, rfl⟩ := hZsplit z₀ hz₀Z
      have hx0 : x ∈ X₀ := h ▸ hx
      exact hz₀K (hZlow _ hz₀Z (add_mem hy hx0))
    · set ZX : AddSubgroup (DualA I) := ((X.map (liftB I b₀) ⊔ L) ⊓ Z) ⊔ K
      have hZXinv : IsInv (σA I) ZX := by
        refine isInv_sup _ (fun g w hw => ⟨?_, hZ.invN g w hw.2⟩) hKinv
        refine isInv_sup _ ?_ hLinv g w hw.1
        rintro g _ ⟨x, hx, rfl⟩
        exact ⟨I.repM g x, hXinv g x hx, liftB_equivariant I b₀ g x⟩
      rcases hZ.simple ZX le_sup_right (sup_le inf_le_right hKZ) hZXinv with h | h
      · left
        refine le_antisymm (fun x hx => ?_) hX₀X
        obtain ⟨z, hz, y, hy, hzy⟩ := AddSubgroup.mem_sup.1 (hXX₁ hx)
        have hz' : z ∈ ZX := by
          refine AddSubgroup.mem_sup_left ⟨?_, hz⟩
          have : z = liftB I b₀ x + -y := by rw [← hzy]; abel
          rw [this]
          exact add_mem (AddSubgroup.mem_sup_left ⟨x, hx, rfl⟩)
            (AddSubgroup.mem_sup_right (neg_mem hy))
        rw [h] at hz'
        change liftB I b₀ x ∈ L
        rw [← hzy]
        exact add_mem (hKL hz') hy
      · right
        refine le_antisymm hXX₁ fun x hx => ?_
        obtain ⟨z, hz, y, hy, hzy⟩ := AddSubgroup.mem_sup.1 hx
        have hz' : z ∈ ZX := h ▸ hz
        obtain ⟨u, hu, κ, hκ, rfl⟩ := AddSubgroup.mem_sup.1 hz'
        obtain ⟨v, hv, y', hy', rfl⟩ := AddSubgroup.mem_sup.1 hu.1
        obtain ⟨x', hx', rfl⟩ := hv
        have hd : x - x' ∈ X₀ := by
          change liftB I b₀ (x - x') ∈ L
          have : liftB I b₀ (x - x') = y' + κ + y := by
            rw [map_sub, ← hzy]; abel
          rw [this]
          exact add_mem (add_mem hy' (hKL hκ)) hy
        have := X.add_mem (hX₀X hd) hx'
        rwa [sub_add_cancel] at this
  -- `X₁/X₀` contains no type image
  have hnt : NoTypeSub I I.repM X₁ X₀ := by
    intro τ hτ T hT hTe x
    obtain ⟨s, hs⟩ := exists_proj (p := I.p) Z L
    set T' : (Fin (I.udim τ) → ZMod I.p) →+ DualA I := (s.comp (liftB I b₀)).comp T
    have hsT : ∀ x, s (liftB I b₀ (T x)) ∈ Z ∧ liftB I b₀ (T x) - s (liftB I b₀ (T x)) ∈ L :=
      fun x => hs _ (hT x)
    have hT'K : ∀ x, T' x ∈ K := by
      refine hext τ hτ T' (fun _ => AddSubgroup.mem_top _) fun g x => ?_
      apply hZlow
      · exact Z.sub_mem (hsT _).1 (hZ.invN g _ (hsT x).1)
      · have h1 := (hsT (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x)).2
        have h2 : liftB I b₀ (T (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) -
            I.repM g (T x)) ∈ L := hTe g x
        have h3 := hLinv g _ (hsT x).2
        rw [map_sub, liftB_equivariant] at h2
        rw [map_sub] at h3
        have := L.sub_mem (L.add_mem h2 h3) h1
        convert this using 1
        simp only [T', AddMonoidHom.coe_comp, Function.comp_apply]
        abel
    change liftB I b₀ (T x) ∈ L
    have : liftB I b₀ (T x) = T' x + (liftB I b₀ (T x) - s (liftB I b₀ (T x))) := by
      simp only [T', AddMonoidHom.coe_comp, Function.comp_apply]; abel
    rw [this]
    exact add_mem (hKL (hT'K x)) (hsT x).2
  -- the embedding of `X₁/X₀`, extended to `M`
  obtain ⟨E, hEN, hEinj, hEP, hEeq⟩ := hemb X₁ X₀ hsimp hnt
  obtain ⟨E', hE'N, hE'eq, hE'E⟩ := hinj (Fin I.D → ZMod I.p) I.repM (fun c hc => hc) X₁ hX₁inv E
    hEN hEeq
  -- factor through `(y, x) ↦ y + liftB b₀ x` on `L × M`
  set φ : DualA I × (Fin I.D → ZMod I.p) →+ DualA I :=
    AddMonoidHom.coprod (AddMonoidHom.id _) (liftB I b₀)
  have hφ : ∀ g u, φ (prodRep (σA I) I.repM g u) = σA I g (φ u) := by
    rintro g ⟨y, x⟩
    simp only [φ, prodRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.prodMap_apply,
      AddMonoidHom.coprod_apply, AddMonoidHom.id_apply, map_add, liftB_equivariant]
  set U₀ : AddSubgroup (DualA I × (Fin I.D → ZMod I.p)) := L.prod ⊤
  have hU₀ : IsInv (prodRep (σA I) I.repM) U₀ := by
    rintro g ⟨y, x⟩ ⟨hy, -⟩
    exact ⟨hLinv g y hy, AddSubgroup.mem_top _⟩
  set F : DualA I × (Fin I.D → ZMod I.p) →+ (Fin o.modI.dim → ZMod I.p) :=
    E'.comp (AddMonoidHom.snd _ _)
  have hE'X₀ : ∀ x ∈ X₀, E' x ∈ P := fun x hx => by
    have := P.add_mem (hE'E x (hX₀₁ hx)) (hEP x hx)
    rwa [sub_add_cancel] at this
  obtain ⟨e, he1, he2, he3⟩ := exists_factor (p := I.p) (prodRep (σA I) I.repM) (σA I) σN φ hφ
    U₀ hU₀ P hden F (fun g u _ => hE'eq g u.2) (by
      rintro ⟨y, x⟩ ⟨hy, -⟩ h0
      change E' x ∈ P
      apply hE'X₀
      change liftB I b₀ x ∈ L
      have : liftB I b₀ x = -y := eq_neg_of_add_eq_zero_right h0
      rw [this]
      exact neg_mem hy)
  -- the image of `L × M` is `lowY (m + 1)`
  set L₁ := U₀.map φ
  have hL₁ : IsInv (σA I) L₁ := by
    rintro g _ ⟨u, hu, rfl⟩
    exact ⟨_, hU₀ g u hu, hφ g u⟩
  have hZL₁ : Z ≤ L₁ := fun z hz => by
    obtain ⟨y, hy, x, -, rfl⟩ := hZsplit z hz
    exact ⟨(y, x), ⟨hy, AddSubgroup.mem_top _⟩, rfl⟩
  have hKL₁ : K ≤ L₁ := fun κ hκ => ⟨(κ, 0), ⟨hKL hκ, AddSubgroup.mem_top _⟩, by
    simp [φ]⟩
  -- extend to `D(A)`
  obtain ⟨f, hfN, hfeq, hfe⟩ := hinj (DualA I) (σA I) (rel_dualA I) L₁ hL₁ e (fun w _ => by
      obtain ⟨u, hu⟩ := he3 w
      rw [hu]
      exact hE'N _) he2
  refine ⟨f, hfN, hfeq, fun κ hκ => ?_, z₀, hz₀Z, fun hz₀P => ?_⟩
  · have h1 := hfe κ (hKL₁ hκ)
    have h2 := he1 (κ, 0) ⟨hKL hκ, AddSubgroup.mem_top _⟩
    have h0 : φ (κ, 0) = κ := by simp [φ]
    rw [h0] at h2
    have hF0 : F (κ, 0) = 0 := by simp [F]
    rw [hF0, sub_zero] at h2
    have := P.add_mem h1 h2
    rwa [sub_add_cancel] at this
  · obtain ⟨y, hy, x, hx, hz⟩ := hZsplit z₀ hz₀Z
    have h1 := hfe z₀ (hZL₁ hz₀Z)
    have h2 := he1 (y, x) ⟨hy, AddSubgroup.mem_top _⟩
    have hφyx : φ (y, x) = z₀ := by rw [hz]; rfl
    rw [hφyx] at h2
    have h3 := hE'E x hx
    have hEx : E x ∈ P := by
      have := P.sub_mem (P.sub_mem (P.sub_mem hz₀P h1) h2) h3
      convert this using 1
      simp only [F, AddMonoidHom.coe_comp, AddMonoidHom.coe_snd, Function.comp_apply]
      abel
    have hx0 := hEinj x hx hEx
    exact hz₀K (hZlow z₀ hz₀Z (hz ▸ add_mem hy hx0))

/-- **The maps from `D(A)` to an injective target** (`family:combined-characteristic-two-action`, `family:representation-reduction`; see the
module docstring): if `N/P` (presented by `o.modI` with a representation `ρ` agreeing with the
listed matrices) is injective over `A`, every simple subquotient of `M` without type images embeds
into `N/P`, and `D(A)/K` contains no type image, then `W18Cogen.EnvCoverK I o` holds. -/
theorem envCoverK_of_injective (o : ReprRedOut) (ρ : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (hρ : I.PresRep o.modI ρ) (hden : IsInv (matRepZ ρ) (I.denOf o.modI))
    (hinj : IsAInjective I.repM (matRepZ ρ) (I.numOf o.modI) (I.denOf o.modI))
    (hemb : ∀ X₁ X₀ : AddSubgroup (Fin I.D → ZMod I.p), IsSimpleAdd I.repM X₁ X₀ →
      NoTypeSub I I.repM X₁ X₀ →
        EmbedsAdd I.repM X₁ X₀ (matRepZ ρ) (I.numOf o.modI) (I.denOf o.modI))
    (hext : NoTypeSub I (σA I) ⊤ (KY I)) :
    W18Cogen.EnvCoverK I o := by
  set P := I.denOf o.modI
  set σN := matRepZ ρ
  set K := KY I
  have hKinv : IsInv (σA I) K := closure_typeImgs_inv I (σA I)
  set Good : (DualA I →+ (Fin o.modI.dim → ZMod I.p)) → Prop := fun f =>
    (∀ w, f w ∈ I.numOf o.modI) ∧ (∀ g w, f (σA I g w) - σN g (f w) ∈ P) ∧ ∀ w ∈ K, f w ∈ P
  have : Finite (DualA I →+ (Fin o.modI.dim → ZMod I.p)) :=
    Finite.of_injective (fun f : DualA I →+ (Fin o.modI.dim → ZMod I.p) =>
      (f : DualA I → (Fin o.modI.dim → ZMod I.p))) DFunLike.coe_injective
  have : Finite {f // Good f} := Subtype.finite
  obtain ⟨s, ⟨en⟩⟩ := Finite.exists_equiv_fin {f // Good f}
  refine ⟨s, fun k => (en.symm k).1, fun k w => (en.symm k).2.1 w, ?_, ?_, ?_⟩
  · intro k j hj g hg w
    have h := (en.symm k).2.2.1 g w
    have e : σN g ((en.symm k).1 w) = decMat (decFp I.p) o.modI.dim o.modI.dim
        (o.modI.act.getD j []) *ᵥ (en.symm k).1 w := by
      change ((ρ g : GL (Fin o.modI.dim) (ZMod I.p)) :
        Matrix (Fin o.modI.dim) (Fin o.modI.dim) (ZMod I.p)) *ᵥ _ = _
      rw [hρ j g hg hj]
    rwa [e] at h
  · intro w hw
    by_contra hwK
    -- the common kernel of all good maps
    set C : AddSubgroup (DualA I) :=
      { carrier := {w | ∀ f, Good f → f w ∈ P}
        add_mem' := fun ha hb f hf => by rw [map_add]; exact P.add_mem (ha f hf) (hb f hf)
        zero_mem' := fun f _ => by rw [map_zero]; exact P.zero_mem
        neg_mem' := fun ha f hf => by rw [map_neg]; exact P.neg_mem (ha f hf) }
    have hwC : w ∈ C := fun f hf => by
      have := hw (en ⟨f, hf⟩)
      simpa using this
    have hCinv : IsInv (σA I) C := by
      intro g x hx f hf
      have := P.add_mem (hf.2.1 g x) (hden g _ (hx f hf))
      rwa [sub_add_cancel] at this
    have hKC : K ≤ C := fun x hx f hf => hf.2.2 x hx
    set 𝒵 : Set (AddSubgroup (DualA I)) := {Z | IsInv (σA I) Z ∧ K < Z ∧ Z ≤ C}
    have : Finite (AddSubgroup (DualA I)) :=
      Finite.of_injective (fun H : AddSubgroup (DualA I) => (H : Set (DualA I)))
        SetLike.coe_injective
    have hne : 𝒵.Nonempty :=
      ⟨C, hCinv, lt_of_le_of_ne hKC fun h => hwK (by rw [← h] at hwC; exact hwC), le_rfl⟩
    obtain ⟨Z, ⟨hZinv, hKZ, hZC⟩, hmin⟩ := (Set.toFinite 𝒵).exists_minimal hne
    have hsimp : IsSimpleAdd (σA I) Z K := by
      refine ⟨hKZ, hZinv, hKinv, fun X hKX hXZ hXinv => ?_⟩
      rcases eq_or_lt_of_le hKX with h | h
      · exact Or.inl h.symm
      · exact Or.inr (le_antisymm hXZ (hmin ⟨hXinv, h, hXZ.trans hZC⟩ hXZ))
    obtain ⟨f, hfN, hfeq, hfK, z, hz, hfz⟩ :=
      exists_good_of_simple o ρ hden hinj hemb hext Z hsimp
    exact hfz (hZC hz f ⟨hfN, hfeq, hfK⟩)
  · intro k w hw
    exact (en.symm k).2.2.2 w (AddSubgroup.subset_closure hw)

end GroupIso.W20CogenSU
