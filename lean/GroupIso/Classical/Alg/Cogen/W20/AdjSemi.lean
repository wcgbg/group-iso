import GroupIso.Classical.Alg.Cogen.W20.AdjKill
import GroupIso.Classical.Alg.Cogen.W11.SemiEnv

/-!
# One adjoint component: the twisted part of `D(A_ρ)`

A helper for `W17Cogen.envCoverK_fqOut_adjoint` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSL`. The twisted products `L^n ⊗ (L^n)^{*[j]}`, `0 < j < f`, of the adjoint
component of a special linear factor are absolutely irreducible (`adj_twisted_irred`, from
`Cited.steinberg_twistProduct_absIrred` through `slPair_full`), so over `F_2` they are sums of
simple modules ("scalar restriction preserves semisimplicity since the field extension is
separable", `family:binary-images`; `W4OddR.sumSimple_of_irred`). Hence the part of `M^{dim M}`
killed by the idempotent `e` of `gl_n(L)` is semisimple (`sumSimple_YWA`), and `(1 - e) D(A_ρ)`,
a quotient of it (`W10Cogen.dualA_eq_sum_liftB`), has an equivariant section: its coordinates are
equivariant maps `D(A_ρ) → M` into the twisted part whose common kernel is killed by `1 - e`
(`exists_twistedMapsA`), as for the square (`exists_twistedMaps`).

All proved; the cited input is `Cited.steinberg_twistProduct_absIrred`.
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.Classical.W4OddR

/-- **The twisted adjoint products are irreducible**: for `0 < j < f`, an `L`-subspace of
`Mat(n, K)` invariant under `Y ↦ A Y (B^{[j]})ᵀ` (`A = ρ_δ(g)`, `B = ρ_{!δ}(g)`) is `0` or
everything (`slPair_full`). -/
theorem adj_twisted_irred {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} (hn : 64 ≤ n)
    {f : ℕ} (he : Fintype.card K = 2 ^ f) {G : Type*} [Group G]
    (ρ : G →* GL (Fin n) K) (hmem : ∀ g, ρ g ∈ slG K n) (hsurj : ∀ h ∈ slG K n, ∃ g, ρ g = h)
    (δ : Bool) {j : ℕ} (hj0 : 0 < j) (hjf : j < f) (V : Submodule K (Matrix (Fin n) (Fin n) K))
    (hV : ∀ g, ∀ Y ∈ V,
      ((if δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * Y *
        ((((if !δ then dualHom n (ρ g) else ρ g : GL (Fin n) K) :
          Matrix (Fin n) (Fin n) K).map fun z => z ^ 2 ^ j)ᵀ) ∈ V) :
    V = ⊥ ∨ V = ⊤ := by
  let σ : G →* (ClForm.linear : ClForm K n).derived := ρ.codRestrict _ hmem
  have hσ : Function.Surjective σ := by
    rintro ⟨h, hh⟩
    obtain ⟨g, hg⟩ := hsurj h hh
    exact ⟨g, Subtype.ext hg⟩
  have hfull := slPair_full (K := K) hn he (Nat.zero_lt_of_lt hjf) hjf (Nat.ne_of_lt hj0) δ (!δ)
  have hfull' : GroupIso.Classical.envAlg ((slPair (K := K) (n := n) 0 δ j (!δ)).comp σ) = ⊤ := by
    rw [← hfull, GroupIso.Classical.envAlg, GroupIso.Classical.envAlg, MonoidHom.coe_comp,
      hσ.range_comp]
  refine inv_eq_bot_or_top hfull' V fun g Y hY => ?_
  have := hV g Y hY
  show slPair (K := K) (n := n) 0 δ j (!δ) (σ g) Y ∈ V
  have hσv : ((σ g : (ClForm.linear : ClForm K n).derived) : GL (Fin n) K) = ρ g := rfl
  rw [slPair_apply, twistDualHom_val, twistDualHom_val, hσv]
  convert this using 3
  · ext x y
    simp
  · ext x y
    simp [iterateFrobenius_def]

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {δ : Bool} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (adjJ I a δ t₁ t₂).p]

local notation "𝒜" => adjJ I a δ t₁ t₂

variable (hp : I.p = 2) (S : SqData (adjJ I a δ t₁ t₂) a L)

/-- The vectors of `M^{dim M}` killed by `e`: their untwisted coordinates vanish. -/
def YWA : AddSubgroup (Fin (𝒜).D → Fin (𝒜).D → ZMod I.p) where
  carrier := {y | ∀ b, psiMA S (y b) ⟨0, S.hf1⟩ = 0}
  zero_mem' b := by simp [psiMA]
  add_mem' {y y'} hy hy' b := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, psiMA_add] at hy hy' ⊢
    rw [hy b, hy' b, add_zero]
  neg_mem' {y} hy b := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hy ⊢
    have := psiMA_add S (y b) (-y b)
    rw [add_neg_cancel] at this
    have h0 : psiMA S 0 = 0 := by simp [psiMA]
    rw [h0] at this
    have := congrFun this ⟨0, S.hf1⟩
    rw [Pi.zero_apply, Pi.add_apply, hy b, zero_add] at this
    exact this.symm

/-- The target `(L^{n × n})^{f × dim M}` of the twisted coordinates, with the twisted actions. -/
noncomputable def rhoWA : Representation ℤ (𝒜).grp
    (Fin (𝒜).D → Fin S.f → Matrix (Fin S.n) (Fin S.n) L) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun Z b j => actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) (Z b j)
      map_zero' := by funext b j; simp [actP_zeroY]
      map_add' := fun Z Z' => by funext b j; simp [actP_addY] }
  map_one' := LinearMap.ext fun Z => by
    funext b j
    change actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ 1) (Z b j) = Z b j
    rw [map_one, actP_one]
  map_mul' g h := LinearMap.ext fun Z => by
    funext b j
    change actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ (g * h)) (Z b j) =
      actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g)
        (actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ h) (Z b j))
    rw [map_mul, actP_mul]

omit hcI in
theorem rhoWA_apply (g : (𝒜).grp) (Z : Fin (𝒜).D → Fin S.f → Matrix (Fin S.n) (Fin S.n) L)
    (b : Fin (𝒜).D) (j : Fin S.f) :
    rhoWA S g Z b j = actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) (Z b j) := rfl

/-- The slotA `(b, j)` of the target, an `L`-subspace. -/
noncomputable def slotA (b : Fin (𝒜).D) (j : Fin S.f) :
    Submodule L (Fin (𝒜).D → Fin S.f → Matrix (Fin S.n) (Fin S.n) L) :=
  LinearMap.range ((LinearMap.single L (fun _ => Fin S.f → Matrix (Fin S.n) (Fin S.n) L) b).comp
    (LinearMap.single L (fun _ => Matrix (Fin S.n) (Fin S.n) L) j))

omit hcI in
theorem rhoWA_single (g : (𝒜).grp) (b : Fin (𝒜).D) (j : Fin S.f)
    (Y : Matrix (Fin S.n) (Fin S.n) L) :
    rhoWA S g (Pi.single b (Pi.single j Y)) =
      Pi.single b (Pi.single j (actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) Y)) := by
  funext b' j'
  rw [rhoWA_apply]
  by_cases hb : b' = b
  · subst hb
    by_cases hj : j' = j
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj, actP_zeroY]
  · simp [Pi.single_eq_of_ne hb, actP_zeroY]

include hp in
omit hcI in
/-- **Each twisted slotA is a sum of simple `F_2`-modules.** -/
theorem sumSimple_slotA (b : Fin (𝒜).D) (j : Fin S.f) (hj : (j : ℕ) ≠ 0) :
    SumSimple (rhoWA S) (slotA S b j).toAddSubgroup := by
  have hsl : ∀ Z, Z ∈ slotA S b j ↔ ∃ Y, Pi.single b (Pi.single j Y) = Z := by
    intro Z
    rfl
  refine sumSimple_of_irred (K := L) (rhoWA S) (fun g c Z => ?_) (slotA S b j) (fun g Z hZ => ?_)
    fun U' hU' hinv => ?_
  · funext b' j'
    simp only [rhoWA_apply, Pi.smul_apply, actP_smulY]
  · obtain ⟨Y, rfl⟩ := (hsl Z).1 hZ
    exact (hsl _).2 ⟨_, (rhoWA_single S g b j Y).symm⟩
  · -- the pull-back of `U'` to `Mat(n, L)` is invariant under the twisted product
    let V : Submodule L (Matrix (Fin S.n) (Fin S.n) L) :=
      U'.comap ((LinearMap.single L (fun _ => Fin S.f → Matrix (Fin S.n) (Fin S.n) L) b).comp
        (LinearMap.single L (fun _ => Matrix (Fin S.n) (Fin S.n) L) j))
    have hV : ∀ g, ∀ Y ∈ V, actP S.ρ δ (!δ) j (MonoidAlgebra.of _ _ g) Y ∈ V := by
      intro g Y hY
      have := hinv g _ hY
      change rhoWA S g (Pi.single b (Pi.single j Y)) ∈ U' at this
      rw [rhoWA_single] at this
      exact this
    have he : Fintype.card L = 2 ^ S.f := by rw [S.hf, hp]
    rcases @adj_twisted_irred L _ _ (charP_two_of hp) S.n S.hn S.f he (𝒜).grp _ S.ρ S.hmem
        S.hsurj δ j (Nat.pos_of_ne_zero hj) j.2 V (fun g Y hY => by
          have := hV g Y hY
          rw [actP_of] at this
          simpa [rhoM, hp] using this) with h | h
    · left
      rw [eq_bot_iff]
      intro Z hZ
      obtain ⟨Y, rfl⟩ := (hsl Z).1 (hU' hZ)
      have hY : Y ∈ V := hZ
      rw [h, Submodule.mem_bot] at hY
      subst hY
      simp
    · right
      refine le_antisymm hU' fun Z hZ => ?_
      obtain ⟨Y, rfl⟩ := (hsl Z).1 hZ
      have : Y ∈ V := by rw [h]; trivial
      exact this

/-- The target subgroup: vanishing untwisted coordinates. -/
def NWA : AddSubgroup (Fin (𝒜).D → Fin S.f → Matrix (Fin S.n) (Fin S.n) L) where
  carrier := {Z | ∀ b, Z b ⟨0, S.hf1⟩ = 0}
  zero_mem' b := rfl
  add_mem' {Z Z'} hZ hZ' b := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hZ hZ' ⊢
    rw [hZ b, hZ' b, add_zero]
  neg_mem' {Z} hZ b := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hZ ⊢
    rw [hZ b, neg_zero]

omit hcI in
theorem NWA_eq_iSup : NWA S = ⨆ i : Fin (𝒜).D × {j : Fin S.f // (j : ℕ) ≠ 0},
    (slotA S i.1 i.2.1).toAddSubgroup := by
  apply le_antisymm
  · intro Z hZ
    have hZ' : Z = ∑ b, ∑ j ∈ Finset.univ.filter (fun j : Fin S.f => (j : ℕ) ≠ 0),
        Pi.single b (Pi.single j (Z b j)) := by
      funext b' j'
      simp only [Finset.sum_apply, Pi.single_apply]
      rw [Finset.sum_eq_single b' (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp only [↓reduceIte]
      by_cases hj' : (j' : ℕ) = 0
      · have : j' = ⟨0, S.hf1⟩ := Fin.ext hj'
        subst this
        rw [hZ b']
        refine (Finset.sum_eq_zero fun j hj => ?_).symm
        have hj0 : (j : ℕ) ≠ 0 := (Finset.mem_filter.1 hj).2
        have : (⟨0, S.hf1⟩ : Fin S.f) ≠ j := fun h => hj0 (by rw [← h])
        simp [this]
      · rw [Finset.sum_eq_single j' (fun j _ hj => by simp [Ne.symm hj])
          (by simp [hj'])]
        simp
    rw [hZ']
    refine sum_mem fun b _ => sum_mem fun j hj => ?_
    exact AddSubgroup.mem_iSup_of_mem ⟨b, j, (Finset.mem_filter.1 hj).2⟩ ⟨_, rfl⟩
  · refine iSup_le fun i => ?_
    rintro _ ⟨Y, rfl⟩ b
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_single]
    by_cases hb : b = i.1
    · subst hb
      have : (⟨0, S.hf1⟩ : Fin S.f) ≠ i.2.1 := fun h => i.2.2 (by rw [← h])
      simp [Pi.single_eq_of_ne this]
    · simp [Pi.single_eq_of_ne hb]

include hp in
omit hcI in
/-- **The part of `M^{dim M}` killed by `e` is semisimple.** -/
theorem sumSimple_YWA :
    SumSimple (W9Cogen.piRep (𝒜).repM (𝒜).D) (YWA S) := by
  have hN : SumSimple (rhoWA S) (NWA S) := by
    rw [NWA_eq_iSup]
    exact sumSimple_iSup fun i => sumSimple_slotA hp S i.1 i.2.1 i.2.2
  let Φ : (Fin (𝒜).D → Fin (𝒜).D → ZMod I.p) →+
      (Fin (𝒜).D → Fin S.f → Matrix (Fin S.n) (Fin S.n) L) :=
    { toFun := fun y b => psiMA S (y b)
      map_zero' := by funext b; simp [psiMA]
      map_add' := fun y y' => by funext b; simp [psiMA_add] }
  refine sumSimple_comap id Function.surjective_id Φ (N' := NWA S) (fun g y hy b => ?_)
    (fun y _ hy => ?_) ?_ (fun g y _ => ?_) hN
  · change psiMA S ((𝒜).repM g (y b)) ⟨0, S.hf1⟩ = 0
    rw [psiMA_repM, hy b, actP_zeroY]
  · funext b
    have h1 : psiMA S (y b) = 0 := congrFun hy b
    exact psiMA_injective S (h1.trans (psiMA_zero S).symm)
  · ext Z
    constructor
    · rintro ⟨y, hy, rfl⟩ b
      exact hy b
    · intro hZ
      refine ⟨fun b => (psiMAE S).symm (Z b), fun b => ?_, ?_⟩
      · rw [← psiMAE_apply, AddEquiv.apply_symm_apply, hZ b]
      · funext b
        change psiMA S ((psiMAE S).symm (Z b)) = Z b
        rw [← psiMAE_apply, AddEquiv.apply_symm_apply]
  · funext b j
    change psiMA S ((𝒜).repM g (y b)) j = _
    rw [psiMA_repM]
    rfl

omit hcI in
theorem mem_YWA {y : Fin (𝒜).D → Fin (𝒜).D → ZMod I.p} :
    y ∈ YWA S ↔ ∀ b, psiMA S (y b) ⟨0, S.hf1⟩ = 0 := Iff.rfl

omit hcI in
theorem isInv_YWA : IsInv (W9Cogen.piRep (𝒜).repM (𝒜).D) (YWA S) := by
  intro g y hy b
  change psiMA S ((𝒜).repM g (y b)) ⟨0, S.hf1⟩ = 0
  rw [psiMA_repM, hy b, actP_zeroY]

omit hcI in
theorem eS_comm (g : (𝒜).grp) : eS hp S * envOf 𝒜 g = envOf 𝒜 g * eS hp S := by
  rw [eS, elemA_of, elemA_mul, elemA_mul]
  refine elemA_eq S fun j Y => ?_
  rw [actP_mul, actP_mul, xS_spec, xS_spec]
  split_ifs
  · rfl
  · rw [actP_zeroY]

theorem liftB_smulA (c : envAlg 𝒜) (b : Fin (𝒜).D) (y : Fin (𝒜).D → ZMod I.p) :
    c • W10Cogen.liftB 𝒜 b y = W10Cogen.liftB 𝒜 b ((c : Module.End (ZMod I.p) _) y) :=
  DualReg.ext fun c' => by
    rw [DualReg.smul_apply, W10Cogen.liftB_apply, W10Cogen.liftB_apply]
    rfl

theorem lam_smulA (c : envAlg 𝒜) (y : Fin (𝒜).D → Fin (𝒜).D → ZMod I.p) :
    W11Cogen.lam 𝒜 (fun b => (c : Module.End (ZMod I.p) _) (y b)) = c • W11Cogen.lam 𝒜 y := by
  rw [W11Cogen.lam_apply, W11Cogen.lam_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => (liftB_smulA c b (y b)).symm

omit hcI in
theorem oneSubES_val : ((1 - eS hp S : envAlg 𝒜) : Module.End (ZMod I.p) _) =
    Matrix.toLin' (actM 𝒜 (W10Cogen.shRep 𝒜 (𝒜).shape) (1 - xS hp S)) := by
  rw [eS, elemA_one, elemA_sub]
  rfl

omit hcI in
theorem oneSubES_mem (v : Fin (𝒜).D → ZMod I.p) :
    psiMA S (((1 - eS hp S : envAlg 𝒜) : Module.End (ZMod I.p) _) v) ⟨0, S.hf1⟩ = 0 := by
  rw [oneSubES_val, psiMA_act, actP_sub, actP_one, xS_spec]
  simp

include hp in
omit hcI in
/-- **The twisted part of `D(A_ρ)`**: equivariant maps `D(A_ρ) → M` whose common kernel is killed
by `1 - e` (a section of `(1 - e) M^{dim M} → (1 - e) D(A_ρ)`, which is semisimple). -/
theorem exists_twistedMapsA :
    ∃ πW : Fin (𝒜).D → (DualA 𝒜 →+ (Fin (𝒜).D → ZMod I.p)),
      (∀ b g w, πW b (σA 𝒜 g w) = (𝒜).repM g (πW b w)) ∧
      (∀ w, (∀ b, πW b w = 0) → (1 - eS hp S) • w = 0) ∧
      ∀ b w, psiMA S (πW b w) ⟨0, S.hf1⟩ = 0 := by
  classical
  have hss := ss_of_sumSimple (sumSimple_YWA hp S)
  let lam := W11Cogen.lam 𝒜
  -- every `(1 - e) w` is `lam` of a vector killed by `e`
  have hex : ∀ w : DualA 𝒜, ∃ y ∈ YWA S, lam y = (1 - eS hp S) • w := by
    intro w
    obtain ⟨y₀, hy₀⟩ := W10Cogen.dualA_eq_sum_liftB 𝒜 w
    have hmem : (fun b => ((1 - eS hp S : envAlg 𝒜) : Module.End (ZMod I.p) _) (y₀ b)) ∈ YWA S :=
      (mem_YWA S).2 fun b => oneSubES_mem hp S (y₀ b)
    refine ⟨_, hmem, ?_⟩
    have h1 := lam_smulA (1 - eS hp S) y₀
    rw [← W11Cogen.lam_apply] at hy₀
    rw [hy₀]
    exact h1
  -- a complement of the kernel inside the semisimple part
  let X : AddSubgroup (Fin (𝒜).D → Fin (𝒜).D → ZMod I.p) := lam.ker ⊓ YWA S
  have hX : IsInv (W9Cogen.piRep (𝒜).repM (𝒜).D) X := fun g y hy =>
    ⟨by
      change lam _ = 0
      rw [W11Cogen.lam_equivariant, (lam.mem_ker.1 hy.1), map_zero],
     isInv_YWA S g y hy.2⟩
  obtain ⟨C, hCi, hCY, hCX, hsup⟩ := hss X inf_le_right hX
  have hexC : ∀ w : DualA 𝒜, ∃ c ∈ C, lam c = (1 - eS hp S) • w := by
    intro w
    obtain ⟨y, hy, hly⟩ := hex w
    have hy' : y ∈ C ⊔ X := hsup ▸ hy
    obtain ⟨c, hc, x, hx, rfl⟩ := AddSubgroup.mem_sup.1 hy'
    refine ⟨c, hc, ?_⟩
    rw [← hly, map_add, lam.mem_ker.1 hx.1, add_zero]
  have huniq : ∀ c ∈ C, ∀ c' ∈ C, lam c = lam c' → c = c' := by
    intro c hc c' hc' h
    have : c - c' ∈ C ⊓ X := ⟨C.sub_mem hc hc', by
      change lam (c - c') = 0
      rw [map_sub, h, sub_self], (YWA S).sub_mem (hCY hc) (hCY hc')⟩
    rw [hCX, AddSubgroup.mem_bot, sub_eq_zero] at this
    exact this
  choose sf hsfC hsf using hexC
  let s : DualA 𝒜 →+ (Fin (𝒜).D → Fin (𝒜).D → ZMod I.p) :=
    { toFun := sf
      map_zero' := huniq _ (hsfC 0) 0 C.zero_mem (by rw [hsf, smul_zero, map_zero])
      map_add' := fun w w' => huniq _ (hsfC _) _ (C.add_mem (hsfC w) (hsfC w'))
        (by rw [hsf, map_add, hsf, hsf, smul_add]) }
  have hs_eq : ∀ g w, s (σA 𝒜 g w) = W9Cogen.piRep (𝒜).repM (𝒜).D g (s w) := by
    intro g w
    refine huniq _ (hsfC _) _ (hCi g _ (hsfC w)) ?_
    change lam (sf _) = lam (W9Cogen.piRep (𝒜).repM (𝒜).D g (sf w))
    rw [hsf, W11Cogen.lam_equivariant, hsf, σA_apply, σA_apply, smul_smul, smul_smul]
    congr 1
    apply Subtype.ext
    have h' := congrArg Subtype.val (eS_comm hp S g)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one] at h' ⊢
    rw [sub_mul, mul_sub, one_mul, mul_one, h']
  refine ⟨fun b => (Pi.evalAddMonoidHom _ b).comp s, fun b g w => ?_, fun w hw => ?_,
    fun b w => hCY (hsfC w) b⟩
  · change s (σA 𝒜 g w) b = _
    rw [hs_eq]
    rfl
  · have h0 : s w = 0 := funext fun b => hw b
    have := hsf w
    change lam (s w) = _ at this
    rw [h0, map_zero] at this
    exact this.symm

end GroupIso.W20CogenSL
