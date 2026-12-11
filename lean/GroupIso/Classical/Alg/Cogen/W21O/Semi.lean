import GroupIso.Classical.Alg.Cogen.W21O.Elem
import GroupIso.Classical.Alg.Cogen.W11.SemiEnv

/-!
# One orthogonal square component: the twisted part of `D(A_ρ)`

A helper for `W19CogenTy.envCoverK_fqOut_omega` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W21CogenO`; the orthogonal counterpart of `W20CogenSL.exists_twistedMaps`. The twisted
products `T_j = L^n ⊗ (L^n)^{[j]}`, `0 < j < f`, of the component `V ⊗ V` of an orthogonal factor
are absolutely irreducible (`omTwisted_irred`), so over `F_2` they are sums of simple modules
("scalar restriction preserves semisimplicity since the field extension is separable", `family:binary-images`; `W4OddR.sumSimple_of_irred`). Hence the part of `M^{dim M}` killed by the idempotent
`e` of `T` is semisimple (`sumSimple_YW`), and the part `(1 - e) D(A_ρ)` of the dual has an
equivariant section: its coordinates are equivariant maps `D(A_ρ) → M` whose common kernel is
killed by `1 - e` (`exists_twistedMaps`).

All proved; the cited input is `Cited.steinberg_twistProduct_absIrred` (through
`omTwisted_irred`).
-/

namespace GroupIso.W21CogenO

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.Classical.W4OddR GroupIso.W20CogenSL

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a false t₁ t₂).p]

local notation "𝒥" => sqJ I a false t₁ t₂

variable (hp : I.p = 2) (S : OmData (sqJ I a false t₁ t₂) a L)

/-- The twisted-product coordinates of a vector of `M`. -/
noncomputable def psiM (v : Fin (𝒥).D → ZMod I.p) : Fin S.f → Matrix (Fin S.n) (Fin S.n) L :=
  psiE S.hf (S.hU false) ((flatJ I a false t₁ t₂).symm v)

omit hcI in
theorem psiM_add (v w : Fin (𝒥).D → ZMod I.p) : psiM S (v + w) = psiM S v + psiM S w := by
  simp [psiM, map_add]

omit hcI in
theorem psiM_act (x : kD 𝒥) (v : Fin (𝒥).D → ZMod I.p) (j : Fin S.f) :
    psiM S (Matrix.toLin' (actM 𝒥 (W10Cogen.shRep 𝒥 (𝒥).shape) x) v) j =
      actT S.ρ false j x (psiM S v j) := by
  obtain ⟨X, rfl⟩ := (flatJ I a false t₁ t₂).surjective v
  rw [psiM, psiM, toLin'_flat, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, psiE_apply,
    psiE_apply, psi_aN S.ρ _ (S.hint false)]

omit hcI in
theorem psiM_repM (g : (𝒥).grp) (v : Fin (𝒥).D → ZMod I.p) (j : Fin S.f) :
    psiM S ((𝒥).repM g v) j = actT S.ρ false j (MonoidAlgebra.of _ _ g) (psiM S v j) := by
  rw [← psiM_act, actM_of]
  rfl

omit hcI in
theorem psiM_injective : Function.Injective (psiM S) := by
  intro v w h
  exact (flatJ I a false t₁ t₂).symm.injective ((psiE S.hf (S.hU false)).injective h)

/-- The vectors of `M^{dim M}` killed by `e`: their untwisted coordinates vanish. -/
def YW : AddSubgroup (Fin (𝒥).D → Fin (𝒥).D → ZMod I.p) where
  carrier := {y | ∀ b, psiM S (y b) ⟨0, S.hf1⟩ = 0}
  zero_mem' b := by simp [psiM]
  add_mem' {y y'} hy hy' b := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, psiM_add] at hy hy' ⊢
    rw [hy b, hy' b, add_zero]
  neg_mem' {y} hy b := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hy ⊢
    have := psiM_add S (y b) (-y b)
    rw [add_neg_cancel] at this
    have h0 : psiM S 0 = 0 := by simp [psiM]
    rw [h0] at this
    have := congrFun this ⟨0, S.hf1⟩
    rw [Pi.zero_apply, Pi.add_apply, hy b, zero_add] at this
    exact this.symm

/-- The target `(L^{n × n})^{f × dim M}` of the twisted coordinates, with the twisted actions. -/
noncomputable def rhoW : Representation ℤ (𝒥).grp
    (Fin (𝒥).D → Fin S.f → Matrix (Fin S.n) (Fin S.n) L) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun Z b j => actT S.ρ false j (MonoidAlgebra.of _ _ g) (Z b j)
      map_zero' := by funext b j; simp [actT_zeroY]
      map_add' := fun Z Z' => by funext b j; simp [actT_addY] }
  map_one' := LinearMap.ext fun Z => by
    funext b j
    change actT S.ρ false j (MonoidAlgebra.of _ _ 1) (Z b j) = Z b j
    rw [map_one, actT_one]
  map_mul' g h := LinearMap.ext fun Z => by
    funext b j
    change actT S.ρ false j (MonoidAlgebra.of _ _ (g * h)) (Z b j) =
      actT S.ρ false j (MonoidAlgebra.of _ _ g) (actT S.ρ false j (MonoidAlgebra.of _ _ h) (Z b j))
    rw [map_mul, actT_mul]

omit hcI in
theorem rhoW_apply (g : (𝒥).grp) (Z : Fin (𝒥).D → Fin S.f → Matrix (Fin S.n) (Fin S.n) L)
    (b : Fin (𝒥).D) (j : Fin S.f) :
    rhoW S g Z b j = actT S.ρ false j (MonoidAlgebra.of _ _ g) (Z b j) := rfl

/-- The slot `(b, j)` of the target, an `L`-subspace. -/
noncomputable def slot (b : Fin (𝒥).D) (j : Fin S.f) :
    Submodule L (Fin (𝒥).D → Fin S.f → Matrix (Fin S.n) (Fin S.n) L) :=
  LinearMap.range ((LinearMap.single L (fun _ => Fin S.f → Matrix (Fin S.n) (Fin S.n) L) b).comp
    (LinearMap.single L (fun _ => Matrix (Fin S.n) (Fin S.n) L) j))

omit hcI in
theorem rhoW_single (g : (𝒥).grp) (b : Fin (𝒥).D) (j : Fin S.f)
    (Y : Matrix (Fin S.n) (Fin S.n) L) :
    rhoW S g (Pi.single b (Pi.single j Y)) =
      Pi.single b (Pi.single j (actT S.ρ false j (MonoidAlgebra.of _ _ g) Y)) := by
  funext b' j'
  rw [rhoW_apply]
  by_cases hb : b' = b
  · subst hb
    by_cases hj : j' = j
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj, actT_zeroY]
  · simp [Pi.single_eq_of_ne hb, actT_zeroY]

include hp in
omit hcI in
/-- **Each twisted slot is a sum of simple `F_2`-modules.** -/
theorem sumSimple_slot (b : Fin (𝒥).D) (j : Fin S.f) (hj : (j : ℕ) ≠ 0) :
    SumSimple (rhoW S) (slot S b j).toAddSubgroup := by
  have hsl : ∀ Z, Z ∈ slot S b j ↔ ∃ Y, Pi.single b (Pi.single j Y) = Z := by
    intro Z
    rfl
  refine sumSimple_of_irred (K := L) (rhoW S) (fun g c Z => ?_) (slot S b j) (fun g Z hZ => ?_)
    fun U' hU' hinv => ?_
  · funext b' j'
    simp only [rhoW_apply, Pi.smul_apply, actT_smulY]
  · obtain ⟨Y, rfl⟩ := (hsl Z).1 hZ
    exact (hsl _).2 ⟨_, (rhoW_single S g b j Y).symm⟩
  · -- the pull-back of `U'` to `Mat(n, L)` is invariant under the twisted product
    let V : Submodule L (Matrix (Fin S.n) (Fin S.n) L) :=
      U'.comap ((LinearMap.single L (fun _ => Fin S.f → Matrix (Fin S.n) (Fin S.n) L) b).comp
        (LinearMap.single L (fun _ => Matrix (Fin S.n) (Fin S.n) L) j))
    have hV : ∀ g, ∀ Y ∈ V, actT S.ρ false j (MonoidAlgebra.of _ _ g) Y ∈ V := by
      intro g Y hY
      have := hinv g _ hY
      change rhoW S g (Pi.single b (Pi.single j Y)) ∈ U' at this
      rw [rhoW_single] at this
      exact this
    have he : Fintype.card L = 2 ^ S.f := by rw [S.hf, hp]
    rcases omTwisted_irred (hK2 := charP_two_of hp) S.hV S.hS he S.ρ S.hmem S.hsurj
        (Nat.pos_of_ne_zero hj) j.2 V (fun g Y hY => by
          have := hV g Y hY
          rw [actT_of] at this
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
def NW : AddSubgroup (Fin (𝒥).D → Fin S.f → Matrix (Fin S.n) (Fin S.n) L) where
  carrier := {Z | ∀ b, Z b ⟨0, S.hf1⟩ = 0}
  zero_mem' b := rfl
  add_mem' {Z Z'} hZ hZ' b := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hZ hZ' ⊢
    rw [hZ b, hZ' b, add_zero]
  neg_mem' {Z} hZ b := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hZ ⊢
    rw [hZ b, neg_zero]

omit hcI in
theorem NW_eq_iSup : NW S = ⨆ i : Fin (𝒥).D × {j : Fin S.f // (j : ℕ) ≠ 0},
    (slot S i.1 i.2.1).toAddSubgroup := by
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
theorem sumSimple_YW :
    SumSimple (W9Cogen.piRep (𝒥).repM (𝒥).D) (YW S) := by
  have hN : SumSimple (rhoW S) (NW S) := by
    rw [NW_eq_iSup]
    exact sumSimple_iSup fun i => sumSimple_slot hp S i.1 i.2.1 i.2.2
  let Φ : (Fin (𝒥).D → Fin (𝒥).D → ZMod I.p) →+
      (Fin (𝒥).D → Fin S.f → Matrix (Fin S.n) (Fin S.n) L) :=
    { toFun := fun y b => psiM S (y b)
      map_zero' := by funext b; simp [psiM]
      map_add' := fun y y' => by funext b; simp [psiM_add] }
  refine sumSimple_comap id Function.surjective_id Φ (N' := NW S) (fun g y hy b => ?_)
    (fun y _ hy => ?_) ?_ (fun g y _ => ?_) hN
  · change psiM S ((𝒥).repM g (y b)) ⟨0, S.hf1⟩ = 0
    rw [psiM_repM, hy b, actT_zeroY]
  · funext b
    have h1 : psiM S (y b) = 0 := congrFun hy b
    have h0 : psiM S 0 = 0 := by simp [psiM]
    exact psiM_injective S (h1.trans h0.symm)
  · ext Z
    constructor
    · rintro ⟨y, hy, rfl⟩ b
      exact hy b
    · intro hZ
      refine ⟨fun b => flatJ I a false t₁ t₂ ((psiE S.hf (S.hU false)).symm (Z b)), fun b => ?_, ?_⟩
      · simp [psiM, hZ b]
      · funext b
        simp [Φ, psiM]
  · funext b j
    change psiM S ((𝒥).repM g (y b)) j = _
    rw [psiM_repM]
    rfl

omit hcI in
theorem mem_YW {y : Fin (𝒥).D → Fin (𝒥).D → ZMod I.p} :
    y ∈ YW S ↔ ∀ b, psiM S (y b) ⟨0, S.hf1⟩ = 0 := Iff.rfl

omit hcI in
theorem isInv_YW : IsInv (W9Cogen.piRep (𝒥).repM (𝒥).D) (YW S) := by
  intro g y hy b
  change psiM S ((𝒥).repM g (y b)) ⟨0, S.hf1⟩ = 0
  rw [psiM_repM, hy b, actT_zeroY]

theorem liftB_smul' (c : envAlg 𝒥) (b : Fin (𝒥).D) (y : Fin (𝒥).D → ZMod I.p) :
    c • W10Cogen.liftB 𝒥 b y = W10Cogen.liftB 𝒥 b ((c : Module.End (ZMod I.p) _) y) :=
  DualReg.ext fun c' => by
    rw [DualReg.smul_apply, W10Cogen.liftB_apply, W10Cogen.liftB_apply]
    rfl

theorem lam_smul' (c : envAlg 𝒥) (y : Fin (𝒥).D → Fin (𝒥).D → ZMod I.p) :
    W11Cogen.lam 𝒥 (fun b => (c : Module.End (ZMod I.p) _) (y b)) = c • W11Cogen.lam 𝒥 y := by
  rw [W11Cogen.lam_apply, W11Cogen.lam_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => (liftB_smul' c b (y b)).symm

omit hcI in
theorem oneSubET_val : ((1 - eT hp S : envAlg 𝒥) : Module.End (ZMod I.p) _) =
    Matrix.toLin' (actM 𝒥 (W10Cogen.shRep 𝒥 (𝒥).shape) (1 - eTx hp S)) := by
  rw [eT, ← elemOf_one, ← elemOf_sub]
  rfl

omit hcI in
theorem oneSubET_mem (v : Fin (𝒥).D → ZMod I.p) :
    psiM S (((1 - eT hp S : envAlg 𝒥) : Module.End (ZMod I.p) _) v) ⟨0, S.hf1⟩ = 0 := by
  rw [oneSubET_val, psiM_act, actT_sub, actT_one, eTx_spec]
  simp

include hp in
omit hcI in
/-- **The twisted part of `D(A_ρ)`**: equivariant maps `D(A_ρ) → M` whose common kernel is killed
by `1 - e` (a section of `(1 - e) M^{dim M} → (1 - e) D(A_ρ)`, which is semisimple). -/
theorem exists_twistedMaps :
    ∃ πW : Fin (𝒥).D → (DualA 𝒥 →+ (Fin (𝒥).D → ZMod I.p)),
      (∀ b g w, πW b (σA 𝒥 g w) = (𝒥).repM g (πW b w)) ∧
      (∀ w, (∀ b, πW b w = 0) → (1 - eT hp S) • w = 0) ∧
      (∀ b w, psiM S (πW b w) ⟨0, S.hf1⟩ = 0) ∧
      ∀ w, (1 - eT hp S) • w = 0 → ∀ b, πW b w = 0 := by
  classical
  have hss := ss_of_sumSimple (sumSimple_YW hp S)
  let lam := W11Cogen.lam 𝒥
  -- every `(1 - e) w` is `lam` of a vector killed by `e`
  have hex : ∀ w : DualA 𝒥, ∃ y ∈ YW S, lam y = (1 - eT hp S) • w := by
    intro w
    obtain ⟨y₀, hy₀⟩ := W10Cogen.dualA_eq_sum_liftB 𝒥 w
    have hmem : (fun b => ((1 - eT hp S : envAlg 𝒥) : Module.End (ZMod I.p) _) (y₀ b)) ∈ YW S :=
      (mem_YW S).2 fun b => oneSubET_mem hp S (y₀ b)
    refine ⟨_, hmem, ?_⟩
    have h1 := lam_smul' (1 - eT hp S) y₀
    rw [← W11Cogen.lam_apply] at hy₀
    rw [hy₀]
    exact h1
  -- a complement of the kernel inside the semisimple part
  let X : AddSubgroup (Fin (𝒥).D → Fin (𝒥).D → ZMod I.p) := lam.ker ⊓ YW S
  have hX : IsInv (W9Cogen.piRep (𝒥).repM (𝒥).D) X := fun g y hy =>
    ⟨by
      change lam _ = 0
      rw [W11Cogen.lam_equivariant, (lam.mem_ker.1 hy.1), map_zero],
     isInv_YW S g y hy.2⟩
  obtain ⟨C, hCi, hCY, hCX, hsup⟩ := hss X inf_le_right hX
  have hexC : ∀ w : DualA 𝒥, ∃ c ∈ C, lam c = (1 - eT hp S) • w := by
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
      rw [map_sub, h, sub_self], (YW S).sub_mem (hCY hc) (hCY hc')⟩
    rw [hCX, AddSubgroup.mem_bot, sub_eq_zero] at this
    exact this
  choose sf hsfC hsf using hexC
  let s : DualA 𝒥 →+ (Fin (𝒥).D → Fin (𝒥).D → ZMod I.p) :=
    { toFun := sf
      map_zero' := huniq _ (hsfC 0) 0 C.zero_mem (by rw [hsf, smul_zero, map_zero])
      map_add' := fun w w' => huniq _ (hsfC _) _ (C.add_mem (hsfC w) (hsfC w'))
        (by rw [hsf, map_add, hsf, hsf, smul_add]) }
  have hs_eq : ∀ g w, s (σA 𝒥 g w) = W9Cogen.piRep (𝒥).repM (𝒥).D g (s w) := by
    intro g w
    refine huniq _ (hsfC _) _ (hCi g _ (hsfC w)) ?_
    change lam (sf _) = lam (W9Cogen.piRep (𝒥).repM (𝒥).D g (sf w))
    rw [hsf, W11Cogen.lam_equivariant, hsf, σA_apply, σA_apply, smul_smul, smul_smul]
    congr 1
    apply Subtype.ext
    have h' := congrArg Subtype.val (eT_comm hp S g)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one] at h' ⊢
    rw [sub_mul, mul_sub, one_mul, mul_one, h']
  refine ⟨fun b => (Pi.evalAddMonoidHom _ b).comp s, fun b g w => ?_, fun w hw => ?_,
    fun b w => ?_, fun w hw b => ?_⟩
  · change s (σA 𝒥 g w) b = _
    rw [hs_eq]
    rfl
  · have h0 : s w = 0 := funext fun b => hw b
    have := hsf w
    change lam (s w) = _ at this
    rw [h0, map_zero] at this
    exact this.symm
  · exact (mem_YW S).1 (hCY (hsfC w)) b
  · have h0 : sf w = 0 := huniq _ (hsfC w) 0 C.zero_mem (by rw [hsf, hw, map_zero])
    change sf w b = 0
    rw [h0]
    rfl

end GroupIso.W21CogenO
