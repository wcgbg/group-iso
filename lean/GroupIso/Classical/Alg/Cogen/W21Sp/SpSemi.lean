import GroupIso.Classical.Alg.Cogen.W21Sp.SpElem
import GroupIso.Classical.Alg.Cogen.W20.SqSemi

/-!
# The square of a symplectic factor: the twisted part of `D(A_ρ)`

A helper for `W21CogenSp.envCover0_spSquare` (`family:binary-images`, `family:representation-reduction`), namespace
`GroupIso.W21CogenSp`; the symplectic analogue of `W20CogenSL.exists_twistedMaps`. The twisted
products `T_j = L^{2m} ⊗ (L^{2m})^{[j]}`, `0 < j < f`, of the square component of a symplectic
factor are absolutely irreducible (`sp_twisted_irred`), so over `F_2` they are sums of simple
modules ("scalar restriction preserves semisimplicity since the field extension is separable",
`family:binary-images`; `W4OddR.sumSimple_of_irred`). Hence the part of `M^{dim M}` killed by the
idempotent `e` of `T` is semisimple (`sumSimple_YWS`), and the part `(1 - e) D(A_ρ)` of the dual, a
quotient of it (`W10Cogen.dualA_eq_sum_liftB`), has an equivariant section (`exists_twistedMapsS`):
its coordinates are equivariant maps `D(A_ρ) → M` into the twisted part whose common kernel is
killed by `1 - e`. The twisted part has no nonzero fixed vector (`twisted_fixed_zero`).

All proved; the cited input is `Cited.steinberg_twistProduct_absIrred` (through
`sp_twisted_irred`).
-/

namespace GroupIso.W21CogenSp

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.Classical.W4OddR

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {L : Type} [Field L] [Fintype L]
  [CharP L I.p]

local notation "𝒥" => sqJ I a false 0 0

variable (hp : I.p = 2) (S : SpSq I a L)

/-- The twisted-product coordinates of a vector of `M`. -/
noncomputable def psiMS (v : Fin (𝒥).D → ZMod I.p) : Fin S.f → Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L :=
  psiE S.hf S.hU ((flatJ I a false 0 0).symm v)

theorem psiMS_add (v w : Fin (𝒥).D → ZMod I.p) : psiMS S (v + w) = psiMS S v + psiMS S w := by
  simp [psiMS, map_add]

theorem psiMS_act (x : kD 𝒥) (v : Fin (𝒥).D → ZMod I.p) (j : Fin S.f) :
    psiMS S (Matrix.toLin' (actM 𝒥 (W10Cogen.shRep 𝒥 (𝒥).shape) x) v) j =
      actT S.ρ false j x (psiMS S v j) := by
  obtain ⟨X, rfl⟩ := (flatJ I a false 0 0).surjective v
  rw [psiMS, psiMS, toLin'_flat, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, psiE_apply,
    psiE_apply, psi_aN S.ρ _ S.hint]

theorem psiMS_repM (g : (𝒥).grp) (v : Fin (𝒥).D → ZMod I.p) (j : Fin S.f) :
    psiMS S ((𝒥).repM g v) j = actT S.ρ false j (MonoidAlgebra.of _ _ g) (psiMS S v j) := by
  rw [← psiMS_act, actM_of]
  rfl

theorem psiMS_injective : Function.Injective (psiMS S) := by
  intro v w h
  exact (flatJ I a false 0 0).symm.injective ((psiE S.hf S.hU).injective h)

/-- The vectors of `M^{dim M}` killed by `e`: their untwisted coordinates vanish. -/
def YWS : AddSubgroup (Fin (𝒥).D → Fin (𝒥).D → ZMod I.p) where
  carrier := {y | ∀ b, psiMS S (y b) ⟨0, S.hf1⟩ = 0}
  zero_mem' b := by simp [psiMS]
  add_mem' {y y'} hy hy' b := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, psiMS_add] at hy hy' ⊢
    rw [hy b, hy' b, add_zero]
  neg_mem' {y} hy b := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hy ⊢
    have := psiMS_add S (y b) (-y b)
    rw [add_neg_cancel] at this
    have h0 : psiMS S 0 = 0 := by simp [psiMS]
    rw [h0] at this
    have := congrFun this ⟨0, S.hf1⟩
    rw [Pi.zero_apply, Pi.add_apply, hy b, zero_add] at this
    exact this.symm

/-- The target `(L^{n × n})^{f × dim M}` of the twisted coordinates, with the twisted actions. -/
noncomputable def rhoWS : Representation ℤ (𝒥).grp
    (Fin (𝒥).D → Fin S.f → Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) where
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

theorem rhoWS_apply (g : (𝒥).grp) (Z : Fin (𝒥).D → Fin S.f → Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L)
    (b : Fin (𝒥).D) (j : Fin S.f) :
    rhoWS S g Z b j = actT S.ρ false j (MonoidAlgebra.of _ _ g) (Z b j) := rfl

/-- The slotS `(b, j)` of the target, an `L`-subspace. -/
noncomputable def slotS (b : Fin (𝒥).D) (j : Fin S.f) :
    Submodule L (Fin (𝒥).D → Fin S.f → Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :=
  LinearMap.range ((LinearMap.single L (fun _ => Fin S.f → Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) b).comp
    (LinearMap.single L (fun _ => Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) j))

theorem rhoWS_single (g : (𝒥).grp) (b : Fin (𝒥).D) (j : Fin S.f)
    (Y : Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :
    rhoWS S g (Pi.single b (Pi.single j Y)) =
      Pi.single b (Pi.single j (actT S.ρ false j (MonoidAlgebra.of _ _ g) Y)) := by
  funext b' j'
  rw [rhoWS_apply]
  by_cases hb : b' = b
  · subst hb
    by_cases hj : j' = j
    · subst hj; simp
    · simp [Pi.single_eq_of_ne hj, actT_zeroY]
  · simp [Pi.single_eq_of_ne hb, actT_zeroY]

include hp in
/-- **Each twisted slotS is a sum of simple `F_2`-modules.** -/
theorem sumSimple_slotS (b : Fin (𝒥).D) (j : Fin S.f) (hj : (j : ℕ) ≠ 0) :
    SumSimple (rhoWS S) (slotS S b j).toAddSubgroup := by
  have hsl : ∀ Z, Z ∈ slotS S b j ↔ ∃ Y, Pi.single b (Pi.single j Y) = Z := by
    intro Z
    rfl
  refine sumSimple_of_irred (K := L) (rhoWS S) (fun g c Z => ?_) (slotS S b j) (fun g Z hZ => ?_)
    fun U' hU' hinv => ?_
  · funext b' j'
    simp only [rhoWS_apply, Pi.smul_apply, actT_smulY]
  · obtain ⟨Y, rfl⟩ := (hsl Z).1 hZ
    exact (hsl _).2 ⟨_, (rhoWS_single S g b j Y).symm⟩
  · -- the pull-back of `U'` to `Mat(n, L)` is invariant under the twisted product
    let V : Submodule L (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :=
      U'.comap ((LinearMap.single L (fun _ => Fin S.f → Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) b).comp
        (LinearMap.single L (fun _ => Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) j))
    have hV : ∀ g, ∀ Y ∈ V, actT S.ρ false j (MonoidAlgebra.of _ _ g) Y ∈ V := by
      intro g Y hY
      have := hinv g _ hY
      change rhoWS S g (Pi.single b (Pi.single j Y)) ∈ U' at this
      rw [rhoWS_single] at this
      exact this
    have he : Fintype.card L = 2 ^ S.f := by rw [S.hf, hp]
    rcases @sp_twisted_irred L _ _ (charP_two_of hp) S.m S.B S.hB S.hS S.f he (𝒥).grp _ S.ρ
        S.hmem S.hsurj j (Nat.pos_of_ne_zero hj) j.2 V (fun g Y hY => by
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
def NWS : AddSubgroup (Fin (𝒥).D → Fin S.f → Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) where
  carrier := {Z | ∀ b, Z b ⟨0, S.hf1⟩ = 0}
  zero_mem' b := rfl
  add_mem' {Z Z'} hZ hZ' b := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hZ hZ' ⊢
    rw [hZ b, hZ' b, add_zero]
  neg_mem' {Z} hZ b := by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply] at hZ ⊢
    rw [hZ b, neg_zero]

theorem NWS_eq_iSup : NWS S = ⨆ i : Fin (𝒥).D × {j : Fin S.f // (j : ℕ) ≠ 0},
    (slotS S i.1 i.2.1).toAddSubgroup := by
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
/-- **The part of `M^{dim M}` killed by `e` is semisimple.** -/
theorem sumSimple_YWS :
    SumSimple (W9Cogen.piRep (𝒥).repM (𝒥).D) (YWS S) := by
  have hN : SumSimple (rhoWS S) (NWS S) := by
    rw [NWS_eq_iSup]
    exact sumSimple_iSup fun i => sumSimple_slotS hp S i.1 i.2.1 i.2.2
  let Φ : (Fin (𝒥).D → Fin (𝒥).D → ZMod I.p) →+
      (Fin (𝒥).D → Fin S.f → Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L) :=
    { toFun := fun y b => psiMS S (y b)
      map_zero' := by funext b; simp [psiMS]
      map_add' := fun y y' => by funext b; simp [psiMS_add] }
  refine sumSimple_comap id Function.surjective_id Φ (N' := NWS S) (fun g y hy b => ?_)
    (fun y _ hy => ?_) ?_ (fun g y _ => ?_) hN
  · change psiMS S ((𝒥).repM g (y b)) ⟨0, S.hf1⟩ = 0
    rw [psiMS_repM, hy b, actT_zeroY]
  · funext b
    have h1 : psiMS S (y b) = 0 := congrFun hy b
    have h0 : psiMS S 0 = 0 := by simp [psiMS]
    exact psiMS_injective S (h1.trans h0.symm)
  · ext Z
    constructor
    · rintro ⟨y, hy, rfl⟩ b
      exact hy b
    · intro hZ
      refine ⟨fun b => flatJ I a false 0 0 ((psiE S.hf S.hU).symm (Z b)), fun b => ?_, ?_⟩
      · simp [psiMS, hZ b]
      · funext b
        simp [Φ, psiMS]
  · funext b j
    change psiMS S ((𝒥).repM g (y b)) j = _
    rw [psiMS_repM]
    rfl

theorem mem_YWS {y : Fin (𝒥).D → Fin (𝒥).D → ZMod I.p} :
    y ∈ YWS S ↔ ∀ b, psiMS S (y b) ⟨0, S.hf1⟩ = 0 := Iff.rfl

theorem isInv_YWS : IsInv (W9Cogen.piRep (𝒥).repM (𝒥).D) (YWS S) := by
  intro g y hy b
  change psiMS S ((𝒥).repM g (y b)) ⟨0, S.hf1⟩ = 0
  rw [psiMS_repM, hy b, actT_zeroY]

theorem eS_comm (g : (𝒥).grp) : eS hp S * envOf 𝒥 g = envOf 𝒥 g * eS hp S := by
  rw [eS, ← elemOf_of, ← elemOf_mul, ← elemOf_mul]
  refine elemOf_eqS S fun j Y => ?_
  rw [actT_mul, actT_mul, xS_spec, xS_spec]
  split_ifs
  · rfl
  · exact (actT_zeroY S.ρ j _).symm

theorem oneSubES_val : ((1 - eS hp S : envAlg 𝒥) : Module.End (ZMod I.p) _) =
    Matrix.toLin' (actM 𝒥 (W10Cogen.shRep 𝒥 (𝒥).shape) (1 - xS hp S)) := by
  rw [eS, ← elemOf_one, ← elemOf_sub]
  rfl

theorem oneSubES_mem (v : Fin (𝒥).D → ZMod I.p) :
    psiMS S (((1 - eS hp S : envAlg 𝒥) : Module.End (ZMod I.p) _) v) ⟨0, S.hf1⟩ = 0 := by
  rw [oneSubES_val, psiMS_act, actT_sub, actT_one, xS_spec]
  simp

include hp in
/-- **The twisted part of `D(A_ρ)`**: equivariant maps `D(A_ρ) → M` whose common kernel is killed
by `1 - e` (a section of `(1 - e) M^{dim M} → (1 - e) D(A_ρ)`, which is semisimple). -/
theorem exists_twistedMapsS :
    ∃ πW : Fin (𝒥).D → (DualA 𝒥 →+ (Fin (𝒥).D → ZMod I.p)),
      (∀ b g w, πW b (σA 𝒥 g w) = (𝒥).repM g (πW b w)) ∧
      (∀ b w, psiMS S (πW b w) ⟨0, S.hf1⟩ = 0) ∧
      ∀ w, (∀ b, πW b w = 0) → (1 - eS hp S) • w = 0 := by
  classical
  have hss := ss_of_sumSimple (sumSimple_YWS hp S)
  let lam := W11Cogen.lam 𝒥
  -- every `(1 - e) w` is `lam` of a vector killed by `e`
  have hex : ∀ w : DualA 𝒥, ∃ y ∈ YWS S, lam y = (1 - eS hp S) • w := by
    intro w
    obtain ⟨y₀, hy₀⟩ := W10Cogen.dualA_eq_sum_liftB 𝒥 w
    have hmem : (fun b => ((1 - eS hp S : envAlg 𝒥) : Module.End (ZMod I.p) _) (y₀ b)) ∈ YWS S :=
      (mem_YWS S).2 fun b => oneSubES_mem hp S (y₀ b)
    refine ⟨_, hmem, ?_⟩
    have h1 := lam_smul (1 - eS hp S) y₀
    rw [← W11Cogen.lam_apply] at hy₀
    rw [hy₀]
    exact h1
  -- a complement of the kernel inside the semisimple part
  let X : AddSubgroup (Fin (𝒥).D → Fin (𝒥).D → ZMod I.p) := lam.ker ⊓ YWS S
  have hX : IsInv (W9Cogen.piRep (𝒥).repM (𝒥).D) X := fun g y hy =>
    ⟨by
      change lam _ = 0
      rw [W11Cogen.lam_equivariant, (lam.mem_ker.1 hy.1), map_zero],
     isInv_YWS S g y hy.2⟩
  obtain ⟨C, hCi, hCY, hCX, hsup⟩ := hss X inf_le_right hX
  have hexC : ∀ w : DualA 𝒥, ∃ c ∈ C, lam c = (1 - eS hp S) • w := by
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
      rw [map_sub, h, sub_self], (YWS S).sub_mem (hCY hc) (hCY hc')⟩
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
    have h' := congrArg Subtype.val (eS_comm hp S g)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one] at h' ⊢
    rw [sub_mul, mul_sub, one_mul, mul_one, h']
  refine ⟨fun b => (Pi.evalAddMonoidHom _ b).comp s, fun b g w => ?_, fun b w => ?_,
    fun w hw => ?_⟩
  · change s (σA 𝒥 g w) b = _
    rw [hs_eq]
    rfl
  · exact (mem_YWS S).1 (hCY (hsfC w)) b
  · have h0 : s w = 0 := funext fun b => hw b
    have := hsf w
    change lam (s w) = _ at this
    rw [h0, map_zero] at this
    exact this.symm

include hp in
/-- **The twisted part has no nonzero fixed vector.** -/
theorem twisted_fixed_zero {v : Fin (𝒥).D → ZMod I.p} (h0 : psiMS S v ⟨0, S.hf1⟩ = 0)
    (hfix : ∀ g, (𝒥).repM g v = v) : v = 0 := by
  have he : Fintype.card L = 2 ^ S.f := by rw [S.hf, hp]
  have hj : ∀ j : Fin S.f, psiMS S v j = 0 := by
    intro j
    by_cases hj0 : (j : ℕ) = 0
    · have : j = ⟨0, S.hf1⟩ := Fin.ext hj0
      rw [this, h0]
    · set Y := psiMS S v j with hY
      have hYfix : ∀ g, actT S.ρ false j (MonoidAlgebra.of _ _ g) Y = Y := by
        intro g
        rw [hY, ← psiMS_repM, hfix]
      rcases @sp_twisted_irred L _ _ (charP_two_of hp) S.m S.B S.hB S.hS S.f he (𝒥).grp _ S.ρ
          S.hmem S.hsurj j (Nat.pos_of_ne_zero hj0) j.2 (L ∙ Y) (fun g Z hZ => by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hZ
            have := hYfix g
            rw [actT_of] at this
            simp only [rhoM, Bool.false_eq_true, ↓reduceIte, hp] at this
            rw [Matrix.mul_smul, Matrix.smul_mul, this]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) with h | h
      · exact (Submodule.span_singleton_eq_bot.1 h)
      · exfalso
        have h1 := finrank_span_le_card (R := L)
          ({Y} : Set (Matrix (Fin (2 * S.m)) (Fin (2 * S.m)) L))
        rw [Set.toFinset_singleton, Finset.card_singleton] at h1
        rw [h, finrank_top, Module.finrank_matrix, Module.finrank_self, mul_one,
          Fintype.card_fin] at h1
        have := S.hm
        nlinarith
  apply psiMS_injective S
  funext j
  rw [hj j]
  simp [psiMS]

end GroupIso.W21CogenSp
