import GroupIso.ThreeTensor.Alg3.W8Cubic.FpDescent
import GroupIso.ThreeTensor.Alg3.W8Cubic.Distinct
import GroupIso.ThreeTensor.Alg3.W5Cubic.FpStep
import GroupIso.ThreeTensor.Alg3.W5Cubic.Slot
import GroupIso.ThreeTensor.Alg3.W9Cubic.TwoOne

/-!
# Detection for the cover of an explicit central product, over `F_p`

A step of `GroupIso.W4Cubic.target_simple_detect` (`cubic:detection`). Let `cp` be a valid explicit central product of classical groups in the stable range
and `V₁, V₂, V₃` prime-field representations of its cover `∏ G_i`, each of which is, through an
additive isomorphism `e_r`, the natural or dual module of a factor `G_{j_r}` (the setting of
`GroupIso.W5Cubic.fp_cubic_h1`). Let `c ∈ F_p[∏ G_i]` annihilate the trivial module, every natural
or dual module of the factors `j_r` and every prime-field tensor product of two of them
(`KillsNat`, `KillsPair`; this is "`c` annihilates `W₂`", `tensor:cubic-targets-semisimple-comparison`).

* `fp_detect_one` (proved): when the three positions lie on one factor `j`, every nonzero simple
  subquotient of `T = V₁ ⊗ V₂ ⊗ V₃` not annihilated by `c` embeds in `T/J(T)`. With
  `K = K_j`, `T` decomposes into the twisted components `V^{[0]} ⊗_K V^{[r]} ⊗_K V^{[s]}`
  (`W6Cubic.triMap`), on which `G_j` is the derived group of `Deg2.Cl2.toClForm`; `c`
  annihilates their degree-two modules (`kill_single`, `kill_pair`), so `comp_detect_K` applies
  to each component and `fp_descent` returns to `F_p`.
* `fp_detect_multi`: the same when the positions lie on at least two factors (`cubic:independent-factors`): for three distinct factors by `fp_detect_distinct` (`W8Cubic/Distinct.lean`),
  otherwise by `fp_detect_two_one` (the partition `2+1`; `W9Cubic.two_one_detect`,
  `W9Cubic/TwoOne.lean`, from `W10Ax.cubic_witness_two_one` and the socle argument,
  after `not_occursDeg2Fp_of_kills`: `c` annihilates every type of degree at most two).
* `fp_detect`: both cases.
-/

namespace GroupIso.W8Cubic

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W6Cubic GroupIso.Deg2 GroupIso.ThreeTensor Matrix
open scoped TensorProduct

section Cover

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres}

/-- `c ∈ F_p[∏ G_i]` annihilates every prime-field module that is, through an additive
isomorphism, the natural (`b = false`) or dual (`b = true`) module of the factor `j`. -/
def KillsNat (cp : CentralProductPres) (c : cp.Cover →₀ ZMod p) (j : cp.ι) : Prop :=
  ∀ (b : Bool) (X : Type) [AddCommGroup X] [Module (ZMod p) X]
    (ρX : Representation (ZMod p) cp.Cover X)
    (eX : X ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)),
    (∀ x v, eX (ρX x v) = Alg.natActD cp j b x *ᵥ eX v) → ∀ v, gact (fun x => ρX x) c v = 0

/-- `c ∈ F_p[∏ G_i]` annihilates every prime-field tensor product of a natural or dual module of
the factor `j` and a natural or dual module of the factor `j'`. -/
def KillsPair (cp : CentralProductPres) (c : cp.Cover →₀ ZMod p) (j j' : cp.ι) : Prop :=
  ∀ (b b' : Bool) (X Y : Type) [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
    [Module (ZMod p) Y] (ρX : Representation (ZMod p) cp.Cover X)
    (ρY : Representation (ZMod p) cp.Cover Y)
    (eX : X ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (eY : Y ≃+ (Fin (cp.factors[j']).n → (cp.factors[j']).K)),
    (∀ x v, eX (ρX x v) = Alg.natActD cp j b x *ᵥ eX v) →
    (∀ x v, eY (ρY x v) = Alg.natActD cp j' b' x *ᵥ eY v) →
    ∀ η, gact (fun x => (ρX.tprod ρY) x) c η = 0

section Nat

variable (cp)

/-- The natural or dual module `K_j^{n_j}` of the factor `j`, as a prime-field representation. -/
noncomputable def natRepF (j : cp.ι) [Fact (cp.factors[j]).field.p.Prime]
    [Fact (Irreducible (cp.factors[j]).field.toPoly)] (b : Bool) :
    Representation (ZMod (cp.factors[j]).field.p) cp.Cover
      (Fin (cp.factors[j]).n → (cp.factors[j]).K) where
  toFun x := AddMonoidHom.toZModLinearMap _ (Matrix.mulVecLin (Alg.natActD cp j b x)).toAddMonoidHom
  map_one' := LinearMap.ext fun v => by
    show Alg.natActD cp j b 1 *ᵥ v = v
    rw [W5Cubic.natActD_one, Matrix.one_mulVec]
  map_mul' x y := LinearMap.ext fun v => by
    show Alg.natActD cp j b (x * y) *ᵥ v = Alg.natActD cp j b x *ᵥ (Alg.natActD cp j b y *ᵥ v)
    rw [W5Cubic.natActD_mul, Matrix.mulVec_mulVec]

end Nat

section Factor

variable {j : cp.ι} [Fact (cp.factors[j]).field.p.Prime]
  [Fact (Irreducible (cp.factors[j]).field.toPoly)]
  [CharP (cp.factors[j]).K (cp.factors[j]).field.p] [Fintype (cp.factors[j]).K]
  (hd : (Cl2.toClForm (cp.factors[j])).derived = (cp.factors[j]).group)

omit [Fintype (cp.factors[j]).K] in
theorem piJ_surjective : Function.Surjective (piJ hd) := by
  classical
  intro y
  refine ⟨Pi.mulSingle (M := fun i : cp.ι => ↥(cp.factors[i]).group) j
    ((MulEquiv.subgroupCongr hd.symm).symm y), ?_⟩
  simp [piJ]

omit [Fintype (cp.factors[j]).K] in
theorem natRepF_twist (b : Bool) (r : ℕ) (x : cp.Cover)
    (v : Fin (cp.factors[j]).n → (cp.factors[j]).K) :
    fv (cp.factors[j]).field.p r
        ((AddEquiv.refl (Fin (cp.factors[j]).n → (cp.factors[j]).K)) (natRepF cp j b x v)) =
      slotTw hd b r x (fv (cp.factors[j]).field.p r
        ((AddEquiv.refl (Fin (cp.factors[j]).n → (cp.factors[j]).K)) v)) :=
  twist_slot hd (natRepF cp j b) b (AddEquiv.refl _) (fun _ _ => rfl) r x v

/-- `c` annihilates the twisted components of the natural and dual modules of the factor and the
products of two of them with the trivial line. -/
theorem slots_killed (hK : Fintype.card (cp.factors[j]).K =
      (cp.factors[j]).field.p ^ (cp.factors[j]).field.deg) (hf : 0 < (cp.factors[j]).field.deg)
    (c : cp.Cover →₀ ZMod (cp.factors[j]).field.p) (hc0 : (c.sum fun _ a => a) = 0)
    (hc1 : KillsNat cp c j) (hc2 : KillsPair cp c j j) :
    ∀ s s' : Option (Fin 1 × ℕ × Bool),
      ∀ v : (Fin (s.elim 1 fun _ => (cp.factors[j]).n) → (cp.factors[j]).K) ⊗[(cp.factors[j]).K]
        (Fin (s'.elim 1 fun _ => (cp.factors[j]).n) → (cp.factors[j]).K),
      gact (fun x => ((Classical.slotRep (ns := fun _ : Fin 1 => (cp.factors[j]).n)
        (Fm := fun _ => Cl2.toClForm (cp.factors[j])) (cp.factors[j]).field.p s).tprod
        (Classical.slotRep (ns := fun _ : Fin 1 => (cp.factors[j]).n)
        (Fm := fun _ => Cl2.toClForm (cp.factors[j])) (cp.factors[j]).field.p s'))
          (piOne (Cl2.toClForm (cp.factors[j])) (piJ hd) x)) (cK (K := (cp.factors[j]).K) c) v = 0 := by
  have hk1 : ∀ b r (w : Fin (cp.factors[j]).n → (cp.factors[j]).K),
      gact (fun x => slotTw hd b r x) (cK c) w = 0 :=
    fun b r w => kill_single (AddEquiv.refl _) (natRepF cp j b) (fun r => slotTw hd b r)
      (natRepF_twist hd b) c (hc1 b _ (natRepF cp j b) (AddEquiv.refl _) fun _ _ => rfl) r w
  have hk2 : ∀ b b' r r' w, gact (fun x => ((slotTw hd b r).tprod (slotTw hd b' r')) x)
      (cK c) w = 0 :=
    fun b b' r r' w => kill_pair hK hf (AddEquiv.refl _) (AddEquiv.refl _) (natRepF cp j b)
      (natRepF cp j b') (fun r => slotTw hd b r) (fun r => slotTw hd b' r) (natRepF_twist hd b)
      (natRepF_twist hd b') c
      (hc2 b b' _ _ (natRepF cp j b) (natRepF cp j b') (AddEquiv.refl _) (AddEquiv.refl _)
        (fun _ _ => rfl) (fun _ _ => rfl)) r r' w
  have hsum : ((cK (K := (cp.factors[j]).K) c).sum fun _ a => a) = 0 := by
    unfold cK
    rw [Finsupp.sum_mapRange_index (h := fun _ a => a) (fun _ => rfl), ← map_finsuppSum, hc0,
      map_zero]
  rintro (_ | ⟨i, r, b⟩) (_ | ⟨i', r', b'⟩) v
  · exact kill_one_one _ hsum v
  · exact kill_one_tprod (slotTw hd b' r') _ (hk1 b' r') v
  · exact kill_tprod_one (slotTw hd b r) _ (hk1 b r) v
  · exact hk2 b b' r r' v

end Factor

/-- **Detection over `F_p`, three positions on one factor** (`cubic:detection` for one
factor of the central product). -/
theorem fp_detect_one (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {V₁ V₂ V₃ : Type}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    [AddCommGroup V₃] [Module (ZMod p) V₃]
    (ρ₁ : Representation (ZMod p) cp.Cover V₁) (ρ₂ : Representation (ZMod p) cp.Cover V₂)
    (ρ₃ : Representation (ZMod p) cp.Cover V₃) (j : cp.ι) (b₁ b₂ b₃ : Bool)
    (e₁ : V₁ ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (e₂ : V₂ ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (e₃ : V₃ ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (he₁ : ∀ x v, e₁ (ρ₁ x v) = Alg.natActD cp j b₁ x *ᵥ e₁ v)
    (he₂ : ∀ x v, e₂ (ρ₂ x v) = Alg.natActD cp j b₂ x *ᵥ e₂ v)
    (he₃ : ∀ x v, e₃ (ρ₃ x v) = Alg.natActD cp j b₃ x *ᵥ e₃ v)
    (c : cp.Cover →₀ ZMod p) (hc0 : (c.sum fun _ a => a) = 0) (hc1 : KillsNat cp c j)
    (hc2 : KillsPair cp c j j)
    {N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃))}
    (hs : SQ (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) N P) (hne : N ≠ P)
    (hcN : ∃ x ∈ N, gact (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) c x ∉ P) :
    ∃ φ, Emb (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) N P
      (pairingSub ρ₁ ρ₂ ρ₃) φ := by
  obtain ⟨hFv, hFp⟩ := hcp.factors _ (List.getElem_mem j.2)
  have hS := hst _ (List.getElem_mem j.2)
  subst hFp
  have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
  have : CharP (cp.factors[j]).K (cp.factors[j]).field.p := Cl2.charP_K
  let _ : Fintype (cp.factors[j]).K := Cl2.fintypeK hFv.field
  have hd := Cl2.toClForm_derived hFv.field hFv.form
  have hK : Fintype.card (cp.factors[j]).K =
      (cp.factors[j]).field.p ^ (cp.factors[j]).field.deg := Cl2.card_K hFv.field
  have hf : 0 < (cp.factors[j]).field.deg := by
    by_contra h0
    have h1 := Fintype.one_lt_card (α := (cp.factors[j]).K)
    rw [hK, Nat.eq_zero_of_not_pos h0, pow_zero] at h1
    exact lt_irrefl _ h1
  refine fp_descent (τ₁ := fun r => slotTw hd b₁ r) (τ₂ := fun r => slotTw hd b₂ r)
    (τ₃ := fun r => slotTw hd b₃ r) e₁ e₂ e₃ hK
    ⟨twist_slot hd ρ₁ b₁ e₁ he₁, twist_slot hd ρ₂ b₂ e₂ he₂, twist_slot hd ρ₃ b₃ e₃ he₃⟩ c
    (fun r s N P hs hne hcN => ?_) hs hne hcN
  exact comp_detect_K (Cl2.toClForm (cp.factors[j])) (Cl2.toClForm_valid hFv.field hFv.form)
    (Cl2.toClForm_stable hFv.field hFv.form hS) (piJ_surjective hd) (0, b₁) (r, b₂) (s, b₃)
    (cK c) (slots_killed hd hK hf c hc0 hc1 hc2) hs hne hcN

/-- **An element annihilating the modules of degree at most two detects no type of degree at most
two** (`tensor:cubic-targets-semisimple-comparison` with `cubic:detection`): if `c` annihilates the trivial module, the natural
and dual modules of the factors in `js` and their pairwise tensor products, and does not annihilate
the subquotient `N/P`, then `N/P` does not occur in degree at most two (`Cited.OccursDeg2Fp`). -/
theorem not_occursDeg2Fp_of_kills {W : Type} [AddCommGroup W] [Module (ZMod p) W]
    {ρ : Representation (ZMod p) cp.Cover W} {js : List cp.ι} (c : cp.Cover →₀ ZMod p)
    (hc0 : (c.sum fun _ a => a) = 0) (hc1 : ∀ j ∈ js, KillsNat cp c j)
    (hc2 : ∀ j ∈ js, ∀ j' ∈ js, KillsPair cp c j j') {N P : Submodule (ZMod p) W}
    (hN : Inv (fun g => ρ g) N) (hcN : ∃ x ∈ N, gact (fun g => ρ g) c x ∉ P) :
    ¬Cited.OccursDeg2Fp cp js ρ N P := by
  rintro (htriv | ⟨i, hi, b, X, iX, mX, ρX, ⟨eX, heX⟩, N'', P'', -, hiso⟩ |
    ⟨i, hi, i', hi', b, b', X, Y, iX, mX, iY, mY, ρX, ρY, ⟨eX, heX⟩, ⟨eY, heY⟩, N'', P'', -,
      hiso⟩)
  · obtain ⟨x, hx, hcx⟩ := hcN
    apply hcx
    have e : gact (fun g => ρ g) c x =
        (c.sum fun g a => a • (ρ g x - x)) + (c.sum fun _ a => a) • x := by
      simp only [gact, Finsupp.sum, Finset.sum_smul, ← Finset.sum_add_distrib, smul_sub,
        sub_add_cancel]
    rw [e, hc0, zero_smul, add_zero]
    exact Submodule.finsuppSum_mem _ _ _ _ fun g _ => P.smul_mem _ (htriv g x hx)
  · obtain ⟨y, -, hy⟩ := gact_sqIso hN hiso c hcN
    exact hy (by rw [hc1 i hi b X ρX eX heX y]; exact P''.zero_mem)
  · obtain ⟨y, -, hy⟩ := gact_sqIso hN hiso c hcN
    exact hy (by rw [hc2 i hi i' hi' b b' X Y ρX ρY eX eY heX heY y]; exact P''.zero_mem)

/-- **Detection over `F_p`, two positions on one factor and one on another** (`cubic:independent-factors`, the partition `2+1`, with the descent `cubic:field-descent`). In the setting of
`fp_detect_one`, but with the three positions on the factors `j₁, j₂, j₃`, two of them equal and
not all three equal: every nonzero simple subquotient of `T = V₁ ⊗ V₂ ⊗ V₃` not annihilated by
`c` embeds in `T/J(T)`.

Proved (wave 9) by `W9Cubic.two_one_detect`: `N/P` does not occur in degree at most two
(`not_occursDeg2Fp_of_kills`); `W10Ax.cubic_witness_two_one` (`cubic:detection`, `cubic:field-descent`, proved in wave 10 from `W10Ax.square_witness` (the cited
`Cited.steinberg_square_witness_eqTwist` and `Cited.steinberg_twistProduct_absIrred`), the square
constituents of [GuralnickTiep2005, §3.2] with [SteinbergLectures, Thms 41 and 43], by descent
over the defining field of the repeated factor) gives an actual submodule with exactly one
composition type outside degree two; the socle
of `T/J(T)` has no constituent of degree at most two (`W9Cubic.soc_not_deg2`, from the square
socle exclusion `W9Cubic.square_hom_inv`, itself from `Classical.tensor_insertion_support` for
two copies of the repeated factor and prime-field descent); the socle argument (`cubic:socle-witness`) concludes. -/
theorem fp_detect_two_one (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂]
    [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]
    (ρ₁ : Representation (ZMod p) cp.Cover V₁) (ρ₂ : Representation (ZMod p) cp.Cover V₂)
    (ρ₃ : Representation (ZMod p) cp.Cover V₃) (j₁ j₂ j₃ : cp.ι) (b₁ b₂ b₃ : Bool)
    (e₁ : V₁ ≃+ (Fin (cp.factors[j₁]).n → (cp.factors[j₁]).K))
    (e₂ : V₂ ≃+ (Fin (cp.factors[j₂]).n → (cp.factors[j₂]).K))
    (e₃ : V₃ ≃+ (Fin (cp.factors[j₃]).n → (cp.factors[j₃]).K))
    (he₁ : ∀ x v, e₁ (ρ₁ x v) = Alg.natActD cp j₁ b₁ x *ᵥ e₁ v)
    (he₂ : ∀ x v, e₂ (ρ₂ x v) = Alg.natActD cp j₂ b₂ x *ᵥ e₂ v)
    (he₃ : ∀ x v, e₃ (ρ₃ x v) = Alg.natActD cp j₃ b₃ x *ᵥ e₃ v)
    (hj : ¬(j₂ = j₁ ∧ j₃ = j₁)) (hj₂ : j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃)
    (c : cp.Cover →₀ ZMod p) (hc0 : (c.sum fun _ a => a) = 0)
    (hc1 : ∀ j ∈ [j₁, j₂, j₃], KillsNat cp c j)
    (hc2 : ∀ j ∈ [j₁, j₂, j₃], ∀ j' ∈ [j₁, j₂, j₃], KillsPair cp c j j')
    {N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃))}
    (hs : SQ (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) N P) (hne : N ≠ P)
    (hcN : ∃ x ∈ N, gact (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) c x ∉ P) :
    ∃ φ, Emb (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) N P
      (pairingSub ρ₁ ρ₂ ρ₃) φ :=
  W9Cubic.two_one_detect hcp hst ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ ⟨e₃, he₃⟩ hj hj₂ hs hne
    (not_occursDeg2Fp_of_kills c hc0 hc1 hc2 hs.invN hcN)

/-- **Detection over `F_p`, positions on at least two factors** (`cubic:independent-factors`, with the
descent `cubic:field-descent`). In the setting of `fp_detect_one`, but with the three positions on the
factors `j₁, j₂, j₃`, not all equal: every nonzero simple subquotient of `T = V₁ ⊗ V₂ ⊗ V₃` not
annihilated by `c` embeds in `T/J(T)`. The partitions of the three positions are `1+1+1`
(`fp_detect_distinct`: `J(T) = 0` and `T` is semisimple, a simple external tensor product) and
`2+1` (`fp_detect_two_one`). -/
theorem fp_detect_multi (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {V₁ V₂ V₃ : Type}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    [AddCommGroup V₃] [Module (ZMod p) V₃]
    (ρ₁ : Representation (ZMod p) cp.Cover V₁) (ρ₂ : Representation (ZMod p) cp.Cover V₂)
    (ρ₃ : Representation (ZMod p) cp.Cover V₃) (j₁ j₂ j₃ : cp.ι) (b₁ b₂ b₃ : Bool)
    (e₁ : V₁ ≃+ (Fin (cp.factors[j₁]).n → (cp.factors[j₁]).K))
    (e₂ : V₂ ≃+ (Fin (cp.factors[j₂]).n → (cp.factors[j₂]).K))
    (e₃ : V₃ ≃+ (Fin (cp.factors[j₃]).n → (cp.factors[j₃]).K))
    (he₁ : ∀ x v, e₁ (ρ₁ x v) = Alg.natActD cp j₁ b₁ x *ᵥ e₁ v)
    (he₂ : ∀ x v, e₂ (ρ₂ x v) = Alg.natActD cp j₂ b₂ x *ᵥ e₂ v)
    (he₃ : ∀ x v, e₃ (ρ₃ x v) = Alg.natActD cp j₃ b₃ x *ᵥ e₃ v)
    (hj : ¬(j₂ = j₁ ∧ j₃ = j₁))
    (c : cp.Cover →₀ ZMod p) (hc0 : (c.sum fun _ a => a) = 0)
    (hc1 : ∀ j ∈ [j₁, j₂, j₃], KillsNat cp c j)
    (hc2 : ∀ j ∈ [j₁, j₂, j₃], ∀ j' ∈ [j₁, j₂, j₃], KillsPair cp c j j')
    {N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃))}
    (hs : SQ (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) N P) (hne : N ≠ P)
    (hcN : ∃ x ∈ N, gact (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) c x ∉ P) :
    ∃ φ, Emb (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) N P
      (pairingSub ρ₁ ρ₂ ρ₃) φ := by
  by_cases hj₂ : j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃
  · exact fp_detect_two_one hcp hst ρ₁ ρ₂ ρ₃ j₁ j₂ j₃ b₁ b₂ b₃ e₁ e₂ e₃ he₁ he₂ he₃ hj hj₂ c hc0
      hc1 hc2 hs hne hcN
  · push Not at hj₂
    exact fp_detect_distinct hcp hst he₁ he₂ he₃ hj₂.1 hj₂.2.1 hj₂.2.2 hs hne

/-- **Detection over `F_p` for the cover** (`cubic:detection`, proof of `cubic:detection`): every
nonzero simple subquotient of `T = V₁ ⊗ V₂ ⊗ V₃` not annihilated by `c` embeds in `T/J(T)`.
Proved from `fp_detect_one` (one factor) and `fp_detect_multi` (several factors). -/
theorem fp_detect (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {V₁ V₂ V₃ : Type}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    [AddCommGroup V₃] [Module (ZMod p) V₃]
    (ρ₁ : Representation (ZMod p) cp.Cover V₁) (ρ₂ : Representation (ZMod p) cp.Cover V₂)
    (ρ₃ : Representation (ZMod p) cp.Cover V₃) (j₁ j₂ j₃ : cp.ι) (b₁ b₂ b₃ : Bool)
    (e₁ : V₁ ≃+ (Fin (cp.factors[j₁]).n → (cp.factors[j₁]).K))
    (e₂ : V₂ ≃+ (Fin (cp.factors[j₂]).n → (cp.factors[j₂]).K))
    (e₃ : V₃ ≃+ (Fin (cp.factors[j₃]).n → (cp.factors[j₃]).K))
    (he₁ : ∀ x v, e₁ (ρ₁ x v) = Alg.natActD cp j₁ b₁ x *ᵥ e₁ v)
    (he₂ : ∀ x v, e₂ (ρ₂ x v) = Alg.natActD cp j₂ b₂ x *ᵥ e₂ v)
    (he₃ : ∀ x v, e₃ (ρ₃ x v) = Alg.natActD cp j₃ b₃ x *ᵥ e₃ v)
    (c : cp.Cover →₀ ZMod p) (hc0 : (c.sum fun _ a => a) = 0)
    (hc1 : ∀ j ∈ [j₁, j₂, j₃], KillsNat cp c j)
    (hc2 : ∀ j ∈ [j₁, j₂, j₃], ∀ j' ∈ [j₁, j₂, j₃], KillsPair cp c j j')
    {N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃))}
    (hs : SQ (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) N P) (hne : N ≠ P)
    (hcN : ∃ x ∈ N, gact (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) c x ∉ P) :
    ∃ φ, Emb (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) (fun x => cubeRep ρ₁ ρ₂ ρ₃ x) N P
      (pairingSub ρ₁ ρ₂ ρ₃) φ := by
  by_cases hj : j₂ = j₁ ∧ j₃ = j₁
  · obtain ⟨rfl, rfl⟩ := hj
    exact fp_detect_one hcp hst ρ₁ ρ₂ ρ₃ j₃ b₁ b₂ b₃ e₁ e₂ e₃ he₁ he₂ he₃ c hc0
      (hc1 _ (by simp)) (hc2 _ (by simp) _ (by simp)) hs hne hcN
  · exact fp_detect_multi hcp hst ρ₁ ρ₂ ρ₃ j₁ j₂ j₃ b₁ b₂ b₃ e₁ e₂ e₃ he₁ he₂ he₃ hj c hc0 hc1
      hc2 hs hne hcN

end Cover

end GroupIso.W8Cubic
