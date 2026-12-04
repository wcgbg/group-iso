import GroupIso.Classical.Alg.Cogen.W21O.Maps
import GroupIso.Classical.Alg.Cogen.W21O.Closure
import GroupIso.Classical.Alg.Cogen.W20SU.Ext
import GroupIso.Classical.Alg.Cogen.W20.FormH1

/-!
# One orthogonal square component: maps from the dual of `A_ρ` to `M/M^D`

A helper for `W19CogenTy.envCoverK_fqOut_omega` (`app:classical-char2`, `family:representation-reduction`), namespace
`GroupIso.W21CogenO`. For the component `M = V ⊗ V` of an orthogonal factor in characteristic two
(`OmData`), `D(A_ρ)` maps to `M/M^D` as required by `W20CogenSL.EnvCovM` (`envCovM_om`). The maps
(`family:orthogonal-projection`):

* `πS k`: `f ↦ zSO (fK f) E_k` (`E_k` a matrix unit), the coordinates in the injective
  `I_H = T/Kω` (the identity map `I_H → I_H`); the targets `T/Kω` are the untwisted part of
  `M/M^D` (`emb0`, and `M^D = K ω`, `mem_fixM_iff'`);
* `πR k`: `f ↦ x (zRO (fK f) E_k)`, the image of the coordinates in `I_W = T/(A + K X)` under
  `I_W → I_H`, `[Y] ↦ x Y + K ω`;
* `πW b`: the coordinates of the twisted part (`exists_twistedMaps`, identity maps of the simple
  twisted products).

They are equivariant modulo `M^D` (`πS_equiv`, `πR_equiv`); they send every type image into
`M^D`, since `M/M^D` has no natural, dual or trivial submodule (`om_hom_fix`); and their common
kernel lies in the span of the type images: on it the `I_W`-coordinates lie in the socle
`(Γ + K X)/(A + K X) ≅ V^{[1]}` (spanned by type images, `sym_eq_typeW`), and the map `ιW` to
these coordinates is injective up to the elements killed by `fK` and `1 - e` (`lam_B0_eq_zero`,
`eq_zero_of_fK`), a line of fixed vectors (the trivial socle of `I_0`), which is spanned by a
trivial type image and over which type maps lift by `H^1(G, U_τ^*) = 0` (`h1_type_pair_om`,
`family:orthogonal-h1`); `mem_closure_of_ker` concludes. The paper's injective `I_0` and its map
to `I_H` are not needed separately: the joint injectivity uses only `I_H`, `I_W` and the trivial
socle.

All proved; the cited inputs are those of `family_orthogonal_image`, `family_orthogonal_h1`
(through `W20CogenSpO.factorH1_orthogonal_two`) and `omTwisted_irred`.
-/

namespace GroupIso.W21CogenO

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.P6bC2Img GroupIso.W5OrthImg
  GroupIso.W9Cogen GroupIso.W12Cogen Matrix GroupIso.W15Cogen GroupIso.W20CogenSL
  GroupIso.W20CogenSU GroupIso.W16Cogen

/-! ### `H^1` of the type modules of an orthogonal factor -/

section H1

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- **`H^1(D, Hom(U_τ, U_τ')) = 0`** for the trivial line and the natural module of an orthogonal
factor `a` and its dual (`family:orthogonal-h1`, as used in characteristic
two at `family:representation-reduction`, through `W20CogenSpO.factorH1_orthogonal_two`; the reduction to one
factor reuses the characteristic-free Lean lemma behind `family:odd-whole-hom`). -/
theorem h1_type_pair_om (hI : I.Valid) (hp : I.p = 2) {a : ℕ} (ha : a < I.t)
    (hom : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, clKind (Fs ⟨a, ha⟩).form = .Omega)
    {τ τ' : Option (ℕ × Bool)} (hτ : IsTypeA a τ) (hτ' : IsTypeA a τ') :
    H1Zero (sideRep (I.kerTypeRep τ') ((dualHom (I.udim τ)).comp (I.kerTypeRep τ))) := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  have hk := hom Fs Φ hw ha
  have hfac : FactorH1 (Fs ⟨a, ha⟩) := by
    rcases hF : (Fs ⟨a, ha⟩).form with _ | J | ⟨σ, H⟩ | Q
    all_goals rw [hF] at hk
    all_goals simp [clKind] at hk
    exact W20CogenSpO.factorH1_orthogonal_two hp _ Q hF (hw.1 ⟨a, ha⟩).1 (hw.1 ⟨a, ha⟩).2
  have hperf := stablePerfect I.p (Fs ⟨a, ha⟩).K (Fs ⟨a, ha⟩).n (Fs ⟨a, ha⟩).form
    (hw.1 ⟨a, ha⟩).1 (hw.1 ⟨a, ha⟩).2
  have h := odd_whole_hom_oneFactor Fs ⟨a, ha⟩ ((I.kerTypeRep τ').comp Φ)
    ((I.kerTypeRep τ).comp Φ) (isBasic_type I hw ha hτ') (isBasic_type I hw ha hτ) hfac hperf
    (family_trivial_h2 Fs hw.1).1
  exact h1QuotZero_of_comp_surj _ Φ hw.2.2.1 h

end H1

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a false t₁ t₂).p]
  [Algebra (ZMod I.p) L]

local notation "𝒥" => sqJ I a false t₁ t₂

variable (hp : I.p = 2) (S : OmData (sqJ I a false t₁ t₂) a L)

local notation "Mt" => Matrix (Fin S.n) (Fin S.n) L
local notation "ρT" => sqRep (omegaG S.Q)
local notation "ω" => omegaMat (polarMat S.Q)
local notation "𝔢" => emb0 I a false t₁ t₂ S.hf S.hf1 (S.hU false)

/-- The matrix units, indexed by `Fin (n * n)`. -/
def Eu (k : Fin (S.n * S.n)) : Matrix (Fin S.n) (Fin S.n) L :=
  Matrix.single (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 1

omit hcI [Algebra (ZMod I.p) L] in
theorem Eu_eq (i j : Fin S.n) : Eu S (finProdFinEquiv (i, j)) = Matrix.single i j 1 := by
  simp [Eu]

/-- **The `I_H`-coordinates**, embedded in the untwisted part of `M`. -/
noncomputable def πS (k : Fin (S.n * S.n)) : DualA 𝒥 →+ (Fin (𝒥).D → ZMod I.p) where
  toFun w := 𝔢 (zSO (hK2 := charP_two_of hp) S.hV (fK hp S w) (Eu S k))
  map_zero' := by rw [fK_zero, zS_zero (hK2 := charP_two_of hp), map_zero]
  map_add' w w' := by rw [fK_add, zS_add (hK2 := charP_two_of hp), map_add]

/-- **The images of the `I_W`-coordinates under `x`**, embedded in the untwisted part of `M`. -/
noncomputable def πR (k : Fin (S.n * S.n)) : DualA 𝒥 →+ (Fin (𝒥).D → ZMod I.p) where
  toFun w := 𝔢 (sqX (zRO (hK2 := charP_two_of hp) S.hV (fK hp S w) (Eu S k)))
  map_zero' := by rw [fK_zero, zR_zero (hK2 := charP_two_of hp), map_zero, map_zero]
  map_add' w w' := by rw [fK_add, zR_add (hK2 := charP_two_of hp), map_add, map_add]

/-- **The `I_W`-coordinates** in `I_W = T/(A + K X)`. -/
noncomputable def ιW : DualA 𝒥 →+ (Fin (S.n * S.n) → QW S) where
  toFun w k := QuotientAddGroup.mk (zRO (hK2 := charP_two_of hp) S.hV (fK hp S w) (Eu S k))
  map_zero' := by funext k; rw [fK_zero, zR_zero (hK2 := charP_two_of hp)]; rfl
  map_add' w w' := by funext k; rw [fK_add, zR_add (hK2 := charP_two_of hp)]; rfl

omit hcI in
theorem fK_sk (g : (𝒥).grp) (w : DualA 𝒥) {u v : Mt} (hu : u ∈ omPerp (polarMat S.Q))
    (hv : v ∈ omPerp (polarMat S.Q)) :
    fK hp S (σA 𝒥 g w) (sk (polarMat S.Q) u v) =
      fK hp S w (sk (polarMat S.Q) u v ∘ₗ ρT (S.σ g)) :=
  fK_equivariant hp S g w ⟨_, sk_mem_B0 (hK2 := charP_two_of hp) S.hV S.hS hu hv⟩

omit hcI in
theorem fK_rk (g : (𝒥).grp) (w : DualA 𝒥) {u v : Mt} (hu : u ∈ gam0 (polarMat S.Q) (qRepX S.Q))
    (hv : v ∈ gam0 (polarMat S.Q) (qRepX S.Q)) :
    fK hp S (σA 𝒥 g w) (rk (polarMat S.Q) u v) =
      fK hp S w (rk (polarMat S.Q) u v ∘ₗ ρT (S.σ g)) :=
  fK_equivariant hp S g w ⟨_, rk_mem_B0 (hK2 := charP_two_of hp) S.hV S.hS hu hv⟩

omit hcI in
theorem πS_equiv (k : Fin (S.n * S.n)) (g : (𝒥).grp) (w : DualA 𝒥) :
    πS hp S k (σA 𝒥 g w) - (𝒥).repM g (πS hp S k w) ∈ fixM 𝒥 := by
  change 𝔢 _ - (𝒥).repM g (𝔢 _) ∈ fixM 𝒥
  rw [emb0_repM', ← map_sub]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (zS_equivariant (hK2 := charP_two_of hp) S.hV
    S.hS (S.σ g) (fK hp S w) (fK hp S (σA 𝒥 g w)) (fun u hu v hv => fK_sk hp S g w hu hv)
    (Eu S k))
  rw [← hc]
  exact emb0_omega_fixed S c

omit hcI in
theorem πR_equiv (k : Fin (S.n * S.n)) (g : (𝒥).grp) (w : DualA 𝒥) :
    πR hp S k (σA 𝒥 g w) - (𝒥).repM g (πR hp S k w) ∈ fixM 𝒥 := by
  change 𝔢 _ - (𝒥).repM g (𝔢 _) ∈ fixM 𝒥
  rw [emb0_repM', ← map_sub, ← sqX_sqRep, ← map_sub]
  have hD := zR_equivariant' (hK2 := charP_two_of hp) S.hV S.hS (S.σ g) (fK hp S w)
    (fK hp S (σA 𝒥 g w)) (fun u hu v hv => fK_rk hp S g w hu hv) (Eu S k)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
    (sqX_mem_of_altX (hK2 := charP_two_of hp) S.hV hD)
  rw [← hc]
  exact emb0_omega_fixed S c

omit hcI in
theorem ιW_equiv (g : (𝒥).grp) (w : DualA 𝒥) :
    ιW hp S (σA 𝒥 g w) = W9Cogen.piRep (rhoWq hp S) (S.n * S.n) g (ιW hp S w) := by
  funext k
  change QuotientAddGroup.mk _ = rhoWq hp S g (QuotientAddGroup.mk _)
  rw [rhoWq_mk]
  refine QuotientAddGroup.eq.2 ?_
  have hD := zR_equivariant' (hK2 := charP_two_of hp) S.hV S.hS (S.σ g) (fK hp S w)
    (fK hp S (σA 𝒥 g w)) (fun u hu v hv => fK_rk hp S g w hu hv) (Eu S k)
  have := (denW S).neg_mem hD
  rwa [neg_sub, sub_eq_neg_add] at this

include hp in
omit hcI [Algebra (ZMod I.p) L] in
/-- An element of `M^D` in the image of the untwisted embedding comes from `K ω`. -/
theorem mem_omega_of_emb0 {Y : Mt} (hY : 𝔢 Y ∈ fixM 𝒥) : Y ∈ L ∙ ω := by
  obtain ⟨c, hc⟩ := (mem_fixM_iff' hp S _).1 hY
  rw [emb0_injective' S hc]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The fixed vectors of `D(A_ρ)` killed by `fK` and `1 - e`. -/
def NF : AddSubgroup (DualA 𝒥) where
  carrier := {w | (∀ b : B0 S.Q, fK hp S w b = 0) ∧ (1 - eT hp S) • w = 0}
  zero_mem' := ⟨fun b => by rw [fK_zero]; rfl, smul_zero _⟩
  add_mem' := fun {w w'} hw hw' => ⟨fun b => by rw [fK_add, LinearMap.add_apply, hw.1, hw'.1,
    add_zero], by rw [smul_add, hw.2, hw'.2, add_zero]⟩
  neg_mem' := fun {w} hw => ⟨fun b => by
    have := fK_add hp S w (-w)
    rw [add_neg_cancel, fK_zero] at this
    have h1 := congrArg (fun F => F (b : Module.End L Mt)) this
    simp only [LinearMap.zero_apply, LinearMap.add_apply, hw.1, zero_add] at h1
    exact h1.symm, by rw [smul_neg, hw.2, neg_zero]⟩

omit hcI in
theorem zSO_NF {w : DualA 𝒥} (hw : w ∈ NF hp S) (p : Mt) :
    zSO (hK2 := charP_two_of hp) S.hV (fK hp S w) p = 0 :=
  zSO_eq_zero_of (hK2 := charP_two_of hp) S.hV (fun _u hu _v hv =>
    hw.1 ⟨_, sk_mem_B0 (hK2 := charP_two_of hp) S.hV S.hS hu hv⟩) p

omit hcI in
theorem zRO_NF {w : DualA 𝒥} (hw : w ∈ NF hp S) (p : Mt) :
    zRO (hK2 := charP_two_of hp) S.hV (fK hp S w) p = 0 :=
  zRO_eq_zero_of (hK2 := charP_two_of hp) S.hV (fun _u hu _v hv =>
    hw.1 ⟨_, rk_mem_B0 (hK2 := charP_two_of hp) S.hV S.hS hu hv⟩) p

omit hcI in
/-- **`NF` is a line**: it is `0` or spanned by one element. -/
theorem NF_eq (w₀ : DualA 𝒥) (hw₀ : w₀ ∈ NF hp S) (hne : w₀ ≠ 0) {w : DualA 𝒥}
    (hw : w ∈ NF hp S) : ∃ c : ZMod I.p, w = c • w₀ := by
  have h0 : w₀.toDual (eT hp S) ≠ 0 := fun h => hne (eq_zero_of_fK hp S hw₀.1 hw₀.2 h)
  refine ⟨w.toDual (eT hp S) / w₀.toDual (eT hp S), ?_⟩
  have hc : ∀ c : ZMod I.p, c • w₀ ∈ NF hp S := by
    intro c
    rw [show c • w₀ = c.val • w₀ by
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      exact Nat.cast_smul_eq_nsmul (ZMod I.p) c.val w₀]
    exact AddSubgroup.nsmul_mem _ hw₀ _
  have hd := (NF hp S).sub_mem hw (hc (w.toDual (eT hp S) / w₀.toDual (eT hp S)))
  have := eq_zero_of_fK hp S hd.1 hd.2 (by
    rw [show (w - (w.toDual (eT hp S) / w₀.toDual (eT hp S)) • w₀).toDual (eT hp S) =
      w.toDual (eT hp S) - (w.toDual (eT hp S) / w₀.toDual (eT hp S)) * w₀.toDual (eT hp S)
      from rfl]
    field_simp
    ring)
  exact sub_eq_zero.1 this

omit hcI [Algebra (ZMod I.p) L] in
/-- The natural representation is trivial on elements acting trivially on `V_a`. -/
theorem ρ_eq_one {g : (𝒥).grp} (hg : (𝒥).natGL a g = 1) : S.ρ g = 1 := by
  have h1 : natMat 𝒥 a false g = 1 := by simp [natMat, hg]
  have hU := S.hint false g
  rw [h1] at hU
  simp only [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at hU
  -- `ρ g` fixes all coordinate vectors, hence everything
  ext i j
  have hv : ∀ v : Fin S.n → L, ((S.ρ g : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L) *ᵥ v =
      v := by
    intro v
    obtain ⟨c, rfl⟩ := (S.hU false).2 v
    change ((S.ρ g : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L) *ᵥ
      (S.U false *ᵥ fun l => cL (p := I.p) (L := L) (c l)) = S.U false *ᵥ fun l => cL (c l)
    rw [Matrix.mulVec_mulVec]
    conv_rhs => rw [hU]
    simp [rhoM]
  have := congrFun (hv (Pi.single j 1)) i
  rw [Matrix.mulVec_single_one] at this
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

include hp S in
omit hcI in
/-- **The maps from `D(A_ρ)` for one orthogonal square component** (`app:classical-char2`, `family:representation-reduction`): `EnvCovM` for the instance `sqJ I a false t₁ t₂`. -/
theorem envCovM_om (hJ : (𝒥).Valid) (ha : a < (𝒥).t)
    (hom : ∀ (Fs : Fin (𝒥).t → ClFactor (𝒥).p) (Φ : ClProd Fs →* (𝒥).grp),
      (𝒥).ClassicalWitness Fs Φ → ∀ ha : a < (𝒥).t, clKind (Fs ⟨a, ha⟩).form = .Omega) :
    EnvCovM 𝒥 := by
  classical
  obtain ⟨πW, hπWe, hπWk, hπW0, hπWz⟩ := exists_twistedMaps hp S
  -- all the maps to `M`
  let ι := Fin (S.n * S.n) ⊕ Fin (S.n * S.n) ⊕ Fin (𝒥).D
  let πA : ι → (DualA 𝒥 →+ (Fin (𝒥).D → ZMod I.p)) := fun i =>
    match i with
    | Sum.inl k => πS hp S k
    | Sum.inr (Sum.inl k) => πR hp S k
    | Sum.inr (Sum.inr b) => πW b
  have hπA : ∀ i g w, πA i (σA 𝒥 g w) - (𝒥).repM g (πA i w) ∈ fixM 𝒥 := by
    rintro (k | k | b) g w
    · exact πS_equiv hp S k g w
    · exact πR_equiv hp S k g w
    · change πW b (σA 𝒥 g w) - (𝒥).repM g (πW b w) ∈ fixM 𝒥
      rw [hπWe, sub_self]
      exact zero_mem _
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let π : Fin (Fintype.card ι) → (DualA 𝒥 →+ (Fin (𝒥).D → ZMod I.p)) := fun k => πA (eι.symm k)
  have hπ0 : ∀ w, (∀ k, π k w ∈ fixM 𝒥) → ∀ i, πA i w ∈ fixM 𝒥 := by
    intro w h i
    have := h (eι i)
    simpa [π] using this
  refine ⟨Fintype.card ι, π, fun k g w => hπA _ g w, fun w hw => ?_, fun k w hw => ?_⟩
  · -- the common kernel lies in the span of the type images
    let R : AddSubgroup (DualA 𝒥) :=
      { carrier := {w | ∀ i, πA i w ∈ fixM 𝒥}
        zero_mem' := fun i => by rw [map_zero]; exact zero_mem _
        add_mem' := fun {w w'} hw hw' i => by rw [map_add]; exact add_mem (hw i) (hw' i)
        neg_mem' := fun {w} hw i => by rw [map_neg]; exact neg_mem (hw i) }
    have hRinv : IsInv (σA 𝒥) R := by
      intro g w hw i
      have h1 := hπA i g w
      have h2 := repM_mem_fixM 𝒥 g (hw i)
      have := add_mem h1 h2
      rwa [sub_add_cancel] at this
    -- on `R` the twisted coordinates vanish
    have hRW : ∀ w ∈ R, ∀ b, πW b w = 0 := by
      intro w hwR b
      obtain ⟨c, hc⟩ := (mem_fixM_iff' hp S _).1 (hwR (Sum.inr (Sum.inr b)))
      have h0 := hπW0 b w
      change πW b w = 𝔢 (c • ω) at hc
      rw [hc, psiM_emb0, Pi.single_eq_same] at h0
      rw [hc, h0, map_zero]
    -- on `R` the `I_H`-coordinates lie in `K ω`
    have hRS : ∀ w ∈ R, ∀ u ∈ omPerp (polarMat S.Q), ∀ v ∈ omPerp (polarMat S.Q),
        fK hp S w (sk (polarMat S.Q) u v) = 0 := by
      intro w hwR
      refine lam_sk_of_mem (hK2 := charP_two_of hp) S.hV fun i j => ?_
      have := mem_omega_of_emb0 hp S (hwR (Sum.inl (finProdFinEquiv (i, j))))
      rwa [Eu_eq] at this
    -- on `R` the `I_W`-coordinates lie in `Γ + K X`
    have hRR : ∀ w ∈ R, ∀ k, zRO (hK2 := charP_two_of hp) S.hV (fK hp S w) (Eu S k) ∈
        (symSub : Submodule L Mt) ⊔ L ∙ qRepX S.Q := by
      intro w hwR k
      exact mem_symX_of_sqX (hK2 := charP_two_of hp) S.hV
        (mem_omega_of_emb0 hp S (hwR (Sum.inr (Sum.inl k))))
    have hNinv : IsInv (σA 𝒥) (NF hp S) := by
      intro g w hw
      rw [fixed_of_fK hp S hw.1 hw.2 g]
      exact hw
    have hNS : NF hp S ≤ R := by
      intro w hw
      rintro (k | k | b)
      · change 𝔢 _ ∈ fixM 𝒥
        rw [zSO_NF hp S hw, map_zero]
        exact zero_mem _
      · change 𝔢 _ ∈ fixM 𝒥
        rw [zRO_NF hp S hw, map_zero, map_zero]
        exact zero_mem _
      · change πW b w ∈ fixM 𝒥
        rw [hπWz w hw.2 b]
        exact zero_mem _
    have hNι : ∀ w ∈ NF hp S, ιW hp S w = 0 := by
      intro w hw
      funext k
      change QuotientAddGroup.mk _ = 0
      rw [zRO_NF hp S hw]
      rfl
    have hker : ∀ w ∈ R, ιW hp S w = 0 → w ∈ NF hp S := by
      intro w hwR hι
      refine ⟨fun b => ?_, hπWk w (hRW w hwR)⟩
      refine lam_B0_eq_zero (hK2 := charP_two_of hp) S.hV S.hS (fK hp S w) (hRS w hwR) ?_ b.2
      refine lam_rk_of_mem (hK2 := charP_two_of hp) S.hV fun i j => ?_
      have := congrFun hι (finProdFinEquiv (i, j))
      change (QuotientAddGroup.mk _ : QW S) = 0 at this
      rw [QuotientAddGroup.eq_zero_iff, Eu_eq] at this
      exact this
    have hsmD : ∀ (c : ZMod I.p) (y : DualA 𝒥), c • y = c.val • y := by
      intro c y
      conv_lhs => rw [← ZMod.natCast_zmod_val c]
      exact Nat.cast_smul_eq_nsmul (ZMod I.p) c.val y
    have hNK : ∀ w ∈ NF hp S, w ∈ AddSubgroup.closure (typeImgs 𝒥 (σA 𝒥)) := by
      intro w hw
      let X : (Fin ((𝒥).udim none) → ZMod I.p) →+ DualA 𝒥 :=
        { toFun := fun x => x 0 • w
          map_zero' := by simp
          map_add' := fun x y => by simp [add_smul] }
      refine AddSubgroup.subset_closure ⟨none, fun u hu => by simp at hu, X, fun g x => ?_,
        Pi.single 0 1, ?_⟩
      · change ((((𝒥).kerTypeRep none g : GL _ _) :
          Matrix (Fin ((𝒥).udim none)) (Fin ((𝒥).udim none)) (ZMod I.p)) *ᵥ x) 0 • w =
          σA 𝒥 g (x 0 • w)
        rw [show (𝒥).kerTypeRep none g = 1 from rfl, Units.val_one, Matrix.one_mulVec,
          hsmD, map_nsmul, fixed_of_fK hp S hw.1 hw.2 g]
      · change w = (Pi.single (0 : Fin 1) (1 : ZMod I.p) : Fin 1 → ZMod I.p) 0 • w
        rw [Pi.single_eq_same, one_smul]
    -- the type maps into `I_W^{n²}` lift
    have hH1 : ∀ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < (𝒥).t) →
        (∀ Y : (Fin ((𝒥).udim τ) → ZMod I.p) →+ (Fin (S.n * S.n) → QW S),
          (∀ (g : (𝒥).grp) x, Y ((((𝒥).kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
            W9Cogen.piRep (rhoWq hp S) (S.n * S.n) g (Y x)) → Y = 0) ∨
        H1QuotZero (homRep ((𝒥).kerTypeRep τ) (σA 𝒥)) (NS (NF hp S)) ⊥ := by
      intro τ hτ
      by_cases hτA : IsTypeA a τ
      · right
        by_cases hN : ∃ w₀ ∈ NF hp S, w₀ ≠ 0
        · obtain ⟨w₀, hw₀, hne⟩ := hN
          let X₀ : (Fin ((𝒥).udim none) → ZMod I.p) →+ DualA 𝒥 :=
            { toFun := fun x => x 0 • w₀
              map_zero' := by simp
              map_add' := fun x y => by simp [add_smul] }
          have hXinj : Function.Injective X₀ := by
            rw [injective_iff_map_eq_zero]
            intro x hx
            change x 0 • w₀ = 0 at hx
            funext i
            have hi : i = 0 := Subsingleton.elim i 0
            subst hi
            exact (smul_eq_zero.1 hx).resolve_right hne
          have hX : ∀ (g : (𝒥).grp) x, X₀ ((((𝒥).kerTypeRep none g : GL _ _) :
              Matrix _ _ (ZMod I.p)) *ᵥ x) = σA 𝒥 g (X₀ x) := by
            intro g x
            change ((((𝒥).kerTypeRep none g : GL _ _) :
          Matrix (Fin ((𝒥).udim none)) (Fin ((𝒥).udim none)) (ZMod I.p)) *ᵥ x) 0 • w₀ =
              σA 𝒥 g (x 0 • w₀)
            rw [show (𝒥).kerTypeRep none g = 1 from rfl, Units.val_one, Matrix.one_mulVec,
              hsmD, map_nsmul, fixed_of_fK hp S hw₀.1 hw₀.2 g]
          have hrange : NF hp S = X₀.range := by
            ext w
            constructor
            · intro hw
              obtain ⟨c, rfl⟩ := NF_eq hp S w₀ hw₀ hne hw
              exact ⟨Pi.single 0 c, by simp [X₀]⟩
            · rintro ⟨x, rfl⟩
              change x 0 • w₀ ∈ NF hp S
              rw [show x 0 • w₀ = (x 0).val • w₀ by
                conv_lhs => rw [← ZMod.natCast_zmod_val (x 0)]
                exact Nat.cast_smul_eq_nsmul (ZMod I.p) _ w₀]
              exact AddSubgroup.nsmul_mem _ hw₀ _
          rw [hrange]
          exact h1_NS_range ((𝒥).kerTypeRep τ) (σA 𝒥) ((𝒥).kerTypeRep none) X₀ hXinj hX
            (h1_type_pair_om 𝒥 hJ hp ha hom hτA (Or.inl rfl))
        · push Not at hN
          intro c hc _
          refine ⟨0, zero_mem _, fun g => ?_⟩
          have : c g = 0 := AddMonoidHom.ext fun x => hN _ (hc g x)
          rw [this, map_zero, sub_zero, sub_zero]
          exact zero_mem _
      · left
        intro Y hY
        obtain ⟨b, e, rfl, hba⟩ : ∃ b e, τ = some (b, e) ∧ b ≠ a := by
          rcases τ with _ | ⟨b, e⟩
          · exact absurd (Or.inl rfl) hτA
          · exact ⟨b, e, rfl, fun h => hτA (Or.inr ⟨e, by rw [h]⟩)⟩
        have hbt : b < (𝒥).t := hτ _ rfl
        -- the elements acting only through `b` act trivially on `I_W`
        have hfix : ∀ (g : (𝒥).grp) x, Y ((((𝒥).kerTypeRep (some (b, e)) g : GL _ _) :
            Matrix _ _ (ZMod I.p)) *ᵥ x) = Y x := by
          intro g x
          obtain ⟨g', hg', hgg'⟩ := exists_onlyB hJ b g
          rw [← kerTypeRep_congr e hgg', hY]
          have hρ : S.ρ g' = 1 := ρ_eq_one S (hg' a (Ne.symm hba))
          funext k
          change rhoWq hp S g' (Y x k) = Y x k
          induction Y x k using QuotientAddGroup.induction_on with
          | H Z =>
            rw [rhoWq_mk, sqRep_apply', OmData.σ_val, hρ]
            simp
        rcases W7Cogen.kerType_simple (𝒥) hJ (some (b, e)) hτ Y.ker (fun g w hw => by
            rw [AddMonoidHom.mem_ker] at hw ⊢
            rw [hfix, hw]) with h0 | h0
        · obtain ⟨g, v, hv⟩ := kerType_nontrivial hJ hbt e
          refine absurd ?_ hv
          have : Y (((((𝒥).kerTypeRep (some (b, e)) g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v) -
              v) = 0 := by rw [map_sub, hfix, sub_self]
          have h2 : _ ∈ Y.ker := this
          rw [h0, AddSubgroup.mem_bot, sub_eq_zero] at h2
          exact h2
        · exact AddMonoidHom.ext fun x => by
            have : x ∈ Y.ker := by rw [h0]; trivial
            exact this
    -- the image of `R` lies in the socle, spanned by type images
    have hSK : ∀ w ∈ R, ιW hp S w ∈
        AddSubgroup.closure (typeImgs 𝒥 (W9Cogen.piRep (rhoWq hp S) (S.n * S.n))) := by
      intro w hwR
      have hsum : ιW hp S w = ∑ k, Pi.single k (ιW hp S w k) := by
        funext k'
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hsum]
      refine sum_mem fun k _ => ?_
      obtain ⟨v, hv⟩ := sym_eq_typeW hp S (hRR w hwR k)
      refine AddSubgroup.subset_closure ⟨some (a, false), fun u hu => by cases hu; exact ha,
        (AddMonoidHom.single _ k).comp (typeW hp S), fun g x => ?_, v, ?_⟩
      · rw [kerTypeRep_eq_natMat]
        simp only [AddMonoidHom.comp_apply, AddMonoidHom.single_apply]
        rw [typeW_equivariant]
        funext k'
        by_cases hk : k' = k
        · subst hk; simp [W9Cogen.piRep]
        · simp [W9Cogen.piRep, Pi.single_eq_of_ne hk]
      · simp only [AddMonoidHom.comp_apply, AddMonoidHom.single_apply, hv]
        rfl
    have hwR : w ∈ R := fun i => hπ0 w hw i
    exact mem_closure_of_ker 𝒥 hJ (W9Cogen.piRep (rhoWq hp S) (S.n * S.n)) (σA 𝒥) (ιW hp S)
      (ιW_equiv hp S) R (NF hp S) hRinv hNinv hNS hNι hker hNK hH1 hSK w hwR
  · -- the type images are killed
    obtain ⟨τ, hτ, X, hX, x, rfl⟩ := hw
    exact om_hom_fix hp S hJ τ hτ ((π k).comp X) (fun g x' => by
      simp only [AddMonoidHom.comp_apply, hX]
      exact hπA _ g _) x

end GroupIso.W21CogenO
