import GroupIso.ThreeTensor.Alg3.W19KerR.OneK

/-!
# The socle assertion of `tensor:insertion-support` (ii) over `F_p`, one classical factor

The partition `3` of the prime-field socle assertion (`tensor:insertion-support` with the prime-field
descent of `tensor:insertion-support`): for the cover of an explicit central product and three natural or
dual modules `V₁, V₂, V₃` of one factor `G_j`, no nonzero simple submodule of `T/J(T)`
(`T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃`) occurs in degree at most two over `F_p`.

Proof. With `K = K_j` (`|K| = p^f`), `T` is the direct sum of the twisted components
`T_{r,s} = V^{[0]} ⊗_K V^{[r]} ⊗_K V^{[s]}` (`W6Cubic.triMap`), and `J(T)` the sum of their pairing
submodules (`W6Cubic.mem_pairingSub_iff`). A simple submodule `S/J` occurring in degree at most two
is annihilated by every `d ∈ F_p[G]` annihilating the twisted modules of degree at most two over
`K` (`kills_of_occurs`: such a `d` annihilates the prime-field modules of degree at most two,
through `W6Cubic.pairMap`). The `K`-span of the image of `S` in `⊕ T_{r,s}` contains a `K`-simple
submodule over `⊕ J(T_{r,s})`, annihilated by these `d`, which projects isomorphically onto a
simple submodule of some `T_{r,s}/J(T_{r,s})`. By `kdeg_of_kill` it occurs in degree at most two
over `K`, which the defining-field socle assertion (`Classical.tensor_insertion_support` (ii))
excludes.
-/

namespace GroupIso.W19KerR

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W6Cubic GroupIso.W5Cubic
  GroupIso.W9Cubic GroupIso.Deg2 Matrix
open scoped TensorProduct

/-! ### Annihilating the prime-field modules of degree at most two -/

section Kills

variable {cp : CentralProductPres} {j : cp.ι} [Fact (cp.factors[j]).field.p.Prime]
  [Fact (Irreducible (cp.factors[j]).field.toPoly)]
  [CharP (cp.factors[j]).K (cp.factors[j]).field.p]
  (hd : (Cl2.toClForm (cp.factors[j])).derived = (cp.factors[j]).group)

theorem piJ_surj : Function.Surjective (piJ hd) := by
  classical
  intro y
  refine ⟨Pi.mulSingle (M := fun i : cp.ι => ↥(cp.factors[i]).group) j
    ((MulEquiv.subgroupCongr hd.symm).symm y), ?_⟩
  simp [piJ]

/-- The twisted natural or dual action of the cover is `wrep` along `piJ`. -/
theorem wrep_eq_slotTw (b : Bool) (r : ℕ) :
    wrep (Cl2.toClForm (cp.factors[j])) (piJ hd) (some b) r = slotTw hd b r := rfl

/-- `d` annihilates every twisted module of degree at most two over `K`. -/
def KillsW (d : cp.Cover →₀ ZMod (cp.factors[j]).field.p) : Prop :=
  ∀ (o o' : Option Bool) (r r' : ℕ) w,
    gact (fun g => wpair (Cl2.toClForm (cp.factors[j])) (piJ hd) o o' r r' g) (cK d) w = 0

omit [Fact (cp.factors[j]).field.p.Prime] [Fact (Irreducible (cp.factors[j]).field.toPoly)]
  [CharP (cp.factors[j]).K (cp.factors[j]).field.p] in
theorem tmul_single_ne_zero {K : Type} [Field K] (a b : ℕ) (i : Fin a) (i' : Fin b) :
    ((Pi.single i 1 : Fin a → K) ⊗ₜ[K] (Pi.single i' 1 : Fin b → K)) ≠ 0 := by
  intro h0
  have := congrArg (fun t => GroupIso.W5Cubic.mE (F := K) t i i') h0
  simp [GroupIso.W5Cubic.mE_tmul] at this

/-- The coefficients of an element annihilating the trivial line sum to zero. -/
theorem sum_eq_zero_of_killsW {d : cp.Cover →₀ ZMod (cp.factors[j]).field.p}
    (hk : KillsW hd d) : (d.sum fun _ a => a) = 0 := by
  set e₀ : Fin ((none : Option Bool).elim 1 fun _ => (cp.factors[j]).n) → (cp.factors[j]).K :=
    Pi.single ⟨0, Nat.one_pos⟩ 1
  have h := hk none none 0 0 (e₀ ⊗ₜ e₀)
  have h1 : ∀ g, wpair (Cl2.toClForm (cp.factors[j])) (piJ hd) none none 0 0 g (e₀ ⊗ₜ e₀) =
      e₀ ⊗ₜ e₀ := fun g => rfl
  unfold gact at h
  simp only [h1, Finsupp.sum, ← Finset.sum_smul] at h
  have hs := (smul_eq_zero.1 h).resolve_right (tmul_single_ne_zero _ _ _ _)
  unfold cK at hs
  rw [Finset.sum_congr (Finsupp.support_mapRange_of_injective (map_zero _) _
    (FaithfulSMul.algebraMap_injective _ _)) (fun _ _ => rfl)] at hs
  simp only [Finsupp.mapRange_apply, ← map_sum] at hs
  exact (FaithfulSMul.algebraMap_injective (ZMod (cp.factors[j]).field.p) _)
    (hs.trans (map_zero _).symm)

/-- `gact` of `A ⊗ 1` on `w ⊗ e`. -/
theorem gact_tmul_one {K G : Type} [Field K] [Group G] {X Y : Type} [AddCommGroup X]
    [Module K X] [AddCommGroup Y] [Module K Y] (A : Representation K G X) (c : G →₀ K) (w : X)
    (e : Y) : gact (fun g => (A.tprod (1 : Representation K G Y)) g) c (w ⊗ₜ e) =
      gact (fun g => A g) c w ⊗ₜ e := by
  unfold gact
  rw [Finsupp.sum, Finsupp.sum, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun g _ => ?_
  show c g • (A.tprod 1) g (w ⊗ₜ e) = (c g • A g w) ⊗ₜ e
  rw [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.smul_tmul']
  rfl

/-- The line `Fin 1 → K` can be cancelled from `X ⊗ (Fin 1 → K)`. -/
theorem eq_zero_of_tmul_single {K : Type} [Field K] {X : Type} [AddCommGroup X] [Module K X]
    {a : ℕ} (i : Fin a) {w : X} (h : w ⊗ₜ[K] (Pi.single i 1 : Fin a → K) = 0) : w = 0 := by
  let φ : X ⊗[K] (Fin a → K) →ₗ[K] X :=
    TensorProduct.lift ((LinearMap.lsmul K X).flip.compl₂ (LinearMap.proj i))
  have := congrArg φ h
  simpa [φ] using this

/-- **An element annihilating the twisted modules of degree at most two over `K` annihilates the
natural and dual modules over `F_p`.** -/
theorem kills_nat {d : cp.Cover →₀ ZMod (cp.factors[j]).field.p} (hk : KillsW hd d) {b : Bool}
    {X : Type} [AddCommGroup X] [Module (ZMod (cp.factors[j]).field.p) X]
    {ρX : Representation (ZMod (cp.factors[j]).field.p) cp.Cover X}
    (hX : Cited.IsNatFp cp j b ρX) (v : X) : gact (fun g => ρX g) d v = 0 := by
  obtain ⟨eX, heX⟩ := hX
  have hw : ∀ w, gact (fun g => wrep (Cl2.toClForm (cp.factors[j])) (piJ hd) (some b) 0 g)
      (cK d) w = 0 := by
    intro w
    set e₀ : Fin ((none : Option Bool).elim 1 fun _ => (cp.factors[j]).n) → (cp.factors[j]).K :=
      Pi.single ⟨0, Nat.one_pos⟩ 1
    have h := hk (some b) none 0 0 (w ⊗ₜ e₀)
    exact eq_zero_of_tmul_single _ ((gact_tmul_one _ _ _ _).symm.trans h)
  have hequiv : ∀ g x, eX.toAddMonoidHom (ρX g x) =
      resA (F := ZMod (cp.factors[j]).field.p)
        (fun g => wrep (Cl2.toClForm (cp.factors[j])) (piJ hd) (some b) 0 g) g
        (eX.toAddMonoidHom x) := by
    intro g x
    have h := natActD_map_fr hd b 0 g (eX x)
    rw [fv_zero, fv_zero] at h
    simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
    rw [heX]
    exact h
  have h := gact_addHom (fun g => ρX g) (resA (F := ZMod (cp.factors[j]).field.p)
    (fun g => wrep (Cl2.toClForm (cp.factors[j])) (piJ hd) (some b) 0 g)) eX.toAddMonoidHom
    hequiv d v
  rw [gact_cK, hw] at h
  exact eX.map_eq_zero_iff.1 h.symm

/-- **An element annihilating the twisted modules of degree at most two over `K` annihilates the
prime-field tensor products of two natural or dual modules** (through `W6Cubic.pairMap`). -/
theorem kills_pair [Fintype (cp.factors[j]).K] {f : ℕ}
    (hK : Fintype.card (cp.factors[j]).K = (cp.factors[j]).field.p ^ f)
    {d : cp.Cover →₀ ZMod (cp.factors[j]).field.p} (hk : KillsW hd d) {b b' : Bool}
    {X Y : Type} [AddCommGroup X] [Module (ZMod (cp.factors[j]).field.p) X] [AddCommGroup Y]
    [Module (ZMod (cp.factors[j]).field.p) Y]
    {ρX : Representation (ZMod (cp.factors[j]).field.p) cp.Cover X}
    {ρY : Representation (ZMod (cp.factors[j]).field.p) cp.Cover Y}
    (hX : Cited.IsNatFp cp j b ρX) (hY : Cited.IsNatFp cp j b' ρY) (η : X ⊗[ZMod _] Y) :
    gact (fun g => (ρX.tprod ρY) g) d η = 0 := by
  obtain ⟨eX, heX⟩ := hX
  obtain ⟨eY, heY⟩ := hY
  have hτX := twist_slot hd ρX b eX heX
  have hτY := twist_slot hd ρY b' eY heY
  apply (pairMap_bijective (f := f) eX eY hK 0).1
  rw [map_zero]
  funext c
  let Θ : X ⊗[ZMod (cp.factors[j]).field.p] Y →+ _ :=
    (Pi.evalAddMonoidHom (fun _ : Fin f => _) c).comp (pairMap f eX eY 0)
  have hequiv : ∀ g x, Θ ((ρX.tprod ρY) g x) =
      resA (F := ZMod (cp.factors[j]).field.p)
        (fun g => ((slotTw hd b 0).tprod (slotTw hd b' c)) g) g (Θ x) := by
    intro g x
    exact pairMap_equivariant eX eY ρX ρY (fun r => slotTw hd b r) (fun r => slotTw hd b' r)
      (fun r g x => hτX r g x) (fun r g y => hτY r g y) 0 g x c
  have h := gact_addHom (fun g => (ρX.tprod ρY) g) (resA (F := ZMod (cp.factors[j]).field.p)
    (fun g => ((slotTw hd b 0).tprod (slotTw hd b' c)) g)) Θ hequiv d η
  rw [gact_cK] at h
  show Θ (gact (fun g => (ρX.tprod ρY) g) d η) = 0
  rw [← h]
  exact hk (some b) (some b') 0 c (Θ η)

/-- **A type of degree at most two over `F_p` is annihilated by every element annihilating the
twisted modules of degree at most two over `K`.** -/
theorem kills_of_occurs [Fintype (cp.factors[j]).K] {f : ℕ}
    (hK : Fintype.card (cp.factors[j]).K = (cp.factors[j]).field.p ^ f)
    {d : cp.Cover →₀ ZMod (cp.factors[j]).field.p} (hk : KillsW hd d) {W : Type}
    [AddCommGroup W] [Module (ZMod (cp.factors[j]).field.p) W]
    {ρ : Representation (ZMod (cp.factors[j]).field.p) cp.Cover W} {js : List cp.ι}
    (hjs : ∀ i ∈ js, i = j) {S J : Submodule (ZMod (cp.factors[j]).field.p) W}
    (hS : Inv (fun g => ρ g) S) (hocc : Cited.OccursDeg2Fp cp js ρ S J) :
    ∀ x ∈ S, gact (fun g => ρ g) d x ∈ J := by
  by_contra hcon
  push Not at hcon
  have hc : ∃ x ∈ S, gact (fun g => ρ g) d x ∉ J := hcon
  rcases hocc with htriv | ⟨i, hi, b, X, iX, mX, ρX, hX, N'', P'', -, hiso⟩ |
    ⟨i, hi, i', hi', b, b', X, Y, iX, mX, iY, mY, ρX, ρY, hX, hY, N'', P'', -, hiso⟩
  · obtain ⟨x, hx, hcx⟩ := hc
    apply hcx
    have e : gact (fun g => ρ g) d x =
        (d.sum fun g a => a • (ρ g x - x)) + (d.sum fun _ a => a) • x := by
      simp only [gact, Finsupp.sum, Finset.sum_smul, ← Finset.sum_add_distrib, smul_sub,
        sub_add_cancel]
    rw [e, sum_eq_zero_of_killsW hd hk, zero_smul, add_zero]
    exact Submodule.finsuppSum_mem _ _ _ _ fun g _ => J.smul_mem _ (htriv g x hx)
  · obtain rfl := hjs i hi
    obtain ⟨y, -, hy⟩ := gact_sqIso hS hiso d hc
    exact hy (by rw [kills_nat hd hk hX y]; exact P''.zero_mem)
  · obtain rfl := hjs i hi
    obtain rfl := hjs i' hi'
    obtain ⟨y, -, hy⟩ := gact_sqIso hS hiso d hc
    exact hy (by rw [kills_pair hd hK hk hX hY y]; exact P''.zero_mem)

end Kills

/-! ### The socle assertion -/

section Socle

/-- Isomorphisms of subquotients for a surjection of groups. -/
theorem sqIso_of_comp {k H G W W' : Type*} [Field k] [Group H] [Group G] [AddCommGroup W]
    [Module k W] [AddCommGroup W'] [Module k W'] (ρ : Representation k H W)
    (ρ' : Representation k H W') {π : G →* H} (hπ : Function.Surjective π)
    {N P : Submodule k W} {N' P' : Submodule k W'}
    (h : SQIso (fun g => ρ (π g)) N P (fun g => ρ' (π g)) N' P') :
    SQIso (fun h => ρ h) N P (fun h => ρ' h) N' P' := by
  obtain ⟨f, h1, h2, h3, h4⟩ := h
  refine ⟨f, h1, h2, h3, fun h' x hx => ?_⟩
  obtain ⟨g, rfl⟩ := hπ h'
  exact h4 g x hx

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {F : ClForm K n}
  {G : Type} [Group G] {π : G →* F.derived}

/-- A simple subquotient of a twisted module of degree at most two, read along `piOne`, gives
occurrence in degree at most two (`Classical.OccursDeg2`). -/
theorem occ_of_cover (hπ1 : Function.Surjective (piOne F π)) {s₁ s₂ : Option (Fin 1 × ℕ × Bool)}
    {W : Type} [AddCommGroup W] [Module K W]
    {ρT : Representation K (KProd K (fun _ : Fin 1 => n) (fun _ => F)) W} {Z J : Submodule K W}
    {N' P' : Submodule K ((Fin (s₁.elim 1 fun _ => n) → K) ⊗[K] (Fin (s₂.elim 1 fun _ => n) → K))}
    (hsq : SQ (fun g => ((slotRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s₁).tprod
      (slotRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s₂)) (piOne F π g)) N' P')
    (hne : N' ≠ P')
    (hiso : SQIso (fun g => ρT (piOne F π g)) Z J
      (fun g => ((slotRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s₁).tprod
        (slotRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s₂)) (piOne F π g)) N' P') :
    OccursDeg2 (p := p) ρT Z J :=
  ⟨s₁, s₂, N', P', (isSimpleSubquot_iff _ _ _).2 ⟨(sq_comp_iff _ hπ1 N' P').1 hsq, hne⟩,
    sqIso_of_comp _ _ hπ1 hiso⟩

end Socle


/-- **The defining-field socle assertion excludes a simple submodule of `⊕ T_{r,s}/J(T_{r,s})`
annihilated by the prime-field annihilator of the modules of degree at most two** (the last step of
`socle_oneFactor`). -/
theorem comps_socle_contra {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [Fintype K] [CharP K q]
    [Algebra (ZMod q) K] {n f : ℕ} (hK : Fintype.card K = q ^ f) (F : ClForm K n) (hV : F.Valid)
    (hSt : F.Stable) {G : Type} [Group G] {π : G →* F.derived} (hπ : Function.Surjective π)
    (b₁ b₂ b₃ : Bool) {Z : Submodule K (Comps K f n)}
    (hsZ : SQ (fun g => compsA (f := f) (fun r => (oneRep q F (r, b₁)).comp π)
      (fun r => (oneRep q F (r, b₂)).comp π) (fun r => (oneRep q F (r, b₃)).comp π) g) Z
      (compsJ (fun r => (oneRep q F (r, b₁)).comp π) (fun r => (oneRep q F (r, b₂)).comp π)
        (fun r => (oneRep q F (r, b₃)).comp π)))
    (hJZ : compsJ (f := f) (fun r => (oneRep q F (r, b₁)).comp π)
      (fun r => (oneRep q F (r, b₂)).comp π) (fun r => (oneRep q F (r, b₃)).comp π) < Z)
    (hkill : ∀ d : G →₀ ZMod q,
      (∀ (o o' : Option Bool) (r r' : ℕ) w, gact (fun g => wpair F π o o' r r' g) (cK d) w = 0) →
      ∀ z ∈ Z, gact (fun g => compsA (f := f) (fun r => (oneRep q F (r, b₁)).comp π)
        (fun r => (oneRep q F (r, b₂)).comp π) (fun r => (oneRep q F (r, b₃)).comp π) g) (cK d) z ∈
        compsJ (fun r => (oneRep q F (r, b₁)).comp π) (fun r => (oneRep q F (r, b₂)).comp π)
          (fun r => (oneRep q F (r, b₃)).comp π)) : False := by
  set τ₁ : ℕ → Representation K G (Fin n → K) := fun r => (oneRep q F (r, b₁)).comp π
  set τ₂ : ℕ → Representation K G (Fin n → K) := fun r => (oneRep q F (r, b₂)).comp π
  set τ₃ : ℕ → Representation K G (Fin n → K) := fun r => (oneRep q F (r, b₃)).comp π
  -- a component on which `Z` is not in the pairing submodule
  obtain ⟨rs, hrs⟩ : ∃ rs : Fin f × Fin f,
      ¬∀ z ∈ Z, z rs ∈ pairingSub (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2) := by
    by_contra h
    push Not at h
    exact (ne_of_gt hJZ) (le_antisymm (fun z hz rs' _ => h rs' z hz) hJZ.le)
  set σ := cubeRep (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2) with hσ
  set Jr := pairingSub (τ₁ 0) (τ₂ rs.1) (τ₃ rs.2) with hJr
  set πr := LinearMap.proj (R := K) (φ := fun _ : Fin f × Fin f => Tgt K n) rs
  have hπr : ∀ g z, πr (compsA τ₁ τ₂ τ₃ g z) = σ g (πr z) := fun g z => rfl
  have hJrinv : Inv (fun g => σ g) Jr := pairingSub_inv _ _ _
  set Z' := Z.map πr ⊔ Jr
  have hiso : SQIso (fun g => compsA τ₁ τ₂ τ₃ g) Z (compsJ τ₁ τ₂ τ₃) (fun g => σ g) Z' Jr := by
    refine ⟨πr, fun z hz => Submodule.mem_sup_left ⟨z, hz, rfl⟩, fun z hz => ⟨fun h => ?_,
      fun h => h rs (Set.mem_univ _)⟩, fun y hy => ?_, fun g z _ => by
        rw [hπr, sub_self]; exact Submodule.zero_mem _⟩
    · let X : Submodule K (Comps K f n) := Z ⊓ Jr.comap πr
      have hX : Inv (fun g => compsA τ₁ τ₂ τ₃ g) X := fun g z hz =>
        ⟨hsZ.invN g z hz.1, show πr _ ∈ Jr by rw [hπr]; exact hJrinv g _ hz.2⟩
      rcases hsZ.simple X (le_inf hJZ.le fun z hz => hz rs (Set.mem_univ _)) inf_le_left hX
        with hXJ | hXZ
      · exact hXJ ▸ (⟨hz, h⟩ : z ∈ X)
      · exact absurd (fun z hz => (hXZ ▸ hz : z ∈ X).2) hrs
    · obtain ⟨_, ⟨z, hz, rfl⟩, j', hj', rfl⟩ := Submodule.mem_sup.1 hy
      exact ⟨z, hz, by rw [show πr z - (πr z + j') = -j' by abel]; exact Jr.neg_mem hj'⟩
  have hZ'inv : Inv (fun g => σ g) Z' := (inv_map πr hπr hsZ.invN).sup hJrinv
  have hsZ' : SQ (fun g => σ g) Z' Jr := hsZ.of_sqIso hiso le_sup_right hZ'inv hJrinv
  have hneZ' : Z' ≠ Jr := ne_of_sqIso hsZ (ne_of_gt hJZ) hiso
  have hkillZ' : ∀ d : G →₀ ZMod q,
      (∀ (o o' : Option Bool) (r r' : ℕ) w,
        gact (fun g => wpair (F) π o o' r r' g) (cK d) w = 0) →
      ∀ x ∈ Z', gact (fun g => σ g) (cK d) x ∈ Jr := by
    intro d hk x hx
    obtain ⟨_, ⟨z, hz, rfl⟩, j', hj', rfl⟩ := Submodule.mem_sup.1 hx
    rw [← gactL_apply, map_add, gactL_apply, gactL_apply]
    refine Jr.add_mem ?_ (gact_mem hJrinv _ hj')
    have e : gact (fun g => σ g) (cK d) (πr z) =
        πr (gact (fun g => compsA τ₁ τ₂ τ₃ g) (cK d) z) := by
      rw [map_gact]
      rfl
    rw [e]
    exact hkill d hk z hz rs (Set.mem_univ _)
  -- degree at most two over `K`
  obtain ⟨o, o', r₀, r₀', N', P', hsq, hne', hiso'⟩ :=
    kdeg_of_kill (F) π hK σ hsZ' hneZ' hkillZ'
  -- the defining-field socle assertion
  set Fm : ∀ _ : Fin 1, ClForm K n := fun _ => F
  set t₁ : Slot 1 := ((0 : Fin 1), 0, b₁)
  set t₂ : Slot 1 := ((0 : Fin 1), (rs.1 : ℕ), b₂)
  set t₃ : Slot 1 := ((0 : Fin 1), (rs.2 : ℕ), b₃)
  set ρT := cubeRep (sRep (ns := fun _ : Fin 1 => n) (Fm := Fm) q t₁)
    (sRep (ns := fun _ : Fin 1 => n) (Fm := Fm) q t₂)
    (sRep (ns := fun _ : Fin 1 => n) (Fm := Fm) q t₃)
  have hF : KProd.InRange Fm 64 32 := fun _ =>
    ⟨hV, hSt.1, hSt.2⟩
  have hπ1 : Function.Surjective (piOne (F) π) :=
    piOne_surjective _ hπ
  have hev : Function.Surjective (Pi.evalMonoidHom
      (fun _ : Fin 1 => (F).derived) 0) :=
    fun a => ⟨fun _ => a, rfl⟩
  have hJeq : Jr = pairingSub (sRep (ns := fun _ : Fin 1 => n) (Fm := Fm) q t₁)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := Fm) q t₂)
      (sRep (ns := fun _ : Fin 1 => n) (Fm := Fm) q t₃) := by
    rw [hJr]
    show pairingSub ((oneRep q (F) (0, b₁)).comp π)
      ((oneRep q (F) (rs.1, b₂)).comp π)
      ((oneRep q (F) (rs.2, b₃)).comp π) = _
    rw [pairingSub_comp_surj π hπ]
    exact (pairingSub_comp_surj _ hev _ _ _).symm
  have hins := tensor_insertion_support (p := q) hF t₁ t₂ t₃
  have hsK : IsSimpleSubquot ρT Z' Jr := (isSimpleSubquot_iff ρT Z' Jr).2
    ⟨(sq_comp_iff ρT hπ1 Z' Jr).1 hsZ', hneZ'⟩
  rw [hJeq] at hsK
  apply hins.2.2 Z' hsK
  rw [← hJeq]
  cases o with
  | none =>
    cases o' with
    | none => exact occ_of_cover (s₁ := none) (s₂ := none) hπ1 hsq hne' hiso'
    | some b' =>
      exact occ_of_cover (s₁ := none) (s₂ := some ((0 : Fin 1), r₀', b')) hπ1 hsq hne' hiso'
  | some b =>
    cases o' with
    | none =>
      exact occ_of_cover (s₁ := some ((0 : Fin 1), r₀, b)) (s₂ := none) hπ1 hsq hne' hiso'
    | some b' =>
      exact occ_of_cover (s₁ := some ((0 : Fin 1), r₀, b)) (s₂ := some ((0 : Fin 1), r₀', b'))
        hπ1 hsq hne' hiso'

set_option maxHeartbeats 3200000 in
/-- **The socle assertion of `tensor:insertion-support` (ii) over `F_p`, three positions on one
factor** (`tensor:insertion-support` with the prime-field descent of `tensor:insertion-support`). For the cover
of a valid explicit central product in the stable range and natural or dual modules `V₁, V₂, V₃`
of one factor `G_j`, no nonzero simple submodule `S/J(T)` of `T/J(T)` occurs in degree at most two
over `F_p`. -/
theorem socle_oneFactor {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} (hcp : cp.Valid p)
    (hst : ∀ F ∈ cp.factors, F.Stable) {V₁ V₂ V₃ : Type}
    [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
    [AddCommGroup V₃] [Module (ZMod p) V₃]
    {ρ₁ : Representation (ZMod p) cp.Cover V₁} {ρ₂ : Representation (ZMod p) cp.Cover V₂}
    {ρ₃ : Representation (ZMod p) cp.Cover V₃}
    {j : cp.ι} {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp j b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp j b₂ ρ₂) (h₃ : Cited.IsNatFp cp j b₃ ρ₃)
    (S : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)))
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) S (pairingSub ρ₁ ρ₂ ρ₃))
    (hne : S ≠ pairingSub ρ₁ ρ₂ ρ₃) :
    ¬Cited.OccursDeg2Fp cp [j, j, j] (cubeRep ρ₁ ρ₂ ρ₃) S (pairingSub ρ₁ ρ₂ ρ₃) := by
  classical
  intro hocc
  obtain ⟨hFv, hFp⟩ := hcp.factors _ (List.getElem_mem j.2)
  have hSt := hst _ (List.getElem_mem j.2)
  subst hFp
  have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
  have : CharP (cp.factors[j]).K (cp.factors[j]).field.p := Cl2.charP_K
  let _ : Fintype (cp.factors[j]).K := Cl2.fintypeK hFv.field
  have hd := Cl2.toClForm_derived hFv.field hFv.form
  have hK : Fintype.card (cp.factors[j]).K =
      (cp.factors[j]).field.p ^ (cp.factors[j]).field.deg := Cl2.card_K hFv.field
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  obtain ⟨e₃, he₃⟩ := h₃
  set τ₁ : ℕ → Representation (cp.factors[j]).K cp.Cover
      (Fin (cp.factors[j]).n → (cp.factors[j]).K) :=
    fun r => (oneRep (cp.factors[j]).field.p (Cl2.toClForm (cp.factors[j])) (r, b₁)).comp
      (piJ hd)
  set τ₂ : ℕ → Representation (cp.factors[j]).K cp.Cover
      (Fin (cp.factors[j]).n → (cp.factors[j]).K) :=
    fun r => (oneRep (cp.factors[j]).field.p (Cl2.toClForm (cp.factors[j])) (r, b₂)).comp
      (piJ hd)
  set τ₃ : ℕ → Representation (cp.factors[j]).K cp.Cover
      (Fin (cp.factors[j]).n → (cp.factors[j]).K) :=
    fun r => (oneRep (cp.factors[j]).field.p (Cl2.toClForm (cp.factors[j])) (r, b₃)).comp
      (piJ hd)
  have hτ : TwistOK e₁ e₂ e₃ ρ₁ ρ₂ ρ₃ τ₁ τ₂ τ₃ :=
    ⟨twist_slot hd ρ₁ b₁ e₁ he₁, twist_slot hd ρ₂ b₂ e₂ he₂, twist_slot hd ρ₃ b₃ e₃ he₃⟩
  have : Finite (Tgt (cp.factors[j]).K (cp.factors[j]).n) :=
    Module.finite_of_finite (cp.factors[j]).K
  have : Finite (Comps (cp.factors[j]).K (cp.factors[j]).field.deg (cp.factors[j]).n) := Pi.finite
  have : FiniteDimensional (cp.factors[j]).K
      (Comps (cp.factors[j]).K (cp.factors[j]).field.deg (cp.factors[j]).n) :=
    Module.Finite.of_finite
  -- the twisted decomposition
  let Φa : V₁ ⊗[ZMod (cp.factors[j]).field.p] (V₂ ⊗[ZMod (cp.factors[j]).field.p] V₃) ≃+
      Comps (cp.factors[j]).K (cp.factors[j]).field.deg (cp.factors[j]).n :=
    AddEquiv.ofBijective (triMap (cp.factors[j]).field.deg e₁ e₂ e₃) (triMap_bijective e₁ e₂ e₃ hK)
  let Φ : V₁ ⊗[ZMod (cp.factors[j]).field.p] (V₂ ⊗[ZMod (cp.factors[j]).field.p] V₃)
      ≃ₗ[ZMod (cp.factors[j]).field.p]
      Comps (cp.factors[j]).K (cp.factors[j]).field.deg (cp.factors[j]).n :=
    Φa.toLinearEquiv fun r x => addHom_zmod_smul Φa.toAddMonoidHom r x
  have hΦ : ∀ t, Φ t = triMap (cp.factors[j]).field.deg e₁ e₂ e₃ t := fun t => rfl
  have hΦe : ∀ g t, Φ (cubeRep ρ₁ ρ₂ ρ₃ g t) =
      resA (F := ZMod (cp.factors[j]).field.p) (fun g => compsA τ₁ τ₂ τ₃ g) g (Φ t) := by
    intro g t
    funext rs
    rw [hΦ, resA_apply, hΦ]
    exact triMap_equivariant hτ g t rs.1 rs.2
  have hΦJ : ∀ t, Φ t ∈ compsJ τ₁ τ₂ τ₃ ↔ t ∈ pairingSub ρ₁ ρ₂ ρ₃ := by
    intro t
    rw [mem_pairingSub_iff hK hτ]
    exact ⟨fun h r s => h (r, s) (Set.mem_univ _), fun h rs _ => h rs.1 rs.2⟩
  -- the annihilating elements
  have hkillS : ∀ d, KillsW hd d → ∀ x ∈ S, gact (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) d x ∈
      pairingSub ρ₁ ρ₂ ρ₃ := fun d hk =>
    kills_of_occurs hd hK hk (by simp) hs.invN hocc
  have hkillΦ : ∀ d, KillsW hd d → ∀ x ∈ S,
      gact (fun g => compsA τ₁ τ₂ τ₃ g) (cK d) (Φ x) ∈ compsJ τ₁ τ₂ τ₃ := by
    intro d hk x hx
    rw [← gact_cK]
    have h : gact (resA (F := ZMod (cp.factors[j]).field.p) (fun g => compsA τ₁ τ₂ τ₃ g)) d (Φ x) =
        Φ (gact (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) d x) :=
      gact_addHom (fun g => cubeRep ρ₁ ρ₂ ρ₃ g)
        (resA (F := ZMod (cp.factors[j]).field.p) (fun g => compsA τ₁ τ₂ τ₃ g)) Φ.toAddMonoidHom
        (fun g t => hΦe g t) d x
    rw [h, hΦJ]
    exact hkillS d hk x hx
  -- the `(cp.factors[j]).K`-span of the image of `S`
  set Sh : Submodule (cp.factors[j]).K
      (Comps (cp.factors[j]).K (cp.factors[j]).field.deg (cp.factors[j]).n) :=
    Submodule.span (cp.factors[j]).K (Φ '' (S : Set _)) with hSh
  have hShinv : Inv (fun g => compsA τ₁ τ₂ τ₃ g) Sh := by
    intro g y hy
    refine Submodule.span_induction (p := fun y _ => compsA τ₁ τ₂ τ₃ g y ∈ Sh) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, hx, rfl⟩
      have := hΦe g x
      rw [resA_apply] at this
      rw [← this]
      exact Submodule.subset_span ⟨_, hs.invN g x hx, rfl⟩
    · simp
    · intro a b _ _ ha hb
      rw [map_add]; exact Sh.add_mem ha hb
    · intro c a _ ha
      rw [map_smul]; exact Sh.smul_mem c ha
  have hShkill : ∀ d, KillsW hd d → ∀ y ∈ Sh,
      gact (fun g => compsA τ₁ τ₂ τ₃ g) (cK d) y ∈ compsJ τ₁ τ₂ τ₃ := by
    intro d hk y hy
    rw [← gactL_apply]
    refine Submodule.span_induction
      (p := fun y _ => gactL (fun g => compsA τ₁ τ₂ τ₃ g) (cK d) y ∈ compsJ τ₁ τ₂ τ₃)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨x, hx, rfl⟩
      rw [gactL_apply]
      exact hkillΦ d hk x hx
    · simp
    · intro a b _ _ ha hb
      rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha
      rw [map_smul]; exact Submodule.smul_mem _ c ha
  have hJSh : compsJ τ₁ τ₂ τ₃ ≤ Sh := by
    intro z hz
    obtain ⟨x, rfl⟩ := Φ.surjective z
    exact Submodule.subset_span ⟨x, hs.le ((hΦJ x).1 hz), rfl⟩
  have hlt : compsJ τ₁ τ₂ τ₃ < Sh := by
    refine lt_of_le_of_ne hJSh fun h => ?_
    obtain ⟨x, hxS, hxJ⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hs.le (Ne.symm hne))
    have : Φ x ∈ compsJ τ₁ τ₂ τ₃ := h ▸ Submodule.subset_span ⟨x, hxS, rfl⟩
    exact hxJ ((hΦJ x).1 this)
  obtain ⟨Z, hJZ, hZSh, hsZ⟩ := exists_sq_above (A := fun g => compsA τ₁ τ₂ τ₃ g)
    compsJ_inv hShinv hlt
  exact comps_socle_contra (Z := Z) hK (Cl2.toClForm (cp.factors[j]))
    (Cl2.toClForm_valid hFv.field hFv.form) (Cl2.toClForm_stable hFv.field hFv.form hSt)
    (π := piJ hd) (piJ_surj hd) b₁ b₂ b₃ hsZ hJZ fun d hk z hz => hShkill d hk z (hZSh hz)

end GroupIso.W19KerR
