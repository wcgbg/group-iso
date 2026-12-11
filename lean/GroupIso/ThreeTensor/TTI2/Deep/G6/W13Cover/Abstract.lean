import GroupIso.ThreeTensor.TTI2.Deep.G5.FpIrred
import GroupIso.Deg2.R2b.StructMain

/-!
# Two runs of `thm:large-component` see the same large local component

Supporting lemmas for `GroupIso.W11Deep.g6_cover` (`tensor:pairing-map-its-parameters`), in the abstract
vocabulary of `thm:large-component`:

* `qs_range`: if `A/K` is quasisimple and `φ : A → P` has kernel `K`, its image is quasisimple.
* `match_core` (uniqueness of the large local component, `matrix:local-structural-input-its-construction`): let a block group
  `P` be the image of a stabiliser `Stab` under a surjection `ψ` with kernel `Kr`, and let
  `Ŝ ⊴ Stab` contain `Kr`, with `Ŝ/Kr` quasisimple of index at most `B`. Any quasisimple
  `S₀ ⊴ P` with `|S₀/Z(S₀)| > B` is the image of `Ŝ`, and `|(Ŝ/Kr)/Z| = |S₀/Z(S₀)|`.
* `local_irred`: a local classical component `S` of a block `V = F_p^n` with one copy of its
  natural module (`V ≅ X`) and `|S/Z(S)| > p^{C D}`, `D ≥ n`, `C ≥ 68`, has natural dimension
  above `C` and acts irreducibly on `V` over `F_p` (`W7Deep.fp_irreducible`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W13Cover

open Matrix Module
open GroupIso.MatrixGroup

/-! ### Quasisimple images -/

theorem qs_range {G P : Type*} [Group G] [Group P] {A K : Subgroup G} (φ : A →* P)
    (hker : ∀ q : A, φ q = 1 ↔ (q : G) ∈ K) (h : IsQuasisimpleMod A K) :
    IsQuasisimple φ.range := by
  obtain ⟨-, hN, hq⟩ := h
  have hk : K.subgroupOf A = φ.ker := by
    ext q; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, hker]
  exact LC.isQuasisimple_of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivRange φ)) hq

/-! ### Uniqueness of the large local component -/

/-- **The large local component is seen by every run** (`matrix:local-structural-input-its-construction`). -/
theorem match_core {G P : Type*} [Group G] [Group P] [Finite P] {Stab Sh Kr : Subgroup G}
    (ψ : Stab →* P) (hψs : Function.Surjective ψ) (hker : ∀ g : Stab, ψ g = 1 ↔ (g : G) ∈ Kr)
    (hSh : Sh ≤ Stab) (hn : (Sh.subgroupOf Stab).Normal) (hq : IsQuasisimpleMod Sh Kr) {B : ℕ}
    (hidx : Sh.relIndex Stab ≤ B) (S0 : Subgroup P) [S0.Normal] (hS0 : IsQuasisimple S0)
    (hbig : B < Nat.card (S0 ⧸ Subgroup.center S0)) :
    (ψ.comp (Subgroup.inclusion hSh)).range = S0 ∧
      centralQuotCard Sh Kr = Nat.card (S0 ⧸ Subgroup.center S0) := by
  set φ := ψ.comp (Subgroup.inclusion hSh) with hφ
  have hker' : ∀ q : Sh, φ q = 1 ↔ (q : G) ∈ Kr := fun q => hker _
  have hrange : φ.range = (Sh.subgroupOf Stab).map ψ := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨Subgroup.inclusion hSh q, by simp [Subgroup.mem_subgroupOf], rfl⟩
    · rintro ⟨g, hg, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  have hnorm : φ.range.Normal := by
    rw [hrange]; exact Subgroup.Normal.map hn ψ hψs
  have hidx' : φ.range.index ≤ B := by
    rw [hrange]
    rw [Subgroup.index_map_eq _ hψs fun g hg => ?_]
    · exact hidx
    · rw [Subgroup.mem_subgroupOf]
      exact hq.1 ((hker g).1 hg)
  have hq' := qs_range φ hker' hq
  have heq := large_component_unique φ.range S0 hq' hS0 hidx' hbig
  refine ⟨heq.symm, ?_⟩
  rw [GroupIso.Deg2.R2bStruct.centralQuotCard_eq_range φ hker', ← heq]

/-! ### The local classical component of a block with one copy -/

section Local

variable {p n : ℕ} [Fact p.Prime]

/-- The lift of the first copy of explicit coordinates, `y ↦ Σ_k y_k w_{0,k}`. -/
noncomputable def lift0 (w : List (List FVec)) : Vec p (coordN w) →ₗ[ZMod p] Vec p n :=
  LC.liftL (fun k : Fin (coordN w) => coordVec (p := p) (d := n) w 0 k)

theorem lift0_apply (w : List (List FVec)) (y : Vec p (coordN w)) :
    lift0 (p := p) (n := n) w y = ∑ k, y k • coordVec (p := p) (d := n) w 0 k :=
  LC.liftL_apply _ _

/-- The action on the first copy: `CoordRep` makes `lift0` equivariant modulo `L`. -/
theorem lift0_comm {L : Submodule (ZMod p) (Vec p n)} {A : Subgroup (GLin (ZMod p) (Vec p n))}
    {w : List (List FVec)} (hM : 0 < coordM w)
    {x : A →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)} (hx : CoordRep L A w x) (q : A)
    (y : Vec p (coordN w)) :
    lift0 (p := p) (n := n) w (x q *ᵥ y) -
      ((q : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) (lift0 w y) ∈ L := by
  rw [lift0_apply, lift0_apply, GroupIso.Deg2.R2bStruct.sum_mulVec_smul]
  exact Submodule.neg_mem _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hx q 0 hM k))

theorem blockKer_bot_top {Hk : Subgroup (GLin (ZMod p) (Vec p n))} {q : GLin (ZMod p) (Vec p n)}
    (hq : q ∈ Hk) (h1 : ∀ v, (q : Vec p n →ₗ[ZMod p] Vec p n) v = v) : q ∈ blockKer Hk ⊥ ⊤ := by
  have hid : (q : Vec p n →ₗ[ZMod p] Vec p n) = LinearMap.id := LinearMap.ext h1
  refine ⟨hq, ?_, ?_, fun u _ => ?_⟩
  · rw [hid, Submodule.map_id]
  · rw [Submodule.map_bot]
  · rw [h1, sub_self]; exact Submodule.zero_mem _

theorem mem_blockKer_bot_top {Hk : Subgroup (GLin (ZMod p) (Vec p n))}
    {q : GLin (ZMod p) (Vec p n)} (hq : q ∈ blockKer Hk ⊥ ⊤) :
    ∀ v, (q : Vec p n →ₗ[ZMod p] Vec p n) v = v := fun v => by
  have := hq.2.2.2 v trivial
  rw [Submodule.mem_bot, sub_eq_zero] at this
  exact this

variable {Hk S : Subgroup (GLin (ZMod p) (Vec p n))} {w : List (List FVec)}

/-- With one copy, `lift0` is an isomorphism `X ≅ F_p^n`. -/
theorem lift0_bijective (hco : CoordsOK (p := p) (d := n) ⊥ ⊤ n w) (hM : coordM w = 1) :
    Function.Bijective (lift0 (p := p) (n := n) w) := by
  have hN : coordN w = n := by have := hco.card; rw [hM, one_mul] at this; exact this
  have hb : LC.BasOK (p := p) (d := n) ⊥ ⊤ (LCLink.allCoord (p := p) (d := n) w) :=
    LCLink.allCoord_basOK hco bot_le (by rw [finrank_top, finrank_bot, finrank_fin_fun]; rfl)
  have hinj : Function.Injective (lift0 (p := p) (n := n) w) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker] at hy
    have := LCLink.copy0_indep hb (by omega) y
      (by rw [← lift0_apply, hy]; exact Submodule.zero_mem _)
    rw [this]; exact Submodule.zero_mem _
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [finrank_fin_fun, finrank_fin_fun, hN]

/-- **A local classical component with one copy acts irreducibly** (`matrix:local-structural-input-its-construction`, `thm:large-component`:
the natural modules are absolutely irreducible). Let `S ≤ H_k ≤ GL(F_p^n)` act on
`F_p^n ≅ X` (one copy) through the natural module `X` of a classical group, with
`|S/Z(S)| > p^{C D}`, `n ≤ D`, `C ≥ 68`. Then the natural dimension exceeds `C`, and every
`S`-invariant subspace of `F_p^n` is `0` or everything. -/
theorem local_irred (hSH : S ≤ Hk) (hco : CoordsOK (p := p) (d := n) ⊥ ⊤ n w)
    (hM : coordM w = 1)
    (hcls : ConstituentIs ⊥ S (blockKer Hk ⊥ ⊤) w (fun ρ => IsClassicalNatural 0 0 ρ))
    {C D : ℕ} (hC : 68 ≤ C) (hD : n ≤ D)
    (hbig : p ^ (C * D) < centralQuotCard S (blockKer Hk ⊥ ⊤))
    (W : Submodule (ZMod p) (Vec p n))
    (hW : ∀ q ∈ S, ∀ v ∈ W, ((q : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) v ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  classical
  have hN : coordN w = n := by have := hco.card; rw [hM, one_mul] at this; exact this
  set γ := lift0 (p := p) (n := n) w with hγ
  have hγb := lift0_bijective hco hM
  let γe : Vec p (coordN w) ≃ₗ[ZMod p] Vec p n := LinearEquiv.ofBijective γ hγb
  obtain ⟨x, hx, hNrm, ρ0, hρ0, hcl⟩ := hcls
  -- `x` is the action through `γ`
  have hxγ : ∀ (q : S) y, γ (x q *ᵥ y) =
      ((q : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) (γ y) := by
    intro q y
    have := lift0_comm (n := n) (by omega) hx q y
    rwa [Submodule.mem_bot, sub_eq_zero] at this
  obtain ⟨K, fK, fiK, aK, a, e0, T, hT, h1, h2⟩ := hcl
  -- `ρ0` is injective
  have hρinj : Function.Injective ρ0 := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro s hs
    induction s using QuotientGroup.induction_on with
    | H q =>
      rw [MonoidHom.mem_ker, hρ0] at hs
      have hx1 : x q = 1 := by
        have := congrArg LinearMap.toMatrix' hs
        simpa using this
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
      refine blockKer_bot_top (hSH q.2) fun v => ?_
      obtain ⟨y, rfl⟩ := hγb.2 v
      rw [← hxγ, hx1, one_mulVec]
  -- the image of `S` in `T`
  have hg : ∀ s, ∃ g : T, ∀ y, e0 (ρ0 s (e0.symm y)) =
      ((g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ y :=
    fun s => by obtain ⟨g, hgT, hgy⟩ := h1 s; exact ⟨⟨g, hgT⟩, hgy⟩
  choose gs hgs using hg
  have hgsinj : Function.Injective gs := by
    intro s s' hss
    apply hρinj
    refine LinearMap.ext fun z => e0.injective ?_
    have h := hgs s (e0 z)
    have h' := hgs s' (e0 z)
    rw [LinearEquiv.symm_apply_apply] at h h'
    rw [h, h', hss]
  -- sizes
  have hfinK : Module.Finite (ZMod p) K := Module.Finite.of_finite
  have hdim : n = a * finrank (ZMod p) K := by
    have := e0.finrank_eq
    rw [finrank_fin_fun, hN, Module.finrank_pi_fintype] at this
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
  have hcardK : Nat.card K = p ^ finrank (ZMod p) K := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hcard1 : centralQuotCard S (blockKer Hk ⊥ ⊤) ≤
      Nat.card (S ⧸ (blockKer Hk ⊥ ⊤).subgroupOf S) := by
    unfold centralQuotCard
    rw [dite_eq_left_of_eq_true (eq_true hNrm)]
    have : Finite (S ⧸ (blockKer Hk ⊥ ⊤).subgroupOf S) :=
      Finite.of_injective _ hgsinj
    exact Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
  have hcard2 : Nat.card (S ⧸ (blockKer Hk ⊥ ⊤).subgroupOf S) ≤ Nat.card T :=
    Nat.card_le_card_of_injective _ hgsinj
  have hcard3 : Nat.card T ≤ Nat.card (Matrix (Fin a) (Fin a) K) := by
    refine Nat.card_le_card_of_injective (fun g : T => ((g : GL (Fin a) K) : Matrix _ _ K)) ?_
    intro g g' h
    exact Subtype.ext (Units.ext h)
  have hcard4 : Nat.card (Matrix (Fin a) (Fin a) K) = p ^ (finrank (ZMod p) K * a * a) := by
    show Nat.card (Fin a → Fin a → K) = _
    rw [Nat.card_fun, Nat.card_fun, hcardK, Nat.card_eq_fintype_card, Fintype.card_fin,
      ← pow_mul, ← pow_mul, mul_assoc]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlt : C * D < finrank (ZMod p) K * a * a := by
    have := lt_of_lt_of_le hbig (hcard1.trans (hcard2.trans (hcard3.trans hcard4.le)))
    exact (Nat.pow_lt_pow_iff_right (by omega)).1 this
  have ha : C < a := by
    by_contra hle
    push Not at hle
    have h1' : finrank (ZMod p) K * a * a ≤ C * D := by
      calc finrank (ZMod p) K * a * a ≤ finrank (ZMod p) K * a * C :=
            Nat.mul_le_mul_left _ hle
        _ = C * (a * finrank (ZMod p) K) := by ring
        _ ≤ C * D := Nat.mul_le_mul_left _ (hdim ▸ hD)
    omega
  -- the invariant subspace in natural coordinates
  set W' : Submodule (ZMod p) (Fin a → K) := (W.comap γe.toLinearMap).map e0.toLinearMap
  have hinv : W7Deep.InvT (p := p) T W' := by
    intro g hgT v hv
    obtain ⟨z, hz, rfl⟩ := hv
    obtain ⟨s, hs⟩ := h2 g hgT
    induction s using QuotientGroup.induction_on with
    | H q =>
      have e1 := hs (e0 z)
      rw [LinearEquiv.symm_apply_apply, hρ0, Matrix.toLin'_apply] at e1
      refine ⟨x q *ᵥ z, ?_, ?_⟩
      · show γe (x q *ᵥ z) ∈ W
        show γ (x q *ᵥ z) ∈ W
        rw [hxγ]
        exact hW q q.2 _ hz
      · exact e1
  rcases W7Deep.fp_irreducible (by omega) hT W' hinv with h | h
  · left
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨z, rfl⟩ := γe.surjective v
    have hz : e0 z ∈ W' := ⟨z, hv, rfl⟩
    rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hz
    rw [hz, map_zero]; exact Submodule.zero_mem _
  · right
    rw [eq_top_iff]
    intro v _
    obtain ⟨z, rfl⟩ := γe.surjective v
    have hz : e0 z ∈ W' := h ▸ Submodule.mem_top
    obtain ⟨z', hz', he⟩ := hz
    rw [e0.injective he] at hz'
    exact hz'

end Local

/-! ### The classical constituent of a block isomorphic to a local block -/

section Transfer

variable {p d n : ℕ} [Fact p.Prime]

/-- `finrank (L ⊔ range ι) = finrank L + n` for an injective `ι` meeting `L` trivially. -/
theorem finrank_sup_range {L : Submodule (ZMod p) (Vec p d)} (ι : Vec p n →ₗ[ZMod p] Vec p d)
    (hι : Function.Injective ι) (hUL : LinearMap.range ι ⊓ L = ⊥) :
    finrank (ZMod p) ↥(L ⊔ LinearMap.range ι) = finrank (ZMod p) L + n := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq L (LinearMap.range ι)
  rw [inf_comm, hUL, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hι,
    finrank_fin_fun] at h
  exact h

/-- **The classical constituent of the joint block** (`matrix:local-structural-input-its-construction`, `thm:large-component`): if the
block `U'/L` of a stabiliser is isomorphic, through `ι` and `ψ`, to `F_p^n` with the action of
`H_k`, the local component `Ŝ` of the block maps onto a local component `S₀ ≤ H_k` acting
irreducibly on `F_p^n` through the natural module of a classical group (one copy), then the
standard constituent of `Ŝ` is a single copy of a natural module of a classical group. -/
theorem classical_transfer {G : Subgroup (GLin (ZMod p) (Vec p d))}
    {L U' : Submodule (ZMod p) (Vec p d)} (hn : 0 < n) (ι : Vec p n →ₗ[ZMod p] Vec p d)
    (hι : Function.Injective ι) (hUL : LinearMap.range ι ⊓ L = ⊥)
    (hLU : L ⊔ LinearMap.range ι = U')
    (hLinv : ∀ g ∈ stabSub G U', ∀ l ∈ L, ((g : GLin (ZMod p) (Vec p d)) :
      Vec p d →ₗ[ZMod p] Vec p d) l ∈ L)
    {Hk : Subgroup (GLin (ZMod p) (Vec p n))} (ψ : stabSub G U' →* Hk)
    (hψ : ∀ (g : stabSub G U') v, ((g : GLin (ZMod p) (Vec p d)) :
      Vec p d →ₗ[ZMod p] Vec p d) (ι v) =
        ι ((((ψ g : Hk) : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) v))
    (hker : ∀ g : stabSub G U', ψ g = 1 ↔ (g : GLin (ZMod p) (Vec p d)) ∈ blockKer G L U')
    {Sh : Subgroup (GLin (ZMod p) (Vec p d))} (hSh : Sh ≤ stabSub G U')
    {w : List (List FVec)} (hco : CoordsOK L U' n w)
    {S0 : Subgroup (GLin (ZMod p) (Vec p n))} (hS0 : S0 ≤ Hk)
    (hrange : (ψ.comp (Subgroup.inclusion hSh)).range = (Subgroup.inclusion hS0).range)
    (hirr0 : ∀ W : Submodule (ZMod p) (Vec p n), (∀ q ∈ S0, ∀ v ∈ W,
      ((q : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) v ∈ W) → W = ⊥ ∨ W = ⊤)
    {w0 : List (List FVec)} (hco0 : CoordsOK (p := p) (d := n) ⊥ ⊤ n w0) (hM0 : coordM w0 = 1)
    (hcls0 : ConstituentIs ⊥ S0 (blockKer Hk ⊥ ⊤) w0 (fun ρ => IsClassicalNatural 0 0 ρ))
    (hstd : ConstituentIs L Sh (blockKer G L U') w (fun ρ => IsStandardModule ρ)) :
    coordM w = 1 ∧ ConstituentIs L Sh (blockKer G L U') w (fun ρ => IsClassicalNatural 0 0 ρ) := by
  classical
  have hLU' : L ≤ U' := hLU ▸ le_sup_left
  have hdimU : finrank (ZMod p) U' = finrank (ZMod p) L + n := by
    rw [← hLU]; exact finrank_sup_range ι hι hUL
  have hb : LC.BasOK L U' (LCLink.allCoord (p := p) (d := d) w) :=
    LCLink.allCoord_basOK hco hLU' (by omega)
  have hcard := hco.card
  have hMpos : 0 < coordM w := by
    rcases Nat.eq_zero_or_pos (coordM w) with h | h
    · rw [h, zero_mul] at hcard; omega
    · exact h
  have hNpos : 0 < coordN w := by
    rcases Nat.eq_zero_or_pos (coordN w) with h | h
    · rw [h, mul_zero] at hcard; omega
    · exact h
  set Λ := lift0 (p := p) (n := d) w with hΛdef
  have hΛmem : ∀ y, Λ y ∈ U' := fun y => by
    rw [hΛdef, lift0_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hco.mem 0 hMpos k k.2)
  have hΛind : ∀ y, Λ y ∈ L → y = 0 := fun y hy =>
    LCLink.copy0_indep hb hMpos y (by rw [← lift0_apply]; exact hy)
  obtain ⟨x, hx, hNs, ρs, hρs, -⟩ := hstd
  -- the preimage in `Ŝ` of an element of `S₀`
  have hlift : ∀ q (hq : q ∈ S0), ∃ g : Sh, ψ (Subgroup.inclusion hSh g) = ⟨q, hS0 hq⟩ := by
    intro q hq
    have : Subgroup.inclusion hS0 ⟨q, hq⟩ ∈ (ψ.comp (Subgroup.inclusion hSh)).range := by
      rw [hrange]; exact ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨g, hg⟩ := this
    exact ⟨g, hg⟩
  -- the span of the first copy, modulo `L`, contains `U'`
  set Y := L ⊔ LinearMap.range Λ with hY
  have hYinv : ∀ g : Sh, ∀ u ∈ Y, ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] _) u ∈ Y := by
    intro g u hu
    obtain ⟨l, hl, m, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hu
    rw [map_add]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (hLinv _ (hSh g.2) l hl)) ?_
    have h1 := lift0_comm (n := d) hMpos hx g y
    have : ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] _) (Λ y) =
        Λ (x g *ᵥ y) - (Λ (x g *ᵥ y) - ((g : GLin (ZMod p) (Vec p d)) :
          Vec p d →ₗ[ZMod p] _) (Λ y)) := by abel
    rw [this]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
      (Submodule.mem_sup_left h1)
  have hW : Y.comap ι = ⊤ := by
    rcases hirr0 (Y.comap ι) (fun q hq v hv => by
        obtain ⟨g, hg⟩ := hlift q hq
        show ι _ ∈ Y
        have e := hψ (Subgroup.inclusion hSh g) v
        rw [hg] at e
        rw [← e]
        exact hYinv g _ hv) with h | h
    · exfalso
      set y0 : Vec p (coordN w) := Pi.single ⟨0, hNpos⟩ 1
      have hy0 : Λ y0 ∉ L := by
        intro hL
        have := congrFun (hΛind y0 hL) ⟨0, hNpos⟩
        simp [y0] at this
      have hmem : Λ y0 ∈ L ⊔ LinearMap.range ι := hLU ▸ hΛmem y0
      obtain ⟨l, hl, m, ⟨v, rfl⟩, hlm⟩ := Submodule.mem_sup.1 hmem
      have hv : v ∈ Y.comap ι := by
        show ι v ∈ Y
        have : ι v = Λ y0 - l := by rw [← hlm]; abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.mem_sup_right (LinearMap.mem_range_self _ _))
          (Submodule.mem_sup_left hl)
      rw [h, Submodule.mem_bot] at hv
      apply hy0
      rw [← hlm, hv, map_zero, add_zero]
      exact hl
    · exact h
  have hUY : U' ≤ Y := by
    rw [← hLU]
    refine sup_le le_sup_left ?_
    rintro _ ⟨v, rfl⟩
    have : v ∈ Y.comap ι := hW ▸ Submodule.mem_top
    exact this
  have hΛU : L ⊔ LinearMap.range Λ = U' :=
    le_antisymm (sup_le hLU' (by rintro _ ⟨y, rfl⟩; exact hΛmem y)) hUY
  -- one copy
  have hM : coordM w = 1 := by
    have h1 : finrank (ZMod p) U' ≤ finrank (ZMod p) L + coordN w := by
      rw [← hΛU]
      refine (Submodule.finrank_add_le_finrank_add_finrank L (LinearMap.range Λ)).trans ?_
      refine Nat.add_le_add_left ?_ _
      exact (LinearMap.finrank_range_le Λ).trans (by rw [finrank_fin_fun])
    rw [hdimU] at h1
    by_contra hne
    have h2 : 2 ≤ coordM w := by omega
    have : 2 * coordN w ≤ n := by rw [← hcard]; exact Nat.mul_le_mul_right _ h2
    omega
  refine ⟨hM, x, hx, hNs, ρs, hρs, ?_⟩
  -- the coordinates
  obtain ⟨e1, he1⟩ := GroupIso.Deg2.R2bStruct.exists_coordEquiv L U' (LinearMap.range ι) hUL hLU
    Λ hΛind hΛU ι hι rfl
  let γe : Vec p (coordN w0) ≃ₗ[ZMod p] Vec p n :=
    LinearEquiv.ofBijective (lift0 (p := p) (n := n) w0) (lift0_bijective hco0 hM0)
  obtain ⟨x0, hx0, hN0, ρ0, hρ00, hcl0⟩ := hcls0
  have hx0γ : ∀ (q : S0) z, lift0 (p := p) (n := n) w0 (x0 q *ᵥ z) =
      ((q : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] _) (lift0 w0 z) := by
    intro q z
    have := lift0_comm (n := n) (by omega) hx0 q z
    rwa [Submodule.mem_bot, sub_eq_zero] at this
  -- the map `Ŝ → S₀`
  have hπmem : ∀ g : Sh, ((ψ (Subgroup.inclusion hSh g) : Hk) : GLin (ZMod p) (Vec p n)) ∈ S0 := by
    intro g
    have : ψ (Subgroup.inclusion hSh g) ∈ (Subgroup.inclusion hS0).range := by
      rw [← hrange]; exact ⟨g, rfl⟩
    obtain ⟨s0, hs0⟩ := this
    rw [← hs0]
    exact s0.2
  let π : Sh →* S0 := (Hk.subtype.comp (ψ.comp (Subgroup.inclusion hSh))).codRestrict S0 hπmem
  have hπval : ∀ g : Sh, ((π g : S0) : GLin (ZMod p) (Vec p n)) =
      ((ψ (Subgroup.inclusion hSh g) : Hk) : GLin (ZMod p) (Vec p n)) := fun _ => rfl
  have hπs : Function.Surjective π := by
    intro s0
    obtain ⟨g, hg⟩ := hlift s0 s0.2
    exact ⟨g, Subtype.ext (by rw [hπval, hg])⟩
  let Φ : Sh →* S0 ⧸ (blockKer Hk ⊥ ⊤).subgroupOf S0 := (QuotientGroup.mk' _).comp π
  have hΦs : Function.Surjective Φ := (QuotientGroup.mk'_surjective _).comp hπs
  have hΦker : (blockKer G L U').subgroupOf Sh = Φ.ker := by
    ext g
    rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    show _ ↔ (QuotientGroup.mk (π g) : S0 ⧸ (blockKer Hk ⊥ ⊤).subgroupOf S0) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, hπval,
      show ((g : GLin (ZMod p) (Vec p d)) ∈ blockKer G L U') ↔
        ψ (Subgroup.inclusion hSh g) = 1 from (hker (Subgroup.inclusion hSh g)).symm]
    constructor
    · intro h1; rw [h1]; exact Subgroup.one_mem _
    · intro hk
      apply Subtype.ext
      apply Units.ext
      exact LinearMap.ext (mem_blockKer_bot_top hk)
  let σ : Sh ⧸ (blockKer G L U').subgroupOf Sh ≃* S0 ⧸ (blockKer Hk ⊥ ⊤).subgroupOf S0 :=
    (QuotientGroup.quotientMulEquivOfEq hΦker).trans
      (QuotientGroup.quotientKerEquivOfSurjective Φ hΦs)
  have hσ : ∀ g : Sh, σ (QuotientGroup.mk g) = QuotientGroup.mk (π g) := fun _ => rfl
  let e : Vec p (coordN w0) ≃ₗ[ZMod p] Vec p (coordN w) := γe.trans e1
  refine LC.isClassicalNatural_transport σ e (fun gq y => ?_) hcl0
  induction gq using QuotientGroup.induction_on with
  | H g =>
    rw [hσ, hρs, hρ00, Matrix.toLin'_apply, Matrix.toLin'_apply]
    obtain ⟨z, rfl⟩ := e.surjective y
    rw [LinearEquiv.symm_apply_apply]
    show x g *ᵥ e1 (γe z) = e1 (γe (x0 (π g) *ᵥ z))
    have h1 : γe (x0 (π g) *ᵥ z) =
        (((ψ (Subgroup.inclusion hSh g) : Hk) : GLin (ZMod p) (Vec p n)) :
        Vec p n →ₗ[ZMod p] _) (γe z) := by
      show lift0 w0 _ = _
      rw [hx0γ, hπval]; rfl
    rw [h1]
    refine (GroupIso.Deg2.R2bStruct.coordEquiv_comm L Λ hΛind ι e1 he1
      ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] _) (hLinv _ (hSh g.2))
      (fun v => (((ψ (Subgroup.inclusion hSh g) : Hk) : GLin (ZMod p) (Vec p n)) :
        Vec p n →ₗ[ZMod p] _) v) (fun v => (hψ (Subgroup.inclusion hSh g) v).symm)
      (fun y => x g *ᵥ y) (fun y => lift0_comm (n := d) hMpos hx g y) (γe z)).symm

end Transfer

end GroupIso.W13Cover
