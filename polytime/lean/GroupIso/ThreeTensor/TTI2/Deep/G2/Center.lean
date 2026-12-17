import GroupIso.ThreeTensor.TTI2.Deep.G5.Faithful

/-!
# Step G2: the order of the image of an argument with a classical component

`tensor:degree-two-exit`: "If `S_i` is classical and
`|S_i/Z(S_i)| ≤ T_cl`, then `[G_i : S_i] ≤ p^{5 dim A_i}`, `|S_i/Z(S_i)| ≤ T_cl`, so
`|G_i| ≤ p^{O(d)}`: the center acts by scalars on its defining-field natural module."

For a block `U/L = V/0` (the whole space, as for an irreducible argument without permuted
decomposition, `W6Deep.L_zero`, `W6Deep.U_zero`):

* `blockKer_bot_top`: the block kernel is trivial;
* `card_le_of_bounded`: a bounded block (`IsBoundedBlock`) has `|G| ≤ p^{c₀ d}`;
* `card_center_le`: if the local component `S` is classical with natural coordinates in the stable
  range (`CoordSpec`, item 4 of `thm:large-component`), the centre of `S` has order at most `p^d`:
  a central element acts on the natural module `X ≅ K^a` through an element of the classical group
  `T` commuting with `T`, hence by a scalar of `K` (`LCLink.classical_centralizer_scalar`), and it
  is determined by this scalar; `|K| ≤ |K|^a = |X| ≤ p^d`;
* `card_le_of_classical`: then `|G| ≤ p^{5d} · p^d · |S/Z(S)|`.
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.MatrixGroup (GLin Vec FlagOut LocalOut CoordOut LocalSpec CoordsOK CoordRep
  CoordSpec IsClassicalLocal IsBoundedBlock localS blockKer stabSub centralQuotCard coordN coordM
  coordVec coordField coordMap IsClassicalMatrixGroup matLin)

section Block

variable {p d : ℕ} [Fact p.Prime] (H : Subgroup (GLin (ZMod p) (Vec p d)))

/-- The block kernel of the whole space is trivial. -/
theorem blockKer_bot_top : blockKer H ⊥ ⊤ = ⊥ := by
  rw [eq_bot_iff]
  intro h hh
  obtain ⟨-, -, -, hu⟩ := hh
  rw [Subgroup.mem_bot]
  refine Units.ext (LinearMap.ext fun v => ?_)
  have := hu v Submodule.mem_top
  rw [Submodule.mem_bot, sub_eq_zero] at this
  exact this

theorem stabSub_top : stabSub H ⊤ = H := by
  ext h
  refine ⟨fun hh => hh.1, fun hh => ⟨hh, ?_⟩⟩
  rw [Submodule.map_top, LinearMap.range_eq_top]
  exact (Module.End.isUnit_iff _).1 (Units.isUnit h) |>.2

/-- **A bounded block is a small group**: for the block `V/0`, `|G| ≤ p^{c₀ d}`. -/
theorem card_le_of_bounded {o : FlagOut} {c₀ : ℕ} (hL : FlagOut.L p d o 0 = ⊥)
    (hU : FlagOut.U p d o 0 = ⊤) (hD : FlagOut.dim p d o 0 = d)
    (hb : IsBoundedBlock H o c₀ 0) : Nat.card H ≤ p ^ (c₀ * d) := by
  unfold IsBoundedBlock at hb
  rw [hL, hU, hD, blockKer_bot_top, stabSub_top, Subgroup.relIndex_bot_left] at hb
  exact hb

end Block

section Center

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}
  {loc : List LocalOut}

/-- In coordinates `V ≅ X^{⊕ m}` (with `L = 0`), an element is determined by its matrix on `X`. -/
theorem eq_of_coordRep {A : Subgroup (GLin (ZMod p) (Vec p d))} {w : List (List FVec)}
    (hco : CoordsOK (⊥ : Submodule (ZMod p) (Vec p d)) ⊤ d w)
    {x : A →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)} (hx : CoordRep ⊥ A w x)
    {q q' : A} (h : x q = x q') : q = q' := by
  have hagree : ∀ a < coordM w, ∀ k : Fin (coordN w),
      ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (coordVec (p := p) w a k) =
        ((q' : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
          (coordVec (p := p) w a k) := by
    intro a ha k
    have e1 := hx q a ha k
    have e2 := hx q' a ha k
    rw [Submodule.mem_bot, sub_eq_zero] at e1 e2
    rw [e1, e2, h]
  have hspan := hco.span
  rw [bot_sup_eq] at hspan
  have hlin : ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) =
      ((q' : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) := by
    refine LinearMap.ext_on hspan ?_
    rintro v ⟨a, ha, k, hk, rfl⟩
    exact hagree a ha ⟨k, hk⟩
  exact Subtype.ext (Units.ext hlin)

/-- **The centre of a classical local component is small**: for the block `V/0` and natural
coordinates in the stable range, `|Z(S/Ker)| ≤ p^d`. -/
theorem card_center_le (hd : 0 < d) (hL : FlagOut.L p d o 0 = ⊥) (hU : FlagOut.U p d o 0 = ⊤)
    {sg : List FMat} {w : List (List FVec)} (hsw : loc.getD 0 none = some (sg, w))
    (hco : CoordsOK (⊥ : Submodule (ZMod p) (Vec p d)) ⊤ d w)
    {x : localS H o loc 0 →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)}
    (hx : CoordRep (FlagOut.L p d o 0) (localS H o loc 0) w x) {out : CoordOut}
    (hspec : CoordSpec H o loc 0 out)
    [hN : ((blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf
      (localS H o loc 0)).Normal] :
    Nat.card (Subgroup.center (↥(localS H o loc 0) ⧸
      (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf (localS H o loc 0))) ≤
      p ^ d := by
  have hKr : blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0) = ⊥ := by
    rw [hL, hU]; exact blockKer_bot_top H
  rw [hL] at hx
  -- the natural coordinates
  rcases out with _ | ⟨poly, a, ξ, nat⟩
  · exact hspec.elim
  obtain ⟨sg', w', hsw', hF, hbij, hrest⟩ := hspec
  rw [hsw] at hsw'
  obtain ⟨-, hww⟩ := Prod.mk.inj (Option.some.inj hsw')
  subst w'
  rw [← hL] at hx
  obtain ⟨⟨T, hTc, hT1, hT2⟩, -⟩ := hrest x hx
  rw [hL] at hx
  have : Fact (Irreducible (coordField p poly).toPoly) := ⟨hF.irreducible⟩
  have ha : 1 ≤ a := le_trans (by norm_num) hTc.1
  -- `K` is finite, of order at most `p^d`
  have hm : 0 < coordM w := by
    rcases Nat.eq_zero_or_pos (coordM w) with h0 | h0
    · have := hco.card; rw [h0, zero_mul] at this; omega
    · exact h0
  have hnd : coordN w ≤ d := by
    have := hco.card
    calc coordN w ≤ coordM w * coordN w := Nat.le_mul_of_pos_left _ hm
      _ = d := this
  have hcardE : Nat.card (Fin a → (coordField p poly).K) = p ^ coordN w := by
    rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hfinF : Finite (Fin a → (coordField p poly).K) := Nat.finite_of_card_ne_zero (by
    rw [hcardE]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  have hfinK : Finite (coordField p poly).K := by
    have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    exact Finite.of_surjective (fun v : Fin a → (coordField p poly).K => v ⟨0, ha⟩)
      fun c => ⟨fun _ => c, rfl⟩
  have : Fintype (coordField p poly).K := Fintype.ofFinite (coordField p poly).K
  have hcardK : Nat.card (coordField p poly).K ≤ p ^ d := by
    have h1 : Nat.card (coordField p poly).K ≤ Nat.card (coordField p poly).K ^ a := by
      have hpos : 0 < Nat.card (coordField p poly).K := Nat.card_pos
      calc Nat.card (coordField p poly).K = Nat.card (coordField p poly).K ^ 1 := (pow_one _).symm
        _ ≤ Nat.card (coordField p poly).K ^ a := Nat.pow_le_pow_right hpos ha
    have h2 : Nat.card (coordField p poly).K ^ a = p ^ coordN w := by
      rw [← hcardE, Nat.card_fun, Nat.card_fin]
    rw [h2] at h1
    exact h1.trans (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hnd)
  -- the matrix of `q` in natural coordinates
  choose g hgT hg using hT1
  -- elements of `A` commuting with everything give scalar matrices
  have hscal : ∀ q : localS H o loc 0, (∀ q' : localS H o loc 0, q * q' = q' * q) →
      ∃ c : (coordField p poly).K, (g q : Matrix (Fin a) (Fin a) (coordField p poly).K) = c • 1 := by
    intro q hq
    refine GroupIso.MatrixGroup.LCLink.classical_centralizer_scalar hTc fun g' hg' => ?_
    obtain ⟨q', hq'⟩ := hT2 g' hg'
    refine GroupIso.MatrixGroup.W3Coords.mat_ext_mulVec' fun v => ?_
    obtain ⟨y, rfl⟩ := hbij.2 v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hq' y, ← hg q y, ← hg q,
      ← hq', Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul, hq q']
  -- the map from the centre to `K`
  have hcomm : ∀ z : Subgroup.center (↥(localS H o loc 0) ⧸ (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf (localS H o loc 0)), ∀ q' : localS H o loc 0,
      (Quotient.out z.1) * q' = q' * Quotient.out z.1 := by
    intro z q'
    have hz := Subgroup.mem_center_iff.1 z.2 (QuotientGroup.mk q')
    have e : (QuotientGroup.mk (Quotient.out z.1 * q') : (↥(localS H o loc 0) ⧸ (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf (localS H o loc 0)))
        = QuotientGroup.mk (q' * Quotient.out z.1) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.out_eq']
      exact hz.symm
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf] at e
    have e := (Subgroup.eq_bot_iff_forall _).1 hKr _ e
    have e' : (Quotient.out z.1 * q')⁻¹ *
        (q' * Quotient.out z.1) = 1 := Subtype.ext e
    rw [inv_mul_eq_one] at e'
    exact e'
  choose c hc using fun z : Subgroup.center (↥(localS H o loc 0) ⧸ (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf (localS H o loc 0)) =>
    hscal (Quotient.out z.1) (hcomm z)
  have hinj : Function.Injective c := by
    intro z z' hzz
    have hxq : x (Quotient.out z.1) =
        x (Quotient.out z'.1) := by
      refine GroupIso.MatrixGroup.W3Coords.mat_ext_mulVec' fun y => ?_
      apply hbij.1
      rw [hg, hg, hc, hc, hzz]
    have hq := eq_of_coordRep hco hx hxq
    apply Subtype.ext
    rw [← QuotientGroup.out_eq' z.1,
      ← QuotientGroup.out_eq' z'.1]
    exact congrArg _ hq
  exact (Nat.card_le_card_of_injective c hinj).trans hcardK

/-- **The order of the image when the local component is classical**: for the block `V/0`,
`|G| ≤ p^{5d} · p^d · |S/Z(S)|`. -/
theorem card_le_of_classical (hd : 0 < d) {c₀ : ℕ} (hL : FlagOut.L p d o 0 = ⊥)
    (hU : FlagOut.U p d o 0 = ⊤) (hD : FlagOut.dim p d o 0 = d) {sg : List FMat}
    {w : List (List FVec)} (hsw : loc.getD 0 none = some (sg, w))
    (hloc : LocalSpec H o c₀ 0 (some (sg, w))) (hcl : IsClassicalLocal H o loc 0)
    {out : CoordOut} (hspec : CoordSpec H o loc 0 out) :
    Nat.card H ≤ p ^ (5 * d) * (p ^ d * centralQuotCard (localS H o loc 0)
      (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0))) := by
  obtain ⟨-, -, hSle, -, hidx, -, hco, -⟩ := hloc
  have hlocS := GroupIso.MatrixGroup.LCSel.localS_some (H := H) (o := o) hsw
  rw [← hlocS] at hSle hidx
  rw [hD] at hidx
  rw [hL, hU, hD] at hco
  have hKr : blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0) = ⊥ := by
    rw [hL, hU]; exact blockKer_bot_top H
  have hKA : (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf (localS H o loc 0)
      = ⊥ := by
    rw [eq_bot_iff]; intro q hq
    rw [Subgroup.mem_subgroupOf, hKr, Subgroup.mem_bot] at hq
    exact (Subgroup.mem_bot).2 (Subtype.ext hq)
  have hN : ((blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf
      (localS H o loc 0)).Normal := by rw [hKA]; infer_instance
  -- `|H| = [H : A] |A|`
  have hSle' : localS H o loc 0 ≤ H := by rw [hU, stabSub_top] at hSle; exact hSle
  have h1 : Nat.card H = (localS H o loc 0).relIndex H * Nat.card (localS H o loc 0) := by
    have := Subgroup.relIndex_mul_card (H := localS H o loc 0) (K := H)
    rw [inf_eq_left.2 hSle'] at this
    exact this.symm
  have hidx' : (localS H o loc 0).relIndex H ≤ p ^ (5 * d) := by rw [hU, stabSub_top] at hidx; exact hidx
  -- `|A| = |Z(A/Ker)| · |S/Z(S)|`
  obtain ⟨sg', w', hsw', hcon⟩ := hcl
  rw [hsw] at hsw'
  obtain ⟨-, hww⟩ := Prod.mk.inj (Option.some.inj hsw')
  subst w'
  obtain ⟨x, hx, -⟩ := hcon
  have hZ := card_center_le hd hL hU hsw hco hx hspec
  have h2 : Nat.card (localS H o loc 0) = Nat.card (↥(localS H o loc 0) ⧸ (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf (localS H o loc 0)) := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup ((blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf (localS H o loc 0))
    rw [(Subgroup.card_eq_one).2 hKA, mul_one] at this
    exact this
  have h3 : Nat.card (↥(localS H o loc 0) ⧸ (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf (localS H o loc 0)) = centralQuotCard (localS H o loc 0) (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)) *
      Nat.card (Subgroup.center (↥(localS H o loc 0) ⧸ (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf (localS H o loc 0))) := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (↥(localS H o loc 0) ⧸ (blockKer H (FlagOut.L p d o 0) (FlagOut.U p d o 0)).subgroupOf (localS H o loc 0)))]
    unfold centralQuotCard
    rw [dite_eq_left_of_eq_true (eq_true hN)]
  rw [h1, h2, h3]
  refine Nat.mul_le_mul hidx' ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ hZ

end Center

end GroupIso.W11DeepG2
