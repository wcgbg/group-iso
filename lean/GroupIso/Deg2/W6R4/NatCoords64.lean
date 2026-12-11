import GroupIso.Classical.Alg.Cogen.W4.FieldComm
import GroupIso.MatrixGroup.LC.CoordsNat
import GroupIso.Deg2.W6R4.Transport

/-!
# Natural coordinates in the stable range

`matrix:local-structural-input-its-construction` (the natural coordinates of `thm:large-component`(4)), `family:classical-groups-over-finite-fields` (the stable
range). `W3Coords.NatHyp.natCoords_spec` asks for natural dimension at least `68` and recovers
the Witt index from it. The classical factors of a core call are only in the stable range
(dimension at least `64`, Witt index at least `32`), so the same proof is repeated here under
`NatHyp64`, with the commutant lemmas of `W4Cogen.CHyp` (`W4Cogen.comm_iff_scalar64`) and the
Witt index transported with the coordinates (`transport_classical_w`). Not a numbered
environment; all proved.
-/

namespace GroupIso.W6R4

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.MatrixGroup.W3Coords GroupIso.W4Cogen Polynomial

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

variable {n : ℕ} {xs : List FMat} {K' : Type} [Field K'] [Fintype K'] [Algebra (ZMod p) K']
  {a' : ℕ} {e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K')} {T' : Subgroup (GL (Fin a') K')}
  {Gs : Set (Matrix (Fin n) (Fin n) (ZMod p))}

/-- The hypotheses of the natural coordinates in the stable range: the listed matrices `xs` and
the group `Gs` have the same commutant, and `Gs` acts on `X = F_p^n` as the classical group `T'`
(dimension at least `64`, Witt index at least `32`) acts on `K'^{a'}`, through `e`. -/
structure NatHyp64 (xs : List FMat) (e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K'))
    (T' : Subgroup (GL (Fin a') K')) (Gs : Set (Matrix (Fin n) (Fin n) (ZMod p))) : Prop where
  comm : ∀ M, (∀ X ∈ xs, (M[n] X) * M = M * (M[n] X)) ↔ ∀ g ∈ Gs, g * M = M * g
  classical : IsClassicalMatrixGroup 64 32 T'
  h1 : ∀ g ∈ Gs, ∃ t ∈ T', ∀ y, e (g *ᵥ y) = (t : Matrix (Fin a') (Fin a') K') *ᵥ e y
  h2 : ∀ t ∈ T', ∃ g ∈ Gs, ∀ y, e (g *ᵥ y) = (t : Matrix (Fin a') (Fin a') K') *ᵥ e y

/-- The commutant hypothesis of `W4Cogen`. -/
theorem NatHyp64.chyp (h : NatHyp64 xs e T' Gs) : CHyp xs e :=
  ⟨fun M => (h.comm M).trans (comm_iff_scalar64 e h.classical h.h1 h.h2 M),
    by have := h.classical.1; omega⟩

/-- **Correctness of the natural coordinates in the stable range**: `W3Coords.NatHyp.natCoords_spec`
with the hypotheses `NatHyp64` (natural dimension at least `64` and Witt index at least `32`,
instead of dimension `68`); the Witt index is transported (`transport_classical_w`). -/
theorem NatHyp64.natCoords_spec (h : NatHyp64 xs e T' Gs) {budget : ℕ} (hbud : p ^ n ≤ budget)
    (hX : ∀ X ∈ xs, ∀ i j, ((X.getD i []).getD j []).length ≤ 1) :
    (coordField p (natCoords p n budget xs).1).Valid ∧
    Function.Bijective (coordMap (p := p) (natCoords p n budget xs).1
      (natCoords p n budget xs).2.1 n (natCoords p n budget xs).2.2.1) ∧
    (∃ T : Subgroup (GL (Fin (natCoords p n budget xs).2.1)
        (coordField p (natCoords p n budget xs).1).K),
      IsClassicalMatrixGroup 64 32 T ∧
      (∀ g ∈ Gs, ∃ t ∈ T, ∀ y, coordMap (p := p) (natCoords p n budget xs).1
          (natCoords p n budget xs).2.1 n (natCoords p n budget xs).2.2.1 (g *ᵥ y) =
        (t : Matrix _ _ _) *ᵥ coordMap (p := p) (natCoords p n budget xs).1
          (natCoords p n budget xs).2.1 n (natCoords p n budget xs).2.2.1 y) ∧
      (∀ t ∈ T, ∃ g ∈ Gs, ∀ y, coordMap (p := p) (natCoords p n budget xs).1
          (natCoords p n budget xs).2.1 n (natCoords p n budget xs).2.2.1 (g *ᵥ y) =
        (t : Matrix _ _ _) *ᵥ coordMap (p := p) (natCoords p n budget xs).1
          (natCoords p n budget xs).2.1 n (natCoords p n budget xs).2.2.1 y)) ∧
    (natCoords p n budget xs).2.2.2.length = xs.length ∧
    ∀ j (hj : j < xs.length), (M[n] xs[j]) ∈ Gs → ∀ y,
      coordMap (p := p) (natCoords p n budget xs).1 (natCoords p n budget xs).2.1 n
          (natCoords p n budget xs).2.2.1 ((M[n] xs[j]) *ᵥ y) =
        decMat (coordField p (natCoords p n budget xs).1).dec (natCoords p n budget xs).2.1
            (natCoords p n budget xs).2.1 ((natCoords p n budget xs).2.2.2.getD j []) *ᵥ
          coordMap (p := p) (natCoords p n budget xs).1 (natCoords p n budget xs).2.1 n
            (natCoords p n budget xs).2.2.1 y := by
  have hC := h.chyp
  obtain ⟨ℓ, hθ, hind⟩ := hC.primElt_spec hbud
  have hfC : (commB (p := p) n xs).length = finrank (ZMod p) K' := hC.commB_length
  have hnc : natCoords p n budget xs =
      (polyOf p n (commB (p := p) n xs).length (primElt p n budget (commB (p := p) n xs)),
        (kBasis p n (commB (p := p) n xs).length (primElt p n budget (commB (p := p) n xs))).1,
        xiOf p n (commB (p := p) n xs).length
          (kBasis p n (commB (p := p) n xs).length (primElt p n budget (commB (p := p) n xs))).1
          (kBasis p n (commB (p := p) n xs).length (primElt p n budget (commB (p := p) n xs))).2,
        xs.map (LCLink.natMat ⟨p, polyOf p n (commB (p := p) n xs).length
          (primElt p n budget (commB (p := p) n xs))⟩
          (kBasis p n (commB (p := p) n xs).length (primElt p n budget (commB (p := p) n xs))).1 n
          (xiOf p n (commB (p := p) n xs).length
            (kBasis p n (commB (p := p) n xs).length (primElt p n budget (commB (p := p) n xs))).1
            (kBasis p n (commB (p := p) n xs).length
              (primElt p n budget (commB (p := p) n xs))).2))) := rfl
  rw [hnc]
  clear hnc
  generalize hθdef : primElt p n budget (commB (p := p) n xs) = θ at hθ ⊢
  set f := finrank (ZMod p) K' with hfdef
  have hind' : LinearIndependent (ZMod p) (fun i : Fin f => ℓ ^ (i : ℕ)) :=
    hind.comp (Fin.cast hfC.symm) (Fin.cast_injective _)
  rw [hfC]
  have hf1 : 1 ≤ f := Module.finrank_pos
  have : Nonempty (Fin f) := ⟨⟨0, hf1⟩⟩
  have hspan := hind'.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin])
  -- the field
  obtain ⟨hFv, hroot⟩ := hC.polyOf_spec hθ hind'
  set poly := polyOf p n f θ with hpoly
  have : Fact (Irreducible (coordField p poly).toPoly) := ⟨hFv.irreducible⟩
  let τ : (coordField p poly).K →ₐ[ZMod p] K' :=
    AdjoinRoot.liftAlgHom (coordField p poly).toPoly (Algebra.ofId (ZMod p) K') ℓ
      (by rw [aeval_def] at hroot; exact hroot)
  have hτroot : τ (AdjoinRoot.root (coordField p poly).toPoly) = ℓ :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hτinj : Function.Injective τ := (τ : (coordField p poly).K →+* K').injective
  have : Finite (coordField p poly).K := LCLink.finite_K hFv
  have hτbij : Function.Bijective τ := by
    refine hτinj.bijective_of_nat_card_le ?_
    rw [LCLink.natCard_K hFv, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p),
      ZMod.card]
    show p ^ f ≤ p ^ ((polyOf p n f θ).length - 1)
    simp [polyOf]
  let τe : (coordField p poly).K ≃+* K' := RingEquiv.ofBijective τ hτbij
  let σ : K' ≃+* (coordField p poly).K := τe.symm
  have hστ : ∀ c, σ (τ c) = c := fun c => τe.symm_apply_apply c
  have hτσ : ∀ c, τ (σ c) = c := fun c => τe.apply_symm_apply c
  -- the basis
  have hn : n = a' * f := hC.n_eq
  obtain ⟨hcnt, hlenSv, hspSv, b, hb, hindb, htopb⟩ := kBasis_final (e := e) hθ hspan
    (by omega) hn
  have hU := isUnit_colsMatR hlenSv hspSv
  have hn' : n = (kBasis p n f θ).1 * f := by rw [hcnt]; exact hn
  have hkey := xi_key (e := e) τ hθ hτroot hn' hU hb
  generalize hkb : kBasis p n f θ = kb at hcnt hlenSv hspSv b hb hindb htopb hU hn' hkey ⊢
  obtain ⟨a, Sv⟩ := kb
  simp only at hcnt hlenSv hspSv b hb hindb htopb hU hn' hkey ⊢
  subst a'
  set ξ := xiOf p n f a Sv with hξ
  set cm := coordMap (p := p) poly a n ξ with hcm
  -- the matrix of the basis
  let B : Matrix (Fin a) (Fin a) K' := Matrix.of fun r j => e (b j) r
  have hBmul : ∀ c, B *ᵥ c = ∑ j, c j • e (b j) := by
    intro c
    funext r
    simp [B, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hkey' : ∀ y, B *ᵥ (fun j => τ (cm y j)) = e y := fun y => by rw [hBmul]; exact hkey y
  have hBu : IsUnit B := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun c c' hc => ?_
    rw [hBmul, hBmul] at hc
    have := Fintype.linearIndependent_iff.1 hindb (c - c') (by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hc, sub_self])
    funext j
    exact sub_eq_zero.1 (this j)
  -- `τ ∘ ξ` is `B⁻¹ e`
  have hτcm : ∀ y, (fun j => τ (cm y j)) = B⁻¹ *ᵥ e y := fun y => by
    rw [← hkey' y, mulVec_mulVec, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hBu),
      one_mulVec]
  have hcmσ : ∀ y j, cm y j = σ ((B⁻¹ *ᵥ e y) j) := fun y j => by
    rw [← hτcm y, hστ]
  -- the transport
  have hrel : ∀ (g : Matrix (Fin n) (Fin n) (ZMod p)) (t : Matrix (Fin a) (Fin a) K'),
      (∀ y, e (g *ᵥ y) = t *ᵥ e y) → ∀ y, cm (g *ᵥ y) = (B⁻¹ * t * B).map σ *ᵥ cm y := by
    intro g t hgt y
    funext j
    have h1 : (fun j => σ ((B⁻¹ *ᵥ e (g *ᵥ y)) j)) = (B⁻¹ * t * B).map σ *ᵥ cm y := by
      have : B⁻¹ *ᵥ e (g *ᵥ y) = (B⁻¹ * t * B) *ᵥ (B⁻¹ *ᵥ e y) := by
        rw [hgt]
        simp only [mulVec_mulVec]
        rw [Matrix.mul_assoc (B⁻¹ * t) B B⁻¹,
          Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hBu), Matrix.mul_one]
      rw [this, funext (hcmσ y)]
      generalize B⁻¹ *ᵥ e y = w
      funext i
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply]
    rw [hcmσ, ← h1]
  -- the classical group
  let NB : GL (Fin a) (coordField p poly).K :=
    Units.map (RingEquiv.mapMatrix σ : Matrix (Fin a) (Fin a) K' ≃+*
      Matrix (Fin a) (Fin a) (coordField p poly).K).toMonoidHom hBu.unit⁻¹
  let Φ : GL (Fin a) K' →* GL (Fin a) (coordField p poly).K :=
    (MulAut.conj NB).toMonoidHom.comp (Units.map (RingEquiv.mapMatrix σ :
      Matrix (Fin a) (Fin a) K' ≃+* Matrix (Fin a) (Fin a) (coordField p poly).K).toMonoidHom)
  have hΦ : ∀ t : GL (Fin a) K', ((Φ t : GL (Fin a) (coordField p poly).K) :
      Matrix (Fin a) (Fin a) (coordField p poly).K) = (B⁻¹ * (t : Matrix _ _ K') * B).map σ := by
    intro t
    have hinv : ((hBu.unit⁻¹ : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') = B⁻¹ := by
      rw [Matrix.coe_units_inv]; rfl
    have hval : ((hBu.unit : GL (Fin a) K') : Matrix (Fin a) (Fin a) K') = B := rfl
    show (↑(NB * Units.map (RingEquiv.mapMatrix σ : Matrix (Fin a) (Fin a) K' ≃+*
      Matrix (Fin a) (Fin a) (coordField p poly).K).toMonoidHom t * NB⁻¹) :
        Matrix (Fin a) (Fin a) (coordField p poly).K) = _
    rw [Units.val_mul, Units.val_mul]
    simp only [NB, Units.coe_map, Units.coe_map_inv, inv_inv, hinv, hval]
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  let T : Subgroup (GL (Fin a) (coordField p poly).K) := T'.map Φ
  have : Fintype (coordField p poly).K := Fintype.ofFinite _
  have hTcl : IsClassicalMatrixGroup 64 32 T := transport_classical_w σ NB h.classical
  have hT1 : ∀ g ∈ Gs, ∃ t ∈ T, ∀ y, cm (g *ᵥ y) = (t : Matrix _ _ _) *ᵥ cm y := by
    intro g hg
    obtain ⟨t, ht, hgt⟩ := h.h1 g hg
    exact ⟨Φ t, ⟨t, ht, rfl⟩, fun y => by rw [hΦ]; exact hrel g t hgt y⟩
  -- the coordinates are bijective
  have hτinj' : Function.Injective fun w : Fin a → (coordField p poly).K => fun j => τ (w j) :=
    fun w w' hw => funext fun j => hτinj (congrFun hw j)
  have hbij : Function.Bijective cm := by
    refine ⟨fun y y' hy => e.injective ?_, fun w => ?_⟩
    · rw [← hkey' y, ← hkey' y', hy]
    · refine ⟨e.symm (B *ᵥ fun j => τ (w j)), hτinj' ?_⟩
      show (fun j => τ (cm _ j)) = _
      rw [hτcm, LinearEquiv.apply_symm_apply, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hBu), one_mulVec]
  refine ⟨hFv, hbij, ⟨T, hTcl, hT1, ?_⟩, by simp, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨g, hg, hgt⟩ := h.h2 t ht
    exact ⟨g, hg, fun y => by rw [hΦ]; exact hrel g t hgt y⟩
  · intro j hj hgen y
    obtain ⟨t, -, ht⟩ := hT1 _ hgen
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    rw [LCLink.natMat_spec hFv (hX _ (List.getElem_mem hj)) hbij.2 ht]
    exact ht y



end GroupIso.W6R4
