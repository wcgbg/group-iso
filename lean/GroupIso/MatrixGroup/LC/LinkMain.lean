import GroupIso.MatrixGroup.LC.LinkDec
import GroupIso.MatrixGroup.LC.LinkPolyTime

/-!
# `thm:large-component`, item 4: the diagonal links

`thm:large-component` (item 4) and `thm:large-component`. The statement `diagonal_link` moved here unchanged from
`GroupIso.MatrixGroup.LC.Steps`, so that its proof can use the algorithm `linkAlg`
(`GroupIso.MatrixGroup.LC.LinkAlg`).

* `natsOf_spec`: the computed natural matrices of the generators of `Q_I` are their images under
  the natural representation.
* `sys_zero_iff`: the kernel of the system of a candidate `θ'` is the space of intertwiners on
  `Q_I`, twisted by `θ ↦ θ'` and the alternative.
* `linkAlg_spec`: any accepted candidate gives `LinkSpec` (soundness, from `linkSpec_of` and
  `intertwines_of_gens`), and the candidate of the link of `link_exists` is accepted
  (completeness, from the uniqueness of the intertwiner up to scalars).
* the helpers `blkOf_eq`, `blockMat_entry_len`, `headD_kernel_mem`, `headD_kernel_ne_zero`,
  `natCard_K`, `eq_of_bijective_mulVec`, `rank_eq_of_bijective`, `bijective_of_rank`.
* `diagonal_link` (proved, from the cited `Cited.steinberg60_iso_semilinear`).
-/

namespace GroupIso.MatrixGroup.LCLink

open Matrix GroupIso.MatrixGroup.LC GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg
open GroupIso.MTC.Alg (rd addE scaleE mulE dotE entry colL)

variable {p d : ℕ} {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-! ### The data of a block -/

theorem blkOf_eq {loc : List LocalOut} {coords : List CoordOut} {s : ℕ} {sg : List FMat}
    {w : List (List FVec)} (hl : loc.getD s none = some (sg, w)) {poly : List ℕ} {a : ℕ}
    {ξ : FMat} {nat : List FMat} (hc : coords.getD s none = some (poly, a, ξ, nat)) :
    blkOf o loc coords s = (poly, a, ξ, w.getD 0 [], lSpan o s) := by
  unfold blkOf
  rw [hl, hc]
  rfl

/-- The entries of `blockMat` have at most one coefficient. -/
theorem blockMat_entry_len [Fact p.Prime] (d : ℕ) (c0 Lsp : List FVec) (M : FMat) (i j : ℕ) :
    (((blockMat p d c0 Lsp M).getD i []).getD j []).length ≤ 1 := by
  unfold blockMat
  by_cases hi : i < c0.length
  · rw [FqLA.getD_map_range _ _ _ hi]
    by_cases hj : j < c0.length
    · rw [FqLA.getD_map_range _ _ _ hj]
      unfold blockCol
      cases h : FpLA.solve p d (c0 ++ Lsp).length (colsMatR d (c0 ++ Lsp))
          (mulVecF p d M (c0.getD j [])) with
      | none => simp
      | some z =>
        have hwf := (FpLA.solve_some h).2
        rw [Option.getD_some, List.getD_eq_getElem?_getD]
        cases hz : (z.take c0.length)[i]? with
        | none => simp
        | some e =>
          have he : e ∈ z := List.mem_of_mem_take (List.mem_of_getElem? hz)
          simp [(hwf.2 e he).1]
    · have : ((List.range c0.length).map fun k => (blockCol p d c0 Lsp M k).getD i []).getD j [] =
          [] := List.getD_eq_default _ _ (by rw [List.length_map, List.length_range]; omega)
      rw [this]; simp
  · have : ((List.range c0.length).map fun l => (List.range c0.length).map fun k =>
        (blockCol p d c0 Lsp M k).getD l []).getD i [] = [] :=
      List.getD_eq_default _ _ (by rw [List.length_map, List.length_range]; omega)
    rw [this]; simp

/-- **The natural matrices of the generators** (`thm:large-component`): for a listed generator `M` of
`Q_I` and an element `q` of the local component acting as `M`, the computed natural matrix is
`ρ_s(q)`. -/
theorem natsOf_spec [Fact p.Prime] {loc : List LocalOut} {s : ℕ} {w : List (List FVec)}
    {poly : List ℕ} {a : ℕ} {ξ : FMat}
    {ρ : localS H o loc s →* GL (Fin a) (coordField p poly).K}
    (hρ : IsNatRep H o loc s w poly a ξ ρ) (gens : List FMat) {j : ℕ} (hj : j < gens.length)
    (q : localS H o loc s)
    (hq : ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d gens[j]) :
    decMat (coordField p poly).dec a a
        ((natsOf p d (poly, a, ξ, w.getD 0 [], lSpan o s) gens).getD j []) =
      ((ρ q : GL (Fin a) (coordField p poly).K) : Matrix (Fin a) (Fin a) _) := by
  have hN : (w.getD 0 []).length = coordN w := rfl
  rw [natsOf, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  dsimp only
  -- the matrix on the first copy
  have hL := vecSpan_lSpan p d o s
  have hcv : ∀ k : ℕ, coordVec (p := p) (d := d) w 0 k = decVec (decFp p) d ((w.getD 0 []).getD k []) :=
    fun k => rfl
  have hq' : ∀ v, ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) v =
      decMat (decFp p) d d gens[j] *ᵥ v := fun v => by rw [hq]; rfl
  have hex : ∀ k : Fin (w.getD 0 []).length,
      decMat (decFp p) d d gens[j] *ᵥ decVec (decFp p) d ((w.getD 0 []).getD k []) ∈
        vecSpan p d (w.getD 0 []) ⊔ vecSpan p d (lSpan o s) := by
    intro k
    obtain ⟨X, hX⟩ := hρ.exists_block q
    have h1 := hX ⟨k, k.2⟩
    rw [hq', hcv] at h1
    rw [hL]
    have h2 : ∑ l, X l ⟨k, k.2⟩ • coordVec (p := p) (d := d) w 0 l ∈ vecSpan p d (w.getD 0 []) := by
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
      rw [hcv]
      refine mem_vecSpan_of_mem ?_
      rw [List.getD_eq_getElem _ _ l.2]
      exact List.getElem_mem _
    have := Submodule.add_mem_sup h2 h1
    rwa [add_sub_cancel] at this
  have hbm := blockMat_spec (p := p) (d := d) (Lsp := lSpan o s) hex
  rw [hL] at hbm
  have hblock := hρ.block q (decMat (decFp p) (coordN w) (coordN w)
    (blockMat p d (w.getD 0 []) (lSpan o s) gens[j])) (fun k => by
      have := hbm k
      rw [← hq'] at this
      exact this)
  exact natMat_spec hρ.valid (blockMat_entry_len d _ _ _) hρ.bij.2 hblock


/-! ### The kernel -/

section Kernel

variable {F : FieldPres}

/-- The first kernel vector lies in the kernel. -/
theorem headD_kernel_mem (hF : F.Valid) (n m : ℕ) (A : FMat) :
    decMat F.dec n m A *ᵥ decVec F.dec m ((FqLA.kernel F n m A).headD []) = 0 := by
  cases h : FqLA.kernel F n m A with
  | nil =>
    simp only [List.headD_nil]
    have : decVec F.dec m ([] : FVec) = 0 := by funext i; simp [decVec]
    rw [this, Matrix.mulVec_zero]
  | cons t ts =>
    simp only [List.headD_cons]
    have hmem : decVec F.dec m t ∈ spanVecs F.dec m (FqLA.kernel F n m A) :=
      Submodule.subset_span ⟨t, by rw [h]; exact List.mem_cons_self, rfl⟩
    rw [FqLA.kernel_span hF] at hmem
    exact hmem

/-- If the kernel is not zero, its first vector is not zero. -/
theorem headD_kernel_ne_zero (hF : F.Valid) (n m : ℕ) (A : FMat) {x : Fin m → F.K}
    (hx : decMat F.dec n m A *ᵥ x = 0) (hx0 : x ≠ 0) :
    decVec F.dec m ((FqLA.kernel F n m A).headD []) ≠ 0 := by
  have : Fact F.p.Prime := ⟨hF.prime⟩
  have : Fact (Irreducible F.toPoly) := ⟨hF.irreducible⟩
  have hli := FqLA.kernel_linearIndependent hF n m A
  cases h : FqLA.kernel F n m A with
  | nil =>
    exfalso
    have hmem : x ∈ LinearMap.ker (decMat F.dec n m A).mulVecLin := hx
    rw [← FqLA.kernel_span hF, h] at hmem
    have : spanVecs F.dec m ([] : List FVec) = ⊥ := by simp [spanVecs]
    rw [this, Submodule.mem_bot] at hmem
    exact hx0 hmem
  | cons t ts =>
    simp only [List.headD_cons]
    have := hli.ne_zero ⟨0, by rw [h]; simp⟩
    simpa [h] using this

end Kernel

/-! ### The system of a candidate -/

/-- The inverse transpose of an invertible matrix undoes the transpose. -/
theorem mul_transpose_inv_transpose {K : Type*} [CommRing K] {a : ℕ} (X : Matrix (Fin a) (Fin a) K)
    (hX : IsUnit X.det) : Xᵀ * (X⁻¹)ᵀ = 1 := by
  rw [← transpose_mul, Matrix.nonsing_inv_mul _ hX, transpose_one]

theorem inv_transpose_mul_transpose {K : Type*} [CommRing K] {a : ℕ} (X : Matrix (Fin a) (Fin a) K)
    (hX : IsUnit X.det) : (X⁻¹)ᵀ * Xᵀ = 1 := by
  rw [← transpose_mul, Matrix.mul_nonsing_inv _ hX, transpose_one]

/-- The image of an invertible matrix under a ring homomorphism is invertible. -/
theorem isUnit_det_map {K K' : Type*} [CommRing K] [CommRing K'] {a : ℕ} (σ : K →+* K')
    (g : GL (Fin a) K) : IsUnit (((g : Matrix (Fin a) (Fin a) K)).map σ).det := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).map σ

/-- **The kernel of the system of a candidate** `θ'` (a root of the polynomial of `K_s` in
`K_{s'}`) and an alternative is the space of matrices `T` with `ρ_{s'}(q) T = T φ(ρ_s(q))` for the
listed generators `q` of `Q_I`. -/
theorem sys_zero_iff [Fact p.Prime] {loc : List LocalOut} {s s' : ℕ} {w w' : List (List FVec)}
    {poly poly' : List ℕ} {a a' : ℕ} {ξ ξ' : FMat}
    {ρ : localS H o loc s →* GL (Fin a) (coordField p poly).K}
    {ρ' : localS H o loc s' →* GL (Fin a') (coordField p poly').K}
    (hρ : IsNatRep H o loc s w poly a ξ ρ) (hρ' : IsNatRep H o loc s' w' poly' a' ξ' ρ')
    (gens : List FMat)
    (hgen : ∀ j (hj : j < gens.length), ∃ q, q ∈ localS H o loc s ∧ q ∈ localS H o loc s' ∧
      (q : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d gens[j])
    {θ' : FElt}
    (hroot : (coordField p poly).toPoly.eval₂ (algebraMap (ZMod p) (coordField p poly').K)
      ((coordField p poly').dec θ') = 0) (dual : Bool) (T : Matrix (Fin a') (Fin a) _) :
    decMat (coordField p poly').dec
        ((natsOf p d (poly', a', ξ', w'.getD 0 [], lSpan o s') gens).length * (a' * a)) (a' * a)
        (sysL (coordField p poly') a a' dual
          ((natsOf p d (poly, a, ξ, w.getD 0 [], lSpan o s) gens).map
            (sigmaM (coordField p poly') θ' a))
          (natsOf p d (poly', a', ξ', w'.getD 0 [], lSpan o s') gens)) *ᵥ vecR T = 0 ↔
      ∀ M ∈ gens, ∀ q (hq : q ∈ localS H o loc s) (hq' : q ∈ localS H o loc s'),
        (q : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M →
        ((ρ' ⟨q, hq'⟩ : GL (Fin a') _) : Matrix (Fin a') (Fin a') _) * T =
          T * ((twistHom (AdjoinRoot.lift (algebraMap (ZMod p) (coordField p poly').K)
            ((coordField p poly').dec θ') hroot) dual (ρ ⟨q, hq⟩) : GL (Fin a) _) :
              Matrix (Fin a) (Fin a) _) := by
  set σ := AdjoinRoot.lift (algebraMap (ZMod p) (coordField p poly').K)
    ((coordField p poly').dec θ') hroot with hσ
  have hlen : (natsOf p d (poly', a', ξ', w'.getD 0 [], lSpan o s') gens).length = gens.length := by
    simp [natsOf]
  -- the decoded matrices of generator `j` and an element `q` acting as it
  have hdec : ∀ j (hj : j < gens.length) q (hq : q ∈ localS H o loc s)
      (hq' : q ∈ localS H o loc s'), (q : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d gens[j] →
      decMat (coordField p poly').dec a' a'
          ((natsOf p d (poly', a', ξ', w'.getD 0 [], lSpan o s') gens).getD j []) =
        ((ρ' ⟨q, hq'⟩ : GL (Fin a') _) : Matrix (Fin a') (Fin a') _) ∧
      decMat (coordField p poly').dec a a
          (((natsOf p d (poly, a, ξ, w.getD 0 [], lSpan o s) gens).map
            (sigmaM (coordField p poly') θ' a)).getD j []) =
        ((ρ ⟨q, hq⟩ : GL (Fin a) _) : Matrix (Fin a) (Fin a) _).map σ := by
    intro j hj q hq hq' hqM
    refine ⟨natsOf_spec hρ' gens hj ⟨q, hq'⟩ hqM, ?_⟩
    rw [List.getD_eq_getElem _ _ (by simpa [natsOf] using hj), List.getElem_map,
      decMat_sigmaM hρ'.valid hroot, ← List.getD_eq_getElem _ _ (by simpa [natsOf] using hj),
      natsOf_spec hρ gens hj ⟨q, hq⟩ hqM]
  rw [sysL_eq_zero_iff hρ'.valid, unvecR_vecR]
  constructor
  · intro h M hM q hq hq' hqM
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hM
    have hj' := h ⟨j, hlen ▸ hj⟩
    obtain ⟨h1, h2⟩ := hdec j hj q hq hq' hqM
    rw [h1, h2] at hj'
    rw [twistHom_val]
    cases dual
    · exact hj'
    · simp only [↓reduceIte] at hj' ⊢
      have hX := mul_transpose_inv_transpose _ (isUnit_det_map σ (ρ ⟨q, hq⟩))
      calc ((ρ' ⟨q, hq'⟩ : GL (Fin a') _) : Matrix (Fin a') (Fin a') _) * T
          = ((ρ' ⟨q, hq'⟩ : GL (Fin a') _) : Matrix (Fin a') (Fin a') _) * T *
              ((((ρ ⟨q, hq⟩ : GL (Fin a) _) : Matrix (Fin a) (Fin a) _).map σ)ᵀ *
                ((((ρ ⟨q, hq⟩ : GL (Fin a) _) : Matrix (Fin a) (Fin a) _).map σ)⁻¹)ᵀ) := by
            rw [hX, Matrix.mul_one]
        _ = T * ((((ρ ⟨q, hq⟩ : GL (Fin a) _) : Matrix (Fin a) (Fin a) _).map σ)⁻¹)ᵀ := by
            rw [← Matrix.mul_assoc, hj']
  · intro h j
    have hj : (j : ℕ) < gens.length := hlen ▸ j.2
    obtain ⟨q, hq, hq', hqM⟩ := hgen j hj
    obtain ⟨h1, h2⟩ := hdec j hj q hq hq' hqM
    have hm := h _ (List.getElem_mem hj) q hq hq' hqM
    rw [twistHom_val] at hm
    rw [h1, h2]
    cases dual
    · exact hm
    · simp only [↓reduceIte] at hm ⊢
      have hX := inv_transpose_mul_transpose _ (isUnit_det_map σ (ρ ⟨q, hq⟩))
      rw [hm, Matrix.mul_assoc, hX, Matrix.mul_one]


/-! ### Cardinalities and ranks -/

theorem natCard_K {F : FieldPres} (hF : F.Valid) : Nat.card F.K = F.p ^ F.deg := by
  have : Fact F.p.Prime := ⟨hF.prime⟩
  rw [Nat.card_congr (FqLA.coord hF).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card,
    Fintype.card_fin]

theorem finite_K {F : FieldPres} (hF : F.Valid) : Finite F.K := by
  have : Fact F.p.Prime := ⟨hF.prime⟩
  exact Finite.of_equiv _ (FqLA.coord hF).toEquiv.symm

theorem eq_of_bijective_mulVec {K : Type*} [Field K] {a a' : ℕ} {T : Matrix (Fin a') (Fin a) K}
    (hT : Function.Bijective (fun y => T *ᵥ y)) : a = a' := by
  have := (LinearEquiv.ofBijective (Matrix.mulVecLin T) hT).finrank_eq
  simpa using this

theorem rank_eq_of_bijective {K : Type*} [Field K] {a a' : ℕ} {T : Matrix (Fin a') (Fin a) K}
    (hT : Function.Bijective (fun y => T *ᵥ y)) : T.rank = a' := by
  rw [Matrix.rank, LinearMap.range_eq_top.2 hT.2, finrank_top, Module.finrank_fin_fun]

theorem bijective_of_rank {K : Type*} [Field K] {a : ℕ} {T : Matrix (Fin a) (Fin a) K}
    (hT : T.rank = a) : Function.Bijective (fun y => T *ᵥ y) := by
  have hsurj : Function.Surjective T.mulVec := by
    have h : LinearMap.range T.mulVecLin = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [← Matrix.rank, hT, Module.finrank_fin_fun])
    exact LinearMap.range_eq_top.1 h
  have hu := Matrix.mulVec_surjective_iff_isUnit.1 hsurj
  exact ⟨Matrix.mulVec_injective_iff_isUnit.2 hu, hsurj⟩

/-! ### Correctness -/

/-- **Correctness of the link algorithm** (`thm:large-component`): `linkAlg` returns a diagonal link
for any two blocks of a factor in natural coordinates. -/
theorem linkAlg_spec (c₀ : ℕ) (J : LargeCompInst) (hJ : J.Valid) (loc : List LocalOut)
    (fac : List FactorOut) (coords : List CoordOut) (f : FactorOut) (s s' : ℕ)
    (hlocS : ∀ s < FlagOut.t J.flag, LocalSpec J.base.H J.flag c₀ s (loc.getD s none))
    (hfac : FactorSpec J.base.H J.flag c₀ loc fac) (hf : f ∈ fac) (hs : s ∈ f.1) (hs' : s' ∈ f.1)
    (hC : CoordSpec J.base.H J.flag loc s (coords.getD s none))
    (hC' : CoordSpec J.base.H J.flag loc s' (coords.getD s' none)) :
    LinkSpec J.base.H J.flag loc coords f (s, s', linkAlg ((J, loc, coords), f, s, s')) := by
  have : Fact J.base.p.Prime := ⟨hJ.1.prime⟩
  have hS := hJ.2
  -- the coordinates of the two blocks
  obtain ⟨⟨poly, a, ξ, nat⟩, hc⟩ : ∃ c, coords.getD s none = some c := by
    cases h : coords.getD s none with
    | none => rw [h] at hC; exact hC.elim
    | some c => exact ⟨c, rfl⟩
  obtain ⟨⟨poly', a', ξ', nat'⟩, hc'⟩ : ∃ c, coords.getD s' none = some c := by
    cases h : coords.getD s' none with
    | none => rw [h] at hC'; exact hC'.elim
    | some c => exact ⟨c, rfl⟩
  rw [hc] at hC
  rw [hc'] at hC'
  obtain ⟨sg, w, hl, -⟩ := id hC
  obtain ⟨sg', w', hl', -⟩ := id hC'
  have hst := ((hfac.support f hf).2.2 s hs).1
  have hst' := ((hfac.support f hf).2.2 s' hs').1
  obtain ⟨ρ, hρ⟩ := exists_natRep hS hst (hlocS s hst) hl hC
  obtain ⟨ρ', hρ'⟩ := exists_natRep hS hst' (hlocS s' hst') hl' hC'
  have hF := hρ.valid
  have hF' := hρ'.valid
  -- the generators of `Q_I` lie in both local components
  have hle : factorQ J.base.H f ≤ localS J.base.H J.flag loc s :=
    (hfac.image f hf s hs) ▸ le_sup_left
  have hle' : factorQ J.base.H f ≤ localS J.base.H J.flag loc s' :=
    (hfac.image f hf s' hs') ▸ le_sup_left
  have hmatQ : matGroup J.base.p J.base.d f.2.1 ≤ factorQ J.base.H f := le_sup_left
  have hgen : ∀ j (hj : j < f.2.1.length), ∃ q, q ∈ localS J.base.H J.flag loc s ∧
      q ∈ localS J.base.H J.flag loc s' ∧
      (q : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d) =
        matLin J.base.p J.base.d f.2.1[j] := by
    intro j hj
    obtain ⟨-, g, -, hg⟩ := (hfac.lifts f hf).1 _ (List.getElem_mem hj)
    have hgQ : g ∈ factorQ J.base.H f := hmatQ (Subgroup.subset_closure ⟨_, List.getElem_mem hj, hg⟩)
    exact ⟨g, hle hgQ, hle' hgQ, hg⟩
  have hgenQ : ∀ M ∈ f.2.1, ∀ q : GLin (ZMod J.base.p) (Vec J.base.p J.base.d),
      (q : Vec J.base.p J.base.d →ₗ[ZMod J.base.p] Vec J.base.p J.base.d) =
      matLin J.base.p J.base.d M → q ∈ factorQ J.base.H f :=
    fun M hM q hq => hmatQ (Subgroup.subset_closure ⟨M, hM, hq⟩)
  have hkerρ : ∀ q : localS J.base.H J.flag loc s, (q : GLin (ZMod J.base.p) (Vec J.base.p J.base.d)) ∈
      blockKer J.base.H (FlagOut.L J.base.p J.base.d J.flag s) (FlagOut.U J.base.p J.base.d J.flag s) →
      ρ q = 1 := fun q h => (hρ.ker q).2 h
  have hkerρ' : ∀ q : localS J.base.H J.flag loc s', (q : GLin (ZMod J.base.p) (Vec J.base.p J.base.d)) ∈
      blockKer J.base.H (FlagOut.L J.base.p J.base.d J.flag s') (FlagOut.U J.base.p J.base.d J.flag s') →
      ρ' q = 1 := fun q h => (hρ'.ker q).2 h
  -- the algorithm
  have hb := blkOf_eq (o := J.flag) hl hc
  have hb' := blkOf_eq (o := J.flag) hl' hc'
  have halg : linkAlg ((J, loc, coords), f, s, s') = linkSearch J.base.p J.base.budget
      (poly, a, ξ, w.getD 0 [], lSpan J.flag s) (poly', a', ξ', w'.getD 0 [], lSpan J.flag s')
      (natsOf J.base.p J.base.d (poly, a, ξ, w.getD 0 [], lSpan J.flag s) f.2.1)
      (natsOf J.base.p J.base.d (poly', a', ξ', w'.getD 0 [], lSpan J.flag s') f.2.1) := by
    unfold linkAlg
    dsimp only
    rw [hb, hb']
  -- soundness: an accepted candidate is a link
  have hsound : ∀ r ∈ linkCands J.base.p J.base.budget (poly, a, ξ, w.getD 0 [], lSpan J.flag s)
      (poly', a', ξ', w'.getD 0 [], lSpan J.flag s')
      (natsOf J.base.p J.base.d (poly, a, ξ, w.getD 0 [], lSpan J.flag s) f.2.1)
      (natsOf J.base.p J.base.d (poly', a', ξ', w'.getD 0 [], lSpan J.flag s') f.2.1),
      accept J.base.p (poly, a, ξ, w.getD 0 [], lSpan J.flag s)
        (poly', a', ξ', w'.getD 0 [], lSpan J.flag s') r = true →
      LinkSpec J.base.H J.flag loc coords f (s, s', r) := by
    intro r hr hacc
    obtain ⟨θ', -, hr'⟩ := List.mem_flatMap.1 hr
    obtain ⟨dual, -, rfl⟩ := List.mem_map.1 hr'
    simp only [accept, Bool.and_eq_true, beq_iff_eq] at hacc
    obtain ⟨⟨⟨hlen, hz⟩, haa⟩, hrank⟩ := hacc
    have hz' : (coordField J.base.p poly').dec
        (sigmaE (coordField J.base.p poly') θ' poly) = 0 := by
      have := dec_eq_zero_of_isZeroE (F := coordField J.base.p poly') hz
      rwa [MTC.Alg.dec_rd hF'] at this
    have hroot : (coordField J.base.p poly).toPoly.eval₂
        (algebraMap (ZMod J.base.p) (coordField J.base.p poly').K)
        ((coordField J.base.p poly').dec θ') = 0 := by
      rw [← hz', dec_sigmaE hF']
    -- `σ` is bijective
    have : Fact (Irreducible (coordField J.base.p poly).toPoly) := ⟨hF.irreducible⟩
    have : Fact (Irreducible (coordField J.base.p poly').toPoly) := ⟨hF'.irreducible⟩
    have : Finite (coordField J.base.p poly').K := finite_K hF'
    have hσ : Function.Bijective (AdjoinRoot.lift (algebraMap (ZMod J.base.p)
        (coordField J.base.p poly').K) ((coordField J.base.p poly').dec θ') hroot) := by
      refine (Nat.bijective_iff_injective_and_card _).2 ⟨RingHom.injective _, ?_⟩
      rw [natCard_K hF, natCard_K hF']
      simp [FieldPres.deg, hlen]
    subst haa
    have hT := bijective_of_rank (by rw [← FqLA.rank_eq hF']; exact hrank)
    refine linkSpec_of hs hs' hl hl' hc hc' hρ hρ' hroot hσ hT ?_
    refine intertwines_of_gens hS hfac hf hs hs' ρ ρ' hkerρ hkerρ' _ _ ?_
    intro M hM q hq hq' hqM
    have hker := headD_kernel_mem hF'
      ((natsOf J.base.p J.base.d (poly', a, ξ', w'.getD 0 [], lSpan J.flag s') f.2.1).length *
        (a * a)) (a * a)
      (sysL (coordField J.base.p poly') a a dual
        ((natsOf J.base.p J.base.d (poly, a, ξ, w.getD 0 [], lSpan J.flag s) f.2.1).map
          (sigmaM (coordField J.base.p poly') θ' a))
        (natsOf J.base.p J.base.d (poly', a, ξ', w'.getD 0 [], lSpan J.flag s') f.2.1))
    rw [show decVec (coordField J.base.p poly').dec (a * a) _ = vecR (decMat
        (coordField J.base.p poly').dec a a (tryLink J.base.p poly' a a
          (natsOf J.base.p J.base.d (poly, a, ξ, w.getD 0 [], lSpan J.flag s) f.2.1)
          (natsOf J.base.p J.base.d (poly', a, ξ', w'.getD 0 [], lSpan J.flag s') f.2.1) θ' dual))
        by rw [tryLink, decMat_vecToMat, vecR_unvecR]] at hker
    exact (sys_zero_iff hρ hρ' f.2.1 hgen hroot dual _).1 hker M hM q hq hq' hqM
  -- completeness: the link of `link_exists` is accepted
  have hcomp : ∃ r ∈ linkCands J.base.p J.base.budget (poly, a, ξ, w.getD 0 [], lSpan J.flag s)
      (poly', a', ξ', w'.getD 0 [], lSpan J.flag s')
      (natsOf J.base.p J.base.d (poly, a, ξ, w.getD 0 [], lSpan J.flag s) f.2.1)
      (natsOf J.base.p J.base.d (poly', a', ξ', w'.getD 0 [], lSpan J.flag s') f.2.1),
      accept J.base.p (poly, a, ξ, w.getD 0 [], lSpan J.flag s)
        (poly', a', ξ', w'.getD 0 [], lSpan J.flag s') r = true := by
    have : Fact (Irreducible (coordField J.base.p poly).toPoly) := ⟨hF.irreducible⟩
    have : Fact (Irreducible (coordField J.base.p poly').toPoly) := ⟨hF'.irreducible⟩
    have : Finite (coordField J.base.p poly).K := finite_K hF
    have : Finite (coordField J.base.p poly').K := finite_K hF'
    let _ : Fintype (coordField J.base.p poly).K := Fintype.ofFinite _
    let _ : Fintype (coordField J.base.p poly').K := Fintype.ofFinite _
    obtain ⟨σ₀, dual₀, T₀, hT₀, hint₀, huniq⟩ := link_exists hS hfac hf hs hs' ρ ρ'
      hρ.classical hρ'.classical hρ.ker hρ'.ker
    set θ' := encK hF' (σ₀ (AdjoinRoot.root (coordField J.base.p poly).toPoly)) with hθ'
    have hdec : (coordField J.base.p poly').dec θ' =
        σ₀ (AdjoinRoot.root (coordField J.base.p poly).toPoly) := dec_encK hF' _
    have hcomp₀ : (σ₀ : (coordField J.base.p poly).K →+* (coordField J.base.p poly').K).comp
        (algebraMap (ZMod J.base.p) (coordField J.base.p poly).K) =
          algebraMap (ZMod J.base.p) (coordField J.base.p poly').K := RingHom.ext_zmod _ _
    have hroot : (coordField J.base.p poly).toPoly.eval₂
        (algebraMap (ZMod J.base.p) (coordField J.base.p poly').K)
        ((coordField J.base.p poly').dec θ') = 0 := by
      have h0 : (σ₀ : (coordField J.base.p poly).K →+* (coordField J.base.p poly').K)
          ((coordField J.base.p poly).toPoly.eval₂
            (algebraMap (ZMod J.base.p) (coordField J.base.p poly).K)
            (AdjoinRoot.root (coordField J.base.p poly).toPoly)) = 0 := by
        rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.eval₂_root, map_zero]
      rw [Polynomial.hom_eval₂, hcomp₀, RingEquiv.coe_toRingHom] at h0
      rw [hdec]
      exact h0
    have hσeq : AdjoinRoot.lift (algebraMap (ZMod J.base.p) (coordField J.base.p poly').K)
        ((coordField J.base.p poly').dec θ') hroot =
          (σ₀ : (coordField J.base.p poly).K →+* (coordField J.base.p poly').K) := by
      refine AdjoinRoot.ringHom_ext (RingHom.ext_zmod _ _) ?_
      rw [AdjoinRoot.lift_root, hdec]
      rfl
    have hint₀' : Intertwines J.base.H J.flag ρ ρ' f (twistHom (AdjoinRoot.lift (algebraMap
        (ZMod J.base.p) (coordField J.base.p poly').K) ((coordField J.base.p poly').dec θ')
        hroot) dual₀) T₀ := by rw [hσeq]; exact hint₀
    -- the degrees and dimensions agree
    have hcard : Nat.card (coordField J.base.p poly).K = Nat.card (coordField J.base.p poly').K :=
      Nat.card_congr σ₀.toEquiv
    rw [natCard_K hF, natCard_K hF'] at hcard
    have hdeg : (coordField J.base.p poly).deg = (coordField J.base.p poly').deg :=
      Nat.pow_right_injective hF.prime.two_le hcard
    have hlen : poly.length = poly'.length := by
      have h1 := hF.deg_pos
      have h2 := hF'.deg_pos
      simp only [FieldPres.deg] at hdeg h1 h2
      omega
    have haa : a = a' := eq_of_bijective_mulVec hT₀
    -- the candidate is listed
    have hbud : J.base.p ^ (coordField J.base.p poly').deg ≤ J.base.budget := by
      have hcardN := Nat.card_congr (Equiv.ofBijective _ hρ'.bij)
      rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, natCard_K hF', Nat.card_eq_fintype_card,
        Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin, ← pow_mul] at hcardN
      have hN := Nat.pow_right_injective hF.prime.two_le hcardN
      have ha' : 1 ≤ a' := le_trans (by norm_num) hρ'.classical.1
      have hdegd : (coordField J.base.p poly').deg ≤ J.base.d := by
        calc (coordField J.base.p poly').deg ≤ (coordField J.base.p poly').deg * a' :=
              Nat.le_mul_of_pos_right _ ha'
          _ = coordN w' := hN.symm
          _ ≤ J.base.d := hρ'.small
      exact le_trans (Nat.pow_le_pow_right hF.prime.pos hdegd) hJ.1.budget
    have hθmem : θ' ∈ cands J.base.p (poly'.length - 1) J.base.budget := mem_cands hF' hbud _
    subst haa
    refine ⟨(θ', dual₀, tryLink J.base.p poly' a a
      (natsOf J.base.p J.base.d (poly, a, ξ, w.getD 0 [], lSpan J.flag s) f.2.1)
      (natsOf J.base.p J.base.d (poly', a, ξ', w'.getD 0 [], lSpan J.flag s') f.2.1) θ' dual₀),
      List.mem_flatMap.2 ⟨θ', hθmem, List.mem_map.2 ⟨dual₀, by cases dual₀ <;> simp, rfl⟩⟩, ?_⟩
    -- the kernel vector
    set A := sysL (coordField J.base.p poly') a a dual₀
      ((natsOf J.base.p J.base.d (poly, a, ξ, w.getD 0 [], lSpan J.flag s) f.2.1).map
        (sigmaM (coordField J.base.p poly') θ' a))
      (natsOf J.base.p J.base.d (poly', a, ξ', w'.getD 0 [], lSpan J.flag s') f.2.1) with hA
    set n := (natsOf J.base.p J.base.d (poly', a, ξ', w'.getD 0 [], lSpan J.flag s') f.2.1).length *
      (a * a) with hn
    have hT₀ker : decMat (coordField J.base.p poly').dec n (a * a) A *ᵥ vecR T₀ = 0 :=
      (sys_zero_iff hρ hρ' f.2.1 hgen hroot dual₀ T₀).2 fun M hM q hq hq' hqM =>
        hint₀' q hq hq' (hgenQ M hM q hqM)
    have hT₀ne : vecR T₀ ≠ 0 := by
      intro h0
      have : T₀ = 0 := by rw [← unvecR_vecR T₀, h0]; rfl
      have ha := lt_of_lt_of_le (by norm_num : 0 < 64) hρ.classical.1
      have := hT₀.1 (a₁ := Pi.single ⟨0, ha⟩ 1) (a₂ := 0) (by simp [this])
      have := congrFun this ⟨0, ha⟩
      simp at this
    set t₁ := (FqLA.kernel (coordField J.base.p poly') n (a * a) A).headD [] with ht₁
    have ht₁ker := headD_kernel_mem hF' n (a * a) A
    have ht₁ne := headD_kernel_ne_zero hF' n (a * a) A hT₀ker hT₀ne
    set T₁ := unvecR (decVec (coordField J.base.p poly').dec (a * a) t₁) with hT₁
    have hT₁int : Intertwines J.base.H J.flag ρ ρ' f (twistHom (AdjoinRoot.lift (algebraMap
        (ZMod J.base.p) (coordField J.base.p poly').K) ((coordField J.base.p poly').dec θ')
        hroot) dual₀) T₁ := by
      refine intertwines_of_gens hS hfac hf hs hs' ρ ρ' hkerρ hkerρ' _ _ ?_
      intro M hM q hq hq' hqM
      rw [← vecR_unvecR (decVec (coordField J.base.p poly').dec (a * a) t₁)] at ht₁ker
      exact (sys_zero_iff hρ hρ' f.2.1 hgen hroot dual₀ T₁).1 ht₁ker M hM q hq hq' hqM
    rw [hσeq] at hT₁int
    obtain ⟨c, hc₁⟩ := huniq T₁ hT₁int
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply ht₁ne
      rw [← vecR_unvecR (decVec (coordField J.base.p poly').dec (a * a) t₁), ← hT₁, hc₁, zero_smul]
      rfl
    have hT₁bij : Function.Bijective (fun y => T₁ *ᵥ y) := by
      rw [hc₁]
      refine ⟨fun y z h => hT₀.1 ?_, fun y => ?_⟩
      · simp only [Matrix.smul_mulVec] at h
        exact smul_right_injective _ hc0 h
      · obtain ⟨z, hz⟩ := hT₀.2 (c⁻¹ • y)
        refine ⟨z, ?_⟩
        simp only [Matrix.smul_mulVec] at hz ⊢
        rw [hz, smul_smul, mul_inv_cancel₀ hc0, one_smul]
    have hrank : FqLA.rank (coordField J.base.p poly') a a (tryLink J.base.p poly' a a
        (natsOf J.base.p J.base.d (poly, a, ξ, w.getD 0 [], lSpan J.flag s) f.2.1)
        (natsOf J.base.p J.base.d (poly', a, ξ', w'.getD 0 [], lSpan J.flag s') f.2.1) θ' dual₀) =
        a := by
      rw [FqLA.rank_eq hF', tryLink, decMat_vecToMat]
      exact rank_eq_of_bijective hT₁bij
    simp only [accept, Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨⟨hlen, isZeroE_rd hF' ?_⟩, trivial⟩, hrank⟩
    rw [dec_sigmaE hF']
    exact hroot
  -- conclusion
  rw [halg]
  unfold linkSearch
  obtain ⟨r₀, hr₀, hacc₀⟩ := hcomp
  cases hfind : (linkCands J.base.p J.base.budget (poly, a, ξ, w.getD 0 [], lSpan J.flag s)
      (poly', a', ξ', w'.getD 0 [], lSpan J.flag s')
      (natsOf J.base.p J.base.d (poly, a, ξ, w.getD 0 [], lSpan J.flag s) f.2.1)
      (natsOf J.base.p J.base.d (poly', a', ξ', w'.getD 0 [], lSpan J.flag s') f.2.1)).find?
      (accept J.base.p (poly, a, ξ, w.getD 0 [], lSpan J.flag s)
        (poly', a', ξ', w'.getD 0 [], lSpan J.flag s')) with
  | none =>
    exact absurd hacc₀ (by simpa using List.find?_eq_none.1 hfind r₀ hr₀)
  | some r =>
    exact hsound r (List.mem_of_find?_eq_some hfind) (List.find?_some hfind)

end GroupIso.MatrixGroup.LCLink

namespace GroupIso.MatrixGroup.LC

open Turing.MultiTapeTM

/-- **The diagonal links in natural coordinates** (item 4, `thm:large-component`; proof `thm:large-component`). Given the instance, local outputs satisfying item 1, factors satisfying item 2, a
factor `Q_I` and two blocks `s, s' ∈ I` with natural coordinates (`CoordSpec`), one can compute in
time `p^{O(d)}·poly(insize)` a field isomorphism `σ : K_s → K_{s'}` (the image `θ'` of the
generator of `K_s`), the natural/dual alternative and an invertible intertwiner `T` over `K_{s'}`
with `N_{s'}(q) = T σ(N_s(q)) T⁻¹`, respectively `T σ(N_s(q))^{-t} T⁻¹`, for every `q ∈ Q_I`
(`LinkSpec`).

Proof. The algorithm is `LCLink.linkAlg` (polynomial time: `LCLink.linkAlg_polyTime`): it
computes the natural matrices of the listed generators of `Q_I` at both blocks, enumerates the
elements `θ'` of `K_{s'}` (at most `p^d ≤ budget` of them) and both alternatives, solves the
linear intertwiner equations on the generators, and accepts the first candidate for which `θ'` is
a root of the polynomial of `K_s`, the degrees and dimensions agree and the first kernel vector
has full rank (`LCLink.linkAlg_spec`). Any accepted candidate is a link, since `Q_I` is generated
by its listed lifts and `O_p(H)`, which acts trivially on the blocks
(`LCLink.intertwines_of_gens`). Some candidate is accepted: by [Ste60, §§3.2–3.6] with [KL90,
Prop 2.9.1] (`Cited.steinberg60_iso_semilinear`) the identification `q ↦ q` is induced, up to
scalars, by a semilinear map or one composed with the dual; the scalar discrepancy is a
homomorphism from the perfect group `Q_I/O_p(H)` to `K_{s'}^×`, hence trivial (`thm:large-component`, `LCLink.link_core`); and the intertwiner is unique up to scalars, so every nonzero
solution has full rank (`LCLink.link_unique`, from `LCLink.classical_centralizer_scalar`).

Proved. Cited: `Cited.steinberg60_iso_semilinear`. -/
theorem diagonal_link : ∃ alg : (LargeCompInst × List LocalOut × List CoordOut) ×
      FactorOut × ℕ × ℕ → LinkData,
    ComputableInPolyTime alg (encPair (encPair LargeCompInst.enc
        (encPair (encList encLocalOut) (encList encCoordOut)))
      (encPair encFactorOut (encPair encUnary encUnary))) encLinkData ∧
      ∀ (c₀ : ℕ) (J : LargeCompInst), J.Valid →
        ∀ (loc : List LocalOut) (fac : List FactorOut) (coords : List CoordOut) (f : FactorOut)
          (s s' : ℕ), loc.length = FlagOut.t J.flag →
        (∀ s < FlagOut.t J.flag, LocalSpec J.base.H J.flag c₀ s (loc.getD s none)) →
        FactorSpec J.base.H J.flag c₀ loc fac → f ∈ fac → s ∈ f.1 → s' ∈ f.1 →
        CoordSpec J.base.H J.flag loc s (coords.getD s none) →
        CoordSpec J.base.H J.flag loc s' (coords.getD s' none) →
        LinkSpec J.base.H J.flag loc coords f (s, s', alg ((J, loc, coords), f, s, s')) :=
  ⟨LCLink.linkAlg, LCLink.linkAlg_polyTime,
    fun c₀ J hJ loc fac coords f s s' _ hlocS hfac hf hs hs' hC hC' =>
      LCLink.linkAlg_spec c₀ J hJ loc fac coords f s s' hlocS hfac hf hs hs' hC hC'⟩

end GroupIso.MatrixGroup.LC
