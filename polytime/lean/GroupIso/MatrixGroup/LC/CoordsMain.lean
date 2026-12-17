import GroupIso.MatrixGroup.LC.CoordsGroup
import GroupIso.MatrixGroup.LC.CoordsPolyTime
import GroupIso.MatrixGroup.LC.SelClassical

/-!
# `thm:large-component`, item 4: correctness of the coordinate algorithm

`matrix:local-structural-input-its-construction`, `thm:large-component`. The proof of `LC.classical_coords` (in
`GroupIso.MatrixGroup.LC.Steps`) from the algorithm `W3Coords.coordAlg`:

* `blockMat_eq`: the listed matrices `x_j = blockMat …` are the matrices on `X_s` of the listed
  generators of `Ŝ_s` (for every `CoordRep` homomorphism `x`).
* `card_test`: the order computed by the test is `|Ŝ_s/Ker_s|`.
* `fullyDeleted_le`: a fully deleted module of `Alt_m` of dimension `n` has `m ≤ n + 2`.
* `coordAlg_spec`: on a classical block the test passes (`classical_card_dvd`) and the output
  satisfies `CoordSpec` (`NatHyp.natCoords_spec`); on a fully deleted block it fails
  (`alt_card_not_dvd`), and on a bounded block the output is `none`.
-/

namespace GroupIso.MatrixGroup.W3Coords

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg GroupIso.MatrixGroup.LCLink
  GroupIso.MatrixGroup.LC Turing.MultiTapeTM

/-! ### The matrices on the constituent -/

section Block

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- **The matrix on the first copy** of a listed element is the matrix of every `CoordRep`
homomorphism. -/
theorem blockMat_eq {s : ℕ} {w : List (List FVec)}
    (hb : BasOK (FlagOut.L p d o s) (FlagOut.U p d o s) (allCoord (p := p) (d := d) w))
    (hM : 0 < coordM w) {A : Subgroup (GLin (ZMod p) (Vec p d))}
    {x : A →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)}
    (hx : CoordRep (FlagOut.L p d o s) A w x) (q : A) {M : FMat}
    (hq : ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M) :
    decMat (decFp p) (coordN w) (coordN w) (blockMat p d (w.getD 0 []) (lSpan o s) M) = x q := by
  have hL := vecSpan_lSpan p d o s
  have hcv : ∀ k : ℕ, coordVec (p := p) (d := d) w 0 k =
      decVec (decFp p) d ((w.getD 0 []).getD k []) := fun k => rfl
  have hq' : ∀ v, ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) v =
      decMat (decFp p) d d M *ᵥ v := fun v => by rw [hq]; rfl
  have hex : ∀ k : Fin (w.getD 0 []).length,
      decMat (decFp p) d d M *ᵥ decVec (decFp p) d ((w.getD 0 []).getD k []) ∈
        vecSpan p d (w.getD 0 []) ⊔ vecSpan p d (lSpan o s) := by
    intro k
    have h1 := hx q 0 hM ⟨k, k.2⟩
    rw [hq', hcv] at h1
    rw [hL]
    have h2 : ∑ l, x q l ⟨k, k.2⟩ • coordVec (p := p) (d := d) w 0 l ∈
        vecSpan p d (w.getD 0 []) := by
      refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
      rw [hcv]
      refine mem_vecSpan_of_mem ?_
      rw [List.getD_eq_getElem _ _ l.2]
      exact List.getElem_mem _
    have := Submodule.add_mem_sup h2 h1
    rwa [add_sub_cancel] at this
  have hbm := blockMat_spec (p := p) (d := d) (Lsp := lSpan o s) hex
  rw [hL] at hbm
  refine coordRep_unique hb hM (u := ((q : GLin (ZMod p) (Vec p d)) :
    Vec p d →ₗ[ZMod p] Vec p d)) (fun k => ?_) (hx q 0 hM)
  have := hbm k
  rw [← hq'] at this
  exact this

end Block

/-! ### Fully deleted modules -/

/-- A fully deleted module of `Alt_m` of dimension `n` has `m ≤ n + 2`
(`dim P_aug = m - 1`, and `P_aug ∩ K·1` has dimension at most one). -/
theorem fullyDeleted_le {p n : ℕ} [Fact p.Prime] {S : Type*} [Group S]
    {ρ : S →* (Vec p n →ₗ[ZMod p] Vec p n)} {m : ℕ} (h : IsFullyDeletedModule ρ m) : m ≤ n + 2 := by
  obtain ⟨-, π, hmap, hker, -⟩ := h
  -- `dim P_aug ≥ m - 1`
  have haug : m ≤ finrank (ZMod p) (augSub (ZMod p) m) + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (∑ i : Fin m, LinearMap.proj (R := ZMod p)
      (φ := fun _ : Fin m => ZMod p) i)
    have h2 := Submodule.finrank_le (LinearMap.range (∑ i : Fin m, LinearMap.proj (R := ZMod p)
      (φ := fun _ : Fin m => ZMod p) i))
    rw [Module.finrank_self] at h2
    rw [Module.finrank_fin_fun] at h1
    unfold augSub
    omega
  -- rank-nullity on `P_aug`
  have hrn := LinearMap.finrank_range_add_finrank_ker (π.domRestrict (augSub (ZMod p) m))
  have hrange : LinearMap.range (π.domRestrict (augSub (ZMod p) m)) = ⊤ := by
    rw [LinearMap.range_domRestrict, hmap]
  rw [hrange, finrank_top, Module.finrank_fin_fun] at hrn
  have hkerle : finrank (ZMod p) (LinearMap.ker (π.domRestrict (augSub (ZMod p) m))) ≤ 1 := by
    rw [LinearMap.ker_domRestrict]
    have hc : finrank (ZMod p) (constSub (ZMod p) m) ≤ 1 := by
      unfold constSub
      have := finrank_span_le_card (R := ZMod p) ({fun _ => (1 : ZMod p)} : Set (Fin m → ZMod p))
      simpa using this
    have hle : ((LinearMap.ker π).comap (augSub (ZMod p) m).subtype).map
        (augSub (ZMod p) m).subtype ≤ constSub (ZMod p) m := by
      rintro _ ⟨v, hv, rfl⟩
      have : (v : Fin m → ZMod p) ∈ augSub (ZMod p) m ⊓ LinearMap.ker π := ⟨v.2, hv⟩
      rw [hker] at this
      exact this.2
    have := Submodule.finrank_mono hle
    rw [Submodule.finrank_map_subtype_eq] at this
    omega
  omega

/-! ### Correctness -/

/-- A subgroup generated by `s` is generated, as a group, by the preimage of `s`. -/
theorem top_eq_closure_preimage {G : Type*} [Group G] {A : Subgroup G} {s : Set G}
    (hA : A = Subgroup.closure s) :
    (⊤ : Subgroup A) = Subgroup.closure (((↑) : A → G) ⁻¹' s) := by
  subst hA
  exact Subgroup.closure_closure_coe_preimage.symm

section Spec

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}
  {ordA : PermGrp → ℕ}

/-- **Correctness of `coordsOf`** for an unbounded block `s` with local output `(sg, w)`. -/
theorem coordsOf_spec (hord : ∀ I : PermGrp, I.Valid → ordA I = Nat.card I.G)
    (hS : FlagOut.Spec p d o H) {budget : ℕ} (hbud : p ^ d ≤ budget) {c₀ : ℕ} (hc₀ : 73 ≤ c₀)
    {loc : List LocalOut} {s : ℕ} (hs : s < FlagOut.t o) {sg : List FMat} {w : List (List FVec)}
    (hsw : loc.getD s none = some (sg, w)) (hloc : LocalSpec H o c₀ s (some (sg, w))) :
    (IsClassicalLocal H o loc s →
      CoordSpec H o loc s (coordsOf ordA p d budget (w.getD 0 []) (lSpan o s) sg)) ∧
    (¬ IsClassicalLocal H o loc s →
      coordsOf ordA p d budget (w.getD 0 []) (lSpan o s) sg = none) := by
  obtain ⟨hunb, hlifts, hSstab, -, hidx, -, hco, hconst⟩ := hloc
  have hA := localS_eq_of_getD (H := H) (o := o) hsw
  rw [← hA] at hSstab hidx hconst
  -- the first copy
  have hM : 0 < coordM w := by
    by_contra h0
    have h1 := hco.card
    have h2 := Submodule.finrank_lt_finrank_of_lt (flag_U_le H o hS s hs).1
    simp only [FlagOut.dim] at h1
    rw [Nat.eq_zero_of_not_pos h0, zero_mul] at h1
    omega
  have hds : coordN w ≤ FlagOut.dim p d o s := by
    calc coordN w ≤ coordM w * coordN w := Nat.le_mul_of_pos_left _ hM
      _ = FlagOut.dim p d o s := hco.card
  have hsmall : coordN w ≤ d := by
    refine hds.trans ?_
    unfold FlagOut.dim
    have := Submodule.finrank_le (FlagOut.U p d o s)
    rw [Module.finrank_fin_fun] at this
    omega
  have hLU := (flag_U_le H o hS s hs).1.le
  have hb := allCoord_basOK hco hLU rfl
  have hLH : ∀ h ∈ H, (FlagOut.L p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
      FlagOut.L p d o s := fun h hh => flag_L_map H o hS s hs h hh
  -- the constituent
  obtain ⟨x₀, hx₀, hN₀, ρ₀, hρ₀, hstd⟩ := hconst
  have hker : ∀ q, x₀ q = 1 ↔ (q : GLin (ZMod p) (Vec p d)) ∈
      blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) :=
    coordRep_eq_one_iff hco hb hM hx₀ hSstab hLH
  -- the listed matrices
  set xs := sg.map (blockMat p d (w.getD 0 []) (lSpan o s)) with hxs
  have hgen1 : ∀ M ∈ sg, ∃ q : localS H o loc s,
      ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M := by
    intro M hM'
    obtain ⟨-, g, -, hg⟩ := hlifts M hM'
    refine ⟨⟨g, ?_⟩, hg⟩
    rw [hA]
    exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨M, hM', hg⟩)
  have hxsgen : ∀ X ∈ xs, ∃ q : localS H o loc s, x₀ q = decMat (decFp p) (coordN w) (coordN w) X := by
    intro X hX
    obtain ⟨M, hM', rfl⟩ := List.mem_map.1 hX
    obtain ⟨q, hq⟩ := hgen1 M hM'
    exact ⟨q, (blockMat_eq hb hM hx₀ q hq).symm⟩
  let S₁ : Set (GLin (ZMod p) (Vec p d)) :=
    {g | ∃ M ∈ sg, (g : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M}
  have hAcl : localS H o loc s =
      Subgroup.closure (S₁ ∪ (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) : Set _)) := by
    rw [hA, Subgroup.closure_union, Subgroup.closure_eq]
    rfl
  have hsgen : ∀ q : localS H o loc s, (q : GLin (ZMod p) (Vec p d)) ∈
      S₁ ∪ (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) : Set _) →
      (q : GLin (ZMod p) (Vec p d)) ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ∨
        ∃ X ∈ xs, x₀ q = decMat (decFp p) (coordN w) (coordN w) X := by
    rintro q (⟨M, hM', hq⟩ | hq)
    · exact Or.inr ⟨_, List.mem_map_of_mem hM', (blockMat_eq hb hM hx₀ q hq).symm⟩
    · exact Or.inl hq
  have hcard := card_genL_eq x₀ hker hAcl hsgen hxsgen
  have hinv : ∀ X ∈ xs, ∃ g, LCLinks.IsLift p (coordN w) X g := by
    intro X hX
    obtain ⟨q, hq⟩ := hxsgen X hX
    refine ⟨psiHom x₀ q, ?_⟩
    show matLin p (coordN w) X = _
    rw [psiHom_val, hq]
    rfl
  have hbn : p ^ (coordN w) ≤ budget :=
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hsmall).trans hbud
  obtain ⟨hvalid, hcardP⟩ := permOf_spec hbn hinv
  have hN : ordA (permOf p (coordN w) budget xs) =
      Nat.card (localS H o loc s ⧸ (blockKer H (FlagOut.L p d o s)
        (FlagOut.U p d o s)).subgroupOf (localS H o loc s)) := by
    rw [hord _ hvalid, hcardP, hcard]
  have htest : isClassicalTest ordA p (coordN w) budget xs = true ↔
      p ^ ((coordN w) + 2) ∣ Nat.card (localS H o loc s ⧸ (blockKer H (FlagOut.L p d o s)
        (FlagOut.U p d o s)).subgroupOf (localS H o loc s)) := by
    unfold isClassicalTest
    rw [hN, decide_eq_true_iff, Nat.lt_one_iff, Nat.dvd_iff_mod_eq_zero]
  have hcodef : coordsOf ordA p d budget (w.getD 0 []) (lSpan o s) sg =
      if isClassicalTest ordA p (coordN w) budget xs then some (natCoords p (coordN w) budget xs) else none := rfl
  rw [hcodef]
  constructor
  · intro hcl
    obtain ⟨sg₁, w₁, hsw₁, x₁, hx₁, hN₁, ρ₁, hρ₁, hcn⟩ := hcl
    obtain ⟨rfl, rfl⟩ : sg = sg₁ ∧ w = w₁ := by
      rw [hsw] at hsw₁; exact Prod.mk.inj (Option.some.inj hsw₁)
    obtain rfl : x₁ = x₀ := coordRep_eq hb hM hx₁ hx₀
    obtain ⟨K', fK, fiK, aK, a', e, T', hT', h1', h2'⟩ := hcn
    -- the action on the constituent is faithful
    have hρinj : Function.Injective ρ₁ := by
      rw [injective_iff_map_eq_one]
      intro z hz
      induction z using QuotientGroup.induction_on with
      | H q =>
        rw [hρ₁] at hz
        have hxq : x₁ q = 1 := Matrix.toLin'.injective (by rw [hz, Matrix.toLin'_one]; rfl)
        exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.2 ((hker q).1 hxq))
    obtain ⟨eT⟩ := LCSel.nonempty_mulEquiv_of_faithful ρ₁ hρinj e T' h1' h2'
    have hcardT : Nat.card (localS H o loc s ⧸ (blockKer H (FlagOut.L p d o s)
        (FlagOut.U p d o s)).subgroupOf (localS H o loc s)) = Nat.card T' :=
      Nat.card_congr eT.toEquiv
    -- the natural dimension
    set f := finrank (ZMod p) K' with hf
    have hKcard : Nat.card K' = p ^ f := by
      rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    have hnf : coordN w = a' * f := by
      have := e.finrank_eq
      rw [Module.finrank_fin_fun, Module.finrank_pi_fintype] at this
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using this
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hcardA : (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex
        (localS H o loc s) ≤ p ^ (f * (a' * a')) := by
      rw [Subgroup.relIndex, Subgroup.index_eq_card, hcardT]
      calc Nat.card T' ≤ Nat.card (GL (Fin a') K') := Subgroup.card_le_card_group T'
        _ ≤ Nat.card (Matrix (Fin a') (Fin a') K') :=
            Nat.card_le_card_of_injective _ Units.val_injective
        _ = p ^ (f * (a' * a')) := by
            rw [Matrix, Nat.card_fun, Nat.card_fun, hKcard, Nat.card_eq_fintype_card,
              Fintype.card_fin, ← pow_mul, ← pow_mul]
    have hKA : blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ≤ localS H o loc s := by
      rw [hA]; exact le_sup_right
    have hmul := Subgroup.relIndex_mul_relIndex
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) (localS H o loc s)
      (stabSub H (FlagOut.U p d o s)) hKA hSstab
    have hunb' : p ^ (c₀ * FlagOut.dim p d o s) <
        (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).relIndex
          (stabSub H (FlagOut.U p d o s)) := lt_of_not_ge hunb
    have hlt : p ^ (c₀ * FlagOut.dim p d o s) <
        p ^ (f * (a' * a') + 5 * FlagOut.dim p d o s) := by
      rw [pow_add]
      calc p ^ (c₀ * FlagOut.dim p d o s) < _ := hunb'
        _ = _ := hmul.symm
        _ ≤ p ^ (f * (a' * a')) * p ^ (5 * FlagOut.dim p d o s) := Nat.mul_le_mul hcardA hidx
    have hexp := (Nat.pow_lt_pow_iff_right (by omega)).1 hlt
    have hfa : f * (a' * a') ≤ FlagOut.dim p d o s * a' := by
      calc f * (a' * a') = (a' * f) * a' := by ring
        _ = coordN w * a' := by rw [hnf]
        _ ≤ FlagOut.dim p d o s * a' := Nat.mul_le_mul_right _ hds
    have hds1 : 1 ≤ FlagOut.dim p d o s := by
      have := Submodule.finrank_lt_finrank_of_lt (flag_U_le H o hS s hs).1
      simp only [FlagOut.dim]
      omega
    have ha' : c₀ < a' + 5 := by
      have : FlagOut.dim p d o s * c₀ < FlagOut.dim p d o s * (a' + 5) := by nlinarith
      exact Nat.lt_of_mul_lt_mul_left this
    have ha68 : 68 ≤ a' := by omega
    -- the test passes
    have hpass : isClassicalTest ordA p (coordN w) budget xs = true := by
      rw [htest, hcardT, hnf]
      have := classical_card_dvd (p := p) (by omega : 64 ≤ a') hT'
      rwa [mul_comm f a'] at this
    simp only [hpass, ↓reduceIte]
    -- the hypotheses of `natCoords_spec`
    have hcomm : ∀ M : Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p),
        (∀ X ∈ xs, decMat (decFp p) (coordN w) (coordN w) X * M =
          M * decMat (decFp p) (coordN w) (coordN w) X) ↔
        ∀ g ∈ Set.range x₁, g * M = M * g := by
      intro M
      constructor
      · intro hM'
        let C : Subgroup (localS H o loc s) :=
          { carrier := {q | x₁ q * M = M * x₁ q}
            one_mem' := by simp
            mul_mem' := fun {q r} hq hr => by
              show x₁ (q * r) * M = M * x₁ (q * r)
              rw [map_mul, Matrix.mul_assoc, hr, ← Matrix.mul_assoc, hq, Matrix.mul_assoc]
            inv_mem' := fun {q} hq => by
              show x₁ q⁻¹ * M = M * x₁ q⁻¹
              have h1 : x₁ q⁻¹ * x₁ q = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
              have h2 : x₁ q * x₁ q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
              calc x₁ q⁻¹ * M = x₁ q⁻¹ * M * (x₁ q * x₁ q⁻¹) := by rw [h2, Matrix.mul_one]
                _ = x₁ q⁻¹ * (x₁ q * M) * x₁ q⁻¹ := by
                    rw [show x₁ q * M = M * x₁ q from hq]; simp only [Matrix.mul_assoc]
                _ = M * x₁ q⁻¹ := by
                    rw [← Matrix.mul_assoc, h1, Matrix.one_mul] }
        have htop : C = ⊤ := by
          rw [eq_top_iff]
          have hcl : (⊤ : Subgroup (localS H o loc s)) = Subgroup.closure
              (((↑) : localS H o loc s → GLin (ZMod p) (Vec p d)) ⁻¹'
                (S₁ ∪ (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) : Set _))) := by
            exact top_eq_closure_preimage hAcl
          rw [hcl, Subgroup.closure_le]
          intro q hq
          rcases hsgen q hq with hk | ⟨X, hX, hxX⟩
          · show x₁ q * M = M * x₁ q
            rw [(hker q).2 hk, Matrix.one_mul, Matrix.mul_one]
          · show x₁ q * M = M * x₁ q
            rw [hxX]; exact hM' X hX
        rintro _ ⟨q, rfl⟩
        have : q ∈ C := htop ▸ Subgroup.mem_top q
        exact this
      · intro hg X hX
        obtain ⟨q, hq⟩ := hxsgen X hX
        rw [← hq]
        exact hg _ ⟨q, rfl⟩
    have hNat : NatHyp xs e T' (Set.range x₁) := by
      refine ⟨hcomm, ha68, hT', ?_, ?_⟩
      · rintro _ ⟨q, rfl⟩
        obtain ⟨t, ht, hte⟩ := h1' (QuotientGroup.mk q)
        refine ⟨t, ht, fun y => ?_⟩
        have := hte (e y)
        rwa [hρ₁, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply] at this
      · intro t ht
        obtain ⟨z, hz⟩ := h2' t ht
        obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
        refine ⟨x₁ q, ⟨q, rfl⟩, fun y => ?_⟩
        have := hz (e y)
        rwa [hρ₁, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply] at this
    have hX : ∀ X ∈ xs, ∀ i j, ((X.getD i []).getD j []).length ≤ 1 := by
      intro X hX i j
      obtain ⟨M, -, rfl⟩ := List.mem_map.1 hX
      exact blockMat_entry_len d _ _ _ i j
    obtain ⟨hFv, hbij, ⟨T, hTc, hT1, hT2⟩, hlen, hnat⟩ := hNat.natCoords_spec hbn hX
    refine ⟨sg, w, hsw, hFv, hbij, fun x hx => ?_⟩
    obtain rfl : x = x₁ := coordRep_eq hb hM hx hx₀
    refine ⟨⟨T, hTc, fun q => ?_, fun t ht => ?_⟩, by simp [hxs], ?_⟩
    · obtain ⟨t, ht, h⟩ := hT1 _ ⟨q, rfl⟩
      exact ⟨t, ht, h⟩
    · obtain ⟨_, ⟨q, rfl⟩, h⟩ := hT2 t ht
      exact ⟨q, h⟩
    · intro j hj q hq y
      have hjx : j < xs.length := by rw [hxs, List.length_map]; exact hj
      have hxj : xs[j] = blockMat p d (w.getD 0 []) (lSpan o s) sg[j] := by simp [hxs]
      have hxq : x q = decMat (decFp p) (coordN w) (coordN w) xs[j] := by
        rw [hxj]; exact (blockMat_eq hb hM hx₀ q hq).symm
      rw [hxq]
      exact hnat j hjx (hxq ▸ ⟨q, rfl⟩) y
  · intro hncl
    rcases hstd with hcn | ⟨m, hfd⟩
    · exact absurd ⟨sg, w, hsw, x₀, hx₀, hN₀, ρ₀, hρ₀, hcn⟩ hncl
    · have hmle := fullyDeleted_le hfd
      obtain ⟨ι, -⟩ := hfd
      have hcardA := Nat.card_congr ι.toEquiv
      have hnot := alt_card_not_dvd (Fact.out : p.Prime) hmle
      rw [← hcardA, ← htest] at hnot
      simp [hnot]

end Spec

/-- **Correctness of `coordAlg`** (`matrix:local-structural-input-its-construction`, `thm:large-component`), for `c₀ ≥ 73`. -/
theorem coordAlg_spec {ordA : PermGrp → ℕ} (hord : ∀ I : PermGrp, I.Valid → ordA I = Nat.card I.G)
    {c₀ : ℕ} (hc₀ : 73 ≤ c₀) (J : LargeCompInst) (hJ : J.Valid) (loc : List LocalOut) (s : ℕ)
    (hs : s < FlagOut.t J.flag) (hloc : LocalSpec J.base.H J.flag c₀ s (loc.getD s none)) :
    (IsClassicalLocal J.base.H J.flag loc s →
      CoordSpec J.base.H J.flag loc s (coordAlg ordA ((J, loc), s))) ∧
    (¬ IsClassicalLocal J.base.H J.flag loc s → coordAlg ordA ((J, loc), s) = none) := by
  have : Fact J.base.p.Prime := ⟨hJ.1.prime⟩
  cases hsw : loc.getD s none with
  | none =>
    have halg : coordAlg ordA ((J, loc), s) = none := by
      simp only [coordAlg, hsw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨sg, w, h, _⟩ => ?_, fun _ => halg⟩
    rw [hsw] at h
    cases h
  | some sw =>
    obtain ⟨sg, w⟩ := sw
    have halg : coordAlg ordA ((J, loc), s) =
        coordsOf ordA J.base.p J.base.d J.base.budget (w.getD 0 []) (lSpan J.flag s) sg := by
      simp only [coordAlg, hsw, Option.isSome_some, ↓reduceIte, Option.getD_some]
    rw [halg]
    rw [hsw] at hloc
    exact coordsOf_spec hord hJ.2 hJ.1.budget hc₀ hs hsw hloc

/-- **`classical_coords`** (`matrix:local-structural-input-its-construction`, `thm:large-component`), with `c₁ = 73`: the algorithm
`coordAlg` with the order algorithm of `Cited.sims71_order`. -/
theorem coords_exists : ∃ c₁ : ℕ, ∀ c₀ ≥ c₁,
    ∃ alg : (LargeCompInst × List LocalOut) × ℕ → CoordOut,
      ComputableInPolyTime alg (encPair (encPair LargeCompInst.enc (encList encLocalOut))
        encUnary) encCoordOut ∧
      ∀ J : LargeCompInst, J.Valid → ∀ (loc : List LocalOut) (s : ℕ), s < FlagOut.t J.flag →
        LocalSpec J.base.H J.flag c₀ s (loc.getD s none) →
        (IsClassicalLocal J.base.H J.flag loc s →
          CoordSpec J.base.H J.flag loc s (alg ((J, loc), s))) ∧
        (¬ IsClassicalLocal J.base.H J.flag loc s → alg ((J, loc), s) = none) := by
  obtain ⟨ordA, hordP, hordS⟩ := Cited.sims71_order
  exact ⟨73, fun c₀ hc₀ => ⟨coordAlg ordA, coordAlg_polyTime hordP,
    fun J hJ loc s hs hloc => coordAlg_spec hordS hc₀ J hJ loc s hs hloc⟩⟩

end GroupIso.MatrixGroup.W3Coords
