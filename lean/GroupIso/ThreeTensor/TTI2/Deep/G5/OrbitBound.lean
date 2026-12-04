import GroupIso.ThreeTensor.TTI2.Deep.G5.Faithful
import GroupIso.ThreeTensor.TTI2.Deep.G5.FpIrred
import GroupIso.ThreeTensor.TTI2.Deep.G5.Copies

/-!
# Step G5: the orbit bound of `tensor:balanced-subspace` (`tensor:G4-proof`) for Step G5 (`tensor:balanced-subspace`): "put
`f = [K : F_p]` and `a = dim_K B`. … `|H · L| ≤ p^{f m²}`. The large-component threshold and the
order bound in `lem:multiplicity-bound` give `C_* d < f a²`, whereas `f a m = dim A_k ≤ d`.
Hence `f m² ≤ f a m / C_*`."

On an argument reaching Step G5 (irreducible, no permuted decomposition) that meets the paper's
condition of Step G5 (`G5Paper`: the local component of `thm:large-component` is classical with
`|S/Z(S)| > p^{C d}` and `V_k ≅ X^{⊕ m}`, `m ≥ 2`), for `C ≥ 17`:

* `orbit_bound_core`: the natural dimension `a` of the classical group satisfies `2 C m < a`, so
  `a ≥ 68` and `m ≤ a` (`|S/Z(S)| ≤ |T| ≤ |K|^{a²} = p^{n a}` for the classical group
  `T ≤ GL(a, K)` in natural coordinates, `n = f a = dim X`, and `p^{C d} < |S/Z(S)|` with
  `d ≥ 2 dim V_k = 2 m n`);
* `card_cosets5`: a list of elements of `H` in distinct right cosets of `K = Stab_H(L)` has at
  most `|K|^{m ⌊m/2⌋} ≤ p^{dim V_k} ≤ budget` members (`orbit_card_le`, with the simplicity of `X`,
  `fp_irreducible`, and its commutant `K`, `W3Coords.classical_fp_centralizer`);
* `orbL5_le_budget`: so the orbit search of Step G5 lists at most `budget` representatives;
* `test5_iff_paper`: and the test of `g5A` is exactly the paper's condition (`W6Deep.test5_iff`
  without its proviso).

The orbit count uses the equivariant maps in `OrbitCount.lean`. The order estimate follows from `|S/Z(S)| ≤ |GL(a, K)|`.
-/

namespace GroupIso.W7Deep

open Module Matrix
open GroupIso.MatrixGroup (MatGrpInst FlagOut LocalSpec CoordsOK CoordRep IsClassicalLocal
  IsClassicalNatural IsClassicalMatrixGroup localS blockKer stabSub centralQuotCard coordN coordM
  coordVec matGroup GLin Vec vecSpan)
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (matK flagA rhoU rhoU_apply mem_matK_iff k_lt_dims)
open GroupIso.W6Deep (locK wK subL5 orbL5 test5 stabD5 mem_stabD5 c0 locK_spec L_zero U_zero
  dim_zero)

/-- **The condition of Step G5 of the paper** (`tensor:G5`, with the large classical
components of `tensor:the-group-reductions`) for the argument `k` of the call `f` and the threshold constant
`C`, read on the local data of `thm:large-component` for the block `V_k`: the local component is
classical, `|S/Z(S)| > T_cl = p^{C d}` with `d` the stored original dimension, and
`V_k ≅ X^{⊕ m}` with `m ≥ 2` copies of its natural module `X` (as in `W6Deep.test5_iff`). -/
def G5Paper (C : ℕ) (f : CallSt) (k : ℕ) : Prop :=
  ∃ sg w, locK f.1 k = some (sg, w) ∧
    IsClassicalLocal (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 ∧
    pOf f ^ (C * origDim f) <
      centralQuotCard (localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0)
        (blockKer (matK f.1 k).H
          (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
          (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)) ∧
    2 ≤ w.length

section Core

variable {p d : ℕ} [Fact p.Prime] {G S Kr : Subgroup (GLin (ZMod p) (Vec p d))}
  {w : List (List FVec)}

/-- **The orbit bound for a large classical local component in explicit coordinates**
(`tensor:balanced-subspace`): `G` normalizes `S`, which acts on `F_p^d ≅ X^{⊕ m}` (coordinates `w`)
through `x`, faithfully modulo `Kr`, and `S/Kr` acts on `X` as a classical group on its natural
module. If `p^{C D} < |(S/Kr)/Z(S/Kr)|` with `D ≥ 2 d`, `m ≥ 2` and `C ≥ 17`, the images of the sum
`L` of the first `⌊m/2⌋` copies under `G` are at most `p^d`. -/
theorem orbit_bound_core (hco : CoordsOK (p := p) (d := d) ⊥ ⊤ d w)
    {x : S →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)} (hx : CoordRep ⊥ S w x)
    (hnorm : ∀ g ∈ G, ∀ s ∈ S, g⁻¹ * s * g ∈ S)
    (hKr : ∀ s ∈ S, (∀ v, ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) v = v) →
      s ∈ Kr)
    (hKn : (Kr.subgroupOf S).Normal)
    {ρc : (S ⧸ Kr.subgroupOf S) →* (Vec p (coordN w) →ₗ[ZMod p] Vec p (coordN w))}
    (hρc : ∀ s : S, ρc (QuotientGroup.mk s) = Matrix.toLin' (x s))
    (hnat : IsClassicalNatural 0 0 ρc)
    {C D : ℕ} (hbig : p ^ (C * D) < centralQuotCard S Kr) (hD : 2 * d ≤ D)
    (hm : 2 ≤ coordM w) (hC : 17 ≤ C) (hd : 0 < d) :
    Nat.card {W : Submodule (ZMod p) (Vec p d) //
      ∃ g ∈ G, W = (firstCopies (cpI (p := p) (d := d) w) (Nat.div_le_self (coordM w) 2)).map
        ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)} ≤ p ^ d := by
  classical
  have hpr : p.Prime := Fact.out
  obtain ⟨K, _, _, _, a, e, T, hT, hT1, hT2⟩ := hnat
  have hcop := copies_of_coords (p := p) (d := d) (S := S) hco hx
  -- dimensions
  have hmn : coordM w * coordN w = d := hco.card
  have hnpos : 0 < coordN w := by
    rcases Nat.eq_zero_or_pos (coordN w) with h0 | h0
    · rw [h0, mul_zero] at hmn; omega
    · exact h0
  -- `|K|^a = p^n`
  have hKa : Nat.card K ^ a = p ^ coordN w := by
    have := Nat.card_congr e.toEquiv
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_zmod] at this
    exact this.symm
  -- `x` is faithful modulo `Kr`
  have hfaith : ∀ s s' : S, x s = x s' →
      (QuotientGroup.mk s : S ⧸ Kr.subgroupOf S) = QuotientGroup.mk s' := by
    intro s s' hss
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have hxt : x (s⁻¹ * s') = 1 := by
      rw [map_mul, ← hss, ← map_mul, inv_mul_cancel, map_one]
    refine hKr _ (s⁻¹ * s').2 fun v => ?_
    conv_lhs => rw [← hcop.sum v]
    rw [map_sum]
    conv_rhs => rw [← hcop.sum v]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hcop.equiv, hxt, Matrix.toLin'_one, LinearMap.id_apply]
  -- the order of the central quotient
  have : Finite (Vec p d →ₗ[ZMod p] Vec p d) := Module.finite_of_finite (ZMod p)
  have hcq : centralQuotCard S Kr ≤ Nat.card K ^ (a * a) := by
    unfold centralQuotCard
    rw [dite_eq_left_of_eq_true (eq_true hKn)]
    have h1 : Nat.card ((S ⧸ Kr.subgroupOf S) ⧸ Subgroup.center (S ⧸ Kr.subgroupOf S)) ≤
        Nat.card (S ⧸ Kr.subgroupOf S) :=
      Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective
    have h2 : Nat.card (S ⧸ Kr.subgroupOf S) ≤ Nat.card T := by
      let τ : (S ⧸ Kr.subgroupOf S) → T := fun q => ⟨(hT1 q).choose, (hT1 q).choose_spec.1⟩
      have hτ : Function.Injective τ := by
        intro q q' hqq
        have he : (hT1 q).choose = (hT1 q').choose := congrArg Subtype.val hqq
        have hρq : ρc q = ρc q' := by
          apply LinearMap.ext
          intro z
          apply e.injective
          have h1 := (hT1 q).choose_spec.2 (e z)
          have h2 := (hT1 q').choose_spec.2 (e z)
          rw [e.symm_apply_apply] at h1 h2
          rw [h1, h2, he]
        obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
        obtain ⟨s', rfl⟩ := QuotientGroup.mk_surjective q'
        rw [hρc, hρc] at hρq
        exact hfaith s s' (Matrix.toLin'.injective hρq)
      exact Nat.card_le_card_of_injective τ hτ
    have h3 : Nat.card T ≤ Nat.card (GL (Fin a) K) :=
      Nat.card_le_card_of_injective _ Subtype.val_injective
    have h4 : Nat.card (GL (Fin a) K) ≤ Nat.card (Matrix (Fin a) (Fin a) K) :=
      Nat.card_le_card_of_injective _ Units.val_injective
    have h5 : Nat.card (Matrix (Fin a) (Fin a) K) = Nat.card K ^ (a * a) := by
      show Nat.card (Fin a → Fin a → K) = _
      rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul]
    exact h1.trans (h2.trans (h3.trans (h4.trans h5.le)))
  -- `2 C m < a`
  have hCa : 2 * C * coordM w < a := by
    have h1 : p ^ (C * D) < p ^ (coordN w * a) := by
      calc p ^ (C * D) < _ := hbig
        _ ≤ Nat.card K ^ (a * a) := hcq
        _ = p ^ (coordN w * a) := by rw [pow_mul, hKa, ← pow_mul]
    have h2 := (Nat.pow_lt_pow_iff_right hpr.one_lt).1 h1
    have h3 : C * (2 * (coordM w * coordN w)) ≤ C * D := Nat.mul_le_mul_left _ (hmn ▸ hD)
    have h4 : (2 * C * coordM w) * coordN w < a * coordN w := by
      calc (2 * C * coordM w) * coordN w = C * (2 * (coordM w * coordN w)) := by ring
        _ < coordN w * a := lt_of_le_of_lt h3 h2
        _ = a * coordN w := by ring
    exact Nat.lt_of_mul_lt_mul_right h4
  have ha68 : 68 ≤ a := by nlinarith
  have hma : coordM w ≤ a := by nlinarith
  -- `X` is simple
  have hirrX : ∀ W : Submodule (ZMod p) (Vec p (coordN w)),
      (∀ (s : S), ∀ y ∈ W, Matrix.toLin' (x s) y ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hW
    have hinv : InvT T (W.map (e : Vec p (coordN w) →ₗ[ZMod p] (Fin a → K))) := by
      rintro g hg _ ⟨y, hy, rfl⟩
      obtain ⟨q, hq⟩ := hT2 g hg
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
      have := hq (e y)
      rw [e.symm_apply_apply, hρc] at this
      have h' : (g : Matrix (Fin a) (Fin a) K) *ᵥ (e : Vec p (coordN w) →ₗ[ZMod p] (Fin a → K)) y =
          (e : Vec p (coordN w) →ₗ[ZMod p] (Fin a → K)) (Matrix.toLin' (x s) y) := by
        exact this.symm
      rw [h']
      exact ⟨_, hW s y hy, rfl⟩
    rcases fp_irreducible (p := p) ha68 hT _ hinv with h | h
    · left
      rw [← Submodule.comap_map_eq_of_injective e.injective W, h, Submodule.comap_bot]
      exact LinearMap.ker_eq_bot.2 e.injective
    · right
      rw [← Submodule.comap_map_eq_of_injective e.injective W, h, Submodule.comap_top]
  -- the commutant of `X` is `K`
  have hcent : Nat.card (CentS (fun s : S => Matrix.toLin' (x s))) ≤ Nat.card K := by
    have hsc : ∀ φ : CentS (fun s : S => Matrix.toLin' (x s)),
        ∃ c : K, ∀ v, e (φ.1 (e.symm v)) = c • v := by
      intro φ
      refine GroupIso.MatrixGroup.W3Coords.classical_fp_centralizer ha68 hT
        ((e : Vec p (coordN w) →ₗ[ZMod p] (Fin a → K)) ∘ₗ φ.1 ∘ₗ
          (e.symm : (Fin a → K) →ₗ[ZMod p] Vec p (coordN w))) ?_
      intro g hg v
      obtain ⟨q, hq⟩ := hT2 g hg
      obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [← hq v, ← hq (e (φ.1 (e.symm v))), e.symm_apply_apply, e.symm_apply_apply, hρc]
      exact congrArg e (φ.2 s _)
    choose c hc using hsc
    have hcinj : Function.Injective c := by
      intro φ φ' he
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      apply e.injective
      have h1 := hc φ (e y)
      have h2 := hc φ' (e y)
      rw [e.symm_apply_apply] at h1 h2
      rw [h1, h2, he]
    exact Nat.card_le_card_of_injective c hcinj
  -- the orbit count
  have hj : coordM w / 2 ≤ coordM w := Nat.div_le_self _ _
  have horb := orbit_card_le (G := G) hcop hnorm hirrX hj
  have hKpos : 0 < Nat.card K := Nat.card_pos
  calc _ ≤ Nat.card (CentS (fun s : S => Matrix.toLin' (x s))) ^ (coordM w * (coordM w / 2)) :=
        horb
    _ ≤ Nat.card K ^ (coordM w * (coordM w / 2)) := Nat.pow_le_pow_left hcent _
    _ ≤ Nat.card K ^ (a * coordM w) :=
        Nat.pow_le_pow_right hKpos (by nlinarith [Nat.div_le_self (coordM w) 2])
    _ = p ^ d := by rw [pow_mul, hKa, ← pow_mul, mul_comm (coordN w), hmn]

end Core

section Bound

variable {R : TRoot} {f : CallSt} (hf : TInv R f) (hz : ¬ ZeroN f) {k : ℕ} (hk : k < 3)
  (hirr : IrredArg f k) (hprim : PrimArg f k) (hi : Initialized f)
include hf hz hk hirr hprim hi

/-- **The orbit bound of Step G5** (`tensor:balanced-subspace`): on an
argument reaching Step G5 that meets the paper's condition, for `C ≥ 17`, a list of elements of
`H` in distinct right cosets of `K = Stab_H(L)` has at most `p^{dim V_k}` members. -/
theorem card_cosets5 [Fact (pOf f).Prime] {C : ℕ} (hC : 17 ≤ C) (hG : G5Paper C f k)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
    (hρ : f.1.RepOK (decFp (pOf f)) ρ) (l : List (Equiv.Perm (Fin f.1.m)))
    (hl : ∀ x ∈ l, x ∈ f.1.H)
    (hP : l.Pairwise fun x y => x * y⁻¹ ∉ stabD5 k (subL5 f.1 k) ρ) :
    l.length ≤ pOf f ^ f.1.d k := by
  classical
  have hv := hf.ok.1.2.2
  obtain ⟨sg, w, hl5, hcls, hbig, hm⟩ := hG
  -- the local data of `thm:large-component`
  have hloc := locK_spec hf hz hk hirr hprim
  rw [hl5] at hloc
  obtain ⟨-, -, hSle, hSn, -, -, hco, -⟩ := hloc
  have hSeq : localS (matK f.1 k).H (flagA (matK f.1 k)) [locK f.1 k] 0 =
      matGroup (matK f.1 k).p (matK f.1 k).d sg ⊔
      blockKer (matK f.1 k).H (FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0)
        (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0) := by
    simp only [localS, List.getD_cons_zero, hl5]
  rw [← hSeq] at hSle hSn
  have hU : FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = ⊤ :=
    U_zero hf hz hk hirr hprim
  have hL : FlagOut.L (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = ⊥ :=
    L_zero hf hz hk hirr hprim
  have hD : FlagOut.dim (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0 = f.1.d k :=
    dim_zero hf hz hk hirr hprim
  rw [hL, hU, hD] at hco
  -- the normal subgroup `S`
  have hstab : ∀ g ∈ (matK f.1 k).H, g ∈ stabSub (matK f.1 k).H
      (FlagOut.U (matK f.1 k).p (matK f.1 k).d (flagA (matK f.1 k)) 0) := by
    intro g hg
    refine ⟨hg, ?_⟩
    rw [hU, Submodule.map_top, LinearMap.range_eq_top]
    have := (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _ g).surjective
    rwa [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv] at this
  -- the classical natural module
  obtain ⟨sg', w', hgd, x, hx, hKn, ρc, hρc, hnat⟩ := hcls
  simp only [List.getD_cons_zero, hl5, Option.some.injEq, Prod.mk.injEq] at hgd
  obtain ⟨rfl, rfl⟩ := hgd
  rw [hL] at hx
  have hb := bookOK_of_init hf hi
  have hdk : 2 * f.1.d k ≤ origDim f := by
    have h1 := hb.dim_le k hk
    have h2 := hb.ref_le
    interval_cases k <;> omega
  have : Fact (matK f.1 k).p.Prime := ⟨hf.ok.1.1⟩
  have horb := orbit_bound_core (G := (matK f.1 k).H) hco hx
    (fun g hg s hs => by
      have h1 := hSn.conj_mem ⟨s, hSle hs⟩ (Subgroup.mem_subgroupOf.2 hs)
        ⟨g⁻¹, hstab _ ((matK f.1 k).H.inv_mem hg)⟩
      rw [Subgroup.mem_subgroupOf] at h1
      simpa using h1)
    (fun s hs htriv => by
      rw [hL, hU]
      refine ⟨(hSle hs).1, ?_, ?_, fun u _ => ?_⟩
      · ext v; constructor
        · intro _; trivial
        · intro _; exact ⟨v, trivial, htriv v⟩
      · rw [Submodule.map_bot]
      · rw [htriv, sub_self]; exact Submodule.zero_mem _)
    hKn hρc hnat hbig hdk hm hC (GroupIso.W4Deep.dims_pos' hf hz k hk)
  -- the subspace `L`
  have hj : coordM w / 2 ≤ coordM w := Nat.div_le_self _ _
  have hwK : wK f.1 k = w := by simp [wK, hl5]
  have hLsp : vecSpan (pOf f) (f.1.d k) (subL5 f.1 k) =
      firstCopies (cpI (p := pOf f) (d := f.1.d k) w) hj := by
    rw [firstCopies_eq (fun l hl => (hco.wf l hl).1) hj, GroupIso.W6Deep.subL5, hwK, vecSpan,
      FpLA.spanBasis_span]
    rfl
  -- the images `t⁻¹ L` of the cosets are distinct members of the orbit
  set Lsp := vecSpan (pOf f) (f.1.d k) (subL5 f.1 k)
  let Wf : Equiv.Perm (Fin f.1.m) → Submodule (ZMod (pOf f)) (Fin (f.1.d k) → ZMod (pOf f)) :=
    fun y => if hy : y ∈ f.1.H then Lsp.map (Matrix.toLin' (ρ k (⟨y, hy⟩ : f.1.H)⁻¹)) else ⊥
  have hWf : ∀ y (hy : y ∈ f.1.H), Wf y = Lsp.map (Matrix.toLin' (ρ k (⟨y, hy⟩ : f.1.H)⁻¹)) :=
    fun y hy => by simp only [Wf, hy, dite_true]
  have hnd : (l.map Wf).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    refine hP.imp_of_mem fun {y z} hy hz hyz hWe => hyz ?_
    rw [hWf y (hl y hy), hWf z (hl z hz)] at hWe
    have hyzH : y * z⁻¹ ∈ f.1.H := f.1.H.mul_mem (hl y hy) (f.1.H.inv_mem (hl z hz))
    refine (mem_stabD5 k (subL5 f.1 k) ρ _).2 ⟨hyzH, ?_⟩
    have e' : (⟨y * z⁻¹, hyzH⟩ : f.1.H) = ⟨y, hl y hy⟩ * (⟨z, hl z hz⟩ : f.1.H)⁻¹ := rfl
    have h1 := congrArg (Submodule.map (Matrix.toLin' (ρ k ⟨y, hl y hy⟩))) hWe
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← Matrix.toLin'_mul,
      ← Matrix.toLin'_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.toLin'_one,
      Submodule.map_id] at h1
    rw [e']
    exact h1.symm
  set O := {W : Submodule (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d) //
      ∃ g ∈ (matK f.1 k).H,
        W = (firstCopies (cpI (p := (matK f.1 k).p) (d := (matK f.1 k).d) w) hj).map
        ((g : GLin (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d)) :
          Vec (matK f.1 k).p (matK f.1 k).d →ₗ[ZMod (matK f.1 k).p]
            Vec (matK f.1 k).p (matK f.1 k).d)}
  have hmem : ∀ W ∈ l.map Wf, ∃ g ∈ (matK f.1 k).H,
      W = (firstCopies (cpI (p := (matK f.1 k).p) (d := (matK f.1 k).d) w) hj).map
        ((g : GLin (ZMod (matK f.1 k).p) (Vec (matK f.1 k).p (matK f.1 k).d)) :
          Vec (matK f.1 k).p (matK f.1 k).d →ₗ[ZMod (matK f.1 k).p]
            Vec (matK f.1 k).p (matK f.1 k).d) := by
    intro W hW
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hW
    refine ⟨rhoU ρ k (⟨y, hl y hy⟩ : f.1.H)⁻¹,
      (mem_matK_iff hρ hv.reps_len hv.perms (k_lt_dims hf hk) _).2 ⟨_, rfl⟩, ?_⟩
    erw [hWf y (hl y hy), rhoU_apply, ← hLsp]
    rfl
  have : Finite O := inferInstance
  have : Fintype O := Fintype.ofFinite O
  let lO : List O := (l.map Wf).attach.map fun W => ⟨W.1, hmem W.1 W.2⟩
  have hlO : lO.Nodup :=
    List.Nodup.map (fun W W' h => Subtype.ext (congrArg Subtype.val h :)) hnd.attach
  calc l.length = lO.length := by simp [lO]
    _ ≤ Fintype.card O := hlO.length_le_card
    _ = Nat.card O := (Nat.card_eq_fintype_card).symm
    _ ≤ pOf f ^ f.1.d k := horb

/-- **The orbit of Step G5 is small** (`tensor:balanced-subspace`): on an
argument reaching Step G5 that meets the paper's condition, for `C ≥ 17`, the orbit search of
Step G5 lists at most `p^{dim V_k}` representatives. -/
theorem orbL5_le_pow {C : ℕ} (hC : 17 ≤ C) (hG : G5Paper C f k) :
    (orbL5 f.1 k (subL5 f.1 k)).length ≤ pOf f ^ f.1.d k := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  obtain ⟨ρ, hρ⟩ := hv.rep
  have hR := GroupIso.W6Deep.repOK5 k (subL5 f.1 k) hv hρ
  have ha : GroupIso.W5Deep.Rep4 f.1 (GroupIso.Deg2.Alg.idL f.1.m) 1 :=
    ⟨GroupIso.Deg2.Alg.permRep_idL, f.1.H.one_mem⟩
  have hS := GroupIso.W5Deep.gens_rep4 hf
  have hS𝒢 : ∀ g ∈ f.1.gens.map (GroupIso.decPerm f.1.m), g ∈ f.1.H := by
    intro g hg
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
    exact GroupIso.Deg2.Alg.decPerm_mem_genGroup hl (hv.perms l hl)
  obtain ⟨L', hL', hmem, hP, -⟩ := GroupIso.W4Cl.orbInv_orbit hR ha hS f.1.budget
  have hcl : Subgroup.closure {g | g ∈ f.1.gens.map (GroupIso.decPerm f.1.m)} ≤ f.1.H :=
    (Subgroup.closure_le _).2 hS𝒢
  rw [GroupIso.W6Deep.orbL5, hL'.length_eq]
  refine card_cosets5 hf hz hk hirr hprim hi hC hG hρ L' (fun x hx => ?_) hP
  have := f.1.H.mul_mem f.1.H.one_mem (hcl (hmem x hx))
  rwa [mul_inv_cancel_left] at this

/-- The orbit search of Step G5 lists at most `budget` representatives. -/
theorem orbL5_le_budget {C : ℕ} (hC : 17 ≤ C) (hG : G5Paper C f k) :
    (orbL5 f.1 k (subL5 f.1 k)).length ≤ f.1.budget :=
  (orbL5_le_pow hf hz hk hirr hprim hi hC hG).trans (GroupIso.W4Deep.pd_le_budget hf hk)

/-- **The test of Step G5 is the paper's** (`tensor:G5`; `W6Deep.test5_iff` without its
proviso, which `orbL5_le_budget` discharges): for `C ≥ 17`, on an argument reaching Step G5, the
test of `g5A C` passes exactly when the paper's condition `G5Paper` holds. -/
theorem test5_iff_paper {C : ℕ} (hC : 17 ≤ C) : GroupIso.W6Deep.test5 C f k = true ↔ G5Paper C f k :=
  ⟨fun h => (GroupIso.W6Deep.test5_iff hf hz hk hirr hprim C (GroupIso.W6Deep.test5_orbit h)).1 h,
    fun h => (GroupIso.W6Deep.test5_iff hf hz hk hirr hprim C
      (orbL5_le_budget hf hz hk hirr hprim hi hC h)).2 h⟩

end Bound

end GroupIso.W7Deep
