import GroupIso.ThreeTensor.TTI2.Deep.W20Cent.Sec
import GroupIso.ThreeTensor.TTI2.Deep.W20Cent.Count
import GroupIso.ThreeTensor.TTI2.Deep.W19Nu.Types
import GroupIso.ThreeTensor.TTI2.Deep.W18KerC.DComp
import GroupIso.ThreeTensor.TTI2.Deep.W17Nu.Bridge

/-!
# The measure `ν` does not increase under restriction

`tensor:g7-centralizer-progress` (proof of `tensor:g7-centralizer-progress`) for a restriction `g` of a
call `c` (`W19Nu.Restr`), in the form used by the path argument of `tensor:g7-image-budget`
(`tensor:g7-image-budget`) for the measure `ν` of `tensor:tensor-details`:

* `restr_lambda` (`tensor:g7-centralizer-progress`: "`H_0 = α⁻¹(Q) ∩ ker β` maps onto `Q`"): if `g` is a call
  reaching Step G6 (`W19Nu.Occ7`) and `ι : H_g → H_c` the homomorphism of the restriction, the
  subgroup `Λ = D̂_g ∩ ι⁻¹(D̂_c)` acts on the arguments of `g` as the whole preimage `D̂_g` of the
  selected product of `g`: the large quasisimple sections `A_j/K` of `D̂_g`
  (`W18KerC.d_structure`) lie in `ι⁻¹(D̂_c) K` (`W20Cent.le_comap_sup`, with the section bound
  `W20Cent.relSB_selectedD` for the old call);
* `nuSel_le_of_restr` (`tensor:g7-centralizer-progress`: "Every simple `H_1`-constituent of `W` consequently
  occurs in the restriction of one of these modules. [...] Taking one copy of each
  `𝔽_t^{m_t}` already contains every possible distinct type among its composition factors"): if
  moreover every argument of `g` has more than half the dimension of the same argument of `c`,
  then `ν(g) ≤ ν(c)` for `ν = W14G7P.nuSel`: one representative of each type of `g` is a simple
  `Λ`-constituent of the same occurrence of `c` (`W19Nu.Restr.occ`), and `W20Cent.typeSum_ge`
  gives the bound.

Instead of the multiplicity bound `lem:multiplicity-bound` on `A_old/D_old` and
`lem:joint-separation`, the sections of `H_c` above `D̂_c` are bounded directly from
`thm:large-component`; instead of the subgroup `H_1` of the paper, `Λ` is used (it already lies
in the old product; the auxiliary characters `λ` of the paper are not needed for `ν`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W20Cent

open Matrix Module
open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W5Deep (flagA)
open GroupIso.W9Deep GroupIso.W10Deep
open GroupIso.W12Cubic (Dh)
open GroupIso.W14Run (occIdx occDim occMat SameType reps nu)
open GroupIso.W14G7P (nuSel selD withDual typeSum IsoSQ)
open GroupIso.W17Nu (Inv occEmb occPrj occIdx_lt)
open GroupIso.W19Nu (Restr Occ7 occM SubPres)

/-! ### The subgroup `Λ` -/

/-- The numerical thresholds: `p^{C d₀}` dominates the bounds of `relSB_selectedD` for the joint
action of a call with `1 ≤ jDim`, `2 jDim ≤ d₀` and `C ≥ max (c₀ + 1) 5`. -/
theorem thresholds {p j d₀ C c₀ : ℕ} (hp : 2 ≤ p) (hj : 1 ≤ j) (hjd : 2 * j ≤ d₀)
    (hC5 : 5 ≤ C) (hCc : c₀ + 1 ≤ C) :
    p ^ (C * j) ≤ p ^ (C * d₀) ∧ 3 ^ (j + 2) ≤ p ^ (C * d₀) ∧
      p ^ ((c₀ + 1) * j) ≤ p ^ (C * d₀) := by
  have hp1 : 1 ≤ p := by omega
  have hpow : ∀ a b : ℕ, a ≤ b → p ^ a ≤ p ^ b := fun a b h => Nat.pow_le_pow_right hp1 h
  refine ⟨hpow _ _ (Nat.mul_le_mul_left _ (by omega)), ?_, hpow _ _ (by nlinarith)⟩
  calc 3 ^ (j + 2) ≤ 3 ^ (3 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 27 ^ j := by rw [pow_mul]; norm_num
    _ ≤ 32 ^ j := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (5 * j) := by rw [pow_mul]; norm_num
    _ ≤ p ^ (5 * j) := Nat.pow_le_pow_left hp _
    _ ≤ p ^ (C * d₀) := hpow _ _ (by nlinarith)

/-- **The new selected product acts through a subgroup lying in the old one** (`tensor:g7-centralizer-progress`, for the restriction `ι` of `W19Nu.Restr`). Let `c` be a call satisfying the
invariant, initialized, and `g` a call reaching Step G6 (`Occ7`) with the same prime and stored
original dimension and argument dimensions at most those of `c`. For representations `ρc`, `ρg`
with the listed matrices and any homomorphism `ι : H_g → H_c`, the subgroup
`Λ = D̂_g ∩ ι⁻¹(D̂_c)` acts on the arguments of `g` as `D̂_g`: every element of `D̂_g` has the
argument matrices of an element of `Λ`. -/
theorem restr_lambda : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (c g : CallSt), TInv R c →
    Initialized c → Occ7 R C g → origDim g = origDim c → pOf g = pOf c →
    (∀ k < 3, g.1.d k ≤ c.1.d k) →
    ∀ [Fact c.1.field.p.Prime] [Fact g.1.field.p.Prime]
      (ρc : (i : ℕ) → c.1.H →* Matrix (Fin (c.1.d i)) (Fin (c.1.d i)) (ZMod c.1.field.p)),
      c.1.RepOK (decFp c.1.field.p) ρc →
    ∀ (ρg : (i : ℕ) → g.1.H →* Matrix (Fin (g.1.d i)) (Fin (g.1.d i)) (ZMod g.1.field.p)),
      g.1.RepOK (decFp g.1.field.p) ρg → ∀ ι : g.1.H →* c.1.H,
      ∃ Λ : Subgroup g.1.H, Λ ≤ Dh C g ρg ∧
        (∀ x ∈ Λ, rhoJ ρc (ι x) ∈ liftGroup (GJ c.1) (dG C c.1)) ∧
        ∀ x ∈ Dh C g ρg, ∃ y ∈ Λ, ∀ i < 3, ρg i x = ρg i y := by
  obtain ⟨Cd, hD⟩ := GroupIso.W18KerC.d_structure
  refine ⟨max Cd (max lcC1 (lcC0 + 5)), fun C hC R c g hc hic hg horig hp hdle _ _ ρc hρc ρg hρg ι
    => ?_⟩
  have hCd : Cd ≤ C := le_trans (le_max_left _ _) hC
  have hC1 : lcC1 ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC
  have hC0 : lcC0 + 5 ≤ C := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hC
  have hpc := Fact.out (p := c.1.field.p.Prime)
  have hvc := hc.ok.1.2.2
  -- the data of `thm:large-component` for the joint action of `c`
  have hS : FlagOut.Spec c.1.field.p (jDim c.1) (flagA (jInst c.1)) (GJ c.1) := (jLC_valid hc).2
  have hcomp : LargeCompSpec (GJ c.1) (flagA (jInst c.1)) lcC0 C (lcAlg C (jLC c.1)) :=
    lcAlg_spec hC1 (jLC c.1) (jLC_valid hc)
  have hsD : liftGroup (GJ c.1) (dG C c.1) =
      selectedD (GJ c.1) (flagA (jInst c.1)) C (lcAlg C (jLC c.1)).1 (lcAlg C (jLC c.1)).2.1 :=
    hcomp.item3.eq
  -- dimensions
  have hb := bookOK_of_init hc hic
  have hjD : 2 * jDim c.1 ≤ origDim c := by
    have h0 := hb.dim_le 0 (by norm_num)
    have h1 := hb.dim_le 1 (by norm_num)
    have h2 := hb.dim_le 2 (by norm_num)
    have h := hb.ref_le
    unfold jDim; omega
  have hj1 : 1 ≤ jDim c.1 := by
    have := GroupIso.W4Deep.dims_pos' hg.tinv hg.nz 0 (by norm_num)
    have := hdle 0 (by norm_num)
    unfold jDim; omega
  obtain ⟨t1, t2, t3⟩ := thresholds hpc.two_le hj1 hjD (by omega) (by omega : lcC0 + 1 ≤ C)
  have hSB := relSB_selectedD hS hcomp t1 t2 t3
  rw [← hsD] at hSB
  -- the structure of `D̂_g`
  obtain ⟨As, hAs, hDA⟩ := hD C hCd R g hg.tinv hg.init hg.irr hg.prim hg.np hg.exit ρg hρg
  set φ : g.1.H →* GLin (ZMod c.1.field.p) (Vec c.1.field.p (jDim c.1)) := (rhoJ ρc).comp ι
  have hφ : ∀ x, φ x ∈ GJ c.1 := fun x =>
    (mem_jInst_iff hρc hvc.reps_len hvc.perms (dims3 hc) _).2 ⟨ι x, rfl⟩
  have hM : GJ c.1 ≤ Subgroup.normalizer (liftGroup (GJ c.1) (dG C c.1) :
      Set (GLin (ZMod c.1.field.p) (Vec c.1.field.p (jDim c.1)))) := by
    rw [Subgroup.le_normalizer_iff]
    intro h hh x hx
    exact hcomp.item3.normal h hh x hx
  have hKn : (GroupIso.W17Ker.kSub ρg).Normal := GroupIso.W17Ker.kSub_normal
  have hA : ∀ A ∈ As, A ≤ (liftGroup (GJ c.1) (dG C c.1)).comap φ ⊔ GroupIso.W17Ker.kSub ρg := by
    intro A hA'
    obtain ⟨hq, hna, hbig⟩ := hAs A hA'
    refine le_comap_sup φ hφ hM hSB hq hna ?_
    have : pOf g ^ (C * origDim g) = c.1.field.p ^ (C * origDim c) := by
      rw [horig, hp]
    rw [← this]; exact hbig
  have hKD : GroupIso.W17Ker.kSub ρg ≤ Dh C g ρg := fun k hk => by
    rw [GroupIso.W12Cubic.mem_Dh, GroupIso.W18KerC.rhoJ_eq_one hk]
    exact Subgroup.one_mem _
  refine ⟨Dh C g ρg ⊓ (liftGroup (GJ c.1) (dG C c.1)).comap φ, inf_le_left,
    fun x hx => hx.2, fun x hx => ?_⟩
  have hx' : x ∈ (liftGroup (GJ c.1) (dG C c.1)).comap φ ⊔ GroupIso.W17Ker.kSub ρg := by
    have := hDA x hx
    refine (sup_le le_sup_right (iSup₂_le fun A hA' => hA A hA')) this
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hx'
  have hyD : y ∈ Dh C g ρg := by
    have := (Dh C g ρg).mul_mem hx ((Dh C g ρg).inv_mem (hKD hz))
    simpa using this
  refine ⟨y, ⟨hyD, hy⟩, fun i hi => ?_⟩
  rw [map_mul, hz i hi, mul_one]

/-! ### The bound on `ν` -/

/-- A subquotient presentation transported along an equivariant embedding with a left inverse. -/
theorem SubPres.emb {K V W J X : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X] {ς : J → (V →ₗ[K] V)}
    {τ : J → (X →ₗ[K] X)} {Ua : Submodule K V} {πa : V →ₗ[K] X} (h : SubPres ς τ Ua πa)
    (e : V →ₗ[K] W) (pr : W →ₗ[K] V) (hpe : ∀ v, pr (e v) = v) {σ : J → (W →ₗ[K] W)}
    (heq : ∀ j v, σ j (e v) = e (ς j v)) : SubPres σ τ (Ua.map e) (πa.comp pr) := by
  refine ⟨?_, fun x => ?_, ?_⟩
  · rintro j _ ⟨v, hv, rfl⟩
    exact ⟨ς j v, h.inv j v hv, (heq j v).symm⟩
  · obtain ⟨u, hu, rfl⟩ := h.surj x
    exact ⟨e u, Submodule.mem_map_of_mem hu, by simp [hpe]⟩
  · rintro j _ ⟨v, hv, rfl⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, heq, hpe]
    exact h.equiv j v hv

/-- The matrix of an occurrence depends only on the argument matrices. -/
theorem occM_congr {G : Type*} [Group G] {p : ℕ} {d : ℕ → ℕ}
    {ρ : (i : ℕ) → G →* Matrix (Fin (d i)) (Fin (d i)) (ZMod p)} {x y : G}
    (h : ∀ i < 3, ρ i x = ρ i y) (a : Fin 6) : occM ρ a x = occM ρ a y := by
  have hk := h (occIdx a) (occIdx_lt a)
  have hinv : ρ (occIdx a) x⁻¹ = ρ (occIdx a) y⁻¹ :=
    calc ρ (occIdx a) x⁻¹ = ρ (occIdx a) x⁻¹ * (ρ (occIdx a) y * ρ (occIdx a) y⁻¹) := by
          rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = ρ (occIdx a) (x⁻¹ * x) * ρ (occIdx a) y⁻¹ := by rw [← hk, map_mul, mul_assoc]
      _ = ρ (occIdx a) y⁻¹ := by rw [inv_mul_cancel, map_one, one_mul]
  unfold occM
  split_ifs
  · exact hk
  · rw [hinv]

/-- **`ν` does not increase under restriction** (`tensor:g7-centralizer-progress`, proof of `tensor:g7-centralizer-progress`; the measure `ν` of `tensor:tensor-details`). For `C` large, if `g` is a
restriction (`W19Nu.Restr`) of a call `c` satisfying the invariant, initialized, `g` reaches Step
G6 (`Occ7`), has the stored original dimension of `c`, and every argument of `g` has dimension at
most that of the same argument of `c` and more than half of it, then
`W14G7P.nuSel C g ≤ W14G7P.nuSel C c`. -/
theorem nuSel_le_of_restr : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (c g : CallSt), TInv R c →
    Initialized c → Occ7 R C g → Restr c g → (∀ k < 3, g.1.d k ≤ c.1.d k) →
    (∀ k < 3, c.1.d k < 2 * g.1.d k) → origDim g = origDim c → nuSel C g ≤ nuSel C c := by
  obtain ⟨C₁, hΛ⟩ := restr_lambda
  refine ⟨max C₁ lcC1, fun C hC R c g hc hic hg hr hdle hd2 horig => ?_⟩
  have hCΛ : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hC1 : lcC1 ≤ C := le_trans (le_max_right _ _) hC
  classical
  rw [← GroupIso.W17Nu.nu_eq_nuSel_of hg.tinv hC1 hg.init hg.irr hg.prim hg.exit hg.np]
  obtain ⟨hp, ι, HR⟩ := hr
  -- make the prime of `g` that of `c`
  rcases g with ⟨⟨⟨pg, polyg⟩, mg, gensg, dimsg, repsg, shapeg, Pg, Ng, cg, xg, yg, budgetg⟩, bg⟩
  change pg = c.1.field.p at hp
  subst hp
  let p := c.1.field.p
  have : Fact p.Prime := ⟨hc.ok.1.1⟩
  let g : CallSt :=
    ⟨⟨⟨c.1.field.p, polyg⟩, mg, gensg, dimsg, repsg, shapeg, Pg, Ng, cg, xg, yg, budgetg⟩, bg⟩
  obtain ⟨ρc, hρc⟩ := GroupIso.W19Nu.exists_rep hc p rfl
  obtain ⟨ρg, hρg⟩ := GroupIso.W19Nu.exists_rep hg.tinv p rfl
  obtain ⟨Λ, hΛD, hΛc, hΛr⟩ := hΛ C hCΛ R c g hc hic hg horig rfl hdle ρc hρc ρg hρg ι
  have HR' := HR p rfl ρc hρc ρg hρg
  have hvc := hc.ok.1.2.2
  -- the old product as a family of maps of `V ⊕ V^*`
  set σ : selD C c → (GroupIso.W17Nu.WW c.1 →ₗ[ZMod p] GroupIso.W17Nu.WW c.1) :=
    fun δ => withDual (δ : GLin (ZMod p) (Vec p (jDim c.1))) with hσ
  let cc : Λ → selD C c := fun x => ⟨rhoJ ρc (ι x), hΛc x x.2⟩
  -- one representative of each type of `g`
  set e := (reps C g).equivFin
  let a : Fin (reps C g).card → Fin 6 := fun t => (e.symm t : Fin 6)
  have ha : ∀ t, a t ∈ reps C g := fun t => (e.symm t).2
  -- the presentations of the occurrences of `g` inside those of `c`
  have hocc := fun t => GroupIso.W19Nu.Restr.occ HR' (a t)
  choose Ua πa hUa using hocc
  have hpos : ∀ t, 0 < g.1.d (occIdx (a t)) := fun t =>
    GroupIso.W4Deep.dims_pos' hg.tinv hg.nz _ (occIdx_lt (a t))
  have hnt : ∀ t, Nontrivial (Fin (g.1.d (occIdx (a t))) → ZMod p) := fun t => by
    have : Nonempty (Fin (g.1.d (occIdx (a t)))) := ⟨⟨0, hpos t⟩⟩
    infer_instance
  -- simplicity and nontriviality of the occurrences of `g` under `D̂_g`
  have hirrD := fun t => GroupIso.W19Nu.occ_irr7 hg hC1 hρg (a t)
  have hntD : ∀ t, ∃ x ∈ Dh C g ρg, ∃ v, occM ρg (a t) x *ᵥ v ≠ v := by
    intro t
    obtain ⟨h, hh, v, hv⟩ := (GroupIso.W19Nu.arg_D7 hg hC1 hρg (occIdx_lt (a t))).2
    by_cases hat : (a t).val < 3
    · exact ⟨h, hh, v, by simpa [occM, hat] using hv⟩
    · refine ⟨h⁻¹, (Dh C g ρg).inv_mem hh, ?_⟩
      by_contra hall
      push Not at hall
      have h1 : ∀ u, (ρg (occIdx (a t)) h)ᵀ *ᵥ u = u := fun u => by
        have := hall u
        simpa [occM, hat] using this
      have h2 : (ρg (occIdx (a t)) h)ᵀ = 1 := by
        apply Matrix.toLin'.injective
        refine LinearMap.ext fun u => ?_
        rw [Matrix.toLin'_apply, h1, Matrix.toLin'_one, LinearMap.id_apply]
      apply hv
      rw [← Matrix.transpose_transpose (ρg (occIdx (a t)) h), h2, Matrix.transpose_one,
        one_mulVec]
  -- the lower bound
  have hmain := typeSum_ge (K := ZMod p) σ cc
    (X := fun t => Fin (g.1.d (occIdx (a t))) → ZMod p)
    (fun t x => Matrix.toLin' (occM ρg (a t) x.1))
    (fun t => (Ua t).map (occEmb c.1 (a t))) (fun t => (πa t).comp (occPrj c.1 (a t)))
    (fun t => SubPres.emb ((hUa t).comp (fun x : Λ => x.1)) (occEmb c.1 (a t))
      (occPrj c.1 (a t)) ((GroupIso.W17Nu.occDecomp c.1).pi (a t)) (fun x v => by
        show withDual (rhoJ ρc (ι x.1)) _ = _
        rw [GroupIso.W17Nu.occ_equivariant ρc (a t) (ι x.1) v]
        rfl))
    (fun t N hN => hirrD t N fun d hd v hv => by
      obtain ⟨y, hy, hdy⟩ := hΛr d hd
      rw [occM_congr hdy (a t)]
      have := hN ⟨y, hy⟩ v hv
      simpa [Matrix.toLin'_apply] using this)
    (fun t => by
      obtain ⟨x, hx, v, hv⟩ := hntD t
      obtain ⟨y, hy, hxy⟩ := hΛr x hx
      refine ⟨⟨y, hy⟩, v, ?_⟩
      rw [Matrix.toLin'_apply, ← occM_congr hxy (a t)]
      exact hv)
    (fun t s ⟨eqv, heqv⟩ => by
      -- an isomorphism of the occurrences for `Λ` is one for `D̂_g`
      have hst : ∀ t s, (∃ eqv : (Fin (g.1.d (occIdx (a t))) → ZMod p) ≃ₗ[ZMod p]
          (Fin (g.1.d (occIdx (a s))) → ZMod p), ∀ x : Λ, ∀ v,
            eqv (Matrix.toLin' (occM ρg (a t) x.1) v) =
              Matrix.toLin' (occM ρg (a s) x.1) (eqv v)) → SameType C g (a t) (a s) := by
        rintro t s ⟨eqv, heqv⟩ _ ρ' hρ'
        have e' : ρ' = ρg := GroupIso.Deg2.Alg.rep_unique hρ' hρg
        subst e'
        refine ⟨eqv, fun x hx v => ?_⟩
        obtain ⟨y, hy, hxy⟩ := hΛr x hx
        show eqv (occM ρ' (a t) x *ᵥ v) = occM ρ' (a s) x *ᵥ eqv v
        rw [occM_congr hxy (a t), occM_congr hxy (a s)]
        have := heqv ⟨y, hy⟩ v
        simpa [Matrix.toLin'_apply] using this
      have h1 := hst t s ⟨eqv, heqv⟩
      have h2 := hst s t ⟨eqv.symm, fun x v => by
        apply eqv.injective
        rw [LinearEquiv.apply_symm_apply, heqv, LinearEquiv.apply_symm_apply]⟩
      have hats : a t = a s := by
        rcases lt_trichotomy (a t) (a s) with hl | he | hl
        · exact absurd h1 ((GroupIso.W14Run.mem_reps.1 (ha s)) _ hl)
        · exact he
        · exact absurd h2 ((GroupIso.W14Run.mem_reps.1 (ha t)) _ hl)
      exact e.symm.injective (Subtype.ext hats))
    (fun t => LinearMap.range (occEmb c.1 (a t)))
    (fun t δ u hu => by
      obtain ⟨v, rfl⟩ := hu
      obtain ⟨h, hh⟩ := (mem_jInst_iff hρc hvc.reps_len hvc.perms (dims3 hc) δ.1).1
        (GroupIso.W17Nu.liftGroup_le_GJ hc hC1 δ.2)
      show withDual (δ.1) _ ∈ _
      rw [← hh, GroupIso.W17Nu.occ_equivariant ρc (a t) h v]
      exact LinearMap.mem_range_self _ _)
    (fun t => LinearMap.map_le_range)
    (fun t => by
      rw [(GroupIso.W17Nu.occDecomp c.1).finrank_range (a t), Module.finrank_fin_fun,
        Module.finrank_fin_fun]
      exact hd2 _ (occIdx_lt (a t)))
  -- the sum over the types
  have hsum : nu C g = ∑ t, finrank (ZMod p) (Fin (g.1.d (occIdx (a t))) → ZMod p) := by
    simp only [Module.finrank_fin_fun]
    unfold nu
    rw [← Finset.sum_coe_sort (reps C g)]
    exact (Equiv.sum_comp e.symm (fun x : reps C g => occDim g x)).symm
  rw [hsum]
  exact hmain

end GroupIso.W20Cent
