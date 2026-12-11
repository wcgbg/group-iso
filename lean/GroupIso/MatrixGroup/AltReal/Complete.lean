import GroupIso.MatrixGroup.AltReal.Decode
import GroupIso.MatrixGroup.AltReal.Relabel
import GroupIso.MatrixGroup.AltReal.HomLemma
import GroupIso.MatrixGroup.AltReal.CPiMu
import GroupIso.MatrixGroup.Alg.FlagSpec

/-!
# `app:matrix-alternating-realization`: completeness

`app:matrix-alternating-realization`. Under the validity of the lemma, the genuine candidate, the pair of coordinate
differences `(ε((e_0 - e_1) ⊗ x), ε((e_0 - e_2) ⊗ x))` of a presentation `W ≅ U_a ⊗ M` of `S`,
passes all the tests of `okAll` (`realize_accepts`, `app:matrix-alternating-realization`: "The genuine
coordinate-difference orbit passes all these tests").

Ingredients: the coordinate differences and their equalities
(`GroupIso.MatrixGroup.AltReal.Genuine`); the orbits, stars and letters of the genuine candidate
(`mem_orbO`, `mem_orbG`, `starC_eq`, `length_starsOf`; `.Orbits`, `.Stars`); the letter permutations
of the elements of `S` (`actSt_permRep`, `.Relabel`); the relabelled presentation
(`genPres_relabel`, `.CRelabel`); the coordinate maps solving `phiRows` (`phiBasis_spec`, `.CPhi`,
from the Hom-space argument `hom_lemma`); the tests on a presentation (`.CTests`); and, for the
generators of `P`, the letter permutation `π_h` of [Wil09, Thm 2.3] (`Cited.wil09_aut_alternating`,
proved from vendored code) with the pair orbits and the multiplicity matrices (`piMu_flag`,
`.CPiMu`).

Here:
* `matGroup_eq_top`: a subgroup of `S = ⟨gS⟩` containing the listed generators is `S`;
* `genGroup_eq_alt`: the computed letter permutations generate `Alt_a`;
* `trans_of_sig`: they move the first letter to every letter;
* `exists_conj_perm`: an element normalising `S` acts on the letters by conjugation by a
  permutation `π` ([Wil09, Thm 2.3], `app:matrix-alternating-realization`);
* `matLin_conj`: the matrix `h g h⁻¹` computed by `tauOf`.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

section Aux

theorem matLin_eq' {n : ℕ} (M : FMat) : matLin p n M = Matrix.toLin' (M[n, n] M) := rfl

variable {n b : ℕ} {gS : List FMat} {ι : matGroup p n gS ≃* alternatingGroup (Fin (b + 1))}

omit [Fact p.Prime] in
/-- A subgroup of `S = ⟨gS⟩` containing the listed generators is everything. -/
theorem matGroup_eq_top (T : Subgroup (matGroup p n gS))
    (hgen : ∀ s : matGroup p n gS, (∃ M ∈ gS, ((s : GLin (ZMod p) (Vec p n)) :
      Vec p n →ₗ[ZMod p] Vec p n) = matLin p n M) → s ∈ T) (s : matGroup p n gS) : s ∈ T := by
  have hT : T.map (matGroup p n gS).subtype = matGroup p n gS := by
    refine le_antisymm (fun g hg => ?_) ((Subgroup.closure_le _).2 fun g hg => ?_)
    · obtain ⟨s, -, rfl⟩ := hg; exact s.2
    · exact ⟨⟨g, Subgroup.subset_closure hg⟩, hgen _ hg, rfl⟩
  have hs : (s : GLin (ZMod p) (Vec p n)) ∈ T.map (matGroup p n gS).subtype := by
    rw [hT]; exact s.2
  obtain ⟨s', hs', he⟩ := hs
  have : s' = s := Subtype.ext he
  rwa [← this]

omit [Fact p.Prime] in
/-- **The computed letter permutations generate `Alt_a`.** -/
theorem genGroup_eq_alt {σs : List (List ℕ)} (hσs : σs.length = gS.length)
    (hσ : SigOK gS ι σs) : genGroup (b + 1) σs = alternatingGroup (Fin (b + 1)) := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) fun x hx => ?_
  · rintro σ ⟨l, hl, hσl⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hl
    obtain ⟨s, -, hs⟩ := hσ q (hσs ▸ hq)
    rw [List.getD_eq_getElem _ _ hq] at hs
    rw [PermRep.unique hσl hs]
    exact (ι s).2
  · set T : Subgroup (matGroup p n gS) :=
      (genGroup (b + 1) σs).comap ((alternatingGroup (Fin (b + 1))).subtype.comp ι.toMonoidHom)
    have hall := matGroup_eq_top T (fun s ⟨M, hM, hsM⟩ => by
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hM
      obtain ⟨s', hs', hperm⟩ := hσ q hq
      have : s = s' := Subtype.ext (Units.ext (hsM.trans hs'.symm))
      subst this
      have hq' : q < σs.length := hσs ▸ hq
      rw [List.getD_eq_getElem _ _ hq'] at hperm
      exact mem_genGroup_of_permRep (List.getElem_mem hq') hperm)
    have := hall (ι.symm ⟨x, hx⟩)
    simpa [T] using this

/-- `Alt_a` (`a ≥ 5`) moves `0` to every letter. -/
theorem alt_transitive (ha : 5 ≤ b + 1) (x : Fin (b + 1)) :
    ∃ g ∈ alternatingGroup (Fin (b + 1)), g ⟨0, by omega⟩ = x := by
  obtain ⟨k, hk1, -, -, -⟩ := exists_ne3 ha x x x x
  obtain ⟨g, hg, h1, -⟩ := alt_two (a := b + 1) ha (j := ⟨0, by omega⟩) (k := ⟨1, by omega⟩)
    (j' := x) (k' := k) (by simp [Fin.ext_iff]) (Ne.symm hk1)
  exact ⟨g, hg, h1⟩

omit [Fact p.Prime] in
/-- **The letter permutations of the generators move the first letter everywhere**: a set of
letters containing `0` and closed under them is everything. -/
theorem trans_of_sig (ha : 5 ≤ b + 1) {σf : ℕ → Equiv.Perm (Fin (b + 1))}
    (hσf : ∀ q (hq : q < gS.length), ∃ s : matGroup p n gS,
      ((s : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) = matLin p n gS[q] ∧
        (ι s : Equiv.Perm (Fin (b + 1))) = σf q)
    (R : Finset (Fin (b + 1))) (h0 : (⟨0, by omega⟩ : Fin (b + 1)) ∈ R)
    (hcl : ∀ q < gS.length, ∀ y ∈ R, σf q y ∈ R) : R = Finset.univ := by
  -- a permutation mapping `R` into itself preserves it
  have hiff : ∀ σ : Equiv.Perm (Fin (b + 1)), (∀ y ∈ R, σ y ∈ R) → ∀ y, y ∈ R ↔ σ y ∈ R := by
    intro σ hσ y
    refine ⟨hσ y, fun hy => ?_⟩
    have himg : R.image σ = R := Finset.eq_of_subset_of_card_le
      (fun z hz => by obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz; exact hσ u hu)
      (by rw [Finset.card_image_of_injective _ σ.injective])
    rw [← himg] at hy
    obtain ⟨u, hu, hue⟩ := Finset.mem_image.1 hy
    rwa [← σ.injective hue]
  let T : Subgroup (matGroup p n gS) :=
    { carrier := {s | ∀ y, y ∈ R ↔ (ι s : Equiv.Perm (Fin (b + 1))) y ∈ R}
      one_mem' := fun y => by simp
      mul_mem' := fun {s t} hs ht y => by
        rw [ht y, hs]; simp [Equiv.Perm.mul_apply]
      inv_mem' := fun {s} hs y => by
        rw [hs ((ι s⁻¹ : Equiv.Perm (Fin (b + 1))) y)]
        simp }
  have hall := matGroup_eq_top T fun s ⟨M, hM, hsM⟩ => by
    obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hM
    obtain ⟨s', hs', hι⟩ := hσf q hq
    have : s = s' := Subtype.ext (Units.ext (hsM.trans hs'.symm))
    subst this
    intro y
    rw [hι]
    exact hiff _ (hcl q hq) y
  refine Finset.eq_univ_of_forall fun x => ?_
  obtain ⟨g, hg, hgx⟩ := alt_transitive ha x
  have := (hall (ι.symm ⟨g, hg⟩) _).1 h0
  simp only [MulEquiv.apply_symm_apply] at this
  rwa [hgx] at this

/-- **An element normalising `S` acts on the letters by conjugation** by a permutation `π`
([Wil09, Thm 2.3], `app:matrix-alternating-realization`). -/
theorem exists_conj_perm (hb : 7 ≤ b + 1) {g : GLin (ZMod p) (Vec p n)}
    (hg : ∀ s ∈ matGroup p n gS, g * s * g⁻¹ ∈ matGroup p n gS)
    (hg' : ∀ s ∈ matGroup p n gS, g⁻¹ * s * g ∈ matGroup p n gS) :
    ∃ π : Equiv.Perm (Fin (b + 1)), ∀ t : matGroup p n gS,
      ((ι ⟨g * t * g⁻¹, hg t t.2⟩ : alternatingGroup (Fin (b + 1))) : Equiv.Perm (Fin (b + 1))) =
        π * ι t * π⁻¹ := by
  let c : matGroup p n gS ≃* matGroup p n gS :=
    { toFun := fun t => ⟨g * t * g⁻¹, hg t t.2⟩
      invFun := fun t => ⟨g⁻¹ * t * g, hg' t t.2⟩
      left_inv := fun t => by ext1; simp [mul_assoc]
      right_inv := fun t => by ext1; simp [mul_assoc]
      map_mul' := fun s t => by ext1; simp [mul_assoc] }
  obtain ⟨π, hπ, -⟩ := GroupIso.Cited.wil09_aut_alternating (b + 1) hb (ι.symm.trans (c.trans ι))
  refine ⟨π, fun t => ?_⟩
  have := hπ (ι t)
  simpa [c] using this

theorem toLin'_inv_eq {g : GLin (ZMod p) (Vec p n)} {A : Matrix (Fin n) (Fin n) (ZMod p)}
    (hA : IsUnit A) (hg : (g : Vec p n →ₗ[ZMod p] Vec p n) = Matrix.toLin' A) :
    ((g⁻¹ : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) = Matrix.toLin' A⁻¹ := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [hg, Module.End.mul_eq_comp, ← Matrix.toLin'_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).1 hA), Matrix.toLin'_one]
  rfl

/-- **The matrix `h g h⁻¹` computed by `tauOf`.** -/
theorem matLin_conj {hl M : FMat} (hM : MatOK p n hl) {g s : GLin (ZMod p) (Vec p n)}
    (hg : (g : Vec p n →ₗ[ZMod p] Vec p n) = matLin p n hl)
    (hs : (s : Vec p n →ₗ[ZMod p] Vec p n) = matLin p n M) :
    ((g * s * g⁻¹ : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) =
      matLin p n (matMulF p n (matMulF p n hl M) (invL p n hl)) := by
  have hu : IsUnit (M[n, n] hl) := (Matrix.isUnit_iff_isUnit_det _).2 hM.2
  rw [matLin_eq', matMulF_dec, matMulF_dec, (invL_dec n hl hu).1, Matrix.toLin'_mul,
    Matrix.toLin'_mul, Units.val_mul, Units.val_mul, toLin'_inv_eq hu hg, hg, hs]
  rfl

end Aux

/-- **Completeness of the tests** (`app:matrix-alternating-realization`: "The genuine coordinate-difference orbit
passes all these tests"). Under the validity of `app:matrix-alternating-realization` (`S ⊴ P`
quasisimple, acting on `W` as `U_a ⊗ M` with `a ≥ 8`, `[P : S] ≤ p^{5 dim W}`), and for an order
algorithm `ordA` meeting the specification of `Cited.sims71_order`, some candidate pair of vectors
is accepted by `okAll`: the genuine candidate `(ε((e_0 - e_1) ⊗ f_0), ε((e_0 - e_2) ⊗ f_0))`.
Its orbit is the set of coordinate differences, the stars of its orbital are the `a` letters, the
solutions of `phiRows` are the maps `y ↦ ε(y ⊗ z)` (the Hom-space argument of `app:matrix-alternating-realization`),
and the letter permutations of the generators of `P` come from [Wil09, Thm 2.3] through the pair
orbits (`app:matrix-alternating-realization`). -/
theorem realize_accepts {ordA : GroupIso.PermGrp → ℕ}
    (hordA : ∀ I : GroupIso.PermGrp, I.Valid → ordA I = Nat.card I.G)
    (J : AltRealInst) (hV : AltRealValid J) :
    ∃ vw ∈ cands J, okAll J vw.1 vw.2 ordA = true := by
  have : Fact J.base.p.Prime := ⟨hV.1.prime⟩
  obtain ⟨hbase, hlifts, hnorm, -, ⟨a, ha8, m, ι₀, ε₀, hpres⟩, -⟩ := hV
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  change matGroup J.base.p J.base.d J.S ≃* alternatingGroup (Fin (b + 1)) at ι₀
  have hpres' : GenPres (matGroup J.base.p J.base.d J.S) ι₀ ε₀ := hpres
  have hgS : ∀ M ∈ J.S, MatOK J.base.p J.base.d M := fun M hM => (hlifts M hM).1
  have hbud : J.base.p ^ J.base.d ≤ J.base.budget := hbase.budget
  have ha5 : 5 ≤ b + 1 := by omega
  -- `S ≤ P`
  have hSP : J.Sg ≤ J.base.H := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    obtain ⟨M, hM, he⟩ := hg
    obtain ⟨-, g', hg', he'⟩ := hlifts M hM
    have : g = g' := Units.ext (he.trans he'.symm)
    exact this ▸ hg'
  -- `m ≥ 1`: `S ≅ Alt_a` acts faithfully
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have hu0 : ∀ u : Vec J.base.p J.base.d, u = 0 := by
      intro u
      obtain ⟨Y, -, hY⟩ := hpres'.surj u
      have : Y = 0 := funext fun j => funext fun r => r.elim0
      rw [← hY, this, map_zero]
    have hsub : Subsingleton (matGroup J.base.p J.base.d J.S) := by
      constructor
      intro x y
      apply Subtype.ext; apply Units.ext; apply LinearMap.ext
      intro u
      rw [hu0 u, map_zero, map_zero]
    have hnt : Nontrivial (alternatingGroup (Fin (b + 1))) :=
      alternatingGroup.nontrivial_of_three_le_card
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
    exact hxy (ι₀.symm.injective (Subsingleton.elim _ _))
  -- the genuine candidate
  set i0 : Fin (b + 1) := ⟨0, by omega⟩
  set i1 : Fin (b + 1) := ⟨1, by omega⟩
  set i2 : Fin (b + 1) := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  set v := encV (root ε₀ hm i0 i1) with hv
  set w := encV (root ε₀ hm i0 i2) with hw
  have hcand : (v, w) ∈ cands J := by
    simp only [cands, List.mem_flatMap, List.mem_map]
    exact ⟨v, mem_allVecs_encV hbud _, w, mem_allVecs_encV hbud _, rfl⟩
  refine ⟨(v, w), hcand, ?_⟩
  show okAll J v w ordA = true
  -- orbits, stars, letters
  have hO := mem_orbO hgS hpres' ha8 hm hbud h01
  have hG := mem_orbG hgS hpres' ha8 hm hbud h01 h02 h12
  have hlen : (starsOf J.base.p J.base.d (cO J v) (cG J v w)).length = b + 1 :=
    length_starsOf hpres' ha8 hm hO hG
  have hmem : ∀ j, Tst ε₀ hm (cO J v) j ∈ starsOf J.base.p J.base.d (cO J v) (cG J v w) :=
    fun j => (mem_starsOf hpres' ha8 hm hO hG _).2 ⟨j, rfl⟩
  have hinj := Tst_injective hpres' ha8 hm hO
  set l := lamI ε₀ hm (cO J v) (cG J v w) hlen hmem hinj
  have hA : cA J v w = b + 1 := hlen
  -- the relabelled presentation
  set ι := ι₀.trans (conjAlt l)
  have hG' : GenPres (matGroup J.base.p J.base.d J.S) ι (ε₀ ∘ₗ permTensL l⁻¹ 1) :=
    genPres_relabel hpres' l
  have hσs : (cSig J v w).length = J.S.length := by simp [cSig]
  have hσ : SigOK J.S ι (cSig J v w) := by
    intro q hq
    obtain ⟨g, hg, hgM⟩ := Alg.gen_mem J.S hgS (List.getElem_mem hq)
    refine ⟨⟨g, hg⟩, hgM, ?_⟩
    rw [List.getD_eq_getElem _ _ (hσs ▸ hq)]
    simp only [cSig, List.getElem_map]
    exact actSt_permRep hpres' hO ⟨g, hg⟩ hgM
  -- the coordinates
  obtain ⟨hNlen, Z, hZ, hZeq⟩ := phiBasis_spec hG' hσ ha8
  set N := phiBasis J.base.p J.base.d (b + 1) J.S (cSig J v w) with hN
  set εN := tensLin J.base.p J.base.d (b + 1) m (epsMat J.base.d (b + 1) N)
  have hGN : GenPres (matGroup J.base.p J.base.d J.S) ι εN := genPres_mulZ hG' hZ hZeq
  have hε := hGN.kerConst
  have honto : ∀ u : Fin J.base.d → ZMod J.base.p, ∃ Y, InAug Y ∧ εN Y = u := hGN.surj
  have hcN : cN J v w = N := by unfold cN; rw [hA]
  have hcM : cM J v w = m := by unfold cM; rw [hcN, hNlen]
  have hcE : cE J v w = epsMat J.base.d (b + 1) N := by unfold cE; rw [hA, hcN]
  -- the generators of `S`
  choose sf hsf using hσ
  set σf : ℕ → Equiv.Perm (Fin (b + 1)) := fun q =>
    if hq : q < J.S.length then (ι (sf q hq) : Equiv.Perm (Fin (b + 1))) else 1 with hσfdef
  have hσf : ∀ q (hq : q < J.S.length), σf q = (ι (sf q hq) : Equiv.Perm (Fin (b + 1))) :=
    fun q hq => by simp [hσfdef, hq]
  have htr := trans_of_sig (ι := ι) ha5 (σf := σf) (fun q hq => ⟨sf q hq, (hsf q hq).1,
    (hσf q hq).symm⟩)
  simp only [okAll, okS, cK, cPM, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range]
  rw [hA, hcM, hcE, Nat.add_sub_cancel]
  refine ⟨⟨⟨⟨⟨⟨⟨ha8, dim_of_kerConst (by omega) hε honto⟩, ?_⟩, rank_kMat honto⟩,
    List.all_eq_true.1 (kernel_constPat (by omega) hε)⟩, constZero_of_kerConst hε⟩,
    fun q hq => ?_⟩, fun x hx => ?_⟩
  · -- the order test
    have hvalid : (GroupIso.PermGrp.mk (b + 1) (cSig J v w)).Valid := by
      intro l' hl'
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hl'
      have := (hsf q (hσs ▸ hq)).2
      rw [List.getD_eq_getElem _ _ hq] at this
      exact ⟨_, this⟩
    rw [hordA _ hvalid]
    change Nat.card (genGroup (b + 1) (cSig J v w)) * 2 = _
    rw [genGroup_eq_alt hσs (fun q hq => ⟨sf q hq, hsf q hq⟩)]
    have : Nontrivial (Fin (b + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
    have h2 := two_mul_nat_card_alternatingGroup (α := Fin (b + 1))
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin (b + 1)), Fintype.card_fin] at h2
    omega
  · -- the generators of `S`
    obtain ⟨hs, hperm⟩ := hsf q hq
    refine ⟨isPerm_of_permRep hperm, chkEq_of_Pres hperm ?_⟩
    rw [idMatL_dec, List.getD_eq_getElem _ _ hq, ← matLin_eq', ← hs]
    exact fun Y hY => hGN.eqv (sf q hq) hY
  · -- the generators of `P`
    obtain ⟨hl, hhl, rfl⟩ := List.mem_map.1 hx
    obtain ⟨g, hgP, hg⟩ := Alg.gen_mem J.base.gens hbase.gens hhl
    have hconjS : ∀ s ∈ matGroup J.base.p J.base.d J.S,
        g * s * g⁻¹ ∈ matGroup J.base.p J.base.d J.S := fun s hs => by
      have := hnorm.conj_mem ⟨s, hSP hs⟩ ((Subgroup.mem_subgroupOf).2 hs) ⟨g, hgP⟩
      exact (Subgroup.mem_subgroupOf).1 this
    have hconjS' : ∀ s ∈ matGroup J.base.p J.base.d J.S,
        g⁻¹ * s * g ∈ matGroup J.base.p J.base.d J.S := fun s hs => by
      have := hnorm.conj_mem ⟨s, hSP hs⟩ ((Subgroup.mem_subgroupOf).2 hs) ⟨g, hgP⟩⁻¹
      have h2 : g⁻¹ * s * g ∈ J.Sg := by simpa using (Subgroup.mem_subgroupOf).1 this
      exact h2
    obtain ⟨π, hπ⟩ := exists_conj_perm (ι := ι) (by omega) hconjS hconjS'
    have hconj : ∀ s : matGroup J.base.p J.base.d J.S, ∃ t : matGroup J.base.p J.base.d J.S,
        (s : GLin (ZMod J.base.p) (Vec J.base.p J.base.d)) * g = g * t ∧
          (ι s : Equiv.Perm (Fin (b + 1))) = π * ι t * π⁻¹ := by
      intro s
      refine ⟨⟨g⁻¹ * s * g, hconjS' s s.2⟩, by simp [mul_assoc], ?_⟩
      rw [← hπ]
      congr 3
      ext1
      simp [mul_assoc]
    -- the letter permutations of the conjugated generators
    have hστ : ∀ q < (cSig J v w).length, PermRep (b + 1) ((cSig J v w).getD q []) (σf q) ∧
        PermRep (b + 1) ((tauOf J.base.p J.base.d (cO J v) (cSt J v w) J.S hl).getD q [])
          (π * σf q * π⁻¹) := by
      intro q hq
      have hq' : q < J.S.length := hσs ▸ hq
      rw [hσf q hq']
      refine ⟨(hsf q hq').2, ?_⟩
      set t := sf q hq'
      have hmat := matLin_conj (hbase.gens hl hhl) hg (hsf q hq').1
      rw [← hπ t]
      rw [List.getD_eq_getElem _ _ (by simp [tauOf]; exact hq')]
      simp only [tauOf, List.getElem_map]
      exact actSt_permRep hpres' hO ⟨g * t * g⁻¹, hconjS t t.2⟩ hmat
    exact piMu_flag hGN ha8 hg hconj hστ (fun R h0 hcl => htr R h0 fun q hq y hy =>
      hcl q (hσs ▸ hq) y hy)

end GroupIso.W4AltDom
