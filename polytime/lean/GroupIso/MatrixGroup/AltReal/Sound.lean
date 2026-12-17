import GroupIso.MatrixGroup.AltReal.Decode
import GroupIso.MatrixGroup.AltDom.Perms
import GroupIso.Cited.Algorithmic.Sims71
import GroupIso.MatrixGroup.Alg.FlagSpec

/-!
# `app:matrix-alternating-realization`: soundness of the tests

`app:matrix-alternating-realization`. If a candidate passes all the tests of `okAll`, its output satisfies
`AltRealSpec` (`sound`). The letter action of `S`, the homomorphisms `π`, `μ` of `P` and the
presentation of `W` are read from the uniqueness of the presentations (`presSub`, `psiHom`,
`muHom` of `GroupIso.MatrixGroup.AltReal.Tens`); the letter image is `Alt_a` because its order
`a!/2` (`Cited.sims71_order`) makes it a subgroup of index two of `Sym_a`.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

/-- The elements presented with multiplicity matrix `1`. -/
def presSub1 {d a m : ℕ} (ε : Tens p a m →ₗ[ZMod p] Vec p d) :
    Subgroup (GLin (ZMod p) (Vec p d)) where
  carrier := {g | ∃ ψ, Pres ε (g : Vec p d →ₗ[ZMod p] Vec p d) ψ 1}
  one_mem' := ⟨1, pres_one ε⟩
  mul_mem' := fun {g h} ⟨ψ, hg⟩ ⟨ψ', hh⟩ => ⟨ψ * ψ', by
    rw [Units.val_mul, Module.End.mul_eq_comp]
    have := pres_mul hg hh
    rwa [mul_one] at this⟩
  inv_mem' := fun {g} ⟨ψ, hg⟩ => by
    refine ⟨ψ⁻¹, fun Y hY => ?_⟩
    have h1 := hg _ (inAug_permTens ψ⁻¹ 1 hY)
    rw [permTens_mul, mul_inv_cancel, mul_one, permTens_one] at h1
    have h2 := congrArg (fun x => ((g⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) x) h1
    rw [← h2]
    change (((g⁻¹ * g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)) _ = _
    rw [inv_mul_cancel]; rfl

theorem presSub1_le {d a m : ℕ} (ε : Tens p a m →ₗ[ZMod p] Vec p d) : presSub1 ε ≤ presSub ε :=
  fun _ ⟨ψ, h⟩ => ⟨ψ, 1, isUnit_one, h⟩

/-- An element of `matGroup` given by a listed generator. -/
theorem exists_idx_of_gen {d : ℕ} {gens : List FMat} {g : GLin (ZMod p) (Vec p d)}
    (hg : g ∈ {g : GLin (ZMod p) (Vec p d) | ∃ M ∈ gens, (g : Vec p d →ₗ[ZMod p] Vec p d) =
      matLin p d M}) :
    ∃ j, ∃ hj : j < gens.length, (g : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d gens[j] := by
  obtain ⟨M, hM, he⟩ := hg
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hM
  exact ⟨j, hj, he⟩

/-- `matLin` is `toLin'` of the decoded matrix. -/
theorem matLin_eq {d : ℕ} (M : FMat) : matLin p d M = Matrix.toLin' (M[d, d] M) := rfl

/-- **Soundness of the tests**, on the data of an accepted candidate (`app:matrix-alternating-realization`). -/
theorem sound_core {d b m : ℕ} (sgens pgens : List FMat) (hSP : matGroup p d sgens ≤ matGroup p d pgens)
    (hSwf : ∀ M ∈ sgens, MatOK p d M) (hd : 1 ≤ d) (E : FMat) (σs : List (List ℕ)) (PM : List (Bool × List ℕ × FMat))
    (h8 : 8 ≤ b + 1) (hdim : 3 * ((b + 1) * m) ≤ 4 * d)
    (hord : Nat.card (genGroup (b + 1) σs) * 2 = (b + 1).factorial)
    (hrank : FpLA.rank p d (b * m) (kMat p d (b + 1) m E) = d)
    (hker : (FpLA.kernel p d (b * m) (kMat p d (b + 1) m E)).all (constPat p (b + 1) m) = true)
    (hcz : constZero p d (b + 1) m (kMat p d (b + 1) m E) = true)
    (hσlen : σs.length = sgens.length) (hPMlen : PM.length = pgens.length)
    (hS : ∀ q < sgens.length, isPerm (b + 1) (σs.getD q []) = true ∧
      chkEq p d (b + 1) m E (sgens.getD q []) (σs.getD q []) (idMatL m) = true)
    (hP : ∀ j < pgens.length, isPerm (b + 1) (PM.getD j (false, [], [])).2.1 = true ∧
      chkEq p d (b + 1) m E (pgens.getD j []) (PM.getD j (false, [], [])).2.1
        (PM.getD j (false, [], [])).2.2 = true) :
    AltRealSpec (matGroup p d pgens) (matGroup p d sgens) sgens pgens
      (b + 1, m, σs, E, PM.map (·.2.1), PM.map (·.2.2)) := by
  set ε := tensLin p d (b + 1) m E with hεdef
  have hε : KerConst ε := kerConst_of_tests hker hcz
  have honto := onto_of_rank (p := p) hrank
  have ha5 : 5 ≤ b + 1 := by omega
  have ha3 : 3 ≤ b + 1 := by omega
  -- `m ≥ 1`
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    obtain ⟨Y, -, hY⟩ := honto (Pi.single ⟨0, hd⟩ 1)
    have hY0 : Y = 0 := by subst hm0; funext j r; exact r.elim0
    rw [hY0, map_zero] at hY
    have := congrFun hY ⟨0, hd⟩
    simp at this
  -- the generators of `S`
  have hSgen : ∀ q (hq : q < sgens.length), ∃ σ : Equiv.Perm (Fin (b + 1)),
      PermRep (b + 1) (σs.getD q []) σ ∧ Pres ε (matLin p d sgens[q]) σ 1 := by
    intro q hq
    obtain ⟨h1, h2⟩ := hS q hq
    obtain ⟨σ, hσ⟩ := permRep_of_isPerm h1
    refine ⟨σ, hσ, ?_⟩
    have := pres_of_chkEq hσ h2
    rw [idMatL_dec] at this
    rw [List.getD_eq_getElem _ _ hq] at this
    exact this
  -- the generators of `P`
  have hPgen : ∀ j (hj : j < pgens.length), ∃ σ : Equiv.Perm (Fin (b + 1)),
      PermRep (b + 1) (PM.getD j (false, [], [])).2.1 σ ∧
      Pres ε (matLin p d pgens[j]) σ (M[m, m] (PM.getD j (false, [], [])).2.2) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hP j hj
    obtain ⟨σ, hσ⟩ := permRep_of_isPerm h1
    refine ⟨σ, hσ, ?_⟩
    have := pres_of_chkEq hσ h2
    rw [List.getD_eq_getElem _ _ hj] at this
    exact this
  -- `S ≤ presSub1 ε`, `P ≤ presSub ε`
  have hS1 : matGroup p d sgens ≤ presSub1 ε := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    obtain ⟨q, hq, he⟩ := exists_idx_of_gen hg
    obtain ⟨σ, -, hpres⟩ := hSgen q hq
    exact ⟨σ, he ▸ hpres⟩
  have hPpres : matGroup p d pgens ≤ presSub ε := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    obtain ⟨j, hj, he⟩ := exists_idx_of_gen hg
    obtain ⟨σ, -, hpres⟩ := hPgen j hj
    rw [← he] at hpres
    exact ⟨σ, _, isUnit_of_pres hε ha3 hpres, hpres⟩
  have hSpres : matGroup p d sgens ≤ presSub ε := hS1.trans (presSub1_le ε)
  -- the homomorphisms
  set lt : matGroup p d sgens →* Equiv.Perm (Fin (b + 1)) :=
    (psiHom hε ha5 hm).comp (Subgroup.inclusion hSpres) with hlt
  set π : matGroup p d pgens →* Equiv.Perm (Fin (b + 1)) :=
    (psiHom hε ha5 hm).comp (Subgroup.inclusion hPpres) with hπ
  set μ : matGroup p d pgens →* Matrix (Fin m) (Fin m) (ZMod p) :=
    (muHom hε ha5 hm).comp (Subgroup.inclusion hPpres) with hμ
  -- elements of `S` have multiplicity matrix `1`
  have hS1' : ∀ s : matGroup p d sgens, muH (Subgroup.inclusion hSpres s) = 1 ∧
      Pres ε ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (lt s) 1 := by
    intro s
    obtain ⟨ψ, hψ⟩ := hS1 s.2
    have := psiH_eq hε ha5 hm (g := Subgroup.inclusion hSpres s) hψ
    refine ⟨this.2, ?_⟩
    change Pres ε _ (psiH (Subgroup.inclusion hSpres s)) 1
    rw [this.1]; exact hψ
  -- injectivity of the letter action
  have hinj : Function.Injective lt := by
    rw [injective_iff_map_eq_one]
    intro s hs
    have hpres := (hS1' s).2
    rw [hs] at hpres
    apply Subtype.ext
    apply Units.ext
    apply LinearMap.ext
    intro u
    obtain ⟨Y, hY, rfl⟩ := honto u
    rw [hpres Y hY, permTens_one]
    rfl
  -- the letter image
  have hrange : lt.range = genGroup (b + 1) σs := by
    apply le_antisymm
    · rintro _ ⟨s, rfl⟩
      obtain ⟨s, hs⟩ := s
      induction hs using Subgroup.closure_induction with
      | mem g hg =>
        obtain ⟨q, hq, he⟩ := exists_idx_of_gen hg
        obtain ⟨σ, hσ, hpres⟩ := hSgen q hq
        have := psiH_eq hε ha5 hm (g := Subgroup.inclusion hSpres ⟨g, Subgroup.subset_closure hg⟩)
          (he ▸ hpres)
        change psiH _ ∈ _
        rw [this.1]
        exact mem_genGroup_of_permRep (List.getElem_mem (hσlen ▸ hq))
          (by rwa [List.getD_eq_getElem _ _ (hσlen ▸ hq)] at hσ)
      | one => exact (map_one lt) ▸ Subgroup.one_mem _
      | mul x y hx hy ihx ihy =>
        have := lt.map_mul ⟨x, hx⟩ ⟨y, hy⟩
        rw [show (⟨x * y, Subgroup.mul_mem _ hx hy⟩ : matGroup p d sgens) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl,
          this]
        exact Subgroup.mul_mem _ ihx ihy
      | inv x hx ihx =>
        have := lt.map_inv ⟨x, hx⟩
        rw [show (⟨x⁻¹, Subgroup.inv_mem _ hx⟩ : matGroup p d sgens) = (⟨x, hx⟩)⁻¹ from rfl, this]
        exact Subgroup.inv_mem _ ihx
    · refine (Subgroup.closure_le _).2 ?_
      rintro σ ⟨l, hl, hσ⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hl
      have hq' : q < sgens.length := hσlen ▸ hq
      obtain ⟨g, hg, hge⟩ := Alg.gen_mem sgens hSwf (List.getElem_mem hq')
      obtain ⟨σ', hσ', hpres⟩ := hSgen q hq'
      rw [List.getD_eq_getElem _ _ hq] at hσ'
      have hσσ' := hσ.unique hσ'
      refine ⟨⟨g, hg⟩, ?_⟩
      have := psiH_eq hε ha5 hm (g := Subgroup.inclusion hSpres ⟨g, hg⟩) (hge ▸ hpres)
      change psiH _ = _
      rw [this.1, hσσ']
  -- the letter image is `Alt_{b+1}`
  have halt : lt.range = alternatingGroup (Fin (b + 1)) := by
    rw [hrange]
    apply Equiv.Perm.eq_alternatingGroup_of_index_eq_two
    have h1 := (genGroup (b + 1) σs).card_mul_index
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin (b + 1)), Fintype.card_fin] at h1
    have hpos : 0 < Nat.card (genGroup (b + 1) σs) := Nat.card_pos
    have : Nat.card (genGroup (b + 1) σs) * (genGroup (b + 1) σs).index =
        Nat.card (genGroup (b + 1) σs) * 2 := by rw [h1, hord]
    exact Nat.eq_of_mul_eq_mul_left hpos this
  -- the output
  refine ⟨⟨lt, hinj, halt, ?_, hSP, π, μ, ?_, ?_, ?_, ?_⟩, hdim⟩
  · -- `lt` on the generators of `S`
    intro j hj g hg
    obtain ⟨σ, hσ, hpres⟩ := hSgen j hj
    have := psiH_eq hε ha5 hm (g := Subgroup.inclusion hSpres g) (hg ▸ hpres)
    change psiH _ = _
    dsimp only
    rw [this.1, List.getD_eq_getElem _ _ (by simp [hσlen, hj]), List.getElem_map]
    rw [List.getD_eq_getElem _ _ (hσlen ▸ hj)] at hσ
    exact (W3AltDom.decPerm_eq' hσ).symm
  · -- `π` on the generators of `P`
    intro j hj g hg
    obtain ⟨σ, hσ, hpres⟩ := hPgen j hj
    have := psiH_eq hε ha5 hm (g := Subgroup.inclusion hPpres g) (hg ▸ hpres)
    change psiH _ = _
    dsimp only
    rw [this.1, List.getD_eq_getElem _ _ (by simp [hPMlen, hj]), List.getElem_map]
    rw [List.getD_eq_getElem _ _ (hPMlen ▸ hj)] at hσ
    rw [List.getElem_map]
    exact (W3AltDom.decPerm_eq' hσ).symm
  · -- `μ` on the generators of `P`
    intro j hj g hg
    obtain ⟨σ, hσ, hpres⟩ := hPgen j hj
    have := psiH_eq hε ha5 hm (g := Subgroup.inclusion hPpres g) (hg ▸ hpres)
    change muH _ = _
    dsimp only
    rw [this.2, List.getD_eq_getElem _ _ (hPMlen ▸ hj),
      List.getD_eq_getElem _ _ (by simp [hPMlen, hj]), List.getElem_map, List.getElem_map]
    rfl
  · -- `μ` trivial on `S` and `π` extends the letter action
    intro s
    exact ⟨(hS1' s).1, rfl⟩
  · -- the presentation
    refine ⟨fun _ _ => Submodule.mem_top, fun u _ => ?_, fun Y hY => ?_, fun h Y hY => ?_⟩
    · obtain ⟨Y, hY, he⟩ := honto u
      exact ⟨Y, hY, by rw [he, sub_self]; exact Submodule.zero_mem _⟩
    · rw [Submodule.mem_bot]; exact hε Y hY
    · rw [Submodule.mem_bot, sub_eq_zero]
      exact pres_psiH (Subgroup.inclusion hPpres h) Y hY

omit [Fact p.Prime] in
/-- A flagged `piMu` passed its tests. -/
theorem piMu_spec {n a m : ℕ} {E h : FMat} {σs τs : List (List ℕ)}
    (hflag : (piMu p n a m E h σs τs).1 = true) :
    isPerm a (piMu p n a m E h σs τs).2.1 = true ∧
      chkEq p n a m E h (piMu p n a m E h σs τs).2.1 (piMu p n a m E h σs τs).2.2 = true := by
  unfold piMu at hflag ⊢
  generalize hL : ((List.range a).map (tryPi p n a m E h σs τs)).filter (·.1) = L at hflag ⊢
  cases L with
  | nil => simp at hflag
  | cons x xs =>
    simp only [List.headD_cons] at hflag ⊢
    have hx : x ∈ ((List.range a).map (tryPi p n a m E h σs τs)).filter (·.1) := by
      rw [hL]; exact List.mem_cons_self
    obtain ⟨hx1, -⟩ := List.mem_filter.1 hx
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx1
    simp only [tryPi, Bool.and_eq_true] at hflag ⊢
    exact hflag

/-- **Soundness**: under the validity of `app:matrix-alternating-realization`, the output of an
accepted candidate satisfies `AltRealSpec` (`app:matrix-alternating-realization`). -/
theorem sound {ordA : GroupIso.PermGrp → ℕ}
    (hordA : ∀ I : GroupIso.PermGrp, I.Valid → ordA I = Nat.card I.G)
    (J : AltRealInst) (hV : AltRealValid J) {v w : FVec} (hok : okAll J v w ordA = true) :
    AltRealSpec J.base.H J.Sg J.S J.base.gens (outOf J v w) := by
  have : Fact J.base.p.Prime := ⟨hV.1.prime⟩
  obtain ⟨hbase, hlifts, -, -, ⟨a₀, ha₀, hdel⟩, -⟩ := hV
  -- the tests
  simp only [okAll, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨h8, hdim⟩, hord⟩, hrank⟩, hker⟩, hcz⟩, hS⟩, hP⟩ := hok
  obtain ⟨b, hb⟩ : ∃ b, cA J v w = b + 1 := ⟨cA J v w - 1, by omega⟩
  -- `S ≤ P`, well-formed generators
  have hSwf : ∀ M ∈ J.S, MatOK J.base.p J.base.d M := fun M hM => (hlifts M hM).1
  have hSP : J.Sg ≤ J.base.H := by
    refine (Subgroup.closure_le _).2 fun g hg => ?_
    obtain ⟨M, hM, he⟩ := hg
    obtain ⟨-, g', hg', he'⟩ := hlifts M hM
    have : g = g' := Units.ext (he.trans he'.symm)
    exact this ▸ hg'
  -- `d ≥ 1`
  have hd : 1 ≤ J.base.d := by
    by_contra h0
    have hd0 : J.base.d = 0 := by omega
    obtain ⟨m₀, ι, -, -⟩ := hdel
    have hsub : Subsingleton J.Sg := by
      constructor
      intro x y
      apply Subtype.ext
      apply Units.ext
      apply LinearMap.ext
      intro u
      have : Subsingleton (Vec J.base.p J.base.d) := by
        rw [hd0]; infer_instance
      exact Subsingleton.elim _ _
    have hnt : Nontrivial (alternatingGroup (Fin a₀)) :=
      alternatingGroup.nontrivial_of_three_le_card (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    obtain ⟨x, y, hxy⟩ := hnt.exists_pair_ne
    exact hxy (ι.symm.injective (Subsingleton.elim _ _))
  -- the letter permutations of the generators of `S`
  have hσlen : (cSig J v w).length = J.S.length := by simp [cSig]
  have hSq : ∀ q < J.S.length, isPerm (b + 1) ((cSig J v w).getD q []) = true ∧
      chkEq J.base.p J.base.d (b + 1) (cM J v w) (cE J v w) (J.S.getD q []) ((cSig J v w).getD q [])
        (idMatL (cM J v w)) = true := by
    intro q hq
    have := hS
    simp only [okS, List.all_eq_true, List.mem_range, Bool.and_eq_true, hb] at this
    exact this q hq
  have hord' : Nat.card (genGroup (b + 1) (cSig J v w)) * 2 = (b + 1).factorial := by
    have hvalid : (GroupIso.PermGrp.mk (b + 1) (cSig J v w)).Valid := by
      intro l hl
      obtain ⟨q, hq, rfl⟩ := List.mem_iff_getElem.1 hl
      have := (hSq q (hσlen ▸ hq)).1
      rw [List.getD_eq_getElem _ _ hq] at this
      exact permRep_of_isPerm this
    rw [hb] at hord
    have := hordA _ hvalid
    rw [this] at hord
    exact hord
  -- the generators of `P`
  have hPMlen : (cPM J v w).length = J.base.gens.length := by simp [cPM]
  have hPj : ∀ j < J.base.gens.length, isPerm (b + 1) ((cPM J v w).getD j (false, [], [])).2.1 = true ∧
      chkEq J.base.p J.base.d (b + 1) (cM J v w) (cE J v w) (J.base.gens.getD j [])
        ((cPM J v w).getD j (false, [], [])).2.1 ((cPM J v w).getD j (false, [], [])).2.2 = true := by
    intro j hj
    have hget : (cPM J v w).getD j (false, [], []) = piMu J.base.p J.base.d (cA J v w) (cM J v w)
        (cE J v w) J.base.gens[j] (cSig J v w)
        (tauOf J.base.p J.base.d (cO J v) (cSt J v w) J.S J.base.gens[j]) := by
      rw [List.getD_eq_getElem _ _ (by rw [hPMlen]; exact hj)]
      simp [cPM]
    have hflag := hP _ (List.getElem_mem (by rw [hPMlen]; exact hj))
    rw [← List.getD_eq_getElem _ (false, [], []) (by rw [hPMlen]; exact hj), hget] at hflag
    rw [hget, List.getD_eq_getElem _ _ hj, ← hb]
    exact piMu_spec hflag
  -- conclude
  rw [show outOf J v w = (b + 1, cM J v w, cSig J v w, cE J v w, (cPM J v w).map (·.2.1),
    (cPM J v w).map (·.2.2)) by rw [outOf, hb]]
  rw [hb] at hdim hrank hker hcz
  simp only [cK, hb, Nat.add_sub_cancel] at hrank hker hcz
  exact sound_core J.S J.base.gens hSP hSwf hd (cE J v w) (cSig J v w) (cPM J v w) (by omega)
    hdim hord' hrank (List.all_eq_true.2 hker) hcz hσlen hPMlen hSq hPj

end GroupIso.W4AltDom
