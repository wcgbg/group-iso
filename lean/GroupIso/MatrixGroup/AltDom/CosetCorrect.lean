import GroupIso.MatrixGroup.AltDom.CosetBFS

/-!
# `thm:alternating-dominant-actions`: correctness of the coset enumeration

`thm:alternating-dominant-actions`. For a valid instance and lifts generating `N_blk` modulo `O_p(H)`:

* `BfsSem`: the representatives lift elements of `N_blk`, the first is the identity, and they lie
  in distinct cosets of `C`; it holds initially and is preserved by `bfsStep` (`bfsStep_sem`),
  which strictly increases their number, bounded by `[N_blk : C] ≤ budget^{c₀+1}`;
* `cosets_surj`: when the search stops, every coset is represented (the represented cosets are
  closed under the listed generators and under `O_p(H) ≤ C`, which generate `N_blk`);
* `regAlg_spec`: the regular action of `N_blk` on `N_blk/C`, transported to the representatives,
  has kernel `C` and is listed by `regAlg`.
-/

namespace GroupIso.MatrixGroup.W3AltDom

open Turing.MultiTapeTM GroupIso.MatrixGroup GroupIso.MatrixGroup.LCLinks
  GroupIso.GroupIsoSec.ModAlg

/-! ### Lifts of products and inverses -/

section Lifts

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

theorem isLift_mul {A B : FMat} {a b : GLin (ZMod p) (Vec p d)} (hA : IsLift p d A a)
    (hB : IsLift p d B b) : IsLift p d (normF p d (matMulF p d A B)) (a * b) := by
  rw [isLift_iff, normF_dec, matMulF_dec, isLift_iff.1 hA, isLift_iff.1 hB, map_mul]

theorem isLift_inv {A : FMat} {a : GLin (ZMod p) (Vec p d)} (hA : IsLift p d A a) :
    IsLift p d (normF p d (invL p d A)) a⁻¹ := by
  have hU : IsUnit (decMat (decFp p) d d A) := by
    rw [isLift_iff.1 hA]; exact (Group.isUnit a).map psiM
  rw [isLift_iff, normF_dec, (invL_dec d A hU).1, isLift_iff.1 hA]
  exact Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])

theorem isLift_one : IsLift p d (normF p d (idMatL d)) (1 : GLin (ZMod p) (Vec p d)) := by
  rw [isLift_iff, normF_dec, idMatL_dec, map_one]

end Lifts

/-! ### The search -/

section Search

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {J : AltDomInst}
  [Fact J.base.base.p.Prime]
  (hS : FlagOut.Spec J.base.base.p J.base.base.d J.base.flag J.base.base.H)
  (hbd : J.base.base.p ^ J.base.base.d ≤ J.base.base.budget) {c₀ : ℕ}
  (hfac : FactorSpec J.base.base.H J.base.flag c₀ J.comp.1 J.comp.2.1)

local notation "N" => nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag
local notation "Cn" => Subgroup.subgroupOf (centralC J.base.base.H (Prod.fst (Prod.snd J.comp)))
  (nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag)
local notation "Lift" => IsLift J.base.base.p J.base.base.d

include hS hfac in
theorem cn_normal : (Cn).Normal :=
  ⟨fun _ hn g => Subgroup.mem_subgroupOf.2
    (hfac.normal _ (mem_H_of_nblk hS g.2) _ (Subgroup.mem_subgroupOf.1 hn))⟩

include hmemb hS hbd hfac in
/-- **The membership test, on cosets**: `r⁻¹ x ∈ C` iff `x C = r C`. -/
theorem memJ_iff {X Rm : FMat} {x r : N} (hX : Lift X (x : GLin (ZMod J.base.base.p)
    (Vec J.base.base.p J.base.base.d))) (hR : Lift Rm (r : GLin (ZMod J.base.base.p)
      (Vec J.base.base.p J.base.base.d))) :
    memJ memb J (mulJ J (invJ J Rm) X) = true ↔
      (QuotientGroup.mk x : N ⧸ Cn) = QuotientGroup.mk r := by
  have hl : Lift (mulJ J (invJ J Rm) X) ((r⁻¹ * x : N) : GLin (ZMod J.base.base.p)
      (Vec J.base.base.p J.base.base.d)) := by
    have := isLift_mul (isLift_inv hR) hX
    simpa [mulJ, invJ] using this
  rw [memJ, memC_iff hS hbd hfac hmemb hl, eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf]

/-- **The invariant of the search**: the representatives lift elements of `N_blk`, the first is
the identity, and they lie in distinct cosets of `C`. -/
def BfsSem (R : List FMat) : Prop :=
  ∃ rs : List N, ∃ hlen : rs.length = R.length,
    (∀ i (hi : i < R.length), Lift R[i] (rs[i]'(hlen ▸ hi) : GLin (ZMod J.base.base.p)
      (Vec J.base.base.p J.base.base.d))) ∧
    rs.head? = some 1 ∧ (rs.map (QuotientGroup.mk : N → N ⧸ Cn)).Nodup

theorem bfsInit_sem (ls : List FMat) : BfsSem (J := J) (bfsInit (J, ls)) := by
  refine ⟨[1], rfl, fun i hi => ?_, rfl, by simp⟩
  have : i = 0 := by simpa [bfsInit] using hi
  subst this
  exact isLift_one

include hmemb hS hbd hfac in
/-- **One step of the search** adds a representative of a new coset. -/
theorem bfsStep_sem {ls : List FMat} (hls : ∀ M ∈ ls, ∃ g : N, Lift M (g : GLin
      (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)))
    {R : List FMat} (hR : BfsSem (J := J) R) (hd : bfsDone memb (J, ls) R = false) :
    BfsSem (J := J) (bfsStep memb (J, ls) R) ∧ R.length < Nat.card (N ⧸ Cn) := by
  classical
  have := LCSel.finite_glin (p := J.base.base.p) (d := J.base.base.d)
  obtain ⟨rs, hlen, hlift, hhead, hnd⟩ := hR
  have hany : (cands J ls R).any (isNew memb J R) = true := by
    simpa [bfsDone] using hd
  obtain ⟨x, hx, hxn⟩ := List.any_eq_true.1 hany
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hx, hxn⟩)
  have hym := List.mem_of_find?_eq_some hy
  have hyn : isNew memb J R y = true := List.find?_some hy
  obtain ⟨r, hr, hgr⟩ := List.mem_flatMap.1 hym
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hgr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨g', hg'⟩ := hls g hg
  set z : N := g' * rs[i]'(hlen ▸ hi) with hz
  have hzl : Lift (mulJ J g R[i]) (z : GLin (ZMod J.base.base.p)
      (Vec J.base.base.p J.base.base.d)) := isLift_mul hg' (hlift i hi)
  -- the new coset differs from the known ones
  have hnew : (QuotientGroup.mk z : N ⧸ Cn) ∉ rs.map (QuotientGroup.mk : N → N ⧸ Cn) := by
    intro hmem
    obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem hmem
    rw [List.getElem_map] at hjz
    have hj' : j < R.length := by simpa [hlen] using hj
    have hall := List.all_eq_true.1 hyn R[j] (List.getElem_mem hj')
    have := (memJ_iff hmemb hS hbd hfac hzl (hlift j hj')).2 hjz.symm
    simp [this] at hall
  have hnd' : ((rs ++ [z]).map (QuotientGroup.mk : N → N ⧸ Cn)).Nodup := by
    have e : ((rs ++ [z]).map (QuotientGroup.mk : N → N ⧸ Cn)) =
        (rs.map (QuotientGroup.mk : N → N ⧸ Cn)).concat (QuotientGroup.mk z) := by
      simp [List.concat_eq_append]
    rw [e]
    exact List.Nodup.concat hnew hnd
  refine ⟨⟨rs ++ [z], by simp [bfsStep, hlen], fun k hk => ?_, ?_, hnd'⟩, ?_⟩
  · simp only [bfsStep, hy, Option.getD_some] at hk ⊢
    rcases lt_or_ge k R.length with hkR | hkR
    · rw [List.getElem_append_left hkR, List.getElem_append_left (hlen ▸ hkR)]
      exact hlift k hkR
    · have hk' : k = R.length := by simp at hk; omega
      subst hk'
      rw [List.getElem_append_right (le_refl _), List.getElem_append_right (hlen ▸ le_refl _)]
      simpa [hlen] using hzl
  · cases rs with
    | nil => simp at hhead
    | cons a l => simpa using hhead
  · have : Fintype (N ⧸ Cn) := Fintype.ofFinite _
    have hcard := hnd'.length_le_card
    rw [List.length_map, List.length_append, List.length_singleton, hlen,
      ← Nat.card_eq_fintype_card] at hcard
    omega

include hmemb hS hbd hfac in
/-- **The search stops with every coset represented.** -/
theorem cosets_surj {ls : List FMat} (hls : ∀ M ∈ ls, ∃ g : N, Lift M (g : GLin
      (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)))
    (hgen : matGroup J.base.base.p J.base.base.d ls ⊔ opc J.base.base.H = N)
    {R : List FMat} {rs : List N} (hlen : rs.length = R.length)
    (hlift : ∀ i (hi : i < R.length), Lift R[i] (rs[i]'(hlen ▸ hi) : GLin (ZMod J.base.base.p)
      (Vec J.base.base.p J.base.base.d)))
    (hhead : rs.head? = some 1) (hdone : bfsDone memb (J, ls) R = true) :
    ∀ q : N ⧸ Cn, q ∈ rs.map (QuotientGroup.mk : N → N ⧸ Cn) := by
  classical
  have := LCSel.finite_glin (p := J.base.base.p) (d := J.base.base.d)
  have := cn_normal hS hfac
  set S : Set (N ⧸ Cn) := {q | q ∈ rs.map (QuotientGroup.mk : N → N ⧸ Cn)} with hSdef
  -- closure under the listed generators
  have hgenS : ∀ M ∈ ls, ∀ g : N, Lift M (g : GLin (ZMod J.base.base.p)
      (Vec J.base.base.p J.base.base.d)) → ∀ q ∈ S, g • q ∈ S := by
    intro M hM g hg q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show q ∈ rs.map _ from hq)
    rw [List.getElem_map]
    have hi' : i < R.length := by simpa [hlen] using hi
    have hcand : mulJ J M R[i] ∈ cands J ls R :=
      List.mem_flatMap.2 ⟨R[i], List.getElem_mem hi', List.mem_map.2 ⟨M, hM, rfl⟩⟩
    have hnn : isNew memb J R (mulJ J M R[i]) = false := by
      by_contra h
      rw [Bool.not_eq_false] at h
      have : (cands J ls R).any (isNew memb J R) = true := List.any_eq_true.2 ⟨_, hcand, h⟩
      simp [bfsDone, this] at hdone
    rw [isNew, Bool.eq_false_iff, Ne, List.all_eq_true] at hnn
    push Not at hnn
    obtain ⟨r', hr', hr'm0⟩ := hnn
    have hr'm : memJ memb J (mulJ J (invJ J r') (mulJ J M R[i])) = true := by simpa using hr'm0
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr'
    have hzl := isLift_mul hg (hlift i hi')
    have heq := (memJ_iff hmemb hS hbd hfac (x := g * rs[i]) hzl (hlift j hj)).1 hr'm
    show (g • (QuotientGroup.mk rs[i] : N ⧸ Cn)) ∈ rs.map _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, heq]
    exact List.mem_map_of_mem (List.getElem_mem _)
  -- closure under `O_p(H) ≤ C`
  have hopS : ∀ g : N, (g : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)) ∈
      opc J.base.base.H → ∀ q ∈ S, g • q ∈ S := by
    intro g hg q hq
    induction q using QuotientGroup.induction_on with
    | H r =>
      have hgC : g ∈ Cn := Subgroup.mem_subgroupOf.2 (le_sup_left (a := opc J.base.base.H) hg)
      have : (g • (QuotientGroup.mk r : N ⧸ Cn)) = QuotientGroup.mk r := by
        rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
        have := (inferInstance : (Cn).Normal).conj_mem _ (Subgroup.inv_mem _ hgC) r⁻¹
        simpa [mul_assoc] using this
      rw [this]; exact hq
  -- closure under `N_blk`
  have hall : ∀ g : N, ∀ q ∈ S, g • q ∈ S := by
    have hcl : (⊤ : Subgroup N) = Subgroup.closure ({g : N | (∃ M ∈ ls, Lift M (g : GLin
        (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d))) ∨ (g : GLin
          (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)) ∈ opc J.base.base.H}) := by
      symm
      rw [eq_top_iff]
      rintro ⟨g, hg⟩ -
      rw [← hgen] at hg
      have hsub : matGroup J.base.base.p J.base.base.d ls ⊔ opc J.base.base.H ≤
          (Subgroup.closure ({g : N | (∃ M ∈ ls, Lift M (g : GLin (ZMod J.base.base.p)
            (Vec J.base.base.p J.base.base.d))) ∨ (g : GLin (ZMod J.base.base.p)
              (Vec J.base.base.p J.base.base.d)) ∈ opc J.base.base.H})).map
                (nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag).subtype := by
        refine sup_le ?_ ?_
        · rw [matGroup, Subgroup.closure_le]
          rintro x ⟨M, hM, hx⟩
          obtain ⟨g', hg'⟩ := hls M hM
          have : x = (g' : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)) :=
            Units.ext (by rw [hx]; exact hg')
          exact ⟨g', Subgroup.subset_closure (Or.inl ⟨M, hM, hg'⟩), this.symm⟩
        · intro x hx
          exact ⟨⟨x, opc_le_nblk' hS hx⟩, Subgroup.subset_closure (Or.inr hx), rfl⟩
      obtain ⟨g', hg', hgg⟩ := hsub hg
      rwa [show (⟨g, _⟩ : N) = g' from Subtype.ext hgg.symm]
    intro g
    have hg : g ∈ (⊤ : Subgroup N) := Subgroup.mem_top g
    rw [hcl] at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨M, hM, hxM⟩ | hxo
      · exact hgenS M hM x hxM
      · exact hopS x hxo
    | one => intro q hq; rwa [one_smul]
    | mul x y _ _ hx hy => intro q hq; rw [mul_smul]; exact hx _ (hy q hq)
    | inv x _ hx =>
      intro q hq
      have hpow : ∀ k : ℕ, ∀ q ∈ S, x ^ k • q ∈ S := by
        intro k
        induction k with
        | zero => intro q hq; rwa [pow_zero, one_smul]
        | succ k ih => intro q hq; rw [pow_succ, mul_smul]; exact ih _ (hx q hq)
      have hinv : x⁻¹ = x ^ (orderOf x - 1) := by
        rw [eq_comm, ← mul_left_cancel_iff (a := x), mul_inv_cancel, ← pow_succ',
          Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
      rw [hinv]
      exact hpow _ q hq
  intro q
  induction q using QuotientGroup.induction_on with
  | H y =>
    have h1 : (QuotientGroup.mk (1 : N) : N ⧸ Cn) ∈ S := by
      cases rs with
      | nil => simp at hhead
      | cons a l =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        exact List.mem_map_of_mem List.mem_cons_self
    have := hall y _ h1
    rwa [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one] at this

end Search

/-! ### The regular action -/

section Regular

variable {memb : PermGrp × List ℕ → Option SLP}

/-- `N_blk` of an instance. -/
abbrev nblkJ (J : AltDomInst) :
    Subgroup (GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)) :=
  nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag

/-- `C` inside `N_blk`. -/
abbrev cnJ (J : AltDomInst) : Subgroup (nblkJ J) :=
  (centralC J.base.base.H J.comp.2.1).subgroupOf (nblkJ J)

/-- **Correctness of `regAlg`** (`thm:alternating-dominant-actions`): for a valid instance and lifts generating
`N_blk` modulo `O_p(H)`, `regAlg` lists a permutation representation of `N_blk` with kernel
`C`: the action on `N_blk/C`, transported to the coset representatives. -/
theorem regAlg_spec (hmemb : MembOK memb) {c₀ C_star : ℕ} {J : AltDomInst}
    (hJ : J.Valid c₀ C_star) {ls : List FMat}
    (hls : LiftsOK J.base.base.p J.base.base.d J.base.base.H ls)
    (hgen : matGroup J.base.base.p J.base.base.d ls ⊔ opc J.base.base.H =
      nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag) :
    ∃ φ : nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag →*
        Equiv.Perm (Fin (regAlg memb c₀ (J, ls)).1),
      HomOnMats ls ((regAlg memb c₀ (J, ls)).2.map (decPerm (regAlg memb c₀ (J, ls)).1)) φ ∧
      φ.ker = (centralC J.base.base.H J.comp.2.1).subgroupOf
        (nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag) := by
  classical
  obtain ⟨⟨hV, hS⟩, hcomp⟩ := hJ
  have : Fact J.base.base.p.Prime := ⟨hV.prime⟩
  have hbd := hV.budget
  have hfac := hcomp.item2
  have := LCSel.finite_glin (p := J.base.base.p) (d := J.base.base.d)
  have hN := cn_normal hS hfac
  -- the listed generators lie in `N_blk`
  have hlsN : ∀ M ∈ ls, ∃ g : nblkJ J, IsLift J.base.base.p J.base.base.d M
      (g : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)) := by
    intro M hM
    obtain ⟨-, g, -, hg⟩ := hls M hM
    have hgN : g ∈ nblkJ J := by
      show g ∈ nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag
      rw [← hgen]
      exact le_sup_left (b := opc J.base.base.H) (Subgroup.subset_closure ⟨M, hM, hg⟩)
    exact ⟨⟨g, hgN⟩, hg.symm⟩
  -- the search terminates with representatives of all cosets
  set n := Nat.card (nblkJ J ⧸ cnJ J) with hn
  have hnle : n ≤ bfsFuel c₀ (J, ls) := by
    have h1 : n = (centralC J.base.base.H J.comp.2.1).relIndex
        (nblk J.base.base.p J.base.base.d J.base.base.H J.base.flag) := by
      rw [hn, Subgroup.relIndex, Subgroup.index]
    rw [h1, bfsFuel]
    refine hfac.index.trans ?_
    rw [show (c₀ + 1) * J.base.base.d = J.base.base.d * (c₀ + 1) by ring, pow_mul]
    exact Nat.pow_le_pow_left hbd _
  set R := cosetReps memb c₀ (J, ls) with hRdef
  have hloop : BfsSem (J := J) R ∧ bfsDone memb (J, ls) R = true := loopFuel_done_of_measure
    (done := bfsDone memb (J, ls))
    (step := bfsStep memb (J, ls)) (fun R => BfsSem (J := J) R) (fun R => n - R.length)
    (fun R hR hd => (bfsStep_sem hmemb hS hbd hfac hlsN hR hd).1)
    (fun R hR hd => by
      have h2 : R.length < n := (bfsStep_sem hmemb hS hbd hfac hlsN hR hd).2
      have hl : (bfsStep memb (J, ls) R).length = R.length + 1 := by simp [bfsStep]
      show n - (bfsStep memb (J, ls) R).length < n - R.length
      rw [hl]
      omega)
    (bfsFuel c₀ (J, ls)) (bfsInit (J, ls)) (bfsInit_sem ls) (by omega)
  obtain ⟨⟨rs, hlen, hlift, hhead, hnd⟩, hdone⟩ := hloop
  have hsurj := cosets_surj hmemb hS hbd hfac hlsN hgen hlen hlift hhead hdone
  -- the bijection between the representatives and the cosets
  let e : Fin R.length → nblkJ J ⧸ cnJ J := fun i =>
    QuotientGroup.mk (rs[(i : ℕ)]'(by rw [hlen]; exact i.2))
  have he : Function.Bijective e := by
    refine ⟨fun i j hij => ?_, fun q => ?_⟩
    · have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := j)
        (hi := by simp [hlen]) (hj := by simp [hlen])).1
        (by simpa [e] using hij)
      exact Fin.ext this
    · obtain ⟨k, hk, hkq⟩ := List.getElem_of_mem (hsurj q)
      rw [List.getElem_map] at hkq
      exact ⟨⟨k, by simpa [hlen] using hk⟩, hkq⟩
  let E : Fin R.length ≃ nblkJ J ⧸ cnJ J := Equiv.ofBijective e he
  let φ : nblkJ J →* Equiv.Perm (Fin R.length) :=
    (Equiv.permCongrHom E.symm).toMonoidHom.comp (MulAction.toPermHom (nblkJ J) (nblkJ J ⧸ cnJ J))
  refine ⟨φ, fun j hj g hg => ?_, ?_⟩
  · -- the listed permutations
    have hgl : IsLift J.base.base.p J.base.base.d ls[j]
        (g : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)) := hg.symm
    have hrow : PermRep R.length ((List.range R.length).map fun i =>
        cosetIdx memb J R (mulJ J ls[j] (R.getD i []))) (φ g) := by
      refine ⟨by simp, fun i => ?_⟩
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
        List.getD_eq_getElem _ _ i.2]
      have hX : IsLift J.base.base.p J.base.base.d (mulJ J ls[j] R[(i : ℕ)])
          ((g * rs[(i : ℕ)]'(by rw [hlen]; exact i.2) : nblkJ J) :
            GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)) :=
        isLift_mul hgl (hlift i i.2)
      have hfind : ((List.range R.length).find? fun j' => memJ memb J
          (mulJ J (invJ J (R.getD j' [])) (mulJ J ls[j] R[(i : ℕ)]))) =
            some (E.symm (g • E i) : ℕ) := by
        refine find?_eq_some_of_unique (List.mem_range.2 (E.symm (g • E i)).2) fun j' hj' => ?_
        have hj'l := List.mem_range.1 hj'
        rw [List.getD_eq_getElem _ _ hj'l, memJ_iff hmemb hS hbd hfac hX (hlift j' hj'l)]
        constructor
        · intro h
          have : E ⟨j', hj'l⟩ = g • E i := by
            show e ⟨j', hj'l⟩ = g • e i
            simp only [e]
            rw [MulAction.Quotient.smul_mk, smul_eq_mul]
            exact h.symm
          rw [← this, Equiv.symm_apply_apply]
        · intro h
          have : E ⟨j', hj'l⟩ = g • E i := by
            rw [show (⟨j', hj'l⟩ : Fin R.length) = E.symm (g • E i) from Fin.ext h,
              Equiv.apply_symm_apply]
          have h' : e ⟨j', hj'l⟩ = g • e i := this
          simp only [e] at h'
          rw [MulAction.Quotient.smul_mk, smul_eq_mul] at h'
          exact h'.symm
      unfold cosetIdx
      rw [hfind]
      rfl
    have hreg : (regAlg memb c₀ (J, ls)).2 = ls.map fun M => (List.range R.length).map fun i =>
        cosetIdx memb J R (mulJ J M (R.getD i [])) := rfl
    change φ g = (((regAlg memb c₀ (J, ls)).2).map (decPerm R.length)).getD j 1
    rw [hreg, List.map_map, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
    exact (decPerm_eq' hrow).symm
  · -- the kernel
    ext g
    change (Equiv.permCongrHom E.symm) (MulAction.toPermHom (nblkJ J) (nblkJ J ⧸ cnJ J) g) = 1 ↔
      g ∈ cnJ J
    rw [MulEquiv.map_eq_one_iff, ← MonoidHom.mem_ker, ← Subgroup.normalCore_eq_ker,
      Subgroup.normalCore_eq_self]

end Regular

end GroupIso.MatrixGroup.W3AltDom
