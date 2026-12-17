import GroupIso.MatrixGroup.AltDom.Sections
import GroupIso.MatrixGroup.LC.FacMblkMain

/-!
# `thm:alternating-dominant-actions`: the permutation actions on blocks and factors

`thm:alternating-dominant-actions` (item 1: "the permutation actions of `G` on the blocks `W_i` and factors
`Q_I`"), proof `thm:alternating-dominant-actions` ("Conjugating the computed block subspaces and the factors
`Q_I` gives the two permutation actions"). All proved, with no cited axiom.

* The block permutation of a generator is `LCLinks.blkPerm` (subspace comparisons over `F_p`,
  from the proof of `app:matrix-links`).
* `facPerm`: the factor permutation of a generator. The factor `Q_I` goes to the factor whose
  support contains the image of the first block of `I`; conjugation permutes the factors
  (`LCSel.factor_conj_mem`), supports are carried along (`conj_factor`), and supports are
  disjoint (`eq_of_mem_supp`).
* `permsAlg`: both lists for all generators; `permsAlg_polyTime`, `permsAlg_spec` (the field
  `item1_perms` of `AltDomSpec`).
-/

namespace GroupIso.MatrixGroup.W3AltDom

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.MatrixGroup GroupIso.MatrixGroup.LCLinks

/-! ### The algorithm -/

/-- The default factor. -/
abbrev facDflt : FactorOut := ([], [], [])

/-- The block `s₁` lies in the support of the factor `f`. -/
def inSupp (s₁ : ℕ) (f : FactorOut) : Bool := f.1.any fun x => x == s₁

/-- The image of the factor `i` under the block permutation `bp`: the first factor whose support
contains the image of the first block of the support of `i`. -/
def facImg (fac : List FactorOut) (bp : List ℕ) (i : ℕ) : ℕ :=
  ((List.range fac.length).find? fun k =>
    inSupp (bp.getD ((fac.getD i facDflt).1.getD 0 0) 0) (fac.getD k facDflt)).getD 0

/-- The factor permutation of a block permutation. -/
def facPerm (fac : List FactorOut) (bp : List ℕ) : List ℕ :=
  (List.range fac.length).map (facImg fac bp)

/-- **The permutation actions of item 1**: for every generator of `H`, the permutation of the
blocks and the permutation of the factors. -/
def permsAlg (J : AltDomInst) : List (List ℕ) × List (List ℕ) :=
  (J.base.base.gens.map fun M => blkPerm J.base.base.p J.base.base.d J.base.flag M,
    J.base.base.gens.map fun M =>
      facPerm J.comp.2.1 (blkPerm J.base.base.p J.base.base.d J.base.flag M))

/-! ### Polynomial time -/

theorem tuple_polyTime : ComputableInPolyTime AltDomInst.equivTuple AltDomInst.enc
    (encPair LargeCompInst.enc encLargeCompOut) :=
  of_eq fun _ => rfl

theorem base_polyTime : ComputableInPolyTime (fun J : AltDomInst => J.base) AltDomInst.enc
    LargeCompInst.enc :=
  (fst _ _).comp tuple_polyTime

theorem comp_polyTime : ComputableInPolyTime (fun J : AltDomInst => J.comp) AltDomInst.enc
    encLargeCompOut :=
  (snd _ _).comp tuple_polyTime

theorem fac_polyTime : ComputableInPolyTime (fun J : AltDomInst => J.comp.2.1) AltDomInst.enc
    (encList LC.encFactorOut) :=
  (fst _ _).comp ((snd _ _).comp comp_polyTime)

theorem gens_polyTime : ComputableInPolyTime (fun J : AltDomInst => J.base.base.gens)
    AltDomInst.enc (encList QTMTInst.encFMat) :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((of_eq fun _ => rfl : ComputableInPolyTime
    MatGrpInst.equivTuple MatGrpInst.enc MatGrpInst.encTuple).comp
      (LC.base_polyTime.comp base_polyTime))))

theorem inSupp_polyTime : ComputableInPolyTime (fun q : ℕ × FactorOut => inSupp q.1 q.2)
    (encPair encUnary LC.encFactorOut) encBool :=
  anyWith (encP := encUnary) (encA := encUnary)
    (test := fun r : ℕ × ℕ => r.2 == r.1) (par := fun q : ℕ × FactorOut => q.1)
    (list := fun q => q.2.1) (by polytime) (by polytime) (by polytime)

theorem facImg_polyTime : ComputableInPolyTime
    (fun q : (List FactorOut × List ℕ) × ℕ => facImg q.1.1 q.1.2 q.2)
    (encPair (encPair (encList LC.encFactorOut) (encList encUnary)) encUnary) encUnary := by
  have hs1 : ComputableInPolyTime (fun q : (List FactorOut × List ℕ) × ℕ =>
      q.1.2.getD ((q.1.1.getD q.2 facDflt).1.getD 0 0) 0)
      (encPair (encPair (encList LC.encFactorOut) (encList encUnary)) encUnary) encUnary :=
    listGetDWithInput ((snd _ _).comp (fst _ _))
      (listGetDWithInput ((fst _ _).comp (listGetDWithInput ((fst _ _).comp (fst _ _))
        (snd _ _) facDflt)) (const 0) 0) 0
  have htest : ComputableInPolyTime (fun r : ((List FactorOut × List ℕ) × ℕ) × ℕ =>
      inSupp (r.1.1.2.getD ((r.1.1.1.getD r.1.2 facDflt).1.getD 0 0) 0)
        (r.1.1.1.getD r.2 facDflt))
      (encPair (encPair (encPair (encList LC.encFactorOut) (encList encUnary)) encUnary)
        encUnary) encBool :=
    inSupp_polyTime.comp (g := fun r : ((List FactorOut × List ℕ) × ℕ) × ℕ =>
      (r.1.1.2.getD ((r.1.1.1.getD r.1.2 facDflt).1.getD 0 0) 0, r.1.1.1.getD r.2 facDflt))
      ((hs1.comp (fst _ _)).prod (listGetDWithInput ((fst _ _).comp ((fst _ _).comp (fst _ _)))
        (snd _ _) facDflt))
  unfold facImg
  exact optionGetDWithInput (findWith (test := fun r : ((List FactorOut × List ℕ) × ℕ) × ℕ =>
      inSupp (r.1.1.2.getD ((r.1.1.1.getD r.1.2 facDflt).1.getD 0 0) 0)
        (r.1.1.1.getD r.2 facDflt)) htest id'
      (range.comp ((length_list _).comp ((fst _ _).comp (fst _ _))))) (const 0)

theorem facPerm_polyTime : ComputableInPolyTime (fun q : List FactorOut × List ℕ =>
    facPerm q.1 q.2) (encPair (encList LC.encFactorOut) (encList encUnary)) (encList encUnary) :=
  mapWithInput (f := fun (q : List FactorOut × List ℕ) i => facImg q.1 q.2 i)
    (range.comp ((length_list _).comp (fst _ _))) facImg_polyTime

/-- **`permsAlg` runs in polynomial time.** -/
theorem permsAlg_polyTime : ComputableInPolyTime permsAlg AltDomInst.enc
    (encPair (encList (encList encUnary)) (encList (encList encUnary))) := by
  have hp := LC.p_polyTime.comp base_polyTime
  have hd := LC.d_polyTime.comp base_polyTime
  have ho := LC.flag_polyTime.comp base_polyTime
  dsimp only [Function.comp_def] at hp hd ho
  have hbp : ComputableInPolyTime (fun q : AltDomInst × FMat =>
      blkPerm q.1.base.base.p q.1.base.base.d q.1.base.flag q.2)
      (encPair AltDomInst.enc QTMTInst.encFMat) (encList encUnary) :=
    blkPerm_polyTime' (hp.comp (fst _ _)) (hd.comp (fst _ _)) (ho.comp (fst _ _)) (snd _ _)
  have h1 := mapWithInput (f := fun (J : AltDomInst) M =>
    blkPerm J.base.base.p J.base.base.d J.base.flag M) gens_polyTime hbp
  have h2 := mapWithInput (f := fun (J : AltDomInst) M =>
    facPerm J.comp.2.1 (blkPerm J.base.base.p J.base.base.d J.base.flag M)) gens_polyTime
    (facPerm_polyTime.comp (g := fun q : AltDomInst × FMat =>
      (q.1.comp.2.1, blkPerm q.1.base.base.p q.1.base.base.d q.1.base.flag q.2))
      ((fac_polyTime.comp (fst _ _)).prod hbp))
  exact h1.prod h2

/-! ### Correctness -/

/-- The decoded permutation of a listed permutation. -/
theorem decPerm_eq' {m : ℕ} {l : List ℕ} {σ : Equiv.Perm (Fin m)} (h : PermRep m l σ) :
    decPerm m l = σ := by
  unfold decPerm
  split
  · next h' => exact h'.choose_spec.unique h
  · next h' => exact absurd ⟨σ, h⟩ h'

theorem inSupp_iff (s₁ : ℕ) (f : FactorOut) : inSupp s₁ f = true ↔ s₁ ∈ f.1 := by
  unfold inSupp
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, hxe⟩
    rw [beq_iff_eq] at hxe
    exact hxe ▸ hx
  · intro h
    exact ⟨s₁, h, beq_self_eq_true _⟩

/-- Supports of distinct factors are disjoint. -/
theorem eq_of_mem_supp {p d : ℕ} {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut} {c₀ : ℕ}
    {loc : List LocalOut} {fac : List FactorOut}
    (hfac : FactorSpec H o c₀ loc fac) {i j : ℕ} (hi : i < fac.length) (hj : j < fac.length)
    {s : ℕ} (hsi : s ∈ fac[i].1) (hsj : s ∈ fac[j].1) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact List.pairwise_iff_getElem.1 hfac.disjoint i j hi hj hlt _ hsi hsj
  · exact List.pairwise_iff_getElem.1 hfac.disjoint j i hj hi hlt _ hsj hsi

section Blocks

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

theorem map_map_inv (h : GLin (ZMod p) (Vec p d)) (U : Submodule (ZMod p) (Vec p d)) :
    (U.map (h : Vec p d →ₗ[ZMod p] Vec p d)).map
      ((h⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = U := by
  rw [← map_mul_eq, inv_mul_cancel, map_one_eq]

/-- An element of `H` mapping the block `s` onto the block `s'` preserves their common lower
flag term: `L_s = L_{s'}`. -/
theorem L_eq_of_map (hS : FlagOut.Spec p d o H) {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H)
    {s s' : ℕ} (hs : s < FlagOut.t o) (hs' : s' < FlagOut.t o)
    (hU : (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s') :
    FlagOut.L p d o s = FlagOut.L p d o s' := by
  obtain ⟨s'', hs'', hU'', hL''⟩ := exists_conj_block H o hS hh hs'
  have : FlagOut.U p d o s'' = FlagOut.U p d o s := by
    rw [← map_map_inv h (FlagOut.U p d o s''), hU'', ← hU, map_map_inv]
  rw [← U_injective hS hs'' hs this, hL'']

/-- **Conjugation carries supports** (`thm:alternating-dominant-actions`): the conjugate of `Q_i` by `h ∈ H` is a
factor `Q_k`, and `h` maps the blocks of the support of `Q_i` into the support of `Q_k`. -/
theorem conj_factor (hS : FlagOut.Spec p d o H) {c₀ : ℕ} {loc : List LocalOut}
    {fac : List FactorOut} (hfac : FactorSpec H o c₀ loc fac) {h : GLin (ZMod p) (Vec p d)}
    (hh : h ∈ H) {i : ℕ} (hi : i < fac.length) :
    ∃ k, ∃ hk : k < fac.length,
      (factorQ H fac[i]).map (MulAut.conj h).toMonoidHom = factorQ H fac[k] ∧
      ∀ s ∈ fac[i].1, ∀ s' < FlagOut.t o,
        (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s' →
        s' ∈ fac[k].1 := by
  obtain ⟨f', hf', hmap⟩ := LCSel.factor_conj_mem hfac hh (List.getElem_mem hi)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hf'
  refine ⟨k, hk, hmap, fun s hs s' hs' hU => ?_⟩
  obtain ⟨hst, -⟩ := (hfac.support _ (List.getElem_mem hi)).2.2 s hs
  have hnot := (hfac.supp _ (List.getElem_mem hi) s hst).1 hs
  refine (hfac.supp _ (List.getElem_mem hk) s' hs').2 fun hle => hnot fun x hx => ?_
  have hL := L_eq_of_map hS hh hst hs' hU
  have hy : h * x * h⁻¹ ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s') := by
    rw [hL]
    apply hle
    rw [← hmap]
    exact ⟨x, hx, rfl⟩
  have hU' : (FlagOut.U p d o s').map
      ((h⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s := by
    rw [← hU, map_map_inv]
  have hLm : (FlagOut.L p d o s).map
      ((h⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.L p d o s :=
    flag_L_map H o hS s hst _ (H.inv_mem hh)
  have := LCLinks.conj_mem_blockKer (H.inv_mem hh) hU' hLm hy
  simpa [mul_assoc] using this

/-- The block permutation of a lift lists the action on the blocks. -/
theorem blkPerm_spec (hS : FlagOut.Spec p d o H) {M : FMat} {h : GLin (ZMod p) (Vec p d)}
    (hh : h ∈ H) (hM : (h : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M) :
    PermRep (FlagOut.t o) (blkPerm p d o M) (decPerm (FlagOut.t o) (blkPerm p d o M)) ∧
      ∀ s : Fin (FlagOut.t o), (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
        FlagOut.U p d o (decPerm (FlagOut.t o) (blkPerm p d o M) s) := by
  have hrep := blkPerm_rep hS (M := M) ⟨h, hh⟩ hM.symm
  rw [decPerm_eq' hrep]
  exact ⟨hrep, fun s => blkFun_spec hS ⟨h, hh⟩ s⟩

/-- **The factor permutation of a lift** lists the action on the factors. -/
theorem facPerm_spec (hS : FlagOut.Spec p d o H) {c₀ : ℕ} {loc : List LocalOut}
    {fac : List FactorOut} (hfac : FactorSpec H o c₀ loc fac) {M : FMat}
    {h : GLin (ZMod p) (Vec p d)} (hh : h ∈ H)
    (hM : (h : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M) :
    PermRep fac.length (facPerm fac (blkPerm p d o M))
        (decPerm fac.length (facPerm fac (blkPerm p d o M))) ∧
      ∀ i : Fin fac.length, (factorQ H fac[i]).map (MulAut.conj h).toMonoidHom =
        factorQ H (fac[decPerm fac.length (facPerm fac (blkPerm p d o M)) i]) := by
  set bp := blkPerm p d o M with hbp
  have hrep := blkPerm_rep hS (M := M) ⟨h, hh⟩ hM.symm
  -- the image of each factor
  have himg : ∀ i (hi : i < fac.length), ∃ hk : facImg fac bp i < fac.length,
      (factorQ H fac[i]).map (MulAut.conj h).toMonoidHom = factorQ H fac[facImg fac bp i] := by
    intro i hi
    obtain ⟨k, hk, hmap, hsupp⟩ := conj_factor hS hfac hh hi
    have hne := (hfac.support _ (List.getElem_mem hi)).1
    set s₀ := (fac[i].1).getD 0 0 with hs₀
    have hs₀m : s₀ ∈ fac[i].1 := by
      rw [hs₀, List.getD_eq_getElem _ _ (List.length_pos_of_ne_nil hne)]
      exact List.getElem_mem _
    have hs₀t := ((hfac.support _ (List.getElem_mem hi)).2.2 s₀ hs₀m).1
    set s₁ := bp.getD s₀ 0 with hs₁
    have hs₁e : s₁ = (blkPermHom hS ⟨h, hh⟩ ⟨s₀, hs₀t⟩ : ℕ) := hrep.2 ⟨s₀, hs₀t⟩
    have hs₁t : s₁ < FlagOut.t o := by rw [hs₁e]; exact Fin.isLt _
    have hU : (FlagOut.U p d o s₀).map (h : Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o s₁ := by
      rw [hs₁e, blkPermHom_apply]
      exact blkFun_spec hS ⟨h, hh⟩ ⟨s₀, hs₀t⟩
    have hs₁k := hsupp s₀ hs₀m s₁ hs₁t hU
    have hfind : ((List.range fac.length).find? fun k' =>
        inSupp (bp.getD ((fac.getD i facDflt).1.getD 0 0) 0) (fac.getD k' facDflt)) = some k := by
      refine find?_eq_some_of_unique (List.mem_range.2 hk) fun k' hk' => ?_
      have hk'l := List.mem_range.1 hk'
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hk'l, inSupp_iff]
      constructor
      · intro hm
        exact eq_of_mem_supp hfac hk'l hk hm hs₁k
      · rintro rfl; exact hs₁k
    have hfi : facImg fac bp i = k := by
      unfold facImg; rw [hfind]; rfl
    subst hfi
    exact ⟨hk, hmap⟩
  -- the permutation
  let σf : Fin fac.length → Fin fac.length := fun i => ⟨facImg fac bp i, (himg i i.2).1⟩
  have hσinj : Function.Injective σf := by
    intro i j hij
    have hval : facImg fac bp i = facImg fac bp j := congrArg Fin.val hij
    obtain ⟨hki, hmi⟩ := himg i i.2
    obtain ⟨hkj, hmj⟩ := himg j j.2
    have hQ : factorQ H fac[(i : ℕ)] = factorQ H fac[(j : ℕ)] := by
      apply Subgroup.map_injective (f := (MulAut.conj h).toMonoidHom) (MulAut.conj h).injective
      rw [hmi, hmj]
      simp only [hval]
    have hne := (hfac.support _ (List.getElem_mem i.2)).1
    set s₀ := (fac[(i : ℕ)].1).getD 0 0 with hs₀
    have hs₀m : s₀ ∈ fac[(i : ℕ)].1 := by
      rw [hs₀, List.getD_eq_getElem _ _ (List.length_pos_of_ne_nil hne)]
      exact List.getElem_mem _
    have hs₀t := ((hfac.support _ (List.getElem_mem i.2)).2.2 s₀ hs₀m).1
    have hnot := (hfac.supp _ (List.getElem_mem i.2) s₀ hs₀t).1 hs₀m
    rw [hQ] at hnot
    have hs₀j := (hfac.supp _ (List.getElem_mem j.2) s₀ hs₀t).2 hnot
    exact Fin.ext (eq_of_mem_supp hfac i.2 j.2 hs₀m hs₀j)
  let σ : Equiv.Perm (Fin fac.length) :=
    Equiv.ofBijective σf (Finite.injective_iff_bijective.1 hσinj)
  have hσrep : PermRep fac.length (facPerm fac bp) σ := by
    refine ⟨by simp [facPerm], fun i => ?_⟩
    rw [facPerm, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    rfl
  suffices key : ∀ τ : Equiv.Perm (Fin fac.length), τ = σ →
      PermRep fac.length (facPerm fac bp) τ ∧ ∀ i : Fin fac.length,
        (factorQ H fac[i]).map (MulAut.conj h).toMonoidHom = factorQ H (fac[τ i]) from
    key _ (decPerm_eq' hσrep)
  rintro τ rfl
  exact ⟨hσrep, fun i => (himg i i.2).2⟩

/-- **Correctness of `permsAlg`**: the field `item1_perms` of `AltDomSpec`. -/
theorem permsAlg_spec (hS : FlagOut.Spec p d o H) {c₀ : ℕ} {loc : List LocalOut}
    {fac : List FactorOut} (hfac : FactorSpec H o c₀ loc fac) (gens : List FMat) :
    (gens.map fun M => blkPerm p d o M).length = gens.length ∧
    (gens.map fun M => facPerm fac (blkPerm p d o M)).length = gens.length ∧
    ∀ j (hj : j < gens.length) (h : GLin (ZMod p) (Vec p d)), h ∈ H →
      (h : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d gens[j] →
      (PermRep (FlagOut.t o) ((gens.map fun M => blkPerm p d o M).getD j [])
          (decPerm (FlagOut.t o) ((gens.map fun M => blkPerm p d o M).getD j [])) ∧
        ∀ s : Fin (FlagOut.t o), (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
          FlagOut.U p d o (decPerm (FlagOut.t o)
            ((gens.map fun M => blkPerm p d o M).getD j []) s)) ∧
      (PermRep fac.length ((gens.map fun M => facPerm fac (blkPerm p d o M)).getD j [])
          (decPerm fac.length ((gens.map fun M => facPerm fac (blkPerm p d o M)).getD j [])) ∧
        ∀ i : Fin fac.length, (factorQ H fac[i]).map (MulAut.conj h).toMonoidHom =
          factorQ H (fac[decPerm fac.length
            ((gens.map fun M => facPerm fac (blkPerm p d o M)).getD j []) i])) := by
  refine ⟨by simp, by simp, fun j hj h hh hM => ?_⟩
  suffices key : ∀ l1 l2 : List ℕ, l1 = blkPerm p d o gens[j] →
      l2 = facPerm fac (blkPerm p d o gens[j]) →
      (PermRep (FlagOut.t o) l1 (decPerm (FlagOut.t o) l1) ∧
        ∀ s : Fin (FlagOut.t o), (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
          FlagOut.U p d o (decPerm (FlagOut.t o) l1 s)) ∧
      (PermRep fac.length l2 (decPerm fac.length l2) ∧
        ∀ i : Fin fac.length, (factorQ H fac[i]).map (MulAut.conj h).toMonoidHom =
          factorQ H (fac[decPerm fac.length l2 i])) from
    key _ _ (by rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map])
      (by rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map])
  rintro l1 l2 rfl rfl
  exact ⟨blkPerm_spec hS hh hM, facPerm_spec hS hfac hh hM⟩

end Blocks

end GroupIso.MatrixGroup.W3AltDom
