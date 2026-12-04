import GroupIso.MatrixGroup.LC.LocalBlkAlg
import GroupIso.Cited.Algorithmic.Sims71

/-!
# `thm:large-component`, item 1: the block group and lifts, correctness

Correctness of the algorithms of `MatrixGroup/LC/LocalBlkAlg.lean` (`matrix:step-2-large-local-components-diagonal-links`, `app:matrix-operations`, `thm:group-1`):

* permutation groups: `genGroup_eq_map` (listed permutations of `φ xs` generate `φ ⟨xs⟩`),
  `eval_stab_iff` (a pointwise stabiliser, pulled back along a faithful action and evaluated on
  the original generators), `eval_memb` (a straight-line program of constructive membership,
  evaluated on the original generators);
* linear algebra: `basL_basOK` (`basL` is a basis of `U_s` modulo `L_s`), `basOK_card` (its
  length is `d_s`), `blkMatL_rel` and `blkMatL_isLift` (`blkMatL` is the matrix of the block
  homomorphism), `blkMatL_matOK`;
* `stabLifts_spec`: the lifts generate `Stab_H(U_s)`;
* `blockAlg_spec`: the output of `blockAlg` meets `LC.BlockSpec`;
* `liftAlg_spec`: the output of `liftAlg` meets the specification of `LC.lift_gens`.
-/

namespace GroupIso.MatrixGroup.W3Local

open Matrix GroupIso.GroupIsoSec.ModAlg
open LCLinks (IsLift vecPermL vecHom vecHom_injective vecPermL_rep matOpsF normF
  matOpsF_evalL_spec isLift_normF liftsOK_normF_of_isLift matGroup_eq_closure exists_forall₂_lifts
  forall₂_mem_left forall₂_mem_right isLift_iff psiM)
open LC (BlockOut BlockSpec)

/-! ### Permutation groups -/

section Perm

variable {K : Type*} [Group K] {m : ℕ} (φ : K →* Equiv.Perm (Fin m))

theorem map_decPerm_of_forall₂ {ls : List (List ℕ)} {hs : List (Equiv.Perm (Fin m))}
    (h : List.Forall₂ (PermRep m) ls hs) : ls.map (decPerm m) = hs := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, decPerm_eq hab, ih]

/-- Listed permutations of the elements `φ xs` generate `φ ⟨xs⟩`. -/
theorem genGroup_eq_map {gens : List (List ℕ)} {xs : List K}
    (h : List.Forall₂ (PermRep m) gens (xs.map φ)) :
    genGroup m gens = (Subgroup.closure {x | x ∈ xs}).map φ := by
  rw [genGroup, MonoidHom.map_closure]
  congr 1
  ext σ
  constructor
  · rintro ⟨l, hl, hσ⟩
    obtain ⟨τ, hτ, hlτ⟩ := forall₂_mem_left h hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hτ
    exact ⟨x, hx, (hσ.unique hlτ).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨l, hl, hlx⟩ := forall₂_mem_right h (List.mem_map_of_mem hx)
    exact ⟨l, hl, hlx⟩

/-- **The pointwise stabiliser, pulled back** along a faithful action `φ`: the program of a
pointwise stabiliser of `⟨φ xs⟩`, evaluated on `xs`, generates the elements of `⟨xs⟩` whose
image fixes the listed points. -/
theorem eval_stab_iff (hφ : Function.Injective φ) {gens : List (List ℕ)} {xs : List K}
    (h : List.Forall₂ (PermRep m) gens (xs.map φ)) {A : List ℕ} {out : ElemsOut}
    (hout : GensOutSpec m gens out (PermGrp.pointwiseStab ⟨m, gens⟩ A)) (k : K) :
    k ∈ Subgroup.closure {x | x ∈ out.2.eval xs} ↔
      k ∈ Subgroup.closure {x | x ∈ xs} ∧ ∀ a : Fin m, (a : ℕ) ∈ A → φ k a = a := by
  obtain ⟨-, hcl⟩ := hout
  rw [map_decPerm_of_forall₂ h, SLP.eval_map] at hcl
  have hmap : Subgroup.closure {g | g ∈ (out.2.eval xs).map φ} =
      (Subgroup.closure {x | x ∈ out.2.eval xs}).map φ := by
    rw [MonoidHom.map_closure]
    congr 1
    ext σ
    simp
  have h1 : φ k ∈ Subgroup.closure {g | g ∈ (out.2.eval xs).map φ} ↔
      k ∈ Subgroup.closure {x | x ∈ out.2.eval xs} := by
    rw [hmap]
    exact ⟨fun ⟨y, hy, hyx⟩ => hφ hyx ▸ hy, fun hk => ⟨k, hk, rfl⟩⟩
  rw [← h1, ← SetLike.mem_coe, hcl]
  show (φ k ∈ genGroup m gens ∧ _) ↔ _
  rw [genGroup_eq_map φ h]
  exact and_congr ⟨fun ⟨y, hy, hyx⟩ => hφ hyx ▸ hy, fun hk => ⟨k, hk, rfl⟩⟩ Iff.rfl

/-- **Constructive membership, evaluated**: for `τ ∈ φ ⟨xs⟩` listed by `σ`, the membership answer
is a program whose evaluation on `xs` is a single element `z` with `φ z = τ`. -/
theorem eval_memb {gens : List (List ℕ)} {xs : List K}
    (h : List.Forall₂ (PermRep m) gens (xs.map φ)) {σ : List ℕ} {τ : Equiv.Perm (Fin m)}
    (hσ : PermRep m σ τ) (hτ : τ ∈ (Subgroup.closure {x | x ∈ xs}).map φ) {out : Option SLP}
    (hout : PermGrp.MembSpec ⟨m, gens⟩ σ out) :
    ∃ P z, out = some P ∧ P.eval xs = [z] ∧ φ z = τ := by
  cases out with
  | none =>
    exfalso
    apply hout
    rw [decPerm_eq hσ]
    show τ ∈ genGroup m gens
    rw [genGroup_eq_map φ h]
    exact hτ
  | some P =>
    obtain ⟨-, hs, hhs, heval⟩ := hout
    rw [map_decPerm_of_forall₂ h, SLP.eval_map] at heval
    obtain ⟨τ', hτ', rfl⟩ : ∃ τ', PermRep m σ τ' ∧ hs = [τ'] := by
      cases hhs with
      | cons hab hrest =>
        cases hrest
        exact ⟨_, hab, rfl⟩
    rw [← hσ.unique hτ'] at heval
    obtain ⟨z, hz, hzτ⟩ := List.map_eq_singleton_iff.1 heval
    exact ⟨P, z, rfl, hz, hzτ⟩

end Perm

/-! ### Lists of listed elements -/

section Lists

theorem forall₂_pmap {α β : Type*} {R : α → β → Prop} {P : β → Prop} {l₁ : List α}
    {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hP : ∀ b ∈ l₂, P b) :
    List.Forall₂ (fun a (b : Subtype P) => R a b) l₁ (l₂.pmap Subtype.mk hP) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih => exact List.Forall₂.cons hab (ih _)

theorem map_val_pmap {β : Type*} {P : β → Prop} (l : List β) (hP : ∀ b ∈ l, P b) :
    (l.pmap Subtype.mk hP).map Subtype.val = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [List.pmap, List.map_cons]
    exact congrArg _ (ih _)

variable {p : ℕ} [Fact p.Prime]

theorem exists_isLift_of_isUnit {n : ℕ} {Z : FMat} (h : IsUnit (decMat (decFp p) n n Z)) :
    ∃ z : GLin (ZMod p) (Vec p n), IsLift p n Z z := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) (ZMod p) ≃ₐ[ZMod p]
    Module.End (ZMod p) (Vec p n)).toMonoidHom u, ?_⟩
  show matLin p n Z = Matrix.toLinAlgEquiv' (u : Matrix (Fin n) (Fin n) (ZMod p))
  rw [hu, matLin]
  rfl

theorem exists_forall₂_isLift {n : ℕ} {l : List FMat}
    (h : ∀ Z ∈ l, ∃ z : GLin (ZMod p) (Vec p n), IsLift p n Z z) :
    ∃ zs : List (GLin (ZMod p) (Vec p n)), List.Forall₂ (IsLift p n) l zs := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons Z l ih =>
    obtain ⟨zs, hzs⟩ := ih fun Z' hZ' => h Z' (List.mem_cons_of_mem _ hZ')
    obtain ⟨z, hz⟩ := h Z List.mem_cons_self
    exact ⟨z :: zs, List.Forall₂.cons hz hzs⟩

/-- A lift of an element is an invertible matrix. -/
theorem isUnit_det_of_isLift {n : ℕ} {M : FMat} {g : GLin (ZMod p) (Vec p n)}
    (h : IsLift p n M g) : IsUnit (decMat (decFp p) n n M).det := by
  rw [isLift_iff.1 h]
  exact ((Group.isUnit g).map (psiM (p := p) (d := n))).map Matrix.detMonoidHom

end Lists

/-! ### Well-formed spanning vectors -/

section WF

variable {p d : ℕ} {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

theorem mem_of_mem_getD {β : Type*} {l : List (List β)} {i : ℕ} {v : β}
    (h : v ∈ l.getD i []) : ∃ x ∈ l, v ∈ x := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem _ _ hi] at h
    exact ⟨_, List.getElem_mem hi, h⟩
  · rw [List.getD_eq_default _ _ (by omega)] at h
    simp at h

/-- The spanning vectors of the blocks are well formed. -/
theorem uSpanL_wf (hS : FlagOut.Spec p d o H) (s : ℕ) :
    ∀ v ∈ uSpanL o s, WellFormedVec p 1 d v := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · unfold lSpanL at hv
    split_ifs at hv with h
    · simp at hv
    · obtain ⟨l, hl, hvl⟩ := mem_of_mem_getD hv
      exact hS.wf.1 l hl v hvl
  · obtain ⟨l', hl', hvl'⟩ := mem_of_mem_getD hv
    obtain ⟨l, hl, hl'l⟩ := mem_of_mem_getD hl'
    exact hS.wf.2 l hl l' hl'l v hvl'

end WF

/-! ### Linear algebra on a block -/

section Lin

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

local notation "V[" n "] " v => decVec (decFp p) n v

theorem span_basV (bas : List FVec) :
    Submodule.span (ZMod p) (Set.range (basV p d bas)) = vecSpan p d bas :=
  (spanVecs_eq_span_range d bas).symm

/-- **A basis modulo `L` has `dim U - dim L` vectors.** -/
theorem basOK_card {L U : Submodule (ZMod p) (Vec p d)} {n : ℕ} {bas : Fin n → Vec p d}
    (hb : LC.BasOK L U bas) : n = Module.finrank (ZMod p) U - Module.finrank (ZMod p) L := by
  set L' : Submodule (ZMod p) U := L.comap U.subtype with hL'
  let f : Vec p n →ₗ[ZMod p] U ⧸ L' := L'.mkQ.comp ((LC.liftL bas).codRestrict U hb.liftL_mem)
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective L' q
    obtain ⟨y, hy⟩ := hb.exists_coord hu
    refine ⟨y, ?_⟩
    simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    show ((⟨LC.liftL bas y, hb.liftL_mem y⟩ - ⟨u, hu⟩ : U) : Vec p d) ∈ L
    simp only [Submodule.coe_sub]
    have := L.neg_mem hy
    rwa [neg_sub] at this
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    apply hb.indep
    rw [LinearMap.mem_ker] at hy
    simp only [f, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hy
    exact hy
  have h1 := (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq
  rw [Module.finrank_fin_fun] at h1
  have h2 := Submodule.finrank_quotient_add_finrank L'
  have h3 : Module.finrank (ZMod p) L' = Module.finrank (ZMod p) L := by
    have : L'.map U.subtype = L := by
      rw [hL', Submodule.map_comap_subtype]; exact inf_eq_right.2 hb.le
    rw [← this, LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ U.injective_subtype L')]
  omega

/-- A basis modulo `L` has at most `d` vectors. -/
theorem basOK_le {L U : Submodule (ZMod p) (Vec p d)} {n : ℕ} {bas : Fin n → Vec p d}
    (hb : LC.BasOK L U bas) : n ≤ d := by
  have hinj : Function.Injective (LC.liftL bas) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    exact hb.indep y (by rw [LinearMap.mem_ker.1 hy]; exact Submodule.zero_mem _)
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

variable {H : Subgroup (GLin (ZMod p) (Vec p d))} {o : FlagOut}

/-- **`basL` is a basis of `U_s` modulo `L_s`.** -/
theorem basL_basOK (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o) :
    LC.BasOK (FlagOut.L p d o s) (FlagOut.U p d o s) (basV p d (basL p d o s)) := by
  obtain ⟨hsub, hind, hspan⟩ := Alg.selB_spec (p := p) (d := d) (lSpanL o s) (uSpanL o s)
  have hL := vecSpan_lSpanL p d o s
  have hU := vecSpan_uSpanL p d o s
  have hLU : FlagOut.L p d o s ≤ FlagOut.U p d o s := (flag_U_le H o hS s hs).1.le
  refine ⟨hLU, le_antisymm (sup_le hLU ?_) ?_, fun y hy => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, ← hU]
    exact Alg.mem_vecSpan_of_mem (hsub.subset (List.getElem_mem _))
  · rw [← hU, span_basV, ← hL]
    exact Alg.vecSpan_le_iff.2 fun x hx => hspan x hx
  · have hsum : ∑ k, y k • (vecSpan p d (lSpanL o s)).mkQ
        (V[d] (Alg.selB p d (lSpanL o s) (uSpanL o s))[k]) = 0 := by
      simp only [← map_smul, ← map_sum]
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hL]
      rw [LC.liftL_apply] at hy
      exact hy
    funext k
    exact Fintype.linearIndependent_iff.1 hind y hsum k

theorem basL_wf (hS : FlagOut.Spec p d o H) (s : ℕ) :
    ∀ v ∈ basL p d o s, WellFormedVec p 1 d v := fun v hv =>
  uSpanL_wf hS s v ((Alg.selB_spec (p := p) (d := d) (lSpanL o s) (uSpanL o s)).1.subset hv)

theorem decMat_blkMatL (bas Lsp : List FVec) (M : FMat) (l k : Fin bas.length) :
    decMat (decFp p) bas.length bas.length (blkMatL p d bas Lsp M) l k =
      (velt (Alg.coefs p d Lsp bas (mulVecF p d M (bas.getD k []))) l : ZMod p) := by
  simp only [decMat, blkMatL]
  rw [FqLA.getD_map_range _ _ _ l.2, FqLA.getD_map_range _ _ _ k.2]
  rfl

/-- **The block matrix**: `M (lift y) - lift (blkMatL M y) ∈ L` for a matrix `M` preserving
`U`. -/
theorem blkMatL_rel {L U : Submodule (ZMod p) (Vec p d)} {bas Lsp : List FVec}
    (hb : LC.BasOK L U (basV p d bas)) (hL : vecSpan p d Lsp = L) {M : FMat}
    (hMU : ∀ u ∈ U, matLin p d M u ∈ U) (y : Vec p bas.length) :
    matLin p d M (LC.liftL (basV p d bas) y) -
      LC.liftL (basV p d bas) (matLin p bas.length (blkMatL p d bas Lsp M) y) ∈ L := by
  have hcol : ∀ k : Fin bas.length, matLin p d M (basV p d bas k) -
      ∑ l : Fin bas.length, decMat (decFp p) bas.length bas.length (blkMatL p d bas Lsp M) l k •
        basV p d bas l ∈ L := by
    intro k
    have hx : (V[d] (mulVecF p d M (bas.getD k []))) ∈ vecSpan p d Lsp ⊔ vecSpan p d bas := by
      rw [mulVecF_dec, List.getD_eq_getElem _ _ k.2, hL, ← span_basV, hb.span]
      exact hMU _ (hb.mem k)
    have := Alg.coefs_spec Lsp bas _ hx
    rw [hL, mulVecF_dec, List.getD_eq_getElem _ _ k.2] at this
    simp_rw [decMat_blkMatL]
    rw [List.getD_eq_getElem _ _ k.2]
    exact this
  have h1 : matLin p d M (LC.liftL (basV p d bas) y) =
      ∑ k, y k • matLin p d M (basV p d bas k) := by
    rw [LC.liftL_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul]
  have h2 : LC.liftL (basV p d bas) (matLin p bas.length (blkMatL p d bas Lsp M) y) =
      ∑ k, y k • ∑ l, decMat (decFp p) bas.length bas.length (blkMatL p d bas Lsp M) l k •
        basV p d bas l := by
    rw [LC.liftL_apply, matLin, Matrix.toLin'_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (hcol k)

/-- **`blkMatL` is well formed.** -/
theorem blkMatL_wf (bas Lsp : List FVec) (M : FMat) :
    WellFormedMat p 1 bas.length bas.length (blkMatL p d bas Lsp M) := by
  refine ⟨by simp [blkMatL], fun r hr => ?_⟩
  simp only [blkMatL, List.mem_map, List.mem_range] at hr
  obtain ⟨l, -, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨k, -, rfl⟩ := he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha]
  exact Alg.velt_coefs_lt _ _ _ _

/-- **`blkMatL` lists the block homomorphism.** -/
theorem blkMatL_isLift (hS : FlagOut.Spec p d o H) {s : ℕ} (hs : s < FlagOut.t o) {M : FMat}
    {g : GLin (ZMod p) (Vec p d)} (hg : g ∈ stabSub H (FlagOut.U p d o s)) (hM : IsLift p d M g) :
    IsLift p (basL p d o s).length (blkMatL p d (basL p d o s) (lSpanL o s) M)
      (LC.stabHom (basL_basOK hS hs) (fun h hh => flag_L_map H o hS s hs h hh) ⟨g, hg⟩) := by
  refine (LC.stabHom_eq_of _ _ fun y => ?_).symm
  have := blkMatL_rel (basL_basOK hS hs) (vecSpan_lSpanL p d o s) (M := M)
    (fun u hu => by rw [hM]; exact LC.stab_mapsU hg u hu) y
  rwa [hM] at this

end Lin

end GroupIso.MatrixGroup.W3Local
