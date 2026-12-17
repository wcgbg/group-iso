import GroupIso.MatrixGroup.LC.FacAlgo
import GroupIso.MatrixGroup.LC.LinkDec
import GroupIso.MatrixGroup.LC.LinkPolyTime

/-!
# `app:matrix-links`: the centrality test

`app:matrix-links` (equal kernels are tested by mutual generator membership). The sub-step
`fac_central_test` moved here unchanged from `GroupIso.MatrixGroup.LC.FacSteps` and is proved:
the algorithm `cenTest` decides whether an element `g ∈ M_blk`, given by its matrix, is central
modulo the block kernel in the local component preimage `Ŝ_j = ⟨sg⟩·Ker_j`, by testing
`g l u - l g u ∈ L_j` for the listed lifts `l ∈ sg` and the listed spanning vectors `u` of `U_j`
(linear algebra over `F_p`, `FpLA.memSpan`).

* `subVecF`, `uSpan`, `sgOf`, `commTest`, `cenTest`: the algorithm; `cenTest_polyTime`.
* `subVecF_dec`, `vecSpan_uSpan`, `commTest_iff`: decoding.
* `centralMod_closure_sup`: centrality in `⟨S⟩·K` is tested on the generators `S`.
* `comm_mem_blockKer_iff`: `[g, l] ∈ Ker_j` iff `g l` and `l g` agree on `U_j/L_j`.
* `cenTest_spec`: correctness; `fac_central_test` (proved).
-/

namespace GroupIso.MatrixGroup.LCLinks

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg

/-! ### The algorithm -/

/-- `u - v` over `F_p`, entrywise. -/
def subVecF (p n : ℕ) (u v : FVec) : FVec :=
  (List.range n).map fun i => [(velt u i + (p - 1) * velt v i) % max p 1]

/-- Spanning vectors of the upper subspace `U_j` of block `j`. -/
def uSpan (o : FlagOut) (j : ℕ) : List FVec :=
  LCLink.lSpan o j ++ (o.2.getD ((FlagOut.blockIdx o).getD j (0, 0)).1 []).getD
    ((FlagOut.blockIdx o).getD j (0, 0)).2 []

/-- The listed lifts of the local component of block `j` (none for a bounded block). -/
def sgOf (loc : List LocalOut) (j : ℕ) : List FMat := ((loc.getD j none).getD ([], [])).1

/-- The test `g l u - l g u ∈ span Lv` for the matrices `M` of `g` and `Ml` of `l`. -/
def commTest (p d : ℕ) (Lv : List FVec) (M Ml : FMat) (u : FVec) : Bool :=
  FpLA.memSpan p d Lv
    (subVecF p d (mulVecF p d M (mulVecF p d Ml u)) (mulVecF p d Ml (mulVecF p d M u)))

/-- **The centrality test** of `fac_central_test`. -/
def cenTest (x : (LinksInst × FMat) × ℕ) : Bool :=
  (sgOf x.1.1.loc x.2).all fun Ml => (uSpan x.1.1.base.flag x.2).all fun u =>
    commTest x.1.1.base.base.p x.1.1.base.base.d (LCLink.lSpan x.1.1.base.flag x.2) x.1.2 Ml u

/-! ### Polynomial time -/

theorem subVecF_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × FVec × FVec => subVecF x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair QTMTInst.encFVec QTMTInst.encFVec)))
    QTMTInst.encFVec := by
  unfold subVecF
  polytime

theorem uSpan_polyTime : ComputableInPolyTime (fun x : FlagOut × ℕ => uSpan x.1 x.2)
    (encPair encFlagOut encUnary) (encList QTMTInst.encFVec) := by
  have hq : ComputableInPolyTime (fun x : FlagOut × ℕ => (FlagOut.blockIdx x.1).getD x.2 (0, 0))
      (encPair encFlagOut encUnary) (encPair encUnary encUnary) :=
    listGetDWithInput (LCLink.blockIdx_polyTime.comp (fst _ _)) (snd _ _) (0, 0)
  have hrow : ComputableInPolyTime (fun x : FlagOut × ℕ =>
      x.1.2.getD ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).1 [])
      (encPair encFlagOut encUnary) (encList (encList QTMTInst.encFVec)) :=
    listGetDWithInput ((snd _ _).comp (fst _ _)) ((fst _ _).comp hq) []
  have hblk : ComputableInPolyTime (fun x : FlagOut × ℕ =>
      (x.1.2.getD ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).1 []).getD
        ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).2 [])
      (encPair encFlagOut encUnary) (encList QTMTInst.encFVec) :=
    listGetDWithInput hrow ((snd _ _).comp hq) []
  unfold uSpan
  exact (listAppend QTMTInst.encFVec).comp (g := fun x : FlagOut × ℕ =>
    (LCLink.lSpan x.1 x.2, (x.1.2.getD ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).1 []).getD
      ((FlagOut.blockIdx x.1).getD x.2 (0, 0)).2 [])) (LCLink.lSpan_polyTime.prod hblk)

theorem sgOf_polyTime : ComputableInPolyTime (fun x : List LocalOut × ℕ => sgOf x.1 x.2)
    (encPair (encList LC.encLocalOut) encUnary) (encList QTMTInst.encFMat) := by
  unfold sgOf
  exact (fst _ _).comp (optionGetDWithInput (listGetDWithInput (fst _ _) (snd _ _) none)
    (const ([], [])))

theorem commTest_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec) × (FMat × FMat × FVec) =>
      commTest x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2.1 x.2.2.2)
    (encPair (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec)))
      (encPair QTMTInst.encFMat (encPair QTMTInst.encFMat QTMTInst.encFVec))) encBool := by
  unfold commTest
  have hp : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × (FMat × FMat × FVec) => x.1.1)
      (encPair (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec)))
        (encPair QTMTInst.encFMat (encPair QTMTInst.encFMat QTMTInst.encFVec))) encUnary :=
    (fst _ _).comp (fst _ _)
  have hd : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × (FMat × FMat × FVec) =>
      x.1.2.1) (encPair (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec)))
        (encPair QTMTInst.encFMat (encPair QTMTInst.encFMat QTMTInst.encFVec))) encUnary :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hM := (fst _ _).comp (snd (encPair encUnary (encPair encUnary
    (encList QTMTInst.encFVec))) (encPair QTMTInst.encFMat
      (encPair QTMTInst.encFMat QTMTInst.encFVec)))
  have hMl := (fst _ _).comp ((snd _ _).comp (snd (encPair encUnary (encPair encUnary
    (encList QTMTInst.encFVec))) (encPair QTMTInst.encFMat
      (encPair QTMTInst.encFMat QTMTInst.encFVec))))
  have hu := (snd _ _).comp ((snd _ _).comp (snd (encPair encUnary (encPair encUnary
    (encList QTMTInst.encFVec))) (encPair QTMTInst.encFMat
      (encPair QTMTInst.encFMat QTMTInst.encFVec))))
  have hLv : ComputableInPolyTime (fun x : (ℕ × ℕ × List FVec) × (FMat × FMat × FVec) =>
      x.1.2.2) (encPair (encPair encUnary (encPair encUnary (encList QTMTInst.encFVec)))
        (encPair QTMTInst.encFMat (encPair QTMTInst.encFMat QTMTInst.encFVec)))
        (encList QTMTInst.encFVec) :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have h1 := mulVecF_polyTime' hp hd hM (mulVecF_polyTime' hp hd hMl hu)
  have h2 := mulVecF_polyTime' hp hd hMl (mulVecF_polyTime' hp hd hM hu)
  have hs := subVecF_polyTime.comp (g := fun x : (ℕ × ℕ × List FVec) × (FMat × FMat × FVec) =>
    (x.1.1, x.1.2.1, mulVecF x.1.1 x.1.2.1 x.2.1 (mulVecF x.1.1 x.1.2.1 x.2.2.1 x.2.2.2),
      mulVecF x.1.1 x.1.2.1 x.2.2.1 (mulVecF x.1.1 x.1.2.1 x.2.1 x.2.2.2)))
    (hp.prod (hd.prod (h1.prod h2)))
  exact FpLA.memSpan_polyTime.comp (g := fun x : (ℕ × ℕ × List FVec) × (FMat × FMat × FVec) =>
    (x.1.1, x.1.2.1, x.1.2.2, subVecF x.1.1 x.1.2.1
      (mulVecF x.1.1 x.1.2.1 x.2.1 (mulVecF x.1.1 x.1.2.1 x.2.2.1 x.2.2.2))
      (mulVecF x.1.1 x.1.2.1 x.2.2.1 (mulVecF x.1.1 x.1.2.1 x.2.1 x.2.2.2))))
    (hp.prod (hd.prod (hLv.prod hs)))

theorem cenTest_polyTime : ComputableInPolyTime cenTest
    (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary) encBool := by
  -- projections
  have hJ : ComputableInPolyTime (fun x : (LinksInst × FMat) × ℕ => x.1.1)
      (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary) LinksInst.enc :=
    (fst _ _).comp (fst _ _)
  have hloc : ComputableInPolyTime (fun J : LinksInst => J.loc) LinksInst.enc
      (encList LC.encLocalOut) := (snd _ _).comp linksTuple_polyTime
  have hflag : ComputableInPolyTime (fun J : LinksInst => J.base.flag) LinksInst.enc
      encFlagOut := LC.flag_polyTime.comp linksBase_polyTime
  have hp : ComputableInPolyTime (fun J : LinksInst => J.base.base.p) LinksInst.enc encUnary :=
    LC.p_polyTime.comp linksBase_polyTime
  have hd : ComputableInPolyTime (fun J : LinksInst => J.base.base.d) LinksInst.enc encUnary :=
    LC.d_polyTime.comp linksBase_polyTime
  -- the inner test, for one lift
  have hcomm : ComputableInPolyTime (fun r : (((LinksInst × FMat) × ℕ) × FMat) × FVec =>
      commTest r.1.1.1.1.base.base.p r.1.1.1.1.base.base.d
        (LCLink.lSpan r.1.1.1.1.base.flag r.1.1.2) r.1.1.1.2 r.1.2 r.2)
      (encPair (encPair (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
        QTMTInst.encFMat) QTMTInst.encFVec) encBool := by
    have hJ' : ComputableInPolyTime (fun r : (((LinksInst × FMat) × ℕ) × FMat) × FVec =>
        r.1.1.1.1) (encPair (encPair (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
          QTMTInst.encFMat) QTMTInst.encFVec) LinksInst.enc :=
      (fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))
    have hj' : ComputableInPolyTime (fun r : (((LinksInst × FMat) × ℕ) × FMat) × FVec =>
        r.1.1.2) (encPair (encPair (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
          QTMTInst.encFMat) QTMTInst.encFVec) encUnary :=
      (snd _ _).comp ((fst _ _).comp (fst _ _))
    have hL := LCLink.lSpan_polyTime.comp (g := fun r : (((LinksInst × FMat) × ℕ) × FMat) ×
      FVec => (r.1.1.1.1.base.flag, r.1.1.2)) ((hflag.comp hJ').prod hj')
    exact commTest_polyTime.comp (g := fun r : (((LinksInst × FMat) × ℕ) × FMat) × FVec =>
      ((r.1.1.1.1.base.base.p, r.1.1.1.1.base.base.d, LCLink.lSpan r.1.1.1.1.base.flag r.1.1.2),
        (r.1.1.1.2, r.1.2, r.2)))
      (((hp.comp hJ').prod ((hd.comp hJ').prod hL)).prod
        (((snd _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod
          (((snd _ _).comp (fst _ _)).prod (snd _ _))))
  have hinner : ComputableInPolyTime (fun q : ((LinksInst × FMat) × ℕ) × FMat =>
      (uSpan q.1.1.1.base.flag q.1.2).all fun u =>
        commTest q.1.1.1.base.base.p q.1.1.1.base.base.d (LCLink.lSpan q.1.1.1.base.flag q.1.2)
          q.1.1.2 q.2 u)
      (encPair (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary) QTMTInst.encFMat)
      encBool :=
    allWith (test := fun r : (((LinksInst × FMat) × ℕ) × FMat) × FVec =>
        commTest r.1.1.1.1.base.base.p r.1.1.1.1.base.base.d
          (LCLink.lSpan r.1.1.1.1.base.flag r.1.1.2) r.1.1.1.2 r.1.2 r.2)
      (par := id) (list := fun q : ((LinksInst × FMat) × ℕ) × FMat =>
        uSpan q.1.1.1.base.flag q.1.2) hcomm id'
      (uSpan_polyTime.comp (g := fun q : ((LinksInst × FMat) × ℕ) × FMat =>
        (q.1.1.1.base.flag, q.1.2))
        ((hflag.comp ((fst _ _).comp ((fst _ _).comp (fst _ _)))).prod ((snd _ _).comp (fst _ _))))
  unfold cenTest
  exact allWith (test := fun q : ((LinksInst × FMat) × ℕ) × FMat =>
      (uSpan q.1.1.1.base.flag q.1.2).all fun u =>
        commTest q.1.1.1.base.base.p q.1.1.1.base.base.d (LCLink.lSpan q.1.1.1.base.flag q.1.2)
          q.1.1.2 q.2 u) (par := id)
    (list := fun x : (LinksInst × FMat) × ℕ => sgOf x.1.1.loc x.2) hinner id'
    (sgOf_polyTime.comp (g := fun x : (LinksInst × FMat) × ℕ => (x.1.1.loc, x.2))
      ((hloc.comp hJ).prod (snd _ _)))

/-! ### Decoding -/

section Decode

variable {p : ℕ} [Fact p.Prime]

theorem subVecF_dec (n : ℕ) (u v : FVec) :
    decVec (decFp p) n (subVecF p n u v) = decVec (decFp p) n u - decVec (decFp p) n v := by
  funext i
  have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  simp only [decVec, subVecF, Pi.sub_apply]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  simp only [decFp, List.headD_cons]
  rw [hp, ZMod.natCast_mod]
  push_cast [Nat.cast_sub hp1]
  rw [ZMod.natCast_self]
  simp only [velt]
  ring

omit [Fact p.Prime] in
theorem vecSpan_uSpan (d : ℕ) (o : FlagOut) (j : ℕ) :
    vecSpan p d (uSpan o j) = FlagOut.U p d o j := by
  unfold uSpan
  rw [LCLink.vecSpan_append, LCLink.vecSpan_lSpan]
  rfl

theorem commTest_iff (d : ℕ) (Lv : List FVec) (M Ml : FMat) (u : FVec) :
    commTest p d Lv M Ml u = true ↔
      matLin p d M (matLin p d Ml (decVec (decFp p) d u)) -
        matLin p d Ml (matLin p d M (decVec (decFp p) d u)) ∈ vecSpan p d Lv := by
  unfold commTest
  rw [FpLA.memSpan_iff, subVecF_dec, mulVecF_dec, mulVecF_dec, mulVecF_dec, mulVecF_dec]
  simp only [matLin, Matrix.toLin'_apply]
  rfl

end Decode

/-! ### Centrality on generators -/

/-- Centrality modulo `K` in `⟨S⟩·K` is tested on the generators `S`. -/
theorem centralMod_closure_sup {G : Type*} [Group G] {St K : Subgroup G} {S : Set G} {g : G}
    (hSSt : S ⊆ St) (hKSt : K ≤ St) (hgSt : g ∈ St) (hK : ∀ a ∈ St, ∀ k ∈ K, a * k * a⁻¹ ∈ K)
    (h : ∀ l ∈ S, g * l * g⁻¹ * l⁻¹ ∈ K) : CentralMod (Subgroup.closure S ⊔ K) K g := by
  let Z : Subgroup G :=
    { carrier := {l | l ∈ St ∧ g * l * g⁻¹ * l⁻¹ ∈ K}
      one_mem' := ⟨St.one_mem, by simp [K.one_mem]⟩
      mul_mem' := fun {a b} ha hb => ⟨St.mul_mem ha.1 hb.1, by
        have h1 := hK a ha.1 _ hb.2
        have e : g * (a * b) * g⁻¹ * (a * b)⁻¹ =
            (g * a * g⁻¹ * a⁻¹) * (a * (g * b * g⁻¹ * b⁻¹) * a⁻¹) := by group
        rw [e]; exact K.mul_mem ha.2 h1⟩
      inv_mem' := fun {a} ha => ⟨St.inv_mem ha.1, by
        have h1 := hK a⁻¹ (St.inv_mem ha.1) _ (K.inv_mem ha.2)
        have e : g * a⁻¹ * g⁻¹ * a⁻¹⁻¹ = a⁻¹ * (g * a * g⁻¹ * a⁻¹)⁻¹ * a⁻¹⁻¹ := by group
        rw [e]; exact h1⟩ }
  have hle : Subgroup.closure S ⊔ K ≤ Z := by
    refine sup_le ((Subgroup.closure_le Z).2 fun l hl => ⟨hSSt hl, h l hl⟩) fun k hk =>
      ⟨hKSt hk, ?_⟩
    have := hK g hgSt k hk
    exact K.mul_mem this (K.inv_mem hk)
  intro l hl
  exact (hle hl).2

section Block

variable {p d : ℕ} [Fact p.Prime] {H : Subgroup (GLin (ZMod p) (Vec p d))}

/-- `[g, l]` lies in the block kernel iff `g l` and `l g` agree on `U/L`. -/
theorem comm_mem_blockKer_iff {L U : Submodule (ZMod p) (Vec p d)}
    (hLH : ∀ h ∈ H, L.map (h : Vec p d →ₗ[ZMod p] Vec p d) = L) {g l : GLin (ZMod p) (Vec p d)}
    (hg : g ∈ stabSub H U) (hl : l ∈ stabSub H U) :
    g * l * g⁻¹ * l⁻¹ ∈ blockKer H L U ↔
      ∀ u ∈ U, (g : Vec p d →ₗ[ZMod p] Vec p d) ((l : Vec p d →ₗ[ZMod p] Vec p d) u) -
        (l : Vec p d →ₗ[ZMod p] Vec p d) ((g : Vec p d →ₗ[ZMod p] Vec p d) u) ∈ L := by
  have hx : g * l * g⁻¹ * l⁻¹ ∈ stabSub H U :=
    (stabSub H U).mul_mem ((stabSub H U).mul_mem ((stabSub H U).mul_mem hg hl)
      ((stabSub H U).inv_mem hg)) ((stabSub H U).inv_mem hl)
  have hmapsU : ∀ y ∈ stabSub H U, ∀ u ∈ U, (y : Vec p d →ₗ[ZMod p] Vec p d) u ∈ U :=
    fun y hy u hu => by rw [← hy.2]; exact Submodule.mem_map_of_mem hu
  have key : ∀ u, ((g * l * g⁻¹ * l⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
      ((l : Vec p d →ₗ[ZMod p] Vec p d) ((g : Vec p d →ₗ[ZMod p] Vec p d) u)) =
      (g : Vec p d →ₗ[ZMod p] Vec p d) ((l : Vec p d →ₗ[ZMod p] Vec p d) u) := by
    intro u
    rw [glin_mul_apply, glin_mul_apply, glin_mul_apply, glin_inv_apply_apply,
      glin_inv_apply_apply]
  constructor
  · intro hk u hu
    have := hk.2.2.2 _ (hmapsU l hl _ (hmapsU g hg u hu))
    rwa [key] at this
  · intro h
    refine ⟨hx.1, hx.2, ?_, fun w hw => ?_⟩
    · exact hLH _ hx.1
    · set u := ((g⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
        (((l⁻¹ : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) w) with hu
      have huU : u ∈ U := hmapsU _ ((stabSub H U).inv_mem hg) _
        (hmapsU _ ((stabSub H U).inv_mem hl) w hw)
      have hw' : w = (l : Vec p d →ₗ[ZMod p] Vec p d) ((g : Vec p d →ₗ[ZMod p] Vec p d) u) := by
        rw [hu, glin_apply_inv_apply, glin_apply_inv_apply]
      rw [hw', key]
      exact h u huU

end Block

/-! ### Correctness -/

/-- **Correctness of the centrality test.** -/
theorem cenTest_spec {c₀ : ℕ} (J : LinksInst) (M : FMat) (j : ℕ)
    (g : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)) (hJ : J.Valid c₀)
    (hg : g ∈ mblk J.base.base.H J.base.flag J.loc)
    (hgM : (g : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p]
      Vec J.base.base.p J.base.base.d) = matLin J.base.base.p J.base.base.d M)
    (hj : j < FlagOut.t J.base.flag) :
    cenTest ((J, M), j) = true ↔
      CentralMod (localS J.base.base.H J.base.flag J.loc j)
        (blockKer J.base.base.H (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
          (FlagOut.U J.base.base.p J.base.base.d J.base.flag j)) g := by
  have : Fact J.base.base.p.Prime := ⟨hJ.1.1.prime⟩
  have hS := hJ.1.2
  have hloc := hJ.2.2 j hj
  have hgSt : g ∈ stabSub J.base.base.H (FlagOut.U J.base.base.p J.base.base.d J.base.flag j) :=
    Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hg).1 ⟨j, hj⟩
  have hLK := localS_blockKer J.base.base.H J.base.flag hS c₀ J.loc j hj hloc
  have hLH := flag_L_map J.base.base.H J.base.flag hS j hj
  have hKn : ∀ a ∈ stabSub J.base.base.H (FlagOut.U J.base.base.p J.base.base.d J.base.flag j),
      ∀ k ∈ blockKer J.base.base.H (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
        (FlagOut.U J.base.base.p J.base.base.d J.base.flag j),
      a * k * a⁻¹ ∈ blockKer J.base.base.H (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
        (FlagOut.U J.base.base.p J.base.base.d J.base.flag j) :=
    fun a ha k hk => blockKer_conj J.base.base.H J.base.flag hS j hj ha hk
  -- the test on one lift `x` with matrix `Ml`
  have htest : ∀ (Ml : FMat) (x : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d)),
      (x : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p]
        Vec J.base.base.p J.base.base.d) = matLin J.base.base.p J.base.base.d Ml →
      x ∈ stabSub J.base.base.H (FlagOut.U J.base.base.p J.base.base.d J.base.flag j) →
      (((uSpan J.base.flag j).all fun u => commTest J.base.base.p J.base.base.d
          (LCLink.lSpan J.base.flag j) M Ml u) = true ↔
        g * x * g⁻¹ * x⁻¹ ∈ blockKer J.base.base.H
          (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
          (FlagOut.U J.base.base.p J.base.base.d J.base.flag j)) := by
    intro Ml x hxM hxSt
    rw [comm_mem_blockKer_iff hLH hgSt hxSt, List.all_eq_true]
    simp only [commTest_iff, LCLink.vecSpan_lSpan, ← hgM, ← hxM]
    constructor
    · intro h w hw
      let φ : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p]
          Vec J.base.base.p J.base.base.d :=
        (g : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p] _).comp
          (x : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p] _) -
        (x : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p] _).comp
          (g : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p] _)
      have hle : vecSpan J.base.base.p J.base.base.d (uSpan J.base.flag j) ≤
          (FlagOut.L J.base.base.p J.base.base.d J.base.flag j).comap φ := by
        unfold vecSpan spanVecs
        refine Submodule.span_le.2 ?_
        rintro _ ⟨u, hu, rfl⟩
        exact h u hu
      rw [vecSpan_uSpan] at hle
      exact hle hw
    · intro h u hu
      refine h _ ?_
      rw [← vecSpan_uSpan]
      exact Submodule.subset_span ⟨u, hu, rfl⟩
  unfold cenTest
  simp only
  cases hcase : J.loc.getD j none with
  | none =>
    have hsg : sgOf J.loc j = [] := by unfold sgOf; rw [hcase]; rfl
    rw [hsg]
    have hL : localS J.base.base.H J.base.flag J.loc j = blockKer J.base.base.H
        (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
        (FlagOut.U J.base.base.p J.base.base.d J.base.flag j) := by
      unfold localS; rw [hcase]
    rw [hL]
    simp only [List.all_nil, true_iff]
    intro k hk
    exact (blockKer _ _ _).mul_mem (hKn g hgSt k hk) ((blockKer _ _ _).inv_mem hk)
  | some sw =>
    obtain ⟨sg, w⟩ := sw
    have hsg : sgOf J.loc j = sg := by unfold sgOf; rw [hcase]; rfl
    rw [hsg]
    rw [hcase] at hloc
    have hlifts := hloc.2.1
    have hL : localS J.base.base.H J.base.flag J.loc j = matGroup J.base.base.p J.base.base.d sg ⊔
        blockKer J.base.base.H (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
          (FlagOut.U J.base.base.p J.base.base.d J.base.flag j) := by
      unfold localS; rw [hcase]
    have hgen : ∀ x : GLin (ZMod J.base.base.p) (Vec J.base.base.p J.base.base.d), (∃ Ml ∈ sg, (x : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p]
        Vec J.base.base.p J.base.base.d) = matLin J.base.base.p J.base.base.d Ml) →
        x ∈ stabSub J.base.base.H (FlagOut.U J.base.base.p J.base.base.d J.base.flag j) := by
      intro x hx
      apply hLK.2.1
      rw [hL]
      exact Subgroup.mem_sup_left (Subgroup.subset_closure hx)
    rw [List.all_eq_true]
    constructor
    · intro h
      rw [hL]
      refine centralMod_closure_sup hgen (fun k hk => ⟨hk.1, hk.2.1⟩) hgSt hKn ?_
      rintro x ⟨Ml, hMl, hxM⟩
      exact (htest Ml x hxM (hgen x ⟨Ml, hMl, hxM⟩)).1 (h Ml hMl)
    · intro hc Ml hMl
      obtain ⟨-, x, -, hxM⟩ := hlifts Ml hMl
      have hxS : x ∈ localS J.base.base.H J.base.flag J.loc j := by
        rw [hL]; exact Subgroup.mem_sup_left (Subgroup.subset_closure ⟨Ml, hMl, hxM⟩)
      exact (htest Ml x hxM (hgen x ⟨Ml, hMl, hxM⟩)).2 (hc x hxS)

/-- **The centrality test** (`app:matrix-links`: equal kernels are tested by mutual generator
membership). For every constant `c₀`, given a valid instance of `app:matrix-links`, a listed
matrix of an element `g ∈ M_blk` and a block index `j`, whether `g` is central modulo the block
kernel in the local component preimage `Ŝ_j` is decidable in time `p^{O(d)}·poly(insize)`.

Why it is true. For a bounded block the answer is yes. Otherwise `Ŝ_j = ⟨sg⟩·Ker_j` for the
listed lifts `sg` (`LocalSpec`), and `g ∈ Ŝ_j` is central modulo `Ker_j` iff `g l` and `l g` agree
on `U_j/L_j` for every listed `l ∈ sg`, i.e. iff `g l u - l g u ∈ L_j` for the listed spanning
vectors `u` of `U_j`: linear algebra over `F_p` (span membership, `Algo/FpLinAlg`).

Proof: the algorithm `cenTest`, with `cenTest_polyTime` and `cenTest_spec`. -/
theorem fac_central_test : ∀ c₀ : ℕ, ∃ alg : (LinksInst × FMat) × ℕ → Bool,
    ComputableInPolyTime alg (encPair (encPair LinksInst.enc QTMTInst.encFMat) encUnary)
      encBool ∧
    ∀ (J : LinksInst) (M : FMat) (j : ℕ) (g : GLin (ZMod J.base.base.p)
        (Vec J.base.base.p J.base.base.d)), J.Valid c₀ →
      g ∈ mblk J.base.base.H J.base.flag J.loc →
      (g : Vec J.base.base.p J.base.base.d →ₗ[ZMod J.base.base.p]
        Vec J.base.base.p J.base.base.d) = matLin J.base.base.p J.base.base.d M →
      j < FlagOut.t J.base.flag →
      (alg ((J, M), j) = true ↔
        CentralMod (localS J.base.base.H J.base.flag J.loc j)
          (blockKer J.base.base.H (FlagOut.L J.base.base.p J.base.base.d J.base.flag j)
            (FlagOut.U J.base.base.p J.base.base.d J.base.flag j)) g) :=
  fun _ => ⟨cenTest, cenTest_polyTime, fun J M j g hJ hg hgM hj =>
    cenTest_spec J M j g hJ hg hgM hj⟩

end GroupIso.MatrixGroup.LCLinks
