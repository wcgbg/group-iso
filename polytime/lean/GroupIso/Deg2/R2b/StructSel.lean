import GroupIso.Deg2.R2b.StructLink
import GroupIso.MatrixGroup.LC.LinkBlock
import GroupIso.MatrixGroup.LC.Main

/-!
# The structural part of `transport:joint-core`: the selected classical groups

`thm:large-component` (2)–(4)) and `transport:joint-core` (the proof of
`transport:joint-core`). Let `H ≤ GL(d, p)` carry the outputs `o` of `thm:group-1` and `comp` of
`thm:large-component`, and let `D = ⟨comp.2.2.1⟩ O_p(H)` be the selected product. This file
extracts from `comp` one classical group per selected factor and the action of `D` on the blocks
of the selected supports:

* `polyOf`, `aOf`, `ξOf`, `wOf`: the coordinates of item 4 and item 1 of a block.
* `ρs s`: the natural representation `Ŝ_s → GL(a_s, K_s)` of the local component of the block
  `s` (`LCLink.IsNatRep`), and `xs s` its matrices on the multiplicity coordinates
  (`CoordRep`).
* `selL`: the selected factors; `selF t`, `s0 t`: the factor `t` and the first block of its
  support.
* `selT t`: the classical group `T_t`, the image of the natural representation of `s0 t`.
* `Ξ`: the homomorphism `D → ∏_t T_t`, `g ↦ (ρ_{s0 t}(g))_t`.
* `selT_spec` (item 2–4): `T_t` is a classical group in the stable range over a valid presented
  field of characteristic `p` with `|T_t/Z(T_t)| > p^{C_* d}`.
* `Ξ_surjective`: every element of `∏_t T_t` is the image of an element of `D` (a product of
  elements of the factors `Q_I`, which act trivially outside their supports).
* `chain_rel`: for every block `s` of the support of the factor `t` there are a field isomorphism
  `σ : K_{s0 t} ≅ K_s`, the natural/dual alternative and an invertible `P` with
  `ρ_s(g) P = P φ(ρ_{s0 t}(g))` for every `g ∈ D`, composed from the links of item 4
  (`LinkSpec`).

Everything here is proved.
-/

namespace GroupIso.Deg2.R2bStruct

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCLink Matrix

noncomputable section

/-! ### Reading the output of `thm:large-component` -/

section Read

variable (comp : LargeCompOut)

/-- The defining polynomial of the field of block `s` (item 4). -/
def polyOf (s : ℕ) : List ℕ :=
  match comp.2.2.2.1.getD s none with
  | some c => c.1
  | none => []

/-- The natural dimension of block `s` (item 4). -/
def aOf (s : ℕ) : ℕ :=
  match comp.2.2.2.1.getD s none with
  | some c => c.2.1
  | none => 0

/-- The coordinate matrix of block `s` (item 4). -/
def ξOf (s : ℕ) : FMat :=
  match comp.2.2.2.1.getD s none with
  | some c => c.2.2.1
  | none => []

/-- The natural matrices of the generators of block `s` (item 4). -/
def natOf (s : ℕ) : List FMat :=
  match comp.2.2.2.1.getD s none with
  | some c => c.2.2.2
  | none => []

/-- The lifts of the local component of block `s` (item 1). -/
def sgOf (s : ℕ) : List FMat :=
  match comp.1.getD s none with
  | some c => c.1
  | none => []

/-- The multiplicity coordinates of block `s` (item 1). -/
def wOf (s : ℕ) : List (List FVec) :=
  match comp.1.getD s none with
  | some c => c.2
  | none => []

theorem coords_eq {s : ℕ} {poly : List ℕ} {a : ℕ} {ξ : FMat} {nat : List FMat}
    (h : comp.2.2.2.1.getD s none = some (poly, a, ξ, nat)) :
    polyOf comp s = poly ∧ aOf comp s = a ∧ ξOf comp s = ξ ∧ natOf comp s = nat := by
  unfold polyOf aOf ξOf natOf
  rw [h]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem loc_eq {s : ℕ} {sg : List FMat} {w : List (List FVec)}
    (h : comp.1.getD s none = some (sg, w)) : sgOf comp s = sg ∧ wOf comp s = w := by
  unfold sgOf wOf
  rw [h]
  exact ⟨rfl, rfl⟩

/-- The field `K_s` of block `s`. -/
abbrev KOf (p : ℕ) (s : ℕ) : Type := (coordField p (polyOf comp s)).K

end Read

variable {p d : ℕ} (H : Subgroup (GLin (ZMod p) (Vec p d))) (o : FlagOut) (comp : LargeCompOut)

/-- The selected product `D = ⟨comp.2.2.1⟩ O_p(H)`. -/
abbrev selD : Subgroup (GLin (ZMod p) (Vec p d)) := liftGroup H comp.2.2.1

/-- The natural representation of the local component of block `s`, when it exists. -/
def ρs (s : ℕ) : localS H o comp.1 s →* GL (Fin (aOf comp s)) (KOf comp p s) := by
  classical
  exact if h : ∃ ρ, IsNatRep H o comp.1 s (wOf comp s) (polyOf comp s) (aOf comp s) (ξOf comp s) ρ
    then h.choose else 1

/-- The matrices of the local component of block `s` on its multiplicity coordinates. -/
def xs (s : ℕ) :
    localS H o comp.1 s →* Matrix (Fin (coordN (wOf comp s))) (Fin (coordN (wOf comp s))) (ZMod p) := by
  classical
  exact if h : ∃ x, CoordRep (FlagOut.L p d o s) (localS H o comp.1 s) (wOf comp s) x
    then h.choose else 1

/-- The natural representation restricted to `D` (trivial if `D` does not lie in `Ŝ_s`). -/
def ρD (s : ℕ) : selD H comp →* GL (Fin (aOf comp s)) (KOf comp p s) := by
  classical
  exact if h : selD H comp ≤ localS H o comp.1 s then (ρs H o comp s).comp (Subgroup.inclusion h)
    else 1

theorem ρD_mem (s : ℕ) (g : selD H comp) : ρD H o comp s g ∈ (ρs H o comp s).range := by
  unfold ρD
  split_ifs
  · exact ⟨_, rfl⟩
  · exact Subgroup.one_mem _

theorem ρD_eq {s : ℕ} (h : selD H comp ≤ localS H o comp.1 s) (g : selD H comp) :
    ρD H o comp s g = ρs H o comp s ⟨g, h g.2⟩ := by
  unfold ρD
  rw [dite_eq_left h]
  rfl

/-! ### The selected factors -/

variable (Cs : ℕ)

/-- The selected factors. -/
def selL : List FactorOut := by
  classical
  exact comp.2.1.filter fun f => decide (IsSelected H o Cs comp.1 f)

/-- The number of selected factors. -/
abbrev selK : ℕ := (selL H o comp Cs).length

/-- The selected factor `t`. -/
def selF (t : Fin (selK H o comp Cs)) : FactorOut := (selL H o comp Cs)[t]

/-- The first block of the support of the selected factor `t`. -/
def s0 (t : Fin (selK H o comp Cs)) : ℕ := (selF H o comp Cs t).1.headD 0

/-- The field of the selected factor `t`. -/
abbrev selFd (t : Fin (selK H o comp Cs)) : FieldPres := coordField p (polyOf comp (s0 H o comp Cs t))

/-- The natural dimension of the selected factor `t`. -/
abbrev selN (t : Fin (selK H o comp Cs)) : ℕ := aOf comp (s0 H o comp Cs t)

/-- The classical group `T_t` of the selected factor `t`. -/
def selT (t : Fin (selK H o comp Cs)) :
    Subgroup (GL (Fin (selN H o comp Cs t)) (selFd H o comp Cs t).K) :=
  (ρs H o comp (s0 H o comp Cs t)).range

/-- **The map `D → ∏_t T_t`**, `g ↦ (ρ_{s0 t}(g))_t`. -/
def Ξ : selD H comp →* ((t : Fin (selK H o comp Cs)) → selT H o comp Cs t) :=
  MonoidHom.pi fun t => (ρD H o comp (s0 H o comp Cs t)).codRestrict (selT H o comp Cs t)
    (ρD_mem H o comp _)

theorem Ξ_val (t : Fin (selK H o comp Cs)) (g : selD H comp) :
    ((Ξ H o comp Cs g t : selT H o comp Cs t) : GL (Fin (selN H o comp Cs t))
      (selFd H o comp Cs t).K) = ρD H o comp (s0 H o comp Cs t) g := rfl

/-! ### Facts from the specification -/

section Facts

variable {H o comp} {c₀ : ℕ} [Fact p.Prime] (hS : FlagOut.Spec p d o H)
  (hcomp : LargeCompSpec H o c₀ Cs comp)

omit [Fact p.Prime] in
include hcomp in
theorem selD_le : selD H comp ≤ H := by
  refine sup_le ?_ (Subgroup.map_subtype_le _)
  rw [matGroup, Subgroup.closure_le]
  rintro g ⟨M, hM, hg⟩
  obtain ⟨-, g', hg', hg'M⟩ := hcomp.item3.lifts M hM
  have : g = g' := Units.ext (hg.trans hg'M.symm)
  rw [this]; exact hg'

omit [Fact p.Prime] in
include hcomp in
theorem selD_eq : selD H comp = selectedD H o Cs comp.1 comp.2.1 := hcomp.item3.eq

include hS hcomp in
/-- `D` lies in the local component `Ŝ_s` of every block. -/
theorem selD_le_localS {s : ℕ} (hs : s < FlagOut.t o) : selD H comp ≤ localS H o comp.1 s := by
  have hloc := hcomp.item1 s hs
  have hK := (localS_blockKer H o hS c₀ comp.1 s hs hloc).1
  rw [selD_eq Cs hcomp]
  refine sup_le ((flag_opc_le_blockKer H o hS s hs).trans hK)
    (iSup₂_le fun f hf => iSup_le fun _ => ?_)
  by_cases hsf : s ∈ f.1
  · rw [← hcomp.item2.image f hf s hsf]; exact le_sup_left
  · have := mt (hcomp.item2.supp f hf s hs).2 hsf
    exact (not_not.1 this).trans hK

omit [Fact p.Prime] in
include hcomp in
theorem factorQ_le_selD {f : FactorOut} (hf : f ∈ comp.2.1) (hsel : IsSelected H o Cs comp.1 f) :
    factorQ H f ≤ selD H comp := by
  rw [selD_eq Cs hcomp]
  exact le_sup_of_le_right (le_iSup₂_of_le f hf (le_iSup_of_le hsel le_rfl))

omit [Fact p.Prime] in
include hcomp in
theorem fac_disjoint {f g : FactorOut} (hf : f ∈ comp.2.1) (hg : g ∈ comp.2.1) (hfg : f ≠ g)
    {s : ℕ} (hs : s ∈ f.1) : s ∉ g.1 := by
  have : Std.Symm fun (f g : FactorOut) => ∀ s ∈ f.1, s ∉ g.1 :=
    ⟨fun f g h s hsg hsf => h s hsf hsg⟩
  exact hcomp.item2.disjoint.forall hf hg hfg s hs

omit [Fact p.Prime] in
include hcomp in
theorem fac_nodup : comp.2.1.Nodup := by
  refine List.Pairwise.imp_of_mem ?_ hcomp.item2.disjoint
  intro f g hf _ hfg heq
  subst heq
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil f.1 (hcomp.item2.support f hf).1
  exact hfg s hs hs

omit [Fact p.Prime] in
theorem selF_mem (t : Fin (selK H o comp Cs)) :
    selF H o comp Cs t ∈ comp.2.1 ∧ IsSelected H o Cs comp.1 (selF H o comp Cs t) := by
  classical
  have h := List.getElem_mem t.2 (l := selL H o comp Cs)
  unfold selL at h
  rw [List.mem_filter, decide_eq_true_eq] at h
  exact h

omit [Fact p.Prime] in
include hcomp in
theorem s0_mem (t : Fin (selK H o comp Cs)) : s0 H o comp Cs t ∈ (selF H o comp Cs t).1 := by
  obtain ⟨x, xs, h⟩ := List.exists_cons_of_ne_nil
    (hcomp.item2.support _ (selF_mem Cs t).1).1
  unfold s0
  rw [h]
  simp

omit [Fact p.Prime] in
include hcomp in
theorem selF_injective : Function.Injective (selF H o comp Cs) := by
  intro t t' h
  have hnd : (selL H o comp Cs).Nodup := by
    unfold selL; exact (fac_nodup Cs hcomp).filter _
  exact Fin.ext ((hnd.getElem_inj_iff).1 h)

omit [Fact p.Prime] in
theorem exists_selF {f : FactorOut} (hf : f ∈ comp.2.1) (hsel : IsSelected H o Cs comp.1 f) :
    ∃ t, selF H o comp Cs t = f := by
  have : f ∈ selL H o comp Cs := by
    unfold selL; simpa using ⟨hf, hsel⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 this
  exact ⟨⟨i, hi⟩, rfl⟩

omit [Fact p.Prime] in
include hcomp in
/-- Distinct selected factors have disjoint supports. -/
theorem selF_disjoint {t t' : Fin (selK H o comp Cs)} (h : t ≠ t') {s : ℕ}
    (hs : s ∈ (selF H o comp Cs t).1) : s ∉ (selF H o comp Cs t').1 :=
  fac_disjoint Cs hcomp (selF_mem Cs t).1 (selF_mem Cs t').1
    (fun e => h (selF_injective Cs hcomp e)) hs

omit [Fact p.Prime] in
include hcomp in
theorem selF_lt (t : Fin (selK H o comp Cs)) {s : ℕ} (hs : s ∈ (selF H o comp Cs t).1) :
    s < FlagOut.t o :=
  ((hcomp.item2.support _ (selF_mem Cs t).1).2.2 s hs).1

include hcomp in
/-- `D` moves every block of a selected support. -/
theorem selD_not_le_blockKer (t : Fin (selK H o comp Cs)) {s : ℕ}
    (hs : s ∈ (selF H o comp Cs t).1) :
    ¬ selD H comp ≤ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) := by
  intro h
  exact ((hcomp.item2.supp _ (selF_mem Cs t).1 s (selF_lt Cs hcomp t hs)).1 hs)
    ((factorQ_le_selD Cs hcomp (selF_mem Cs t).1 (selF_mem Cs t).2).trans h)

include hcomp in
theorem sel_getD (t : Fin (selK H o comp Cs)) {s : ℕ} (hs : s ∈ (selF H o comp Cs t).1) :
    comp.1.getD s none = some (sgOf comp s, wOf comp s) ∧
      comp.2.2.2.1.getD s none = some (polyOf comp s, aOf comp s, ξOf comp s, natOf comp s) ∧
      CoordSpec H o comp.1 s (comp.2.2.2.1.getD s none) := by
  have hC := (hcomp.item4_coords.2 s (selF_lt Cs hcomp t hs)).1 (selD_not_le_blockKer Cs hcomp t hs)
  refine ⟨?_, ?_, hC⟩
  · revert hC
    generalize comp.2.2.2.1.getD s none = c
    cases c with
    | none => intro hC; exact hC.elim
    | some c =>
      intro hC
      obtain ⟨sg, w, hl, -⟩ := hC
      obtain ⟨h1, h2⟩ := loc_eq comp hl
      rw [hl, h1, h2]
  · revert hC
    generalize hc : comp.2.2.2.1.getD s none = c
    cases c with
    | none => intro hC; exact hC.elim
    | some c =>
      intro _
      obtain ⟨poly, a, ξ, nat⟩ := c
      obtain ⟨h1, h2, h3, h4⟩ := coords_eq comp hc
      rw [h1, h2, h3, h4]

include hS hcomp in
/-- The natural representation of a block of a selected support. -/
theorem natRep_sel (t : Fin (selK H o comp Cs)) {s : ℕ} (hs : s ∈ (selF H o comp Cs t).1) :
    IsNatRep H o comp.1 s (wOf comp s) (polyOf comp s) (aOf comp s) (ξOf comp s)
      (ρs H o comp s) := by
  obtain ⟨hl, hc, hC⟩ := sel_getD Cs hcomp t hs
  rw [hc] at hC
  have hlt := selF_lt Cs hcomp t hs
  have hex := exists_natRep hS hlt (hcomp.item1 s hlt) hl hC
  unfold ρs
  rw [dite_eq_left hex]
  exact hex.choose_spec

include hcomp in
/-- The multiplicity coordinates of a block of a selected support. -/
theorem xs_sel (t : Fin (selK H o comp Cs)) {s : ℕ} (hs : s ∈ (selF H o comp Cs t).1) :
    CoordRep (FlagOut.L p d o s) (localS H o comp.1 s) (wOf comp s) (xs H o comp s) ∧
      CoordsOK (FlagOut.L p d o s) (FlagOut.U p d o s) (FlagOut.dim p d o s) (wOf comp s) := by
  obtain ⟨hl, -, -⟩ := sel_getD Cs hcomp t hs
  have hlt := selF_lt Cs hcomp t hs
  have hloc := hcomp.item1 s hlt
  rw [hl] at hloc
  obtain ⟨-, -, -, -, -, -, hco, hconst⟩ := hloc
  have hconst' : ConstituentIs (FlagOut.L p d o s) (localS H o comp.1 s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) (wOf comp s)
      (fun ρ => IsStandardModule ρ) := by
    rw [localS_eq_of_getD hl]; exact hconst
  obtain ⟨x, hx, -⟩ := hconst'
  have hex : ∃ x, CoordRep (FlagOut.L p d o s) (localS H o comp.1 s) (wOf comp s) x := ⟨x, hx⟩
  refine ⟨?_, hco⟩
  unfold xs
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- The central quotient of `A/K` is the central quotient of the image of a homomorphism with
kernel `K`. -/
theorem centralQuotCard_eq_range {G G' : Type*} [Group G] [Group G'] {A K : Subgroup G}
    (ρ : A →* G') (hker : ∀ q : A, ρ q = 1 ↔ (q : G) ∈ K) :
    centralQuotCard A K = Nat.card (ρ.range ⧸ Subgroup.center ρ.range) := by
  have hk : K.subgroupOf A = ρ.ker := by
    ext q; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, hker]
  have hN : (K.subgroupOf A).Normal := hk ▸ ρ.normal_ker
  unfold centralQuotCard
  rw [dite_eq_left hN]
  exact LC.card_center_quot_of_mulEquiv
    ((QuotientGroup.quotientMulEquivOfEq hk).trans (QuotientGroup.quotientKerEquivRange ρ))

include hS hcomp in
/-- **The classical groups `T_t`** (`thm:large-component`(2)–(4)): classical in the stable range
over a valid presented field of characteristic `p`, with `|T_t/Z(T_t)| > p^{C_* d}`. -/
theorem selT_spec (t : Fin (selK H o comp Cs)) :
    (selFd H o comp Cs t).Valid ∧ (selFd H o comp Cs t).p = p ∧
      IsClassicalMatrixGroup 64 32 (selT H o comp Cs t) ∧
      p ^ (Cs * d) < Nat.card (↥(selT H o comp Cs t) ⧸ Subgroup.center ↥(selT H o comp Cs t)) := by
  have hs := s0_mem Cs hcomp t
  have hρ := natRep_sel Cs hS hcomp t hs
  refine ⟨hρ.valid, rfl, hρ.classical, ?_⟩
  have h1 := (selF_mem Cs t).2.2
  rw [LC.centralQuotCard_factor hS hcomp.item1 hcomp.item2 (selF_mem Cs t).1 hs,
    centralQuotCard_eq_range _ hρ.ker] at h1
  exact h1

include hS hcomp in
/-- The natural representation of `s0 t` maps the factor `Q_I` onto `T_t`. -/
theorem exists_factorQ (t : Fin (selK H o comp Cs)) (y : selT H o comp Cs t) :
    ∃ (q : GLin (ZMod p) (Vec p d)) (hq : q ∈ localS H o comp.1 (s0 H o comp Cs t)),
      q ∈ factorQ H (selF H o comp Cs t) ∧ ρs H o comp (s0 H o comp Cs t) ⟨q, hq⟩ = y := by
  have hs := s0_mem Cs hcomp t
  have hρ := natRep_sel Cs hS hcomp t hs
  set s := s0 H o comp Cs t
  obtain ⟨l, hl⟩ := y.2
  have himg := hcomp.item2.image _ (selF_mem Cs t).1 s hs
  have hle : factorQ H (selF H o comp Cs t) ≤ localS H o comp.1 s := himg ▸ le_sup_left
  have hkle : blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) ≤ localS H o comp.1 s :=
    himg ▸ le_sup_right
  have htop : (factorQ H (selF H o comp Cs t)).subgroupOf (localS H o comp.1 s) ⊔
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf (localS H o comp.1 s) = ⊤ := by
    rw [← Subgroup.subgroupOf_sup hle hkle, himg, Subgroup.subgroupOf_self]
  have hker : (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf
      (localS H o comp.1 s) = (ρs H o comp s).ker := by
    ext q; rw [Subgroup.mem_subgroupOf, MonoidHom.mem_ker, hρ.ker]
  have hN : ((blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf
      (localS H o comp.1 s)).Normal := hker ▸ (ρs H o comp s).normal_ker
  have hl' : l ∈ (factorQ H (selF H o comp Cs t)).subgroupOf (localS H o comp.1 s) ⊔
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf (localS H o comp.1 s) :=
    htop ▸ Subgroup.mem_top l
  obtain ⟨y', hy', z, hz, hyz⟩ := Subgroup.mem_sup_of_normal_right.1 hl'
  refine ⟨y', (y' : localS H o comp.1 s).2, Subgroup.mem_subgroupOf.1 hy', ?_⟩
  have hz1 : ρs H o comp s z = 1 := by rw [← MonoidHom.mem_ker, ← hker]; exact hz
  rw [← hl, ← hyz, map_mul, hz1, mul_one]

include hS hcomp in
/-- **Every element of `∏_t T_t` comes from `D`.** -/
theorem Ξ_surjective : Function.Surjective (Ξ H o comp Cs) := by
  rw [← MonoidHom.range_eq_top, eq_top_iff]
  intro x _
  classical
  rw [← Finset.noncommProd_mulSingle x]
  refine Subgroup.noncommProd_mem _ _ fun t _ => ?_
  obtain ⟨q, hq, hqf, hqy⟩ := exists_factorQ Cs hS hcomp t (x t)
  have hqD : q ∈ selD H comp :=
    factorQ_le_selD Cs hcomp (selF_mem Cs t).1 (selF_mem Cs t).2 hqf
  refine ⟨⟨q, hqD⟩, funext fun t' => Subtype.ext ?_⟩
  have hs' := s0_mem Cs hcomp t'
  have hlt := selF_lt Cs hcomp t' hs'
  rw [Ξ_val, ρD_eq H o comp (selD_le_localS Cs hS hcomp hlt)]
  by_cases htt : t' = t
  · subst htt
    simp only [Pi.mulSingle_eq_same]
    exact hqy
  · rw [Pi.mulSingle_eq_of_ne htt, OneMemClass.coe_one]
    rw [(natRep_sel Cs hS hcomp t' hs').ker]
    have hns := selF_disjoint Cs hcomp htt hs'
    have := mt (hcomp.item2.supp _ (selF_mem Cs t).1 _ hlt).2 hns
    exact (not_not.1 this) hqf

/-! ### Relations between blocks of a factor -/

/-- A relation between the natural representations of the blocks `s₀` and `s` on the factor
`f`: a field isomorphism `σ : K_{s₀} ≅ K_s`, the natural/dual alternative `δ` and an invertible
`P` with `ρ_s(q) P = P φ(ρ_{s₀}(q))` for every `q ∈ Q_f`. -/
def Rel (f : FactorOut) (s₀ s : ℕ) : Prop :=
  ∃ (σ : KOf comp p s₀ ≃+* KOf comp p s) (δ : Bool)
    (P : Matrix (Fin (aOf comp s)) (Fin (aOf comp s₀)) (KOf comp p s))
    (S : Matrix (Fin (aOf comp s₀)) (Fin (aOf comp s)) (KOf comp p s)),
    P * S = 1 ∧ S * P = 1 ∧
    ∀ (q : GLin (ZMod p) (Vec p d)) (hq₀ : q ∈ localS H o comp.1 s₀)
      (hq : q ∈ localS H o comp.1 s), q ∈ factorQ H f →
      ((ρs H o comp s ⟨q, hq⟩ : GL (Fin (aOf comp s)) (KOf comp p s)) :
          Matrix (Fin (aOf comp s)) (Fin (aOf comp s)) (KOf comp p s)) * P =
        P * ((twistHom (σ : KOf comp p s₀ →+* KOf comp p s) δ (ρs H o comp s₀ ⟨q, hq₀⟩) :
          GL (Fin (aOf comp s₀)) (KOf comp p s)) :
            Matrix (Fin (aOf comp s₀)) (Fin (aOf comp s₀)) (KOf comp p s))

theorem rel_refl (f : FactorOut) (s₀ : ℕ) : Rel (H := H) (o := o) (comp := comp) f s₀ s₀ := by
  refine ⟨RingEquiv.refl _, false, 1, 1, Matrix.mul_one _, Matrix.mul_one _,
    fun q hq₀ hq _ => ?_⟩
  rw [Matrix.mul_one, Matrix.one_mul, twistHom_val']
  rfl

include hS hcomp in
/-- **A relation followed by a link of item 4 is a relation** (`thm:large-component`). -/
theorem rel_step (t : Fin (selK H o comp Cs)) {s₀ : ℕ} (hs₀ : s₀ ∈ (selF H o comp Cs t).1)
    {ln : LinkOut} (hln : LinkSpec H o comp.1 comp.2.2.2.1 (selF H o comp Cs t) ln)
    (hrel : Rel (H := H) (o := o) (comp := comp) (selF H o comp Cs t) s₀ ln.1) :
    Rel (H := H) (o := o) (comp := comp) (selF H o comp Cs t) s₀ ln.2.1 := by
  obtain ⟨s, s', θ', dual, Tm⟩ := ln
  simp only at hrel ⊢
  obtain ⟨hs, hs', sg, w, poly, a, ξ, nat, sg', w', poly', a', ξ', nat', hl, hl', hc, hc', hroot,
    hσb, hTb, hlink⟩ := hln
  obtain ⟨rfl, rfl, rfl, rfl⟩ := coords_eq comp hc
  obtain ⟨rfl, rfl, rfl, rfl⟩ := coords_eq comp hc'
  obtain ⟨rfl, rfl⟩ := loc_eq comp hl
  obtain ⟨rfl, rfl⟩ := loc_eq comp hl'
  have hρ := natRep_sel Cs hS hcomp t hs
  have hρ' := natRep_sel Cs hS hcomp t hs'
  have hx := (xs_sel Cs hcomp t hs).1
  have hx' := (xs_sel Cs hcomp t hs').1
  have : Fact (Irreducible (coordField p (polyOf comp s')).toPoly) := ⟨hρ'.valid.irreducible⟩
  set σL := AdjoinRoot.lift (algebraMap (ZMod p) (coordField p (polyOf comp s')).K)
    ((coordField p (polyOf comp s')).dec θ') hroot with hσL
  set T := decMat (coordField p (polyOf comp s')).dec (aOf comp s') (aOf comp s) Tm with hT
  obtain ⟨T', hTT', hT'T⟩ := exists_inv_of_bijective hTb
  obtain ⟨σ₁, δ₁, P₁, S₁, hPS, hSP, h₁⟩ := hrel
  have himg := fun s (hs : s ∈ (selF H o comp Cs t).1) =>
    (hcomp.item2.image _ (selF_mem Cs t).1 s hs)
  have hle : ∀ s ∈ (selF H o comp Cs t).1,
      factorQ H (selF H o comp Cs t) ≤ localS H o comp.1 s := fun s hs => himg s hs ▸ le_sup_left
  set ι := factorQ H (selF H o comp Cs t)
  have h₂ : ∀ q : ι, ((ρs H o comp s' ⟨q, hle s' hs' q.2⟩ : GL _ _) : Matrix _ _ _) * T =
      T * ((twistHom σL dual (ρs H o comp s ⟨q, hle s hs q.2⟩) : GL _ _) : Matrix _ _ _) := by
    intro q
    rw [twistHom_val]
    exact hlink (xs H o comp s) hx (xs H o comp s') hx' q (hle s hs q.2) (hle s' hs' q.2) q.2 _ _
      (hρ.spec hx _) (hρ'.spec hx' _)
  obtain ⟨P₂, S₂, hPS₂, hSP₂, h₃⟩ := chain_step
    (fun q : ι => ρs H o comp s₀ ⟨q, hle s₀ hs₀ q.2⟩) (fun q : ι => ρs H o comp s ⟨q, hle s hs q.2⟩)
    (fun q : ι => ρs H o comp s' ⟨q, hle s' hs' q.2⟩) (σ₁ : KOf comp p s₀ →+* KOf comp p s) δ₁
    hPS hSP (fun q => h₁ q _ _ q.2) σL dual hTT' hT'T h₂
  refine ⟨σ₁.trans (RingEquiv.ofBijective σL hσb), xor δ₁ dual, P₂, S₂, hPS₂, hSP₂,
    fun q hq₀ hq hqf => ?_⟩
  have e : ((σ₁.trans (RingEquiv.ofBijective σL hσb) : KOf comp p s₀ ≃+* KOf comp p s') :
      KOf comp p s₀ →+* KOf comp p s') = σL.comp (σ₁ : KOf comp p s₀ →+* KOf comp p s) :=
    RingHom.ext fun _ => rfl
  rw [e]
  exact h₃ ⟨q, hqf⟩

include hS hcomp in
/-- **The chain of links**: every block of the support of a selected factor is related to its
first block. -/
theorem rel_chain (t : Fin (selK H o comp Cs)) :
    ∀ j (hj : j < (selF H o comp Cs t).1.length),
      Rel (H := H) (o := o) (comp := comp) (selF H o comp Cs t) (s0 H o comp Cs t)
        (selF H o comp Cs t).1[j]
  | 0, hj => by
    have h0 : (selF H o comp Cs t).1[0] = s0 H o comp Cs t := by
      unfold s0
      obtain ⟨x, xs, h⟩ := List.exists_cons_of_ne_nil
        (hcomp.item2.support _ (selF_mem Cs t).1).1
      simp [h]
    rw [h0]
    exact rel_refl _ _
  | j + 1, hj => by
    obtain ⟨ln, -, h1, h2, hln⟩ := hcomp.item4_links.1 _ (selF_mem Cs t).1 (selF_mem Cs t).2 j hj
    have hrel := rel_chain t j (by omega)
    rw [← h1] at hrel
    have := rel_step Cs hS hcomp t (s0_mem Cs hcomp t) hln hrel
    rwa [h2] at this

/-- The elements of `Ŝ_{s₀} ∩ Ŝ_s` satisfying a relation, a subgroup. -/
def relSub (s₀ s : ℕ) (σ : KOf comp p s₀ →+* KOf comp p s) (δ : Bool)
    (P : Matrix (Fin (aOf comp s)) (Fin (aOf comp s₀)) (KOf comp p s)) :
    Subgroup (GLin (ZMod p) (Vec p d)) where
  carrier := {g | ∃ (h₀ : g ∈ localS H o comp.1 s₀) (h : g ∈ localS H o comp.1 s),
    ((ρs H o comp s ⟨g, h⟩ : GL (Fin (aOf comp s)) (KOf comp p s)) :
        Matrix (Fin (aOf comp s)) (Fin (aOf comp s)) (KOf comp p s)) * P =
      P * ((twistHom σ δ (ρs H o comp s₀ ⟨g, h₀⟩) : GL (Fin (aOf comp s₀)) (KOf comp p s)) :
        Matrix (Fin (aOf comp s₀)) (Fin (aOf comp s₀)) (KOf comp p s))}
  one_mem' := by
    refine ⟨Subgroup.one_mem _, Subgroup.one_mem _, ?_⟩
    have e₀ : (⟨1, Subgroup.one_mem _⟩ : localS H o comp.1 s₀) = 1 := rfl
    have e : (⟨1, Subgroup.one_mem _⟩ : localS H o comp.1 s) = 1 := rfl
    rw [e₀, e, map_one, map_one, map_one, Units.val_one, Units.val_one, Matrix.one_mul,
      Matrix.mul_one]
  mul_mem' := by
    rintro g h ⟨hg₀, hg, hrg⟩ ⟨hh₀, hh, hrh⟩
    refine ⟨Subgroup.mul_mem _ hg₀ hh₀, Subgroup.mul_mem _ hg hh, ?_⟩
    have e₀ : (⟨g * h, Subgroup.mul_mem _ hg₀ hh₀⟩ : localS H o comp.1 s₀) = ⟨g, hg₀⟩ * ⟨h, hh₀⟩ :=
      rfl
    have e : (⟨g * h, Subgroup.mul_mem _ hg hh⟩ : localS H o comp.1 s) = ⟨g, hg⟩ * ⟨h, hh⟩ := rfl
    rw [e₀, e, map_mul, map_mul, map_mul, Units.val_mul, Units.val_mul, Matrix.mul_assoc, hrh,
      ← Matrix.mul_assoc, hrg, Matrix.mul_assoc]
  inv_mem' := by
    rintro g ⟨hg₀, hg, hrg⟩
    refine ⟨Subgroup.inv_mem _ hg₀, Subgroup.inv_mem _ hg, ?_⟩
    have e₀ : (⟨g⁻¹, Subgroup.inv_mem _ hg₀⟩ : localS H o comp.1 s₀) = (⟨g, hg₀⟩)⁻¹ := rfl
    have e : (⟨g⁻¹, Subgroup.inv_mem _ hg⟩ : localS H o comp.1 s) = (⟨g, hg⟩)⁻¹ := rfl
    rw [e₀, e, map_inv, map_inv, map_inv]
    set A := ρs H o comp s ⟨g, hg⟩
    set B := twistHom σ δ (ρs H o comp s₀ ⟨g, hg₀⟩)
    calc ((A⁻¹ : GL (Fin (aOf comp s)) (KOf comp p s)) :
          Matrix (Fin (aOf comp s)) (Fin (aOf comp s)) (KOf comp p s)) * P
        = ((A⁻¹ : GL (Fin (aOf comp s)) (KOf comp p s)) :
            Matrix (Fin (aOf comp s)) (Fin (aOf comp s)) (KOf comp p s)) * P *
          (B : Matrix (Fin (aOf comp s₀)) (Fin (aOf comp s₀)) (KOf comp p s)) *
          ((B⁻¹ : GL (Fin (aOf comp s₀)) (KOf comp p s)) :
            Matrix (Fin (aOf comp s₀)) (Fin (aOf comp s₀)) (KOf comp p s)) := by
          rw [Matrix.mul_assoc _ (B : Matrix (Fin (aOf comp s₀)) (Fin (aOf comp s₀)) (KOf comp p s)),
            ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = P * ((B⁻¹ : GL (Fin (aOf comp s₀)) (KOf comp p s)) :
            Matrix (Fin (aOf comp s₀)) (Fin (aOf comp s₀)) (KOf comp p s)) := by
          rw [Matrix.mul_assoc _ P, ← hrg, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_mul]

include hS hcomp in
/-- An element of a block kernel in both blocks satisfies every relation. -/
theorem mem_relSub_of_ker {s₀ s : ℕ} (t : Fin (selK H o comp Cs))
    (hs₀ : s₀ ∈ (selF H o comp Cs t).1) (hs : s ∈ (selF H o comp Cs t).1)
    (σ : KOf comp p s₀ →+* KOf comp p s) (δ : Bool)
    (P : Matrix (Fin (aOf comp s)) (Fin (aOf comp s₀)) (KOf comp p s)) {g : GLin (ZMod p) (Vec p d)}
    (hg₀ : g ∈ blockKer H (FlagOut.L p d o s₀) (FlagOut.U p d o s₀))
    (hg : g ∈ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) :
    g ∈ relSub (H := H) (o := o) (comp := comp) s₀ s σ δ P := by
  have hl₀ := selF_lt Cs hcomp t hs₀
  have hl := selF_lt Cs hcomp t hs
  have hk₀ := (localS_blockKer H o hS c₀ comp.1 s₀ hl₀ (hcomp.item1 s₀ hl₀)).1
  have hk := (localS_blockKer H o hS c₀ comp.1 s hl (hcomp.item1 s hl)).1
  refine ⟨hk₀ hg₀, hk hg, ?_⟩
  rw [((natRep_sel Cs hS hcomp t hs).ker _).2 hg, ((natRep_sel Cs hS hcomp t hs₀).ker _).2 hg₀,
    map_one, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one]

include hS hcomp in
/-- **The relation of a block to the first block of its factor holds on all of `D`**
(`transport:joint-core`): the other selected factors and `O_p(H)` act trivially on both blocks. -/
theorem chain_rel (t : Fin (selK H o comp Cs)) {s : ℕ} (hs : s ∈ (selF H o comp Cs t).1) :
    ∃ (σ : KOf comp p (s0 H o comp Cs t) ≃+* KOf comp p s) (δ : Bool)
      (P : Matrix (Fin (aOf comp s)) (Fin (aOf comp (s0 H o comp Cs t))) (KOf comp p s))
      (S : Matrix (Fin (aOf comp (s0 H o comp Cs t))) (Fin (aOf comp s)) (KOf comp p s)),
      P * S = 1 ∧ S * P = 1 ∧
      ∀ g : selD H comp, ((ρD H o comp s g : GL (Fin (aOf comp s)) (KOf comp p s)) :
          Matrix (Fin (aOf comp s)) (Fin (aOf comp s)) (KOf comp p s)) * P =
        P * ((twistHom (σ : KOf comp p (s0 H o comp Cs t) →+* KOf comp p s) δ
          (ρD H o comp (s0 H o comp Cs t) g) : GL _ (KOf comp p s)) :
            Matrix (Fin (aOf comp (s0 H o comp Cs t))) (Fin (aOf comp (s0 H o comp Cs t)))
              (KOf comp p s)) := by
  obtain ⟨j, hj, hjs⟩ := List.mem_iff_getElem.1 hs
  have hrel0 := rel_chain Cs hS hcomp t j hj
  rw [hjs] at hrel0
  obtain ⟨σ, δ, P, S, hPS, hSP, hrel⟩ := hrel0
  refine ⟨σ, δ, P, S, hPS, hSP, ?_⟩
  have hs₀ : s0 H o comp Cs t ∈ (selF H o comp Cs t).1 := s0_mem Cs hcomp t
  have hl₀ := selF_lt Cs hcomp t hs₀
  have hl := selF_lt Cs hcomp t hs
  have hDR : selD H comp ≤ relSub (H := H) (o := o) (comp := comp) (s0 H o comp Cs t) s σ δ P := by
    rw [selD_eq Cs hcomp]
    refine sup_le (fun g hg => mem_relSub_of_ker Cs hS hcomp t hs₀ hs _ _ _
        (flag_opc_le_blockKer H o hS _ hl₀ hg) (flag_opc_le_blockKer H o hS s hl hg))
      (iSup₂_le fun f hf => iSup_le fun hsel => ?_)
    intro g hg
    by_cases hft : f = selF H o comp Cs t
    · have himg₀ := hcomp.item2.image _ hf _ (hft ▸ hs₀)
      have himg := hcomp.item2.image _ hf s (hft ▸ hs)
      have h₀ : g ∈ localS H o comp.1 (s0 H o comp Cs t) := himg₀ ▸ Subgroup.mem_sup_left hg
      have h₁ : g ∈ localS H o comp.1 s := himg ▸ Subgroup.mem_sup_left hg
      exact ⟨h₀, h₁, hrel g h₀ h₁ (hft ▸ hg)⟩
    · have hn₀ := fac_disjoint Cs hcomp (selF_mem Cs t).1 hf (Ne.symm hft) hs₀
      have hn := fac_disjoint Cs hcomp (selF_mem Cs t).1 hf (Ne.symm hft) hs
      have k₀ := not_not.1 (mt (hcomp.item2.supp f hf _ hl₀).2 hn₀)
      have k := not_not.1 (mt (hcomp.item2.supp f hf s hl).2 hn)
      exact mem_relSub_of_ker Cs hS hcomp t hs₀ hs _ _ _ (k₀ hg) (k hg)
  intro g
  obtain ⟨h₀, h₁, hr⟩ := hDR g.2
  rw [ρD_eq H o comp (selD_le_localS Cs hS hcomp hl), ρD_eq H o comp (selD_le_localS Cs hS hcomp hl₀)]
  exact hr

end Facts

end

end GroupIso.Deg2.R2bStruct
