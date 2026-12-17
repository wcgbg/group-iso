import GroupIso.MatrixGroup.Components
import GroupIso.Cited.Structural.GMP17
import GroupIso.Cited.Structural.Wil09

/-!
# Step 3: alternating-dominant actions

`sec:matrix-alternating-dominant` (Step 3, with `thm:alternating-dominant-actions` at `thm:alternating-dominant-actions`), proof
`thm:alternating-dominant-actions`, and `app:matrix-alternating-realization`, proof
`app:matrix-alternating-realization`. A nonzero intertwiner between the simple modules gives the required isomorphism by Schur’s lemma (`app:matrix-alternating-realization`).

The auxiliary space `A = F_p^a ⊗ M`, `M = F_p^m`, is modelled as `Fin a → Fin m → F_p`
(`Tens`). The element `perm(π) ⊗ μ` acts by `Y ↦ (j ↦ μ (Y (π⁻¹ j)))` (`permTens`). The
subspace `P_aug ⊗ M` consists of the `Y` with `Σ_j Y j k = 0` for all `k`, and
`(P_aug ∩ F_p 1) ⊗ M` of those that are moreover constant in `j`.

* `DeletedPresentation`: an equivariant presentation of a block `U/L` as the quotient
  `(P_aug ⊗ M)/((P_aug ∩ F_p1) ⊗ M)` (`thm:alternating-dominant-actions`, `app:matrix-alternating-realization`).
* `app_matrix_alternating_realization` (algorithmic; stated and proved in
  `GroupIso.MatrixGroup.AltReal.Main`) and
  `app_matrix_alternating_realization_dim` (proved): the dimension bound
  `a·m ≤ (4/3)·(a-2)·m` for `a ≥ 8` (`app:matrix-alternating-realization`).
* `app_matrix_alternating_realization_perm` (proved from [Wil09, Thm 2.3]): an action by
  automorphisms of `Alt_n`, `n ≥ 7`, is induced by a homomorphism `h ↦ π_h` into `Sym_n`
  (`app:matrix-alternating-realization`).
* `thm_alternating_dominant_actions` (algorithmic): its statement uses `AltDomInst`,
  `AltDomSpec` and `encAltDomOut` defined here; it is stated and reduced in
  `GroupIso.MatrixGroup.AltDom.Main`.
* `thm_alternating_dominant_actions_sections` (proved): the section bound for the joint
  auxiliary image from bounds on the axis permutation image and on the kernel, through the
  extension observation (`thm:alternating-dominant-actions`); `sectionBound_of_card_le` (proved):
  bounded images (`thm:alternating-dominant-actions`).
* `perm_simpleSection_lt`, `sectionBound_perm` (proved from [GMP17, Prop 6.1]): nonalternating
  simple sections of `Sym(t)` have order less than `3^t` (`thm:large-component`, `thm:alternating-dominant-actions`).
-/

namespace GroupIso.MatrixGroup

open Turing.MultiTapeTM Matrix

/-- The auxiliary space `F_p^a ⊗ F_p^m`. -/
abbrev Tens (p a m : ℕ) := Fin a → Fin m → ZMod p

/-- The action of `perm(π) ⊗ μ` on `F_p^a ⊗ F_p^m`. -/
def permTens {p a m : ℕ} (π : Equiv.Perm (Fin a)) (μ : Matrix (Fin m) (Fin m) (ZMod p))
    (Y : Tens p a m) : Tens p a m :=
  fun j => μ *ᵥ Y (π.symm j)

/-- `Y ∈ P_aug ⊗ M`. -/
def InAug {p a m : ℕ} (Y : Tens p a m) : Prop := ∀ k, ∑ j, Y j k = 0

/-- `Y ∈ (F_p 1) ⊗ M`: constant along the letters. -/
def IsConstT {p a m : ℕ} (Y : Tens p a m) : Prop := ∀ k j j', Y j k = Y j' k

/-- Flatten `F_p^a ⊗ F_p^m` to `F_p^{am}`. -/
def flattenT {p a m : ℕ} (Y : Tens p a m) : Fin (a * m) → ZMod p :=
  fun i => Y (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- **An equivariant deleted presentation** of the block `U/L` under `A`: `ε` maps
`P_aug ⊗ M` into `U`, onto `U/L`, with kernel `(P_aug ∩ F_p 1) ⊗ M` modulo `L`, and intertwines
`perm(π_h) ⊗ μ_h` with `h` modulo `L` (`thm:alternating-dominant-actions`, `app:matrix-alternating-realization`). -/
structure DeletedPresentation {p d : ℕ} (L U : Submodule (ZMod p) (Vec p d))
    (A : Subgroup (GLin (ZMod p) (Vec p d))) (a m : ℕ) (ε : Tens p a m →ₗ[ZMod p] Vec p d)
    (π : A →* Equiv.Perm (Fin a)) (μ : A →* Matrix (Fin m) (Fin m) (ZMod p)) : Prop where
  maps : ∀ Y, InAug Y → ε Y ∈ U
  onto : ∀ u ∈ U, ∃ Y, InAug Y ∧ u - ε Y ∈ L
  ker : ∀ Y, InAug Y → (ε Y ∈ L ↔ IsConstT Y)
  equiv : ∀ (h : A) (Y : Tens p a m), InAug Y →
    ((h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (ε Y) -
      ε (permTens (π h) (μ h) Y) ∈ L

/-- The linear map `F_p^a ⊗ F_p^m → F_p^d` of a listed `d × am` matrix. -/
noncomputable def tensLin (p d a m : ℕ) (E : FMat) : Tens p a m →ₗ[ZMod p] Vec p d where
  toFun Y := decMat (decFp p) d (a * m) E *ᵥ flattenT Y
  map_add' Y Z := by
    rw [← Matrix.mulVec_add]; rfl
  map_smul' c Y := by
    rw [RingHom.id_apply, ← Matrix.mulVec_smul]; rfl

/-- A homomorphism from a matrix group takes the listed values on the listed generators. -/
def HomOnMats {p d : ℕ} {M : Type*} [Monoid M] {A : Subgroup (GLin (ZMod p) (Vec p d))}
    (gens : List FMat) (vals : List M) (φ : A →* M) : Prop :=
  ∀ j (hj : j < gens.length) (g : A),
    ((g : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d gens[j] →
    φ g = vals.getD j 1

/-- Decode a list of permutations of `Fin a` (the identity on malformed entries). -/
noncomputable def decPerm (a : ℕ) (l : List ℕ) : Equiv.Perm (Fin a) := by
  classical
  exact if h : ∃ σ, PermRep a l σ then h.choose else 1

/-- Decode an `m × m` matrix over `F_p`. -/
noncomputable def decMatP (p m : ℕ) (M : FMat) : Matrix (Fin m) (Fin m) (ZMod p) :=
  decMat (decFp p) m m M

/-! ## `app:matrix-alternating-realization` -/

/-- `S` acts faithfully on `F_p^d` as a direct sum of `m` copies of the fully deleted
permutation module of `Alt_a`: `W ≅ U_a ⊗ F_p^m` as `S`-modules, through an isomorphism
`S ≅ Alt_a`. -/
def IsDeletedSum {p d : ℕ} (S : Subgroup (GLin (ZMod p) (Vec p d))) (a : ℕ) : Prop :=
  ∃ (m : ℕ) (ι : S ≃* alternatingGroup (Fin a)) (ε : Tens p a m →ₗ[ZMod p] Vec p d),
    DeletedPresentation ⊥ ⊤ S a m ε ((alternatingGroup (Fin a)).subtype.comp ι.toMonoidHom) 1

/-- The input of `app:matrix-alternating-realization`: `P ≤ GL(d, p)` and generators of `S`. -/
abbrev AltRealInst := HomogInst

/-- Validity (`app:matrix-alternating-realization`): `S ⊴ P` is quasisimple, its faithful action on `W` is a direct
sum of copies of `U_a` with `a ≥ 8`, and `[P : S] ≤ p^{5 dim W}`. -/
def AltRealValid (J : AltRealInst) : Prop :=
  J.base.Valid ∧ LiftsOK J.base.p J.base.d J.base.H J.S ∧
    (J.Sg.subgroupOf J.base.H).Normal ∧ IsQuasisimple J.Sg ∧
    (∃ a, 8 ≤ a ∧ IsDeletedSum J.Sg a) ∧
    J.Sg.relIndex J.base.H ≤ J.base.p ^ (5 * J.base.d)

/-- The output of `app:matrix-alternating-realization`: `a`, `m`, the letter permutations of the
generators of `S`, the matrix of `ε : F_p^a ⊗ M → W`, and `π_h`, `μ_h` for the generators of
`P`. -/
abbrev AltRealOut : Type := ℕ × ℕ × List (List ℕ) × FMat × List (List ℕ) × List FMat

/-- The encoding of `AltRealOut`. -/
noncomputable abbrev encAltRealOut : AltRealOut ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList (encList encUnary))
    (encPair QTMTInst.encFMat (encPair (encList (encList encUnary))
      (encList QTMTInst.encFMat)))))

/-- **Specification of `app:matrix-alternating-realization`**: a faithful
letter action of `S` onto `Alt_a`; homomorphisms `h ↦ π_h ∈ Sym_a` and `h ↦ μ_h ∈ GL(M)` of `P`
with the listed values, `μ` trivial on `S` and `π` extending the letter action; the action
`perm(π_h) ⊗ μ_h` on `A = F_p^a ⊗ M` presents `W` as `(P_aug ⊗ M)/((P_aug ∩ F_p 1) ⊗ M)`
through `ε`; and `dim A ≤ (4/3) dim W`. -/
def AltRealSpec {p d : ℕ} (P S : Subgroup (GLin (ZMod p) (Vec p d))) (sgens pgens : List FMat)
    (out : AltRealOut) : Prop :=
  let a := out.1
  let m := out.2.1
  (∃ lt : S →* Equiv.Perm (Fin a), Function.Injective lt ∧ lt.range = alternatingGroup (Fin a) ∧
    HomOnMats sgens (out.2.2.1.map (decPerm a)) lt ∧
    ∃ (hSP : S ≤ P) (π : P →* Equiv.Perm (Fin a)) (μ : P →* Matrix (Fin m) (Fin m) (ZMod p)),
      HomOnMats pgens (out.2.2.2.2.1.map (decPerm a)) π ∧
      HomOnMats pgens (out.2.2.2.2.2.map (decMatP p m)) μ ∧
      (∀ s : S, μ (Subgroup.inclusion hSP s) = 1 ∧ π (Subgroup.inclusion hSP s) = lt s) ∧
      DeletedPresentation ⊥ ⊤ P a m (tensLin p d a m out.2.2.2.1) π μ) ∧
  3 * (a * m) ≤ 4 * d

-- `app_matrix_alternating_realization` (`app:matrix-alternating-realization`) is stated and proved in
-- `GroupIso.MatrixGroup.AltReal.Main` (moved there unchanged: its proof uses the algorithm of
-- `GroupIso.MatrixGroup.AltReal.Defs`, whose files import this module).

/-- **`app:matrix-alternating-realization`**, the dimension bound (`app:matrix-alternating-realization`): if
`dim U_a ≥ a - 2` and `a ≥ 8`, then `dim A = a m ≤ (a/(a-2)) dim W ≤ (4/3) dim W`, where
`dim W = m · dim U_a`. -/
theorem app_matrix_alternating_realization_dim (a m u : ℕ) (ha : 8 ≤ a) (hu : a - 2 ≤ u) :
    3 * (a * m) ≤ 4 * (u * m) := by
  have h1 : 3 * a ≤ 4 * u := by omega
  calc 3 * (a * m) = (3 * a) * m := by ring
    _ ≤ (4 * u) * m := Nat.mul_le_mul_right m h1
    _ = 4 * (u * m) := by ring

/-! ## `thm:alternating-dominant-actions` -/

/-- The data of one alternating block `W_s` in the output of
`thm:alternating-dominant-actions`: `a_s`, `m_s`, the matrix of `ε_s`, lifts generating
`Stab_H(U_s)`, and `π_h`, `μ_h` for those lifts. -/
abbrev AltBlockOut : Type := ℕ × ℕ × FMat × List FMat × List (List ℕ) × List FMat

/-- The output of `thm:alternating-dominant-actions`:
1. lifts generating `Stab_H(U_s)` for each bounded or unselected classical block (the action
   `P_s` on `W_s`);
2. lifts generating `N_blk` with a permutation representation (degree and images) with kernel
   `C`: the regular action of `N_blk/C`;
3. the permutations of the blocks and of the factors `Q_I` induced by the generators of `H`;
4. the data of each alternating block;
5. the matrices of the generators of `H` on the assembled auxiliary space `⊕_s A_s` (alternating
   blocks in increasing order). -/
abbrev AltDomOut : Type :=
  List (List FMat) × (List FMat × ℕ × List (List ℕ)) × List (List ℕ) × List (List ℕ) ×
    List (Option AltBlockOut) × List FMat

/-- The encoding of `AltDomOut`. -/
noncomputable abbrev encAltDomOut : AltDomOut ↪ List Bool :=
  encPair (encList (encList QTMTInst.encFMat))
    (encPair (encPair (encList QTMTInst.encFMat) (encPair encUnary (encList (encList encUnary))))
      (encPair (encList (encList encUnary)) (encPair (encList (encList encUnary))
        (encPair (encList (encOption (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
          (encPair (encList QTMTInst.encFMat) (encPair (encList (encList encUnary))
            (encList QTMTInst.encFMat))))))))
          (encList QTMTInst.encFMat)))))

/-- The input of `thm:alternating-dominant-actions`: the instance and output of
`thm:large-component`. -/
structure AltDomInst where
  base : LargeCompInst
  comp : LargeCompOut

namespace AltDomInst

/-- Instances as tuples. -/
def equivTuple : AltDomInst ≃ LargeCompInst × LargeCompOut where
  toFun J := (J.base, J.comp)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : AltDomInst ↪ List Bool :=
  encOfEquiv equivTuple (encPair LargeCompInst.enc encLargeCompOut)

/-- Validity for the constants `c₀`, `C_*`: the data of `thm:large-component` are correct (a
promise). -/
def Valid (c₀ C_star : ℕ) (J : AltDomInst) : Prop :=
  J.base.Valid ∧ LargeCompSpec J.base.base.H J.base.flag c₀ C_star J.comp

end AltDomInst

section AltDomSpec

variable {p d : ℕ} (H : Subgroup (GLin (ZMod p) (Vec p d))) (o : FlagOut)

/-- The local component of block `s` is alternating: `X_s` is a fully deleted permutation
module. -/
def IsAltLocal (loc : List LocalOut) (s : ℕ) : Prop :=
  ∃ sg w, loc.getD s none = some (sg, w) ∧
    ConstituentIs (FlagOut.L p d o s) (localS H o loc s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) w
      (fun ρ => ∃ m, IsFullyDeletedModule ρ m)

/-- The block `s` is listed in item 1: bounded, or classical with `|S_s/Z(S_s)| ≤ T_cl`. -/
def IsItem1Block (c₀ C_star : ℕ) (loc : List LocalOut) (s : ℕ) : Prop :=
  IsBoundedBlock H o c₀ s ∨
    (IsClassicalLocal H o loc s ∧ centralQuotCard (localS H o loc s)
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)) ≤ p ^ (C_star * d))

/-- `P_s = Stab/Ker` satisfies the section bound `T`. -/
def BlockSectionBound (s T : ℕ) : Prop :=
  ∃ _ : ((blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf
      (stabSub H (FlagOut.U p d o s))).Normal,
    SectionBound (stabSub H (FlagOut.U p d o s) ⧸
      (blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s)).subgroupOf
        (stabSub H (FlagOut.U p d o s))) T

/-- The offset of the auxiliary space of block `s` in `⊕ A_s`. -/
def altOffset (alt : List (Option AltBlockOut)) (s : ℕ) : ℕ :=
  ((alt.take s).map fun b => match b with | none => 0 | some b => b.1 * b.2.1).sum

/-- The total auxiliary dimension `Σ_s dim A_s`. -/
def altTotal (alt : List (Option AltBlockOut)) : ℕ := altOffset alt alt.length

/-- The embedding `A_s → ⊕ A_s` at the offset of block `s`. -/
noncomputable def altEmbed (alt : List (Option AltBlockOut)) (s : ℕ) {a m : ℕ} (Y : Tens p a m) :
    Fin (altTotal alt) → ZMod p :=
  fun i => if h : altOffset alt s ≤ i ∧ (i : ℕ) < altOffset alt s + a * m then
    flattenT Y ⟨i - altOffset alt s, by omega⟩ else 0

/-- **Specification of `thm:alternating-dominant-actions`**. -/
structure AltDomSpec (c₀ C_star : ℕ) (comp : LargeCompOut) (gens : List FMat)
    (out : AltDomOut) : Prop where
  /-- Item 1: the bounded and unselected classical block actions `P_s`. -/
  item1_blocks : out.1.length = FlagOut.t o ∧ ∀ s < FlagOut.t o,
    (IsItem1Block H o c₀ C_star comp.1 s →
      LiftsOK p d H (out.1.getD s []) ∧
      matGroup p d (out.1.getD s []) ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) =
        stabSub H (FlagOut.U p d o s)) ∧
    (¬ IsItem1Block H o c₀ C_star comp.1 s → out.1.getD s [] = [])
  /-- Item 1: the regular action of `N_blk/C`. -/
  item1_quot : LiftsOK p d H out.2.1.1 ∧ matGroup p d out.2.1.1 ⊔ opc H = nblk p d H o ∧
    ∃ φ : nblk p d H o →* Equiv.Perm (Fin out.2.1.2.1),
      HomOnMats out.2.1.1 (out.2.1.2.2.map (decPerm out.2.1.2.1)) φ ∧
      φ.ker = (centralC H comp.2.1).subgroupOf (nblk p d H o)
  /-- Item 1: the permutation actions on the blocks and on the factors. -/
  item1_perms : out.2.2.1.length = gens.length ∧ out.2.2.2.1.length = gens.length ∧
    ∀ j (hj : j < gens.length) (h : GLin (ZMod p) (Vec p d)), h ∈ H →
      (h : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d gens[j] →
      (PermRep (FlagOut.t o) (out.2.2.1.getD j []) (decPerm (FlagOut.t o) (out.2.2.1.getD j [])) ∧
        ∀ s : Fin (FlagOut.t o), (FlagOut.U p d o s).map (h : Vec p d →ₗ[ZMod p] Vec p d) =
          FlagOut.U p d o (decPerm (FlagOut.t o) (out.2.2.1.getD j []) s)) ∧
      (PermRep comp.2.1.length (out.2.2.2.1.getD j [])
          (decPerm comp.2.1.length (out.2.2.2.1.getD j [])) ∧
        ∀ i : Fin comp.2.1.length, (factorQ H comp.2.1[i]).map (MulAut.conj h).toMonoidHom =
          factorQ H (comp.2.1[decPerm comp.2.1.length (out.2.2.2.1.getD j []) i]))
  /-- Item 2: the alternating blocks and their presentations. -/
  item2_blocks : out.2.2.2.2.1.length = FlagOut.t o ∧ ∀ s < FlagOut.t o,
    (IsAltLocal H o comp.1 s ↔ (out.2.2.2.2.1.getD s none).isSome) ∧
    ∀ b, out.2.2.2.2.1.getD s none = some b →
      LiftsOK p d H b.2.2.2.1 ∧
      matGroup p d b.2.2.2.1 ⊔ blockKer H (FlagOut.L p d o s) (FlagOut.U p d o s) =
        stabSub H (FlagOut.U p d o s) ∧
      ∃ (π : stabSub H (FlagOut.U p d o s) →* Equiv.Perm (Fin b.1))
        (μ : stabSub H (FlagOut.U p d o s) →* Matrix (Fin b.2.1) (Fin b.2.1) (ZMod p)),
        HomOnMats b.2.2.2.1 (b.2.2.2.2.1.map (decPerm b.1)) π ∧
        HomOnMats b.2.2.2.1 (b.2.2.2.2.2.map (decMatP p b.2.1)) μ ∧
        (∀ q : stabSub H (FlagOut.U p d o s), (q : GLin (ZMod p) (Vec p d)) ∈
          localS H o comp.1 s → μ q = 1) ∧
        Nat.card (MonoidHom.mrange μ) ≤ p ^ (5 * FlagOut.dim p d o s) ∧
        SectionBound (π.prod μ.toHomUnits).range (p ^ (C_star * d)) ∧
        DeletedPresentation (FlagOut.L p d o s) (FlagOut.U p d o s)
          (stabSub H (FlagOut.U p d o s)) b.1 b.2.1 (tensLin p d b.1 b.2.1 b.2.2.1) π μ
  /-- Item 2: the presentations assemble into an `H`-equivariant presentation on `⊕ A_s`, by
  matrices permuting the axes `F_p e_j ⊗ M_s`. -/
  item2_assembled : out.2.2.2.2.2.length = gens.length ∧
    ∃ R : H →* Matrix (Fin (altTotal out.2.2.2.2.1)) (Fin (altTotal out.2.2.2.2.1)) (ZMod p),
      HomOnMats gens (out.2.2.2.2.2.map (decMat (decFp p) (altTotal out.2.2.2.2.1)
        (altTotal out.2.2.2.2.1))) R ∧
      ∀ (h : H) (s s' : ℕ) (b b' : AltBlockOut),
        out.2.2.2.2.1.getD s none = some b → out.2.2.2.2.1.getD s' none = some b' →
        (FlagOut.U p d o s).map ((h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) =
          FlagOut.U p d o s' →
        ∃ σ : Fin b.1 → Fin b'.1, ∀ Y : Tens p b.1 b.2.1, ∃ Y' : Tens p b'.1 b'.2.1,
          R h *ᵥ altEmbed out.2.2.2.2.1 s Y = altEmbed out.2.2.2.2.1 s' Y' ∧
          (∀ j, (∀ j₀, j₀ ≠ j → Y j₀ = 0) → ∀ j₀, j₀ ≠ σ j → Y' j₀ = 0) ∧
          (InAug Y → InAug Y' ∧
            ((h : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
              (tensLin p d b.1 b.2.1 b.2.2.1 Y) - tensLin p d b'.1 b'.2.1 b'.2.2.1 Y' ∈
                FlagOut.L p d o s')
  /-- The section bound: every nonalternating simple section of the images in items 1–2 has
  order at most `T_cl = p^{C_* d}` (hence also for their subgroups and quotients, by
  `SectionBound.subgroup` and `SectionBound.quotient`). -/
  sections : (∀ s < FlagOut.t o, IsItem1Block H o c₀ C_star comp.1 s →
      BlockSectionBound H o s (p ^ (C_star * d))) ∧
    (∃ _ : ((centralC H comp.2.1).subgroupOf (nblk p d H o)).Normal,
      SectionBound (nblk p d H o ⧸ (centralC H comp.2.1).subgroupOf (nblk p d H o))
        (p ^ (C_star * d))) ∧
    (∀ (π : H →* Equiv.Perm (Fin (FlagOut.t o))),
      (∀ (h : H) (s : Fin (FlagOut.t o)), (FlagOut.U p d o s).map ((h : GLin (ZMod p) (Vec p d)) :
        Vec p d →ₗ[ZMod p] Vec p d) = FlagOut.U p d o (π h s : ℕ)) →
      SectionBound π.range (p ^ (C_star * d))) ∧
    (∀ (π : H →* Equiv.Perm (Fin comp.2.1.length)),
      (∀ (h : H) (i : Fin comp.2.1.length), (factorQ H comp.2.1[i]).map
        (MulAut.conj (h : GLin (ZMod p) (Vec p d))).toMonoidHom = factorQ H comp.2.1[π h i]) →
      SectionBound π.range (p ^ (C_star * d))) ∧
    (∀ R : H →* Matrix (Fin (altTotal out.2.2.2.2.1)) (Fin (altTotal out.2.2.2.2.1)) (ZMod p),
      HomOnMats gens (out.2.2.2.2.2.map (decMat (decFp p) (altTotal out.2.2.2.2.1)
        (altTotal out.2.2.2.2.1))) R →
      SectionBound R.toHomUnits.range (p ^ (C_star * d)))
  /-- The auxiliary dimension bound `Σ_s dim A_s ≤ 4d/3`. -/
  dim : 3 * altTotal out.2.2.2.2.1 ≤ 4 * d

end AltDomSpec

-- `thm_alternating_dominant_actions` (`thm:alternating-dominant-actions`) is stated and reduced in
-- `GroupIso.MatrixGroup.AltDom.Main` (moved there unchanged: its proof uses the large-component
-- files, which import this module).

/-- **`thm:alternating-dominant-actions`**, the section bound for a joint image (`thm:alternating-dominant-actions`). If a group `Γ` (the joint auxiliary image) maps to a permutation group (its action
on the axes) with kernel `N`, and both `N` and the permutation image satisfy the section bound
`T`, then so does `Γ`. This is the extension observation; the axis kernel embeds in the product
of the multiplicity images, whose order is at most `p^{5d}`. -/
theorem thm_alternating_dominant_actions_sections {Γ Λ : Type*} [Group Γ] [Group Λ] {T : ℕ}
    (f : Γ →* Λ) (hN : SectionBound f.ker T) (hR : SectionBound f.range T) :
    SectionBound Γ T :=
  SectionBound.extension f.ker hN
    (hR.congr (QuotientGroup.quotientKerEquivRange f).symm)

/-- A group of order at most `T` satisfies the section bound `T` (used for the bounded images,
`thm:alternating-dominant-actions`). -/
theorem sectionBound_of_card_le {G : Type*} [Group G] [Finite G] {T : ℕ} (h : Nat.card G ≤ T) :
    SectionBound G T := by
  intro J N _ _ _
  calc Nat.card (J ⧸ N) ≤ Nat.card J := Nat.card_le_card_of_surjective _
        (QuotientGroup.mk'_surjective N)
    _ ≤ Nat.card G := Subgroup.card_le_card_group J
    _ ≤ T := h


/-! ## Consequences of the cited results -/

/-- Every nonalternating simple section of `Sym(t)` has order less than `3^t` (`thm:large-component`, `thm:alternating-dominant-actions`), from [GMP17, Prop 6.1]: its order is at most
`24^{(t-1)/3} ≤ 3^{t-1}`. -/
theorem perm_simpleSection_lt (t : ℕ) (J : Subgroup (Equiv.Perm (Fin t))) (N : Subgroup J)
    [N.Normal] (hs : IsSimpleGroup (J ⧸ N)) (hna : IsNonalternating (J ⧸ N)) :
    Nat.card (J ⧸ N) < 3 ^ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exfalso
    have h1 : 1 < Nat.card (J ⧸ N) := Finite.one_lt_card_iff_nontrivial.2 hs.toNontrivial
    have h2 : Nat.card (J ⧸ N) ≤ Nat.card J :=
      Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective N)
    have h3 : Nat.card J ≤ Nat.card (Equiv.Perm (Fin 0)) := Subgroup.card_le_card_group J
    have h4 : Nat.card (Equiv.Perm (Fin 0)) ≤ 1 :=
      Nat.card_unique.le
    omega
  · have hb := GroupIso.Cited.gmp17_simpleSection_bound t ht J N hs hna
    have h24 : (24 : ℝ) ^ (((t : ℝ) - 1) / 3) ≤ (27 : ℝ) ^ (((t : ℝ) - 1) / 3) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num)
        (div_nonneg (sub_nonneg.2 (by exact_mod_cast ht)) (by norm_num))
    have h27 : (27 : ℝ) ^ (((t : ℝ) - 1) / 3) = (3 : ℝ) ^ (t - 1) := by
      rw [show (27 : ℝ) = (3 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num),
        show ((3 : ℕ) : ℝ) * (((t : ℝ) - 1) / 3) = ((t - 1 : ℕ) : ℝ) by
          rw [Nat.cast_sub ht]; push_cast; ring,
        Real.rpow_natCast]
    have hlt : (3 : ℝ) ^ (t - 1) < (3 : ℝ) ^ t :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have : (Nat.card (J ⧸ N) : ℝ) < ((3 ^ t : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this

/-- The section bound for permutation groups of degree `t`: `T = 3^t` (`thm:alternating-dominant-actions`). -/
theorem sectionBound_perm (t : ℕ) : SectionBound (Equiv.Perm (Fin t)) (3 ^ t) :=
  fun J N _ hs hna => (perm_simpleSection_lt t J N hs hna).le

/-- **`app:matrix-alternating-realization`**, the letter permutations (`app:matrix-alternating-realization`):
for `n ≥ 7`, an action `c` of a group `P` by automorphisms of `Alt_n` is induced by a unique
family of permutations, and this family is a homomorphism `h ↦ π_h` (`π_{hh'} = π_h π_{h'}` by
uniqueness), from [Wil09, Thm 2.3]. -/
theorem app_matrix_alternating_realization_perm {P : Type*} [Group P] (n : ℕ) (hn : 7 ≤ n)
    (c : P →* MulAut (alternatingGroup (Fin n))) :
    ∃ π : P →* Equiv.Perm (Fin n), ∀ (h : P) (x : alternatingGroup (Fin n)),
      ((c h x : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) = π h * x * (π h)⁻¹ := by
  choose σ hσ using fun h => (GroupIso.Cited.wil09_aut_alternating n hn (c h)).exists
  have huniq : ∀ (h : P) (y₁ y₂ : Equiv.Perm (Fin n)),
      (∀ x : alternatingGroup (Fin n), ((c h x : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) =
        y₁ * x * y₁⁻¹) →
      (∀ x : alternatingGroup (Fin n), ((c h x : alternatingGroup (Fin n)) : Equiv.Perm (Fin n)) =
        y₂ * x * y₂⁻¹) → y₁ = y₂ :=
    fun h _ _ h1 h2 => (GroupIso.Cited.wil09_aut_alternating n hn (c h)).unique h1 h2
  refine ⟨{ toFun := σ, map_one' := ?_, map_mul' := ?_ }, hσ⟩
  · exact huniq 1 _ _ (hσ 1) (fun x => by simp)
  · intro g h
    refine huniq (g * h) _ _ (hσ (g * h)) (fun x => ?_)
    rw [map_mul, MulAut.mul_apply, hσ g, hσ h]
    group

end GroupIso.MatrixGroup
