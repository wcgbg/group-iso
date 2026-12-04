import GroupIso.ThreeTensor.TTI2.Deep.W21KerR.Copies
import GroupIso.MatrixGroup.LC.SelMain

/-!
# Good flags of the blocks and of the layers of the joint flag

`thm:large-component`, items 1 and 2 (`thm:large-component`), for a group `Γ` acting on `F_p^n`
through `ψ` with image `G`, with the output of `thm:group-1` (blocks `W_s = U_s/L_s`) and of
`thm:large-component` (local components `loc`, factors `fac`). The subgroups of `Γ` are the
preimages `O = ψ⁻¹(O_p(G))` and `Q_j = ψ⁻¹(Q_{I_j})`. This is the core of the proof of
`W20KerR.orig_blocks` (`tensor:restriction-c-r`).

* `cqNonalt_comap`: nonalternation of a central quotient descends from preimages.
* `block_goodFlag`: every block `U_s/L_s` has a good flag. `O_p` acts trivially on it; by
  `FactorSpec.supp` and the disjointness of supports at most one `Q_j` moves it, with `s` in its
  support; then `S_s = Q_j Ker_s` (`FactorSpec.image`). If `X_s` is a fully deleted module, the
  central quotient of `Q_j/O` is that of `S_s/Ker_s ≅ Alt_m`, alternating (one layer); if it is a
  natural module, the copies of `X_s` are natural layers (`copies_goodFlag`).
* `layer_goodFlag`: every layer `V_{i+1}/V_i` of the joint flag has a good flag, through the
  partial sums `V_i + Y_0 + ⋯ + Y_{k-1}` of its blocks (`goodFlag_sup`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W21KerR

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel Matrix Module

section Comap

variable {Γ X : Type*} [Group Γ] [Group X]

/-- **Nonalternation of the central quotient descends from preimages** along `φ : Γ → X` when
`A ≤ φ(Γ)`. -/
theorem cqNonalt_comap (φ : Γ →* X) {A N : Subgroup X} [hN : (N.subgroupOf A).Normal]
    (hA : A ≤ φ.range) (h : CQNonalt (A.comap φ) (N.comap φ)) : CQNonalt A N := by
  obtain ⟨hN', hna⟩ := h
  let ι : A.comap φ →* A := (φ.comp (A.comap φ).subtype).codRestrict A fun x => x.2
  let θ : A.comap φ →* A ⧸ N.subgroupOf A := (QuotientGroup.mk' (N.subgroupOf A)).comp ι
  have hθ : Function.Surjective θ := by
    intro z
    obtain ⟨⟨a, ha⟩, rfl⟩ := QuotientGroup.mk'_surjective _ z
    obtain ⟨x, hx⟩ := hA ha
    refine ⟨⟨x, show φ x ∈ A from hx ▸ ha⟩, ?_⟩
    simp only [θ, MonoidHom.comp_apply]
    congr 1
    exact Subtype.ext hx
  have hker : θ.ker = (N.comap φ).subgroupOf (A.comap φ) := by
    ext x
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_comap]
    simp only [θ, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf]
    rfl
  let e := (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective θ hθ)
  obtain ⟨e'⟩ := nonempty_centerQuot_congr e
  exact ⟨hN, fun k => ⟨fun e'' => (hna k).false (e'.trans e'')⟩⟩

end Comap

section Joint

variable {p n : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] (ψ : Γ →* GLin (ZMod p) (Vec p n))
  (G : Subgroup (GLin (ZMod p) (Vec p n))) (o : FlagOut) (c₀ : ℕ) (loc : List LocalOut)
  (fac : List FactorOut)

/-- The preimage `O = ψ⁻¹(O_p(G))`. -/
def OJ : Subgroup Γ := (opc G).comap ψ

/-- The preimages `Q_j = ψ⁻¹(Q_{I_j})` of the factors. -/
def QJ : Fin fac.length → Subgroup Γ := fun i => (factorQ G fac[i]).comap ψ

variable {ψ G o c₀ loc fac}

theorem glin_mem_of_map_eq {g : GLin (ZMod p) (Vec p n)} {W : Submodule (ZMod p) (Vec p n)}
    (h : W.map (g : Vec p n →ₗ[ZMod p] Vec p n) = W) {v : Vec p n} (hv : v ∈ W) :
    (g : Vec p n →ₗ[ZMod p] Vec p n) v ∈ W := by
  rw [← h]; exact Submodule.mem_map_of_mem hv

/-- The alternating case: the central quotient of `ψ⁻¹(Q)/ψ⁻¹(O_p)` is that of
`S/Ker ≅ Alt_m`. -/
theorem not_cqNonalt_block {Qf Op S Kr : Subgroup (GLin (ZMod p) (Vec p n))} (hQS : Qf ≤ S)
    (hOK : Op ≤ Kr) (hKS : Kr ≤ S) (himg : Qf ⊔ Kr = S) (hQ : IsQuasisimpleMod Qf Op)
    (hSq : IsQuasisimpleMod S Kr) [(Kr.subgroupOf S).Normal] {m : ℕ}
    (ι : S ⧸ Kr.subgroupOf S ≃* alternatingGroup (Fin m)) (hQr : Qf ≤ ψ.range) :
    ¬ CQNonalt (Qf.comap ψ) (Op.comap ψ) := by
  intro hc
  obtain ⟨-, hNq, -⟩ := id hQ
  have hc' : CQNonalt Qf Op := cqNonalt_comap ψ hQr hc
  have hiso := cqIso_of_sup hQS hOK hKS himg hQ hSq
  obtain ⟨-, _, hq⟩ := id hSq
  exact not_cqNonalt_of_alt hq ι (hiso.nonalt hc')

/-- The natural case: the natural matrices of `S/Ker` give `π : ψ⁻¹(Q) → GL(a, K)`. -/
theorem exists_pi_block {Qf S Kr : Subgroup (GLin (ZMod p) (Vec p n))}
    (hnorm : Qf ≤ Subgroup.normalizer (Kr : Subgroup _)) (himg : Qf ⊔ Kr = S)
    (hQr : Qf ≤ ψ.range) [(Kr.subgroupOf S).Normal] {X : Type*} [AddCommGroup X]
    [Module (ZMod p) X] (ρX : S ⧸ Kr.subgroupOf S →* (X →ₗ[ZMod p] X))
    (hcl : IsClassicalNatural 0 0 ρX) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod p) K) (a : ℕ)
      (e : X ≃ₗ[ZMod p] (Fin a → K)) (π : ↥(Qf.comap ψ) →* GL (Fin a) K),
      IsClassicalMatrixGroup 0 0 π.range ∧
      ∀ (q : ↥(Qf.comap ψ)) (hq : ψ q ∈ S) y,
        e (ρX (QuotientGroup.mk ⟨ψ q, hq⟩) (e.symm y)) =
          ((π q : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ y := by
  have hQS : Qf ≤ S := himg ▸ le_sup_left
  let φ : ↥(Qf.comap ψ) →* S ⧸ Kr.subgroupOf S :=
    (QuotientGroup.mk' _).comp ((ψ.comp (Qf.comap ψ).subtype).codRestrict S
      fun q => hQS q.2)
  have hφ : Function.Surjective φ := by
    intro z
    induction z using QuotientGroup.induction_on with | H y => ?_
    have hy : (y : GLin (ZMod p) (Vec p n)) ∈ ((Qf ⊔ Kr : Subgroup (GLin (ZMod p) (Vec p n))) :
        Set (GLin (ZMod p) (Vec p n))) := by
      rw [himg]; exact y.2
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm] at hy
    obtain ⟨f, hf, k, hk, hfk⟩ := hy
    obtain ⟨h, hh⟩ := hQr hf
    refine ⟨⟨h, show ψ h ∈ Qf from hh ▸ hf⟩, ?_⟩
    simp only [φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply]
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    have e : ((((ψ.comp (Qf.comap ψ).subtype).codRestrict S fun q => hQS q.2)
        ⟨h, show ψ h ∈ Qf from hh ▸ hf⟩)⁻¹ * y : S) =
        (ψ h)⁻¹ * (y : GLin (ZMod p) (Vec p n)) := rfl
    rw [e, ← hfk, hh, ← mul_assoc, inv_mul_cancel, one_mul]
    exact hk
  obtain ⟨K, _, _, _, a, e, π, hclπ, hπ⟩ := exists_pi_of_natural ρX hcl φ hφ
  exact ⟨K, inferInstance, inferInstance, inferInstance, a, e, π, hclπ,
    fun q hq y => hπ q y⟩

/-- **Every block has a good flag.** -/
theorem block_goodFlag (hψG : ∀ h, ψ h ∈ G) (hGψ : G ≤ ψ.range)
    (hS : FlagOut.Spec p n o G)
    (h1 : ∀ s < FlagOut.t o, LocalSpec G o c₀ s (loc.getD s none))
    (h2 : FactorSpec G o c₀ loc fac) (s : ℕ) (hs : s < FlagOut.t o) :
    GoodFlag (actJ ψ) (OJ ψ G) (QJ ψ G fac) (FlagOut.L p n o s) (FlagOut.U p n o s) := by
  classical
  set L := FlagOut.L p n o s with hLdef
  set U := FlagOut.U p n o s with hUdef
  set Kr := blockKer G L U with hKrdef
  have hLU : L < U := (flag_U_le G o hS s hs).1
  have hLq : ∀ j, ∀ q ∈ QJ ψ G fac j, ∀ v ∈ L, actJ ψ q v ∈ L := fun j q _ v hv =>
    glin_mem_of_map_eq (flag_L_map G o hS s hs _ (hψG q)) hv
  have hstab : ∀ j, ∀ q ∈ QJ ψ G fac j, ψ q ∈ stabSub G U := fun j q hq =>
    Subgroup.mem_iInf.1 (h2.le_nblk _ (List.getElem_mem _) hq) ⟨s, hs⟩
  have hUq : ∀ j, ∀ q ∈ QJ ψ G fac j, ∀ v ∈ U, actJ ψ q v ∈ U := fun j q hq v hv =>
    glin_mem_of_map_eq (hstab j q hq).2 hv
  have hO : ∀ x ∈ OJ ψ G, ∀ v ∈ U, actJ ψ x v - v ∈ L := fun x hx v hv =>
    (flag_opc_le_blockKer G o hS s hs hx).2.2.2 v hv
  have hQL : QInv (actJ ψ) (QJ ψ G fac) L := hLq
  have hQU : QInv (actJ ψ) (QJ ψ G fac) U := hUq
  by_cases hall : ∀ j : Fin fac.length, factorQ G fac[j] ≤ Kr
  · exact goodFlag_single hLU.le hQL hQU ⟨hO, none,
      fun j _ q hq v hv => (hall j hq).2.2.2 v hv, fun j hj => absurd hj (by simp)⟩
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hall
  have hmem : ∀ j : Fin fac.length, fac[j] ∈ fac := fun j => List.getElem_mem _
  have hsupp : s ∈ fac[j₀].1 := (h2.supp _ (hmem j₀) s hs).2 hj₀
  have hoth : ∀ j, j ≠ j₀ → factorQ G fac[j] ≤ Kr := by
    intro j hj
    by_contra hc
    have hs' : s ∈ fac[j].1 := (h2.supp _ (hmem j) s hs).2 hc
    have hpw := List.pairwise_iff_getElem.1 h2.disjoint
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with h | h
    · exact hpw j j₀ j.2 j₀.2 h s hs' hsupp
    · exact hpw j₀ j j₀.2 j.2 h s hsupp hs'
  have hothq : ∀ j, j ≠ j₀ → ∀ q ∈ QJ ψ G fac j, ∀ v ∈ U, actJ ψ q v - v ∈ L :=
    fun j hj q hq v hv => (hoth j hj hq).2.2.2 v hv
  have hunb : ¬ IsBoundedBlock G o c₀ s := ((h2.support _ (hmem j₀)).2.2 s hsupp).2
  have hloc := h1 s hs
  rcases hl : loc.getD s none with _ | ⟨sg, w⟩
  · rw [hl] at hloc; exact absurd hloc hunb
  rw [hl] at hloc
  obtain ⟨-, -, -, -, -, hSq, hco, x, hx, hN, ρX, hρX, hstd⟩ := hloc
  have hlocS : localS G o loc s = matGroup p n sg ⊔ Kr := localS_some hl
  have himg : factorQ G fac[j₀] ⊔ Kr = matGroup p n sg ⊔ Kr :=
    (h2.image _ (hmem j₀) s hsupp).trans hlocS
  have hQS : factorQ G fac[j₀] ≤ matGroup p n sg ⊔ Kr := himg ▸ le_sup_left
  have hqS : ∀ q ∈ QJ ψ G fac j₀, ψ q ∈ matGroup p n sg ⊔ Kr := fun q hq => hQS hq
  have hlk := localS_blockKer G o hS c₀ loc s hs (h1 s hs)
  rcases hstd with hcl | ⟨mm, ι, -⟩
  · -- the natural case: the copies of `X_s`
    have hnorm : factorQ G fac[j₀] ≤ Subgroup.normalizer
        (Kr : Subgroup _) := by
      intro f hf
      have hfS : f ∈ localS G o loc s := hlocS ▸ hQS hf
      rw [Subgroup.mem_normalizer_iff]
      intro k
      refine ⟨fun hk => hlk.2.2 f hfS k hk, fun hk => ?_⟩
      have := hlk.2.2 f⁻¹ ((localS G o loc s).inv_mem hfS) _ hk
      simpa [mul_assoc] using this
    obtain ⟨K, _, _, _, a, e, π, hclπ, hπ⟩ := exists_pi_block hnorm himg
      ((factorQ_le (h2.lifts _ (hmem j₀)).1).trans hGψ) ρX hcl
    refine copies_goodFlag ψ hLU.le hco x hx j₀ hqS hLq hO hothq e π hclπ fun q y => ?_
    have h := hπ q (hqS q q.2) y
    rw [hρX, Matrix.toLin'_apply] at h
    exact h
  · -- the alternating case: one layer
    refine goodFlag_single hLU.le hQL hQU ⟨hO, some j₀, fun j hj q hq v hv => hothq j
      (fun h => hj (h ▸ rfl)) q hq v hv, fun j hj => Or.inl ?_⟩
    obtain rfl : j = j₀ := (Option.some_injective _ hj).symm
    exact not_cqNonalt_block hQS (flag_opc_le_blockKer G o hS s hs) le_sup_right himg
      (h2.quasisimple _ (hmem j)) hSq ι ((factorQ_le (h2.lifts _ (hmem j)).1).trans hGψ)

/-- A block `(i, a)` of the joint flag is a block `s < t`. -/
theorem exists_blockIdx {i : ℕ} (hi : i < FlagOut.len o) {a : ℕ}
    (ha : a < FlagOut.nblocks o i) :
    ∃ s < FlagOut.t o, (FlagOut.blockIdx o).getD s (0, 0) = (i, a) := by
  have hm : (i, a) ∈ FlagOut.blockIdx o := by
    unfold FlagOut.blockIdx
    rw [List.mem_flatMap]
    exact ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨a, List.mem_range.2 ha, rfl⟩⟩
  obtain ⟨s, hs, he⟩ := List.mem_iff_getElem.1 hm
  exact ⟨s, hs, by rw [List.getD_eq_getElem _ _ hs, he]⟩

/-- **Every layer of the joint flag has a good flag**, through the partial sums of its blocks. -/
theorem layer_goodFlag (hψG : ∀ h, ψ h ∈ G) (hGψ : G ≤ ψ.range)
    (hS : FlagOut.Spec p n o G)
    (h1 : ∀ s < FlagOut.t o, LocalSpec G o c₀ s (loc.getD s none))
    (h2 : FactorSpec G o c₀ loc fac) (i : ℕ) (hi : i < FlagOut.len o) :
    GoodFlag (actJ ψ) (OJ ψ G) (QJ ψ G fac) (FlagOut.flag p n o i)
      (FlagOut.flag p n o (i + 1)) := by
  classical
  set nb := FlagOut.nblocks o i
  set V₀ := FlagOut.flag p n o i
  let Y : Fin nb → Submodule (ZMod p) (Vec p n) := fun a => FlagOut.block p n o i a
  have hdec : IsDecompRel V₀ (FlagOut.flag p n o (i + 1)) Y := hS.decomp i hi
  -- the blocks as blocks `s`
  have hY : ∀ a : Fin nb, GoodFlag (actJ ψ) (OJ ψ G) (QJ ψ G fac) V₀ (Y a) ∧
      ∀ x ∈ OJ ψ G, ∀ v ∈ Y a, actJ ψ x v ∈ Y a := by
    intro a
    obtain ⟨s, hs, hsi⟩ := exists_blockIdx (o := o) hi a.2
    have hL : FlagOut.L p n o s = V₀ := by unfold FlagOut.L; rw [hsi]
    have hU : FlagOut.U p n o s = Y a := by unfold FlagOut.U; rw [hsi]
    refine ⟨hL ▸ hU ▸ block_goodFlag hψG hGψ hS h1 h2 s hs, fun x hx v hv => ?_⟩
    rw [← hU] at hv ⊢
    exact glin_mem_of_map_eq (flag_opc_le_blockKer G o hS s hs hx).2.1 hv
  have hV₀ : ∀ g, ∀ v ∈ V₀, actJ ψ g v ∈ V₀ := fun g v hv =>
    hS.isFlag.invariant i hi.le _ (hψG g) v hv
  let P : ℕ → Submodule (ZMod p) (Vec p n) :=
    fun k => V₀ ⊔ ⨆ (a : Fin nb) (_ : (a : ℕ) < k), Y a
  have hPinv : ∀ k (g : Γ), (∀ a : Fin nb, ∀ v ∈ Y a, actJ ψ g v ∈ Y a) →
      ∀ v ∈ P k, actJ ψ g v ∈ P k := by
    intro k g hg v hv
    have hle : P k ≤ (P k).comap (actJ ψ g) := by
      refine sup_le (fun u hu => Submodule.mem_sup_left (hV₀ g u hu)) (iSup₂_le fun a ha u hu =>
        Submodule.mem_sup_right ?_)
      exact (le_iSup₂ (f := fun (a : Fin nb) (_ : (a : ℕ) < k) => Y a) a ha) (hg a u hu)
    exact hle hv
  have hPQ : ∀ k, QInv (actJ ψ) (QJ ψ G fac) (P k) := fun k j q hq =>
    hPinv k q fun a => (hY a).1.qinv_right j q hq
  have hPO : ∀ k, ∀ x ∈ OJ ψ G, ∀ v ∈ P k, actJ ψ x v ∈ P k := fun k x hx =>
    hPinv k x fun a => (hY a).2 x hx
  have hP0 : P 0 = V₀ :=
    le_antisymm (sup_le le_rfl (iSup₂_le fun a ha => absurd ha (Nat.not_lt_zero _))) le_sup_left
  have hPn : P nb = FlagOut.flag p n o (i + 1) := by
    rw [← hdec.2.1]
    show V₀ ⊔ _ = V₀ ⊔ _
    congr 1
    exact iSup_congr fun a => iSup_pos a.2
  have hstep : ∀ k (hk : k < nb), P (k + 1) = Y ⟨k, hk⟩ ⊔ P k := by
    intro k hk
    have e : (⨆ (a : Fin nb) (_ : (a : ℕ) < k + 1), Y a) =
        (⨆ (a : Fin nb) (_ : (a : ℕ) < k), Y a) ⊔ Y ⟨k, hk⟩ := by
      refine le_antisymm (iSup₂_le fun a ha => ?_) (sup_le (iSup₂_le fun a ha =>
        le_iSup₂_of_le (f := fun (a : Fin nb) (_ : (a : ℕ) < k + 1) => Y a) a (by omega) le_rfl)
        (le_iSup₂_of_le (f := fun (a : Fin nb) (_ : (a : ℕ) < k + 1) => Y a) ⟨k, hk⟩
          (by simp) le_rfl))
      rcases Nat.lt_or_ge a k with h | h
      · exact le_sup_of_le_left
          (le_iSup₂_of_le (f := fun (a : Fin nb) (_ : (a : ℕ) < k) => Y a) a h le_rfl)
      · obtain rfl : a = ⟨k, hk⟩ := Fin.ext (show (a : ℕ) = k by omega)
        exact le_sup_right
    show V₀ ⊔ _ = Y ⟨k, hk⟩ ⊔ (V₀ ⊔ _)
    rw [e, ← sup_assoc, sup_comm _ (Y ⟨k, hk⟩), ← sup_assoc, sup_comm (Y ⟨k, hk⟩)]
  have hdisj : ∀ k (hk : k < nb), Y ⟨k, hk⟩ ⊓ P k ≤ V₀ := by
    intro k hk
    have hle : P k ≤ V₀ ⊔ ⨆ (b : Fin nb) (_ : b ≠ ⟨k, hk⟩), Y b :=
      sup_le_sup_left (iSup₂_le fun a ha => le_iSup₂_of_le
        (f := fun (b : Fin nb) (_ : b ≠ ⟨k, hk⟩) => Y b) a
        (fun h => by rw [h] at ha; exact lt_irrefl _ ha) le_rfl) _
    exact (inf_le_inf_left _ hle).trans (hdec.2.2 ⟨k, hk⟩).le
  have hC := goodFlag_chain P (hP0 ▸ fun j q _ v hv => hV₀ q v hv) nb fun k hk => by
    have h := goodFlag_sup (hPO k) (hPQ k) (hdisj k hk) (hY ⟨k, hk⟩).1
    rwa [sup_eq_right.2 (le_sup_left : V₀ ≤ P k), ← hstep k hk] at h
  rwa [hP0, hPn] at hC

/-- **A good flag of an invariant subspace**: if `ι : U → F_p^n` is injective and equivariant,
then `U` has a good flag from `0` to `U`, through the preimages `ι⁻¹(V_i)` of the joint flag.
Each layer `ι⁻¹(V_{i+1})/ι⁻¹(V_i)` embeds into the irreducible `V_{i+1}/V_i`, so it is zero or
all of it (`goodFlag_comap`). -/
theorem goodFlag_bot_top (hψG : ∀ h, ψ h ∈ G) (hGψ : G ≤ ψ.range)
    (hS : FlagOut.Spec p n o G)
    (h1 : ∀ s < FlagOut.t o, LocalSpec G o c₀ s (loc.getD s none))
    (h2 : FactorSpec G o c₀ loc fac) {U : Type*} [AddCommGroup U] [Module (ZMod p) U]
    (actU : Γ → U →ₗ[ZMod p] U) (ι : U →ₗ[ZMod p] Vec p n) (hι : Function.Injective ι)
    (heq : ∀ g u, actJ ψ g (ι u) = ι (actU g u)) :
    GoodFlag actU (OJ ψ G) (QJ ψ G fac) ⊥ ⊤ := by
  classical
  set F : ℕ → Submodule (ZMod p) U := fun i => (FlagOut.flag p n o i).comap ι
  have hfl := hS.isFlag
  have hF0 : F 0 = ⊥ := by
    show (FlagOut.flag p n o 0).comap ι = ⊥
    rw [hfl.zero, Submodule.comap_bot, LinearMap.ker_eq_bot.2 hι]
  have hFn : F (FlagOut.len o) = ⊤ := by
    show (FlagOut.flag p n o _).comap ι = ⊤
    rw [hfl.top, Submodule.comap_top]
  have hVinv : ∀ i ≤ FlagOut.len o, QInv (actJ ψ) (QJ ψ G fac) (FlagOut.flag p n o i) :=
    fun i hi j q _ v hv => hfl.invariant i hi _ (hψG q) v hv
  have hFinv : ∀ i ≤ FlagOut.len o, QInv actU (QJ ψ G fac) (F i) :=
    fun i hi => qinv_comap ι heq (hVinv i hi)
  have hC := goodFlag_chain (O := OJ ψ G) F (hFinv 0 (Nat.zero_le _)) (FlagOut.len o)
    fun i hi => by
      have hirr := hfl.irreducible i hi
      let W : Submodule (ZMod p) (Vec p n) :=
        FlagOut.flag p n o i ⊔ (LinearMap.range ι ⊓ FlagOut.flag p n o (i + 1))
      have hWinv : IsInvariant G W := by
        intro g hg v hv
        obtain ⟨h, rfl⟩ := hGψ hg
        obtain ⟨a, ha, b, ⟨⟨u, rfl⟩, hb⟩, rfl⟩ := Submodule.mem_sup.1 hv
        rw [map_add]
        refine Submodule.add_mem_sup (hfl.invariant i hi.le _ hg a ha) ⟨?_, ?_⟩
        · exact ⟨actU h u, (heq h u).symm⟩
        · exact hfl.invariant (i + 1) hi _ hg _ hb
      rcases hirr.2 W hWinv le_sup_left
          (sup_le hirr.1.le inf_le_right) with hW | hW
      · have hle : F (i + 1) ≤ F i := fun u hu => by
          have : ι u ∈ W := Submodule.mem_sup_right ⟨LinearMap.mem_range_self ι u, hu⟩
          rw [hW] at this; exact this
        have hFe : F (i + 1) = F i := le_antisymm hle (Submodule.comap_mono hirr.1.le)
        rw [hFe]
        exact goodFlag_refl (hFinv i hi.le)
      · have hB : FlagOut.flag p n o (i + 1) ≤ LinearMap.range ι ⊔ FlagOut.flag p n o i := by
          rw [← hW]
          exact sup_le le_sup_right (inf_le_left.trans le_sup_left)
        exact goodFlag_comap ι heq hB (layer_goodFlag hψG hGψ hS h1 h2 i hi)
  rwa [hF0, hFn] at hC

end Joint

end GroupIso.W21KerR
