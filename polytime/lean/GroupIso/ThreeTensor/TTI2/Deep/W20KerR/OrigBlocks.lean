import GroupIso.ThreeTensor.TTI2.Deep.W18KerC.Orig
import GroupIso.ThreeTensor.TTI2.Deep.W21KerR.Block
import GroupIso.ThreeTensor.TTI2.Deep.W21KerR.Embed

/-!
# The original spaces as modules for their components

`thm:large-component`, items 1 and 2, for the image of `H` on the three
original spaces `U_0 ⊕ U_1 ⊕ U_2`, as used in the first step of "The restriction of `c` to `R`"
in the proof of `tensor:affine-normalization` (`tensor:restriction-c-r`: "By Theorem
`thm:large-component`, each `X_{a,j}`, restricted to `D`, is a direct sum of natural, dual, or
Frobenius-twisted natural modules and trivial modules").

* `orig_blocks` (proved): the conclusions of `W18KerC.orig_structure` (the central product
  `C = O ∏ Q_i` of the components of the image of `H` on the original spaces), together with, for
  each original space `U_a`, a flag invariant under every `Q_i` whose layers are trivial for `O`,
  and on which at most one `Q_i` acts nontrivially: through its natural module in natural
  coordinates (a classical group over a finite field of characteristic `p`), unless the central
  quotient of `Q_i/O` is alternating. The flags are built in `TTI2/Deep/W21KerR/` (`Flag`,
  `Copies`, `Block`, `Embed`).
-/

namespace GroupIso.W20KerR

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W12Glue (origSum)

/-- **The original spaces as modules for their components** (`thm:large-component`, items 1 (`thm:large-component`) and 2 (`thm:large-component`), for the image of `H` on the original spaces
`U_0 ⊕ U_1 ⊕ U_2`, as used at `tensor:restriction-c-r`).

There is `c` such that on every call `f` satisfying the invariant `TInv` and listing six modules,
for every representation `ρ` with the listed matrices, there are `O`, `N`, `Q_1, …, Q_r`, `X` and
`φ` with all the properties of `W18KerC.orig_structure` (`O ≤ R` normal, each `Q_i` quasisimple
modulo `O`, the `Q_i` commuting modulo `O`, `C = O ⨆ Q_i` normal, `[N : C] ≤ p^{c · origSum f}`,
`ker φ ≤ N`, `|X| ≤ origSum f`), and for every original space `U_a` (module `origIdx f a`) a flag
`0 = Fl 0 ≤ ⋯ ≤ Fl n = U_a`, invariant under every `Q_j`, such that on every layer
`Fl (i+1)/Fl i`: `O` acts trivially, and there is at most one `j` (`ι = some j`) for which `Q_j`
acts nontrivially; for that `j`, either the central quotient of `Q_j/O` is alternating
(`¬ CQNonalt`), or the layer is, through an additive map `ψ : K^m → U_a` (injective and onto
modulo `Fl i`), the natural module of a homomorphism `π : Q_j → GL(m, K)`, `K` a finite field of
characteristic `p`, whose image is a classical group in natural coordinates.

Proof. Run `thm:large-component` on the joint action of `H` on the original spaces
(`W18KerC.origI`, `psiO`), as in the proof of `W18KerC.orig_structure`; `O` and the `Q_i` are the
preimages of `O_p` and of the factors `Q_I` of item 2 (`W21KerR.OJ`, `W21KerR.QJ`), and `O`, `N`,
`X`, `φ` and their listed properties are obtained as there.
1. Every block `W_s = U_s/L_s` of the joint flag of `thm:group-1` has a good flag
   (`W21KerR.block_goodFlag`): `O_p` acts trivially on it; by `FactorSpec.supp` and the
   disjointness of the supports at most one `Q_I` moves it, and then `s ∈ I`, the block is
   unbounded, and `Q_I Ker_s = Ŝ_s` (`FactorSpec.image`). By item 1, `W_s ≅ X_s^{m_s}` in explicit
   coordinates with `X_s` a standard module (`matrix:step-1-invariant-subspaces-imprimitive-systems`). If `X_s` is fully deleted, the
   central quotient of `Q_I/O` is that of `S_s ≅ Alt_m`, alternating (`W21KerR.not_cqNonalt_block`,
   `LCSel.cqIso_of_sup`, `LCSel.not_cqNonalt_of_alt`), and `W_s` is one layer. If `X_s` is a
   natural module, the copies of `X_s` given by the coordinates of item 1 are natural layers,
   through `π : Q_I → Ŝ_s/Ker_s → GL(a, K)` (`W21KerR.exists_pi_block`,
   `W21KerR.copies_goodFlag`; the coordinate vectors are independent modulo `L_s` by a dimension
   count, `W21KerR.coords_indep`).
2. Every layer `V_{i+1}/V_i` of the joint flag has a good flag, through the partial sums of its
   blocks (`W21KerR.layer_goodFlag`, `W21KerR.goodFlag_sup`; the blocks are invariant under
   `C ≤ N_blk`).
3. `U_a` embeds equivariantly in the joint space (`W21KerR.exists_orig_embed`). The preimage of the
   joint flag is a flag of `U_a`; each of its layers embeds into the irreducible `V_{i+1}/V_i`, so
   it is zero or isomorphic to it, and then the good flag of `V_{i+1}/V_i` pulls back
   (`W21KerR.goodFlag_bot_top`, `W21KerR.goodFlag_comap`).
This avoids composition factors of the `X_s` over `F_p`: the refinement of a layer of `U_a`
follows that of a whole layer of the joint flag, whose pieces are copies of `X_s` (or whole blocks
in the alternating and trivial cases). -/
theorem orig_blocks : ∃ c : ℕ, ∀ (R : TRoot) (f : CallSt), TInv R f →
    f.1.dims.length = 6 → ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ →
      ∃ (O N : Subgroup f.1.H) (r : ℕ) (Q : Fin r → Subgroup f.1.H) (X : Type) (_ : Fintype X)
        (φ : f.1.H →* Equiv.Perm X),
        O.Normal ∧ N.Normal ∧ O ≤ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f) ∧
        (∀ i, IsQuasisimpleMod (Q i) O) ∧
        (∀ i k, i ≠ k → ∀ x ∈ Q i, ∀ y ∈ Q k, x * y * x⁻¹ * y⁻¹ ∈ O) ∧
        (∀ a : f.1.H, ∀ g ∈ O ⊔ ⨆ i, Q i, a * g * a⁻¹ ∈ O ⊔ ⨆ i, Q i) ∧
        (O ⊔ ⨆ i, Q i).relIndex N ≤ pOf f ^ (c * origSum f) ∧
        φ.ker ≤ N ∧ Fintype.card X ≤ origSum f ∧
        ∀ a : Fin 3, ∃ (n : ℕ)
          (Fl : ℕ → Submodule (ZMod (pOf f)) (Fin (f.1.d (origIdx f a)) → ZMod (pOf f))),
          Fl 0 = ⊥ ∧ Fl n = ⊤ ∧ (∀ i < n, Fl i ≤ Fl (i + 1)) ∧
          (∀ i ≤ n, ∀ j, ∀ q ∈ Q j, ∀ v ∈ Fl i, ρ (origIdx f a) q *ᵥ v ∈ Fl i) ∧
          ∀ i < n, (∀ o ∈ O, ∀ v ∈ Fl (i + 1), ρ (origIdx f a) o *ᵥ v - v ∈ Fl i) ∧
            ∃ ι : Option (Fin r),
              (∀ j, ι ≠ some j → ∀ q ∈ Q j, ∀ v ∈ Fl (i + 1), ρ (origIdx f a) q *ᵥ v - v ∈ Fl i) ∧
              ∀ j, ι = some j → ¬ CQNonalt (Q j) O ∨
                ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K (pOf f)) (m : ℕ)
                  (π : ↥(Q j) →* GL (Fin m) K)
                  (ψ : (Fin m → K) →+ (Fin (f.1.d (origIdx f a)) → ZMod (pOf f))),
                  IsClassicalMatrixGroup 0 0 π.range ∧ (∀ y, ψ y ∈ Fl (i + 1)) ∧
                  (∀ y, ψ y ∈ Fl i → y = 0) ∧ (∀ u ∈ Fl (i + 1), ∃ y, u - ψ y ∈ Fl i) ∧
                  ∀ (q : ↥(Q j)) y, ρ (origIdx f a) q *ᵥ ψ y -
                    ψ (((π q : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ y) ∈ Fl i := by
  refine ⟨GroupIso.W9Deep.lcC0 + 1, fun R f hf h6 _ ρ hρ => ?_⟩
  classical
  have hv := hf.ok.1.2.2
  have hpI : Fact (W18KerC.origI f.1).field.p.Prime := ⟨hf.ok.1.1⟩
  have hpJ : Fact (GroupIso.W9Deep.jInst (W18KerC.origI f.1)).p.Prime := ⟨hf.ok.1.1⟩
  have hρ' := W18KerC.origRho_repOK hρ h6
  have hlen := W18KerC.origI_reps_len hv.reps_len
  have h3 : 3 ≤ (W18KerC.origI f.1).dims.length := by rw [W18KerC.origI_len]
  have hval := W18KerC.origJ_valid hf h6
  have hS := GroupIso.W5Deep.flagA_spec _ hval
  have hcomp := GroupIso.W10Deep.lcAlg_spec le_rfl (GroupIso.W9Deep.jLC (W18KerC.origI f.1))
    ⟨hval, hS⟩
  have hfac := hcomp.item2
  have := LCSel.finite_glin (p := (W18KerC.origI f.1).field.p)
    (d := GroupIso.W9Deep.jDim (W18KerC.origI f.1))
  set n := GroupIso.W9Deep.jDim (W18KerC.origI f.1) with hn
  -- the joint action, the joint matrix group and the outputs, over `F_p` with `p = pOf f`
  let ψ : f.1.H →* GLin (ZMod (pOf f)) (Vec (pOf f) n) := W18KerC.psiO ρ
  let G : Subgroup (GLin (ZMod (pOf f)) (Vec (pOf f) n)) :=
    GroupIso.W10Deep.GJ (W18KerC.origI f.1)
  set o := GroupIso.W5Deep.flagA (GroupIso.W9Deep.jInst (W18KerC.origI f.1)) with ho
  set out := GroupIso.W9Deep.lcAlg GroupIso.W9Deep.lcC1 (GroupIso.W9Deep.jLC (W18KerC.origI f.1))
    with hout
  set fac := out.2.1 with hfacdef
  have hS' : FlagOut.Spec (pOf f) n o G := hS
  have h1 : ∀ s < FlagOut.t o, LocalSpec G o GroupIso.W9Deep.lcC0 s (out.1.getD s none) :=
    hcomp.item1
  have h2 : FactorSpec G o GroupIso.W9Deep.lcC0 out.1 fac := hfac
  have hex : ∀ g ∈ G, ∃ h, ψ h = g := fun g hg =>
    (GroupIso.W10Deep.mem_jInst_iff hρ' hlen hv.perms h3 g).1 hg
  have hmem : ∀ h, ψ h ∈ G := GroupIso.W10Deep.rhoJ_mem hρ' hlen hv.perms h3
  have hrange : G ≤ ψ.range := fun g hg => hex g hg
  have hfacG : ∀ i : Fin fac.length, factorQ G fac[i] ≤ G := fun i =>
    LCSel.factorQ_le (hfac.lifts _ (List.getElem_mem _)).1
  have hopcG : opc G ≤ G := LCSel.opc_le
  let O : Subgroup f.1.H := GroupIso.W21KerR.OJ ψ G
  let N : Subgroup f.1.H := (nblk _ _ G o).comap ψ
  let Q : Fin fac.length → Subgroup f.1.H := GroupIso.W21KerR.QJ ψ G fac
  have hkerO : ψ.ker ≤ O := fun x hx => by
    show ψ x ∈ opc G
    rw [MonoidHom.mem_ker.1 hx]; exact Subgroup.one_mem _
  -- `O ⨆ Q_i` is the preimage of `C`
  have hmapEq : (O ⊔ ⨆ i, Q i).map ψ = centralC G fac := by
    rw [Subgroup.map_sup, Subgroup.map_iSup, centralC, LCSel.iSup_factorQ_eq]
    congr 1
    · exact Subgroup.map_comap_eq_self (hopcG.trans hrange)
    · exact iSup_congr fun i => Subgroup.map_comap_eq_self ((hfacG i).trans hrange)
  have hsupEq : O ⊔ ⨆ i, Q i = (centralC G fac).comap ψ := by
    rw [← hmapEq, Subgroup.comap_map_eq, sup_eq_left.2 (hkerO.trans le_sup_left)]
  let φ : f.1.H →* Equiv.Perm (LCSel.blockSet _ _ o) :=
    (LCSel.blockPerm hS').comp (ψ.codRestrict G hmem)
  refine ⟨O, N, fac.length, Q, LCSel.blockSet _ _ o, inferInstance, φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, fun a => ?_⟩
  · exact ⟨fun x hx a => by
      show ψ (a * x * a⁻¹) ∈ opc G
      rw [map_mul, map_mul, map_inv]
      exact LCSel.opc_conj (hmem a) hx⟩
  · refine ⟨fun x hx a => ?_⟩
    show ψ (a * x * a⁻¹) ∈ nblk _ _ G o
    by_cases ht : 0 < FlagOut.t o
    · rw [map_mul, map_mul, map_inv]
      exact LCSel.nblk_conj hS' ht (hmem a) hx
    · unfold nblk
      rw [Subgroup.mem_iInf]
      intro s
      exact absurd s.2 (by omega)
  · exact W18KerC.opc_le_rSub h6 (fun x hx a => by
      show ψ (a * x * a⁻¹) ∈ opc G
      rw [map_mul, map_mul, map_inv]
      exact LCSel.opc_conj (hmem a) hx)
  · intro i
    exact W18KerC.comap_isQuasisimpleMod ψ ((hfacG i).trans hrange)
      (hfac.quasisimple _ (List.getElem_mem _))
  · intro i k hik x hx y hy
    show ψ (x * y * x⁻¹ * y⁻¹) ∈ opc G
    simp only [map_mul, map_inv]
    have hpw := List.pairwise_iff_getElem.1 hfac.commute
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with h | h
    · exact hpw i k i.2 k.2 h _ hx _ hy
    · have := (opc G).inv_mem (hpw k i k.2 i.2 h _ hy _ hx)
      have e : ψ x * ψ y * (ψ x)⁻¹ * (ψ y)⁻¹ = (ψ y * ψ x * (ψ y)⁻¹ * (ψ x)⁻¹)⁻¹ := by group
      rw [e]
      exact this
  · intro a g hg
    rw [hsupEq] at hg ⊢
    show ψ (a * g * a⁻¹) ∈ centralC G fac
    rw [map_mul, map_mul, map_inv]
    exact hfac.normal _ (hmem a) _ hg
  · rw [hsupEq, Subgroup.relIndex_comap, Subgroup.map_comap_eq, ← W18KerC.jDim_origI h6]
    exact le_trans (Subgroup.relIndex_le_of_le_right inf_le_right
      Subgroup.index_ne_zero_of_finite) hfac.index
  · intro x hx
    exact LCSel.mem_nblk_of_blockPerm hS' (h := ψ.codRestrict G hmem x) hx
  · rw [Fintype.card_coe, ← W18KerC.jDim_origI h6]
    exact LCSel.card_blockSet_le hS'
  -- the flags of the original spaces
  obtain ⟨ι, hι, heq⟩ := GroupIso.W21KerR.exists_orig_embed ρ h6 a
  obtain ⟨m, Fl, h0, hm, hmono, hinv, hgood⟩ := GroupIso.W21KerR.goodFlag_bot_top hmem hrange hS'
    h1 h2 (fun h => Matrix.mulVecLin (ρ (origIdx f a) h)) ι hι heq
  exact ⟨m, Fl, h0, hm, hmono, hinv, hgood⟩

end GroupIso.W20KerR
