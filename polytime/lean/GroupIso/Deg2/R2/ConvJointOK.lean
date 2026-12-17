import GroupIso.Deg2.R2.ConvRB
import GroupIso.Deg2.R2.ConvHered
import GroupIso.Deg2.R2.ConvSubstMod
import GroupIso.Deg2.R2.ConvJointGens
import GroupIso.Deg2.R2.ConvFactorSB

/-!
# The conversion: `transport:hereditary` for the new auxiliary modules

`transport:structural-guarantees-recursive-data` (`transport:hereditary`), proof of `transport:hereditary`, with the extension argument of
`thm:alternating-dominant-actions`.

The new auxiliary modules of step R2(d) are presented either by the blocks of the converted factor
itself (`rbPres`, cases (i)–(ii) of Appendix `rewrite:conversion`) or inside the assembled
auxiliary module of `thm:alternating-dominant-actions` (case (iii)). The kernel of the joint
action of `H` on them contains the intersection of the kernels of `H` on the converted factors of
the first kind and of the kernel of the assembled module, so the joint image is a quotient of a
subgroup of the product of these images.

* `ssb_inf`, `ssb_of_le`, `ssb_top`: simple section bounds of `G/K` for intersections and larger
  kernels.
* `ker_le_presKer_rb`: the kernel of `H` on a factor is contained in the kernel of its
  presentation by blocks.
* `factor_sectionBound` (proved in `Deg2/R2/ConvFactorSB.lean`): the image of `H` on an active
  factor not moved by `D` has no nonalternating simple section of order above `T_cl`.
* `assembled_sectionBound` (proved): the same for the assembled auxiliary module.
* `jointOK_of` (proved): `JointOK` for a list of such presentations.
-/

namespace GroupIso.Deg2.W3Convert

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup GroupIso.Deg2 Matrix

/-! ### Simple sections of quotients -/

section Quot

variable {G : Type} [Group G] {T : ℕ}

/-- The quotient by the intersection of two normal subgroups embeds in the product of the
quotients. -/
theorem ssb_inf (K₁ K₂ : Subgroup G) [K₁.Normal] [K₂.Normal]
    (h₁ : SimpleSectionBound (G ⧸ K₁) T) (h₂ : SimpleSectionBound (G ⧸ K₂) T) :
    SimpleSectionBound (G ⧸ (K₁ ⊓ K₂)) T := by
  let φ : G →* (G ⧸ K₁) × (G ⧸ K₂) := (QuotientGroup.mk' K₁).prod (QuotientGroup.mk' K₂)
  have hker : φ.ker = K₁ ⊓ K₂ := by
    ext x
    simp [φ, MonoidHom.mem_ker, Prod.ext_iff, QuotientGroup.eq_one_iff]
  have hP := (simpleSectionBound_prod h₁ h₂).subgroup φ.range
  have e : G ⧸ φ.ker ≃* φ.range := QuotientGroup.quotientKerEquivRange φ
  have e' : G ⧸ (K₁ ⊓ K₂) ≃* G ⧸ φ.ker := QuotientGroup.quotientMulEquivOfEq hker.symm
  exact hP.of_surjective (e'.trans e).symm.toMonoidHom (e'.trans e).symm.surjective

/-- A larger kernel gives a quotient. -/
theorem ssb_of_le {K₁ K₂ : Subgroup G} [K₁.Normal] [K₂.Normal] (hle : K₁ ≤ K₂)
    (h : SimpleSectionBound (G ⧸ K₁) T) : SimpleSectionBound (G ⧸ K₂) T :=
  h.of_surjective (QuotientGroup.map K₁ K₂ (MonoidHom.id G) hle) fun y =>
    QuotientGroup.induction_on y fun x => ⟨x, rfl⟩

/-- The trivial quotient. -/
theorem ssb_top : SimpleSectionBound (G ⧸ (⊤ : Subgroup G)) T := by
  intro S _ hS hs _ _
  exfalso
  obtain ⟨B₀, φ, hφ⟩ := hS
  obtain ⟨a, b, hab⟩ := hs.toNontrivial.exists_pair_ne
  obtain ⟨x, rfl⟩ := hφ a
  obtain ⟨y, rfl⟩ := hφ b
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have : x = y := Subtype.ext (Subsingleton.elim _ _)
  exact hab (by rw [this])

/-- The quotient by a representation's kernel with a bounded image. -/
theorem ssb_ker {A : Type} [Group A] (φ : G →* A) (h : SimpleSectionBound φ.range T) :
    SimpleSectionBound (G ⧸ φ.ker) T :=
  h.of_surjective (QuotientGroup.quotientKerEquivRange φ).symm.toMonoidHom
    (QuotientGroup.quotientKerEquivRange φ).symm.surjective

end Quot

/-! ### Kernels of the presentations -/

instance matKer_normal (p m : ℕ) (gens : List (List ℕ)) (n : ℕ) (mats : List FMat) :
    (matKer p m gens n mats).Normal :=
  presKer_normal p m gens (n, [], mats, [], [], [], [])

/-- The kernel of a listed representation is the kernel of any homomorphism with the listed
values on the generators. -/
theorem matKer_eq {p m : ℕ} {gens : List (List ℕ)} {n : ℕ} {mats : List FMat}
    {ρ : genGroup m gens →* Matrix (Fin n) (Fin n) (ZMod p)}
    (hρ : HomOnGens gens (mats.map (decMat (decFp p) n n)) ρ) : matKer p m gens n mats = ρ.ker := by
  refine le_antisymm (iInf₂_le ρ hρ) ?_
  refine le_iInf₂ fun ρ' hρ' => ?_
  rw [homOnGens_unique hρ' hρ]

/-- **The kernel of `H` on a factor lies in the kernel of its presentation by blocks.** -/
theorem ker_le_presKer_rb {p m : ℕ} [Fact p.Prime] {gens : List (List ℕ)} {e : ℕ}
    {Bm : List FMat} {ld : LayerData}
    (hTT : decMat (decFp p) e e ld.2.1 * decMat (decFp p) e e ld.2.2.1 = 1)
    {ρB : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p)}
    (hρB : HomOnGens gens (Bm.map (decMat (decFp p) e e)) ρB) :
    ρB.ker ≤ presKer p m gens (rbPres p e Bm ld) := by
  have hR : HomOnGens gens ((Bm.map fun M => Alg2.FpA.matMulP p e
      (Alg2.FpA.matMulP p e ld.2.2.1 M) ld.2.1).map (decMat (decFp p) e e))
      (conjRep _ _ hTT ρB) := by
    intro j hj σ hσ
    rw [conjRep_apply, hρB j hj σ hσ]
    by_cases hjB : j < Bm.length
    · rw [List.getD_eq_getElem _ _ (by simpa using hjB), List.getElem_map,
        List.getD_eq_getElem _ _ (by simpa using hjB), List.getElem_map, List.getElem_map,
        Alg2.FpA.decMat_matMulP, Alg2.FpA.decMat_matMulP]
    · rw [List.getD_eq_default _ _ (by simpa using hjB),
        List.getD_eq_default _ _ (by simpa using hjB), Matrix.mul_one,
        mul_eq_one_comm.1 hTT]
  show ρB.ker ≤ matKer p m gens e (Bm.map fun M => Alg2.FpA.matMulP p e
      (Alg2.FpA.matMulP p e ld.2.2.1 M) ld.2.1)
  rw [matKer_eq hR]
  intro g hg
  rw [MonoidHom.mem_ker] at hg ⊢
  rw [conjRep_apply, hg, Matrix.mul_one, mul_eq_one_comm.1 hTT]

/-! ### The section bounds of the individual images -/

/-- **The image of `H` on an active factor not moved by `D`** (`transport:hereditary`, with the
extension argument of `thm:alternating-dominant-actions`). On a call with irreducible active factors and
correct outputs of `thm:group-1`, `thm:large-component` and `thm:alternating-dominant-actions` on
its joint matrix image, for an active factor `U_i` not moved by the selected classical product
`D`, with layer data `ld`, the image of `H` on `U_i` has no nonalternating nonabelian simple
section of order above `T_cl = p^{C_* d}` (for `C_* ≥ 2`).

Why it is true. `U_i` is isomorphic to the layer `V_{j+1}/V_j`, whose blocks are permuted by `H`.
The image is an extension of the block permutation image, a subgroup of `Sym(k)` with `k ≤ d`
blocks, whose nonalternating simple sections have order less than `3^k ≤ p^{2d}`
(`perm_simpleSection_lt`), by a subgroup of the product of the block images `P_s`. Every block of
the layer is not moved by `D`, so it is an item-1 block or an alternating block of
`thm:alternating-dominant-actions` (a large classical block is covered by a selected factor,
`DSpec.covers`, which acts nontrivially on it, `FactorSpec.supp`), and its `P_s` satisfies the
section bound (`alt.sections`, or the bound for `(π_h, μ_h)` of item 2, of which `P_s` is a
quotient by `DeletedPresentation`).

Proved in `Deg2/R2/ConvFactorSB.lean` (`factor_sectionBound'`), through the extension lemma
`sectionBound_fixJ` of `Deg2/R2/ConvFactorAbs.lean`. -/
theorem factor_sectionBound {c₀ Cstar : ℕ} {R : RootPar} (hRC : R.Cstar = Cstar) (hC : 2 ≤ Cstar)
    (hB : R.Bounds) {f : CallSt} (hf : Pre f R) (_hirr : IrredActive f R) {o : FlagOut}
    {comp : LargeCompOut} {alt : AltDomOut}
    (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp)
    (halt : AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt)
    {i : ℕ} (hi : i < nmod f) (hk : kindOf f i = 0)
    (hmov : ¬ MovedBy (liftGroup (jointInst f).H comp.2.2.1) (jBlock f i))
    {ld : LayerData} (hld : LayerOK f o i ld)
    {ρf : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρf : f.1.RepOK (decFp R.p) ρf) :
    SimpleSectionBound (f.1.H ⧸ (ρf i).ker) (R.p ^ (R.Cstar * R.d)) :=
  factor_sectionBound' hRC hC hB hf ho hcomp halt hi hk hmov hld hρf

/-- **The assembled auxiliary module** (`transport:hereditary` and
`thm:alternating-dominant-actions`). The image of `H` on the assembled
auxiliary module of `thm:alternating-dominant-actions` (the matrices `alt.2.2.2.2.2`) has no
nonalternating nonabelian simple section of order above `T_cl`: it is the image of the joint
matrix image `H_J` under the assembled representation of `item2_assembled`, whose section bound
is the last item of `alt.sections`. -/
theorem assembled_sectionBound {c₀ Cstar : ℕ} {R : RootPar} (hRC : R.Cstar = Cstar)
    (hB : R.Bounds) {f : CallSt} (hf : Pre f R) {o : FlagOut} {comp : LargeCompOut}
    {alt : AltDomOut}
    (halt : AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt) :
    SimpleSectionBound (f.1.H ⧸ matKer R.p f.1.m f.1.gens (altTotal alt.2.2.2.2.1)
      alt.2.2.2.2.2) (R.p ^ (R.Cstar * R.d)) := by
  classical
  have hvd := vOf_le_origDim hf hB
  have hJ := jointGens_eq hf hB
  obtain ⟨r, p, mm, d, L, fb, kap, cstab, Cs, wk⟩ := R
  have hp : f.1.field.p = p := by rw [hf.field]; rfl
  subst hp
  have hd : origDim f = d := hf.d_eq
  have hCs : Cs = Cstar := hRC
  subst hd hCs
  have : Fact f.1.field.p.Prime := ⟨hf.prime⟩
  obtain ⟨ρf, hρf⟩ := hf.valid.rep
  by_cases hex : ∃ ρA : genGroup f.1.m f.1.gens →* Matrix (Fin (altTotal alt.2.2.2.2.1))
      (Fin (altTotal alt.2.2.2.2.1)) (ZMod f.1.field.p),
      HomOnGens f.1.gens (alt.2.2.2.2.2.map (decMat (decFp f.1.field.p) (altTotal alt.2.2.2.2.1)
        (altTotal alt.2.2.2.2.1))) ρA
  · obtain ⟨ρA, hρA⟩ := hex
    obtain ⟨-, R', hR', -⟩ := halt.item2_assembled
    have hsec := halt.sections.2.2.2.2 R' hR'
    have hq := ssb_quot_of_range (M := Matrix (Fin (altTotal alt.2.2.2.2.1))
      (Fin (altTotal alt.2.2.2.2.1)) (ZMod f.1.field.p)) ρA R' hsec
      (exists_range_of_gens ρA R' fun j hj σ hσl => by
        obtain ⟨g, hgH, hg⟩ := GroupIso.Deg2.R2bStruct.gen_mem hvd hρf hf.valid.perms
          hf.valid.reps_len hj
        have hjJ : j < (jointInst f).gens.length := by rw [hJ]; simpa using hj
        refine ⟨⟨g, hgH⟩, ?_⟩
        rw [hρA j hj σ hσl]
        refine hR' j hjJ ⟨g, hgH⟩ ?_
        show (g : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f)) = _
        rw [hg]
        congr 1
        simp only [hJ, List.getElem_map, List.getElem_range])
    have hker : ρA.toHomUnits.ker ≤ matKer f.1.field.p f.1.m f.1.gens (altTotal alt.2.2.2.2.1)
        alt.2.2.2.2.2 := by
      rw [matKer_eq hρA]
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      exact congrArg Units.val hg
    exact ssb_of_le (G := genGroup f.1.m f.1.gens) hker hq
  · have htop : matKer f.1.field.p f.1.m f.1.gens (altTotal alt.2.2.2.2.1) alt.2.2.2.2.2 = ⊤ :=
      eq_top_iff.2 (le_iInf₂ fun ρ hρ => absurd ⟨ρ, hρ⟩ hex)
    exact ssb_of_le (G := genGroup f.1.m f.1.gens) (le_of_eq htop.symm) ssb_top

/-! ### The joint bound -/

/-- **`transport:hereditary` for the new auxiliary modules** (`transport:structural-guarantees-recursive-data`, proof of `transport:hereditary`). If every listed presentation is the presentation by blocks of an active factor not
moved by `D` (or of a zero factor), or contains the kernel of the assembled auxiliary module, then
the joint image of `H` on the listed auxiliary modules satisfies `JointOK` for `T_cl`. -/
theorem jointOK_of {c₀ Cstar : ℕ} {R : RootPar} (hRC : R.Cstar = Cstar) (hC : 2 ≤ Cstar)
    (hB : R.Bounds) {f : CallSt} (hf : Pre f R) (hirr : IrredActive f R) {o : FlagOut}
    {comp : LargeCompOut} {alt : AltDomOut}
    (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp)
    (halt : AltDomSpec (jointInst f).H o c₀ Cstar comp (jointInst f).gens alt)
    (pres : List (Option AuxPres))
    (hsel : ∀ pr ∈ pres.reduceOption, ∃ i < nmod f, kindOf f i = 0 ∧
      ¬ MovedBy (liftGroup (jointInst f).H comp.2.2.1) (jBlock f i) ∧
      ((∃ ld : LayerData, (f.1.d i = 0 ∨ LayerOK f o i ld) ∧
          decMat (decFp R.p) (f.1.d i) (f.1.d i) ld.2.1 *
            decMat (decFp R.p) (f.1.d i) (f.1.d i) ld.2.2.1 = 1 ∧
          pr = rbPres R.p (f.1.d i) (colOf f i) ld) ∨
        matKer R.p f.1.m f.1.gens (altTotal alt.2.2.2.2.1) alt.2.2.2.2.2 ≤
          presKer R.p f.1.m f.1.gens pr)) :
    JointOK R.p f.1.m f.1.gens pres (R.p ^ (R.Cstar * R.d)) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨ρf, hρf⟩ := hf.valid.rep
  -- every listed presentation contains a normal subgroup with a bounded quotient
  have hone : ∀ pr ∈ pres.reduceOption, ∃ K : Subgroup (genGroup f.1.m f.1.gens), ∃ _ : K.Normal,
      K ≤ presKer R.p f.1.m f.1.gens pr ∧
      SimpleSectionBound (genGroup f.1.m f.1.gens ⧸ K) (R.p ^ (R.Cstar * R.d)) := by
    intro pr hpr
    obtain ⟨i, hi, hk, hmov, hcase⟩ := hsel pr hpr
    rcases hcase with ⟨ld, hld, hTT, rfl⟩ | hA
    · have hρ : HomOnGens f.1.gens ((colOf f i).map (decMat (decFp R.p) (f.1.d i) (f.1.d i)))
          (ρf i) := by
        have := hρf i hi
        simpa [colOf, List.map_map, Function.comp_def] using this
      have hN : Subgroup.Normal ((ρf i).ker : Subgroup (genGroup f.1.m f.1.gens)) :=
        MonoidHom.normal_ker _
      refine ⟨(ρf i).ker, hN, ker_le_presKer_rb hTT hρ, ?_⟩
      rcases hld with h0 | hld
      · have htop : (ρf i).ker = ⊤ := by
          refine eq_top_iff.2 fun g _ => ?_
          rw [MonoidHom.mem_ker]
          ext a
          have := a.2
          omega
        exact @ssb_of_le _ _ _ ⊤ _ _ hN (by rw [htop]) ssb_top
      · exact factor_sectionBound hRC hC hB hf hirr ho hcomp halt hi hk hmov hld hρf
    · exact ⟨_, inferInstance, hA, assembled_sectionBound hRC hB hf halt⟩
  -- combine along the list
  have hall : ∀ l : List AuxPres, (∀ pr ∈ l, pr ∈ pres.reduceOption) →
      ∃ K : Subgroup (genGroup f.1.m f.1.gens), ∃ _ : K.Normal,
        (∀ pr ∈ l, K ≤ presKer R.p f.1.m f.1.gens pr) ∧
        SimpleSectionBound (genGroup f.1.m f.1.gens ⧸ K) (R.p ^ (R.Cstar * R.d)) := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨⊤, inferInstance, by simp, ssb_top⟩
    | cons pr l ih =>
      intro hl
      obtain ⟨K, hK, hKle, hKs⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      obtain ⟨K', hK', hK'le, hK's⟩ := hone pr (hl pr List.mem_cons_self)
      refine ⟨K ⊓ K', Subgroup.normal_inf_normal K K', fun q hq => ?_, ssb_inf K K' hKs hK's⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact inf_le_right.trans hK'le
      · exact inf_le_left.trans (hKle q hq)
  obtain ⟨K, hK, hKle, hKs⟩ := hall pres.reduceOption fun _ h => h
  have hle : K ≤ jointKer R.p f.1.m f.1.gens pres :=
    le_iInf₂ fun pr hpr => hKle pr hpr
  exact ssb_of_le hle hKs

end GroupIso.Deg2.W3Convert
