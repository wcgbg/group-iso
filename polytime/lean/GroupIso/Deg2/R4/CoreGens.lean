import GroupIso.Deg2.R4.SelLarge

/-!
# Step R4(a): generators of the preimage of the classical core

`rewrite:step-local` (step R4(a) of `rewrite:common-algorithm`), `transport:joint-core`
(`transport:joint-core`; proof of `transport:joint-core`: "Its constructive conclusion gives generators and
original preimages, using homomorphism kernels, membership, and lifts in the original group.
Adjoining the kernel of `(ρ_U, ρ_aux)` to lifts of the generators gives the full preimage of
`D × 1` in `H`"), with the constructive part of `lem:joint-separation` (proof of `lem:joint-separation`).

`GroupIso.Deg2.R4.joint_gens` (`Deg2/R4/JointAlg.lean`) is proved here (`joint_gens_main`) from
`classical_gens`, the computation of a classical product `D ≤ A` with the properties of
`Prepared` (`ClassWit`; `transport:structural-guarantees-recursive-data`, `rewrite:step-local`), as block-diagonal matrices of generators
of `D` on the direct sum of the factor modules (`ClassGens`, `Deg2/R4/ClassDefs.lean`).
`classical_gens` is proved by `selAlg` (`Deg2/R4/SelAlg.lean`: the components of `A` whose
simple central quotients have order above `T_cl = p^{C_* d}`, from `app:matrix-layer`), which is
correct whenever `[A : D] ≤ T_cl`: when the index bound `p^{c d}` of `Prepared` is at most `T_cl`
(`c ≤ C_*`, `selAlg_spec`), or when `C_* ≥ C₂` (`index_univ`, `Deg2/R4/SelLarge.lean`, from
`lem:multiplicity-bound`). Since wave 8, `classical_gens`, `joint_gens_main` and `R4.joint_gens`
are stated, like the paper (`matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`: `C_*` is chosen sufficiently large),
for every threshold constant `C_* ≥ C₂`; `classical_gens_large` and `joint_gens_large` are the
same statements under their wave-3 names. They rest, through `selAlg`, on
`MatrixGroup.app_matrix_layer` (`rewrite:step-local` uses `thm:large-component`(2)–(4) at this
point).

The rest is proved:

* `jgOf`: each generator matrix of `D` is lifted to `H` by constructive membership in the action
  on the vectors (`liftMat`, `Deg2/R4/LiftVec.lean`); generators of the kernel of the action on
  the factor modules are added (`R4b.kerGens`, a pointwise stabilizer).
* `jgOf_spec`: the listed elements generate the full preimage `θ⁻¹(D × 1)` of `D × 1` in `H`,
  a classical core (`CoreSub`) of index at most `b₀! · p^{(c + c_stab b₀) d}`. That every
  generator of `D` has a lift acting trivially on the auxiliary modules is `D × 1 ≤ J`
  (`range_le_map_ker`: `lem:joint-separation` with `transport:hereditary`, and the
  quasisimplicity of the classical factors, `Cited.kleidmanLiebeck90_classical_quasisimple`
  through `R4b.classicalFactor_quasisimple`); the index bound is that of
  `R4.prepared_core_exists`.
* `jgOf_polyTime`, `joint_gens_main`, `joint_gens_large`.
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b GroupIso.MatrixGroup
  Matrix Turing.MultiTapeTM ComputableInPolyTime


/-- **The classical product of a prepared call** (step R4(a) of `rewrite:common-algorithm`,
`rewrite:step-local`: "Using the linked components and natural coordinates of
`thm:large-component`(2)–(4), compute the joint image … Lemma `transport:joint-core` gives a
normal classical subgroup `D ⊴ J`"; `D` is "the full selected classical product `D ⊴ A` from
`thm:large-component`(3),(4)", `transport:structural-guarantees-recursive-data`; `transport:joint-core`;
the threshold constant `C_*` is sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`). There is
`C₂` such that for every `C_* ≥ C₂` and every `c`: on a prepared call, compute block-diagonal
matrices, on the direct sum of the factor modules (identity blocks on the auxiliary ones), of
generators of a classical product `D` of the call (`ClassGens`, `ClassWit`).

The call state stores only the factor modules, so `D` must be recomputed from the image `A` of
the group on the active factors. The conditions asked of `D` are those of `Prepared`
(`exists_classWit`), without normality.

Proved by `selAlg` (`Deg2/R4/SelAlg.lean`), with `C₂` the constant of `index_univ`: the
components of `A` (`MatrixGroup.app_matrix_layer`, `app:matrix-components`, on the joint matrix image
of the active factors) whose simple central quotients have order above `T_cl = p^{C_* d}`
(`Cited.sims71_order` on the listed permutation representations of the central quotients)
generate exactly the classical product `D` of `Prepared`: its factors are such components, and a
component outside `D` has central quotient of order at most `[A : D] ≤ T_cl`
(`iSup_selected_eq`), where `[A : D] ≤ p^{c_U d}` by `lem:multiplicity-bound` (`index_univ`,
`selAlg_spec_large`). For `c ≤ C_*` the same holds for every `C_*` (`selAlg_spec`). -/
theorem classical_gens : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ cst : ℕ, ∃ cg : CallSt → List FMat,
    ComputableInPolyTime cg encCallSt (encList QTMTInst.encFMat) ∧
    ∀ R : RootPar, R.Cstar = Cstar → R.Bounds → ∀ f, Pre f R → Prepared f R cst →
      ClassGens R cst f (cg f) :=
  classical_gens_large

/-! ### The algorithm -/

/-- **Step R4(a)**: the lifts to `H` of the generators of `D`, with generators of the kernel of
the action on the factor modules (`transport:joint-core`, `lem:joint-separation`). -/
def jgOf (cg : CallSt → List FMat) (memb : PermGrp × List ℕ → Option SLP)
    (pws : PermGrp × List ℕ → ElemsOut) (f : CallSt) : List (List ℕ) :=
  (cg f).map (liftMat memb f.1) ++ kerGens pws f.1

theorem jgOf_polyTime {cg : CallSt → List FMat} {memb : PermGrp × List ℕ → Option SLP}
    {pws : PermGrp × List ℕ → ElemsOut}
    (hcgPT : ComputableInPolyTime cg encCallSt (encList QTMTInst.encFMat))
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
    (hpwsPT : ComputableInPolyTime pws (encPair PermGrp.enc (encList encUnary)) encElemsOut) :
    ComputableInPolyTime (jgOf cg memb pws) encCallSt encPermLs := by
  have hI : ComputableInPolyTime (fun f : CallSt => f.1) encCallSt QTMTInst.enc := fst _ _
  have hl : ComputableInPolyTime (fun q : CallSt × FMat => liftMat memb q.1.1 q.2)
      (encPair encCallSt QTMTInst.encFMat) encPermL :=
    (liftMat_polyTime hmembPT).comp (g := fun q : CallSt × FMat => (q.1.1, q.2))
      ((hI.comp (fst _ _)).prod (snd _ _))
  have h1 : ComputableInPolyTime (fun f : CallSt => (cg f).map (liftMat memb f.1)) encCallSt
      encPermLs :=
    mapWithInput (f := fun (f : CallSt) (X : FMat) => liftMat memb f.1 X) hcgPT hl
  have h2 : ComputableInPolyTime (fun f : CallSt => kerGens pws f.1) encCallSt encPermLs :=
    (kerGens_polyTime hpwsPT).comp hI
  unfold jgOf
  exact (listAppend encPermL).comp (g := fun f : CallSt =>
    ((cg f).map (liftMat memb f.1), kerGens pws f.1)) (h1.prod h2)

/-! ### Lists -/

section Lists

theorem forall₂_lift {α β γ δ : Type*} {P : α → β → Prop} {F : α → γ} {Q : γ → δ → Prop}
    {T : δ → β → Prop} (h : ∀ a b, P a b → ∃ d, Q (F a) d ∧ T d b) :
    ∀ {l : List α} {xs : List β}, List.Forall₂ P l xs →
      ∃ ds : List δ, List.Forall₂ Q (l.map F) ds ∧ List.Forall₂ T ds xs
  | _, _, List.Forall₂.nil => ⟨[], List.Forall₂.nil, List.Forall₂.nil⟩
  | _, _, List.Forall₂.cons hab t => by
    obtain ⟨d, hd1, hd2⟩ := h _ _ hab
    obtain ⟨ds, h1, h2⟩ := forall₂_lift h t
    exact ⟨d :: ds, List.Forall₂.cons hd1 h1, List.Forall₂.cons hd2 h2⟩

theorem forall₂_and_mem_right {α β : Type*} {P : α → β → Prop} {S : β → Prop} :
    ∀ {l : List α} {xs : List β}, List.Forall₂ P l xs → (∀ x ∈ xs, S x) →
      List.Forall₂ (fun a b => P a b ∧ S b) l xs
  | _, _, List.Forall₂.nil, _ => List.Forall₂.nil
  | _, _, List.Forall₂.cons hab t, hS =>
    List.Forall₂.cons ⟨hab, hS _ (List.mem_cons_self ..)⟩
      (forall₂_and_mem_right t fun x hx => hS x (List.mem_cons_of_mem _ hx))

theorem genGroup_append (m : ℕ) (a b : List (List ℕ)) :
    genGroup m (a ++ b) = genGroup m a ⊔ genGroup m b := by
  rw [genGroup, genGroup, genGroup, ← Subgroup.closure_union]
  congr 1
  ext σ
  simp only [List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨l, hl | hl, hσ⟩
    · exact Or.inl ⟨l, hl, hσ⟩
    · exact Or.inr ⟨l, hl, hσ⟩
  · rintro (⟨l, hl, hσ⟩ | ⟨l, hl, hσ⟩)
    · exact ⟨l, Or.inl hl, hσ⟩
    · exact ⟨l, Or.inr hl, hσ⟩

end Lists

/-! ### Correctness -/

section Correct

variable {R : RootPar} {f : CallSt}

/-- The kernel of the action on all factor modules. -/
noncomputable def fullKer
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) :
    Subgroup f.1.H :=
  (actImage f R ρ).ker ⊓ (auxImage f R ρ).ker

theorem actImage_apply_val
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) (h : f.1.H)
    (i : Fin (nmod f)) :
    ((actImage f R ρ h i : (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :
      Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) =
      if kindOf f i = 0 then ρ i h else 1 := by
  simp only [actImage, MonoidHom.pi_apply]
  split_ifs <;> simp

theorem auxImage_apply_val
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) (h : f.1.H)
    (i : Fin (nmod f)) :
    ((auxImage f R ρ h i : (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :
      Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) =
      if kindOf f i = 1 then ρ i h else 1 := by
  simp only [auxImage, MonoidHom.pi_apply]
  split_ifs <;> simp

theorem d_eq_zero_of_ge {i : ℕ} (hi : ¬ i < nmod f) : f.1.d i = 0 := by
  rw [QTMTInst.d]; exact List.getD_eq_default _ _ (Nat.le_of_not_lt hi)

/-- Elements with the same factor matrices have the same images on the active and on the
auxiliary factors. -/
theorem images_congr {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    {g h : f.1.H} (hgh : ∀ i, ρ i g = ρ i h) :
    actImage f R ρ g = actImage f R ρ h ∧ auxImage f R ρ g = auxImage f R ρ h := by
  refine ⟨funext fun i => Units.ext ?_, funext fun i => Units.ext ?_⟩
  · rw [actImage_apply_val, actImage_apply_val, hgh]
  · rw [auxImage_apply_val, auxImage_apply_val, hgh]

/-- An element acting on the active factors by `x` and trivially on the auxiliary factors has the
factor matrices `actFam x`. -/
theorem actFam_eq (hf : Pre f R)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)} {h : f.1.H}
    {x : ActTgt R f} (hα : actImage f R ρ h = x) (hβ : auxImage f R ρ h = 1) (i : ℕ) :
    actFam R f x i = ρ i h := by
  unfold actFam
  split_ifs with hi
  · rw [← hα, actImage_apply_val]
    split_ifs with hk
    · rfl
    · have hk0 : ¬ kindOf f i = 0 := hk
      have hk1 : kindOf f (⟨i, hi⟩ : Fin (nmod f)) = 1 := by
        have := hf.book.kind_le i hi
        show kindOf f i = 1
        omega
      have := congrArg (fun y : ActTgt R f =>
        ((y ⟨i, hi⟩ : (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :
          Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))) hβ
      simp only [auxImage_apply_val, hk1, ↓reduceIte] at this
      rw [this]
      rfl
  · exact matrix_subsingleton' (d_eq_zero_of_ge hi) _ _

/-- The kernel of the action on all factor modules. -/
theorem mem_fullKer_iff (hf : Pre f R)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)} (h : f.1.H) :
    h ∈ fullKer ρ ↔ ∀ i, ρ i h = 1 := by
  constructor
  · rintro ⟨hα, hβ⟩ i
    have e := actFam_eq hf (x := 1) hα hβ i
    rw [← e]
    unfold actFam
    split_ifs <;> rfl
  · intro h1
    have e : ∀ i, ρ i h = ρ i 1 := fun i => by rw [h1, map_one]
    obtain ⟨e1, e2⟩ := images_congr e
    exact Subgroup.mem_inf.2 ⟨MonoidHom.mem_ker.2 (by rw [e1, map_one]),
      MonoidHom.mem_ker.2 (by rw [e2, map_one])⟩

/-- **`D × 1 ≤ J`** (`lem:joint-separation` with `transport:hereditary`, `transport:joint-core`, `lem:joint-separation`; as in `R4.prepared_joint_core`): the image of a central product of stable classical
groups with nonalternating central quotients of order above `T_cl`, contained in the image `A`
of the group on the active factors, consists of images of elements acting trivially on the
auxiliary factors. -/
theorem range_le_map_ker (hf : Pre f R)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {cp : CentralProductPres} {π : cp.Cover →* ActTgt R f}
    (hcp : cp.Valid R.p)
    (hfac : ∀ F ∈ cp.factors, F.Stable ∧
      GroupIso.Deg2.IsNonalternating (↥F.group ⧸ Subgroup.center ↥F.group) ∧
      R.p ^ (R.Cstar * R.d) < Nat.card (↥F.group ⧸ Subgroup.center ↥F.group))
    (hle : π.range ≤ (actImage f R ρ).range) :
    π.range ≤ (auxImage f R ρ).ker.map (actImage f R ρ) := by
  set α := actImage f R ρ
  set β := auxImage f R ρ
  have hB := hf.hered ρ hρ
  have hsep : ∀ j : cp.ι, (π.comp (MonoidHom.mulSingle (fun i : cp.ι => ↥(cp.factors[i]).group)
      j)).range ≤ β.ker.map α := by
    intro j
    have hF : cp.factors[j] ∈ cp.factors := List.getElem_mem _
    obtain ⟨hst, hna, hT⟩ := hfac _ hF
    exact quasisimple_sep_good α β hB _ (hcp.factors _ hF).1 (hcp.factors _ hF).2 hst
      (classicalFactor_quasisimple _ (hcp.factors _ hF).1 hst) hna hT _
      ((by rintro _ ⟨g, rfl⟩; exact ⟨_, rfl⟩ : (π.comp (MonoidHom.mulSingle
        (fun i : cp.ι => ↥(cp.factors[i]).group) j)).range ≤ π.range).trans hle)
  rintro _ ⟨x, rfl⟩
  rw [← Finset.noncommProd_mulSingle x]
  have hmem : (Finset.univ.noncommProd (fun i => Pi.mulSingle i (x i))
      fun i _ j _ _ => Pi.mulSingle_apply_commute x i j) ∈ (β.ker.map α).comap π :=
    Subgroup.noncommProd_mem _ _ fun i _ => hsep i ⟨x i, rfl⟩
  exact hmem

/-- **The index of the preimage of `D × 1`** (`transport:joint-core`, `[J : D] ≤ [A : D] |B|`, as
in `R4.prepared_joint_core`). -/
theorem index_preimage_le (hf : Pre f R)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    {D : Subgroup (ActTgt R f)} {N : ℕ}
    (hidx : (D.subgroupOf (actImage f R ρ).range).index ≤ N) :
    (D.comap (actImage f R ρ) ⊓ (auxImage f R ρ).ker).index ≤
      N * Nat.card (auxImage f R ρ).range := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  set α := actImage f R ρ with hα
  set β := auxImage f R ρ with hβ
  set D' : Subgroup α.range := D.subgroupOf α.range with hD'
  let θ : f.1.H →* α.range × β.range := α.rangeRestrict.prod β.rangeRestrict
  have hSθ : D.comap α ⊓ β.ker = (D'.prod ⊥).comap θ := by
    ext h
    simp only [Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.mem_ker, Subgroup.mem_prod,
      Subgroup.mem_bot, θ, MonoidHom.prod_apply, hD', Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, Subtype.ext h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, congrArg Subtype.val h2⟩
  rw [hSθ, Subgroup.index_comap]
  calc ((D'.prod ⊥).relIndex θ.range) = ((D'.prod ⊥).subgroupOf θ.range).index := rfl
    _ ≤ D'.index * Nat.card β.range := transport_joint_core_index θ.range D'
    _ ≤ N * Nat.card β.range := Nat.mul_le_mul_right _ hidx

/-- The bound `p^{c d} |B| ≤ b₀! · p^{(c + c_stab b₀) d}` (`transport:joint-core`, as in
`R4.prepared_core_exists`). -/
theorem aux_index_bound (hf : Pre f R) {cst b0 : ℕ} (hb : bnum f ≤ b0)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    R.p ^ (cst * R.d) * Nat.card (auxImage f R ρ).range ≤
      b0.factorial * R.p ^ ((cst + R.cstab * b0) * R.d) := by
  have hs := (auxCount_le_bnum hf).trans hb
  have hp1 : 1 ≤ R.p := hf.prime.one_lt.le
  have hB := auxImage_card_le hf hρ
  have h1 : (Fintype.card (AuxBlk f)).factorial ≤ b0.factorial := Nat.factorial_le hs
  have h2 : (R.p ^ (R.cstab * R.d)) ^ Fintype.card (AuxBlk f) ≤
      (R.p ^ (R.cstab * R.d)) ^ b0 := Nat.pow_le_pow_right (Nat.one_le_pow _ _ hp1) hs
  calc R.p ^ (cst * R.d) * Nat.card (auxImage f R ρ).range
      ≤ R.p ^ (cst * R.d) * (b0.factorial * (R.p ^ (R.cstab * R.d)) ^ b0) :=
        Nat.mul_le_mul_left _ (hB.trans (Nat.mul_le_mul h1 h2))
    _ = b0.factorial * R.p ^ ((cst + R.cstab * b0) * R.d) := by
        rw [← pow_mul, ← mul_assoc, mul_comm (R.p ^ (cst * R.d)), mul_assoc, ← pow_add]
        congr 2
        ring

variable {memb : PermGrp × List ℕ → Option SLP} {pws : PermGrp × List ℕ → ElemsOut}

/-- **The lift of a block-diagonal matrix of the call** (`liftMat_spec` for a call). -/
theorem liftMat_call (hmemb : MembOK' memb) (hf : Pre f R)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {X : FMat} {h₀ : f.1.H}
    (hX : decMat (decFp R.p) (dimSum f.1.dims) (dimSum f.1.dims) X =
      bdMat R.p f.1 (fun i => ρ i h₀)) :
    ∃ h : f.1.H, PermRep f.1.m (liftMat memb f.1 X) h.1 ∧ ∀ i, ρ i h = ρ i h₀ := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hv := hf.valid
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hdeg : (FieldPres.mk R.p [0, 1]).deg = 1 := rfl
  exact liftMat_spec hv hρ hmemb (budget_sum hv hdeg) hX

/-- **The kernel generators of the call** (`R4b.kerGens_spec` for a call). -/
theorem kerGens_call (hpws : PwsOK pws) (hf : Pre f R)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) :
    PermsOK f.1.m (kerGens pws f.1) ∧
      genGroup f.1.m (kerGens pws f.1) = (fullKer ρ).map f.1.H.subtype := by
  have hK : fullKer ρ = {h : f.1.H | ∀ i, ρ i h = 1} := by
    ext h; exact mem_fullKer_iff hf h
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hv := hf.valid
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hdeg : (FieldPres.mk R.p [0, 1]).deg = 1 := rfl
  obtain ⟨h1, h2⟩ := kerGens_spec hpws hv hdeg hρ
  refine ⟨h1, h2.trans ?_⟩
  congr 1
  apply SetLike.coe_injective
  rw [hK]
  ext h
  exact bdHom_eq_one_iff ρ h

/-- **The listed generators generate the preimage of `D × 1`** (`transport:joint-core`, `lem:joint-separation`). For a representation `ρ`, if the block-diagonal matrices listed by `cg f` are those
of elements `x_1, …, x_k` generating `D ≤ A` with `D × 1 ≤ J`, then the list `jgOf` consists of
permutations and generates `S = {h ∈ H : ρ_U(h) ∈ D, ρ_aux(h) = 1}`. -/
theorem jgOf_genGroup (hmemb : MembOK' memb) (hpws : PwsOK pws) (hf : Pre f R)
    {cg : CallSt → List FMat}
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {xs : List (ActTgt R f)}
    (hxs : List.Forall₂ (fun X x => decMat (decFp R.p) (dimSum f.1.dims) (dimSum f.1.dims) X =
      bdMat R.p f.1 (actFam R f x)) (cg f) xs)
    (hsep : Subgroup.closure {x | x ∈ xs} ≤
      (auxImage f R ρ).ker.map (actImage f R ρ)) :
    PermsOK f.1.m (jgOf cg memb pws f) ∧
      genGroup f.1.m (jgOf cg memb pws f) =
        ((Subgroup.closure {x | x ∈ xs}).comap (actImage f R ρ) ⊓
          (auxImage f R ρ).ker).map f.1.H.subtype := by
  set α := actImage f R ρ with hα
  set β := auxImage f R ρ with hβ
  set D := Subgroup.closure {x | x ∈ xs} with hD
  -- the lifts
  have hlift : ∀ X x, decMat (decFp R.p) (dimSum f.1.dims) (dimSum f.1.dims) X =
      bdMat R.p f.1 (actFam R f x) → x ∈ D →
      ∃ h : f.1.H, PermRep f.1.m (liftMat memb f.1 X) h.1 ∧ α h = x ∧ β h = 1 := by
    intro X x hX hx
    obtain ⟨h₀, hh₀, hαh₀⟩ := hsep hx
    have he : actFam R f x = fun i => ρ i h₀ := funext (actFam_eq hf hαh₀ hh₀)
    rw [he] at hX
    obtain ⟨h, hrep, hρh⟩ := liftMat_call hmemb hf hρ hX
    obtain ⟨e1, e2⟩ := images_congr hρh
    exact ⟨h, hrep, e1.trans hαh₀, e2.trans hh₀⟩
  have hmemD : ∀ x ∈ xs, x ∈ D := fun x hx => Subgroup.subset_closure hx
  obtain ⟨hs, h1, h2⟩ := forall₂_lift (F := liftMat memb f.1)
    (Q := fun l (h : f.1.H) => PermRep f.1.m l h.1) (T := fun h x => α h = x ∧ β h = 1)
    (fun X x hXx => hlift X x hXx.1 hXx.2) (forall₂_and_mem_right hxs hmemD)
  obtain ⟨hkOK, hkG⟩ := kerGens_call hpws hf hρ
  set L : Subgroup f.1.H := Subgroup.closure {h | h ∈ hs} with hL
  set S : Subgroup f.1.H := D.comap α ⊓ β.ker with hS
  have hLS : L ≤ S := by
    rw [hL, Subgroup.closure_le]
    intro h hh
    obtain ⟨x, hx, hhx⟩ := forall₂_mem_left' h2 hh
    exact ⟨show α h ∈ D by rw [hhx.1]; exact hmemD x hx, hhx.2⟩
  have hKS : fullKer ρ ≤ S := fun k hk => ⟨show α k ∈ D by rw [hk.1]; exact D.one_mem, hk.2⟩
  have hLα : L.map α = D := by
    rw [hL, MonoidHom.map_closure, hD]
    congr 1
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨x, hx, hhx⟩ := forall₂_mem_left' h2 hh
      rw [hhx.1]; exact hx
    · intro hx
      obtain ⟨h, hh, hhx⟩ := forall₂_mem_right' h2 hx
      exact ⟨h, hh, hhx.1⟩
  have hLKS : L ⊔ fullKer ρ = S := by
    refine le_antisymm (sup_le hLS hKS) fun h hh => ?_
    have hαh : α h ∈ L.map α := by rw [hLα]; exact hh.1
    obtain ⟨l, hl, hlh⟩ := hαh
    have hk : l⁻¹ * h ∈ fullKer ρ := by
      refine Subgroup.mem_inf.2 ⟨MonoidHom.mem_ker.2 ?_, MonoidHom.mem_ker.2 ?_⟩
      · rw [map_mul, map_inv, hlh, inv_mul_cancel]
      · rw [map_mul, map_inv, MonoidHom.mem_ker.1 (hLS hl).2, MonoidHom.mem_ker.1 hh.2, inv_one,
          one_mul]
    have : h = l * (l⁻¹ * h) := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right hk)
  have hrepL : List.Forall₂ (PermRep f.1.m) ((cg f).map (liftMat memb f.1))
      (hs.map Subtype.val) := by
    rw [List.forall₂_map_right_iff]; exact h1
  refine ⟨fun l hl => ?_, ?_⟩
  · rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨σ, -, hσ⟩ := forall₂_mem_left' hrepL hl
      exact ⟨σ, hσ⟩
    · exact hkOK l hl
  · rw [jgOf, genGroup_append, hkG, ← closure_eq_genGroup hrepL, ← hLKS, Subgroup.map_sup]
    congr 1
    rw [hL, MonoidHom.map_closure]
    congr 1
    ext σ
    simp

/-- **Step R4(a) is correct** (`transport:joint-core`): on a call with `b ≤ b₀` whose listed
generator matrices meet `ClassGens`, the list `jgOf` generates the preimage
`S = θ⁻¹(D × 1)` of the classical product, a classical core (`CoreSub`) of index at most
`b₀! · p^{(c + c_stab b₀) d}` (`JointGens`). -/
theorem jgOf_spec (hmemb : MembOK' memb) (hpws : PwsOK pws) (hf : Pre f R) {cst b0 : ℕ}
    (hb : bnum f ≤ b0) {cg : CallSt → List FMat} (hcg : ClassGens R cst f (cg f)) :
    JointGens R b0 cst f (jgOf cg memb pws f) := by
  have hm : f.1.m = R.m := hf.m_eq
  have key : ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∃ D : Subgroup (ActTgt R f),
      ClassWit R cst f ρ D ∧ D ≤ (auxImage f R ρ).ker.map (actImage f R ρ) ∧
      PermsOK f.1.m (jgOf cg memb pws f) ∧
      genGroup f.1.m (jgOf cg memb pws f) =
        (D.comap (actImage f R ρ) ⊓ (auxImage f R ρ).ker).map f.1.H.subtype := by
    intro ρ hρ
    obtain ⟨xs, hxs, hw⟩ := hcg ρ hρ
    obtain ⟨cp, π, hcp, hfac, hle, -, -, hπD⟩ := id hw
    have hsep : Subgroup.closure {x | x ∈ xs} ≤ (auxImage f R ρ).ker.map (actImage f R ρ) :=
      hπD ▸ range_le_map_ker hf hρ hcp hfac hle
    obtain ⟨h1, h2⟩ := jgOf_genGroup hmemb hpws hf hρ hxs hsep
    exact ⟨_, hw, hsep, h1, h2⟩
  obtain ⟨ρ0, hρ0⟩ := hf.valid.rep
  obtain ⟨D0, hw0, -, hok0, hgen0⟩ := key ρ0 hρ0
  refine ⟨by rw [← hm]; exact hok0, ?_, ?_, ?_⟩
  · rw [← hm]
    intro l hl σ hσ
    have h1 : σ ∈ genGroup f.1.m (jgOf cg memb pws f) := mem_genGroup_of_permRep hl hσ
    rw [hgen0] at h1
    obtain ⟨h, -, rfl⟩ := h1
    exact h.2
  · intro ρ hρ
    obtain ⟨D, hw, hsep, -, hgen⟩ := key ρ hρ
    obtain ⟨cp, π, hcp, hfac, -, -, hnat, hπD⟩ := hw
    have hcomap : (genGroup f.1.m (jgOf cg memb pws f)).comap f.1.H.subtype =
        D.comap (actImage f R ρ) ⊓ (auxImage f R ρ).ker := by
      rw [hgen, Subgroup.comap_map_eq_self_of_injective f.1.H.subtype_injective]
    refine ⟨fun h hh => ?_, cp, π, hcp, fun F hF => (hfac F hF).1, ?_, hnat⟩
    · have hh' : h ∈ (genGroup f.1.m (jgOf cg memb pws f)).comap f.1.H.subtype := hh
      rw [hcomap] at hh'
      exact MonoidHom.mem_ker.1 hh'.2
    · rw [hcomap, hπD]
      refine le_antisymm (fun x hx => ?_) ?_
      · obtain ⟨h, hh, rfl⟩ := hsep hx
        exact ⟨h, ⟨show actImage f R ρ h ∈ D from hx, hh⟩, rfl⟩
      · rintro _ ⟨h, hh, rfl⟩
        exact hh.1
  · rw [← hm]
    show ((genGroup f.1.m (jgOf cg memb pws f)).subgroupOf f.1.H).index ≤ _
    rw [hgen0, ← Subgroup.comap_subtype,
      Subgroup.comap_map_eq_self_of_injective f.1.H.subtype_injective]
    obtain ⟨cp, π, -, -, -, hidx, -, hπD⟩ := hw0
    rw [hπD] at hidx
    exact (index_preimage_le hf hidx).trans (aux_index_bound hf hb hρ0)

end Correct

/-- **`R4.joint_gens`** (for every threshold constant `C_* ≥ C₂`, as the paper fixes `C_*`
sufficiently large, `matrix:step-1-invariant-subspaces-imprimitive-systems`, `transport:structural-guarantees-recursive-data`), proved from `classical_gens` (the
classical product `D`, through `selAlg` and `MatrixGroup.app_matrix_layer`), the cited
permutation-group algorithms `Cited.sims71_membership` (the lifts) and
`Cited.sims71_pointwiseStabilizer` (the kernel of the action on the factor modules), and the
quasisimplicity of the classical factors (`Cited.kleidmanLiebeck90_classical_quasisimple`,
through `range_le_map_ker`). Through `classical_gens` it also uses `Cited.sims71_order` (the
orders of the central quotients of the components, in `selAlg`) and
`Cited.steinberg60_out_classical` (`lem:multiplicity-bound`, in `index_univ`). -/
theorem joint_gens_main : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ r b0 cst kap cstab : ℕ,
    ∃ jg : CallSt → List (List ℕ), ComputableInPolyTime jg encCallSt encPermLs ∧
      ∀ R : RootPar, R.r = r → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → JointGens R b0 cst f (jg f) := by
  obtain ⟨C₂, hC₂⟩ := classical_gens
  refine ⟨C₂, fun Cstar hC r b0 cst kap cstab => ?_⟩
  obtain ⟨cg, hcgPT, hcg⟩ := hC₂ Cstar hC cst
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨pws, hpwsPT, hpws⟩ := Cited.sims71_pointwiseStabilizer
  exact ⟨jgOf cg memb pws, jgOf_polyTime hcgPT hmembPT hpwsPT,
    fun R _ _ _ hC' hB f hf hp hb => jgOf_spec (fun G σ hG hσ => hmemb G σ hG hσ)
      (fun G A hG hA => hpws G A hG hA) hf hb (hcg R hC' hB f hf hp)⟩

/-- **`R4.joint_gens` for a large threshold constant**: the statement of `joint_gens_main`
(kept under this name since wave 3). -/
theorem joint_gens_large : ∃ C₂ : ℕ, ∀ Cstar ≥ C₂, ∀ r b0 cst kap cstab : ℕ,
    ∃ jg : CallSt → List (List ℕ), ComputableInPolyTime jg encCallSt encPermLs ∧
      ∀ R : RootPar, R.r = r → R.kap = kap → R.cstab = cstab → R.Cstar = Cstar → R.Bounds →
        ∀ f, Pre f R → Prepared f R cst → bnum f ≤ b0 → JointGens R b0 cst f (jg f) :=
  joint_gens_main

end GroupIso.Deg2.W3R4
