import GroupIso.Classical.Alg.Cogen.W8.TwoDefs
import GroupIso.Classical.Alg.Cogen.W8.TwoKer

/-!
# Step 1 of `family:representation-reduction` in characteristic two: correctness of `twoOut`

A helper for `W7Cogen.twoModel_core` (`family:representation-reduction`), namespace `GroupIso.W8Cogen`.

Let `E₀` be a characteristic-two target model in explicit coordinates (`TwoTargetFacts`) and
suppose the joint kernel of the admissible maps `Q → E₀` is, modulo `P`, spanned by the images of
maps from the natural, dual and trivial modules (`JointKerSpanned`). Then the answer
`twoOut I E₀` (`I = Q`, `E = E₀^s`, `π` the stack of a basis of the admissible maps) satisfies the
specification of `family:representation-reduction` apart from `ι`, with the kernel presentation
computed by `W7Cogen.kerAlg` (`specCore_twoOut`, through `exists_ker_clauses`), and `I = Q` cogenerates `Q`
(`cogenerates_twoOut`).

* The target clauses (`H^1(D, E) = 0`, the target model for every classical witness, the
  explicit coordinates `ReprRedInst.ModelOK`) are those of the power `E₀^s`
  (`W3Cogen.specCore_powOut`).
* `π` is equivariant because every computed solution is an admissible map
  (`admMap_sol`, from `Alg.mem_homSols_iff`).
* `ker π` is the joint kernel (`pi_mem_den_iff`): the computed solutions span all admissible maps.
* The kernel clauses hold for the greedy presentation (`kerAlg_clauses`).
-/

namespace GroupIso.W8Cogen

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.GroupIsoSec.CohomAlg2 Matrix

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The action of `D` on `F_p^D = M` by invertible matrices. -/
noncomputable def repGL : I.grp →* GL (Fin I.D) (ZMod I.p) :=
  (tensorRep (p := I.p) (d := I.d) (fun i => (Units.coeHom _).comp (I.natGL i)) I.shape).toHomUnits

theorem matRepZ_repGL (g : I.grp) (x : Fin I.D → ZMod I.p) :
    matRepZ (repGL I) g x = I.repM g x := rfl

/-- On a listed generator, the matrix of `repGL` is `genMat`. -/
theorem repGL_gen {g : I.grp} {j : ℕ} (hg : ∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
    Matrix _ _ (ZMod I.p)) = decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) :
    ((repGL I g : GL _ _) : Matrix (Fin I.D) (Fin I.D) (ZMod I.p)) = I.genMat j := by
  change tensorRep (p := I.p) (d := I.d) (fun i => (Units.coeHom _).comp (I.natGL i)) I.shape g = _
  simp only [tensorRep, MonoidHom.coe_mk, OneHom.coe_mk, ReprRedInst.genMat]
  congr 1
  funext i
  by_cases hi : i < I.t
  · simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, ReprRedInst.natGL,
      hi, ↓reduceDIte, Subgroup.coe_subtype, Pi.evalMonoidHom_apply]
    exact hg ⟨i, hi⟩
  · have h0 : I.d i = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
    ext a
    exact absurd a.2 (by omega)

/-- Every computed solution is an admissible map. -/
theorem admMap_sol (hI : I.Valid) (o : ReprRedOut) (i : Fin (embSolsM I I.D o).length) :
    AdmMap I o (unvecF (decVec (decFp I.p) (o.modI.dim * I.D) (embSolsM I I.D o)[i])) := by
  have hadm : HomAdm o.modI.dim I.D (genMatsL I.p I.D I.dims I.gens (shapeT I.shape)) o.modI.act
      I.N I.P o.modI.A o.modI.B
      (unvecF (decVec (decFp I.p) (o.modI.dim * I.D) (embSolsM I I.D o)[i])) := by
    rw [← mem_homSols_iff]
    exact Submodule.subset_span ⟨_, List.getElem_mem _, rfl⟩
  set F := unvecF (decVec (decFp I.p) (o.modI.dim * I.D) (embSolsM I I.D o)[i])
  refine ⟨fun y hy => forall_spanVecs I I.N (Matrix.mulVecLin F) _ hadm.1 y hy,
    fun y hy => forall_spanVecs I I.P (Matrix.mulVecLin F) _ hadm.2.1 y hy, fun j hj y hy => ?_⟩
  have hj' : j < (genMatsL I.p I.D I.dims I.gens (shapeT I.shape)).length := by
    simpa [genMatsL] using hj
  have := forall_spanVecs I I.N
    ((Matrix.mulVecLin F).comp (Matrix.mulVecLin (I.genMat j)) -
      (Matrix.mulVecLin (decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []))).comp
        (Matrix.mulVecLin F)) _
    (fun n hn => by
      have h := hadm.2.2 j hj' n hn
      rw [decMat_genMatsL I hI hj] at h
      simpa using h) y hy
  change F *ᵥ (I.genMat j *ᵥ y) - decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ
    (F *ᵥ y) ∈ spanVecs (decFp I.p) o.modI.dim o.modI.B
  simpa using this

/-- Every admissible map is in the span of the computed solutions. -/
theorem mem_span_sols_of_adm (hI : I.Valid) (o : ReprRedOut)
    (F : Matrix (Fin o.modI.dim) (Fin I.D) (ZMod I.p)) (hF : AdmMap I o F) :
    unvecF (fun u : Fin (o.modI.dim * I.D) => F u.divNat u.modNat) = F ∧
      (fun u : Fin (o.modI.dim * I.D) => F u.divNat u.modNat) ∈
        spanVecs (decFp I.p) (o.modI.dim * I.D) (embSolsM I I.D o) := by
  have hy : unvecF (fun u : Fin (o.modI.dim * I.D) => F u.divNat u.modNat) = F := by
    ext a b
    simp [unvecF, GroupIso.FqLA.divNat_finProdFinEquiv, GroupIso.FqLA.modNat_finProdFinEquiv]
  refine ⟨hy, ?_⟩
  rw [embSolsM, mem_homSols_iff, hy]
  exact homAdm_of_cogen I hI o F hF.1 hF.2.1 hF.2.2

/-- **`ker π` is the joint kernel**: a vector of `N` is sent by `π` into the denominator of
`E₀^s` iff every admissible map sends it into the denominator of `E₀`. -/
theorem pi_mem_den_iff (hI : I.Valid) (o : ReprRedOut) (y : Fin I.D → ZMod I.p) (hy : y ∈ I.Nsp) :
    I.matMap ((embSolsM I I.D o).length * o.modI.dim) I.D (iotaL o.modI.dim I.D (embSolsM I I.D o))
        y ∈ I.denOf (powQ (embSolsM I I.D o).length o.modI) ↔ y ∈ jointKer I o := by
  have hden : ∀ v : Fin ((embSolsM I I.D o).length * o.modI.dim) → ZMod I.p,
      v ∈ I.denOf (powQ (embSolsM I I.D o).length o.modI) ↔
      ∀ i : Fin (embSolsM I I.D o).length, blk (c := o.modI.dim) i v ∈
        spanVecs (decFp I.p) o.modI.dim o.modI.B :=
    fun v => mem_spanVecs_pow (embSolsM I I.D o).length o.modI.dim o.modI.B v
  have hblk : ∀ i, blk (c := o.modI.dim) i (I.matMap ((embSolsM I I.D o).length * o.modI.dim) I.D
      (iotaL o.modI.dim I.D (embSolsM I I.D o)) y) =
      unvecF (decVec (decFp I.p) (o.modI.dim * I.D) (embSolsM I I.D o)[i]) *ᵥ y :=
    fun i => blk_iotaL o.modI.dim I.D (embSolsM I I.D o) y i
  rw [hden, mem_jointKer]
  constructor
  · intro h
    refine ⟨hy, fun F hF => ?_⟩
    obtain ⟨hFe, hFs⟩ := mem_span_sols_of_adm I hI o F hF
    rw [← hFe]
    refine mulVec_mem_of_span (embSolsM I I.D o) y _ (fun i => ?_) _ hFs
    have := h i
    rw [hblk] at this
    exact this
  · rintro ⟨-, h⟩ i
    rw [hblk]
    exact h _ (admMap_sol I hI o i)

/-- The target clauses of the specification are those of the power `E₀^s`. -/
theorem modelOK_twoOutM (m : ℕ) (o : ReprRedOut) (ρE : I.grp →* GL (Fin
    (powOut (embSolsM I m o).length o).modE.dim) (ZMod I.p))
    (h : I.ModelOK (powOut (embSolsM I m o).length o) ρE)
    (k : List (Option (ℕ × Bool) × ℕ × FMat)) : I.ModelOK { twoOutM I m o with ker := k } ρE := h

/-- **The specification apart from `ι`** (`family:representation-reduction`, with `I = Q`): for a target model
`E₀` in explicit coordinates such that the joint kernel of the admissible maps `Q → E₀` is a sum
of natural, dual and trivial modules modulo `P`, the answer `twoOut I E₀` with some kernel
presentation (the one computed by `W7Cogen.kerAlg`) satisfies the specification of
`family:representation-reduction` apart from `ι`. -/
theorem specCore_twoOut (hI : I.Valid) (hp2 : I.p = 2) (o : ReprRedOut) (ho : TwoTargetFacts I o)
    (hk : JointKerSpanned I o) :
    ∃ ker', I.SpecCore { twoOut I o with ker := ker' } := by
  obtain ⟨hEI, -, -, hcore⟩ := ho
  rw [twoOut_eq]
  by_cases h0 : I.P ++ I.N = []
  · -- `N = 0`: everything is zero-dimensional on the side of `Q`
    have hm : dimML I.P I.N = 0 := by simp [dimML, h0]
    rw [hm]
    obtain ⟨ρI', ρE, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
      W3Cogen.specCore_powOut I o hcore (embSolsM I 0 o).length
    have hsub : ∀ v w : Fin 0 → ZMod I.p, v = w := fun v w => Subsingleton.elim v w
    refine ⟨[], ?_⟩
    dsimp only [ReprRedInst.SpecCore, ReprRedInst.CoreClauses, twoOutM, qPresM]
    refine ⟨(1 : I.grp →* GL (Fin 0) (ZMod I.p)), ρE, fun _ _ _ _ => Matrix.ext fun a _ => a.elim0,
      c2, fun g x hx => by rwa [hsub ((matRepZ 1) g x) x], fun g x hx => by
        rwa [hsub ((matRepZ 1) g x) x], c5, c6, fun x _ => by rw [hsub x 0]; exact zero_mem _, c8,
      ⟨fun x hx => ?_, fun x hx => ?_, fun g x hx => ?_⟩, c10,
      ⟨fun Fs Φ hw => ⟨fun hp => absurd hp2 hp, (c11.1 Fs Φ hw).2⟩,
        modelOK_twoOutM I 0 o ρE c11.2 []⟩,
      fun e he => absurd he List.not_mem_nil, fun y _ _ => ⟨fun e => e.elim0, ?_⟩,
      fun _ _ e => e.elim0⟩
    · rw [hsub x 0, map_zero]; exact zero_mem _
    · rw [hsub x 0, map_zero]; exact zero_mem _
    · rw [hsub x 0, map_zero, map_zero, map_zero, sub_zero]; exact zero_mem _
    · exact (congrArg (· ∈ I.denOf (qPresM I 0)) (hsub _ 0)).mpr (zero_mem _)
  have hD := dimML_eq I hI h0
  rw [hD]
  obtain ⟨modI, modE, iota, pi, ker0, model, toModel⟩ := o
  dsimp only at hEI
  subst hEI
  set o : ReprRedOut := ⟨modE, modE, iota, pi, ker0, model, toModel⟩ with ho
  set s := (embSolsM I I.D o).length with hs
  obtain ⟨ρI', ρE, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩ :=
    W3Cogen.specCore_powOut I o hcore s
  have hNinv := hI.inv.1
  have hPinv := hI.inv.2
  set π := I.matMap (powOut s o).modE.dim I.D (iotaL o.modI.dim I.D (embSolsM I I.D o))
  have hnum : ∀ v : Fin (s * o.modI.dim) → ZMod I.p,
      v ∈ I.numOf (powQ s o.modI) ↔ ∀ i : Fin s, blk (c := o.modI.dim) i v ∈
        spanVecs (decFp I.p) o.modI.dim o.modI.A :=
    fun v => mem_spanVecs_pow s o.modI.dim o.modI.A v
  have hden : ∀ v : Fin (s * o.modI.dim) → ZMod I.p,
      v ∈ I.denOf (powQ s o.modI) ↔ ∀ i : Fin s, blk (c := o.modI.dim) i v ∈
        spanVecs (decFp I.p) o.modI.dim o.modI.B :=
    fun v => mem_spanVecs_pow s o.modI.dim o.modI.B v
  have hblk : ∀ x (i : Fin s), blk (s := s) (c := o.modI.dim) i (π x) =
      unvecF (decVec (decFp I.p) (o.modI.dim * I.D) (embSolsM I I.D o)[i]) *ᵥ x :=
    fun x i => blk_iotaL o.modI.dim I.D (embSolsM I I.D o) x i
  -- `π` is equivariant
  have hπeq : ∀ g, ∀ x ∈ I.Nsp, π (I.repM g x) - matRepZ ρE g (π x) ∈
      I.denOf (powOut s o).modE := by
    refine equivariant_of_gens I hI ρE _ c6 _ fun g hg x hx => ?_
    obtain ⟨j, hj, hgj⟩ := hg
    have hρ' : (↑(ρE g) : Matrix (Fin (powOut s o).modE.dim) (Fin (powOut s o).modE.dim)
        (ZMod I.p)) =
        decMat (decFp I.p) (s * o.modI.dim) (s * o.modI.dim)
          (blockDiagL s o.modI.dim o.modI.dim (o.modI.act.getD j [])) :=
      (c2 j g hgj hj).trans (decMat_powQ_act I _ o.modI j)
    have e1 : matRepZ ρE g (π x) = decMat (decFp I.p) (s * o.modI.dim) (s * o.modI.dim)
        (blockDiagL s o.modI.dim o.modI.dim (o.modI.act.getD j [])) *ᵥ π x := by
      change (↑(ρE g) : Matrix (Fin (powOut s o).modE.dim) (Fin (powOut s o).modE.dim)
        (ZMod I.p)) *ᵥ _ = _
      rw [hρ']
      rfl
    rw [e1, Alg.repM_gen I hgj]
    refine (hden _).2 fun i => ?_
    change blk (s := s) (c := o.modI.dim) i (π (I.genMat j *ᵥ x)) -
      blk (s := s) (c := o.modI.dim) i (decMat (decFp I.p) (s * o.modI.dim) (s * o.modI.dim)
        (blockDiagL s o.modI.dim o.modI.dim (o.modI.act.getD j [])) *ᵥ π x) ∈ _
    have e2 : blk (s := s) (c := o.modI.dim) i (decMat (decFp I.p) (s * o.modI.dim)
        (s * o.modI.dim) (blockDiagL s o.modI.dim o.modI.dim (o.modI.act.getD j [])) *ᵥ π x) =
        decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ
          blk (s := s) (c := o.modI.dim) i (π x) := blk_blockDiagL _ _ _ _ _ _
    rw [e2, hblk, hblk]
    exact (admMap_sol I hI o i).2.2 j hj x hx
  have hpres : I.PresRep (twoOutM I I.D o).modI (repGL I) := by
    intro j g hg hj
    change ((repGL I g : GL _ _) : Matrix (Fin I.D) (Fin I.D) (ZMod I.p)) =
      decMat (decFp I.p) I.D I.D ((genMatsL I.p I.D I.dims I.gens (shapeT I.shape)).getD j [])
    rw [repGL_gen I hg, decMat_genMatsL I hI hj]
  have hs : KerSpanned I (twoOutM I I.D o) (repGL I) := by
    intro y hy hπ
    refine Submodule.span_mono ?_ (hk y ((pi_mem_den_iff I hI o y hy).1 hπ))
    rintro v (hv | ⟨τ, hτ, X, ⟨hX1, hX2⟩, x, rfl⟩)
    · exact Or.inl hv
    · refine Or.inr ⟨τ, hτ, X, ⟨fun x => (hX1 x).1, fun x => ?_, fun g x => hX2 g x⟩, x, rfl⟩
      exact (pi_mem_den_iff I hI o _ (hX1 x).1).2 (hX1 x)
  obtain ⟨K, k1, k2, k3⟩ := exists_ker_clauses I (twoOutM I I.D o) (repGL I) hI hpres
    (fun g x hx => hPinv g x hx) hs
  refine ⟨K, repGL I, ρE, hpres, c2, fun g x hx => hNinv g x hx,
    fun g x hx => hPinv g x hx, c5, c6, hI.P_le_N, c8,
    ⟨fun x hx => (hnum _).2 fun i => (hblk x i).symm ▸ (admMap_sol I hI o i).1 x hx,
      fun x hx => (hden _).2 fun i => (hblk x i).symm ▸ (admMap_sol I hI o i).2.1 x hx,
      fun g x hx => hπeq g x hx⟩, c10,
    ⟨fun Fs Φ hw => ⟨fun hp => absurd hp2 hp, (c11.1 Fs Φ hw).2⟩,
      modelOK_twoOutM I I.D o ρE c11.2 _⟩, k1, k2, k3⟩

/-- **`I = Q` cogenerates `Q`**: the identity of `M` detects every vector of `N` outside `P`. -/
theorem cogenerates_twoOut (hI : I.Valid) (o : ReprRedOut) : I.Cogenerates (twoOut I o) := by
  intro x hx hxP
  have h0 : I.P ++ I.N ≠ [] := by
    intro h0
    rw [Nsp_eq_bot I h0, AddSubgroup.mem_bot] at hx
    exact hxP (hx ▸ zero_mem _)
  have hD := dimML_eq I hI h0
  rw [twoOut_eq, hD]
  show ∃ F : Matrix (Fin I.D) (Fin I.D) (ZMod I.p), (∀ y ∈ I.Nsp, F *ᵥ y ∈ I.Nsp) ∧
    (∀ y ∈ I.Psp, F *ᵥ y ∈ I.Psp) ∧ (∀ j < I.gens.length, ∀ y ∈ I.Nsp, F *ᵥ (I.genMat j *ᵥ y) -
      decMat (decFp I.p) I.D I.D ((genMatsL I.p I.D I.dims I.gens (shapeT I.shape)).getD j []) *ᵥ
        (F *ᵥ y) ∈ I.Psp) ∧ F *ᵥ x ∉ I.Psp
  refine ⟨1, fun y hy => by rw [Matrix.one_mulVec]; exact hy,
    fun y hy => by rw [Matrix.one_mulVec]; exact hy, fun j hj y _ => ?_,
    by rw [Matrix.one_mulVec]; exact hxP⟩
  rw [decMat_genMatsL I hI hj, Matrix.one_mulVec, Matrix.one_mulVec, sub_self]
  exact zero_mem _

end GroupIso.W8Cogen
