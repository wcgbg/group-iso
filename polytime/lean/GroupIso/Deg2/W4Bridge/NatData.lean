import GroupIso.Deg2.W4Bridge.NatLists
import GroupIso.Deg2.W4Bridge.Isotypic
import GroupIso.Deg2.W4Bridge.NatIrred
import GroupIso.Deg2.R4.CoreGens

/-!
# The natural modules of a classical core: the representations

The representations of the classical core `H_D` on the factor modules and on the natural modules
computed by `nmAlg` (`Deg2/W4Bridge/NatAlg.lean`; `thm:deg3`, `tensor:completing-equation-m`). Not a
numbered environment; all proved.

* `blockRep`: a group acting on an invariant span with independent columns acts, in the basis of
  the columns, through a homomorphism that `matOn` computes on the generators.
* `blockIso`: a simple submodule of a direct sum of irreducible modules of a cover is
  isomorphic, in the coordinates of a basis, to one of the summands (`simple_iso`).
* `decMat_elemData`: the factor matrices of the generators of `H_D`, computed by membership
  programs, are their images under the representations of the call.
* `coverRel_core`: on an active factor, `H_D` and the cover of the classical product of
  `R4.CoreSub` act in the same way (`CoverRel`).
-/

namespace GroupIso.W4Bridge

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg GroupIso.Deg2 GroupIso.Deg2.Alg
  GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

/-! ### Generic facts -/

section Generic

variable {G : Type*} [Group G] {a : ℕ}

theorem mul_cancel_of_injective {n : ℕ} {C : Matrix (Fin a) (Fin n) (ZMod p)}
    (hC : Function.Injective (Matrix.mulVecLin C)) {A B : Matrix (Fin n) (Fin n) (ZMod p)}
    (h : C * A = C * B) : A = B := by
  apply Matrix.ext_of_mulVec_single
  intro j
  apply hC
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]

/-- **The action on an invariant span with independent columns.** -/
theorem blockRep (θ : G →* Matrix (Fin a) (Fin a) (ZMod p)) {b : List FVec}
    (hb : LinearIndependent (ZMod p) fun t : Fin b.length => V[a] b[t])
    (hinv : ∀ g, ∀ x ∈ spanVecs (decFp p) a b, θ g *ᵥ x ∈ spanVecs (decFp p) a b)
    {n : ℕ} (hn : b.length = n) :
    ∃ (C : Matrix (Fin a) (Fin n) (ZMod p)) (N : G →* Matrix (Fin n) (Fin n) (ZMod p)),
      Function.Injective (Matrix.mulVecLin C) ∧
      LinearMap.range (Matrix.mulVecLin C) = spanVecs (decFp p) a b ∧
      (∀ g, C * N g = θ g * C) ∧
      ∀ g s, decMat (decFp p) a a s = θ g → decMat (decFp p) n n (matOn p a b s) = N g := by
  subst hn
  obtain ⟨L, hL⟩ := exists_leftInv hb
  have hi : ∀ g, ∃ N, θ g * colM p a b = colM p a b * N := fun g => exists_intertwine (hinv g)
  refine ⟨colM p a b, restrictHom θ _ L hL hi, colM_injective hb, range_colM a b,
    colM_mul_restrictHom θ _ L hL hi, fun g s hs => matOn_eq_restrictHom hs (hinv g)⟩

variable {Cv : Type*} {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ι → Type*}
  [∀ t, AddCommGroup (N t)] {θ : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {e : (Fin a → ZMod p) ≃+ ((t : ι) → N t)} {ψ : (t : ι) → Cv → (N t →+ N t)}
  {rel : G → Cv → Prop}

omit [Fintype ι] [DecidableEq ι] in
/-- **A simple submodule, in coordinates, is isomorphic to one of the summands.** -/
theorem blockIso (hc : CoverRel θ e ψ rel) (hirr : IrredN ψ)
    {X : Submodule (ZMod p) (Fin a → ZMod p)} (hX : IsSimpleSub θ X) {n : ℕ}
    {C : Matrix (Fin a) (Fin n) (ZMod p)} (hCi : Function.Injective (Matrix.mulVecLin C))
    (hCr : LinearMap.range (Matrix.mulVecLin C) = X) {M : G →* Matrix (Fin n) (Fin n) (ZMod p)}
    (hM : ∀ g, C * M g = θ g * C) :
    ∃ t, ∃ E : (Fin n → ZMod p) ≃+ N t, ∀ g x, rel g x → ∀ v, E (M g *ᵥ v) = ψ t x (E v) := by
  obtain ⟨t, φ, hφ⟩ := simple_iso hc hirr hX
  have hmem : ∀ v, C *ᵥ v ∈ X := fun v => by rw [← hCr]; exact ⟨v, rfl⟩
  let c : (Fin n → ZMod p) ≃+ X :=
    { toFun := fun v => ⟨C *ᵥ v, hmem v⟩
      invFun := fun w => (LinearEquiv.ofInjective _ hCi).symm ⟨w.1, by rw [hCr]; exact w.2⟩
      left_inv := fun v => by
        simp only
        rw [LinearEquiv.symm_apply_eq]
        rfl
      right_inv := fun w => by
        apply Subtype.ext
        have := (LinearEquiv.ofInjective _ hCi).apply_symm_apply ⟨w.1, by rw [hCr]; exact w.2⟩
        convert congrArg Subtype.val this using 1
        rfl
      map_add' := fun v w => Subtype.ext (Matrix.mulVec_add C v w) }
  refine ⟨t, c.trans φ, fun g x hx v => ?_⟩
  have hv : θ g *ᵥ ((c v : X) : Fin a → ZMod p) ∈ X := by
    rw [show ((c v : X) : Fin a → ZMod p) = C *ᵥ v from rfl, Matrix.mulVec_mulVec, ← hM,
      ← Matrix.mulVec_mulVec]
    exact hmem _
  have e1 : c (M g *ᵥ v) = ⟨θ g *ᵥ ((c v : X) : Fin a → ZMod p), hv⟩ := by
    apply Subtype.ext
    show C *ᵥ (M g *ᵥ v) = θ g *ᵥ (C *ᵥ v)
    rw [Matrix.mulVec_mulVec, hM, ← Matrix.mulVec_mulVec]
  show φ (c (M g *ᵥ v)) = ψ t x (φ (c v))
  rw [e1, hφ g x hx (c v) hv]

end Generic

/-! ### The call -/

section Call

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {f : CallSt}
  {gD : List (List ℕ)}

/-- The representations of the call restricted to `H_D`. -/
noncomputable def θD (hle : genGroup f.1.m gD ≤ f.1.H)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) (i : ℕ) :
    genGroup f.1.m gD →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p) :=
  (ρ i).comp (Subgroup.inclusion hle)

/-- **The factor matrices of the generators of `H_D`** computed by membership programs. -/
theorem decMat_elemData (hmemb : MembOK' memb) (hf : Pre f R)
    (hle : genGroup f.1.m gD ≤ f.1.H)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {j : ℕ} (hj : j < gD.length) {σ : Equiv.Perm (Fin f.1.m)}
    (hσ : PermRep f.1.m gD[j] σ) (i : ℕ) :
    decMat (decFp R.p) (f.1.d i) (f.1.d i) (((elemData memb f.1 gD[j]).1).getD i []) =
      θD hle ρ i ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨ch, hch⟩ := hf.valid.cocycle ρ hρ
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  obtain ⟨g, hg, hrel⟩ := elemData_rel hf.valid hp hρ hch hmemb hσ
    (hle (mem_genGroup_of_permRep (List.getElem_mem hj) hσ))
  have h1 : decMat (decFp R.p) (f.1.d i) (f.1.d i) (((elemData memb f.1 gD[j]).1).getD i []) =
      ρ i g := (hrel.1 i).1
  rw [h1]
  simp only [θD, MonoidHom.comp_apply]
  congr 1
  exact Subtype.ext hg

/-- The factor matrices of the generators of `H_D` on the factor module `i`. -/
theorem decMat_mats (hmemb : MembOK' memb) (hf : Pre f R) (hle : genGroup f.1.m gD ≤ f.1.H)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) (i : ℕ) :
    ∀ (j : ℕ) (hj : j < gD.length) (σ : Equiv.Perm (Fin f.1.m)) (hσ : PermRep f.1.m gD[j] σ),
      decMat (decFp R.p) (f.1.d i) (f.1.d i)
        (((nmData memb (f, gD)).2.2.2.2.map fun r => r.getD i []).getD j []) =
        θD hle ρ i ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
  intro j hj σ hσ
  have e : ((nmData memb (f, gD)).2.2.2.2.map fun r => r.getD i []).getD j [] =
      ((elemData memb f.1 gD[j]).1).getD i [] := by
    simp only [nmData, List.map_map, Function.comp_def]
    rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map]
  rw [e]
  exact decMat_elemData hmemb hf hle hρ hj hσ i

theorem length_mats (f : CallSt) (gD : List (List ℕ)) (i : ℕ) :
    ((nmData memb (f, gD)).2.2.2.2.map fun r => r.getD i []).length = gD.length := by
  simp [nmData]

/-- **On an active factor, `H_D` and the cover of `R4.CoreSub` act in the same way.** -/
theorem coverRel_core [Fact R.p.Prime] (hle : genGroup f.1.m gD ≤ f.1.H)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    {cp : CentralProductPres} {π : cp.Cover →* ActTgt R f}
    (hrange : π.range = Subgroup.map (actImage f R ρ) ((genGroup f.1.m gD).comap f.1.H.subtype))
    {i : Fin (nmod f)} (hi : kindOf f i = 0) {k : ℕ} {fac : Fin k → cp.ι} {dual : Fin k → Bool}
    {e : (Fin (f.1.d i) → ZMod R.p) ≃+
      ((t : Fin k) → Fin (cp.factors[fac t]).n → (cp.factors[fac t]).K)}
    (he : ∀ x v, e (((π x i : (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :
        Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)).mulVec v) =
      fun t => (natActD cp (fac t) (dual t) x).mulVec (e v t)) :
    CoverRel (θD hle ρ i) e
      (fun t x => (Matrix.mulVecLin (natActD cp (fac t) (dual t) x)).toAddMonoidHom)
      (fun g x => π x = actImage f R ρ (Subgroup.inclusion hle g)) := by
  refine ⟨fun g x hx v => ?_, fun g => ?_, fun x => ?_⟩
  · have e1 : θD hle ρ i g = ((π x i : (Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p))ˣ) :
        Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)) := by
      rw [hx, W3R4.actImage_apply_val, ite_eq_left_of_eq_true _ _ (eq_true hi)]; rfl
    rw [e1, he x v]
    rfl
  · have hm : actImage f R ρ (Subgroup.inclusion hle g) ∈ π.range := by
      rw [hrange]; exact ⟨Subgroup.inclusion hle g, g.2, rfl⟩
    obtain ⟨x, hx⟩ := hm
    exact ⟨x, hx⟩
  · have hm : π x ∈ π.range := ⟨x, rfl⟩
    rw [hrange] at hm
    obtain ⟨h, hh, hhx⟩ := hm
    exact ⟨⟨h.1, hh⟩, hhx.symm⟩

end Call

end GroupIso.W4Bridge
