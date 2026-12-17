import GroupIso.Deg2.W6R4.DualAbs
import GroupIso.Deg2.Cl2.Coords

/-!
# Step L2: the dual coordinates computed by the recognition algorithm

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`), `def:explicit-classical-central-product` and `sec:deg2-classical` (the
coordinates of the argument spaces). In the setting of `Deg2/W6R4/Setup.lean`, for a natural
module `X_k` with a dual label: the coordinate equations `coordSys k` have a nonzero solution
(`dual_coords_exist`), and every nonzero solution, in particular `dualE k`, gives bijective
coordinates in which `H` acts by `(ψ h)^{-t}` (`dualE_spec`). Not a numbered environment; all
proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.R2bIndex GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.W4Bridge Matrix

/-! ### Power-basis coordinates -/

section Iota

variable {F : FieldPres} {P n : ℕ}

/-- The map `F_p^{n f} → K^n` of the power-basis coordinates (as in `ClassicalFactor.coordMap`). -/
noncomputable def iotaF (F : FieldPres) (y : Fin (n * F.deg) → ZMod P) : Fin n → F.K :=
  fun a => ∑ k : Fin F.deg, ((((y (finProdFinEquiv (a, k))).val : ℕ) : ZMod F.p) : F.K) *
    AdjoinRoot.root F.toPoly ^ (k : ℕ)

theorem coordMap_eq_iota (G : ClassicalFactor) {d : ℕ} (E : FMat) (v : Fin d → ZMod P) :
    G.coordMap E v = iotaF G.field (decMat (decFp P) (G.n * G.field.deg) d E *ᵥ v) := rfl

theorem iotaF_eq_flat (hF : F.Valid) (y : Fin (n * F.deg) → ZMod F.p) :
    iotaF F y = (FqLA.flat hF n).symm y := by
  have := Fact.mk hF.prime
  funext a
  rw [FqLA.flat_symm_apply]
  simp only [iotaF, ZMod.natCast_zmod_val]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def, AdjoinRoot.algebraMap_eq]

theorem iotaF_add (hF : F.Valid) (hP : F.p = P) (y z : Fin (n * F.deg) → ZMod P) :
    iotaF F (y + z) = iotaF F y + iotaF F z := by
  subst hP
  rw [iotaF_eq_flat hF, iotaF_eq_flat hF, iotaF_eq_flat hF, map_add]

theorem iotaF_bij (hF : F.Valid) (hP : F.p = P) :
    Function.Bijective (iotaF F : (Fin (n * F.deg) → ZMod P) → Fin n → F.K) := by
  subst hP
  have : (iotaF F : (Fin (n * F.deg) → ZMod F.p) → Fin n → F.K) = (FqLA.flat hF n).symm :=
    funext (iotaF_eq_flat hF)
  rw [this]
  exact (FqLA.flat hF n).symm.bijective

theorem iotaF_expand (hF : F.Valid) (hP : F.p = P) (A : FMat) (y : Fin (n * F.deg) → ZMod P) :
    iotaF F (decMat (decFp P) (n * F.deg) (n * F.deg) (FqLA.expandMat F n n A) *ᵥ y) =
      decMat F.dec n n A *ᵥ iotaF F y := by
  subst hP
  have := Fact.mk hF.prime
  rw [iotaF_eq_flat hF, iotaF_eq_flat hF, FqLA.decMat_expandMat_mulVec hF,
    LinearEquiv.symm_apply_apply]

end Iota

theorem decMat_transposeK {K : Type*} [Zero K] (dec : FElt → K) (a : ℕ) (A : FMat) :
    decMat dec a a (transposeK a A) = (decMat dec a a A)ᵀ := by
  ext i j
  simp only [decMat, transposeK, Matrix.transpose_apply]
  rw [FqLA.getD_map_range _ _ _ i.2, FqLA.getD_map_range _ _ _ j.2]
  rfl

end GroupIso.W6R4

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.R2bIndex GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg
  GroupIso.W4Bridge Matrix

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)
include s

/-- A natural module with a dual label is not of the type of its representative. -/
theorem dual_ne (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ))
    (hn : isNat ordA (xOf memb φ) k = false) :
    B.S.fac k = B.S.fac (repOf ordA (xOf memb φ) k) ∧
      B.S.dual k ≠ B.S.dual (repOf ordA (xOf memb φ) k) := by
  obtain ⟨-, -, -, hFk, hr⟩ := s.jOf_facts B hk
  have hfac : B.S.fac k = B.S.fac (repOf ordA (xOf memb φ) k) :=
    Fin.ext (by simp only [facF] at hFk; omega)
  refine ⟨hfac, fun hd => ?_⟩
  obtain ⟨Z, hZ⟩ := B.S.iso_of_eq hr hk hfac.symm hd.symm
  obtain ⟨Y, hY, hYi⟩ := s.mat_of_iso hk Z (fun g v => by rw [← B.hSN]; exact hZ g v)
  have := s.isNat_of B hk _ rfl ⟨Y, hY, hYi⟩
  rw [hn] at this
  exact absurd this (by simp)

/-- **Dual coordinates exist** for a natural module with a dual label. -/
theorem dual_exists (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ))
    (hn : isNat ordA (xOf memb φ) k = false) (F : ClassicalFactor) (hFv : F.Valid)
    (hFs : F.Stable) (hFp : F.field.p = R.p) (ψ : φ.1.H →* GL (Fin F.n) F.K)
    (hψsurj : ∀ t ∈ F.group, ∃ g, ψ g = t) (E : FMat)
    (hbij : Function.Bijective (F.coordMap E :
      (Fin (ndk (xOf memb φ) (repOf ordA (xOf memb φ) k)) → ZMod R.p) → Fin F.n → F.K))
    (hψc : ∀ h v, F.coordMap E (s.N (repOf ordA (xOf memb φ) k) h *ᵥ v) =
      (ψ h : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ F.coordMap E v) :
    ∃ Z : (Fin (ndk (xOf memb φ) k) → ZMod R.p) ≃+ (Fin F.n → F.K),
      ∀ g v, Z (s.N k g *ᵥ v) =
        ((((ψ g)⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *ᵥ Z v := by
  have := s.prime
  obtain ⟨hfac, hdual⟩ := s.dual_ne B hk hn
  have hr := (s.jOf_facts B hk).2.2.2.2
  set r := repOf ordA (xOf memb φ) k
  set d := B.S.dual r
  have hdk : B.S.dual k = !d := by
    revert hdual; cases B.S.dual k <;> cases d <;> simp
  have hF' : B.cp.factors[B.S.fac r] ∈ B.cp.factors := List.getElem_mem _
  obtain ⟨hF'v, -⟩ := B.hcp.factors _ hF'
  have hF's := B.hst _ hF'
  let cr := Cl2.coordHom (d := ndk (xOf memb φ) r) hFp E
  have key : ∀ (f1 : B.cp.ι) (_hf1 : f1 = B.S.fac r)
      (e1 : (Fin (ndk (xOf memb φ) k) → ZMod R.p) →+
        (Fin (B.cp.factors[f1]).n → (B.cp.factors[f1]).K)), Function.Bijective e1 →
      (∀ g, ∃ x : B.cp.Cover, (∀ v, e1 (s.N k g *ᵥ v) = natActD B.cp f1 (!d) x *ᵥ e1 v) ∧
        ∀ v, B.S.e r (s.N r g *ᵥ v) = natActD B.cp (B.S.fac r) d x *ᵥ B.S.e r v) →
      ∃ Z : (Fin (ndk (xOf memb φ) k) → ZMod R.p) ≃+ (Fin F.n → F.K),
        ∀ g v, Z (s.N k g *ᵥ v) =
          ((((ψ g)⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *ᵥ Z v := by
    intro f1 hf1
    subst hf1
    intro e1 he1 hrel
    refine dual_coords_exist (s.N k) (s.N r) _ F hF'v hF's hFv hFs d e1 he1 (B.S.e r)
      (B.S.ebij r hr) (fun y => ?_) (fun g => ?_) ψ hψsurj cr hbij hψc
    · obtain ⟨g, hg⟩ := B.S.rel1 (Pi.mulSingle (B.S.fac r) y)
      refine ⟨g, fun v => ?_⟩
      have := hg r hr v
      rw [B.hSN] at this
      rw [this, natActD_eq_natRep, Pi.mulSingle_eq_same]
    · obtain ⟨x, hx1, hx2⟩ := hrel g
      exact ⟨x (B.S.fac r), fun v => by rw [hx2, natActD_eq_natRep],
        fun v => by rw [hx1, natActD_eq_natRep]⟩
  refine key (B.S.fac k) hfac (B.S.e k) (B.S.ebij k hk) fun g => ?_
  obtain ⟨x, hx⟩ := B.S.rel2 g
  refine ⟨x, fun v => ?_, fun v => ?_⟩
  · have := hx k hk v
    rw [B.hSN, hdk] at this
    exact this
  · have := hx r hr v
    rw [B.hSN] at this
    exact this

/-- The decoded inverse matrix of a generator on `X_k`. -/
theorem srcMat_dec {k : ℕ} (hk : k < nbk (xOf memb φ)) {g : ℕ} (hg : g < φ.1.gens.length)
    {σ : Equiv.Perm (Fin φ.1.m)} (hσ : PermRep φ.1.m φ.1.gens[g] σ) :
    decMat (decFp R.p) (ndk (xOf memb φ) k) (ndk (xOf memb φ) k) (srcMat (xOf memb φ) k true g) =
      s.N k (genH φ hg hσ)⁻¹ := by
  have := s.prime
  have h1 : s.N k (genH φ hg hσ) * s.N k (genH φ hg hσ)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  unfold srcMat
  simp only [ite_true]
  rw [s.x1, FpA.decMat_matInvP _ _ (B := s.N k (genH φ hg hσ)⁻¹) (by rw [s.hdec k hk g hg σ hσ]; exact h1),
    s.hdec k hk g hg σ hσ]
  exact Matrix.inv_eq_right_inv h1

/-- **The dual coordinate equations**: a matrix `Y` solves `coordSys k` exactly when its
coordinates are equivariant for the dual action `h ↦ (ψ h)^{-t}`. -/
theorem coordSys_iff (_B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ))
    (hn : isNat ordA (xOf memb φ) k = false) (F : ClassicalFactor)
    (hF : facOf ordA (xOf memb φ) (jOf ordA (xOf memb φ) k) = F) (hFv : F.Valid)
    (hFp : F.field.p = R.p) (ψ : φ.1.H →* GL (Fin F.n) F.K)
    (hgen : ∀ (g : ℕ) (hg : g < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
      (hσ : PermRep φ.1.m φ.1.gens[g] σ),
      decMat F.field.dec F.n F.n (F.gens.getD g []) = (ψ (genH φ hg hσ) : Matrix _ _ _))
    (Y : Matrix (Fin (F.n * F.field.deg)) (Fin (ndk (xOf memb φ) k)) (ZMod R.p)) :
    (∀ AB ∈ coordSys ordA (xOf memb φ) k, decMat (decFp R.p) (F.n * F.field.deg)
        (F.n * F.field.deg) AB.1 * Y = Y * decMat (decFp R.p) (ndk (xOf memb φ) k)
        (ndk (xOf memb φ) k) AB.2) ↔
      ∀ h v, iotaF F.field (Y *ᵥ (s.N k h *ᵥ v)) =
        ((((ψ h)⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *ᵥ iotaF F.field (Y *ᵥ v) := by
  have := s.prime
  have hFvf := hFv.field
  have hng : ngen (xOf memb φ) = φ.1.gens.length := ngen_eq
  have hlab : labB ordA (xOf memb φ) k = (jOf ordA (xOf memb φ) k, true) := by
    unfold labB; rw [hn]; rfl
  have htgt : ∀ g, tgtMat ordA (xOf memb φ) (jOf ordA (xOf memb φ) k) true g =
      FqLA.expandMat F.field F.n F.n (transposeK F.n (F.gens.getD g [])) := by
    intro g; rw [← hF]; rfl
  have hcs : coordSys ordA (xOf memb φ) k = (List.range (ngen (xOf memb φ))).map fun g =>
      (FqLA.expandMat F.field F.n F.n (transposeK F.n (F.gens.getD g [])),
        srcMat (xOf memb φ) k true g) := by
    unfold coordSys; rw [hlab]; simp only [htgt]
  have hinj := (iotaF_bij (n := F.n) hFvf hFp).1
  -- the action of the equations on vectors
  have hact : ∀ (g : ℕ) (hg : g < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
      (hσ : PermRep φ.1.m φ.1.gens[g] σ) (w : Fin (F.n * F.field.deg) → ZMod R.p),
      iotaF F.field
        (decMat (decFp R.p) (F.n * F.field.deg) (F.n * F.field.deg)
          (FqLA.expandMat F.field F.n F.n (transposeK F.n (F.gens.getD g []))) *ᵥ w) =
      ((ψ (genH φ hg hσ) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *ᵥ iotaF F.field w := by
    intro g hg σ hσ w
    rw [iotaF_expand hFvf hFp, decMat_transposeK]
    congr 2
    exact hgen g hg σ hσ
  have hinvT : ∀ h : φ.1.H, ((((ψ h)⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *
      ((ψ h : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ = 1 := by
    intro h
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  constructor
  · intro hAB
    -- on the generators
    have hgenV : ∀ (g : ℕ) (hg : g < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
        (hσ : PermRep φ.1.m φ.1.gens[g] σ) (v : Fin (ndk (xOf memb φ) k) → ZMod R.p),
        iotaF F.field (Y *ᵥ (s.N k (genH φ hg hσ) *ᵥ v)) =
          ((((ψ (genH φ hg hσ))⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *ᵥ
            iotaF F.field (Y *ᵥ v) := by
      intro g hg σ hσ v
      have heq := hAB _ (by rw [hcs]; exact List.mem_map.2 ⟨g, List.mem_range.2 (hng ▸ hg), rfl⟩)
      rw [s.srcMat_dec hk hg hσ] at heq
      have e1 := congrArg (fun M => M *ᵥ (s.N k (genH φ hg hσ) *ᵥ v)) heq
      simp only at e1
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at e1
      have e2 : s.N k (genH φ hg hσ)⁻¹ *ᵥ (s.N k (genH φ hg hσ) *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
      rw [e2] at e1
      have e3 := congrArg (iotaF F.field) e1
      rw [hact g hg σ hσ] at e3
      rw [← e3, Matrix.mulVec_mulVec (iotaF F.field (Y *ᵥ (s.N k (genH φ hg hσ) *ᵥ v))), hinvT,
        Matrix.one_mulVec]
    intro h
    refine forall_of_gens (P := fun h => ∀ v, iotaF F.field (Y *ᵥ (s.N k h *ᵥ v)) =
        ((((ψ h)⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *ᵥ
          iotaF F.field (Y *ᵥ v))
      (fun v => by simp) (fun a b ha hb v => ?_) (fun a ha v => ?_) hgenV h
    · rw [map_mul, ← Matrix.mulVec_mulVec, ha, hb, Matrix.mulVec_mulVec, map_mul, _root_.mul_inv_rev,
        Units.val_mul, Matrix.transpose_mul]
    · have := ha (s.N k a⁻¹ *ᵥ v)
      have e : s.N k a *ᵥ (s.N k a⁻¹ *ᵥ v) = v := by
        rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
      rw [e] at this
      have hT1 : ((ψ a : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *
          ((((ψ a)⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ = 1 := by
        rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.transpose_one]
      rw [this, Matrix.mulVec_mulVec (iotaF F.field (Y *ᵥ (s.N k a⁻¹ *ᵥ v))), map_inv ψ a, inv_inv,
        hT1, Matrix.one_mulVec]
  · intro hY AB hAB
    rw [hcs] at hAB
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hAB
    have hg' : g < φ.1.gens.length := hng ▸ List.mem_range.1 hg
    obtain ⟨σ, hσ⟩ := s.genH_exists hg'
    simp only
    rw [s.srcMat_dec hk hg' hσ]
    refine Matrix.ext_of_mulVec_single fun i => hinj ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hact g hg' σ hσ, hY, map_inv, inv_inv]

/-- **The dual coordinate equations have a nonzero solution.** -/
theorem coordSys_ne_nil (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ))
    (hn : isNat ordA (xOf memb φ) k = false) (F : ClassicalFactor)
    (hF : facOf ordA (xOf memb φ) (jOf ordA (xOf memb φ) k) = F) (hFv : F.Valid)
    (hFs : F.Stable) (hFp : F.field.p = R.p) (ψ : φ.1.H →* GL (Fin F.n) F.K)
    (hψsurj : ∀ t ∈ F.group, ∃ g, ψ g = t)
    (hgen : ∀ (g : ℕ) (hg : g < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
      (hσ : PermRep φ.1.m φ.1.gens[g] σ),
      decMat F.field.dec F.n F.n (F.gens.getD g []) = (ψ (genH φ hg hσ) : Matrix _ _ _)) (E : FMat)
    (hbij : Function.Bijective (F.coordMap E :
      (Fin (ndk (xOf memb φ) (repOf ordA (xOf memb φ) k)) → ZMod R.p) → Fin F.n → F.K))
    (hψc : ∀ h v, F.coordMap E (s.N (repOf ordA (xOf memb φ) k) h *ᵥ v) =
      (ψ h : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ F.coordMap E v) :
    interBasis R.p (F.n * F.field.deg) (ndk (xOf memb φ) k) (coordSys ordA (xOf memb φ) k) ≠ [] := by
  have := s.prime
  obtain ⟨Z, hZ⟩ := s.dual_exists B hk hn F hFv hFs hFp ψ hψsurj E hbij hψc
  have hbi := iotaF_bij (n := F.n) hFv.field hFp
  let si := Function.surjInv hbi.2
  have hsi : ∀ w, iotaF F.field (si w) = w := Function.surjInv_eq hbi.2
  let Zs : (Fin (ndk (xOf memb φ) k) → ZMod R.p) →+ (Fin (F.n * F.field.deg) → ZMod R.p) :=
    AddMonoidHom.mk' (fun v => si (Z v)) (fun v w => hbi.1 (by
      rw [iotaF_add hFv.field hFp, hsi, hsi, hsi, map_add]))
  have hY : ∀ v, iotaF F.field (matOfAdd Zs *ᵥ v) = Z v := by
    intro v; rw [matOfAdd_mulVec]; exact hsi _
  refine interBasis_ne_nil (Y := matOfAdd Zs) ?_
    ((s.coordSys_iff B hk hn F hF hFv hFp ψ hgen _).2 fun h v => by rw [hY, hY, hZ])
  intro h0
  have hp := s.ndk_pos hk
  have e0 : iotaF F.field (0 : Fin (F.n * F.field.deg) → ZMod R.p) = 0 := by
    have := iotaF_add (n := F.n) hFv.field hFp 0 0
    simpa using this
  have h1 := hY (Pi.single ⟨0, hp⟩ 1)
  rw [h0, Matrix.zero_mulVec, e0, ← map_zero Z] at h1
  have h2 := congrFun (Z.injective h1) ⟨0, hp⟩
  simp at h2

omit s in
theorem iotaF_zero {F : FieldPres} {P n : ℕ} (hF : F.Valid) (hP : F.p = P) :
    iotaF F (0 : Fin (n * F.deg) → ZMod P) = 0 := by
  have := iotaF_add (n := n) hF hP 0 0
  simpa using this

/-- **The dual coordinates `dualE k`** are bijective, and `H` acts on them by `(ψ h)^{-t}`. -/
theorem dualE_spec (B : BlkData memb R φ s.N) {k : ℕ} (hk : k < nbk (xOf memb φ))
    (hn : isNat ordA (xOf memb φ) k = false) (F : ClassicalFactor)
    (hF : facOf ordA (xOf memb φ) (jOf ordA (xOf memb φ) k) = F) (hFv : F.Valid)
    (hFs : F.Stable) (hFp : F.field.p = R.p) (ψ : φ.1.H →* GL (Fin F.n) F.K)
    (hψsurj : ∀ t ∈ F.group, ∃ g, ψ g = t)
    (hgen : ∀ (g : ℕ) (hg : g < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
      (hσ : PermRep φ.1.m φ.1.gens[g] σ),
      decMat F.field.dec F.n F.n (F.gens.getD g []) = (ψ (genH φ hg hσ) : Matrix _ _ _)) (E : FMat)
    (hbij : Function.Bijective (F.coordMap E :
      (Fin (ndk (xOf memb φ) (repOf ordA (xOf memb φ) k)) → ZMod R.p) → Fin F.n → F.K))
    (hψc : ∀ h v, F.coordMap E (s.N (repOf ordA (xOf memb φ) k) h *ᵥ v) =
      (ψ h : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ F.coordMap E v) :
    Function.Bijective (F.coordMap (dualE ordA (xOf memb φ) k) :
      (Fin (ndk (xOf memb φ) k) → ZMod R.p) → Fin F.n → F.K) ∧
    ∀ h v, F.coordMap (dualE ordA (xOf memb φ) k) (s.N k h *ᵥ v) =
      ((((ψ h)⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *ᵥ
        F.coordMap (dualE ordA (xOf memb φ) k) v := by
  have := s.prime
  have hne := s.coordSys_ne_nil B hk hn F hF hFv hFs hFp ψ hψsurj hgen E hbij hψc
  have hlab : labB ordA (xOf memb φ) k = (jOf ordA (xOf memb φ) k, true) := by
    unfold labB; rw [hn]; rfl
  have hfd : fdimOf ordA (xOf memb φ) (jOf ordA (xOf memb φ) k) = F.n * F.field.deg := by
    rw [← hF]; rfl
  obtain ⟨w, l, hwl⟩ := List.exists_cons_of_ne_nil hne
  have hw : w ∈ interBasis R.p (F.n * F.field.deg) (ndk (xOf memb φ) k)
      (coordSys ordA (xOf memb φ) k) := by rw [hwl]; exact List.mem_cons_self
  have hdE : decMat (decFp R.p) (F.n * F.field.deg) (ndk (xOf memb φ) k)
      (dualE ordA (xOf memb φ) k) =
        unvecR (decVec (decFp R.p) (F.n * F.field.deg * ndk (xOf memb φ) k) w) := by
    unfold dualE
    rw [hlab, s.x1]
    simp only
    rw [hfd, hwl, List.headD_cons, vecToMatR_dec]
  have hcm : ∀ v, F.coordMap (dualE ordA (xOf memb φ) k) v =
      iotaF F.field (unvecR (decVec (decFp R.p) (F.n * F.field.deg * ndk (xOf memb φ) k) w) *ᵥ v) := by
    intro v; rw [coordMap_eq_iota, hdE]
  have heqv := (s.coordSys_iff B hk hn F hF hFv hFp ψ hgen _).1 (interBasis_sol hw)
  have hequiv : ∀ h v, F.coordMap (dualE ordA (xOf memb φ) k) (s.N k h *ᵥ v) =
      ((((ψ h)⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ *ᵥ
        F.coordMap (dualE ordA (xOf memb φ) k) v := by
    intro h v; rw [hcm, hcm]; exact heqv h v
  refine ⟨?_, hequiv⟩
  -- Schur's lemma
  have : Fact F.field.p.Prime := ⟨hFv.field.prime⟩
  have : Fact (Irreducible F.field.toPoly) := ⟨hFv.field.irreducible⟩
  have : Module.Finite (ZMod F.field.p) F.K := Module.Finite.of_basis (FqLA.powBasis hFv.field)
  have : Finite F.K := Module.finite_of_finite (ZMod F.field.p)
  let _ : Fintype F.K := Fintype.ofFinite _
  have hT : IsClassicalMatrixGroup 64 32 F.group := W3R4.isClassical_stable F hFv hFs
  have hirrK : IrredA (G := φ.1.H) fun h =>
      (Matrix.mulVecLin ((((ψ h)⁻¹ : GL (Fin F.n) F.K) : Matrix (Fin F.n) (Fin F.n) F.K))ᵀ).toAddMonoidHom := by
    intro W hW
    refine dual_addIrred (T := F.group) (fun W' hW' => natural_addIrred hT W' hW') W fun t ht v hv => ?_
    obtain ⟨g, rfl⟩ := hψsurj t ht
    rw [natRep_apply]
    exact hW g v hv
  have hirrX := B.S.irred B.hcp B.hst hk
  let Y := Cl2.coordHom (d := ndk (xOf memb φ) k) hFp (dualE ordA (xOf memb φ) k)
  have hY := schur hirrX hirrK Y (fun g v => by
    simp only [BlkSys.actA_apply, B.hSN, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
    exact hequiv g v) (by
    have h0 := interBasis_ne_zero hw
    by_contra hc
    push Not at hc
    apply h0
    refine Matrix.ext_of_mulVec_single fun i => ?_
    have := hc (Pi.single i 1)
    simp only [Y, Cl2.coordHom_apply, hcm] at this
    rw [Matrix.zero_mulVec]
    exact (iotaF_bij hFv.field hFp).1 (by rw [this, iotaF_zero hFv.field hFp]))
  exact hY

end Setup

end GroupIso.W6R4
