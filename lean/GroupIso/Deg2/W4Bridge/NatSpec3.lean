import GroupIso.Deg2.W4Bridge.NatSpec2

/-!
# The natural modules of a classical core: the classical structure and fixed copies

Correctness of `nmAlg` (`thm:deg3`, `tensor:cubic-targets-semisimple-comparison`): the joint action of `H_D` on the
natural modules is the natural action of the explicit central product of `R4.CoreSub`
(`natClassical`), and restricted to `H_D` the tensor module of the call is a direct sum of fixed
copies of tensor products of at most three natural or dual factors (`natFixedCopies`). Not a
numbered environment; all proved.
-/

namespace GroupIso.W4Bridge

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg GroupIso.Deg2 GroupIso.Deg2.Alg
  GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 Matrix

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {f : CallSt} {gD : List (List ℕ)}

/-! ### The classical structure -/

/-- **The natural modules come from the explicit central product of `R4.CoreSub`** (`tensor:removing-translations-action-kernel`, `tensor:cubic-targets-semisimple-comparison`): every natural module is, equivariantly, the natural or dual module of a
factor (`blockIso`), and `H_D` and the cover induce the same transformations. -/
theorem natClassical (hmemb : MembOK' memb) (hf : Pre f R) (hgp : PermsOK f.1.m gD)
    (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD) :
    ∃ cp : CentralProductPres, cp.Valid R.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧
      ∀ ρN : (k : ℕ) → genGroup f.1.m gD →*
          Matrix (Fin (ndK memb f gD k)) (Fin (ndK memb f gD k)) (ZMod R.p),
        NatRepOKp memb R f gD ρN →
        ∃ (fac : Fin (nmAlg memb (f, gD)).1.length → cp.ι)
          (dual : Fin (nmAlg memb (f, gD)).1.length → Bool)
          (e : ∀ k : Fin (nmAlg memb (f, gD)).1.length,
            (Fin (ndK memb f gD k) → ZMod R.p) ≃+
              (Fin (cp.factors[fac k]).n → (cp.factors[fac k]).K)),
          (∀ x : cp.Cover, ∃ g : genGroup f.1.m gD, ∀ k v,
            e k ((ρN k g).mulVec v) = (natActD cp (fac k) (dual k) x).mulVec (e k v)) ∧
          ∀ g : genGroup f.1.m gD, ∃ x : cp.Cover, ∀ k v,
            e k ((ρN k g).mulVec v) = (natActD cp (fac k) (dual k) x).mulVec (e k v) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  obtain ⟨-, cp, π, hcp, hst, hrange, hnat⟩ := hcore ρ hρ
  refine ⟨cp, hcp, hst, fun ρN hρN => ?_⟩
  obtain ⟨C, N, hN, hC⟩ := natBlockRep' hmemb hf hgp hle hcore hρ
  have key : ∀ k : Fin (nmAlg memb (f, gD)).1.length, ∃ (j : cp.ι) (b : Bool)
      (E : (Fin (ndK memb f gD k) → ZMod R.p) ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)),
      ∀ g x, π x = actImage f R ρ (Subgroup.inclusion hle g) →
        ∀ v, E ((ρN k g).mulVec v) = (natActD cp j b x).mulVec (E v) := by
    intro k
    have hkl : k.1 < (natBlocks (nmData memb (f, gD))).length := length_natDims ▸ k.2
    obtain ⟨hia, -, hX⟩ := natBlock_facts hmemb hf hgp hle hcore hρ (blkK_mem hkl)
    have hia' := hia
    rw [mem_actIdx] at hia'
    obtain ⟨hi, hk0⟩ := hia'
    obtain ⟨k', fac', dual', e', he'⟩ := hnat ⟨(blkK memb f gD k).1, hi⟩ hk0
    have hc := coverRel_core hle hrange (i := ⟨(blkK memb f gD k).1, hi⟩) hk0 he'
    have hirr : IrredN (fun t x =>
        (Matrix.mulVecLin (natActD cp (fac' t) (dual' t) x)).toAddMonoidHom) :=
      fun t W hW => natActD_addIrreducible cp hcp hst (fac' t) (dual' t) W hW
    obtain ⟨hCi, hCr, hCN⟩ := hC k.1 hkl _ rfl
    have hNk : N k.1 = ρN k.1 := natRepOKp_unique hN hρN k.2
    obtain ⟨t, E, hE⟩ := blockIso hc hirr hX hCi hCr (M := ρN k.1) fun g => by
      rw [← hNk]; exact hCN g
    exact ⟨fac' t, dual' t, E, fun g x hx v => hE g x hx v⟩
  choose fac dual e he using key
  refine ⟨fac, dual, e, fun x => ?_, fun g => ?_⟩
  · have hm : π x ∈ π.range := ⟨x, rfl⟩
    rw [hrange] at hm
    obtain ⟨h, hh, hhx⟩ := hm
    exact ⟨⟨h.1, hh⟩, fun k v => he k ⟨h.1, hh⟩ x hhx.symm v⟩
  · have hm : actImage f R ρ (Subgroup.inclusion hle g) ∈ π.range := by
      rw [hrange]; exact ⟨Subgroup.inclusion hle g, g.2, rfl⟩
    obtain ⟨x, hx⟩ := hm
    exact ⟨x, fun k v => he k g x hx v⟩

/-! ### Fixed copies -/

/-- The expansion of a factor of the tensor module of the call: the natural (or dual) modules of
an active factor, or `dim` empty components (fixed copies) for an auxiliary factor. -/
def natEf (memb : PermGrp × List ℕ → Option SLP) (f : CallSt) (gD : List (List ℕ))
    (fc : Factor) : TensorShape :=
  if f.2.1.getD fc.idx 0 = 0 then
    (if fc.dual then (blkIdxOf (nmData memb (f, gD)) fc.idx).map dualSingle
      else (blkIdxOf (nmData memb (f, gD)) fc.idx).map single)
  else List.replicate (f.1.d fc.idx) []

/-- The tensor module over the natural modules. -/
abbrev natShape (memb : PermGrp × List ℕ → Option SLP) (f : CallSt) (gD : List (List ℕ)) :
    TensorShape :=
  expShape (natEf memb f gD) f.1.shape

theorem natShape_degree (hf : Pre f R) (hr : R.r ≤ 3) : (natShape memb f gD).degree ≤ 3 := by
  refine (degree_expShape fun c _ fc _ x hx => ?_).trans (hf.valid.degree.trans hr)
  simp only [natEf] at hx
  split_ifs at hx
  · simp only [List.mem_map] at hx
    obtain ⟨k, -, rfl⟩ := hx
    simp [dualSingle]
  · simp only [List.mem_map] at hx
    obtain ⟨k, -, rfl⟩ := hx
    simp [single]
  · rw [List.eq_of_mem_replicate hx]; simp

theorem natShape_idx : ∀ c ∈ natShape memb f gD, ∀ x ∈ c,
    x.idx < (nmAlg memb (f, gD)).1.length := by
  refine idx_expShape fun c _ fc _ x hx y hy => ?_
  rw [length_natDims]
  simp only [natEf] at hx
  split_ifs at hx
  · simp only [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [dualSingle, List.mem_singleton] at hy
    subst hy
    exact lt_of_mem_blkIdxOf hk
  · simp only [List.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    simp only [single, List.mem_singleton] at hy
    subst hy
    exact lt_of_mem_blkIdxOf hk
  · rw [List.eq_of_mem_replicate hx] at hy; simp at hy

/-- Over `F_p`, Frobenius twists are trivial. -/
theorem factorMat_zmod {q : ℕ} [Fact q.Prime] (d : ℕ → ℕ)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod q)) (fc : Factor) :
    factorMat q d M fc = if fc.dual then ((M fc.idx)⁻¹)ᵀ else M fc.idx := by
  have hT : (M fc.idx).map (· ^ (q ^ fc.twist)) = M fc.idx := by
    ext a b; simp
  unfold factorMat
  simp only [hT]

theorem inv_mul_of_hom {G : Type*} [Group G] {n : ℕ} {K : Type*} [Field K]
    (φ : G →* Matrix (Fin n) (Fin n) K) (g : G) : (φ g)⁻¹ * φ g = 1 := by
  have h : φ g * φ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact Matrix.nonsing_inv_mul _ (Matrix.isUnit_det_of_right_inverse h)

/-- **The factor matrices are similar to their expansions** on `H_D`. -/
theorem natFactor_sim (hmemb : MembOK' memb) (hf : Pre f R) (hgp : PermsOK f.1.m gD)
    (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ)
    (ρN : (k : ℕ) → genGroup f.1.m gD →*
      Matrix (Fin (ndK memb f gD k)) (Fin (ndK memb f gD k)) (ZMod R.p))
    (hρN : NatRepOKp memb R f gD ρN) {fc : Factor} (hfc : fc.idx < nmod f) :
    SimFam (fun g => factorMat R.p f.1.d (fun i => ρ i (Subgroup.inclusion hle g)) fc)
      (fun g => shapeMat R.p (ndK memb f gD) (fun k => ρN k g) (natEf memb f gD fc)) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hF : ∀ g, factorMat R.p f.1.d (fun i => ρ i (Subgroup.inclusion hle g)) fc =
      if fc.dual then ((θD hle ρ fc.idx g)⁻¹)ᵀ else θD hle ρ fc.idx g := fun g => by
    rw [factorMat_zmod]; rfl
  refine (SimFam.of_eq hF).trans ?_
  by_cases hk : f.2.1.getD fc.idx 0 = 0
  · have hia : fc.idx ∈ actIdx (nmData memb (f, gD)) := by
      rw [mem_actIdx]; exact ⟨hfc, hk⟩
    obtain ⟨C, N, hN, hC⟩ := natBlockRep' hmemb hf hgp hle hcore hρ
    have hNρ : ∀ k ∈ blkIdxOf (nmData memb (f, gD)) fc.idx, N k = ρN k := fun k hk' =>
      natRepOKp_unique hN hρN (length_natDims ▸ lt_of_mem_blkIdxOf hk')
    have hnat : SimFam (fun g => θD hle ρ fc.idx g) (fun g => shapeMat R.p (ndK memb f gD)
        (fun k => ρN k g) ((blkIdxOf (nmData memb (f, gD)) fc.idx).map single)) := by
      refine simFam_blocks R.p (ndK memb f gD) (fun k g => ρN k g) (fun g => θD hle ρ fc.idx g)
        (fun k => C fc.idx k) _ (fun k hk' g => ?_) ?_ ?_
      · obtain ⟨-, -, hint⟩ := hC k (lt_of_mem_blkIdxOf hk') fc.idx (fst_of_mem_blkIdxOf hk')
        rw [← hNρ k hk']
        exact (hint g).symm
      · rw [← iSup_blkIdxOf hmemb hf hgp hle hcore hρ hia]
        refine iSup_congr fun k => iSup_congr fun hk' => ?_
        exact (hC k (lt_of_mem_blkIdxOf hk') fc.idx (fst_of_mem_blkIdxOf hk')).2.1
      · rw [shapeDim_singles]
        exact sum_ndK_blkIdxOf hmemb hf hgp hle hcore hρ hia
    have hNinv : ∀ k g, (ρN k g)⁻¹ * ρN k g = 1 := fun k g => inv_mul_of_hom (ρN k) g
    cases hd : fc.dual
    · have hE : natEf memb f gD fc = (blkIdxOf (nmData memb (f, gD)) fc.idx).map single := by
        simp only [natEf, hk, hd, ↓reduceIte, Bool.false_eq_true]
      rw [hE]
      simpa using hnat
    · have hB : ∀ g, IsUnit (shapeMat R.p (ndK memb f gD) (fun k => ρN k g)
          ((blkIdxOf (nmData memb (f, gD)) fc.idx).map single)).det := fun g =>
        Matrix.isUnit_det_of_left_inverse
          (singles_inv_mul R.p (ndK memb f gD) (fun k g => ρN k g) _ g fun k => hNinv k g)
      have hE : natEf memb f gD fc = (blkIdxOf (nmData memb (f, gD)) fc.idx).map dualSingle := by
        simp only [natEf, hk, hd, ↓reduceIte]
      rw [hE]
      simpa using (SimFam.dual hB hnat).trans
        (simFam_dualSingles R.p (ndK memb f gD) (fun k g => ρN k g) _ hNinv)
  · have hk1 : kindOf f (⟨fc.idx, hfc⟩ : Fin (nmod f)) = 1 := by
      have := hf.book.kind_le fc.idx hfc
      show kindOf f fc.idx = 1
      unfold kindOf
      unfold kindOf at this
      omega
    obtain ⟨haux, -⟩ := hcore ρ hρ
    have h1 : ∀ g, θD hle ρ fc.idx g = 1 := fun g => by
      have h1 := haux (Subgroup.inclusion hle g) g.2
      have := congrArg (fun y : ActTgt R f =>
        ((y ⟨fc.idx, hfc⟩ : (Matrix (Fin (f.1.d fc.idx)) (Fin (f.1.d fc.idx)) (ZMod R.p))ˣ) :
          Matrix (Fin (f.1.d fc.idx)) (Fin (f.1.d fc.idx)) (ZMod R.p))) h1
      simp only [W3R4.auxImage_apply_val, hk1, ↓reduceIte] at this
      exact this
    have hE : natEf memb f gD fc = List.replicate (f.1.d fc.idx) [] := by
      simp only [natEf, hk, ↓reduceIte]
    rw [hE]
    simp only [h1, inv_one, Matrix.transpose_one, ite_self]
    exact simFam_one_replicate R.p (ndK memb f gD) (fun k g => ρN k g)

/-- **Fixed copies** (`thm:deg3`): restricted to `H_D`, acting through the inclusion
(the cover `κ` of the local call), the tensor module of the call is isomorphic to the tensor module
`natShape` over the natural modules. -/
theorem natFixedCopies (hmemb : MembOK' memb) (hf : Pre f R) (hgp : PermsOK f.1.m gD)
    (hle : genGroup f.1.m gD ≤ f.1.H) (hcore : CoreSub R f gD)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ)
    (ρN : (k : ℕ) → genGroup f.1.m gD →*
      Matrix (Fin (ndK memb f gD k)) (Fin (ndK memb f gD k)) (ZMod R.p))
    (hρN : NatRepOKp memb R f gD ρN) (κ : genGroup f.1.m gD →* Equiv.Perm (Fin f.1.m))
    (hκ : HomOnGens gD (gD.map (decPerm f.1.m)) κ) :
    ∃ Φ : (Fin f.1.D → ZMod R.p) ≃ₗ[ZMod R.p]
        (Fin (shapeDim (ndK memb f gD) (natShape memb f gD)) → ZMod R.p),
      ∀ (g : genGroup f.1.m gD) (h : f.1.H), h.1 = κ g → ∀ v,
        Φ ((f.1.L ρ h).mulVec v) =
          (shapeMat f.1.field.p (ndK memb f gD) (fun k => ρN k g) (natShape memb f gD)).mulVec
            (Φ v) := by
  have hsim := shapeMat_expShape R.p (ndK memb f gD) (fun k g => ρN k g)
    (fun i g => ρ i (Subgroup.inclusion hle g)) (natEf memb f gD) f.1.shape
    fun c hc fc hfc => natFactor_sim hmemb hf hgp hle hcore hρ ρN hρN
      (hf.valid.factors c hc fc hfc)
  obtain ⟨P, Q, hPQ, hQP, hrel⟩ := hsim
  have hκe : κ = (genGroup f.1.m gD).subtype :=
    homOnGens_eq_monoid hκ (homOnGens_subtype' gD)
  let Φ : (Fin f.1.D → ZMod R.p) ≃ₗ[ZMod R.p]
      (Fin (shapeDim (ndK memb f gD) (natShape memb f gD)) → ZMod R.p) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' P) (Matrix.toLin' Q)
      (LinearMap.ext fun v => by
        show P *ᵥ (Q *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec])
      (LinearMap.ext fun v => by
        have key : ∀ w : Fin (shapeDim f.1.d f.1.shape) → ZMod R.p, Q *ᵥ (P *ᵥ w) = w :=
          fun w => by rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
        exact key v)
  refine ⟨Φ, fun g h hh v => ?_⟩
  have hhg : h = Subgroup.inclusion hle g := by
    apply Subtype.ext
    rw [hh, hκe]
    rfl
  subst hhg
  have key : ∀ w : Fin (shapeDim f.1.d f.1.shape) → ZMod R.p,
      P *ᵥ (shapeMat R.p f.1.d (fun i => ρ i (Subgroup.inclusion hle g)) f.1.shape *ᵥ w) =
        shapeMat R.p (ndK memb f gD) (fun k => ρN k g) (natShape memb f gD) *ᵥ (P *ᵥ w) := by
    intro w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    exact hrel g
  show P *ᵥ (shapeMat f.1.field.p f.1.d (fun i => ρ i (Subgroup.inclusion hle g)) f.1.shape *ᵥ v) =
    shapeMat f.1.field.p (ndK memb f gD) (fun k => ρN k g) (natShape memb f gD) *ᵥ (P *ᵥ v)
  rw [field_p hf]
  exact key v

end GroupIso.W4Bridge
