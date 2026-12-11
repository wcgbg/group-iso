import GroupIso.GroupIsoSec.ModuleTransport.LiftBlocks
import GroupIso.GroupIsoSec.ModuleTransport.Semisimple

/-!
# The coset-level lifting argument

`group:lifting-the-triples`, in the proof of `group:module-transport`: "For a liftable witness and each
liftable source generator, find the off-diagonal block `t` … The kernel of the map to triples
consists of the shears … A basis of this space gives the remaining generators of the full source
stabilizer."

* `compat_lowerZero`: a compatible pair is block upper triangular in the adapted bases;
* `projHom`: the map from the source stabilizer to the triples, `(α, g) ↦ (u, v, g)` with
  `P⁻¹ α P = [[u, t], [0, v]]`, is a group homomorphism;
* `closure_lifts_eq`: the lifts of generators of the stabilizer of the liftable triples, together
  with generators of the kernel of `projHom` (the shears), generate the full source stabilizer;
  with a compatible lift of the witness this is the complete coset of compatible pairs.
-/

namespace GroupIso.GroupIsoSec.ModAlg2

open GroupIso.GroupIsoSec.ModAlg Matrix GroupIso.CayleyTable

theorem adapt_mul {K : Type*} [Field K] {a : ℕ} {P P' P'' : Matrix (Fin a) (Fin a) K}
    (hP' : IsUnit P') (A B : Matrix (Fin a) (Fin a) K) :
    P''⁻¹ * (A * B) * P = (P''⁻¹ * A * P') * (P'⁻¹ * B * P) := by
  have hdet : IsUnit P'.det := (Matrix.isUnit_iff_isUnit_det P').1 hP'
  calc P''⁻¹ * (A * B) * P = P''⁻¹ * A * (P' * P'⁻¹) * B * P := by
        rw [Matrix.mul_nonsing_inv P' hdet, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (P''⁻¹ * A * P') * (P'⁻¹ * B * P) := by simp only [Matrix.mul_assoc]

section Coset

variable {I : ModuleCompatInst} {d : SocleOut × SocleOut} [Fact I.base.p.Prime]
  {hQ : IsGroupTable I.base.Q}
  {θ θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

/-- **A compatible pair is block upper triangular** in bases adapted to the socles. -/
theorem compat_lowerZero {s : ℕ} {P P' : Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
    (hP' : IsUnit P') (hcol : letI := hQ.group; colSpan s P = socle θ)
    (hcol' : letI := hQ.group; colSpan s P' = socle θ') {w : I.X}
    (hw : w ∈ I.Compatible hQ θ θ' β) : LowerZero s (P'⁻¹ * w.1.val * P) := by
  let := hQ.group
  obtain ⟨hg, hc⟩ := hw
  set σ := β ⟨w.2, hg⟩
  have hinv : (w.1⁻¹).val * w.1.val = 1 := by simp
  have hinv' : w.1.val * (w.1⁻¹).val = 1 := by simp
  have hB : ∀ q, (w.1⁻¹).val * θ' q = θ (σ.symm q) * (w.1⁻¹).val := fun q => by
    have h := hc (σ.symm q)
    rw [MulEquiv.apply_symm_apply] at h
    calc (w.1⁻¹).val * θ' q = (w.1⁻¹).val * θ' q * w.1.val * (w.1⁻¹).val := by
          rw [Matrix.mul_assoc _ w.1.val, hinv', Matrix.mul_one]
      _ = (w.1⁻¹).val * (w.1.val * θ (σ.symm q)) * (w.1⁻¹).val := by
          rw [h, Matrix.mul_assoc _ (θ' q)]
      _ = θ (σ.symm q) * (w.1⁻¹).val := by
          rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  exact lowerZero_of_compat hP' hcol hcol' hinv hinv' σ.surjective σ.symm.surjective hc hB

/-- The inverse of a compatible pair is block upper triangular too. -/
theorem compat_lowerZero_inv {s : ℕ} {P P' : Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
    (hP : IsUnit P) (hcol : letI := hQ.group; colSpan s P = socle θ)
    (hcol' : letI := hQ.group; colSpan s P' = socle θ') {w : I.X}
    (hw : w ∈ I.Compatible hQ θ θ' β) : LowerZero s (P⁻¹ * (w.1⁻¹).val * P') := by
  let := hQ.group
  obtain ⟨hg, hc⟩ := hw
  set σ := β ⟨w.2, hg⟩
  have hinv : (w.1⁻¹).val * w.1.val = 1 := by simp
  have hinv' : w.1.val * (w.1⁻¹).val = 1 := by simp
  have hB : ∀ q, (w.1⁻¹).val * θ' q = θ (σ.symm q) * (w.1⁻¹).val := fun q => by
    have h := hc (σ.symm q)
    rw [MulEquiv.apply_symm_apply] at h
    calc (w.1⁻¹).val * θ' q = (w.1⁻¹).val * θ' q * w.1.val * (w.1⁻¹).val := by
          rw [Matrix.mul_assoc _ w.1.val, hinv', Matrix.mul_one]
      _ = (w.1⁻¹).val * (w.1.val * θ (σ.symm q)) * (w.1⁻¹).val := by
          rw [h, Matrix.mul_assoc _ (θ' q)]
      _ = θ (σ.symm q) * (w.1⁻¹).val := by
          rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  exact lowerZero_of_compat hP hcol' hcol hinv' hinv σ.symm.surjective σ.surjective hB hc

variable (hs : d.1.s ≤ I.a) (hP : IsUnit (srcP I d))
  (hcol : letI := hQ.group; colSpan d.1.s (srcP I d) = socle θ)
include hs hP hcol

omit hs in
theorem srcStab_lowerZero {y : I.X} (hy : y ∈ srcStab I hQ θ β) :
    LowerZero d.1.s ((srcP I d)⁻¹ * y.1.val * srcP I d) :=
  compat_lowerZero hP hcol hcol hy

/-- The upper left block of an element of the source stabilizer, as a unit. -/
noncomputable def unitUL (y : srcStab I hQ θ β) : GL (Fin d.1.s) (ZMod I.base.p) where
  val := upperLeft d.1.s ((srcP I d)⁻¹ * y.1.1.val * srcP I d)
  inv := upperLeft d.1.s ((srcP I d)⁻¹ * (y⁻¹).1.1.val * srcP I d)
  val_inv := by
    rw [← upperLeft_mul hs (srcStab_lowerZero hP hcol (y⁻¹).2), ← adapt_mul hP]
    simp [upperLeft_one hs, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP)]
  inv_val := by
    rw [← upperLeft_mul hs (srcStab_lowerZero hP hcol y.2), ← adapt_mul hP]
    simp [upperLeft_one hs, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP)]

/-- The lower right block of an element of the source stabilizer, as a unit. -/
noncomputable def unitLR (y : srcStab I hQ θ β) : GL (Fin (I.a - d.1.s)) (ZMod I.base.p) where
  val := lowerRight d.1.s ((srcP I d)⁻¹ * y.1.1.val * srcP I d)
  inv := lowerRight d.1.s ((srcP I d)⁻¹ * (y⁻¹).1.1.val * srcP I d)
  val_inv := by
    rw [← lowerRight_mul (srcStab_lowerZero hP hcol y.2), ← adapt_mul hP]
    simp [lowerRight_one, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP)]
  inv_val := by
    rw [← lowerRight_mul (srcStab_lowerZero hP hcol (y⁻¹).2), ← adapt_mul hP]
    simp [lowerRight_one, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP)]

/-- **The map from the source stabilizer to the triples** (`group:lifting-the-triples`). -/
noncomputable def projHom : srcStab I hQ θ β →* Triple I d where
  toFun y := (unitUL hs hP hcol y, unitLR hP hcol y, y.1.2)
  map_one' := by
    refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) rfl)
    · show upperLeft d.1.s ((srcP I d)⁻¹ * (1 : GL (Fin I.a) (ZMod I.base.p)).val * srcP I d) = 1
      simp [upperLeft_one hs, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP)]
    · show lowerRight d.1.s ((srcP I d)⁻¹ * (1 : GL (Fin I.a) (ZMod I.base.p)).val * srcP I d) = 1
      simp [lowerRight_one, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hP)]
  map_mul' y z := by
    refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) rfl)
    · show upperLeft d.1.s ((srcP I d)⁻¹ * (y.1.1 * z.1.1).val * srcP I d) =
        upperLeft d.1.s ((srcP I d)⁻¹ * y.1.1.val * srcP I d) *
          upperLeft d.1.s ((srcP I d)⁻¹ * z.1.1.val * srcP I d)
      rw [Units.val_mul, adapt_mul hP, upperLeft_mul hs (srcStab_lowerZero hP hcol z.2)]
    · show lowerRight d.1.s ((srcP I d)⁻¹ * (y.1.1 * z.1.1).val * srcP I d) =
        lowerRight d.1.s ((srcP I d)⁻¹ * y.1.1.val * srcP I d) *
          lowerRight d.1.s ((srcP I d)⁻¹ * z.1.1.val * srcP I d)
      rw [Units.val_mul, adapt_mul hP, lowerRight_mul (srcStab_lowerZero hP hcol y.2)]

theorem projHom_val (y : srcStab I hQ θ β) :
    (projHom hs hP hcol y).1.val = upperLeft d.1.s ((srcP I d)⁻¹ * y.1.1.val * srcP I d) ∧
      (projHom hs hP hcol y).2.1.val = lowerRight d.1.s ((srcP I d)⁻¹ * y.1.1.val * srcP I d) ∧
      (projHom hs hP hcol y).2.2 = y.1.2 :=
  ⟨rfl, rfl, rfl⟩

/-- **The coset-level lifting argument** (`group:lifting-the-triples`). Let `w` be a compatible pair
whose triple is `w_T`, and let the triples `kTs` generate the stabilizer
`{h : w_T h liftable}` of the liftable triples. If `xs` are elements of the source stabilizer with
the triples `kTs`, and `sh` generate the kernel of the map to triples (the shears), then `xs` and
`sh` generate the source stabilizer: together with `w` they give the complete coset of
compatible pairs. -/
theorem closure_lifts_eq (hP' : IsUnit (tgtP I d))
    (hcol' : letI := hQ.group; colSpan d.1.s (tgtP I d) = socle θ')
    (wT : Triple I d) (kTs : List (Triple I d))
    (hcl : ∀ h, h ∈ Subgroup.closure {k | k ∈ kTs} ↔
      h ∈ tripleGroup I d ∧ wT * h ∈ Liftable I d hQ θ θ' β)
    {w : I.X} (hw : w ∈ I.Compatible hQ θ θ' β)
    (hwT : upperLeft d.1.s ((tgtP I d)⁻¹ * w.1.val * srcP I d) = wT.1.val ∧
      lowerRight d.1.s ((tgtP I d)⁻¹ * w.1.val * srcP I d) = wT.2.1.val ∧ w.2 = wT.2.2)
    (xs : List I.X) (hxs : ∀ x ∈ xs, x ∈ srcStab I hQ θ β)
    (hxk : ∀ k ∈ kTs, ∃ x ∈ xs,
      upperLeft d.1.s ((srcP I d)⁻¹ * x.1.val * srcP I d) = k.1.val ∧
      lowerRight d.1.s ((srcP I d)⁻¹ * x.1.val * srcP I d) = k.2.1.val ∧ x.2 = k.2.2)
    (sh : List I.X) (hsh : ∀ x ∈ sh, x ∈ srcStab I hQ θ β)
    (hker : ∀ y ∈ srcStab I hQ θ β,
      upperLeft d.1.s ((srcP I d)⁻¹ * y.1.val * srcP I d) = 1 →
      lowerRight d.1.s ((srcP I d)⁻¹ * y.1.val * srcP I d) = 1 → y.2 = 1 →
        y ∈ Subgroup.closure {x | x ∈ sh}) :
    ∀ y, y ∈ Subgroup.closure {x | x ∈ xs ++ sh} ↔
      y ∈ Subgroup.prod ⊤ I.base.Γ ∧ w * y ∈ I.Compatible hQ θ θ' β := by
  let := hQ.group
  have hdet' : IsUnit (tgtP I d).det := (Matrix.isUnit_iff_isUnit_det _).1 hP'
  have hdet : IsUnit (srcP I d).det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  have hle : Subgroup.closure {x | x ∈ xs ++ sh} ≤ srcStab I hQ θ β :=
    (Subgroup.closure_le _).2 fun x hx => (List.mem_append.1 hx).elim (hxs x) (hsh x)
  intro y
  constructor
  · intro hy
    exact ⟨srcStab_le_prod (hle hy), (mul_mem_compatible_iff hw y).2 (hle hy)⟩
  rintro ⟨-, hwy⟩
  have hy : y ∈ srcStab I hQ θ β := (mul_mem_compatible_iff hw y).1 hwy
  let τ := projHom hs hP hcol (β := β)
  -- the triple of `y` is in the stabilizer of the liftable triples
  have hyT : τ ⟨y, hy⟩ ∈ Subgroup.closure {k | k ∈ kTs} := by
    refine (hcl _).2 ⟨⟨Subgroup.mem_top _, Subgroup.mem_top _, hy.1⟩, ?_⟩
    obtain ⟨hg, hc⟩ := hwy
    set A := (tgtP I d)⁻¹ * (w * y).1.val * srcP I d
    have hA : LowerZero d.1.s A := compat_lowerZero hP' hcol hcol' ⟨hg, hc⟩
    have hwz : LowerZero d.1.s ((tgtP I d)⁻¹ * w.1.val * srcP I d) := compat_lowerZero hP' hcol hcol' hw
    have hyz := srcStab_lowerZero hP hcol hy
    have hAeq : A = ((tgtP I d)⁻¹ * w.1.val * srcP I d) * ((srcP I d)⁻¹ * y.1.val * srcP I d) := by
      simp only [A, Prod.fst_mul, Units.val_mul]
      exact adapt_mul hP _ _
    have hU : (wT * τ ⟨y, hy⟩).1.val = upperLeft d.1.s A := by
      rw [hAeq, upperLeft_mul hs hyz, Prod.fst_mul, Units.val_mul, ← hwT.1]
      rfl
    have hV : (wT * τ ⟨y, hy⟩).2.1.val = lowerRight d.1.s A := by
      rw [hAeq, lowerRight_mul hwz, Prod.snd_mul, Prod.fst_mul, Units.val_mul, ← hwT.2.1]
      rfl
    have hG : (wT * τ ⟨y, hy⟩).2.2 = (w * y).2 := by
      rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_mul, ← hwT.2.2]
      rfl
    have hL : liftMat I d (wT * τ ⟨y, hy⟩) (upperRight d.1.s A) = (w * y).1.val := by
      rw [liftMat, hU, hV, blockMat_eq hs hA]
      simp only [A, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet', Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    refine ⟨hG ▸ hg, upperRight d.1.s A, by rw [hL]; exact (w * y).1.isUnit, fun q => ?_⟩
    rw [hL]
    have key : ∀ (g : Equiv.Perm (Fin I.base.m)) (hg1 : g ∈ I.base.Γ), g = (w * y).2 →
        (w * y).1.val * θ q = θ' (β ⟨g, hg1⟩ q) * (w * y).1.val := by
      rintro g hg1 rfl
      exact hc q
    exact key _ _ hG
  -- a product of lifts with the same triple
  let xs' : Set (srcStab I hQ θ β) := {x | x.1 ∈ xs}
  have hmap : Subgroup.closure {k | k ∈ kTs} ≤ (Subgroup.closure xs').map τ := by
    refine (Subgroup.closure_le _).2 fun k hk => ?_
    obtain ⟨x, hx, h1, h2, h3⟩ := hxk k hk
    refine ⟨⟨x, hxs x hx⟩, Subgroup.subset_closure hx, ?_⟩
    exact Prod.ext (Units.ext h1) (Prod.ext (Units.ext h2) h3)
  obtain ⟨z, hz, hzy⟩ := hmap hyT
  -- the remaining factor is in the kernel
  have he : (z⁻¹ * ⟨y, hy⟩ : srcStab I hQ θ β).1 ∈ Subgroup.closure {x | x ∈ sh} := by
    have h1 : τ (z⁻¹ * ⟨y, hy⟩) = 1 := by rw [map_mul, map_inv, hzy, inv_mul_cancel]
    obtain ⟨hU, hV, hG⟩ := projHom_val hs hP hcol (z⁻¹ * ⟨y, hy⟩)
    refine hker _ (z⁻¹ * ⟨y, hy⟩).2 ?_ ?_ ?_
    · rw [← hU]; exact congrArg (fun t : Triple I d => t.1.val) h1
    · rw [← hV]; exact congrArg (fun t : Triple I d => t.2.1.val) h1
    · rw [← hG]; exact congrArg (fun t : Triple I d => t.2.2) h1
  have hz' : z.1 ∈ Subgroup.closure {x | x ∈ xs} := by
    have : (Subgroup.closure xs').map (srcStab I hQ θ β).subtype ≤
        Subgroup.closure {x | x ∈ xs} := by
      rw [MonoidHom.map_closure]
      exact Subgroup.closure_mono fun x ⟨x', hx', hxx⟩ => hxx ▸ hx'
    exact this ⟨z, hz, rfl⟩
  have hy' : y = z.1 * (z⁻¹ * ⟨y, hy⟩ : srcStab I hQ θ β).1 := by
    show y = z.1 * (z.1⁻¹ * y)
    rw [mul_inv_cancel_left]
  rw [hy']
  refine Subgroup.mul_mem _ (Subgroup.closure_mono (fun x hx => ?_) hz')
    (Subgroup.closure_mono (fun x hx => ?_) he)
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ hx

/-- **The triple of a compatible pair is liftable** (`group:lifting-the-triples`). -/
theorem compat_triple (hP' : IsUnit (tgtP I d))
    (hcol' : letI := hQ.group; colSpan d.1.s (tgtP I d) = socle θ') {y : I.X}
    (hy : y ∈ I.Compatible hQ θ θ' β) :
    ∃ yT : Triple I d, yT ∈ tripleGroup I d ∧ yT ∈ Liftable I d hQ θ θ' β := by
  let := hQ.group
  have hdet' : IsUnit (tgtP I d).det := (Matrix.isUnit_iff_isUnit_det _).1 hP'
  have hdet : IsUnit (srcP I d).det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  set A := (tgtP I d)⁻¹ * y.1.val * srcP I d
  set B := (srcP I d)⁻¹ * (y.1⁻¹).val * tgtP I d
  have hA : LowerZero d.1.s A := compat_lowerZero hP' hcol hcol' hy
  have hB : LowerZero d.1.s B := compat_lowerZero_inv hP hcol hcol' hy
  have hAB : A * B = 1 := by
    rw [← adapt_mul hP, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hdet']
  have hBA : B * A = 1 := by
    rw [← adapt_mul hP', ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one,
      Matrix.nonsing_inv_mul _ hdet]
  let u : GL (Fin d.1.s) (ZMod I.base.p) := ⟨upperLeft d.1.s A, upperLeft d.1.s B,
    by rw [← upperLeft_mul hs hB, hAB, upperLeft_one hs],
    by rw [← upperLeft_mul hs hA, hBA, upperLeft_one hs]⟩
  let v : GL (Fin (I.a - d.1.s)) (ZMod I.base.p) := ⟨lowerRight d.1.s A, lowerRight d.1.s B,
    by rw [← lowerRight_mul hA, hAB, lowerRight_one],
    by rw [← lowerRight_mul hB, hBA, lowerRight_one]⟩
  have hL : liftMat I d (u, v, y.2) (upperRight d.1.s A) = y.1.val := by
    show tgtP I d * blockMat d.1.s (upperLeft d.1.s A) (upperRight d.1.s A) (lowerRight d.1.s A) *
      (srcP I d)⁻¹ = y.1.val
    rw [blockMat_eq hs hA]
    simp only [A, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet', Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  obtain ⟨hg, hc⟩ := hy
  exact ⟨(u, v, y.2), ⟨Subgroup.mem_top _, Subgroup.mem_top _, hg⟩, hg, upperRight d.1.s A,
    by rw [hL]; exact y.1.isUnit, fun q => by rw [hL]; exact hc q⟩

/-- **Liftable generators lift with the source on both sides** (`group:lifting-the-triples`): if `w` is a
compatible lift of `w_T` and `w_T k` is liftable, then `k` is liftable for the source on both
sides. -/
theorem liftable_src (hP' : IsUnit (tgtP I d))
    (hcol' : letI := hQ.group; colSpan d.1.s (tgtP I d) = socle θ') {wT k : Triple I d}
    {α₀ : GL (Fin I.a) (ZMod I.base.p)} (hw : (α₀, wT.2.2) ∈ I.Compatible hQ θ θ' β)
    (hwT : upperLeft d.1.s ((tgtP I d)⁻¹ * α₀.val * srcP I d) = wT.1.val ∧
      lowerRight d.1.s ((tgtP I d)⁻¹ * α₀.val * srcP I d) = wT.2.1.val)
    (hwk : wT * k ∈ Liftable I d hQ θ θ' β) :
    k ∈ Liftable (srcInst I) (d.1, d.1) hQ θ θ β := by
  let := hQ.group
  have hdet' : IsUnit (tgtP I d).det := (Matrix.isUnit_iff_isUnit_det _).1 hP'
  have hdet : IsUnit (srcP I d).det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  obtain ⟨hg₁, t₁, hu₁, hc₁⟩ := hwk
  set α₁ := hu₁.unit
  have hα₁ : α₁.val = liftMat I d (wT * k) t₁ := hu₁.unit_spec
  set y : I.X := (α₀⁻¹ * α₁, k.2.2)
  have hwy : (α₀, wT.2.2) * y = (α₁, (wT * k).2.2) := by
    simp only [y, Prod.mk_mul_mk, mul_inv_cancel_left]
    rfl
  have hy : y ∈ srcStab I hQ θ β := by
    refine (mul_mem_compatible_iff hw y).1 ?_
    rw [hwy]
    exact ⟨hg₁, fun q => by rw [hα₁]; exact hc₁ q⟩
  have hyz := srcStab_lowerZero hP hcol hy
  have hwz : LowerZero d.1.s ((tgtP I d)⁻¹ * α₀.val * srcP I d) :=
    compat_lowerZero hP' hcol hcol' hw
  have hblk : (tgtP I d)⁻¹ * α₁.val * srcP I d =
      blockMat d.1.s (wT * k).1.val t₁ (wT * k).2.1.val := by
    rw [hα₁, liftMat]
    simp only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet', Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  have hprod : (tgtP I d)⁻¹ * α₁.val * srcP I d =
      ((tgtP I d)⁻¹ * α₀.val * srcP I d) * ((srcP I d)⁻¹ * y.1.val * srcP I d) := by
    have : α₁.val = α₀.val * y.1.val := by
      rw [← Units.val_mul]
      show α₁.val = (α₀ * (α₀⁻¹ * α₁)).val
      rw [mul_inv_cancel_left]
    rw [this]
    exact adapt_mul hP _ _
  have hU : k.1.val = upperLeft d.1.s ((srcP I d)⁻¹ * y.1.val * srcP I d) := by
    have h1 := congrArg (upperLeft d.1.s) (hblk.symm.trans hprod)
    rw [blockMat_upperLeft hs, upperLeft_mul hs hyz, hwT.1, Prod.fst_mul, Units.val_mul] at h1
    have h2 := congrArg (fun X => (wT.1⁻¹).val * X) h1
    simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_left, inv_mul_cancel,
      Units.val_one, Matrix.one_mul] at h2
    exact h2
  have hV : k.2.1.val = lowerRight d.1.s ((srcP I d)⁻¹ * y.1.val * srcP I d) := by
    have h1 := congrArg (lowerRight d.1.s) (hblk.symm.trans hprod)
    rw [blockMat_lowerRight, lowerRight_mul hwz, hwT.2, Prod.snd_mul, Prod.fst_mul,
      Units.val_mul] at h1
    have h2 := congrArg (fun X => (wT.2.1⁻¹).val * X) h1
    simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_left, inv_mul_cancel,
      Units.val_one, Matrix.one_mul] at h2
    exact h2
  have hL0 : srcP I d * blockMat d.1.s k.1.val
      (upperRight d.1.s ((srcP I d)⁻¹ * y.1.val * srcP I d)) k.2.1.val * (srcP I d)⁻¹ =
        y.1.val := by
    rw [hU, hV, blockMat_eq hs hyz]
    simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
  have hL : liftMat (srcInst I) (d.1, d.1) k
      (upperRight d.1.s ((srcP I d)⁻¹ * y.1.val * srcP I d)) = y.1.val := hL0
  obtain ⟨hg, hc⟩ := hy
  exact ⟨hg, _, by rw [hL]; exact y.1.isUnit, fun q => by rw [hL]; exact hc q⟩

end Coset

end GroupIso.GroupIsoSec.ModAlg2
