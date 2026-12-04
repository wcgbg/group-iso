import GroupIso.Deg2.R2.ConvSubstMod

/-!
# The substitution: the factor maps of all modules

`transport:transport-quotient-its-affine-equation`. For a call `f` and presentations `pres` satisfying `SubstHyp`, the factor
maps of the substitution (`etaN`, …, `iotD` of `Deg2/R2/ConvSubstDef.lean`, decoded at the old
and new dimensions `d k`, `d' k`) satisfy, for every module `k` (`famQS`, `famRange`, `famEquiv`,
`famInv`): `η σ = 1`, the sections map into `Ẑ₀`, `η` intertwines the actions on `Ẑ₀`, and
`Ẑ₀` is invariant. A converted module uses `Deg2/R2/ConvSubstMod.lean`; any other module has
identity maps and the same representation.
-/

namespace GroupIso.Deg2.W3Convert

open Matrix GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.Alg

variable {R : RootPar} {f : CallSt} {pres : List (Option AuxPres)}

/-! ### Dimensions -/

section Dims

variable (f pres)

/-- The new dimension of the module `k`. -/
abbrev dN (k : ℕ) : ℕ := (dimsN f pres).getD k 0

theorem dimsN_length : (dimsN f pres).length = f.1.dims.length := by simp [dimsN]

theorem dN_lt {k : ℕ} (hk : k < f.1.dims.length) : dN f pres k = ndim f pres k := by
  unfold dN dimsN; rw [getD_map_range _ _ hk]

theorem dN_ge {k : ℕ} (hk : f.1.dims.length ≤ k) : dN f pres k = 0 := by
  unfold dN; rw [List.getD_eq_default _ _ (by rw [dimsN_length]; exact hk)]

theorem d_ge {k : ℕ} (hk : f.1.dims.length ≤ k) : f.1.d k = 0 := by
  unfold QTMTInst.d; rw [List.getD_eq_default _ _ hk]

variable {f pres}

theorem dN_some {k : ℕ} {pr : AuxPres} (hk : k < f.1.dims.length) (h : pres.getD k none = some pr) :
    dN f pres k = pr.n := by
  rw [dN_lt f pres hk, ndim, h]; rfl

theorem dN_none {k : ℕ} (h : pres.getD k none = none) : dN f pres k = f.1.d k := by
  by_cases hk : k < f.1.dims.length
  · rw [dN_lt f pres hk, ndim, h]; rfl
  · rw [dN_ge f pres (by omega), d_ge f (by omega)]

end Dims

/-! ### The lists of factor maps -/

section Lists

theorem getD_map_of_lt {α β : Type*} {l : List α} (F : α → β) {j : ℕ} (h : j < l.length) (d : β)
    (d' : α) : (l.map F).getD j d = F (l.getD j d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getD_eq_getElem _ _ h]

theorem modList_getD {α : Type*} (f : CallSt) (pres : List (Option AuxPres)) (fb : ℕ → α)
    (body : ℕ → AuxPres → α) {k : ℕ} (hk : k < f.1.dims.length) (dflt : α) :
    ((List.range f.1.dims.length).map fun i => (pres.getD i none).elim (fb i) (body i)).getD k dflt =
      (pres.getD k none).elim (fb k) (body k) := getD_map_range _ _ hk

end Lists

/-! ### Zero-dimensional and identity factors -/

theorem mat_eq_of_rows_zero {K : Type*} {a b : ℕ} (ha : a = 0) (A B : Matrix (Fin a) (Fin b) K) :
    A = B := Matrix.ext fun i _ => absurd i.2 (by omega)

theorem mat_eq_of_cols_zero {K : Type*} {a b : ℕ} (hb : b = 0) (A B : Matrix (Fin a) (Fin b) K) :
    A = B := Matrix.ext fun _ j => absurd j.2 (by omega)

section Id

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {gens : List (List ℕ)}

local notation "I[" r ", " c "] " a => decMat (decFp p) r c (idMatP p a)

theorem idL_mul {a b : ℕ} (hb : b = a) : (I[a, b] a) * (I[b, a] a) = 1 := by
  subst hb; rw [decMat_idMatP, one_mul]

theorem idL_range {a b : ℕ} (hb : b = a) : ∃ X, (I[b, a] a) = (I[b, b] a) * X := by
  subst hb; exact ⟨1, by rw [decMat_idMatP, one_mul]⟩

theorem idL_equiv {a b : ℕ} (hb : b = a) {vals : List FMat}
    {φ : genGroup m gens →* Matrix (Fin b) (Fin b) (ZMod p)}
    {ψ : genGroup m gens →* Matrix (Fin a) (Fin a) (ZMod p)}
    (hφ : HomOnGens gens (vals.map (decMat (decFp p) b b)) φ)
    (hψ : HomOnGens gens (vals.map (decMat (decFp p) a a)) ψ) (h : genGroup m gens) :
    (I[a, b] a) * φ h * (I[b, b] a) = ψ h * (I[a, b] a) * (I[b, b] a) ∧
      (I[a, b] a) * ((φ h)⁻¹)ᵀ * (I[b, b] a) = ((ψ h)⁻¹)ᵀ * (I[a, b] a) * (I[b, b] a) := by
  subst hb
  obtain rfl := homOnGens_unique hφ hψ
  simp only [decMat_idMatP, mul_one, one_mul, and_self]

theorem idL_inv {a b : ℕ} (hb : b = a) (φ : genGroup m gens →* Matrix (Fin b) (Fin b) (ZMod p))
    (h : genGroup m gens) :
    (∃ X, φ h * (I[b, b] a) = (I[b, b] a) * X) ∧
      ∃ X, ((φ h)⁻¹)ᵀ * (I[b, b] a) = (I[b, b] a) * X := by
  subst hb
  simp only [decMat_idMatP, mul_one, one_mul]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

end Id

/-! ### The decoded families -/

section Fam

variable (f pres)


/-- The decoded maps `η` of the factors. -/
noncomputable def etaNf (p : ℕ) (k : ℕ) : Matrix (Fin (f.1.d k)) (Fin (dN f pres k)) (ZMod p) :=
  decMat (decFp p) (f.1.d k) (dN f pres k) ((etaN f pres).getD k [])
/-- The decoded maps `η` of the dual factors. -/
noncomputable def etaDf (p : ℕ) (k : ℕ) : Matrix (Fin (f.1.d k)) (Fin (dN f pres k)) (ZMod p) :=
  decMat (decFp p) (f.1.d k) (dN f pres k) ((etaD f pres).getD k [])
/-- The decoded sections of the factors. -/
noncomputable def sigNf (p : ℕ) (k : ℕ) : Matrix (Fin (dN f pres k)) (Fin (f.1.d k)) (ZMod p) :=
  decMat (decFp p) (dN f pres k) (f.1.d k) ((sigN f pres).getD k [])
/-- The decoded sections of the dual factors. -/
noncomputable def sigDf (p : ℕ) (k : ℕ) : Matrix (Fin (dN f pres k)) (Fin (f.1.d k)) (ZMod p) :=
  decMat (decFp p) (dN f pres k) (f.1.d k) ((sigD f pres).getD k [])
/-- The decoded spanning matrices of `Y`. -/
noncomputable def iotNf (p : ℕ) (k : ℕ) : Matrix (Fin (dN f pres k)) (Fin (dN f pres k)) (ZMod p) :=
  decMat (decFp p) (dN f pres k) (dN f pres k) ((iotN f pres).getD k [])
/-- The decoded spanning matrices of `K^⊥`. -/
noncomputable def iotDf (p : ℕ) (k : ℕ) : Matrix (Fin (dN f pres k)) (Fin (dN f pres k)) (ZMod p) :=
  decMat (decFp p) (dN f pres k) (dN f pres k) ((iotD f pres).getD k [])

end Fam

/-! ### The identities, module by module -/

section Ident

variable {r : ℕ}

theorem pF_eq (hf : Pre f R) : f.1.field.p = R.p := by rw [hf.field]; rfl

theorem etaN_getD (hf : Pre f R) {k : ℕ} (hk : k < f.1.dims.length) :
    (etaN f pres).getD k [] = (pres.getD k none).elim (idMatP R.p (f.1.d k)) fun pr => pr.Q := by
  unfold etaN; rw [modList_getD f pres _ _ hk, pF_eq hf]; rfl

theorem etaD_getD (hf : Pre f R) {k : ℕ} (hk : k < f.1.dims.length) :
    (etaD f pres).getD k [] = (pres.getD k none).elim (idMatP R.p (f.1.d k)) fun pr =>
      transL pr.n (f.1.d k) pr.S := by
  unfold etaD; rw [modList_getD f pres _ _ hk, pF_eq hf]; rfl

theorem sigN_getD (hf : Pre f R) {k : ℕ} (hk : k < f.1.dims.length) :
    (sigN f pres).getD k [] = (pres.getD k none).elim (idMatP R.p (f.1.d k)) fun pr => pr.S := by
  unfold sigN; rw [modList_getD f pres _ _ hk, pF_eq hf]; rfl

theorem sigD_getD (hf : Pre f R) {k : ℕ} (hk : k < f.1.dims.length) :
    (sigD f pres).getD k [] = (pres.getD k none).elim (idMatP R.p (f.1.d k)) fun pr =>
      transL (f.1.d k) pr.n pr.Q := by
  unfold sigD; rw [modList_getD f pres _ _ hk, pF_eq hf]; rfl

theorem iotN_getD (hf : Pre f R) {k : ℕ} (hk : k < f.1.dims.length) :
    (iotN f pres).getD k [] = (pres.getD k none).elim (idMatP R.p (f.1.d k)) fun pr =>
      transL pr.n pr.n pr.Yb := by
  unfold iotN; rw [modList_getD f pres _ _ hk, pF_eq hf]; rfl

theorem iotD_getD (hf : Pre f R) {k : ℕ} (hk : k < f.1.dims.length) :
    (iotD f pres).getD k [] = (pres.getD k none).elim (idMatP R.p (f.1.d k)) fun pr =>
      transL pr.n pr.n pr.Wb := by
  unfold iotD; rw [modList_getD f pres _ _ hk, pF_eq hf]; rfl

/-- **`η σ = 1`**, for every module. -/
theorem famQS (hs : SubstHyp R f pres) (k : ℕ) :
    etaNf f pres R.p k * sigNf f pres R.p k = 1 ∧ etaDf f pres R.p k * sigDf f pres R.p k = 1 := by
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  by_cases hk : k < f.1.dims.length
  · unfold etaNf sigNf etaDf sigDf
    rw [etaN_getD hs.pre hk, sigN_getD hs.pre hk, etaD_getD hs.pre hk, sigD_getD hs.pre hk]
    rcases hpk : pres.getD k none with _ | pr
    · simp only [Option.elim]
      have hb := dN_none (f := f) hpk
      exact ⟨idL_mul hb, idL_mul hb⟩
    · simp only [Option.elim]
      have hP := (hs.conv k pr hpk).2.2.2
      have hb := dN_some hk hpk
      exact ⟨modQS hP rfl hb, modSQ hP rfl hb⟩
  · have := d_ge f (by omega : f.1.dims.length ≤ k)
    exact ⟨mat_eq_of_rows_zero this _ _, mat_eq_of_rows_zero this _ _⟩

/-- **The sections map into `Ẑ₀`**, for every module. -/
theorem famRange (hs : SubstHyp R f pres) (k : ℕ) :
    (∃ X, sigNf f pres R.p k = iotNf f pres R.p k * X) ∧ ∃ X, sigDf f pres R.p k = iotDf f pres R.p k * X := by
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  by_cases hk : k < f.1.dims.length
  · unfold sigNf iotNf sigDf iotDf
    rw [sigN_getD hs.pre hk, iotN_getD hs.pre hk, sigD_getD hs.pre hk, iotD_getD hs.pre hk]
    rcases hpk : pres.getD k none with _ | pr
    · simp only [Option.elim]
      have hb := dN_none (f := f) hpk
      exact ⟨idL_range hb, idL_range hb⟩
    · simp only [Option.elim]
      have hP := (hs.conv k pr hpk).2.2.2
      have hb := dN_some hk hpk
      exact ⟨modS_range hP rfl hb, modQT_range hP rfl hb⟩
  · have := dN_ge f pres (by omega : f.1.dims.length ≤ k)
    exact ⟨⟨0, mat_eq_of_rows_zero this _ _⟩, ⟨0, mat_eq_of_rows_zero this _ _⟩⟩

theorem repsN_getD (hf : Pre f R) {j k : ℕ} (hj : j < f.1.gens.length) (hk : k < f.1.dims.length) :
    ((repsN f pres).getD j []).getD k [] =
      (pres.getD k none).elim ((f.1.reps.getD j []).getD k []) fun pr => pr.2.2.1.getD j [] := by
  have hj' : j < f.1.reps.length := by rw [hf.valid.reps_len]; exact hj
  unfold repsN
  rw [getD_map_range _ _ hj', getD_map_range _ _ hk]

/-- The representation of the new module `k`, read from `repsN`. -/
theorem homN_conv (hf : Pre f R) {k : ℕ} (hk : k < f.1.dims.length) {pr : AuxPres}
    (hpk : pres.getD k none = some pr) (hlen : pr.mats.length = f.1.gens.length)
    {φ : f.1.H →* Matrix (Fin (dN f pres k)) (Fin (dN f pres k)) (ZMod R.p)}
    (hφ : HomOnGens f.1.gens ((repsN f pres).map fun rr =>
      decMat (decFp R.p) (dN f pres k) (dN f pres k) (rr.getD k [])) φ) :
    HomOnGens f.1.gens (pr.mats.map (decMat (decFp R.p) (dN f pres k) (dN f pres k))) φ := by
  refine homOnGens_congr (fun j hj => ?_) hφ
  have hjr : j < (repsN f pres).length := by
    simp only [repsN, List.length_map, List.length_range]; rw [hf.valid.reps_len]; exact hj
  rw [getD_map_of_lt _ hjr _ [], getD_map_of_lt _ (by rw [hlen]; exact hj) _ [],
    repsN_getD hf hj hk, hpk]
  rfl

theorem homN_kept (hf : Pre f R) {k : ℕ} (hk : k < f.1.dims.length)
    (hpk : pres.getD k none = none)
    {φ : f.1.H →* Matrix (Fin (dN f pres k)) (Fin (dN f pres k)) (ZMod R.p)}
    (hφ : HomOnGens f.1.gens ((repsN f pres).map fun rr =>
      decMat (decFp R.p) (dN f pres k) (dN f pres k) (rr.getD k [])) φ) :
    HomOnGens f.1.gens ((colOf f k).map (decMat (decFp R.p) (dN f pres k) (dN f pres k))) φ := by
  refine homOnGens_congr (fun j hj => ?_) hφ
  have hjr : j < (repsN f pres).length := by
    simp only [repsN, List.length_map, List.length_range]; rw [hf.valid.reps_len]; exact hj
  have hjc : j < (colOf f k).length := by
    simp only [colOf, List.length_map]; rw [hf.valid.reps_len]; exact hj
  rw [getD_map_of_lt _ hjr _ [], getD_map_of_lt _ hjc _ [], repsN_getD hf hj hk, hpk]
  simp only [colOf, Option.elim]
  rw [getD_map_of_lt _ (by rw [hf.valid.reps_len]; exact hj) _ []]

theorem homF (_hf : Pre f R) {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ) {k : ℕ} (hk : k < f.1.dims.length) :
    HomOnGens f.1.gens ((colOf f k).map (decMat (decFp R.p) (f.1.d k) (f.1.d k))) (ρ k) := by
  have := hρ k hk
  simpa [colOf, List.map_map, Function.comp_def] using this

/-- **`η` intertwines the actions on `Ẑ₀`**, for every module. -/
theorem famEquiv (hs : SubstHyp R f pres)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ)
    {ρ' : (i : ℕ) → f.1.H →* Matrix (Fin (dN f pres i)) (Fin (dN f pres i)) (ZMod R.p)}
    (hρ' : (instN f pres r).RepOK (decFp R.p) ρ') (k : ℕ) (h : f.1.H) :
    etaNf f pres R.p k * ρ' k h * iotNf f pres R.p k = ρ k h * etaNf f pres R.p k * iotNf f pres R.p k ∧
      etaDf f pres R.p k * ((ρ' k h)⁻¹)ᵀ * iotDf f pres R.p k =
        ((ρ k h)⁻¹)ᵀ * etaDf f pres R.p k * iotDf f pres R.p k := by
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  by_cases hk : k < f.1.dims.length
  · have hφ := hρ' k (by simpa [instN, updI, dimsN_length] using hk)
    unfold etaNf iotNf etaDf iotDf
    rw [etaN_getD hs.pre hk, iotN_getD hs.pre hk, etaD_getD hs.pre hk, iotD_getD hs.pre hk]
    rcases hpk : pres.getD k none with _ | pr
    · simp only [Option.elim]
      exact idL_equiv (dN_none hpk) (homN_kept hs.pre hk hpk hφ) (homF hs.pre hρ hk) h
    · simp only [Option.elim]
      have hP := (hs.conv k pr hpk).2.2.2
      have hb := dN_some hk hpk
      have hφ' := homN_conv hs.pre hk hpk hP.mats_len hφ
      exact ⟨modEquivN hP rfl hb (homF hs.pre hρ hk) hφ' h,
        modEquivD hP rfl hb (homF hs.pre hρ hk) hφ' h⟩
  · have := d_ge f (by omega : f.1.dims.length ≤ k)
    exact ⟨mat_eq_of_rows_zero this _ _, mat_eq_of_rows_zero this _ _⟩

/-- **`Ẑ₀` is invariant**, for every module. -/
theorem famInv (hs : SubstHyp R f pres)
    {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod R.p)}
    (hρ : f.1.RepOK (decFp R.p) ρ)
    {ρ' : (i : ℕ) → f.1.H →* Matrix (Fin (dN f pres i)) (Fin (dN f pres i)) (ZMod R.p)}
    (hρ' : (instN f pres r).RepOK (decFp R.p) ρ') (k : ℕ) (h : f.1.H) :
    (∃ X, ρ' k h * iotNf f pres R.p k = iotNf f pres R.p k * X) ∧
      ∃ X, ((ρ' k h)⁻¹)ᵀ * iotDf f pres R.p k = iotDf f pres R.p k * X := by
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  by_cases hk : k < f.1.dims.length
  · have hφ := hρ' k (by simpa [instN, updI, dimsN_length] using hk)
    unfold iotNf iotDf
    rw [iotN_getD hs.pre hk, iotD_getD hs.pre hk]
    rcases hpk : pres.getD k none with _ | pr
    · simp only [Option.elim]
      exact idL_inv (dN_none hpk) _ h
    · simp only [Option.elim]
      have hP := (hs.conv k pr hpk).2.2.2
      have hb := dN_some hk hpk
      have hφ' := homN_conv hs.pre hk hpk hP.mats_len hφ
      exact ⟨modInvN hP rfl hb (homF hs.pre hρ hk) hφ' h,
        modInvD hP rfl hb (homF hs.pre hρ hk) hφ' h⟩
  · have := dN_ge f pres (by omega : f.1.dims.length ≤ k)
    exact ⟨⟨0, mat_eq_of_rows_zero this _ _⟩, ⟨0, mat_eq_of_rows_zero this _ _⟩⟩

end Ident

end GroupIso.Deg2.W3Convert
