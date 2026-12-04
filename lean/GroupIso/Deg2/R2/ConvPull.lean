import GroupIso.Deg2.R2.ConvTensor

/-!
# Pulling an equation back along a substitution map

`transport:preimage-quotient` and `transport:transport-quotient-its-affine-equation` (Appendix
`rewrite:conversion`, "Transport the quotient and its affine equation").

Let `η : F_p^{D'} → F_p^D` and `σ : F_p^D → F_p^{D'}` with `η σ = 1`, and let
`Ẑ₀ = range ι ≤ F_p^{D'}` contain the image of `σ`. For `N ≤ F_p^D` the pullback
`pullSub N = σ(N) + (1 - σ η)(Ẑ₀)` is `{z ∈ Ẑ₀ : η z ∈ N}` (`mem_pullSub`), and
`dim pullSub N = dim N + dim (1 - σ η)(Ẑ₀)` (`finrank_pullSub`).

For an instance `I` and the instance `I'` with new modules, generator matrices, `N`, `P`,
translations and points (`updI`, same group and tensor shape), suppose that for the
representations `ρ` of `I` and `ρ'` of `I'`, `η` intertwines the actions on `Ẑ₀`
(`η L'_h ι = L_h η ι`) and `Ẑ₀` is invariant, and that `N'`, `P'` are the pullbacks of `N`, `P`
and the translations and points are mapped by `σ` (`PullHyp`). Then:

* `pull_invariant`, `pull_P_le_N`, `pull_x_mem`, `pull_y_mem`, `pull_cocycle`: the promises of
  `I'` follow from those of `I`;
* `pull_trans`: the two transporters are equal (`transport:preimage-quotient`);
* `pull_finrank`: `dim N' - dim P' = dim N - dim P`.
-/

namespace GroupIso.Deg2.W3Convert

open Matrix

section Lin

variable {K : Type*} [Field K] {D D' : ℕ} (η : Matrix (Fin D) (Fin D') K)
  (σ : Matrix (Fin D') (Fin D) K) (ι : Matrix (Fin D') (Fin D') K)

/-- `Ẑ₀ = range ι`. -/
def Z0 : Submodule K (Fin D' → K) := LinearMap.range (Matrix.toLin' ι)

/-- The pullback `σ(N) + (1 - σ η)(Ẑ₀)`. -/
def pullSub (N : Submodule K (Fin D → K)) : Submodule K (Fin D' → K) :=
  N.map (Matrix.toLin' σ) ⊔ (Z0 ι).map (Matrix.toLin' (1 - σ * η))

variable {η σ ι}

theorem mem_Z0 {z : Fin D' → K} : z ∈ Z0 ι ↔ ∃ u, ι *ᵥ u = z := by
  simp [Z0, Matrix.toLin'_apply]

/-- **The pullback is the preimage in `Ẑ₀`.** -/
theorem mem_pullSub (h1 : η * σ = 1) (h2 : ∀ v, σ *ᵥ v ∈ Z0 ι) (N : Submodule K (Fin D → K))
    (z : Fin D' → K) : z ∈ pullSub η σ ι N ↔ z ∈ Z0 ι ∧ η *ᵥ z ∈ N := by
  constructor
  · intro hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨n, hn, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hb
    simp only [Matrix.toLin'_apply] at *
    refine ⟨(Z0 ι).add_mem (h2 n) ?_, ?_⟩
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
      exact (Z0 ι).sub_mem hw (h2 _)
    · rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec, Matrix.mulVec_mulVec,
        Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul, sub_self,
        Matrix.zero_mulVec, add_zero]
      exact hn
  · rintro ⟨hz, hn⟩
    have e : z = σ *ᵥ (η *ᵥ z) + (1 - σ * η) *ᵥ z := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]; abel
    rw [e]
    exact Submodule.add_mem_sup ⟨_, hn, by rw [Matrix.toLin'_apply]⟩
      ⟨z, hz, by rw [Matrix.toLin'_apply]⟩

theorem pullSub_mono (h1 : η * σ = 1) (h2 : ∀ v, σ *ᵥ v ∈ Z0 ι) {N N' : Submodule K (Fin D → K)}
    (h : N ≤ N') : pullSub η σ ι N ≤ pullSub η σ ι N' := fun z hz => by
  rw [mem_pullSub h1 h2] at hz ⊢
  exact ⟨hz.1, h hz.2⟩

theorem pullSub_le_Z0 (h1 : η * σ = 1) (h2 : ∀ v, σ *ᵥ v ∈ Z0 ι) (N : Submodule K (Fin D → K)) :
    pullSub η σ ι N ≤ Z0 ι := fun z hz => ((mem_pullSub h1 h2 N z).1 hz).1

theorem sigma_mem_pullSub (h1 : η * σ = 1) (h2 : ∀ v, σ *ᵥ v ∈ Z0 ι)
    {N : Submodule K (Fin D → K)} {v : Fin D → K} (hv : v ∈ N) : σ *ᵥ v ∈ pullSub η σ ι N := by
  rw [mem_pullSub h1 h2]
  refine ⟨h2 v, ?_⟩
  rwa [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]

/-- **Dimension of a pullback**: `dim pullSub N = dim N + dim (1 - σ η)(Ẑ₀)`. -/
theorem finrank_pullSub (h1 : η * σ = 1) (h2 : ∀ v, σ *ᵥ v ∈ Z0 ι) (N : Submodule K (Fin D → K)) :
    Module.finrank K (pullSub η σ ι N) =
      Module.finrank K N + Module.finrank K ((Z0 ι).map (Matrix.toLin' (1 - σ * η))) := by
  set S := pullSub η σ ι N
  let φ : S →ₗ[K] (Fin D → K) := (Matrix.toLin' η).domRestrict S
  have hrange : LinearMap.range φ = N := by
    ext v
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact ((mem_pullSub h1 h2 N z).1 hz).2
    · intro hv
      refine ⟨⟨σ *ᵥ v, sigma_mem_pullSub h1 h2 hv⟩, ?_⟩
      simp [φ, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h1]
  have hker : (LinearMap.ker φ).map S.subtype = (Z0 ι).map (Matrix.toLin' (1 - σ * η)) := by
    ext z
    constructor
    · rintro ⟨⟨w, hw⟩, hk, rfl⟩
      have hk' : η *ᵥ w = 0 := by simpa [φ, Matrix.toLin'_apply] using hk
      refine ⟨w, ((mem_pullSub h1 h2 N w).1 hw).1, ?_⟩
      simp [Matrix.toLin'_apply, hk']
    · rintro ⟨w, hw, rfl⟩
      have hS : (Matrix.toLin' (1 - σ * η)) w ∈ S := by
        rw [mem_pullSub h1 h2]
        refine ⟨?_, ?_⟩
        · rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
          exact (Z0 ι).sub_mem hw (h2 _)
        · rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
            ← Matrix.mul_assoc, h1, Matrix.one_mul, sub_self, Matrix.zero_mulVec]
          exact N.zero_mem
      refine ⟨⟨_, hS⟩, ?_, rfl⟩
      show Matrix.toLin' η ((Matrix.toLin' (1 - σ * η)) w) = 0
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h1,
        Matrix.one_mul, sub_self, Matrix.zero_mulVec]
  have h3 := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrange] at h3
  have h4 : Module.finrank K (LinearMap.ker φ) =
      Module.finrank K ((LinearMap.ker φ).map S.subtype) :=
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ S.injective_subtype _))
  rw [hker] at h4
  omega

end Lin

/-! ### Instances with new modules and data -/

/-- The instance `I` with new modules, generator matrices, `N`, `P`, translations and points:
the same field, group, tensor shape and budget. -/
abbrev updI (I : QTMTInst) (dims' : List ℕ) (reps' : List (List FMat)) (P' N' c' : List FVec)
    (x' y' : FVec) : QTMTInst :=
  { I with dims := dims', reps := reps', P := P', N := N', c := c', x := x', y := y' }

variable {p : ℕ} [Fact p.Prime] {I : QTMTInst} {dims' : List ℕ} {reps' : List (List FMat)}
  {P' N' c' : List FVec} {x' y' : FVec}

/-- **The hypotheses of a pullback**: `η σ = 1`, `σ` maps into `Ẑ₀ = range ι`, for every pair of
representations `η` intertwines the actions on `Ẑ₀` and `Ẑ₀` is invariant, `N'` and `P'` are
the pullbacks of `N` and `P`, and the translations and points are mapped by `σ`. -/
structure PullHyp (I : QTMTInst) (dims' : List ℕ) (reps' : List (List FMat)) (P' N' c' : List FVec)
    (x' y' : FVec) (η : Matrix (Fin I.D) (Fin (updI I dims' reps' P' N' c' x' y').D) (ZMod p))
    (σ : Matrix (Fin (updI I dims' reps' P' N' c' x' y').D) (Fin I.D) (ZMod p))
    (ι : Matrix (Fin (updI I dims' reps' P' N' c' x' y').D)
      (Fin (updI I dims' reps' P' N' c' x' y').D) (ZMod p)) : Prop where
  ησ : η * σ = 1
  σι : ∀ v, σ *ᵥ v ∈ Z0 ι
  equiv : ∀ ρ ρ', I.RepOK (decFp p) ρ → (updI I dims' reps' P' N' c' x' y').RepOK (decFp p) ρ' →
    ∀ h, η * (updI I dims' reps' P' N' c' x' y').L ρ' h * ι = I.L ρ h * η * ι
  inv : ∀ ρ ρ', I.RepOK (decFp p) ρ → (updI I dims' reps' P' N' c' x' y').RepOK (decFp p) ρ' →
    ∀ h, ∀ z ∈ Z0 ι, (updI I dims' reps' P' N' c' x' y').L ρ' h *ᵥ z ∈ Z0 ι
  N_eq : (updI I dims' reps' P' N' c' x' y').Nsp (decFp p) = pullSub η σ ι (I.Nsp (decFp p))
  P_eq : (updI I dims' reps' P' N' c' x' y').Psp (decFp p) = pullSub η σ ι (I.Psp (decFp p))
  x_eq : decVec (decFp p) (updI I dims' reps' P' N' c' x' y').D x' = σ *ᵥ decVec (decFp p) I.D I.x
  y_eq : decVec (decFp p) (updI I dims' reps' P' N' c' x' y').D y' = σ *ᵥ decVec (decFp p) I.D I.y
  c_eq : ∀ j, decVec (decFp p) (updI I dims' reps' P' N' c' x' y').D (c'.getD j []) =
    σ *ᵥ decVec (decFp p) I.D (I.c.getD j [])

variable {η : Matrix (Fin I.D) (Fin (updI I dims' reps' P' N' c' x' y').D) (ZMod p)} {σ : Matrix (Fin (updI I dims' reps' P' N' c' x' y').D) (Fin I.D) (ZMod p)}
  {ι : Matrix (Fin (updI I dims' reps' P' N' c' x' y').D) (Fin (updI I dims' reps' P' N' c' x' y').D) (ZMod p)}

theorem pull_ησ_vec (hP : PullHyp I dims' reps' P' N' c' x' y' η σ ι) (v : Fin I.D → ZMod p) :
    η *ᵥ (σ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, hP.ησ, Matrix.one_mulVec]

theorem pull_equiv_vec (hP : PullHyp I dims' reps' P' N' c' x' y' η σ ι) {ρ ρ'}
    (hρ : I.RepOK (decFp p) ρ) (hρ' : (updI I dims' reps' P' N' c' x' y').RepOK (decFp p) ρ') (h : I.H) {z} (hz : z ∈ Z0 ι) :
    η *ᵥ ((updI I dims' reps' P' N' c' x' y').L ρ' h *ᵥ z) = I.L ρ h *ᵥ (η *ᵥ z) := by
  obtain ⟨u, rfl⟩ := mem_Z0.1 hz
  have e := hP.equiv ρ ρ' hρ hρ' h
  simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, e]

/-- **Invariance** of `N'` and `P'`. -/
theorem pull_invariant (hP : PullHyp I dims' reps' P' N' c' x' y' η σ ι) {k : ℕ}
    (hv : I.ValidOver (decFp p) k) {ρ ρ'} (hρ : I.RepOK (decFp p) ρ)
    (hρ' : (updI I dims' reps' P' N' c' x' y').RepOK (decFp p) ρ') (h : I.H) :
    ((updI I dims' reps' P' N' c' x' y').Nsp (decFp p)).map (Matrix.toLin' ((updI I dims' reps' P' N' c' x' y').L ρ' h)) ≤ (updI I dims' reps' P' N' c' x' y').Nsp (decFp p) ∧
      ((updI I dims' reps' P' N' c' x' y').Psp (decFp p)).map (Matrix.toLin' ((updI I dims' reps' P' N' c' x' y').L ρ' h)) ≤ (updI I dims' reps' P' N' c' x' y').Psp (decFp p) := by
  have key : ∀ (S : Submodule (ZMod p) (Fin I.D → ZMod p)),
      S.map (Matrix.toLin' (I.L ρ h)) ≤ S →
      (pullSub η σ ι S).map (Matrix.toLin' ((updI I dims' reps' P' N' c' x' y').L ρ' h)) ≤ pullSub η σ ι S := by
    intro S hS w hw
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.1 hw
    rw [mem_pullSub hP.ησ hP.σι] at hz ⊢
    rw [Matrix.toLin'_apply]
    refine ⟨hP.inv ρ ρ' hρ hρ' h z hz.1, ?_⟩
    rw [pull_equiv_vec hP hρ hρ' h hz.1]
    exact hS ⟨_, hz.2, by rw [Matrix.toLin'_apply]⟩
  rw [hP.N_eq, hP.P_eq]
  exact ⟨key _ (hv.invariant ρ hρ h).1, key _ (hv.invariant ρ hρ h).2⟩

theorem pull_P_le_N (hP : PullHyp I dims' reps' P' N' c' x' y' η σ ι) {k : ℕ}
    (hv : I.ValidOver (decFp p) k) : (updI I dims' reps' P' N' c' x' y').Psp (decFp p) ≤ (updI I dims' reps' P' N' c' x' y').Nsp (decFp p) := by
  rw [hP.N_eq, hP.P_eq]
  exact pullSub_mono hP.ησ hP.σι hv.P_le_N

theorem pull_x_mem (hP : PullHyp I dims' reps' P' N' c' x' y' η σ ι) {k : ℕ}
    (hv : I.ValidOver (decFp p) k) : decVec (decFp p) (updI I dims' reps' P' N' c' x' y').D x' ∈ (updI I dims' reps' P' N' c' x' y').Nsp (decFp p) := by
  rw [hP.N_eq, hP.x_eq]
  exact sigma_mem_pullSub hP.ησ hP.σι hv.x_mem

theorem pull_y_mem (hP : PullHyp I dims' reps' P' N' c' x' y' η σ ι) {k : ℕ}
    (hv : I.ValidOver (decFp p) k) : decVec (decFp p) (updI I dims' reps' P' N' c' x' y').D y' ∈ (updI I dims' reps' P' N' c' x' y').Nsp (decFp p) := by
  rw [hP.N_eq, hP.y_eq]
  exact sigma_mem_pullSub hP.ησ hP.σι hv.y_mem

/-- **Translation lifts are pushed forward by `σ`.** -/
theorem pull_cocycle (hP : PullHyp I dims' reps' P' N' c' x' y' η σ ι) {ρ ρ'}
    (hρ : I.RepOK (decFp p) ρ) (hρ' : (updI I dims' reps' P' N' c' x' y').RepOK (decFp p) ρ') {ch : I.H → Fin I.D → ZMod p}
    (hch : I.CocycleOK (decFp p) ρ ch) :
    (updI I dims' reps' P' N' c' x' y').CocycleOK (decFp p) ρ' (fun h => σ *ᵥ ch h) := by
  have hZ : ∀ v, σ *ᵥ v ∈ Z0 ι := hP.σι
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj s hs => ?_⟩
  · rw [hP.N_eq]
    exact sigma_mem_pullSub hP.ησ hZ (hch.1 h)
  · rw [hP.P_eq, mem_pullSub hP.ησ hZ]
    have hin : (updI I dims' reps' P' N' c' x' y').L ρ' g *ᵥ (σ *ᵥ ch h) ∈ Z0 ι := hP.inv ρ ρ' hρ hρ' g _ (hZ _)
    refine ⟨(Z0 ι).sub_mem (hZ _) ((Z0 ι).add_mem (hZ _) hin), ?_⟩
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, pull_equiv_vec hP hρ hρ' g (hZ _),
      pull_ησ_vec hP]
    exact hch.2.1 g h
  · rw [hP.P_eq, hP.c_eq j, ← Matrix.mulVec_sub]
    exact sigma_mem_pullSub hP.ησ hZ (hch.2.2 j hj s hs)

/-- **Translation lifts are pulled back by `η`.** -/
theorem pull_cocycle_back (hP : PullHyp I dims' reps' P' N' c' x' y' η σ ι) {ρ ρ'}
    (hρ : I.RepOK (decFp p) ρ) (hρ' : (updI I dims' reps' P' N' c' x' y').RepOK (decFp p) ρ') {ch : I.H → Fin (updI I dims' reps' P' N' c' x' y').D → ZMod p}
    (hch : (updI I dims' reps' P' N' c' x' y').CocycleOK (decFp p) ρ' ch) :
    I.CocycleOK (decFp p) ρ (fun h => η *ᵥ ch h) := by
  have hZ : ∀ v, σ *ᵥ v ∈ Z0 ι := hP.σι
  have hN : ∀ h, ch h ∈ pullSub η σ ι (I.Nsp (decFp p)) := fun h => hP.N_eq ▸ hch.1 h
  refine ⟨fun h => ((mem_pullSub hP.ησ hZ _ _).1 (hN h)).2, fun g h => ?_, fun j hj s hs => ?_⟩
  · have h1 := hch.2.1 g h
    rw [hP.P_eq, mem_pullSub hP.ησ hZ] at h1
    rw [← pull_equiv_vec hP hρ hρ' g ((mem_pullSub hP.ησ hZ _ _).1 (hN h)).1, ← Matrix.mulVec_add,
      ← Matrix.mulVec_sub]
    exact h1.2
  · have h1 := hch.2.2 j hj s hs
    rw [hP.P_eq, mem_pullSub hP.ησ hZ, hP.c_eq j] at h1
    have e : η *ᵥ ch ⟨s, mem_genGroup_of_permRep (List.getElem_mem hj) hs⟩ -
        decVec (decFp p) I.D (I.c.getD j []) =
        η *ᵥ (ch ⟨s, mem_genGroup_of_permRep (List.getElem_mem hj) hs⟩ -
          σ *ᵥ decVec (decFp p) I.D (I.c.getD j [])) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP.ησ, Matrix.one_mulVec]
    rw [e]
    exact h1.2

/-- The set of permutations in every transporter of an instance (the transporter `tr` of a
call). -/
def trSet (J : QTMTInst) (p : ℕ) : Set (Equiv.Perm (Fin J.m)) :=
  {s | ∀ ρ ch, J.RepOK (decFp p) ρ → J.CocycleOK (decFp p) ρ ch → s ∈ J.Trans (decFp p) ρ ch}

/-- **`transport:preimage-quotient`**: the pulled back equation has the
same transporter. -/
theorem pull_trans (hP : PullHyp I dims' reps' P' N' c' x' y' η σ ι) {k : ℕ}
    (hv : I.ValidOver (decFp p) k) (hrep' : ∃ ρ', (updI I dims' reps' P' N' c' x' y').RepOK (decFp p) ρ') :
    trSet (updI I dims' reps' P' N' c' x' y') p = trSet I p := by
  have hZ : ∀ v, σ *ᵥ v ∈ Z0 ι := hP.σι
  ext s
  constructor
  · intro hs ρ ch hρ hch
    obtain ⟨ρ', hρ'⟩ := hrep'
    obtain ⟨h, rfl, hmem⟩ := hs ρ' _ hρ' (pull_cocycle hP hρ hρ' hch)
    refine ⟨h, rfl, ?_⟩
    rw [hP.P_eq, mem_pullSub hP.ησ hZ, hP.x_eq, hP.y_eq] at hmem
    have e := hmem.2
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, pull_equiv_vec hP hρ hρ' h (hZ _),
      pull_ησ_vec hP] at e
    exact e
  · intro hs ρ' ch' hρ' hch'
    obtain ⟨ρ, hρ⟩ := hv.rep
    obtain ⟨h, rfl, hmem⟩ := hs ρ _ hρ (pull_cocycle_back hP hρ hρ' hch')
    refine ⟨h, rfl, ?_⟩
    have hN : ch' h ∈ pullSub η σ ι (I.Nsp (decFp p)) := hP.N_eq ▸ hch'.1 h
    have hchZ := ((mem_pullSub hP.ησ hZ _ _).1 hN).1
    rw [hP.P_eq, mem_pullSub hP.ησ hZ, hP.x_eq, hP.y_eq]
    refine ⟨(Z0 ι).sub_mem ((Z0 ι).add_mem (hP.inv ρ ρ' hρ hρ' h _ (hZ _)) hchZ) (hZ _), ?_⟩
    simp only [Matrix.mulVec_sub, Matrix.mulVec_add, pull_equiv_vec hP hρ hρ' h (hZ _),
      pull_ησ_vec hP]
    exact hmem

/-- **The dimension of the quotient is unchanged**: `dim N' - dim P' = dim N - dim P`. -/
theorem pull_finrank (hP : PullHyp I dims' reps' P' N' c' x' y' η σ ι) :
    Module.finrank (ZMod p) ((updI I dims' reps' P' N' c' x' y').Nsp (decFp p)) - Module.finrank (ZMod p) ((updI I dims' reps' P' N' c' x' y').Psp (decFp p)) =
      Module.finrank (ZMod p) (I.Nsp (decFp p)) - Module.finrank (ZMod p) (I.Psp (decFp p)) := by
  rw [hP.N_eq, hP.P_eq, finrank_pullSub hP.ησ hP.σι, finrank_pullSub hP.ησ hP.σι]
  omega

end GroupIso.Deg2.W3Convert
