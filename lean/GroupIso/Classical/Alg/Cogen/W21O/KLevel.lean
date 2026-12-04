import GroupIso.Classical.CharTwo.OrthImage

/-!
# The orthogonal tensor square in characteristic two: maps from the dual of `𝓑₀`

A helper for `W19CogenTy.envCoverK_fqOut_omega` (`app:classical-char2`, `family:representation-reduction`), namespace
`GroupIso.W21CogenO`. Let `K` be a finite field of characteristic two, `Q` a nondegenerate
quadratic form on `K^n` in the stable range, `G = Ω(Q)`, acting on `T = Mat(n, K)` by
`Y ↦ g Y gᵀ` (`sqRep`), with the tensor polar pairing `⟨·, ·⟩ = pp J` (`J` the polar Gram matrix),
`x = 1 + τ` (`sqX`), `A = im x`, `Γ = ker x`, the invariant `ω = J⁻¹` and the representative `X`
of `Q` (`x X = ω`). By `family:orthogonal-image` (`family_orthogonal_image`) the enveloping
algebra of `G` on `T` is `𝓑` (`orthAlg`), spanned by `1`, the `s_{p,q}` (`p, q ∈ ω^⊥`) and the
`r_{p,q}` (`p, q ∈ Γ ∩ X^⊥`) (`W5OrthImg.mem_span_of_orthAlg`); its elements killing `ω` form
`𝓑₀ = 𝓑 ∩ ker α` (`B0`), spanned by the `s_{p,q}` and the `r_{p,q}`.

For a `K`-linear functional `λ` on `End_K(T)` (in the application, the defining-field functional of
an element of the dual of the enveloping algebra, `family:binary-images`):

* `zSO h λ p`: the vector `Z ∈ T` with `⟨Z, q⟩ = λ(s_{p', q})` for `q ∈ ω^⊥` (`p'` the projection
  of `p` on `ω^⊥`); modulo `K ω` this is the coordinate of `λ` in the injective `I_H = T/Kω`
  (`family:orthogonal-image`, the identity map of `family:orthogonal-projection`);
* `zRO h λ p`: the vector `Z` with `⟨Z, q⟩ = λ(r_{p', q})` for `q ∈ Γ ∩ X^⊥`; modulo `A + K X`
  this is the coordinate of `λ` in `I_W = T/(A + K X)`, and `x Z` modulo `K ω` its image in `I_H`
  (the map `I_W → I_H`, `[Y] ↦ x Y + K ω`, of `family:orthogonal-projection`);
* `zS_equivariant`, `zR_equivariant`: compatibility with the right action of `G` on functionals;
* `lam_B0_eq_zero`: `λ` vanishes on `𝓑₀` when all the `λ(s_{p,q})`, `λ(r_{p,q})` vanish
  (joint injectivity);
* `le_span_omega`: a `G`-invariant subspace of `T` of dimension at most `n + 1` lies in `K ω`
  (the socle of `T/Kω` is large: every `s_{p,q}` lies in `𝓑`). This replaces the paper's
  appeal to `Hom_G(W, T) = 0` (`tensor:binary-cubic-invariants`) and `family:orthogonal-h1`
  (`family:orthogonal-image`): `T/Kω` has no nonzero submodule of dimension at most `n`.

All proved; the cited inputs are those of `family_orthogonal_image`.
-/

namespace GroupIso.W21CogenO

open GroupIso.Classical GroupIso.Classical.P6bC2Img GroupIso.W5OrthImg Matrix

section Generic

variable {K : Type} [Field K] {n : ℕ}

local notation "Mt" => Matrix (Fin n) (Fin n) K

/-- A linear projection onto a submodule. -/
noncomputable def projOn (W : Submodule K Mt) : Mt →ₗ[K] Mt :=
  W.subtype ∘ₗ Submodule.projectionOnto W _ (Classical.choose_spec W.exists_isCompl)

theorem projOn_mem (W : Submodule K Mt) (Y : Mt) : projOn W Y ∈ W :=
  (Submodule.projectionOnto W _ (Classical.choose_spec W.exists_isCompl) Y).2

theorem projOn_self (W : Submodule K Mt) {Y : Mt} (hY : Y ∈ W) : projOn W Y = Y := by
  simp only [projOn, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
  rw [show Y = ((⟨Y, hY⟩ : W) : Mt) from rfl, Submodule.projectionOnto_apply_left]

variable {J X : Matrix (Fin n) (Fin n) K}

theorem pp_nondegenerate (h : OD J X) : (pp J).Nondegenerate :=
  ⟨fun _ hY => pp_nondeg h hY, fun _ hY => pp_nondeg' h hY⟩

/-- The vector representing a functional through the tensor polar pairing. -/
noncomputable def dualVec (h : OD J X) (φ : Module.Dual K Mt) : Mt :=
  (LinearMap.BilinForm.toDual (pp J) (pp_nondegenerate h)).symm φ

theorem pp_dualVec (h : OD J X) (φ : Module.Dual K Mt) (q : Mt) : pp J (dualVec h φ) q = φ q :=
  LinearMap.BilinForm.apply_toDual_symm_apply (hB := pp_nondegenerate h) φ q

theorem dualVec_add (h : OD J X) (φ ψ : Module.Dual K Mt) :
    dualVec h (φ + ψ) = dualVec h φ + dualVec h ψ := by
  simp only [dualVec, map_add]

theorem dualVec_zero (h : OD J X) : dualVec h (0 : Module.Dual K Mt) = 0 := by
  simp only [dualVec, map_zero]

theorem sqX_conj (G Y : Mt) : sqX (G * Y * Gᵀ) = G * sqX Y * Gᵀ := by
  change G * Y * Gᵀ + (G * Y * Gᵀ)ᵀ = G * (Y + Yᵀ) * Gᵀ
  simp [Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

end Generic

section Orth

variable {K : Type} [Field K] [Fintype K] [hK2 : CharP K 2] {n : ℕ}
  (Q : QuadraticForm K (Fin n → K))

local notation "Mt" => Matrix (Fin n) (Fin n) K
local notation "𝒥" => polarMat Q
local notation "ω" => omegaMat (polarMat Q)
local notation "ρT" => sqRep (omegaG Q)

/-- `𝓑₀ = 𝓑 ∩ ker α`: the operators of the enveloping algebra that kill `ω`. -/
noncomputable def B0 : Submodule K (Module.End K Mt) :=
  envAlg ρT ⊓ LinearMap.ker (LinearMap.applyₗ (R := K) ω)

omit [Fintype K] [hK2 : CharP K 2] in
theorem mem_B0 {b : Module.End K Mt} : b ∈ B0 Q ↔ b ∈ envAlg ρT ∧ b ω = 0 := by
  simp [B0, Submodule.mem_inf, LinearMap.mem_ker]

omit [Fintype K] [hK2 : CharP K 2] in
theorem sqRep_apply' (g : omegaG Q) (Y : Mt) :
    ρT g Y = ((g : GL (Fin n) K) : Mt) * Y * ((g : GL (Fin n) K) : Mt)ᵀ := rfl

omit [Fintype K] [hK2 : CharP K 2] in
theorem omegaG_le_oG {g : GL (Fin n) K} (hg : g ∈ omegaG Q) : g ∈ oG Q :=
  ClForm.derived_le_full (.orthogonal Q) hg

variable {Q}

omit [Fintype K] [hK2 : CharP K 2] in
/-- The pairing is invariant: `⟨g Y gᵀ, Z⟩ = ⟨Y, g⁻¹ Z g⁻ᵀ⟩`. -/
theorem pp_sqRep (g : omegaG Q) (Y Z : Mt) : pp 𝒥 (ρT g Y) Z = pp 𝒥 Y (ρT g⁻¹ Z) :=
  polPair_conj Q (omegaG_le_oG Q g.2) Y Z

omit [Fintype K] [hK2 : CharP K 2] in
theorem sqX_sqRep (g : omegaG Q) (Y : Mt) : sqX (ρT g Y) = ρT g (sqX Y) := sqX_conj _ Y

variable (hV : (ClForm.orthogonal Q).Valid)

omit [Fintype K] [hK2 : CharP K 2] in
include hV in
theorem sqRep_omega (g : omegaG Q) : ρT g ω = ω :=
  oG_inv_gram Q hV (omegaG_le_oG Q g.2)

omit [Fintype K] [hK2 : CharP K 2] in
include hV in
theorem pp_sqRep_omega (g : omegaG Q) (Z : Mt) : pp 𝒥 (ρT g Z) ω = pp 𝒥 Z ω := by
  rw [pp_sqRep, sqRep_omega hV]

omit [Fintype K] [hK2 : CharP K 2] in
include hV in
theorem sqRep_omPerp (g : omegaG Q) {Z : Mt} (hZ : Z ∈ omPerp 𝒥) : ρT g Z ∈ omPerp 𝒥 := by
  rw [mem_omPerp] at hZ ⊢
  rw [pp_sqRep_omega hV, hZ]

omit [Fintype K] [hK2 : CharP K 2] in
/-- `s_{u,v} ∘ g = s_{u, g⁻¹ v}`. -/
theorem sk_comp_sqRep (g : omegaG Q) (u v : Mt) :
    sk 𝒥 u v ∘ₗ ρT g = sk 𝒥 u (ρT g⁻¹ v) := by
  refine LinearMap.ext fun Y => ?_
  simp only [LinearMap.comp_apply, sk_apply, pp_sqRep, sqX_sqRep]

omit [Fintype K] [hK2 : CharP K 2] in
/-- `r_{u,v} ∘ g = r_{u, g⁻¹ v}`. -/
theorem rk_comp_sqRep (g : omegaG Q) (u v : Mt) :
    rk 𝒥 u v ∘ₗ ρT g = rk 𝒥 u (ρT g⁻¹ v) := by
  refine LinearMap.ext fun Y => ?_
  simp only [LinearMap.comp_apply, rk_apply, pp_sqRep]

include hV in
/-- `g` preserves `Γ ∩ X^⊥`: `g X gᵀ - X ∈ A` (`family:dickson`) and `A ⊥ Γ`. -/
theorem sqRep_gam0 (hS : (ClForm.orthogonal Q).Stable) (g : omegaG Q) {Z : Mt}
    (hZ : Z ∈ gam0 𝒥 (qRepX Q)) : ρT g Z ∈ gam0 𝒥 (qRepX Q) := by
  have h := od_of Q hV
  obtain ⟨hZΓ, hZX⟩ := (mem_gam0).1 hZ
  refine (mem_gam0).2 ⟨by rw [sqX_sqRep, hZΓ, map_zero], ?_⟩
  -- `⟨X, g Z gᵀ⟩ = ⟨g⁻¹ X g⁻ᵀ, Z⟩ = ⟨X, Z⟩ + ⟨a, Z⟩`, `a ∈ A`
  have hA := (family_dickson Q hV hS ((g⁻¹ : omegaG Q) : GL (Fin n) K)
    (omegaG_le_oG Q (g⁻¹).2)).1
  have hA' : ρT g⁻¹ (qRepX Q) - qRepX Q ∈ (altSub : Submodule K Mt) := hA
  rw [pp_comm h, pp_sqRep, pp_comm h]
  have e : ρT g⁻¹ (qRepX Q) = (ρT g⁻¹ (qRepX Q) - qRepX Q) + qRepX Q := by abel
  rw [e, map_add, LinearMap.add_apply, pp_alt_sym h hA' hZΓ, zero_add]
  exact hZX

/-! ### The coordinates `zSO`, `zRO` -/

variable (hS : (ClForm.orthogonal Q).Stable)

variable (Q) in
/-- `q ↦ λ(s_{u, q'})`, `q'` the projection of `q` on `ω^⊥`. -/
noncomputable def phiS (lam : Module.Dual K (Module.End K Mt)) (u : Mt) : Module.Dual K Mt where
  toFun q := lam (sk 𝒥 u (projOn (omPerp 𝒥) q))
  map_add' q q' := by rw [map_add, sk_add_right, map_add]
  map_smul' c q := by rw [map_smul, sk_smul_right, map_smul]; rfl

variable (Q) in
/-- `q ↦ λ(r_{u, q'})`, `q'` the projection of `q` on `Γ ∩ X^⊥`. -/
noncomputable def phiR (lam : Module.Dual K (Module.End K Mt)) (u : Mt) : Module.Dual K Mt where
  toFun q := lam (rk 𝒥 u (projOn (gam0 𝒥 (qRepX Q)) q))
  map_add' q q' := by rw [map_add, rk_add_right, map_add]
  map_smul' c q := by rw [map_smul, rk_smul_right, map_smul]; rfl

/-- **The `I_H`-coordinate**: `⟨zSO λ p, q⟩ = λ(s_{p', q})` for `q ∈ ω^⊥`. -/
noncomputable def zSO (hV : (ClForm.orthogonal Q).Valid) (lam : Module.Dual K (Module.End K Mt))
    (p : Mt) : Mt :=
  dualVec (od_of Q hV) (phiS Q lam (projOn (omPerp 𝒥) p))

/-- **The `I_W`-coordinate**: `⟨zRO λ p, q⟩ = λ(r_{p', q})` for `q ∈ Γ ∩ X^⊥`. -/
noncomputable def zRO (hV : (ClForm.orthogonal Q).Valid) (lam : Module.Dual K (Module.End K Mt))
    (p : Mt) : Mt :=
  dualVec (od_of Q hV) (phiR Q lam (projOn (gam0 𝒥 (qRepX Q)) p))

omit [Fintype K] in
theorem pp_zS (lam : Module.Dual K (Module.End K Mt)) (p q : Mt) :
    pp 𝒥 (zSO hV lam p) q = lam (sk 𝒥 (projOn (omPerp 𝒥) p) (projOn (omPerp 𝒥) q)) :=
  pp_dualVec _ _ q

omit [Fintype K] in
theorem pp_zR (lam : Module.Dual K (Module.End K Mt)) (p q : Mt) :
    pp 𝒥 (zRO hV lam p) q =
      lam (rk 𝒥 (projOn (gam0 𝒥 (qRepX Q)) p) (projOn (gam0 𝒥 (qRepX Q)) q)) :=
  pp_dualVec _ _ q

omit [Fintype K] in
theorem zS_add (lam lam' : Module.Dual K (Module.End K Mt)) (p : Mt) :
    zSO hV (lam + lam') p = zSO hV lam p + zSO hV lam' p := by
  rw [zSO, zSO, zSO, ← dualVec_add]; rfl

omit [Fintype K] in
theorem zR_add (lam lam' : Module.Dual K (Module.End K Mt)) (p : Mt) :
    zRO hV (lam + lam') p = zRO hV lam p + zRO hV lam' p := by
  rw [zRO, zRO, zRO, ← dualVec_add]; rfl

omit [Fintype K] in
theorem zS_zero (p : Mt) : zSO hV (0 : Module.Dual K (Module.End K Mt)) p = 0 := by
  rw [zSO, show phiS Q (0 : Module.Dual K (Module.End K Mt)) _ = 0 from LinearMap.ext fun _ => rfl,
    dualVec_zero]

omit [Fintype K] in
theorem zR_zero (p : Mt) : zRO hV (0 : Module.Dual K (Module.End K Mt)) p = 0 := by
  rw [zRO, show phiR Q (0 : Module.Dual K (Module.End K Mt)) _ = 0 from LinearMap.ext fun _ => rfl,
    dualVec_zero]

omit [Fintype K] in
include hS in
/-- **Equivariance of the `I_H`-coordinate**: if `λ'(s_{u,v}) = λ(s_{u,v} ∘ g)` for `u, v ∈ ω^⊥`,
then `zSO λ' p ≡ g · zSO λ p (mod K ω)`. -/
theorem zS_equivariant (g : omegaG Q) (lam lam' : Module.Dual K (Module.End K Mt))
    (hl : ∀ u ∈ omPerp 𝒥, ∀ v ∈ omPerp 𝒥, lam' (sk 𝒥 u v) = lam (sk 𝒥 u v ∘ₗ ρT g))
    (p : Mt) : zSO hV lam' p - ρT g (zSO hV lam p) ∈ K ∙ ω := by
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  refine perp_omega h hn fun Z hZ => ?_
  have hZ' : Z ∈ omPerp 𝒥 := hZ
  rw [map_sub, LinearMap.sub_apply, pp_zS, pp_sqRep, pp_zS, projOn_self _ hZ',
    projOn_self _ (sqRep_omPerp hV _ hZ'), hl _ (projOn_mem _ _) _ hZ', sk_comp_sqRep, sub_self]

include hS in
/-- **Equivariance of the `I_W`-coordinate**: if `λ'(r_{u,v}) = λ(r_{u,v} ∘ g)` for
`u, v ∈ Γ ∩ X^⊥`, then `zRO λ' p ≡ g · zRO λ p` modulo `(Γ ∩ X^⊥)^⊥ = A + K X`. -/
theorem zR_equivariant (g : omegaG Q) (lam lam' : Module.Dual K (Module.End K Mt))
    (hl : ∀ u ∈ gam0 𝒥 (qRepX Q), ∀ v ∈ gam0 𝒥 (qRepX Q),
      lam' (rk 𝒥 u v) = lam (rk 𝒥 u v ∘ₗ ρT g))
    (p : Mt) : ∀ Z ∈ gam0 𝒥 (qRepX Q), pp 𝒥 (zRO hV lam' p - ρT g (zRO hV lam p)) Z = 0 := by
  intro Z hZ
  rw [map_sub, LinearMap.sub_apply, pp_zR, pp_sqRep, pp_zR, projOn_self _ hZ,
    projOn_self _ (sqRep_gam0 hV hS _ hZ), hl _ (projOn_mem _ _) _ hZ, rk_comp_sqRep, sub_self]

/-! ### Joint injectivity -/

include hV hS in
/-- **`𝓑₀` is spanned by the `s_{p,q}` and the `r_{p,q}`**: a functional vanishing on all of them
vanishes on `𝓑₀`. -/
theorem lam_B0_eq_zero (lam : Module.Dual K (Module.End K Mt))
    (hs : ∀ u ∈ omPerp 𝒥, ∀ v ∈ omPerp 𝒥, lam (sk 𝒥 u v) = 0)
    (hr : ∀ u ∈ gam0 𝒥 (qRepX Q), ∀ v ∈ gam0 𝒥 (qRepX Q), lam (rk 𝒥 u v) = 0)
    {b : Module.End K Mt} (hb : b ∈ B0 Q) : lam b = 0 := by
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  obtain ⟨hbE, hbω⟩ := (mem_B0 Q).1 hb
  have hbO : b ∈ orthAlg Q := envAlg_subset_orthAlg Q hV hS hbE
  obtain ⟨hcomm, c, b', hω, hadj, hX, hX'⟩ := hbO
  have hx : ∀ Y, b (sqX Y) = sqX (b Y) := fun Y =>
    LinearMap.congr_fun (hcomm sqX (Set.mem_insert _ _)) Y
  have hy : ∀ Y, b (yOp 𝒥 Y) = yOp 𝒥 (b Y) := fun Y =>
    LinearMap.congr_fun (hcomm (yOp 𝒥) (Set.mem_insert_of_mem _ rfl)) Y
  obtain ⟨γ₀, hγ₀, h1⟩ := exists_gamma0 Q hV hn
  have hmem := mem_span_of_orthAlg h hn hγ₀ h1 b b' c hx hy hω (fun Y Z => hadj Y Z) hX hX'
  -- the scalar part is zero
  have hc : c = 0 := by
    rw [hbω] at hω
    by_contra hc0
    exact omega_ne_zero h hn (smul_eq_zero.1 hω.symm |>.resolve_left hc0)
  obtain ⟨y, hy1, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 hy1
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy₁
  -- `s` and `r` kill `ω`, so `t = 0`
  have hsω : ∀ a ∈ sSpan 𝒥, a ω = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      rw [sk_apply, ← pp_sqX h, sqX_omega h, map_zero, LinearMap.zero_apply, zero_smul,
        zero_add, pp_comm h, (mem_omPerp).1 hv, zero_smul]
    | zero => rfl
    | add x y _ _ hx1 hy1 => rw [LinearMap.add_apply, hx1, hy1, add_zero]
    | smul c x _ hx1 => rw [LinearMap.smul_apply, hx1, smul_zero]
  have hrω : ∀ a ∈ rSpan 𝒥 (qRepX Q), a ω = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, -, v, hv, rfl⟩ := hx
      rw [rk_apply, pp_alt_sym h (omega_mem_alt h) ((mem_gam0).1 hv).1, zero_smul]
    | zero => rfl
    | add x y _ _ hx1 hy1 => rw [LinearMap.add_apply, hx1, hy1, add_zero]
    | smul c x _ hx1 => rw [LinearMap.smul_apply, hx1, smul_zero]
  have ht : t = 0 := by
    have e := congrArg (fun a : Module.End K Mt => a ω) hyz
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      hsω _ hy₂, hrω _ hz, add_zero, hbω] at e
    by_contra ht0
    exact omega_ne_zero h hn (smul_eq_zero.1 e |>.resolve_left ht0)
  have hsS : ∀ a ∈ sSpan 𝒥, lam a = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx1 => obtain ⟨u, hu, v, hv, rfl⟩ := hx1; exact hs u hu v hv
    | zero => exact map_zero _
    | add x y _ _ hx1 hy1 => rw [map_add, hx1, hy1, add_zero]
    | smul c x _ hx1 => rw [map_smul, hx1, smul_zero]
  have hrS : ∀ a ∈ rSpan 𝒥 (qRepX Q), lam a = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx1 => obtain ⟨u, hu, v, hv, rfl⟩ := hx1; exact hr u hu v hv
    | zero => exact map_zero _
    | add x y _ _ hx1 hy1 => rw [map_add, hx1, hy1, add_zero]
    | smul c x _ hx1 => rw [map_smul, hx1, smul_zero]
  rw [← hyz, ht, zero_smul, zero_add, map_add, hsS _ hy₂, hrS _ hz, add_zero]


/-! ### Small invariant subspaces of `T` lie in `K ω` -/

omit [Fintype K] [hK2 : CharP K 2] in
theorem finrank_omPerp (h : OD 𝒥 (qRepX Q)) (hn : 0 < n) :
    Module.finrank K (omPerp 𝒥) = n * n - 1 := by
  obtain ⟨Y₀, hY₀⟩ := exists_pp_omega_one h hn
  have hr : LinearMap.range ((pp 𝒥).flip ω) = ⊤ := by
    refine eq_top_iff.2 fun c _ => ⟨c • Y₀, ?_⟩
    simp [hY₀]
  have := LinearMap.finrank_range_add_finrank_ker ((pp 𝒥).flip ω)
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_matrix, Module.finrank_self,
    Fintype.card_fin] at this
  change Module.finrank K (LinearMap.ker ((pp 𝒥).flip ω)) = _
  omega

omit [Fintype K] [hK2 : CharP K 2] in
theorem finrank_sym_add_alt :
    Module.finrank K (symSub : Submodule K Mt) + Module.finrank K (altSub : Submodule K Mt) =
      n * n := by
  have := LinearMap.finrank_range_add_finrank_ker (sqX (K := K) (n := n))
  have e : Module.finrank K Mt = n * n := by simp [Module.finrank_matrix]
  rw [e] at this
  change Module.finrank K (altSub : Submodule K Mt) +
    Module.finrank K (symSub : Submodule K Mt) = n * n at this
  omega

include hV hS in
/-- **A `G`-invariant subspace of `T` of dimension at most `n + 1` lies in `K ω`.** Every
`s_{p,q}` (`p, q ∈ ω^⊥`) lies in the enveloping algebra (`family:orthogonal-image`); if `Y ∈ S`
is not in `K ω`, some `q ∈ ω^⊥` has `⟨Y, q⟩ ≠ 0`, and `s_{p,q} Y = ⟨Y, x q⟩ p + ⟨Y, q⟩ x p` for
all `p ∈ ω^⊥` fill a subspace of dimension at least `n² - 1 - dim Γ = n(n-1)/2 - 1 > n + 1`. -/
theorem le_span_omega (S : Submodule K Mt) (hinv : ∀ g : omegaG Q, ∀ Y ∈ S, ρT g Y ∈ S)
    (hdim : Module.finrank K S ≤ n + 1) : S ≤ K ∙ ω := by
  have h := od_of Q hV
  have hn : 64 ≤ n := hS.1
  have hn0 : 0 < n := by omega
  -- `S` is invariant under the enveloping algebra
  have hB : ∀ b ∈ envAlg ρT, ∀ Y ∈ S, b Y ∈ S := by
    intro b hb
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hinv g
    | zero => intro Y _; simp
    | add x y _ _ hx hy => intro Y hY; rw [LinearMap.add_apply]; exact S.add_mem (hx Y hY) (hy Y hY)
    | smul c x _ hx => intro Y hY; rw [LinearMap.smul_apply]; exact S.smul_mem c (hx Y hY)
  have hEO := (family_orthogonal_image Q hV hS).1
  have hsk : ∀ u v, u ∈ omPerp 𝒥 → v ∈ omPerp 𝒥 → sk 𝒥 u v ∈ envAlg ρT := by
    intro u v hu hv
    have : sk 𝒥 u v ∈ orthAlg Q := sk_mem Q hV hu hv
    rw [← hEO] at this
    exact this
  intro Y hY
  by_contra hYω
  obtain ⟨q, hqω, hYq⟩ : ∃ q, pp 𝒥 q ω = 0 ∧ pp 𝒥 Y q ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hYω (perp_omega h hn0 fun Z hZ => hc Z hZ)
  -- the map `p ↦ ⟨Y, x q⟩ p + ⟨Y, q⟩ x p`
  set a := pp 𝒥 Y (sqX q)
  set b := pp 𝒥 Y q
  let φ : Mt →ₗ[K] Mt := a • LinearMap.id + b • sqX
  have hφ : ∀ p, p ∈ omPerp 𝒥 → φ p ∈ S := by
    intro p hp
    have := hB _ (hsk p q hp hqω) Y hY
    rw [sk_apply] at this
    simpa [φ, a, b, add_comm] using this
  have hker : ∀ p, φ p = 0 → p ∈ (symSub : Submodule K Mt) := by
    intro p hp
    have hp' : a • p + b • sqX p = 0 := by simpa [φ] using hp
    have hx := congrArg sqX hp'
    rw [map_add, map_smul, map_smul, sqX_sqX, smul_zero, add_zero, map_zero] at hx
    change sqX p = 0
    by_cases ha : a = 0
    · rw [ha, zero_smul, zero_add] at hp'
      exact (smul_eq_zero.1 hp').resolve_left hYq
    · exact (smul_eq_zero.1 hx).resolve_left ha
  -- dimensions
  set W := omPerp 𝒥
  have hrk := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict W)
  have h1 : Module.finrank K (LinearMap.range (φ.domRestrict W)) ≤ Module.finrank K S := by
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨p, hp⟩, rfl⟩
    exact hφ p hp
  have h2 : Module.finrank K (LinearMap.ker (φ.domRestrict W)) ≤
      Module.finrank K (symSub : Submodule K Mt) := by
    rw [← Submodule.finrank_map_subtype_eq W (LinearMap.ker (φ.domRestrict W))]
    refine Submodule.finrank_mono ?_
    rintro _ ⟨⟨p, hp⟩, hpk, rfl⟩
    exact hker p hpk
  have h3 := finrank_omPerp h hn0
  have h4 := finrank_sym_add_alt (K := K) (n := n)
  have h5 := finrank_symSub (K := K) (n := n)
  change Module.finrank K W = _ at h3
  rw [h3] at hrk
  have h64 : 64 * n ≤ n * n := Nat.mul_le_mul_right n hn
  omega

include hV hS in
/-- **No nonzero fixed vectors in `T/K ω`**: if `g Y gᵀ - Y ∈ K ω` for all `g`, then
`Y ∈ K ω`. -/
theorem mem_span_omega_of_fixed {Y : Mt} (hY : ∀ g : omegaG Q, ρT g Y - Y ∈ K ∙ ω) :
    Y ∈ K ∙ ω := by
  have hω : ∀ g : omegaG Q, ρT g ω = ω := sqRep_omega hV
  refine le_span_omega hV hS (Submodule.span K {Y, ω}) (fun g Z hZ => ?_) ?_
    (Submodule.subset_span (Set.mem_insert _ _))
  · rw [Submodule.mem_span_pair] at hZ ⊢
    obtain ⟨c, d, rfl⟩ := hZ
    obtain ⟨e, he⟩ := Submodule.mem_span_singleton.1 (hY g)
    refine ⟨c, d + c * e, ?_⟩
    rw [map_add, map_smul, map_smul, hω, show ρT g Y = Y + e • ω by rw [he]; abel]
    simp only [smul_add, add_smul, smul_smul]
    abel
  · classical
    have := finrank_span_finset_le_card (R := K) ({Y, ω} : Finset Mt)
    have h2 : ({Y, ω} : Finset Mt).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have hn : 64 ≤ n := hS.1
    rw [Finset.coe_insert, Finset.coe_singleton] at this
    have e : Set.finrank K ({Y, ω} : Set Mt) =
        Module.finrank K (Submodule.span K ({Y, ω} : Set Mt)) := rfl
    omega

end Orth

end GroupIso.W21CogenO
