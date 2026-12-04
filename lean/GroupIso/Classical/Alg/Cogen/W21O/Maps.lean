import GroupIso.Classical.Alg.Cogen.W21O.Kill
import GroupIso.Classical.Alg.Cogen.W20.SqQuot

/-!
# One orthogonal square component: the maps to `M/M^D` and their kernels

A helper for `W19CogenTy.envCoverK_fqOut_omega` (`family:orthogonal-statements`, `family:representation-reduction`), namespace
`GroupIso.W21CogenO`. For `f ∈ D(A_ρ)` with defining-field functional `fK f` (`Elem.lean`):

* `zSO (fK f) E_kl` is the coordinate of `f` in the injective `I_H = T/Kω` (identity map of
  `family:orthogonal-projection`);
* `x (zRO (fK f) E_kl)` is the image of its coordinate in `I_W = T/(A + K X)` under
  `I_W → I_H`, `[Y] ↦ x Y + K ω` (`family:orthogonal-projection`), with kernel `Γ/A ≅ V^{[1]}`.

This file collects the facts about these coordinates used in `Main.lean`:

* `sk_mem_B0`, `rk_mem_B0`: the generators lie in `𝓑₀`;
* `zSO_eq_zero_of`, `zRO_eq_zero_of`: the coordinates of a functional vanishing on `𝓑₀`;
* `lam_sk_of_mem`, `lam_rk_of_mem`: the converse on the common kernel;
* `sqRep_altX`, `sqX_mem_of_perp`, `mem_symX_of_sqX`: the subspace `A + K X` (the denominator of
  `I_W`) is invariant, its elements have `x Y ∈ K ω`, and `x Y ∈ K ω` forces `Y ∈ Γ + K X`;
* `QW`, `rhoWq`, `typeW`: the quotient `T/(A + K X)` with its action, and the type map
  `v ↦ [diag((U v)²)]` of the natural module onto `(Γ + K X)/(A + K X) ≅ Γ/A ≅ V^{[1]}`
  (`sym_eq_typeW`; the socle of `I_W`).

All proved; the cited inputs are those of `family_orthogonal_image`.
-/

namespace GroupIso.W21CogenO

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.P6bC2Img GroupIso.W5OrthImg
  GroupIso.W9Cogen GroupIso.W12Cogen Matrix GroupIso.W15Cogen GroupIso.W20CogenSL

/-! ### The coordinates at the level of the defining field -/

section KLev

variable {K : Type} [Field K] [Fintype K] [hK2 : CharP K 2] {n : ℕ}
  {Q : QuadraticForm K (Fin n → K)} (hV : (ClForm.orthogonal Q).Valid)
  (hS : (ClForm.orthogonal Q).Stable)

local notation "Mt" => Matrix (Fin n) (Fin n) K
local notation "𝒥" => polarMat Q
local notation "ω" => omegaMat (polarMat Q)
local notation "ρT" => sqRep (omegaG Q)

include hV hS in
theorem sk_mem_B0 {u v : Mt} (hu : u ∈ omPerp 𝒥) (hv : v ∈ omPerp 𝒥) : sk 𝒥 u v ∈ B0 Q := by
  have h := od_of Q hV
  refine (mem_B0 Q).2 ⟨?_, ?_⟩
  · have : sk 𝒥 u v ∈ orthAlg Q := sk_mem Q hV hu hv
    rw [← (family_orthogonal_image Q hV hS).1] at this
    exact this
  · rw [sk_apply, ← pp_sqX h, sqX_omega h, map_zero, LinearMap.zero_apply, zero_smul,
      zero_add, pp_comm h, (mem_omPerp).1 hv, zero_smul]

include hV hS in
theorem rk_mem_B0 {u v : Mt} (hu : u ∈ gam0 𝒥 (qRepX Q)) (hv : v ∈ gam0 𝒥 (qRepX Q)) :
    rk 𝒥 u v ∈ B0 Q := by
  have h := od_of Q hV
  obtain ⟨huΓ, huX⟩ := (mem_gam0).1 hu
  obtain ⟨hvΓ, hvX⟩ := (mem_gam0).1 hv
  refine (mem_B0 Q).2 ⟨?_, ?_⟩
  · have : rk 𝒥 u v ∈ orthAlg Q := rk_mem Q hV huΓ hvΓ (Or.inl hvX) (Or.inl huX)
    rw [← (family_orthogonal_image Q hV hS).1] at this
    exact this
  · rw [rk_apply, pp_alt_sym h (omega_mem_alt h) hvΓ, zero_smul]

omit [Fintype K] in
/-- The coordinate `zSO` of a functional vanishing on the `s_{u,v}` is zero. -/
theorem zSO_eq_zero_of {lam : Module.Dual K (Module.End K Mt)}
    (h0 : ∀ u ∈ omPerp 𝒥, ∀ v ∈ omPerp 𝒥, lam (sk 𝒥 u v) = 0) (p : Mt) : zSO hV lam p = 0 :=
  pp_nondeg (od_of Q hV) fun q => by
    rw [pp_zS]; exact h0 _ (projOn_mem _ _) _ (projOn_mem _ _)

omit [Fintype K] in
/-- The coordinate `zRO` of a functional vanishing on the `r_{u,v}` is zero. -/
theorem zRO_eq_zero_of {lam : Module.Dual K (Module.End K Mt)}
    (h0 : ∀ u ∈ gam0 𝒥 (qRepX Q), ∀ v ∈ gam0 𝒥 (qRepX Q), lam (rk 𝒥 u v) = 0) (p : Mt) :
    zRO hV lam p = 0 :=
  pp_nondeg (od_of Q hV) fun q => by
    rw [pp_zR]; exact h0 _ (projOn_mem _ _) _ (projOn_mem _ _)

omit [Fintype K] hK2 in
/-- A linear functional on matrices vanishing on the matrix units is zero. -/
theorem lin_eq_zero_of_single (ψ : Mt →ₗ[K] K) (h : ∀ i j, ψ (Matrix.single i j 1) = 0) (u : Mt) :
    ψ u = 0 := by
  rw [Matrix.matrix_eq_sum_single u, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show Matrix.single i j (u i j) = u i j • Matrix.single i j (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, h, smul_zero]

omit [Fintype K] in
/-- **On the common kernel the functional vanishes on the `s_{u,v}`**: if `zSO λ E_kl ∈ K ω` for
all matrix units, then `λ(s_{u,v}) = 0` for `u, v ∈ ω^⊥`. -/
theorem lam_sk_of_mem {lam : Module.Dual K (Module.End K Mt)}
    (h0 : ∀ i j, zSO hV lam (Matrix.single i j 1) ∈ K ∙ ω) :
    ∀ u ∈ omPerp 𝒥, ∀ v ∈ omPerp 𝒥, lam (sk 𝒥 u v) = 0 := by
  have h := od_of Q hV
  intro u hu v hv
  let ψ : Mt →ₗ[K] K :=
    { toFun := fun p => lam (sk 𝒥 (projOn (omPerp 𝒥) p) v)
      map_add' := fun p p' => by rw [map_add, sk_add_left, map_add]
      map_smul' := fun c p => by rw [map_smul, sk_smul_left, map_smul]; rfl }
  have hψ : ∀ i j, ψ (Matrix.single i j 1) = 0 := by
    intro i j
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h0 i j)
    change lam (sk 𝒥 (projOn (omPerp 𝒥) (Matrix.single i j 1)) v) = 0
    have := pp_zS hV lam (Matrix.single i j 1) v
    rw [projOn_self _ hv, ← hc, map_smul, LinearMap.smul_apply, pp_comm h, (mem_omPerp).1 hv,
      smul_zero] at this
    exact this.symm
  have := lin_eq_zero_of_single ψ hψ u
  change lam (sk 𝒥 (projOn (omPerp 𝒥) u) v) = 0 at this
  rwa [projOn_self _ hu] at this

omit [Fintype K] in
/-- **On the common kernel the functional vanishes on the `r_{u,v}`**: if `zRO λ E_kl ∈ A + K X`
for all matrix units, then `λ(r_{u,v}) = 0` for `u, v ∈ Γ ∩ X^⊥`. -/
theorem lam_rk_of_mem {lam : Module.Dual K (Module.End K Mt)}
    (h0 : ∀ i j, zRO hV lam (Matrix.single i j 1) ∈ (altSub : Submodule K Mt) ⊔ K ∙ qRepX Q) :
    ∀ u ∈ gam0 𝒥 (qRepX Q), ∀ v ∈ gam0 𝒥 (qRepX Q), lam (rk 𝒥 u v) = 0 := by
  have h := od_of Q hV
  intro u hu v hv
  obtain ⟨hvΓ, hvX⟩ := (mem_gam0).1 hv
  let ψ : Mt →ₗ[K] K :=
    { toFun := fun p => lam (rk 𝒥 (projOn (gam0 𝒥 (qRepX Q)) p) v)
      map_add' := fun p p' => by rw [map_add, rk_add_left, map_add]
      map_smul' := fun c p => by rw [map_smul, rk_smul_left, map_smul]; rfl }
  have hψ : ∀ i j, ψ (Matrix.single i j 1) = 0 := by
    intro i j
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (h0 i j)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    change lam (rk 𝒥 (projOn (gam0 𝒥 (qRepX Q)) (Matrix.single i j 1)) v) = 0
    have := pp_zR hV lam (Matrix.single i j 1) v
    rw [projOn_self _ hv, ← hyz, map_add, LinearMap.add_apply, pp_alt_sym h hy hvΓ, map_smul,
      LinearMap.smul_apply, hvX, smul_zero, add_zero] at this
    exact this.symm
  have := lin_eq_zero_of_single ψ hψ u
  change lam (rk 𝒥 (projOn (gam0 𝒥 (qRepX Q)) u) v) = 0 at this
  rwa [projOn_self _ hu] at this

include hV hS in
/-- **`A + K X` is invariant** (`family:dickson`: `g X gᵀ - X ∈ A`). -/
theorem sqRep_altX (g : omegaG Q) {Y : Mt} (hY : Y ∈ (altSub : Submodule K Mt) ⊔ K ∙ qRepX Q) :
    ρT g Y ∈ (altSub : Submodule K Mt) ⊔ K ∙ qRepX Q := by
  obtain ⟨y, ⟨Z, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hY
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hA := (family_dickson Q hV hS (g : GL (Fin n) K) (omegaG_le_oG Q g.2)).1
  have hA' : ρT g (qRepX Q) - qRepX Q ∈ (altSub : Submodule K Mt) := hA
  rw [map_add, map_smul, ← sqX_sqRep]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩) ?_
  rw [show ρT g (qRepX Q) = (ρT g (qRepX Q) - qRepX Q) + qRepX Q by abel, smul_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ hA'))
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

include hV in
omit [Fintype K] in
/-- `x (A + K X) ⊆ K ω`. -/
theorem sqX_mem_of_altX {D : Mt} (hD : D ∈ (altSub : Submodule K Mt) ⊔ K ∙ qRepX Q) :
    sqX D ∈ K ∙ ω := by
  have h := od_of Q hV
  obtain ⟨y, ⟨Z, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hD
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [map_add, sqX_sqX, zero_add, map_smul, h.sqX_X]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

include hV in
omit [Fintype K] in
/-- `x Y ∈ K ω` forces `Y ∈ Γ + K X`. -/
theorem mem_symX_of_sqX {Y : Mt} (hY : sqX Y ∈ K ∙ ω) :
    Y ∈ (symSub : Submodule K Mt) ⊔ K ∙ qRepX Q := by
  have h := od_of Q hV
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hY
  refine Submodule.mem_sup.2 ⟨Y - c • qRepX Q, ?_, c • qRepX Q,
    Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), sub_add_cancel _ _⟩
  change sqX (Y - c • qRepX Q) = 0
  rw [map_sub, map_smul, h.sqX_X, hc, sub_self]

include hV hS in
/-- **The `I_W`-coordinate is equivariant modulo `A + K X`.** -/
theorem zR_equivariant' (g : omegaG Q) (lam lam' : Module.Dual K (Module.End K Mt))
    (hl : ∀ u ∈ gam0 𝒥 (qRepX Q), ∀ v ∈ gam0 𝒥 (qRepX Q),
      lam' (rk 𝒥 u v) = lam (rk 𝒥 u v ∘ₗ ρT g)) (p : Mt) :
    zRO hV lam' p - ρT g (zRO hV lam p) ∈ (altSub : Submodule K Mt) ⊔ K ∙ qRepX Q := by
  have h := od_of Q hV
  have hn : 0 < n := by have := hS.1; omega
  obtain ⟨γ₀, hγ₀, h1⟩ := exists_gamma0 Q hV hn
  exact perp_kerfQ h hγ₀ h1 fun γ hγ hγX =>
    zR_equivariant hV hS g lam lam' hl p γ ((mem_gam0).2 ⟨hγ, hγX⟩)

end KLev

/-! ### The quotient `T/(A + K X)` and its type map -/

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a false t₁ t₂).p]

local notation "𝒥" => sqJ I a false t₁ t₂

variable (hp : I.p = 2) (S : OmData (sqJ I a false t₁ t₂) a L)

local notation "ρT" => sqRep (omegaG S.Q)

/-- The denominator `A + K X` of `I_W`, as an additive subgroup. -/
noncomputable abbrev denW : AddSubgroup (Matrix (Fin S.n) (Fin S.n) L) :=
  ((altSub : Submodule L (Matrix (Fin S.n) (Fin S.n) L)) ⊔ L ∙ qRepX S.Q).toAddSubgroup

/-- `I_W = T/(A + K X)`. -/
abbrev QW : Type := Matrix (Fin S.n) (Fin S.n) L ⧸ denW S

include hp in
omit hcI in
theorem sqRep_denW (g : omegaG S.Q) {Y : Matrix (Fin S.n) (Fin S.n) L} (hY : Y ∈ denW S) :
    ρT g Y ∈ denW S :=
  sqRep_altX (hK2 := charP_two_of hp) S.hV S.hS g hY

/-- The action of `g` on `I_W`. -/
noncomputable def actW (g : (𝒥).grp) : QW S →+ QW S :=
  QuotientAddGroup.map _ _ ((ρT (S.σ g)).toAddMonoidHom) fun _ hY => sqRep_denW hp S _ hY

omit hcI in
theorem actW_mk (g : (𝒥).grp) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    actW hp S g (QuotientAddGroup.mk Y) = QuotientAddGroup.mk (ρT (S.σ g) Y) := rfl

/-- **The representation on `I_W = T/(A + K X)`.** -/
noncomputable def rhoWq : Representation ℤ (𝒥).grp (QW S) where
  toFun g := (actW hp S g).toIntLinearMap
  map_one' := LinearMap.ext fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H Y =>
      change actW hp S 1 (QuotientAddGroup.mk Y) = _
      rw [actW_mk, map_one, map_one]
      rfl
  map_mul' g h := LinearMap.ext fun q => by
    induction q using QuotientAddGroup.induction_on with
    | H Y =>
      change actW hp S _ (QuotientAddGroup.mk Y) = actW hp S _ (actW hp S _ (QuotientAddGroup.mk Y))
      rw [actW_mk, actW_mk, actW_mk, map_mul, map_mul]
      rfl

omit hcI in
theorem rhoWq_mk (g : (𝒥).grp) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    rhoWq hp S g (QuotientAddGroup.mk Y) = QuotientAddGroup.mk (ρT (S.σ g) Y) := rfl

/-- **The type map onto the socle `(Γ + K X)/(A + K X)` of `I_W`**: `v ↦ [diag((U v)²)]`. -/
noncomputable def typeW : (Fin (I.d a) → ZMod I.p) →+ QW S where
  toFun v := QuotientAddGroup.mk (diagSq (S.U false *ᵥ fun l => cL (p := I.p) (L := L) (v l)))
  map_zero' := by
    rw [show (fun l => cL (p := I.p) (L := L) ((0 : Fin (I.d a) → ZMod I.p) l)) = 0 by
      funext l; simp, Matrix.mulVec_zero]
    rw [show diagSq (0 : Fin S.n → L) = 0 by ext i j; simp [diagSq]]
    rfl
  map_add' v v' := by
    rw [show (fun l => cL (p := I.p) (L := L) ((v + v') l)) =
        (fun l => cL (p := I.p) (L := L) (v l)) + fun l => cL (p := I.p) (L := L) (v' l) by
      funext l; simp, Matrix.mulVec_add, diagSq_add (two_eq_zero_of hp)]
    rfl

omit hcI in
theorem typeW_equivariant (g : (𝒥).grp) (v : Fin (I.d a) → ZMod I.p) :
    typeW hp S (natMat 𝒥 a false g *ᵥ v) = rhoWq hp S g (typeW hp S v) := by
  change QuotientAddGroup.mk _ = rhoWq hp S g (QuotientAddGroup.mk _)
  rw [rhoWq_mk, sqRep_apply', OmData.σ_val]
  have hU : (S.U false *ᵥ fun l => cL (p := I.p) (L := L) ((natMat 𝒥 a false g *ᵥ v) l)) =
      ((S.ρ g : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L) *ᵥ
        (S.U false *ᵥ fun l => cL (p := I.p) (L := L) (v l)) := by
    have := coE_natMat S false g v
    rw [coE_apply, coE_apply] at this
    rw [this]
    simp [rhoM]
  rw [hU]
  refine (QuotientAddGroup.eq.2 ?_).symm
  have := conj_diagSq (two_eq_zero_of hp) ((S.ρ g : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L)
    (S.U false *ᵥ fun l => cL (p := I.p) (L := L) (v l))
  have h2 := (altSub : Submodule L (Matrix (Fin S.n) (Fin S.n) L)).neg_mem this
  rw [neg_sub] at h2
  refine Submodule.mem_sup_left ?_
  rw [show -(((S.ρ g : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L) *
      diagSq (S.U false *ᵥ fun l => cL (v l)) *
        ((S.ρ g : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L)ᵀ) +
      diagSq (((S.ρ g : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L) *ᵥ
        (S.U false *ᵥ fun l => cL (v l))) =
      diagSq (((S.ρ g : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L) *ᵥ
        (S.U false *ᵥ fun l => cL (v l))) -
        ((S.ρ g : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L) *
          diagSq (S.U false *ᵥ fun l => cL (v l)) *
            ((S.ρ g : GL (Fin S.n) L) : Matrix (Fin S.n) (Fin S.n) L)ᵀ by abel]
  exact h2

omit hcI in
/-- **The socle `(Γ + K X)/(A + K X)` is spanned by type images**: the class of an element of
`Γ + K X` is the image of a vector of the natural module under `typeW`. -/
theorem sym_eq_typeW {P : Matrix (Fin S.n) (Fin S.n) L}
    (hP : P ∈ (symSub : Submodule L (Matrix (Fin S.n) (Fin S.n) L)) ⊔ L ∙ qRepX S.Q) :
    ∃ v, typeW hp S v = QuotientAddGroup.mk P := by
  obtain ⟨γ, hγ, z, hz, rfl⟩ := Submodule.mem_sup.1 hP
  have hγs : γᵀ = γ := by
    have h0 : γ + γᵀ = 0 := hγ
    have h2 : (2 : L) = 0 := two_eq_zero_of hp
    calc γᵀ = γᵀ + (γ + γᵀ) := by rw [h0, add_zero]
      _ = γ + (γᵀ + γᵀ) := by abel
      _ = γ := by
        rw [show γᵀ + γᵀ = (2 : L) • γᵀ by rw [two_smul], h2, zero_smul, add_zero]
  choose u hu using fun k => exists_sqrt (two_eq_zero_of hp) (γ k k)
  obtain ⟨v, hv⟩ := (S.hU false).2 u
  refine ⟨v, ?_⟩
  change QuotientAddGroup.mk (diagSq (S.U false *ᵥ fun l => cL (p := I.p) (L := L) (v l))) = _
  rw [show (S.U false *ᵥ fun l => cL (p := I.p) (L := L) (v l)) = u from hv]
  refine QuotientAddGroup.eq.2 ?_
  have h := sym_sub_dgT_mem γ hγs
  have hd : diagSq u = dgT γ := by
    rw [dgT_eq_diagonal]
    ext i j
    simp [diagSq, Matrix.diagonal_apply, hu]
  rw [hd]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rw [show -dgT γ + (γ + c • qRepX S.Q) = (γ - dgT γ) + c • qRepX S.Q by abel]
  exact Submodule.add_mem _ (Submodule.mem_sup_left h)
    (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))

end GroupIso.W21CogenO
