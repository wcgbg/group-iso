import GroupIso.Deg2.W5Cl.Index

/-!
# The ambient group of the characteristic-two classical solver and its index

The ambient group of Steps C3–C4 of the classical solver in characteristic `2` (Subsubsection
`family:projected-equation-construction`), and the index bound of
Subsubsection `family:derived-filter-construction` ("Its image has size
`p^{O(d)}`: the determinant groups have order at most the product of the original field sizes,
and each orthogonal factor adds at most four character values").

In characteristic `2` a quadratic form is not determined by its polar form, so the ambient group
`W5Cl.gInv` of the odd-characteristic branch (the elements of `∏_i GL(V_i)` preserving every
bilinear form on `W⁺` that `D` preserves) contains the polar symplectic group of each orthogonal
factor, in which `D` may have index larger than the budget. The paper uses the polar symplectic
group in the matrix equations and imposes `g Q_V = Q_V` on the quadratic form itself (`family:projected-equation-construction`). The form solver includes these quadratic equations in the same instance as the
matrix equations (`family:projected-equation-construction`). Its complete coset preserves every `Q_V`.

* `qf M v = vᵀ M v`: the quadratic form of a matrix; `PresQ R g M`: the action of `g` on (the dual
  of) `W⁺` preserves the quadratic form of `M` (the convention of `W5Cl.Pres`: a matrix transforms
  by `M ↦ γ(g) M γ(g)ᵀ`, so its quadratic form by `q ↦ q ∘ γ(g)ᵀ`); `DInvQ R M`: every element of
  `D` does;
* `qInv R`: the elements of `gInv R` preserving every quadratic form on `W⁺` preserved by `D`. It
  contains `D` (`grp_le_qInv`).
* `qInv_index_of_valid`: for a valid instance of `family:representation-reduction` (any `p`), `D`
  has index at most the budget in `qInv R`. Among the `D`-invariant quadratic forms are the
  `F_p`-coordinates `ℓ ∘ Q_i ∘ ψ_i⁻¹` of the defining quadratic form of each orthogonal factor, on
  the block `V_i^*` (`qformHom`, `dInvQ_qform`); preserving them preserves `Q_i` (`tAct_quad`), so
  an element of `qInv` acts on each `K_i^{n_i}` by an element of the full classical group
  (`exists_full_q`), in which the derived group has index at most `2 |K_i| ≤ p^{d_i}`
  (`Classical.family_classical_characters`, `family:classical-characters`: the Dickson invariant in
  characteristic `2`).
-/

namespace GroupIso.W7ClTwo

open Matrix GroupIso.Classical GroupIso.W5Cl

noncomputable section

/-! ### Quadratic forms of matrices -/

/-- The quadratic form `v ↦ vᵀ M v` of a square matrix. -/
def qf {ι S : Type*} [Fintype ι] [CommRing S] (M : Matrix ι ι S) (v : ι → S) : S :=
  v ⬝ᵥ M *ᵥ v

theorem qf_mul_transpose {ι κ S : Type*} [Fintype ι] [Fintype κ] [CommRing S]
    (A : Matrix ι κ S) (M : Matrix κ κ S) (v : ι → S) :
    qf (A * M * Aᵀ) v = qf M (Aᵀ *ᵥ v) := by
  rw [qf, qf, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

variable (R : ReprRedInst)

/-- **`g` preserves the quadratic form of `M`**: `q_M ∘ γ(g)ᵀ = q_M`, the quadratic form of
`γ(g) M γ(g)ᵀ` (`W5Cl.Pres`) equals that of `M`. -/
def PresQ (g : R.Amb) (M : Matrix (WIdx R) (WIdx R) (ZMod R.p)) : Prop :=
  ∀ v, qf M ((gamM R g)ᵀ *ᵥ v) = qf M v

/-- The quadratic form of `M` is preserved by every element of the group `D` of `R`. -/
def DInvQ (M : Matrix (WIdx R) (WIdx R) (ZMod R.p)) : Prop := ∀ h ∈ R.grp, PresQ R h M

/-- **The ambient group of the characteristic-two branch**: the elements of `gInv R` (preserving
every bilinear form on `W⁺` preserved by `D`) that also preserve every quadratic form on `W⁺`
preserved by `D`. -/
def qInv : Subgroup R.Amb where
  carrier := {g | g ∈ gInv R ∧ ∀ M, DInvQ R M → PresQ R g M}
  one_mem' := ⟨(gInv R).one_mem, fun M _ v => by simp⟩
  mul_mem' := by
    rintro g h ⟨hg, hg'⟩ ⟨hh, hh'⟩
    refine ⟨(gInv R).mul_mem hg hh, fun M hM v => ?_⟩
    rw [map_mul, transpose_mul, ← mulVec_mulVec, hh' M hM, hg' M hM]
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    refine ⟨(gInv R).inv_mem hg, fun M hM v => ?_⟩
    rw [← hg' M hM, mulVec_mulVec, ← transpose_mul, gamM_inv_mul, transpose_one, one_mulVec]

theorem grp_le_qInv : R.grp ≤ qInv R := fun _ hg => ⟨grp_le_gInv R hg, fun _ hM => hM _ hg⟩

theorem qInv_le_gInv : qInv R ≤ gInv R := fun _ hg => hg.1

/-! ### Quadratic forms supported on one block -/

theorem transpose_ιL_mul_ιL (s : Option (Fin R.t × Bool)) :
    (ιL R s)ᵀ * ιL R s = 1 := by
  ext a b
  simp only [Matrix.mul_apply, transpose_apply, ιL, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ (posL R s b), ite_eq_left (Finset.mem_univ _),
    Matrix.one_apply]
  by_cases h : a = b
  · simp [h]
  · rw [ite_eq_right fun e => h (posL_injective R s e).symm, ite_eq_right h]

theorem qf_single (s : Option (Fin R.t × Bool)) (M : Matrix (Fin (dimL R s)) (Fin (dimL R s))
    (ZMod R.p)) (v : WIdx R → ZMod R.p) : qf (single R s s M) v = qf M ((ιL R s)ᵀ *ᵥ v) :=
  qf_mul_transpose _ _ _

/-- A quadratic form supported on the block `s` is preserved by `g` exactly when its restriction
to the block is preserved by the transposed action of `g` there. -/
theorem presQ_single_iff (g : R.Amb) (s : Option (Fin R.t × Bool))
    (M : Matrix (Fin (dimL R s)) (Fin (dimL R s)) (ZMod R.p)) :
    PresQ R g (single R s s M) ↔ ∀ w, qf M ((blkL R g s)ᵀ *ᵥ w) = qf M w := by
  have key : ∀ v, (ιL R s)ᵀ *ᵥ ((gamM R g)ᵀ *ᵥ v) = (blkL R g s)ᵀ *ᵥ ((ιL R s)ᵀ *ᵥ v) := by
    intro v
    rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, ← transpose_mul, gamM_mul_ιL]
  simp only [PresQ, qf_single, key]
  constructor
  · intro h w
    have := h (ιL R s *ᵥ w)
    have e : (ιL R s)ᵀ *ᵥ (ιL R s *ᵥ w) = w := by
      rw [mulVec_mulVec, transpose_ιL_mul_ιL, one_mulVec]
    rwa [e] at this
  · intro h v
    exact h _

/-- A quadratic form supported on the dual block `V_i^*` is preserved by `g` exactly when the
quadratic form it defines on `V_i` is preserved by `g_i`. -/
theorem presQ_dual_iff (g : R.Amb) (i : Fin R.t)
    (M : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) :
    PresQ R g (single R (some (i, true)) (some (i, true)) M) ↔
      ∀ w, qf M (((g i : GL _ _) : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) *ᵥ w) =
        qf M w := by
  rw [presQ_single_iff]
  simp only [blkL, dualHomR, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk, transpose_transpose]
  set G : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p) := ((g i : GL _ _) :
    Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) with hG
  set H : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p) := (((g i)⁻¹ : GL _ _) :
    Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) with hH
  have h1 : H * G = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h2 : G * H = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  constructor
  · intro h w
    have := h (G *ᵥ w)
    rw [mulVec_mulVec, h1, one_mulVec] at this
    exact this.symm
  · intro h w
    have := h (H *ᵥ w)
    rw [mulVec_mulVec, h2, one_mulVec] at this
    exact this.symm

/-! ### The defining quadratic forms of the orthogonal factors -/

section QuadSide

variable {K : Type} [Field K] {n : ℕ}

/-- A full classical group element preserves the form; conversely, a matrix preserving the
biadditive form `bform F` and, for an orthogonal factor, the quadratic form itself lies in the full
classical group (in every characteristic: `family:projected-equation-construction`, "impose the additional equation
`gQ_V = Q_V` on the quadratic form itself"). -/
theorem mem_full_of_bform_q {F : ClForm K n} {g : GL (Fin n) K}
    (hb : ∀ u v, bform F ((g : Matrix _ _ K) *ᵥ u) ((g : Matrix _ _ K) *ᵥ v) = bform F u v)
    (hq : ∀ Q, F = .orthogonal Q → ∀ v, Q ((g : Matrix _ _ K) *ᵥ v) = Q v) :
    g ∈ F.full := by
  cases F with
  | linear => exact Subgroup.mem_top _
  | symplectic J =>
    show ((g : Matrix (Fin n) (Fin n) K).map (RingHom.id K))ᵀ * J * g = J
    rw [show (g : Matrix (Fin n) (Fin n) K).map (RingHom.id K) = g from rfl]
    refine matrix_eq_of_form fun u v => ?_
    rw [← form_mulVec]
    exact hb u v
  | unitary σ H =>
    show ((g : Matrix (Fin n) (Fin n) K).map (σ : K →+* K))ᵀ * H * g = H
    refine matrix_eq_of_form fun u v => ?_
    have h := hb (fun a => σ.symm (u a)) v
    simp only [bform, RingEquiv.apply_symm_apply] at h
    have hσ : (fun a => σ (((g : Matrix _ _ K) *ᵥ fun a => σ.symm (u a)) a)) =
        ((g : Matrix (Fin n) (Fin n) K).map (σ : K →+* K)) *ᵥ u := by
      funext a
      have := RingHom.map_mulVec (σ : K →+* K) (g : Matrix (Fin n) (Fin n) K)
        (fun a => σ.symm (u a)) a
      simpa [Function.comp_def] using this
    rw [hσ, mulVec_dotProduct', mulVec_mulVec, mulVec_mulVec] at h
    exact h
  | orthogonal Q => exact hq Q rfl

end QuadSide

section Main

variable {R} {Fs : Fin R.t → ClFactor R.p}
  (ψ : ∀ i : Fin R.t, (Fin (Fs i).n → (Fs i).K) ≃+ (Fin (R.d i) → ZMod R.p))

/-- The `F_p`-form `ℓ(B(ψ_i⁻¹ u, ψ_i⁻¹ v))` on `V_i`, for a `K_i`-bilinear companion `B` of a
quadratic form (`B(v, v) = Q(v)`). -/
def qformHom (i : Fin R.t) (B : LinearMap.BilinMap (Fs i).K (Fin (Fs i).n → (Fs i).K) (Fs i).K)
    (ℓ : (Fs i).K →+ ZMod R.p) :
    (Fin (R.d i) → ZMod R.p) →+ (Fin (R.d i) → ZMod R.p) →+ ZMod R.p :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
    (fun v => ℓ (B ((ψ i).symm u) ((ψ i).symm v))) (fun v v' => by simp))
    (fun u u' => by ext v; simp)

theorem qf_qform (i : Fin R.t) (B : LinearMap.BilinMap (Fs i).K (Fin (Fs i).n → (Fs i).K) (Fs i).K)
    (ℓ : (Fs i).K →+ ZMod R.p) (u : Fin (R.d i) → ZMod R.p) :
    qf (addGram (qformHom ψ i B ℓ)) u = ℓ (B.toQuadraticMap ((ψ i).symm u)) := by
  rw [qf, addGram_apply, LinearMap.BilinMap.toQuadraticMap_apply]
  rfl

variable {ψ} {Φ : ClProd Fs →* R.grp}

/-- The `F_p`-coordinates of the defining quadratic form of an orthogonal factor, on the block
`V_i^*`, are preserved by `D`. -/
theorem dInvQ_qform (hsurj : Function.Surjective Φ) (hψ : Inter ψ Φ) (i : Fin R.t)
    {Q : QuadraticForm (Fs i).K (Fin (Fs i).n → (Fs i).K)} (hF : (Fs i).form = .orthogonal Q)
    (B : LinearMap.BilinMap (Fs i).K (Fin (Fs i).n → (Fs i).K) (Fs i).K)
    (hB : B.toQuadraticMap = Q) (ℓ : (Fs i).K →+ ZMod R.p) :
    DInvQ R (single R (some (i, true)) (some (i, true)) (addGram (qformHom ψ i B ℓ))) := by
  intro h hh
  obtain ⟨x, hx⟩ := act_of_mem hsurj hψ hh
  rw [presQ_dual_iff]
  intro u
  obtain ⟨w, rfl⟩ := (ψ i).surjective u
  rw [hx, qf_qform, qf_qform, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hB]
  have hm := (Fs i).form.derived_le_full (x i).2
  generalize ((x i : (Fs i).form.derived) : GL (Fin (Fs i).n) (Fs i).K) = c at hm
  rw [hF] at hm
  have hc : ∀ v, Q ((c : Matrix _ _ (Fs i).K) *ᵥ v) = Q v := hm
  rw [hc]

/-- An element of `qInv` preserves the defining quadratic form of each orthogonal factor. -/
theorem tAct_quad [Fact R.p.Prime] (hsurj : Function.Surjective Φ) (hψ : Inter ψ Φ) {g : R.Amb}
    (hg : g ∈ qInv R) (i : Fin R.t)
    {Q : QuadraticForm (Fs i).K (Fin (Fs i).n → (Fs i).K)} (hF : (Fs i).form = .orthogonal Q)
    (v : Fin (Fs i).n → (Fs i).K) : Q (tAct ψ g i v) = Q v := by
  obtain ⟨B, hB⟩ := LinearMap.BilinMap.toQuadraticMap_surjective Q
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_addHom (p := R.p) _ fun ℓ => ?_
  have h := (presQ_dual_iff R g i _).1 (hg.2 _ (dInvQ_qform hsurj hψ i hF B hB ℓ)) (ψ i v)
  rw [qf_qform, qf_qform, AddEquiv.symm_apply_apply, hB] at h
  rw [map_sub, sub_eq_zero]
  exact h

/-- **An element of `qInv` acts on `K_i^{n_i}` by an element of the full classical group**
(`family:projected-equation-construction`): it is `K_i`-linear and preserves the defining
form (as an element of `gInv`) and, for an orthogonal factor, the defining quadratic form. -/
theorem exists_full_q [Fact R.p.Prime] (hsurj : Function.Surjective Φ)
    (hψ : Inter ψ Φ) {g : R.Amb} (hg : g ∈ qInv R) (i : Fin R.t) :
    ∃ m : (Fs i).form.full, ∀ v,
      ((m : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K) *ᵥ v = tAct ψ g i v := by
  have hg' : g ∈ gInv R := qInv_le_gInv R hg
  let L : (Fin (Fs i).n → (Fs i).K) →ₗ[(Fs i).K] (Fin (Fs i).n → (Fs i).K) :=
    { toFun := tAct ψ g i, map_add' := tAct_add ψ g i,
      map_smul' := fun c v => tAct_smul hsurj hψ hg' i c v }
  let L' : (Fin (Fs i).n → (Fs i).K) →ₗ[(Fs i).K] (Fin (Fs i).n → (Fs i).K) :=
    { toFun := tAct ψ g⁻¹ i, map_add' := tAct_add ψ g⁻¹ i,
      map_smul' := fun c v => tAct_smul hsurj hψ ((gInv R).inv_mem hg') i c v }
  have h1 : L ∘ₗ L' = LinearMap.id := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, L, L',
      ← tAct_mul, mul_inv_cancel, tAct_one]
  have h2 : L' ∘ₗ L = LinearMap.id := LinearMap.ext fun v => by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply, L, L',
      ← tAct_mul, inv_mul_cancel, tAct_one]
  let m : GL (Fin (Fs i).n) (Fs i).K :=
    ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' L',
      by rw [← LinearMap.toMatrix'_comp, h1, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, h2, LinearMap.toMatrix'_id]⟩
  have hm : ∀ v, (m : Matrix _ _ (Fs i).K) *ᵥ v = tAct ψ g i v := fun v =>
    LinearMap.toMatrix'_mulVec L v
  refine ⟨⟨m, mem_full_of_bform_q (fun u v => ?_) fun Q hF v => ?_⟩, hm⟩
  · rw [hm, hm]
    exact tAct_bform hsurj hψ hg' i u v
  · rw [hm]
    exact tAct_quad hsurj hψ hg i hF v

end Main

/-! ### The index bound -/

/-- **The index of `D` in the ambient group `qInv`** (`family:derived-filter-construction`, with
`family:classical-characters`, and `family:projected-equation-construction`): for a valid instance of
`family:representation-reduction` (in any characteristic, in particular `p = 2`), `D` has index at
most the budget in `qInv`. Through the classical witness `D ≅ ∏_i Cl(n_i, K_i)` and the
identifications `ψ_i`, each element of `qInv` acts on `K_i^{n_i}` by an element of the full
classical group (`exists_full_q`), and the index of the derived group there is at most
`2 |K_i| ≤ p^{d_i}` (`Classical.family_classical_characters`, `W5Cl.two_card_le`). -/
theorem qInv_index_of_valid (R : ReprRedInst) (hR : R.Valid) :
    (R.grp.subgroupOf (qInv R)).index ≤ R.budget := by
  have : Fact R.p.Prime := ⟨hR.prime⟩
  obtain ⟨Fs, Φ, hStab, -, hsurj, ψ, hψ⟩ := hR.classical
  have hψ' : Inter ψ Φ := hψ
  have key : ∀ (g : qInv R) (i : Fin R.t), ∃ m : (Fs i).form.full, ∀ v,
      ((m : GL (Fin (Fs i).n) (Fs i).K) : Matrix _ _ (Fs i).K) *ᵥ v = tAct ψ g i v :=
    fun g i => exists_full_q hsurj hψ' g.2 i
  choose mOf hmOf using key
  classical
  refine (index_le_of_fun' _ (fun (g : qInv R) (i : Fin R.t) =>
    (QuotientGroup.mk (mOf g i) :
      (Fs i).form.full ⧸ ((Fs i).form.derived.subgroupOf (Fs i).form.full))) ?_).trans ?_
  · intro g h hgh
    rw [Subgroup.mem_subgroupOf]
    have hi : ∀ i, (((mOf g i)⁻¹ * mOf h i : (Fs i).form.full) : GL (Fin (Fs i).n) (Fs i).K) ∈
        (Fs i).form.derived := fun i =>
      Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (congrFun hgh i))
    let c : ClProd Fs := fun i => ⟨_, hi i⟩
    have hc : ((Φ c : R.grp) : R.Amb) = ((g⁻¹ * h : qInv R) : R.Amb) := by
      funext i
      apply Units.ext
      refine matrix_eq_of_mulVec fun u => ?_
      obtain ⟨v, rfl⟩ := (ψ i).surjective u
      rw [hψ c i v]
      have e1 : ((mOf g i : GL (Fin (Fs i).n) (Fs i).K) :
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ tAct ψ ((g : R.Amb)⁻¹ * h) i v =
            ((mOf h i : GL (Fin (Fs i).n) (Fs i).K) :
              Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ v := by
        rw [hmOf, hmOf, ← tAct_mul, mul_inv_cancel_left]
      have e2 : ((ClProd.nat Fs i c : GL _ _) : Matrix _ _ (Fs i).K) *ᵥ v =
          tAct ψ ((g : R.Amb)⁻¹ * h) i v := by
        change ((((mOf g i)⁻¹ * mOf h i : (Fs i).form.full) : GL (Fin (Fs i).n) (Fs i).K) :
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ v = _
        rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, ← mulVec_mulVec, ← e1,
          mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
      rw [e2, tAct, AddEquiv.apply_symm_apply]
      rfl
    rw [← hc]
    exact (Φ c).2
  · rw [Nat.card_pi]
    calc ∏ i : Fin R.t, Nat.card ((Fs i).form.full ⧸
          ((Fs i).form.derived.subgroupOf (Fs i).form.full))
        ≤ ∏ i : Fin R.t, R.p ^ R.d i := by
          refine Finset.prod_le_prod fun i _ => ?_
          exact (family_classical_characters (p := R.p) (Fs i).form (hStab i).1
            (hStab i).2).2.trans (two_card_le (by have := (hStab i).2.1; omega) (ψ i))
      _ = R.p ^ R.dims.sum := by
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [← Fin.sum_univ_getElem]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [ReprRedInst.d]
      _ ≤ R.budget := hR.budget

end

end GroupIso.W7ClTwo
