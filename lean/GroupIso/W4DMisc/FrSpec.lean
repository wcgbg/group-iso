import GroupIso.W4DMisc.FrNP
import GroupIso.W4DMisc.FrProj
import GroupIso.W4DMisc.FrOut

/-!
# `transport:frames`: the transporter

`transport:frames`. For a valid instance and a representation `ρ` of `H` with the listed values:

* `trans_char`: `Φ(a, h)` lies in the transporter of `frBase` (for `rhoN ρ` and zero
  translations) exactly when `act(h) f a⁻¹ ≡ g` modulo `Hom(E, V ⊗ K₀)`;
* `T_char`: `h · im f = im g` exactly when such an `a` exists (`map_im_eq_iff`);
* `frOut_spec`: the projected answer is the complete `H`-transporter.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b Matrix

/-- The consequences of validity used below. -/
structure FrHyp (r c : ℕ) (I : FramesInst) : Prop where
  prime : I.p.Prime
  perms : PermsOK I.m I.gens
  reps_len : I.reps.length = I.gens.length
  reps_row : ∀ row ∈ I.reps, row.length = I.dims.length
  s_le : I.s ≤ I.dims.length
  v_lt : I.vIdx < I.s
  fac : ∀ cc ∈ I.C₀, ∀ f ∈ cc, I.s ≤ f.idx ∧ f.idx < I.dims.length
  nb : I.p ^ I.e ≤ frNB c I
  cap : ∀ cc ∈ I.C₀, compDim I.d cc ≤ frCap r I
  K_le_U : I.K₀sp ≤ I.U₀sp
  inv : ∀ ρ, I.RepOK ρ → ∀ h, I.U₀sp.map (Matrix.toLin' (shapeMat I.p I.d (fun i => ρ i h) I.C₀))
    ≤ I.U₀sp ∧ I.K₀sp.map (Matrix.toLin' (shapeMat I.p I.d (fun i => ρ i h) I.C₀)) ≤ I.K₀sp

/-! ### `V ⊗ S` under `A ⊗ B` -/

section Tensor

variable {K : Type*} [Field K]

theorem kron_mulVec_pureT {a D : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin D) (Fin D) K)
    (v : Fin a → K) (u : Fin D → K) : kron A B *ᵥ pureT v u = pureT (A *ᵥ v) (B *ᵥ u) := by
  funext k
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [Matrix.mulVec, dotProduct, pureT, Equiv.symm_apply_apply]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun l' _ => ?_
  simp only [Equiv.symm_apply_apply, kron, reindex_apply, submatrix_apply, kroneckerMap_apply]
  ring

theorem tensorLeft_map_le {a D : ℕ} (A : Matrix (Fin a) (Fin a) K) (B : Matrix (Fin D) (Fin D) K)
    {S : Submodule K (Fin D → K)} (hB : S.map (Matrix.toLin' B) ≤ S) :
    (tensorLeft a S).map (Matrix.toLin' (kron A B)) ≤ tensorLeft a S := by
  rw [Submodule.map_le_iff_le_comap]
  refine Submodule.span_le.2 ?_
  rintro w ⟨v, u, hu, rfl⟩
  show kron A B *ᵥ pureT v u ∈ tensorLeft a S
  rw [kron_mulVec_pureT]
  exact Submodule.subset_span ⟨A *ᵥ v, B *ᵥ u, hB ⟨u, hu, by simp [Matrix.toLin'_apply]⟩, rfl⟩

theorem tensorLeft_mono {a D : ℕ} {S S' : Submodule K (Fin D → K)} (h : S ≤ S') :
    tensorLeft a S ≤ tensorLeft a S' :=
  Submodule.span_mono fun _ ⟨v, u, hu, hw⟩ => ⟨v, u, h hu, hw⟩

end Tensor

section Spec

variable (r c : ℕ) (I : FramesInst) [Fact I.p.Prime] (hH : FrHyp r c I)

theorem act_mul (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (g h : I.H) : I.act ρ (g * h) = I.act ρ g * I.act ρ h := by
  simp only [FramesInst.act, map_mul]
  rw [shapeMat_mul, kron_mul]

theorem act_one (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) :
    I.act ρ 1 = 1 := by
  simp only [FramesInst.act, map_one]
  rw [shapeMat_one, kron_one]

theorem act_injective (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (h : I.H) : Function.Injective (I.act ρ h).mulVec := by
  intro v w hvw
  have := congrArg (I.act ρ h⁻¹).mulVec hvw
  simp only [Matrix.mulVec_mulVec, ← act_mul, inv_mul_cancel, act_one, Matrix.one_mulVec] at this
  exact this

include hH in
theorem VK₀_map (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (hρ : I.RepOK ρ) (h : I.H) : I.VK₀.map (Matrix.toLin' (I.act ρ h)) = I.VK₀ := by
  have hle : ∀ g : I.H, I.VK₀.map (Matrix.toLin' (I.act ρ g)) ≤ I.VK₀ := fun g =>
    tensorLeft_map_le _ _ (hH.inv ρ hρ g).2
  refine le_antisymm (hle h) ?_
  intro v hv
  refine ⟨I.act ρ h⁻¹ *ᵥ v, hle h⁻¹ ⟨v, hv, rfl⟩, ?_⟩
  simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← act_mul]
  rw [act_one, Matrix.one_mulVec]

include hH in
/-- **`h · im f = im g` exactly when `act(h) f a⁻¹ ≡ g` for some `a`.** -/
theorem T_char (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (hρ : I.RepOK ρ) (hf : ∀ v, I.fMat.mulVec v ∈ I.VK₀ → v = 0) (h : I.H) :
    I.imF.map (Matrix.toLin' (I.act ρ h)) = I.imG ↔
      ∃ a : GL (Fin I.e) (ZMod I.p),
        I.act ρ h * I.fMat * (a : Matrix (Fin I.e) (Fin I.e) (ZMod I.p))⁻¹ - I.gMat ∈
          homSub I.VK₀ I.e :=
  map_im_eq_iff _ (VK₀_map r c I hH ρ hρ h) (act_injective I ρ h) _ _ hf

theorem restrictRho_rhoN (hb : I.p ^ I.e ≤ frNB c I) (hperms : PermsOK I.m I.gens)
    (hs : I.s ≤ I.dims.length) (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p)) :
    restrictRho r c I hb hperms hs (rhoN r c I hb hperms hs ρ) = ρ := by
  funext j
  ext1 h
  simp only [restrictRho, MonoidHom.coe_comp, Function.comp_apply, castHom_apply, rhoN_shift,
    hsnd_iotaH, castM_trans, castM_rfl]

include hH in
/-- **The transporter of `frBase`**: `Φ(a, h)` maps `x = f` to `y = g` modulo `P` exactly when
`act(h) f a⁻¹ ≡ g` modulo `Hom(E, V ⊗ K₀)`. -/
theorem trans_char (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (hρ : I.RepOK ρ) (x : GL (Fin I.e) (ZMod I.p) × Equiv.Perm (Fin I.m)) (hx : x.2 ∈ I.H) :
    pairHomK hH.nb I.m x ∈ (frBase r c I).Trans (decFp (frBase r c I).field.p)
        (rhoN r c I hH.nb hH.perms hH.s_le ρ) (fun _ => 0) ↔
      I.act ρ ⟨x.2, hx⟩ * I.fMat * (x.1 : Matrix (Fin I.e) (Fin I.e) (ZMod I.p))⁻¹ - I.gMat ∈
        homSub I.VK₀ I.e := by
  have hfac : ∀ cc ∈ I.C₀, ∀ f ∈ cc, f.idx < I.dims.length := fun cc hc f hf => (hH.fac cc hc f hf).2
  have hρ' := rhoN_repOK r c I hH.nb hH.perms hH.s_le ρ hH.reps_len hH.reps_row hρ
  have hX : decVec (decFp I.p) (frBase r c I).D (frBase r c I).x =
      frPsi r c I hH.s_le hH.v_lt I.fMat := decVec_frVec r c I hH.s_le hH.v_lt hH.cap I.f
  have hY : decVec (decFp I.p) (frBase r c I).D (frBase r c I).y =
      frPsi r c I hH.s_le hH.v_lt I.gMat := decVec_frVec r c I hH.s_le hH.v_lt hH.cap I.g
  have hP : (frBase r c I).Psp (decFp I.p) =
      (homSub I.VK₀ I.e).map (frPsi r c I hH.s_le hH.v_lt) :=
    spanVecs_frHom r c I hH.s_le hH.v_lt hH.cap I.K₀
  have key : ∀ h' : (frBase r c I).H, h'.1 = pairHomK hH.nb I.m x →
      ((frBase r c I).L (rhoN r c I hH.nb hH.perms hH.s_le ρ) h' *ᵥ
        decVec (decFp I.p) (frBase r c I).D (frBase r c I).x + 0 -
        decVec (decFp I.p) (frBase r c I).D (frBase r c I).y ∈
          (frBase r c I).Psp (decFp I.p) ↔
        I.act ρ ⟨x.2, hx⟩ * I.fMat * (x.1 : Matrix (Fin I.e) (Fin I.e) (ZMod I.p))⁻¹ - I.gMat ∈
          homSub I.VK₀ I.e) := by
    intro h' hh'
    have hpi := piF_eq r c I hH.nb hH.perms hh'
    have h2 : hsnd r c I hH.nb hH.perms h' = ⟨x.2, hx⟩ := Subtype.ext (by rw [hsnd_val, hpi])
    have h1 : hfst r c I hH.nb hH.perms h' = x.1 := by rw [hfst_val, hpi]
    rw [hX, hY, hP, frL_psi r c I hH.nb hH.perms hH.s_le hH.v_lt hH.reps_len hH.reps_row hfac _ hρ',
      restrictRho_rhoN, h1, h2, add_zero, ← map_sub]
    exact ⟨fun ⟨z, hz, he⟩ => frPsi_injective r c I hH.s_le hH.v_lt he ▸ hz,
      fun h => ⟨_, h, rfl⟩⟩
  constructor
  · rintro ⟨h', hh', hT⟩
    exact (key h' hh').1 hT
  · intro hcond
    exact ⟨⟨_, (mem_frH r c I hH.nb hH.perms x).2 hx⟩, rfl,
      (key ⟨_, (mem_frH r c I hH.nb hH.perms x).2 hx⟩ rfl).2 hcond⟩

include hH in
/-- **The projected answer is the complete `H`-transporter** (`transport:frames`). -/
theorem frOut_spec (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (hρ : I.RepOK ρ) (hf : ∀ v, I.fMat.mulVec v ∈ I.VK₀ → v = 0) (out : TransOut)
    (hout : TransOutSpec (frBase r c I).H ((frBase r c I).Trans (decFp (frBase r c I).field.p)
      (rhoN r c I hH.nb hH.perms hH.s_le ρ) (fun _ => 0)) out) :
    TransOutSpec I.H
      {σ | ∃ h : I.H, h.1 = σ ∧ I.imF.map (Matrix.toLin' (I.act ρ h)) = I.imG} (frOut c I out) := by
  refine transOutSpec_proj (pairHomK hH.nb I.m) (pairHomK_injective hH.nb I.m)
    (fun x l hl => projL_rep hH.nb hl) I.H (frBase r c I).H (mem_frH r c I hH.nb hH.perms)
    (fun σ hσ => ?_) _ _ (fun x hx hT => ?_) (fun h hh hT => ?_) out hout
  · rw [frH_eq r c I hH.nb hH.perms] at hσ
    obtain ⟨x, -, hx⟩ := hσ
    exact ⟨x, hx⟩
  · refine ⟨⟨x.2, hx⟩, rfl, (T_char r c I hH ρ hρ hf _).2 ⟨x.1, ?_⟩⟩
    exact (trans_char r c I hH ρ hρ x hx).1 hT
  · obtain ⟨h', rfl, hT'⟩ := hT
    obtain ⟨a, ha⟩ := (T_char r c I hH ρ hρ hf h').1 hT'
    exact ⟨a, (trans_char r c I hH ρ hρ (a, h'.1) h'.2).2 ha⟩

end Spec

end GroupIso.W4DMisc
