import GroupIso.ThreeTensor.TTI2.Deep.G2.AltDec

/-!
# Step G2 for an alternating component: the representation of the presentation

`tensor:degree-two-exit`. For a representation `ρ` of the
call, the presentation `J = altBase I k o` carries `ρ` on the modules of the call and
`h ↦ perm(π_h) ⊗ μ_h` on the catalogue module `R` (`repA`), where `π, μ` are the homomorphisms of
`app:matrix-alternating-realization` on the image `P` of `H` on `V_k`, composed with
`ψ : H → P` (`psiK`):

* `repOK_repA`: `repA` has the listed generator matrices (`decMat_rMatJ`), so it is the
  representation of `J`;
* `cJ_L`, `cI_L`: the actions on `Z'` and on `Z` in the coordinates of triples of indices;
* `exists_E_perm`: `E (perm(π_h) ⊗ μ_h) = ρ_k(h) E + X_h Σ` (the deleted presentation
  intertwines on `ker Σ`);
* `subqOK_alt`: the subquotient conditions of `TTI2/Deep/G2/AltAbs.lean` hold.
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.W4Deep (Tri eG eG_apply eG_val)
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.MatrixGroup (AltRealOut DeletedPresentation GLin Vec tensLin HomOnMats decPerm
  decMatP matLin permTens flattenT)
open GroupIso.W10DeepG2 (castHom getD_map_lt toGL genMats)
open GroupIso.W5Deep (matK)

/-! ### The representation -/

section Rep

variable {I : QTMTInst} {k : ℕ} {o : AltRealOut} {F : Type*} [CommRing F]

/-- **The representation of the presentation**: `ρ` on the modules of the call and `ρR` on the
catalogue module. -/
noncomputable def repA (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) F)
    (ρR : I.H →* Matrix (Fin (o.1 * o.2.1)) (Fin (o.1 * o.2.1)) F) (i : ℕ) :
    (altBase I k o).H →* Matrix (Fin ((altBase I k o).d i)) (Fin ((altBase I k o).d i)) F :=
  if h : i = I.dims.length then castHom (by rw [h, altBase_d_s]) ρR
  else castHom (altBase_d_ne h).symm (ρ i)

theorem rv_castHom {G : Type*} [Group G] {n n' : ℕ} (e : n = n')
    (φ : G →* Matrix (Fin n) (Fin n) F) (g : G) (a c : ℕ) :
    rv (castHom e φ g) a c = rv (φ g) a c := by
  subst e
  rfl

theorem rv_repA_ne (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) F)
    (ρR : I.H →* Matrix (Fin (o.1 * o.2.1)) (Fin (o.1 * o.2.1)) F) {i : ℕ}
    (hi : i ≠ I.dims.length) (h : I.H) (a c : ℕ) :
    rv (repA (k := k) ρ ρR i h) a c = rv (ρ i h) a c := by
  simp only [repA, hi, ↓reduceDIte]
  exact rv_castHom _ _ _ _ _

theorem rv_repA_s (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) F)
    (ρR : I.H →* Matrix (Fin (o.1 * o.2.1)) (Fin (o.1 * o.2.1)) F) (h : I.H) (a c : ℕ) :
    rv (repA (k := k) ρ ρR I.dims.length h) a c = rv (ρR h) a c := by
  simp only [repA, ↓reduceDIte]
  exact rv_castHom _ _ _ _ _

theorem altBase_reps_getD {j : ℕ} (hj : j < I.reps.length) :
    (altBase I k o).reps.getD j [] = I.reps.getD j [] ++ [rMatJ I.field.p o j] := by
  simp only [altBase]
  rw [getD_map_range _ hj]

/-- **`repA` has the listed generator matrices** when `ρ` has, and `ρR` takes the listed
matrices of the catalogue module on the generators. -/
theorem repOK_repA {dec : FElt → F} {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) F}
    (hρ : I.RepOK dec ρ) (hlen : I.reps.length = I.gens.length)
    (hwf : ∀ r ∈ I.reps, r.length = I.dims.length)
    {ρR : I.H →* Matrix (Fin (o.1 * o.2.1)) (Fin (o.1 * o.2.1)) F}
    (hR : ∀ (j : ℕ) (hj : j < I.gens.length) (σ : Equiv.Perm (Fin I.m))
      (hσ : PermRep I.m I.gens[j] σ),
      ρR ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
        decMat dec (o.1 * o.2.1) (o.1 * o.2.1) (rMatJ I.field.p o j)) :
    (altBase I k o).RepOK dec (repA ρ ρR) := by
  intro i hi j hj σ hσ
  have hjr : j < I.reps.length := hlen ▸ hj
  have hjr' : j < (altBase I k o).reps.length := by simp [altBase, hjr]
  rw [getD_map_lt _ _ _ [] hjr', altBase_reps_getD hjr]
  have hl : (I.reps.getD j []).length = I.dims.length :=
    hwf _ (by rw [List.getD_eq_getElem _ _ hjr]; exact List.getElem_mem hjr)
  have hdl : (altBase I k o).dims.length = I.dims.length + 1 := by simp [altBase]
  rw [hdl] at hi
  by_cases his : i = I.dims.length
  · subst his
    rw [List.getD_append_right _ _ _ _ (by omega), hl, Nat.sub_self]
    simp only [List.getD_cons_zero]
    ext a b
    simp only [repA, ↓reduceDIte]
    exact congrFun (congrFun (hR j hj σ hσ) _) _
  · have hi' : i < I.dims.length := by omega
    rw [List.getD_append _ _ _ _ (by omega)]
    have e := hρ i hi' j hj σ hσ
    rw [getD_map_lt _ _ _ [] hjr] at e
    ext a b
    simp only [repA, his, ↓reduceDIte]
    exact congrFun (congrFun e _) _

end Rep

/-! ### The actions in coordinates -/

section Act

variable {I : QTMTInst} (hsh : I.shape = rootShape) {k : ℕ} {o : AltRealOut} {F : Type*}
  [CommRing F]

/-- **The action on `Z'`** in the coordinates of triples of indices. -/
theorem cJ_L (ρJ : (i : ℕ) → (altBase I k o).H →*
      Matrix (Fin ((altBase I k o).d i)) (Fin ((altBase I k o).d i)) F) (h : I.H)
    (u : Fin (altBase I k o).D → F) :
    cJ F I k o ((altBase I k o).L ρJ h *ᵥ u) =
      tmapN (actN (d := nJ I k o) fun i => ρJ (GroupIso.W10DeepG2.sub I.dims.length k i) h)
        (nJ I k o) (nJ I k o) (cJ F I k o u) := by
  have := mulVec_root_eq I.field.p (nJ I k o)
    (fun i => ρJ (GroupIso.W10DeepG2.sub I.dims.length k i) h) u
  exact this

/-- **The action on `Z`** in the coordinates of triples of indices. -/
theorem cI_L (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) F) (h : I.H)
    (v : Fin I.D → F) :
    cI F hsh (I.L ρ h *ᵥ v) = tmapN (actN (d := I.d) fun i => ρ i h) I.d I.d (cI F hsh v) := by
  have hm := GroupIso.W10DeepG2.shapeMat_meq_of_eq I.field.p I.d (fun i => ρ i h) hsh
  have e := hm.mulVec v
  have := mulVec_root_eq I.field.p I.d (fun i => ρ i h)
    (GroupIso.W10DeepG2.castE hm.dim v)
  funext c
  have e2 := congrFun this c
  rw [e] at e2
  exact e2

end Act

/-! ### Equivariance -/

section Equiv

variable {I : QTMTInst} (hsh : I.shape = rootShape) {k : ℕ} {o : AltRealOut}
  [Fact I.field.p.Prime] (hs : 3 ≤ I.dims.length) (hk : k < 3)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
  {ρR : I.H →* Matrix (Fin (o.1 * o.2.1)) (Fin (o.1 * o.2.1)) (ZMod I.field.p)}

include hs hk

/-- The action on `Z'` acts as `ρR` at the position `k` and as `ρ` elsewhere. -/
theorem tmapN_actA (h : I.H) :
    tmapN (actN (d := nJ I k o) fun i => repA (k := k) ρ ρR
      (GroupIso.W10DeepG2.sub I.dims.length k i) h) (nJ I k o) (nJ I k o) =
    tmapN (upd k (actN (d := I.d) fun i => ρ i h) (rv (ρR h))) (nJ I k o) (nJ I k o) := by
  refine tmapN_congr fun i hi a _ c _ => ?_
  have e1 : ∀ j, j = I.dims.length → rv (repA (k := k) ρ ρR j h) a c = rv (ρR h) a c := by
    rintro j rfl; exact rv_repA_s ρ ρR h a c
  have e2 : ∀ j, j = i → i ≠ I.dims.length →
      rv (repA (k := k) ρ ρR j h) a c = rv (ρ i h) a c := by
    rintro j rfl hj; exact rv_repA_ne ρ ρR hj h a c
  by_cases hik : i = k
  · subst hik
    simp only [actN, upd, ↓reduceIte]
    exact e1 _ (by simp [GroupIso.W10DeepG2.sub])
  · simp only [actN, upd, hik, ↓reduceIte]
    exact e2 _ (by simp [GroupIso.W10DeepG2.sub, hik]) (by omega)

omit hs in
theorem tmapN_actI (h : I.H) {n' : ℕ → ℕ} :
    tmapN (actN (d := I.d) fun i => ρ i h) I.d n' =
      tmapN (upd k (actN (d := I.d) fun i => ρ i h) (rv (ρ k h))) I.d n' := by
  refine tmapN_congr fun i hi a _ c _ => ?_
  by_cases hik : i = k
  · subst hik; simp [actN, upd]
  · simp only [upd, hik, ↓reduceIte]

/-- **`q` is equivariant on `Ũ = ker(Σ ⊗ 1 ⊗ 1)`** when `E ρR(h) = ρ_k(h) E + X_h Σ`. -/
theorem qL_alt (h : I.H) {Xh : Matrix (Fin (I.d k)) (Fin o.2.1) (ZMod I.field.p)}
    (hX : Em I.field.p (I.d k) o * ρR h = ρ k h * Em I.field.p (I.d k) o + Xh * sumMat)
    (u : Fin (altBase I k o).D → ZMod I.field.p) (hu : Sgl k o u = 0) :
    ql hsh k o ((altBase I k o).L (repA ρ ρR) h *ᵥ u) = I.L ρ h *ᵥ ql hsh k o u := by
  apply (cI (ZMod I.field.p) hsh).injective
  rw [cI_L]
  simp only [ql, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [cJ_L, tmapN_actA hs hk,
    tmapN_pos_upd hk (fun i hi hik => (nJ_ne hs hi hik).ge) _ _ _ rfl (nJ_k hs hk) (nJ_k hs hk),
    tmapN_actI hk h,
    tmapN_upd_pos hk (fun i hi hik => (nJ_ne hs hi hik).le) _ _ _ rfl rfl (nJ_k hs hk), hX,
    tmapN_upd_rv_add hk,
    ← tmapN_upd_pos hk (fun i hi hik => (nW_le hs hi hik).ge) _ _ _ rfl nW_k (nJ_k hs hk)]
  have hu' : tmapN (posN k (rv (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1))
      (ZMod I.field.p)))) (nW I k o) (nJ I k o) (cJ (ZMod I.field.p) I k o u) = 0 := hu
  rw [hu', map_zero, add_zero]

/-- **`Ũ = ker(Σ ⊗ 1 ⊗ 1)` is invariant** when `Σ ρR(h) = M_h Σ`. -/
theorem SgL_alt (h : I.H) {Mh : Matrix (Fin o.2.1) (Fin o.2.1) (ZMod I.field.p)}
    (hM : (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod I.field.p)) * ρR h =
      Mh * sumMat)
    (u : Fin (altBase I k o).D → ZMod I.field.p) (hu : Sgl k o u = 0) :
    Sgl k o ((altBase I k o).L (repA ρ ρR) h *ᵥ u) = 0 := by
  simp only [Sgl, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [cJ_L, tmapN_actA hs hk,
    tmapN_pos_upd hk (fun i hi hik => (nW_le hs hi hik).le) _ _ _ nW_k (nJ_k hs hk)
      (nJ_k hs hk), hM,
    ← tmapN_upd_pos hk (fun i hi hik => (nW_le hs hi hik).ge) _ _ _ nW_k nW_k (nJ_k hs hk)]
  have hu' : tmapN (posN k (rv (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1))
      (ZMod I.field.p)))) (nW I k o) (nJ I k o) (cJ (ZMod I.field.p) I k o u) = 0 := hu
  rw [hu', map_zero]

end Equiv

/-! ### The intertwining of the deleted presentation -/

section Inter

variable {p : ℕ} [Fact p.Prime] {dk : ℕ} {o : AltRealOut}

/-- **`E (perm(π_g) ⊗ μ_g) = M E + X Σ`** for an element `g` of `P` with matrix `M`: the
deleted presentation intertwines on `ker Σ = P_aug ⊗ F_p^m`, so the difference factors through
`Σ`. -/
theorem exists_E_perm {P : Subgroup (GLin (ZMod p) (Vec p dk))}
    {π : P →* Equiv.Perm (Fin o.1)} {μ : P →* Matrix (Fin o.2.1) (Fin o.2.1) (ZMod p)}
    (hD : DeletedPresentation ⊥ ⊤ P o.1 o.2.1 (tensLin p dk o.1 o.2.1 o.2.2.2.1) π μ)
    (g : P) (M : Matrix (Fin dk) (Fin dk) (ZMod p))
    (hg : ((g : GLin (ZMod p) (Vec p dk)) : Vec p dk →ₗ[ZMod p] Vec p dk) = Matrix.toLin' M) :
    ∃ X : Matrix (Fin dk) (Fin o.2.1) (ZMod p),
      Em p dk o * permMat (π g) (μ g) = M * Em p dk o + X * sumMat := by
  obtain ⟨X, hX⟩ := exists_mul_eq_of_ker (Em p dk o * permMat (π g) (μ g) - M * Em p dk o)
    (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod p)) (fun v hv => by
      have he := hD.equiv g (unflat v) ((inAug_unflat_iff v).2 hv)
      rw [Submodule.mem_bot, sub_eq_zero, hg] at he
      simp only [tensLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply,
        flattenT_unflat] at he
      rw [← permMat_mulVec] at he
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sub_eq_zero]
      exact he.symm)
  exact ⟨X, by rw [← hX]; abel⟩

end Inter

/-! ### The subquotient conditions -/

section Subq

variable {I : QTMTInst} (hsh : I.shape = rootShape) {k : ℕ} {o : AltRealOut}
  [Fact I.field.p.Prime] (hs : 3 ≤ I.dims.length) (hk : k < 3)

include hs hk

/-- **The subquotient conditions hold** for the presentation of an alternating argument, given
`E S = 1`, `Σ S = 0` and the intertwining identities of `ρR`. -/
theorem subqOK_alt (hP : I.P = [])
    (hES : Em I.field.p (I.d k) o * Sm I.field.p (I.d k) o = 1)
    (hSS : (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod I.field.p)) *
      Sm I.field.p (I.d k) o = 0)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    {ρR : I.H →* Matrix (Fin (o.1 * o.2.1)) (Fin (o.1 * o.2.1)) (ZMod I.field.p)}
    (hE : ∀ h, ∃ Xh : Matrix (Fin (I.d k)) (Fin o.2.1) (ZMod I.field.p),
      Em I.field.p (I.d k) o * ρR h = ρ k h * Em I.field.p (I.d k) o + Xh * sumMat)
    (hM : ∀ h, ∃ Mh : Matrix (Fin o.2.1) (Fin o.2.1) (ZMod I.field.p),
      (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod I.field.p)) * ρR h = Mh * sumMat) :
    SubqOK (decFp I.field.p) ρ (repA ρ ρR) (Sl hsh k o) (ql hsh k o) (Sgl k o) := by
  obtain ⟨G, X, hdec⟩ := exists_decomp (Em I.field.p (I.d k) o) (Sm I.field.p (I.d k) o)
    (sumMat : Matrix (Fin o.2.1) (Fin (o.1 * o.2.1)) (ZMod I.field.p)) (Km I.field.p (I.d k) o)
    hES hSS Km_inj Km_span
  refine
    { qS := ql_Sl hsh hs hk hES
      SgS := Sgl_Sl hsh hs hk hSS
      P_eq := Psp_alt hsh hs hk hdec
      N_eq := Nsp_alt hsh hs hk
      PI := ?_
      SgL := fun h u hu => ?_
      qL := fun h u hu => ?_
      dec_lift := decVec_liftZ hsh hs hk
      dec_nil := by simp [decFp] }
  · unfold QTMTInst.Psp spanVecs
    rw [hP]
    simp
  · obtain ⟨Mh, hMh⟩ := hM h
    exact SgL_alt hs hk h hMh u hu
  · obtain ⟨Xh, hXh⟩ := hE h
    exact qL_alt hsh hs hk h hXh u hu

end Subq

end GroupIso.W11DeepG2
