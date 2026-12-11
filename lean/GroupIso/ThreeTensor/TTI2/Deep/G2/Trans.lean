import GroupIso.ThreeTensor.TTI2.Deep.G2.Rep
import GroupIso.Deg2.Cl2.MergeRep

/-!
# Step G2 for a bounded argument: validity and transporter of the presentation

Not a section of the paper (Step G2, `tensor:G2`: "Since `φ(δ_h) = φ(w)` if and only if
`δ_h = w`, this computes the same transporter in `H`"; here `φ` is the identity). For a valid
degree-3 instance `I` over `F_p` of the form of a call (`Z = V_0 ⊗ V_1 ⊗ V_2`, at least three
listed modules) and an argument `k < 3`:

* `presBase_valid`: the underlying instance `presBase I k` of the presentation is a valid degree-3
  instance over `F_p`;
* `tr_presBase`: it has the transporter of the call.

The vectors of `N`, `P`, the translations, the source and the target are the same lists, read in
`Z' = Z` through the cast of indices `castE`; the actions agree up to this cast (`meq_L`).
-/

namespace GroupIso.W10DeepG2

open Matrix
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.Deg2.Alg (CallSt instM tr pOf)

section Transfer

variable {I : QTMTInst} {k : ℕ} {K : Type*} [CommRing K] (dec : FElt → K)
  (hsh : I.shape = rootShape) (hs : 3 ≤ I.dims.length)

include hsh hs

omit hsh hs in
/-- The cast `Z → Z'`. -/
noncomputable abbrev eZ (K : Type*) [CommRing K] (k : ℕ) (hsh : I.shape = rootShape)
    (hs : 3 ≤ I.dims.length) : (Fin I.D → K) ≃ₗ[K] (Fin (presBase I k).D → K) :=
  castE (presBase_D hsh hs).symm

theorem Nsp_presBase : (presBase I k).Nsp dec = (I.Nsp dec).map (eZ K k hsh hs : _ →ₗ[K] _) :=
  spanVecs_cast dec _ I.N

theorem Psp_presBase : (presBase I k).Psp dec = (I.Psp dec).map (eZ K k hsh hs : _ →ₗ[K] _) :=
  spanVecs_cast dec _ I.P

theorem decVec_presBase (v : FVec) :
    decVec dec (presBase I k).D v = eZ K k hsh hs (decVec dec I.D v) :=
  decVec_cast dec _ v

theorem mem_map_eZ {S : Submodule K (Fin I.D → K)} {v : Fin I.D → K} :
    eZ K k hsh hs v ∈ S.map (eZ K k hsh hs : _ →ₗ[K] _) ↔ v ∈ S := by
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

theorem L_presBase (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (h : I.H)
    (v : Fin I.D → K) :
    (presBase I k).L (repJ ρ) h *ᵥ eZ K k hsh hs v = eZ K k hsh hs (I.L ρ h *ᵥ v) :=
  (meq_L hsh hs ρ h).mulVec v

theorem L_presBase_symm (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K) (h : I.H)
    (v : Fin (presBase I k).D → K) :
    I.L ρ h *ᵥ (eZ K k hsh hs).symm v = (eZ K k hsh hs).symm
      ((presBase I k).L (repJ ρ) h *ᵥ v) := by
  have e := L_presBase (k := k) hsh hs ρ h ((eZ K k hsh hs).symm v)
  rw [LinearEquiv.apply_symm_apply] at e
  rw [e, LinearEquiv.symm_apply_apply]

theorem cocycle_fwd {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K}
    {ch : I.H → Fin I.D → K} (hc : I.CocycleOK dec ρ ch) :
    (presBase I k).CocycleOK dec (repJ ρ) (fun h => eZ K k hsh hs (ch h)) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · rw [Nsp_presBase dec hsh hs]
    exact Submodule.mem_map_of_mem (h1 h)
  · show eZ K k hsh hs (ch (g * h)) - (eZ K k hsh hs (ch g) +
      (presBase I k).L (repJ ρ) g *ᵥ eZ K k hsh hs (ch h)) ∈ (presBase I k).Psp dec
    rw [Psp_presBase dec hsh hs, L_presBase hsh hs ρ g (ch h), ← map_add, ← map_sub]
    exact Submodule.mem_map_of_mem (h2 g h)
  · rw [Psp_presBase dec hsh hs]
    change eZ K k hsh hs (ch _) - decVec dec (presBase I k).D (I.c.getD j []) ∈ _
    rw [decVec_presBase dec hsh hs, ← map_sub]
    exact Submodule.mem_map_of_mem (h3 j hj σ hσ)

theorem cocycle_bwd {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K}
    {ch : (presBase I k).H → Fin (presBase I k).D → K}
    (hc : (presBase I k).CocycleOK dec (repJ ρ) ch) :
    I.CocycleOK dec ρ (fun h => (eZ K k hsh hs).symm (ch h)) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · have := h1 h
    rw [Nsp_presBase dec hsh hs, Submodule.mem_map_equiv] at this
    exact this
  · have := h2 g h
    rw [Psp_presBase dec hsh hs, Submodule.mem_map_equiv] at this
    show (eZ K k hsh hs).symm (ch (g * h)) - ((eZ K k hsh hs).symm (ch g) +
      I.L ρ g *ᵥ (eZ K k hsh hs).symm (ch h)) ∈ I.Psp dec
    rw [L_presBase_symm hsh hs ρ g (ch h)]
    rw [map_sub, map_add] at this
    exact this
  · have := h3 j hj σ hσ
    rw [Psp_presBase dec hsh hs, Submodule.mem_map_equiv] at this
    change (eZ K k hsh hs).symm (_ - decVec dec (presBase I k).D (I.c.getD j [])) ∈ _ at this
    rw [map_sub, decVec_presBase dec hsh hs, LinearEquiv.symm_apply_apply] at this
    exact this

theorem trans_fwd {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) K}
    {ch : I.H → Fin I.D → K} {σ : Equiv.Perm (Fin I.m)} :
    σ ∈ (presBase I k).Trans dec (repJ ρ) (fun h => eZ K k hsh hs (ch h)) ↔
      σ ∈ I.Trans dec ρ ch := by
  have key : ∀ h : I.H, (presBase I k).L (repJ ρ) h *ᵥ decVec dec (presBase I k).D I.x +
      eZ K k hsh hs (ch h) - decVec dec (presBase I k).D I.y =
      eZ K k hsh hs (I.L ρ h *ᵥ decVec dec I.D I.x + ch h - decVec dec I.D I.y) := by
    intro h
    rw [decVec_presBase dec hsh hs, decVec_presBase dec hsh hs,
      L_presBase hsh hs ρ h (decVec dec I.D I.x), map_sub, map_add]
  constructor
  · rintro ⟨h, rfl, hm⟩
    refine ⟨h, rfl, ?_⟩
    have hm' : (presBase I k).L (repJ ρ) h *ᵥ decVec dec (presBase I k).D I.x +
        eZ K k hsh hs (ch h) - decVec dec (presBase I k).D I.y ∈ (presBase I k).Psp dec := hm
    rw [key h, Psp_presBase dec hsh hs, mem_map_eZ] at hm'
    exact hm'
  · rintro ⟨h, rfl, hm⟩
    refine ⟨h, rfl, ?_⟩
    show (presBase I k).L (repJ ρ) h *ᵥ decVec dec (presBase I k).D I.x +
        eZ K k hsh hs (ch h) - decVec dec (presBase I k).D I.y ∈ (presBase I k).Psp dec
    rw [key h, Psp_presBase dec hsh hs, mem_map_eZ]
    exact hm

end Transfer

/-! ### Validity and transporter -/

section Valid

variable {I : QTMTInst} {k : ℕ}

theorem presShape_degree (s k : ℕ) : (presShape s k).degree = 3 := rfl

/-- **The presentation is a valid degree-3 instance over `F_p`.** -/
theorem presBase_valid (hI : I.ValidFp 3) (hsh : I.shape = rootShape) (hs : 3 ≤ I.dims.length)
    (hk : k < 3) : (presBase I k).ValidFp 3 := by
  obtain ⟨hp, hF, hV⟩ := hI
  have hdeg : I.field.deg = 1 := by rw [hF]; rfl
  have hD := presBase_D (k := k) hsh hs
  have hks : k < I.dims.length := by omega
  have hwf : ∀ r ∈ I.reps, r.length = I.dims.length := fun r hr => (hV.reps_wf r hr).1
  refine ⟨hp, hF, ?_⟩
  obtain ⟨ρ₀, hρ₀⟩ := hV.rep
  have hρJ := repOK_repJ (k := k) hks hV.reps_len hwf hρ₀
  have huniq : ∀ ρ', (presBase I k).RepOK (decFp (presBase I k).field.p) ρ' → ρ' = repJ ρ₀ :=
    fun ρ' h => GroupIso.Deg2.W3Cl.repOK_unique h hρJ
  set dec := decFp I.field.p
  refine
    { perms := hV.perms
      reps_len := by simp [hV.reps_len]
      reps_wf := ?_
      rep := ⟨repJ ρ₀, hρJ⟩
      factors := ?_
      degree := le_of_eq (presShape_degree _ _)
      vecs_wf := ?_
      P_le_N := ?_
      invariant := ?_
      cocycle := ?_
      x_mem := ?_
      y_mem := ?_
      budget := ?_ }
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
    refine ⟨by simp [repK, hwf r hr], fun i hi => ?_⟩
    rw [presBase_dims_length] at hi
    rw [repK_getD (hwf r hr) hi, presBase_d]
    exact (hV.reps_wf r hr).2 _ (tau_lt hks hi)
  · intro c hc f hf
    simp only [presShape, List.mem_singleton] at hc
    subst hc
    rw [presBase_dims_length]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact sub_lt hs (by norm_num)
  · intro v hv
    have : v ∈ I.P ++ I.N ++ I.c ++ [I.x, I.y] := hv
    have h := hV.vecs_wf v this
    change WellFormedVec _ _ (presBase I k).D v
    rw [hD]
    exact h
  · change (presBase I k).Psp dec ≤ (presBase I k).Nsp dec
    rw [Psp_presBase dec hsh hs, Nsp_presBase dec hsh hs]
    exact Submodule.map_mono hV.P_le_N
  · intro ρ' hρ' h
    rw [huniq ρ' hρ']
    change ((presBase I k).Nsp dec).map _ ≤ (presBase I k).Nsp dec ∧
      ((presBase I k).Psp dec).map _ ≤ (presBase I k).Psp dec
    have key : ∀ S : Submodule (ZMod I.field.p) (Fin I.D → ZMod I.field.p),
        S.map (Matrix.toLin' (I.L ρ₀ h)) ≤ S →
        (S.map (eZ (ZMod I.field.p) k hsh hs : _ →ₗ[ZMod I.field.p] _)).map
          (Matrix.toLin' ((presBase I k).L (repJ ρ₀) h)) ≤
          S.map (eZ (ZMod I.field.p) k hsh hs : _ →ₗ[ZMod I.field.p] _) := by
      intro S hS
      rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      rw [Matrix.toLin'_apply]
      change (presBase I k).L (repJ ρ₀) h *ᵥ eZ (ZMod I.field.p) k hsh hs v ∈ _
      rw [L_presBase (k := k) hsh hs ρ₀ h v]
      exact Submodule.mem_map_of_mem (hS ⟨v, hv, rfl⟩)
    rw [Nsp_presBase dec hsh hs, Psp_presBase dec hsh hs]
    exact ⟨key _ (hV.invariant ρ₀ hρ₀ h).1, key _ (hV.invariant ρ₀ hρ₀ h).2⟩
  · intro ρ' hρ'
    rw [huniq ρ' hρ']
    obtain ⟨ch, hch⟩ := hV.cocycle ρ₀ hρ₀
    exact ⟨_, cocycle_fwd dec hsh hs hch⟩
  · change decVec dec (presBase I k).D I.x ∈ (presBase I k).Nsp dec
    rw [Nsp_presBase dec hsh hs, decVec_presBase dec hsh hs]
    exact Submodule.mem_map_of_mem hV.x_mem
  · change decVec dec (presBase I k).D I.y ∈ (presBase I k).Nsp dec
    rw [Nsp_presBase dec hsh hs, decVec_presBase dec hsh hs]
    exact Submodule.mem_map_of_mem hV.y_mem
  · change I.field.p ^ (I.field.deg * (presBase I k).dims.sum) ≤ I.budget * I.budget
    have hb := hV.budget
    rw [hdeg, one_mul] at hb ⊢
    rw [presBase_dims_sum, pow_add]
    have hdk : I.d k ≤ I.dims.sum := by
      unfold QTMTInst.d
      rw [List.getD_eq_getElem _ _ hks]
      exact List.le_sum_of_mem (List.getElem_mem hks)
    have hp1 : 1 ≤ I.field.p := hp.one_lt.le
    exact Nat.mul_le_mul hb ((Nat.pow_le_pow_right hp1 hdk).trans hb)

/-- **The presentation has the transporter of the call** (`tensor:G2`, `tensor:degree-two-exit`). -/
theorem tr_presBase {f : CallSt} (bk : GroupIso.Deg2.Alg.Book) (hI : f.1.ValidFp 3)
    (hsh : f.1.shape = rootShape) (hs : 3 ≤ f.1.dims.length) (hk : k < 3) :
    tr (presBase f.1 k, bk) f.1.m = tr f f.1.m := by
  obtain ⟨hp, hF, hV⟩ := hI
  have hks : k < f.1.dims.length := by omega
  have hwf : ∀ r ∈ f.1.reps, r.length = f.1.dims.length := fun r hr => (hV.reps_wf r hr).1
  obtain ⟨ρ₀, hρ₀⟩ := hV.rep
  have hρJ := repOK_repJ (k := k) hks hV.reps_len hwf hρ₀
  set dec := decFp f.1.field.p
  ext σ
  simp only [tr, Set.mem_ofPred_eq]
  constructor
  · intro H ρ ch hρ hch
    have hJ := repOK_repJ (k := k) hks hV.reps_len hwf hρ
    exact (trans_fwd (k := k) dec hsh hs).1 (H _ _ hJ (cocycle_fwd dec hsh hs hch))
  · intro H ρ' ch' hρ' hch'
    have e := GroupIso.Deg2.W3Cl.repOK_unique hρ' hρJ
    subst e
    have hc := cocycle_bwd dec hsh hs hch'
    have := (trans_fwd (k := k) dec hsh hs).2 (H _ _ hρ₀ hc)
    exact this

end Valid

end GroupIso.W10DeepG2
