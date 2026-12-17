import GroupIso.GroupIsoSec.CohomTransport.SylowRestrict.Sem
import GroupIso.GroupIsoSec.CohomTransport.SylowRestrict.Inject
import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.Cochains

/-!
# The instance restricted to a Sylow subgroup: the transfer of answers

`group:restriction-sylow-subgroup`. Restriction `H^j(Q, B) → H^j(S, B)` is injective when
`p ∤ [Q : S]` (`group:restriction-average`), so it identifies `W = N/P` with `res(N)/res(P)`,
equivariantly; the transporter of the restricted instance is that of the original one.

* `trivial_of_res`: a cocycle modulo `P_B` of `J` whose restriction is trivial for `J'` is trivial
  for `J` (from `res_inj_one`, `res_inj_two`).
* `mem_Psp_res_iff`: for `w ∈ N`, `res(w) ∈ P' ↔ w ∈ P`.
* `trans_res`: the transporters of `J` and of `J'` agree.
-/

namespace GroupIso.GroupIsoSec.CohomAlg5

open GroupIso.CayleyTable GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.GroupIsoSec.CohomAlg3 Matrix

/-! ### Coboundaries in degrees one and two -/

section Tuples

variable {X : Type*} {j : ℕ}

/-- The pair `(a, b)`, as a tuple of length `j` (meant for `j = 2`). -/
def pr2 (a b : X) : Fin j → X := fun t => if (t : ℕ) = 0 then a else b

/-- The triple `(a, b, c)`, as a tuple of length `j` (meant for `j = 3`). -/
def tri3 (a b c : X) : Fin j → X :=
  fun t => if (t : ℕ) = 0 then a else if (t : ℕ) = 1 then b else c

theorem pr2_eta (hj : j = 2) (q : Fin j → X) :
    q = pr2 (q ⟨0, by omega⟩) (q ⟨1, by omega⟩) := by
  subst hj
  funext t
  fin_cases t <;> rfl

theorem map_pr2 {Y : Type*} (φ : X → Y) (a b : X) :
    (fun t => φ ((pr2 a b : Fin j → X) t)) = (pr2 (φ a) (φ b) : Fin j → Y) := by
  funext t
  simp only [pr2]
  split_ifs <;> rfl

end Tuples

section Cobdry

variable {G V : Type*} [Group G] [AddCommGroup V]

/-- The coboundary of a `2`-cochain: `(δf)(a, b, c) = a f(b, c) - f(ab, c) + f(a, bc) - f(a, b)`. -/
theorem cobdry_tri3 (L : G → V →+ V) {j : ℕ} (hj : j = 2) (f : (Fin j → G) → V) (a b c : G) :
    cobdry L f (tri3 a b c) =
      L a (f (pr2 b c)) - f (pr2 (a * b) c) + f (pr2 a (b * c)) - f (pr2 a b) := by
  subst hj
  have e1 : (fun i : Fin 2 => (tri3 a b c : Fin 3 → G) i.succ) = pr2 b c := by
    funext i; fin_cases i <;> rfl
  have e2 : Fin.contractNth (0 : Fin 2).castSucc (· * ·) (tri3 a b c : Fin 3 → G) =
      pr2 (a * b) c := by
    funext i; fin_cases i <;> rfl
  have e3 : Fin.contractNth (1 : Fin 2).castSucc (· * ·) (tri3 a b c : Fin 3 → G) =
      pr2 a (b * c) := by
    funext i; fin_cases i <;> rfl
  have e4 : (fun i : Fin 2 => (tri3 a b c : Fin 3 → G) i.castSucc) = pr2 a b := by
    funext i; fin_cases i <;> rfl
  simp only [cobdry, Fin.sum_univ_two]
  rw [e1, e2, e3, e4]
  have e0 : (tri3 a b c : Fin 3 → G) 0 = a := rfl
  rw [e0]
  norm_num
  abel

/-- The coboundary of a `1`-cochain at the pair `(a, b)`. -/
theorem cobdry_pr2 (L : G → V →+ V) {i j : ℕ} (hi : i = 1) (u : (Fin i → G) → V)
    (e : i + 1 = j) (a b : G) :
    cobdry L u (fun t => (pr2 a b : Fin j → G) (Fin.cast e t)) =
      L a (u fun _ => b) - u (fun _ => a * b) + u (fun _ => a) := by
  have h : (fun t => (pr2 a b : Fin j → G) (Fin.cast e t)) =
      fun t : Fin (i + 1) => if (t : ℕ) = 0 then a else b := by
    funext t
    simp [pr2]
  rw [h, cobdry_deg_one L hi]

end Cobdry

/-! ### Injectivity for the restricted instance -/

section Inj

variable {J : CohomTransInst} {S : List ℕ} {rho : List (List FMat)}
  {hQ : IsGroupTable J.base.Q} {P : letI := hQ.group; Subgroup (TableGroup J.base.Q)}
  {hPS : letI := hQ.group; ∀ q : TableGroup J.base.Q, q ∈ P ↔ q.1 ∈ S}
  {hT' : IsGroupTable (sylowResI J S rho).base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup J.base.Q →*
    Matrix (Fin (J.d k)) (Fin (J.d k)) (ZMod J.base.p))}
  {α : (k : ℕ) → J.base.Γ →* Matrix (Fin (J.d k)) (Fin (J.d k)) (ZMod J.base.p)}
  {β : J.base.Γ →* TableAut hQ} (hJ : J.Valid) (hA : J.ActionsOK hQ ρ α β)
  (hidx : letI := hQ.group; P.index.Coprime J.base.p)
include hJ hA hidx

omit hA hidx in
theorem pd_res : PD (sylowResI J S rho) := ⟨hJ.base.prime, hJ.degree_mem⟩

omit hA hidx in
/-- The trivial cochains of `J'`, in the form `δu + z`. -/
theorem exists_of_trivial_res {F : (sylowResI J S rho).Cochain hT'}
    (hF : F ∈ (sylowResI J S rho).Trivial hT' (rhoS hQ hPS hT' ρ)) :
    ∃ u : (Fin ((sylowResI J S rho).j - 1) → TableGroup (sylowResI J S rho).base.Q) →
        (sylowResI J S rho).Vec,
      (∀ q, u q ∈ (sylowResI J S rho).NBsp) ∧ ∀ q, F q - (sylowResI J S rho).δ hT'
        (rhoS hQ hPS hT' ρ) u (fun t => q (Fin.cast (j_sub_add (pd_res hJ)) t)) ∈
          (sylowResI J S rho).PBsp := by
  rw [trivial_eq (pd_res hJ) hT' (rhoS hQ hPS hT' ρ), Submodule.mem_sup] at hF
  obtain ⟨y, ⟨u, hu, rfl⟩, z, hz, he⟩ := hF
  refine ⟨u, mem_valSub.1 hu, fun q => ?_⟩
  rw [← he, Pi.add_apply, deltaC_apply, add_sub_cancel_left]
  exact mem_valSub.1 hz q

/-- **Injectivity of restriction** for the instance: a cocycle modulo `P_B` of `J` whose
restriction is trivial for `J'` is trivial for `J`. -/
theorem trivial_of_res {F : J.Cochain hQ} (hF : J.IsCocycle hQ ρ F)
    (hres : resL hQ hPS hT' F ∈ (sylowResI J S rho).Trivial hT' (rhoS hQ hPS hT' ρ)) :
    F ∈ J.Trivial hQ ρ := by
  let _ := hT'.group
  let _ := hQ.group
  have : Fact J.base.p.Prime := ⟨hJ.base.prime⟩
  set L := repZ hJ.pd hQ ρ
  have hL : ∀ q v, L q v = J.LQ hQ ρ q *ᵥ v := fun q v => Matrix.toLin'_apply _ _
  have hN : ∀ g, ∀ v ∈ J.NBsp, L g v ∈ J.NBsp := fun g v hv => by
    rw [hL]; exact Filt.LQ_NBsp hJ hA g hv
  have hP : ∀ g, ∀ v ∈ J.PBsp, L g v ∈ J.PBsp := fun g v hv => by
    have := ((hJ.coeff.2 ρ α β hA).1 g).2 ⟨v, hv, rfl⟩
    rwa [Matrix.toLin'_apply, ← hL] at this
  obtain ⟨u, hu, huF⟩ := exists_of_trivial_res hJ hres
  rw [trivial_eq hJ.pd hQ ρ, Submodule.mem_sup]
  rcases hJ.degree_mem with hj | hj
  · -- degree one
    have hi : J.j - 1 = 0 := by omega
    have hi' : (sylowResI J S rho).j - 1 = 0 := hi
    set F₁ : TableGroup J.base.Q → J.Vec := fun g => F fun _ => g
    have hFc : ∀ g h, L g (F₁ h) - F₁ (g * h) + F₁ g ∈ J.PBsp := fun g h => by
      have h1 := hF.2 fun t => if (t : ℕ) = 0 then g else h
      simp only [CohomTransInst.δ] at h1
      rw [cobdry_deg_one _ hj] at h1
      simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply] at h1
      rw [hL]
      exact h1
    obtain ⟨b, hb, hbF⟩ := res_inj_one L hN hP P hidx (F := F₁) (fun g => hF.1 _) hFc
      ⟨u fun t => absurd t.2 (by omega), hu _, fun s hs => by
        obtain ⟨x, rfl⟩ := exists_ιS hQ hPS hT' hs
        have h1 := huF fun _ => x
        simp only [CohomTransInst.δ] at h1
        rw [cobdry_deg_zero _ hi'] at h1
        simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply] at h1
        exact h1⟩
    refine ⟨deltaC hJ.pd hQ ρ fun _ => b, ⟨fun _ => b, mem_valSub.2 fun _ => hb, rfl⟩,
      F - deltaC hJ.pd hQ ρ fun _ => b, mem_valSub.2 fun q => ?_, add_sub_cancel _ _⟩
    rw [Pi.sub_apply, deltaC_apply]
    simp only [CohomTransInst.δ]
    rw [cobdry_deg_zero _ hi]
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply]
    have e : q (Fin.cast (j_sub_add hJ.pd) 0) = q ⟨0, by omega⟩ := congrArg q (Fin.ext rfl)
    have hFq : F q = F₁ (q ⟨0, by omega⟩) := by conv_lhs => rw [fun_eq_const hj q]
    rw [e, hFq, ← hL]
    exact hbF _
  · -- degree two
    have hi : J.j - 1 = 1 := by omega
    have hi' : (sylowResI J S rho).j - 1 = 1 := hi
    set F₂ : TableGroup J.base.Q → TableGroup J.base.Q → J.Vec := fun g h => F (pr2 g h)
    have hFc : ∀ g h k, L g (F₂ h k) - F₂ (g * h) k + F₂ g (h * k) - F₂ g h ∈ J.PBsp :=
      fun g h k => by
        have h1 := hF.2 (tri3 g h k)
        simp only [CohomTransInst.δ] at h1
        rw [cobdry_tri3 _ hj] at h1
        simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply] at h1
        rw [hL]
        exact h1
    set ιinv := (eqvT (T := J.base.Q) (fun _ _ => rfl) hPS hT').symm
    have hιinv : ∀ s : P, ιS hQ hPS hT' (ιinv s) = s := fun s =>
      incl_symm (T := J.base.Q) (fun _ _ => rfl) hPS hT' s
    obtain ⟨w, hw, hwF⟩ := res_inj_two L hN hP P hidx (F := F₂) (fun g h => hF.1 _) hFc
      ⟨fun s => u fun _ => ιinv s, fun s => hu _, fun s t => by
        have h1 := huF (pr2 (ιinv s) (ιinv t))
        simp only [CohomTransInst.δ] at h1
        rw [cobdry_pr2 _ hi', ← map_mul] at h1
        have e : (fun t' => ιS hQ hPS hT' ((pr2 (ιinv s) (ιinv t) : Fin J.j → _) t')) =
            pr2 (s : TableGroup J.base.Q) (t : TableGroup J.base.Q) := by
          rw [map_pr2, hιinv, hιinv]
        simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply] at h1
        have e2 : resL hQ hPS hT' F (pr2 (ιinv s) (ιinv t)) = F₂ s t := congrArg F e
        have e3 : (sylowResI J S rho).LQ hT' (rhoS hQ hPS hT' ρ) (ιinv s) = J.LQ hQ ρ s := by
          rw [LQ_res, hιinv]
        rw [e2, e3] at h1
        exact h1⟩
    refine ⟨deltaC hJ.pd hQ ρ fun q => w (q ⟨0, by omega⟩),
      ⟨fun q => w (q ⟨0, by omega⟩), mem_valSub.2 fun _ => hw _, rfl⟩,
      F - deltaC hJ.pd hQ ρ fun q => w (q ⟨0, by omega⟩), mem_valSub.2 fun q => ?_,
      add_sub_cancel _ _⟩
    rw [Pi.sub_apply, deltaC_apply]
    simp only [CohomTransInst.δ]
    rw [pr2_eta hj q, cobdry_pr2 _ hi]
    have := hwF (q ⟨0, by omega⟩) (q ⟨1, by omega⟩)
    rw [hL] at this
    exact this

omit hidx in
/-- The cochains of the numerator have values in `N_B`. -/
theorem Nsp_val {f : J.Cochain hQ} (hf : f ∈ J.Nsp hQ ρ) (q : Fin J.j → TableGroup J.base.Q) :
    f q ∈ J.NBsp := by
  let _ := hQ.group
  have hle : J.Nsp hQ ρ ≤ valSub (T := J.base.Q) (i := J.j) J.NBsp := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨g, hg, rfl⟩
      exact mem_valSub.2 ((hJ.subquotient ρ α β hA).1 g (by simp [hg])).1
    · rw [trivial_eq hJ.pd hQ ρ]
      refine sup_le ?_ fun v hv => mem_valSub.2 fun q => hJ.coeff.1 (mem_valSub.1 hv q)
      rintro _ ⟨u, hu, rfl⟩
      have hu' : ∀ q, u q ∈ J.NBsp := mem_valSub.1 hu
      refine mem_valSub.2 fun q => ?_
      rw [deltaC_apply]
      simp only [CohomTransInst.δ, cobdry, LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply]
      refine add_mem (add_mem (Filt.LQ_NBsp hJ hA _ (hu' _)) (Submodule.sum_mem _ fun t _ => ?_)) ?_
      · exact Submodule.smul_of_tower_mem _ _ (hu' _)
      · exact Submodule.smul_of_tower_mem _ _ (hu' _)
  exact mem_valSub.1 (hle hf) q

/-- **Restriction identifies the denominators**: for `w ∈ N`, `res(w) ∈ P' ↔ w ∈ P`
(`group:restriction-sylow-subgroup`). -/
theorem mem_Psp_res_iff {w : J.Cochain hQ} (hw : w ∈ J.Nsp hQ ρ) :
    resL hQ hPS hT' w ∈ (sylowResI J S rho).Psp hT' (rhoS hQ hPS hT' ρ) ↔ w ∈ J.Psp hQ ρ := by
  have hj := hJ.degree_mem
  refine ⟨fun h => ?_, fun h => Psp_res hQ hPS hT' ρ hj h⟩
  rw [CohomTransInst.Psp, span_res hQ hPS hT' hj, Submodule.mem_sup] at h
  obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, he⟩ := h
  have haP : a ∈ J.Psp hQ ρ := Submodule.mem_sup_left ha
  have hwa : w - a ∈ J.Nsp hQ ρ := sub_mem hw ((hJ.subquotient ρ α β hA).2.1 haP)
  have hcoc : J.IsCocycle hQ ρ (w - a) :=
    ⟨Nsp_val hJ hA hwa, Nsp_le_cocyc hJ hA hwa⟩
  have hres : resL hQ hPS hT' (w - a) ∈ (sylowResI J S rho).Trivial hT' (rhoS hQ hPS hT' ρ) := by
    rw [map_sub, ← he, add_sub_cancel_left]
    exact hz
  have ht := trivial_of_res hJ hA hidx hcoc hres
  have := add_mem haP (Submodule.mem_sup_right ht : w - a ∈ J.Psp hQ ρ)
  rwa [add_sub_cancel] at this

variable {hβ : ∀ g, StabList J hQ S (β g)} {ch : J.base.Γ → J.Cochain hQ}

omit hA hidx in
/-- The expression of the transporter, restricted. -/
theorem trans_expr_res (g : J.base.Γ) :
    (sylowResI J S rho).act hT' α (betaS hQ hPS hT' hβ) g
        ((sylowResI J S rho).decCochain hT' (sylowResI J S rho).x) +
      resL hQ hPS hT' (ch g) - (sylowResI J S rho).decCochain hT' (sylowResI J S rho).y =
    resL hQ hPS hT' (J.act hQ α β g (J.decCochain hQ J.x) + ch g - J.decCochain hQ J.y) := by
  rw [decCochain_resC hQ hPS hT' hJ.degree_mem, decCochain_resC hQ hPS hT' hJ.degree_mem,
    act_res, map_sub, map_add]

/-- **The transporters agree** (`group:restriction-sylow-subgroup`). -/
theorem trans_res (hch : J.CocycleOK hQ ρ α β ch) :
    (sylowResI J S rho).Trans hT' (rhoS hQ hPS hT' ρ) α (betaS hQ hPS hT' hβ)
        (fun g => resL hQ hPS hT' (ch g)) = J.Trans hQ ρ α β ch := by
  have hsub := hJ.subquotient ρ α β hA
  have hw : ∀ g : J.base.Γ,
      J.act hQ α β g (J.decCochain hQ J.x) + ch g - J.decCochain hQ J.y ∈ J.Nsp hQ ρ := fun g =>
    sub_mem (add_mem (hsub.2.2.1 g _ hsub.2.2.2.2.2.1) (hch.1 g)) hsub.2.2.2.2.2.2
  ext σ
  constructor
  · rintro ⟨g, hg, hmem⟩
    refine ⟨g, hg, (mem_Psp_res_iff (hPS := hPS) (hT' := hT') hJ hA hidx (hw g)).1 ?_⟩
    rw [← trans_expr_res (hPS := hPS) (hT' := hT') hJ (hβ := hβ) (ch := ch) g]
    exact hmem
  · rintro ⟨g, hg, hmem⟩
    refine ⟨g, hg, ?_⟩
    have := (mem_Psp_res_iff (hPS := hPS) (hT' := hT') hJ hA hidx (hw g)).2 hmem
    rw [← trans_expr_res (hPS := hPS) (hT' := hT') hJ (hβ := hβ) (ch := ch) g] at this
    exact this

end Inj

end GroupIso.GroupIsoSec.CohomAlg5
