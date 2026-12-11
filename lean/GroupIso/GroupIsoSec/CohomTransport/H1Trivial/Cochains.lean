import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.PolyTime
import GroupIso.GroupIsoSec.CohomTransport.HomBasis
import GroupIso.Prelim.TensorMatrixValues

/-!
# Degree one with trivial coefficients: cochains

`group:h1-transport`. For an instance of `group:cohomology-problem` of degree one whose table
group acts trivially on `B = N_B / P_B` (`CohomTransInst.TrivialCoeff`):

* the listed cocycles, and all of `N` and `P`, are homomorphisms modulo `P_B` (`HomMod`,
  `Nsp_le_homMod`), and the zero subspace `Trivial` consists of `P_B`-valued cochains
  (`trivial_le_pbVal`);
* a homomorphism modulo `P_B` is determined modulo `P_B` by its values at `s_1, …, s_r`
  (`pbVal_of_homMod`, `homMod_expand`), since it factors through `V_Q`.

The cochains of degree `j = 1` are functions on `Fin j → Q`; the lemmas take `j = 1` as a
hypothesis.
-/

namespace GroupIso.GroupIsoSec.CohomAlg

open GroupIso.CayleyTable Matrix

/-! ### Cochains of degree one -/

section DegreeOne

variable {G V : Type*} [Group G] [AddCommGroup V]

theorem fun_eq_const {j : ℕ} (hj : j = 1) {α : Type*} (q : Fin j → α) :
    q = fun _ => q ⟨0, by omega⟩ := by
  subst hj
  funext t
  rw [Fin.fin_one_eq_zero t]
  rfl

theorem cobdry_deg_one (L : G → V →+ V) {j : ℕ} (hj : j = 1) (f : (Fin j → G) → V) (a b : G) :
    cobdry L f (fun t => if (t : ℕ) = 0 then a else b) =
      L a (f fun _ => b) - f (fun _ => a * b) + f (fun _ => a) := by
  subst hj
  simp only [cobdry, Fin.sum_univ_one, Fin.val_zero]
  have e1 : (fun i : Fin 1 => (fun t : Fin 2 => if (t : ℕ) = 0 then a else b) i.succ) =
      fun _ => b := by funext i; simp
  have e2 : Fin.contractNth (0 : Fin 1).castSucc (· * ·)
      (fun t : Fin 2 => if (t : ℕ) = 0 then a else b) = fun _ => a * b := by
    funext i
    rw [Fin.fin_one_eq_zero i]
    simp [Fin.contractNth]
  have e3 : (fun i : Fin 1 => (fun t : Fin 2 => if (t : ℕ) = 0 then a else b) i.castSucc) =
      fun _ => a := by funext i; rw [Fin.fin_one_eq_zero i]; simp
  rw [e1, e2, e3]
  norm_num
  abel

theorem cobdry_deg_zero (L : G → V →+ V) {i : ℕ} (hi : i = 0) (u : (Fin i → G) → V)
    (g : Fin (i + 1) → G) :
    cobdry L u g = L (g 0) (u fun t => absurd t.2 (by omega)) - u fun t => absurd t.2 (by omega) := by
  subst hi
  simp only [cobdry, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add, pow_one,
    neg_smul, one_smul]
  have e1 : (fun t : Fin 0 => g t.succ) = fun t => absurd t.2 (by omega) := funext fun t => t.elim0
  have e2 : (fun t : Fin 0 => g t.castSucc) = fun t => absurd t.2 (by omega) :=
    funext fun t => t.elim0
  rw [e1, e2, sub_eq_add_neg]

end DegreeOne

section Instance

variable (I : CohomTransInst) (hQ : IsGroupTable I.base.Q)

/-- The value of a cochain of degree one at `a`. -/
def at1 (f : I.Cochain hQ) (a : TableGroup I.base.Q) : I.Vec := f fun _ => a

/-- `P_B`-valued cochains. -/
def pbVal : Submodule (ZMod I.base.p) (I.Cochain hQ) where
  carrier := {f | ∀ q, f q ∈ I.PBsp}
  add_mem' hf hg q := add_mem (hf q) (hg q)
  zero_mem' _ := zero_mem _
  smul_mem' c _ hf q := Submodule.smul_mem _ c (hf q)

/-- Homomorphisms modulo `P_B` with values in `N_B`: the 1-cocycles with trivial
coefficients. -/
def homMod : Submodule (ZMod I.base.p) (I.Cochain hQ) where
  carrier := {f | (∀ a, at1 I hQ f a ∈ I.NBsp) ∧
    letI := hQ.group; ∀ a b, at1 I hQ f (a * b) - at1 I hQ f a - at1 I hQ f b ∈ I.PBsp}
  add_mem' {f g} hf hg := ⟨fun a => add_mem (hf.1 a) (hg.1 a), fun a b => by
    have := add_mem (hf.2 a b) (hg.2 a b)
    simp only [at1, Pi.add_apply] at this ⊢
    convert this using 1
    abel⟩
  zero_mem' := ⟨fun _ => zero_mem _, fun _ _ => by simp only [at1, Pi.zero_apply, sub_zero]; exact zero_mem _⟩
  smul_mem' c f hf := ⟨fun a => Submodule.smul_mem _ c (hf.1 a), fun a b => by
    have := Submodule.smul_mem _ c (hf.2 a b)
    simp only [at1, Pi.smul_apply, smul_sub] at this ⊢
    exact this⟩

variable {I hQ}
variable {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}

theorem pbVal_le_homMod (hPN : I.PBsp ≤ I.NBsp) : pbVal I hQ ≤ homMod I hQ := by
  intro f hf
  refine ⟨fun a => hPN (hf _), fun a b => ?_⟩
  exact sub_mem (sub_mem (hf _) (hf _)) (hf _)

theorem pbVal_le_trivial : pbVal I hQ ≤ I.Trivial hQ ρ := fun _ hf =>
  Submodule.subset_span (Or.inr hf)

theorem pbVal_le_Psp : pbVal I hQ ≤ I.Psp hQ ρ := pbVal_le_trivial.trans le_sup_right

/-- With trivial coefficients, the zero subspace consists of `P_B`-valued cochains: the
coboundaries `δu`, `u ∈ N_B`, are `q u - u ∈ P_B`. -/
theorem trivial_le_pbVal (hj : I.j = 1)
    (htriv : ∀ q, ∀ v ∈ I.NBsp, (I.LQ hQ ρ q).mulVec v - v ∈ I.PBsp) :
    I.Trivial hQ ρ ≤ pbVal I hQ := by
  let _ := hQ.group
  rw [CohomTransInst.Trivial, Submodule.span_le]
  rintro f (⟨i, e, u, hu, hf⟩ | hf)
  · intro q
    rw [hf q]
    have hi : i = 0 := by omega
    simp only [CohomTransInst.δ]
    rw [cobdry_deg_zero _ hi]
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply]
    exact htriv _ _ (hu _)
  · exact hf

/-- With trivial coefficients, a 1-cocycle modulo `P_B` with values in `N_B` is a homomorphism
modulo `P_B`. -/
theorem homMod_of_isCocycle (hj : I.j = 1)
    (htriv : ∀ q, ∀ v ∈ I.NBsp, (I.LQ hQ ρ q).mulVec v - v ∈ I.PBsp) {f : I.Cochain hQ}
    (hf : I.IsCocycle hQ ρ f) : f ∈ homMod I hQ := by
  let _ := hQ.group
  refine ⟨fun a => hf.1 _, fun a b => ?_⟩
  have h1 := hf.2 (fun t => if (t : ℕ) = 0 then a else b)
  simp only [CohomTransInst.δ] at h1
  rw [cobdry_deg_one _ hj] at h1
  simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply] at h1
  have h2 := htriv a _ (hf.1 fun _ => b)
  have := sub_mem h2 h1
  simp only [at1]
  convert this using 1
  abel

theorem Nsp_le_homMod (hI : I.Valid) (hj : I.j = 1)
    (htriv : ∀ q, ∀ v ∈ I.NBsp, (I.LQ hQ ρ q).mulVec v - v ∈ I.PBsp) {α β}
    (hA : I.ActionsOK hQ ρ α β) : I.Nsp hQ ρ ≤ homMod I hQ := by
  refine sup_le ?_ ((trivial_le_pbVal hj htriv).trans (pbVal_le_homMod hI.coeff.1))
  rw [Submodule.span_le]
  rintro _ ⟨g, hg, rfl⟩
  exact homMod_of_isCocycle hj htriv
    ((hI.subquotient ρ α β hA).1 g (by simp [hg]))

theorem Psp_le_homMod (hI : I.Valid) (hj : I.j = 1)
    (htriv : ∀ q, ∀ v ∈ I.NBsp, (I.LQ hQ ρ q).mulVec v - v ∈ I.PBsp) {α β}
    (hA : I.ActionsOK hQ ρ α β) : I.Psp hQ ρ ≤ homMod I hQ :=
  (hI.subquotient ρ α β hA).2.1.trans (Nsp_le_homMod hI hj htriv hA)

variable [Fact I.base.p.Prime]

theorem isAddHom_mkB {f : I.Cochain hQ} (hf : f ∈ homMod I hQ) :
    IsAddHom hQ fun a => I.PBsp.mkQ (at1 I hQ f a) := by
  intro a b
  simp only [Submodule.mkQ_apply]
  rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
  have := hf.2 a b
  convert this using 1
  abel

/-- A homomorphism modulo `P_B` that is `P_B`-valued at `s_1, …, s_r` is `P_B`-valued. -/
theorem pbVal_of_homMod (hj : I.j = 1) {f : I.Cochain hQ} (hf : f ∈ homMod I hQ)
    (h0 : ∀ l : Fin (rk I.base.p I.base.Q), at1 I hQ f (sElt hQ l) ∈ I.PBsp) :
    f ∈ pbVal I hQ := by
  have h := isAddHom_eq_zero (p := I.base.p) hQ (isAddHom_mkB hf) fun l => by
    simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact h0 l
  intro q
  rw [fun_eq_const hj q]
  have := congrFun h (q ⟨0, by omega⟩)
  simp only [Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero] at this
  exact this

/-- A homomorphism modulo `P_B` factors through `V_Q`: `f(q) ≡ Σ_l h_l(q) f(s_l)`. -/
theorem homMod_expand {f : I.Cochain hQ} (hf : f ∈ homMod I hQ) (q : TableGroup I.base.Q) :
    at1 I hQ f q - ∑ l, coordFun I.base.p I.base.Q q l • at1 I hQ f (sElt hQ l) ∈ I.PBsp := by
  have h := isAddHom_expand (p := I.base.p) hQ (isAddHom_mkB hf) q
  rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
  simp only [Submodule.mkQ_apply] at h
  rw [h, ← Submodule.mkQ_apply, map_sum]
  simp only [map_smul, Submodule.mkQ_apply]

end Instance

end GroupIso.GroupIsoSec.CohomAlg
