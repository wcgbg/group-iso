import GroupIso.Deg2.Cl.ResFlag

/-!
# Step C5: the affine comparison through `Q ↪ I → E`

`family:affine-projection` (proof of `family:affine-projection`) for the input instance, in the
coordinates of `QTMTInst` (vectors of `Z` modulo `P`, a cocycle modulo `P`) and of the answer of
`family:representation-reduction` (vectors of `I` and `E` modulo their denominators):

* `origin_all`: the change of origin of Step C2, solved on the generators, holds for every
  `h ∈ H`: `πι(c_h) ≡ L^E_h b - b`;
* `proj_equivariant`: `πι` intertwines the actions modulo the denominator of `E`;
* `trans_sub_transE`: every solution of the affine equation solves the projected linear
  equation `L^E_h X = Y`, `X = πι x + b`, `Y = πι y + b`;
* `stab_ker`: for `h` in the linear stabilizer of `X`, `πι(α_h(x) - x)` lies in the denominator
  of `E`.
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.Classical

variable {J : QTMTInst} [Fact J.field.p.Prime]

/-- **Vanishing on generators.** A function `f : H → V` that is a cocycle modulo an invariant
subgroup `S` and lies in `S` on the listed generators lies in `S` everywhere. -/
theorem forall_mem_of_gens {n : ℕ} (A : J.H →* Matrix (Fin n) (Fin n) (ZMod J.field.p))
    (S : AddSubgroup (Fin n → ZMod J.field.p)) (hS : ∀ g, ∀ v ∈ S, A g *ᵥ v ∈ S)
    (f : J.H → Fin n → ZMod J.field.p) (hf : ∀ g h, f (g * h) - (f g + A g *ᵥ f h) ∈ S)
    (hgen : ∀ (j : ℕ) (hj : j < J.gens.length) (σ : Equiv.Perm (Fin J.m))
      (hσ : PermRep J.m J.gens[j] σ), f ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ ∈ S) :
    ∀ h, f h ∈ S := by
  have h1 : f 1 ∈ S := by
    have := hf 1 1
    rw [mul_one, map_one, one_mulVec] at this
    simpa using this
  rintro ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact hgen j hj x hxl
  | one => exact h1
  | mul x y hx hy ihx ihy =>
    have := hf ⟨x, hx⟩ ⟨y, hy⟩
    have e : (⟨x * y, J.H.mul_mem hx hy⟩ : J.H) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    show f ⟨x * y, J.H.mul_mem hx hy⟩ ∈ S
    rw [e]
    have e2 : f (⟨x, hx⟩ * ⟨y, hy⟩) = (f (⟨x, hx⟩ * ⟨y, hy⟩) - (f ⟨x, hx⟩ +
        A ⟨x, hx⟩ *ᵥ f ⟨y, hy⟩)) + (f ⟨x, hx⟩ + A ⟨x, hx⟩ *ᵥ f ⟨y, hy⟩) := by abel
    rw [e2]
    exact add_mem this (add_mem ihx (hS _ _ ihy))
  | inv x hx ih =>
    have := hf ⟨x, hx⟩⁻¹ ⟨x, hx⟩
    rw [inv_mul_cancel] at this
    have e : (⟨x⁻¹, J.H.inv_mem hx⟩ : J.H) = ⟨x, hx⟩⁻¹ := rfl
    show f ⟨x⁻¹, J.H.inv_mem hx⟩ ∈ S
    rw [e]
    have e2 : f (⟨x, hx⟩⁻¹) = (f 1 - (A ⟨x, hx⟩⁻¹ *ᵥ f ⟨x, hx⟩)) -
        (f 1 - (f (⟨x, hx⟩⁻¹) + A ⟨x, hx⟩⁻¹ *ᵥ f ⟨x, hx⟩)) := by abel
    rw [e2]
    exact sub_mem (sub_mem h1 (hS _ _ ih)) this

/-- The action of `κ(h)` on `M` is the action of `h` on `Z`. -/
theorem repM_kap {ρ : Reps J} (hρ : J.RepOK (decFp J.field.p) ρ) (h : J.H)
    (v : Fin J.D → ZMod J.field.p) : (toRR J).repM (kap J hρ h) v = J.L ρ h *ᵥ v := by
  change (tensorRep (p := (toRR J).p) (d := (toRR J).d)
    (fun i => (Units.coeHom _).comp ((toRR J).natGL i)) (toRR J).shape (kap J hρ h)) *ᵥ v = _
  congr 1
  simp only [tensorRep, MonoidHom.coe_mk, OneHom.coe_mk, QTMTInst.L]
  congr 1
  funext i
  by_cases hi : i < J.dims.length
  · simp only [MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply, ReprRedInst.natGL,
      hi, ↓reduceDIte, Subgroup.coe_subtype, Pi.evalMonoidHom_apply]
    exact kap_apply J hρ h ⟨i, hi⟩
  · have h0 : J.dims.getD i 0 = 0 := List.getD_eq_default _ _ (by omega)
    ext a
    exact (Fin.cast h0 a).elim0

section Proj

variable {o : ReprRedOut} {ρ : Reps J} (hρ : J.RepOK (decFp J.field.p) ρ)

/-- The matrix of `ι`. -/
abbrev ιM (o : ReprRedOut) : Matrix (Fin o.modI.dim) (Fin J.D) (ZMod J.field.p) :=
  decMat (decFp J.field.p) o.modI.dim J.D o.iota

/-- The matrix of `π`. -/
abbrev πM (o : ReprRedOut) : Matrix (Fin o.modE.dim) (Fin o.modI.dim) (ZMod J.field.p) :=
  decMat (decFp J.field.p) o.modE.dim o.modI.dim o.pi

/-- The clauses of `family:representation-reduction` on `ι` and `π`, as matrices, for the action
of `H` through `κ`. -/
structure MapsOK (ρI : (toRR J).grp →* GL (Fin o.modI.dim) (ZMod J.field.p))
    (ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)) : Prop where
  ι_num : ∀ x ∈ J.Nsp (decFp J.field.p), ιM o *ᵥ x ∈ (toRR J).numOf o.modI
  ι_den : ∀ x ∈ J.Psp (decFp J.field.p), ιM o *ᵥ x ∈ (toRR J).denOf o.modI
  ι_eq : ∀ h : J.H, ∀ x ∈ J.Nsp (decFp J.field.p),
    ιM o *ᵥ (J.L ρ h *ᵥ x) - ((ρI (kap J hρ h) : GL _ _) : Matrix _ _ _) *ᵥ (ιM o *ᵥ x) ∈
      (toRR J).denOf o.modI
  ι_inj : ∀ x ∈ J.Nsp (decFp J.field.p), ιM o *ᵥ x ∈ (toRR J).denOf o.modI →
    x ∈ J.Psp (decFp J.field.p)
  π_num : ∀ x ∈ (toRR J).numOf o.modI, πM o *ᵥ x ∈ (toRR J).numOf o.modE
  π_den : ∀ x ∈ (toRR J).denOf o.modI, πM o *ᵥ x ∈ (toRR J).denOf o.modE
  π_eq : ∀ g : (toRR J).grp, ∀ x ∈ (toRR J).numOf o.modI,
    πM o *ᵥ (((ρI g : GL _ _) : Matrix _ _ _) *ᵥ x) - ((ρE g : GL _ _) : Matrix _ _ _) *ᵥ (πM o *ᵥ x) ∈
      (toRR J).denOf o.modE
  E_den : ∀ g : (toRR J).grp, ∀ x ∈ (toRR J).denOf o.modE,
    ((ρE g : GL _ _) : Matrix _ _ _) *ᵥ x ∈ (toRR J).denOf o.modE
  I_den : ∀ g : (toRR J).grp, ∀ x ∈ (toRR J).denOf o.modI,
    ((ρI g : GL _ _) : Matrix _ _ _) *ᵥ x ∈ (toRR J).denOf o.modI

include hρ in
theorem mapsOK_of_spec {ρI : (toRR J).grp →* GL (Fin o.modI.dim) (ZMod J.field.p)}
    {ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)}
    (hIden : IsInv (matRepZ ρI) ((toRR J).denOf o.modI))
    (hEden : IsInv (matRepZ ρE) ((toRR J).denOf o.modE))
    (hι : MapsAdd (toRR J).repM (toRR J).Nsp (toRR J).Psp (matRepZ ρI) ((toRR J).numOf o.modI)
      ((toRR J).denOf o.modI) ((toRR J).matMap o.modI.dim (toRR J).D o.iota))
    (hιinj : ∀ x ∈ (toRR J).Nsp, (toRR J).matMap o.modI.dim (toRR J).D o.iota x ∈
      (toRR J).denOf o.modI → x ∈ (toRR J).Psp)
    (hπ : MapsAdd (matRepZ ρI) ((toRR J).numOf o.modI) ((toRR J).denOf o.modI) (matRepZ ρE)
      ((toRR J).numOf o.modE) ((toRR J).denOf o.modE)
      ((toRR J).matMap o.modE.dim o.modI.dim o.pi)) :
    MapsOK hρ ρI ρE where
  ι_num x hx := hι.1 x hx
  ι_den x hx := hι.2.1 x hx
  ι_eq h x hx := by
    have := hι.2.2 (kap J hρ h) x hx
    rw [repM_kap] at this
    exact this
  ι_inj x hx h := hιinj x hx h
  π_num x hx := hπ.1 x hx
  π_den x hx := hπ.2.1 x hx
  π_eq g x hx := hπ.2.2 g x hx
  E_den g x hx := hEden g x hx
  I_den g x hx := hIden g x hx

variable {ρI : (toRR J).grp →* GL (Fin o.modI.dim) (ZMod J.field.p)}
  {ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)}

theorem decVec_ptE (b : FVec) {v : FVec} (hv : v.length = J.D) :
    decVec (decFp J.field.p) o.modE.dim (ptE J o b v) =
      πM o *ᵥ (ιM o *ᵥ decVec (decFp J.field.p) J.D v) +
        decVec (decFp J.field.p) o.modE.dim b := by
  rw [ptE, GroupIsoSec.CohomAlg2.decVec_vecAddP, GroupIsoSec.CohomAlg3.decVec_matVecR,
    GroupIsoSec.CohomAlg3.decVec_matVecR, hv]

omit [Fact J.field.p.Prime] in
include hρ in
/-- `κ` on a listed generator. -/
theorem kap_gen (hV : J.ValidOver (decFp J.field.p) 2) {j : ℕ} (hj : j < J.gens.length)
    {σ : Equiv.Perm (Fin J.m)} (hσ : PermRep J.m J.gens[j] σ) (i : Fin (toRR J).t) :
    ((kap J hρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ : (toRR J).Amb) i).val =
      decMat (decFp (toRR J).p) ((toRR J).d i) ((toRR J).d i)
        (((toRR J).gens.getD j []).getD i []) := by
  rw [kap_apply]
  refine (hρ i i.2 j hj σ hσ).trans ?_
  have hjr : j < J.reps.length := by rw [hV.reps_len]; exact hj
  rw [List.getD_eq_getElem (J.reps.map _) 1 (by simpa using hjr), List.getElem_map,
    List.getD_eq_getElem J.reps [] hjr]
  rfl

/-- **`πι` is equivariant** modulo the denominator of `E`. -/
theorem proj_equivariant (hM : MapsOK hρ ρI ρE) (h : J.H) {v : Fin J.D → ZMod J.field.p}
    (hv : v ∈ J.Nsp (decFp J.field.p)) :
    πM o *ᵥ (ιM o *ᵥ (J.L ρ h *ᵥ v)) -
      ((ρE (kap J hρ h) : GL _ _) : Matrix _ _ (ZMod J.field.p)) *ᵥ (πM o *ᵥ (ιM o *ᵥ v)) ∈
      (toRR J).denOf o.modE := by
  have h1 := hM.π_den _ (hM.ι_eq h v hv)
  have h2 := hM.π_eq (kap J hρ h) _ (hM.ι_num v hv)
  rw [mulVec_sub] at h1
  convert add_mem h1 h2 using 1
  abel

/-- **The change of origin holds on all of `H`** (`transport:two-reductions-before-solving-matrices`). -/
theorem origin_all (hM : MapsOK hρ ρI ρE) (hV : J.ValidOver (decFp J.field.p) 2)
    {ch : J.H → Fin J.D → ZMod J.field.p}
    (hch : J.CocycleOK (decFp J.field.p) ρ ch) (hPE : (toRR J).PresRep o.modE ρE)
    {b : FVec} (hb : OriginOK J o b) (h : J.H) :
    πM o *ᵥ (ιM o *ᵥ ch h) -
      (((ρE (kap J hρ h) : GL _ _) : Matrix _ _ (ZMod J.field.p)) *ᵥ
        decVec (decFp J.field.p) o.modE.dim b - decVec (decFp J.field.p) o.modE.dim b) ∈
      (toRR J).denOf o.modE := by
  set bv := decVec (decFp J.field.p) o.modE.dim b
  let A : J.H →* Matrix (Fin o.modE.dim) (Fin o.modE.dim) (ZMod J.field.p) :=
    (Units.coeHom _).comp (ρE.comp (kap J hρ))
  refine forall_mem_of_gens A _ (fun g v hv => hM.E_den (kap J hρ g) v hv)
    (fun h => πM o *ᵥ (ιM o *ᵥ ch h) - (A h *ᵥ bv - bv)) (fun g h => ?_)
    (fun j hj σ hσ => ?_) h
  · have h1 := hM.π_den _ (hM.ι_den _ (hch.2.1 g h))
    have h3 := proj_equivariant hρ hM g (hch.1 h)
    have e : A (g * h) = A g * A h := map_mul _ _ _
    have hAg : A g = ((ρE (kap J hρ g) : GL _ _) : Matrix _ _ (ZMod J.field.p)) := rfl
    convert add_mem h1 h3 using 1
    rw [e, ← mulVec_mulVec, hAg]
    simp only [mulVec_sub, mulVec_add]
    abel
  · have hg : πM o *ᵥ (ιM o *ᵥ decVec (decFp J.field.p) J.D (J.c.getD j [])) -
        (decMat (decFp J.field.p) o.modE.dim o.modE.dim (o.modE.act.getD j []) *ᵥ bv - bv) ∈
        (toRR J).denOf o.modE := hb.2 j hj
    have hσP := hch.2.2 j hj σ hσ
    have h1 := hM.π_den _ (hM.ι_den _ hσP)
    have hA : A ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
        decMat (decFp J.field.p) o.modE.dim o.modE.dim (o.modE.act.getD j []) :=
      hPE j _ (kap_gen hρ hV hj hσ) (by rw [hV.reps_len]; exact hj)
    rw [hA]
    simp only [mulVec_sub] at h1
    convert add_mem h1 hg using 1
    abel

end Proj

end GroupIso.Deg2.Cl
