import GroupIso.Deg2.Cl.OriginSpec
import GroupIso.Deg2.Cl2.Kap

/-!
# Step C2: the linear system of the change of origin is solvable

The proof of `Cl.origin_solvable` (`transport:two-reductions-before-solving-matrices`, `family:embedding-projection-construction`). The cocycle
`h ↦ πι(c_h)` of `H` modulo the denominator of `E` factors through `κ : H → D`, because it
vanishes modulo `P` on the kernel of `κ` (`Good`); its factorization `c'` is a cocycle of `D`
(`pushCoc_cocycle`), so `H^1(D, E) = 0` (`ReprRedInst.Spec`) gives `b ∈ E` with
`c'(d) ≡ L^E_d b - b` (`exists_origin`). Writing `b = Σ_k β_k A_k` and the differences on the
generators as combinations of the `B_l` gives a solution of the system of `originAlg`.
-/

namespace GroupIso.Deg2.Cl2

open GroupIso.Classical Matrix GroupIso.Deg2.Cl GroupIso.GroupIsoSec.CohomAlg2
  GroupIso.GroupIsoSec.CohomAlg3

variable {J : QTMTInst} [Fact J.field.p.Prime] {o : ReprRedOut} {ρ : Reps J}
  (hρ : J.RepOK (decFp J.field.p) ρ)
  {ρI : (toRR J).grp →* GL (Fin o.modI.dim) (ZMod J.field.p)}
  {ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)}

/-- The cocycle `h ↦ πι(c_h)` pushed to `D` along a section of `κ`. -/
noncomputable def pushCoc (hV : J.ValidOver (decFp J.field.p) 2) (ch : J.H → Fin J.D → ZMod J.field.p)
    (d : (toRR J).grp) : Fin o.modE.dim → ZMod J.field.p :=
  πM o *ᵥ (ιM o *ᵥ ch (Function.surjInv (kap_surj hρ hV) d))

include hρ in
/-- The cocycle is constant modulo `P` on the fibres of `κ`. -/
theorem ch_fibre (hG : Good J) {ch : J.H → Fin J.D → ZMod J.field.p}
    (hch : J.CocycleOK (decFp J.field.p) ρ ch) {h h' : J.H} (e : kap J hρ h = kap J hρ h') :
    ch h - ch h' ∈ J.Psp (decFp J.field.p) := by
  have hV := hG.valid.2.2
  set k := h'⁻¹ * h
  have hk : ch k ∈ J.Psp (decFp J.field.p) := by
    refine hG.ker ρ hρ ch hch k fun i hi => ?_
    have := congrArg (fun d : (toRR J).grp => ((d : (toRR J).Amb) ⟨i, hi⟩).val)
      (show kap J hρ k = 1 by rw [map_mul, map_inv, e, inv_mul_cancel])
    simp only [kap_apply] at this
    exact this
  have hhk : h = h' * k := by simp [k]
  have h1 := hch.2.1 h' k
  rw [← hhk] at h1
  have h2 : J.L ρ h' *ᵥ ch k ∈ J.Psp (decFp J.field.p) := by
    have := (hV.invariant ρ hρ h').2 ⟨ch k, hk, rfl⟩
    simpa [Matrix.toLin'_apply] using this
  have e2 : ch h - ch h' = (ch h - (ch h' + J.L ρ h' *ᵥ ch k)) + J.L ρ h' *ᵥ ch k := by abel
  rw [e2]
  exact add_mem h1 h2

include hρ in
/-- The pushed cocycle at `κ(h)` is `πι(c_h)` modulo the denominator of `E`. -/
theorem pushCoc_kap (hG : Good J) (hM : MapsOK hρ ρI ρE) {ch : J.H → Fin J.D → ZMod J.field.p}
    (hch : J.CocycleOK (decFp J.field.p) ρ ch) (h : J.H) :
    pushCoc (o := o) hρ hG.valid.2.2 ch (kap J hρ h) - πM o *ᵥ (ιM o *ᵥ ch h) ∈
      (toRR J).denOf o.modE := by
  have hf := ch_fibre hρ hG hch (Function.surjInv_eq (kap_surj hρ hG.valid.2.2) (kap J hρ h))
  have := hM.π_den _ (hM.ι_den _ hf)
  simpa [pushCoc, Matrix.mulVec_sub] using this

include hρ in
/-- **The pushed cocycle is a cocycle of `D`** modulo the denominator of `E`, with values in the
numerator. -/
theorem pushCoc_cocycle (hG : Good J) (hM : MapsOK hρ ρI ρE)
    {ch : J.H → Fin J.D → ZMod J.field.p} (hch : J.CocycleOK (decFp J.field.p) ρ ch) :
    (∀ d, pushCoc (o := o) hρ hG.valid.2.2 ch d ∈ (toRR J).numOf o.modE) ∧
      ∀ d d', pushCoc (o := o) hρ hG.valid.2.2 ch (d * d') -
        (pushCoc (o := o) hρ hG.valid.2.2 ch d +
          ((ρE d : GL (Fin o.modE.dim) (ZMod J.field.p)) :
            Matrix (Fin o.modE.dim) (Fin o.modE.dim) (ZMod J.field.p)) *ᵥ
          pushCoc (o := o) hρ hG.valid.2.2 ch d') ∈ (toRR J).denOf o.modE := by
  have hV := hG.valid.2.2
  have hs := Function.surjInv_eq (kap_surj hρ hV)
  refine ⟨fun d => hM.π_num _ (hM.ι_num _ (hch.1 _)), fun d d' => ?_⟩
  set h := Function.surjInv (kap_surj hρ hV) d
  set h' := Function.surjInv (kap_surj hρ hV) d'
  have hd : kap J hρ h = d := hs d
  have hd' : kap J hρ h' = d' := hs d'
  -- `c'(d d') ≡ πι c_{h h'}`
  have e1 := pushCoc_kap hρ hG hM hch (h * h')
  rw [map_mul, hd, hd'] at e1
  -- `πι c_{h h'} ≡ πι c_h + πι (L_h c_{h'})`
  have e2 := hM.π_den _ (hM.ι_den _ (hch.2.1 h h'))
  -- `πι (L_h c_{h'}) ≡ L^E_{κ h} πι c_{h'}`
  have e3 := proj_equivariant hρ hM h (hch.1 h')
  rw [hd] at e3
  simp only [Matrix.mulVec_sub, Matrix.mulVec_add] at e2
  have e4 : pushCoc (o := o) hρ hV ch d = πM o *ᵥ (ιM o *ᵥ ch h) := rfl
  have e5 : pushCoc (o := o) hρ hV ch d' = πM o *ᵥ (ιM o *ᵥ ch h') := rfl
  rw [e4, e5]
  convert add_mem (add_mem e1 e2) e3 using 1
  abel

/-! ### The solution of the linear system -/

theorem colMat_mulVec_sum (N : ℕ) (S : List FVec) (v : Fin S.length → ZMod J.field.p) :
    colMat N S *ᵥ v = ∑ k, v k • decVec (decFp J.field.p) N (S.getD k []) := by
  funext r
  simp only [mulVec, dotProduct, colMat, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable (J o) in
/-- The `γ`-coordinates `γ_{j, l}` as a vector indexed by the columns `colsB`, `c = l + |B| j`. -/
def gB (γ : Fin J.gens.length → Fin o.modE.B.length → ZMod J.field.p) :
    Fin (colsB J o).length → ZMod J.field.p := fun c =>
  γ (finProdFinEquiv.symm (Fin.cast (length_colsB J o) c)).1
    (finProdFinEquiv.symm (Fin.cast (length_colsB J o) c)).2

/-- The `γ`-part of a combination of the columns, block by block. -/
theorem blk_colsB_eq (γ : Fin J.gens.length → Fin o.modE.B.length → ZMod J.field.p)
    (j : Fin J.gens.length) :
    GroupIso.Classical.Alg.blk (c := o.modE.dim) j
        (colMat (J.gens.length * o.modE.dim) (colsB J o) *ᵥ gB J o γ) =
      colMat o.modE.dim o.modE.B *ᵥ γ j := by
  rw [blk_colMat, colMat_mulVec_sum]
  set e : Fin J.gens.length × Fin o.modE.B.length ≃ Fin (colsB J o).length :=
    finProdFinEquiv.trans (finCongr (length_colsB J o).symm) with he
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hterm : ∀ (a : Fin J.gens.length) (l : Fin o.modE.B.length),
      gB J o γ (e (a, l)) • GroupIso.Classical.Alg.blk (c := o.modE.dim) j
        (decVec (decFp J.field.p) (J.gens.length * o.modE.dim) ((colsB J o).getD (e (a, l)) [])) =
      if j = a then γ a l • decVec (decFp J.field.p) o.modE.dim (o.modE.B.getD l []) else 0 := by
    intro a l
    have hval : ((e (a, l) : Fin (colsB J o).length) : ℕ) = l + o.modE.B.length * a := by
      simp [he, finProdFinEquiv]
    have hlt : ((e (a, l) : Fin (colsB J o).length) : ℕ) < J.gens.length * o.modE.B.length :=
      lt_of_lt_of_eq (e (a, l)).2 (length_colsB J o)
    have hpos : 0 < o.modE.B.length := Nat.lt_of_le_of_lt (Nat.zero_le _) l.2
    have hdiv : (l + o.modE.B.length * a : ℕ) / o.modE.B.length = a := by
      rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt l.2, zero_add]
    have hmod : (l + o.modE.B.length * a : ℕ) % o.modE.B.length = l := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2]
    have hg : gB J o γ (e (a, l)) = γ a l := by
      simp [gB, he]
    have hc : ∀ c : ℕ, c < J.gens.length * o.modE.B.length → (colsB J o).getD c [] =
        colB J.field.p o.modE.dim J.gens.length o.modE.B.length o.modE.B c :=
      fun c hc => getD_map_range _ _ hc
    rw [hg, hc _ hlt, blk_colB, hval, hdiv, hmod]
    by_cases hja : j = a
    · subst hja; simp
    · have hja' : (j : ℕ) ≠ a := fun h => hja (Fin.ext h)
      simp [hja, hja']
  simp only [hterm]
  rw [Finset.sum_eq_single j (fun a _ ha => Finset.sum_eq_zero fun l _ => by simp [Ne.symm ha])
    (by simp)]
  simp only [↓reduceIte]

/-- **The linear system of the change of origin is solvable** (`transport:two-reductions-before-solving-matrices`, `family:embedding-projection-construction`). -/
theorem origin_solvable' (hG : Good J)
    (ho : haveI : Fact (toRR J).p.Prime := ⟨hG.rr.prime⟩; (toRR J).Spec o) :
    ∃ x : Fin ((colsA J o).length + (colsB J o).length) → ZMod J.field.p,
      decMat (decFp J.field.p) (J.gens.length * o.modE.dim)
          ((colsA J o).length + (colsB J o).length)
          (repMat (J.gens.length * o.modE.dim) ((colsA J o).length + (colsB J o).length)
            (colsA J o ++ colsB J o)) *ᵥ x =
        decVec (decFp J.field.p) (J.gens.length * o.modE.dim)
          (rhsO J.field.p o.modE.dim o.modI.dim J.x.length J.gens.length o.pi o.iota J.c) := by
  have hV := hG.valid.2.2
  have hxl : J.x.length = J.D := (hV.vecs_wf J.x (by simp)).1
  obtain ⟨ρ, hρ⟩ := hV.rep
  obtain ⟨ch, hch⟩ := hV.cocycle ρ hρ
  obtain ⟨ρI, ρE, -, hPE, -, hId, -, hEd, -, -, hι, hιinj, hπ, hH1, -⟩ := ho
  have hM : MapsOK hρ ρI ρE := mapsOK_of_spec hρ hId hEd hι hιinj hπ
  obtain ⟨hcN, hcC⟩ := pushCoc_cocycle hρ hG hM hch
  obtain ⟨b, hbN, hb⟩ := hH1 (pushCoc hρ hV ch) hcN hcC
  -- the generator equations modulo the denominator of `E`
  set A : Fin J.gens.length → Matrix (Fin o.modE.dim) (Fin o.modE.dim) (ZMod J.field.p) :=
    fun j => decMat (decFp J.field.p) o.modE.dim o.modE.dim (o.modE.act.getD j [])
  set δ : Fin J.gens.length → Fin o.modE.dim → ZMod J.field.p := fun j =>
    πM o *ᵥ (ιM o *ᵥ decVec (decFp J.field.p) J.D (J.c.getD j [])) - (A j *ᵥ b - b) with hδ
  have hδB : ∀ j, δ j ∈ spanVecs (decFp J.field.p) o.modE.dim o.modE.B := by
    intro j
    obtain ⟨σ, hσ⟩ := hV.perms _ (List.getElem_mem j.2)
    set h : J.H := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem j.2) hσ⟩
    have a1 := pushCoc_kap hρ hG hM hch (o := o) h
    have a2 := hb (kap J hρ h)
    have a3 := hM.π_den _ (hM.ι_den _ (hch.2.2 j j.2 σ hσ))
    have a4 : ((ρE (kap J hρ h) : GL _ _) : Matrix _ _ (ZMod J.field.p)) = A j :=
      hPE j _ (kap_gen' hρ hV j.2 hσ) (by rw [hV.reps_len]; exact j.2)
    change pushCoc hρ hV ch (kap J hρ h) -
      (((ρE (kap J hρ h) : GL _ _) : Matrix _ _ (ZMod J.field.p)) *ᵥ b - b) ∈ _ at a2
    rw [a4] at a2
    simp only [Matrix.mulVec_sub] at a3
    have e : δ j = (pushCoc hρ hV ch (kap J hρ h) - (A j *ᵥ b - b)) -
        (pushCoc hρ hV ch (kap J hρ h) - πM o *ᵥ (ιM o *ᵥ ch h)) -
        (πM o *ᵥ (ιM o *ᵥ ch h) - πM o *ᵥ (ιM o *ᵥ decVec (decFp J.field.p) J.D (J.c.getD j []))) := by
      simp only [hδ]
      abel
    rw [e]
    exact sub_mem (sub_mem a2 a1) a3
  -- coordinates of `b` and of the differences
  have hbA : b ∈ spanVecs (decFp J.field.p) o.modE.dim o.modE.A := hbN
  rw [spanVecs_eq_range] at hbA
  obtain ⟨β, hβ⟩ := hbA
  have hγ : ∀ j, ∃ γ : Fin o.modE.B.length → ZMod J.field.p,
      colMat o.modE.dim o.modE.B *ᵥ γ = δ j := by
    intro j
    have := hδB j
    rw [spanVecs_eq_range] at this
    exact this
  choose γ hγ using hγ
  refine ⟨Fin.append (fun k => β (Fin.cast (length_colsA J o) k)) (gB J o γ), ?_⟩
  rw [mulVec_repMat]
  simp only [Fin.append_left, Fin.append_right]
  refine eq_of_blk fun j => ?_
  rw [GroupIso.Classical.Alg.blk_add, blk_colsA, blk_colsB_eq, hγ, blk_rhsO, hxl]
  have hb' : (colMat o.modE.dim o.modE.A *ᵥ fun k =>
      β (Fin.cast (length_colsA J o) (Fin.cast (length_colsA J o).symm k))) = b := by
    simpa using hβ
  rw [hb']
  simp only [hδ, A]
  abel

end GroupIso.Deg2.Cl2
