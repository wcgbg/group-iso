import GroupIso.Deg2.Cl.ResValid

/-!
# Step C5: the residual instance is valid, and its transporter

For the stabilizer `S = ⟨gs⟩` of the projected transporter `a S`, with the program `P` computing
`a` and `gs`:

* `LA`: the action of `S` on the coordinates of `ker π` (over the presented prime field), and
  `chA`: the residual cocycle; `linOK_LA`, `cocOK_chA`: they are the listed data of `resAT`;
* `resAT_validFq`: `resAT` is a valid instance of `prop:affine-transporter-flag`;
* `resAT_trans_iff`: `s ∈ S` solves the residual equation exactly when `a s` solves the
  original equation.
-/

namespace GroupIso.Deg2.Cl

open Matrix GroupIso.GroupIsoSec.CohomAlg2 GroupIso.GroupIsoSec.ModAlg GroupIso.MTC
  GroupIso.Classical

section Final

variable {J : QTMTInst} {o : ReprRedOut} [Fact J.field.p.Prime] {ρ : Reps J}
  {hρ : J.RepOK (decFp J.field.p) ρ}
  {ρI : (toRR J).grp →* GL (Fin o.modI.dim) (ZMod J.field.p)}
  {ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)}
  {ch : J.H → Fin J.D → ZMod J.field.p} {b : FVec}

theorem forall₂_permRep_unique {m : ℕ} {ls : List (List ℕ)} {as bs : List (Equiv.Perm (Fin m))}
    (ha : List.Forall₂ (PermRep m) ls as) (hb : List.Forall₂ (PermRep m) ls bs) : as = bs := by
  induction ha generalizing bs with
  | nil => cases hb; rfl
  | cons h1 _ ih =>
    cases hb with
    | cons h2 hb' => rw [h1.unique h2, ih hb']

/-- The outputs of the program in `H`. -/
theorem eval_outputs (C : ResCtx hρ ρI ρE ch b) {P : SLP} {w : List ℕ} {gs : List (List ℕ)}
    {w' : Equiv.Perm (Fin J.m)} {gs' : List (Equiv.Perm (Fin J.m))}
    (hP : PermSLP J.m J.gens P (w :: gs)) (hw : PermRep J.m w w')
    (hgs : List.Forall₂ (PermRep J.m) gs gs') :
    (P.eval (gensH J C.hV.perms)).map J.H.subtype = w' :: gs' := by
  rw [eval_gensH]
  obtain ⟨-, hs, hrep, heq⟩ := hP
  rw [heq]
  exact forall₂_permRep_unique hrep (List.Forall₂.cons hw hgs)

variable (hρ)

/-- The action of `S` on the coordinates of `ker π`, over the presented prime field. -/
noncomputable def LA {gs : List (List ℕ)} (hAH : genGroup J.m gs ≤ J.H) :
    genGroup J.m gs →* Matrix (Fin (D1 J o)) (Fin (D1 J o)) (FieldPres.prime J.field.p).K :=
  (RingHom.mapMatrix (φP J.field.p)).toMonoidHom.comp
    ((LZ (o := o) hρ).comp (Subgroup.inclusion hAH))

theorem LA_apply {gs : List (List ℕ)} (hAH : genGroup J.m gs ≤ J.H) (g : genGroup J.m gs) :
    LA (o := o) hρ hAH g = ((LZ (o := o) hρ) (Subgroup.inclusion hAH g)).map (φP J.field.p) :=
  rfl

/-- The action on `ker π` preserves the prefixes ending at the copies. -/
theorem LA_Zsub {gs : List (List ℕ)} (hAH : genGroup J.m gs ≤ J.H) (g : genGroup J.m gs)
    (e : Fin o.ker.length) {k : ℕ} (hk : k ≤ muK o.ker e) :
    ∀ r c : Fin (D1 J o), (c : ℕ) < boff (nK J.dims o.ker) e + k * udK J.dims o.ker e →
      boff (nK J.dims o.ker) e + k * udK J.dims o.ker e ≤ r → LA (o := o) hρ hAH g r c = 0 := by
  intro r c hc hr
  rw [LA_apply, Matrix.map_apply, LZ_apply,
    bdiag_copy_Zsub (nK J.dims o.ker) (kDim_eq J.dims o.ker) (nK_eq J.dims o.ker) _ e hk r c
      hc hr, map_zero]

variable {hρ}

/-- The residual cocycle on `S`, over the presented prime field. -/
noncomputable def chA (C : ResCtx hρ ρI ρE ch b) (hx : xv J ∈ J.Nsp (decFp J.field.p))
    {gs : List (List ℕ)} (hAH : genGroup J.m gs ≤ J.H) (s : genGroup J.m gs) :
    Fin (D1 J o) → (FieldPres.prime J.field.p).K :=
  fun i => φP J.field.p (δC C hx (Subgroup.inclusion hAH s) i)

theorem map_mulVec_φ {n m : ℕ} (M : Matrix (Fin n) (Fin m) (ZMod J.field.p))
    (v : Fin m → ZMod J.field.p) :
    (M.map (φP J.field.p)) *ᵥ (fun i => φP J.field.p (v i)) =
      fun i => φP J.field.p ((M *ᵥ v) i) := by
  funext i
  simp [mulVec, dotProduct, map_sum, map_mul]

end Final

section Final2

variable {J : QTMTInst} {o : ReprRedOut} [Fact J.field.p.Prime] {ρ : Reps J}
  {hρ : J.RepOK (decFp J.field.p) ρ}
  {ρI : (toRR J).grp →* GL (Fin o.modI.dim) (ZMod J.field.p)}
  {ρE : (toRR J).grp →* GL (Fin o.modE.dim) (ZMod J.field.p)}
  {ch : J.H → Fin J.D → ZMod J.field.p} {b : FVec}
  (C : ResCtx hρ ρI ρE ch b) {P : SLP} {w : List ℕ} {gs : List (List ℕ)}
  {w' : Equiv.Perm (Fin J.m)} {gs' : List (Equiv.Perm (Fin J.m))}
  (hP : PermSLP J.m J.gens P (w :: gs)) (hw : PermRep J.m w w')
  (hgs : List.Forall₂ (PermRep J.m) gs gs') (hAH : genGroup J.m gs ≤ J.H)

include hP hw hgs in
/-- The output `k + 1` of the program is the `k`-th stabilizer generator. -/
theorem eval_succ {k : ℕ} (hk : k < gs.length) {σ : Equiv.Perm (Fin J.m)}
    (hσ : PermRep J.m gs[k] σ) :
    ∃ h : k + 1 < (P.eval (gensH J C.hV.perms)).length,
      (P.eval (gensH J C.hV.perms))[k + 1] =
        Subgroup.inclusion hAH ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ := by
  have hE := eval_outputs C hP hw hgs
  have hlen : (P.eval (gensH J C.hV.perms)).length = gs.length + 1 := by
    have := congrArg List.length hE
    simp only [List.length_map, List.length_cons] at this
    rw [this, hgs.length_eq]
  refine ⟨by omega, Subtype.ext ?_⟩
  have h1 := congrArg (fun l => l[k + 1]?) hE
  simp only [List.getElem?_map, List.getElem?_cons_succ] at h1
  rw [List.getElem?_eq_getElem (by omega), Option.map_some] at h1
  have hk' : k < gs'.length := by rw [← hgs.length_eq]; exact hk
  rw [List.getElem?_eq_getElem hk'] at h1
  have h2 := Option.some.inj h1
  rw [Subgroup.coe_subtype] at h2
  rw [h2]
  have hrep := (List.forall₂_iff_get.1 hgs).2 k hk hk'
  exact (hrep.unique hσ)

include C hP hw hgs in
/-- **The listed matrices of the residual instance** are those of `LA`. -/
theorem linOK_LA :
    (resAT J o gs P).LinOK (FieldPres.prime J.field.p).dec (LA (o := o) hρ hAH) := by
  intro k hk σ hσ
  have hk' : k < gs.length := hk
  obtain ⟨hk1, hEk⟩ := eval_succ C hP hw hgs hAH hk' hσ
  set E := P.eval (gensH J C.hV.perms)
  have hLHS : LA (o := o) hρ hAH ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ =
      ((LZ (o := o) hρ) E[k + 1]).map (φP J.field.p) := by
    rw [hEk]; rfl
  refine Eq.trans hLHS ?_
  have hR : ((resAT J o gs P).Lmat.map (decMat (FieldPres.prime J.field.p).dec
      (resAT J o gs P).D (resAT J o gs P).D)).getD k 1 =
      (decMat (decFp J.field.p) (kDim J.dims o.ker) (kDim J.dims o.ker)
        (resL J.field.p J.dims o.ker (msOf J P (k + 1)))).map (φP J.field.p) := by
    rw [List.getD_eq_getElem _ _ (by simpa [resAT] using hk'), List.getElem_map]
    simp only [resAT, List.getElem_map, List.getElem_range]
    exact primeDecMat _ _ _ _
  refine Eq.trans ?_ hR.symm
  rw [decMat_resL, LZ_apply]
  have hMs : ∀ i < (toRR J).dims.length, decMat (decFp (toRR J).p) ((toRR J).dims.getD i 0)
      ((toRR J).dims.getD i 0) ((msOf J P (k + 1)).getD i []) =
      (((toRR J).natGL i (kap J hρ E[k + 1]) : GL _ _) : Matrix _ _ _) := by
    intro i hi
    have hrep := repsE_spec C.hV hρ P i
    have hlen := hrep.length_eq
    have h := (List.forall₂_iff_get.1 hrep).2 (k + 1) (by omega) hk1
    simp only [List.get_eq_getElem] at h
    simp only [msOf]
    rw [getD_map_range _ _ hi, List.getD_eq_getElem (repsE J P i) [] (by omega)]
    refine h.trans ?_
    simp only [ReprRedInst.natGL, show i < (toRR J).t from hi, ↓reduceDIte, MonoidHom.coe_comp,
      Function.comp_apply, Subgroup.coe_subtype, Pi.evalMonoidHom_apply]
    exact (kap_apply J hρ E[k + 1] ⟨i, hi⟩).symm
  have hC : blkOf (o := o) (kap J hρ E[k + 1]) = fun e => decMat (decFp J.field.p)
      (udK J.dims o.ker e) (udK J.dims o.ker e)
      (tyMat J.field.p J.dims (msOf J P (k + 1)) (kTy o.ker e)) := by
    funext e
    exact (decMat_tyMat (I := toRR J) (msOf J P (k + 1)) (kap J hρ E[k + 1]) hMs
      (kTy o.ker e)).symm
  rw [hC]

include C in
theorem chA_mul (hx : xv J ∈ J.Nsp (decFp J.field.p))
    (hstab : ∀ s : genGroup J.m gs, Stab hρ (ρE := ρE) b (Subgroup.inclusion hAH s))
    (g h : genGroup J.m gs) :
    chA C hx hAH (g * h) = chA C hx hAH g + (LA (o := o) hρ hAH g) *ᵥ chA C hx hAH h := by
  funext i
  have hc := δC_cocycle C hx (hstab g) (hstab h)
  have e : Subgroup.inclusion hAH (g * h) = Subgroup.inclusion hAH g * Subgroup.inclusion hAH h :=
    map_mul _ _ _
  simp only [chA, Pi.add_apply]
  rw [e, hc]
  have := congrFun (map_mulVec_φ (J := J) ((LZ (o := o) hρ) (Subgroup.inclusion hAH g))
    (δC C hx (Subgroup.inclusion hAH h))) i
  simp only [Pi.add_apply, map_add]
  rw [← this]
  rfl

include C hP hw hgs in
theorem chA_gen (hR : (toRR J).Valid) (hx : xv J ∈ J.Nsp (decFp J.field.p))
    (hxl : J.x.length = J.D)
    (hstab : ∀ s : genGroup J.m gs, Stab hρ (ρE := ρE) b (Subgroup.inclusion hAH s))
    {k : ℕ} (hk : k < gs.length) {σ : Equiv.Perm (Fin J.m)} (hσ : PermRep J.m gs[k] σ) :
    chA C hx hAH ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ =
      fun i => φP J.field.p (decVec (decFp J.field.p) (D1 J o)
        (crdL J.field.p o.modI.dim (D1 J o) (kerCols J.dims o.ker o.modI.dim) o.modI.B
          (iotaDiff J.field.p J.D o.modI.dim o.iota
            (GroupIsoSec.CohomAlg2.matVecP J.field.p (J.D + 1) ((affE J P).getD (k + 1) [])
              (extP J.field.p J.D J.x)) J.x)) i) := by
  obtain ⟨hk1, hEk⟩ := eval_succ C hP hw hgs hAH hk hσ
  set E := P.eval (gensH J C.hV.perms)
  have hinj : ∀ z, embZ J o z ∈ (toRR J).denOf o.modI → z = 0 :=
    fun z hz => embZ_inj J o C.hinj hz
  have haff := affE_spec C.hV hR hρ C.hch hxl P
  have hlen := haff.length_eq
  obtain ⟨v, hv1, hv2⟩ := (List.forall₂_iff_get.1 haff).2 (k + 1) (by omega) hk1
  simp only [List.get_eq_getElem] at hv1 hv2
  rw [hEk] at hv1 hv2
  have hdec : decVec (decFp J.field.p) o.modI.dim (iotaDiff J.field.p J.D o.modI.dim o.iota
      (GroupIsoSec.CohomAlg2.matVecP J.field.p (J.D + 1) ((affE J P).getD (k + 1) [])
        (extP J.field.p J.D J.x)) J.x) =
      ιM o *ᵥ (J.L ρ (Subgroup.inclusion hAH ⟨σ, mem_genGroup_of_permRep
        (List.getElem_mem hk) hσ⟩) *ᵥ xv J + v - xv J) := by
    rw [decVec_iotaDiff, GroupIsoSec.CohomAlg2.decVec_matVecP, decVec_extP,
      List.getD_eq_getElem _ _ (by omega), hv1, MTC.Alg.affMat_mulVec_ext, MTC.Alg.pr_ext]
  have hz := crdL_eq J o hinj (y := iotaDiff J.field.p J.D o.modI.dim o.iota
      (GroupIsoSec.CohomAlg2.matVecP J.field.p (J.D + 1) ((affE J P).getD (k + 1) [])
        (extP J.field.p J.D J.x)) J.x)
    (z := δC C hx (Subgroup.inclusion hAH ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩))
    (by
      rw [hdec]
      have h1 := C.hM.ι_den _ hv2
      have h2 := δC_spec C hx (hstab ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩)
      convert add_mem h1 h2 using 1
      simp only [δv, mulVec_sub, mulVec_add]
      abel)
  rw [hz]
  rfl

include C hP hw hgs in
/-- **The listed translations of the residual instance** are the values of the residual cocycle
on the generators, and the residual cocycle is a cocycle for `LA`. -/
theorem cocOK_chA (hR : (toRR J).Valid) (hx : xv J ∈ J.Nsp (decFp J.field.p))
    (hxl : J.x.length = J.D)
    (hstab : ∀ s : genGroup J.m gs, Stab hρ (ρE := ρE) b (Subgroup.inclusion hAH s)) :
    (resAT J o gs P).CocOK (FieldPres.prime J.field.p).dec (LA (o := o) hρ hAH)
      (chA C hx hAH) := by
  refine ⟨fun g h => chA_mul C hAH hx hstab g h, fun k hk σ hσ => ?_⟩
  have hk' : k < gs.length := hk
  have hcL : (resAT J o gs P).c.getD k [] =
      crdL J.field.p o.modI.dim (D1 J o) (kerCols J.dims o.ker o.modI.dim) o.modI.B
        (iotaDiff J.field.p J.D o.modI.dim o.iota
          (GroupIsoSec.CohomAlg2.matVecP J.field.p (J.D + 1) ((affE J P).getD (k + 1) [])
            (extP J.field.p J.D J.x)) J.x) := by
    simp only [resAT]
    rw [getD_map_range _ _ hk', hxl]
  rw [hcL, primeDecVec]
  exact chA_gen C hP hw hgs hAH hR hx hxl hstab hk' hσ

include C hP hw hgs in
/-- Every `LinOK` action of the residual instance is `LA`. -/
theorem linOK_eq {L : (resAT J o gs P).H →* Matrix (Fin (D1 J o)) (Fin (D1 J o))
      (FieldPres.prime J.field.p).K}
    (hL : (resAT J o gs P).LinOK (FieldPres.prime J.field.p).dec L) : L = LA (o := o) hρ hAH :=
  hom_eq_of_gens (gens := gs) L (LA (o := o) hρ hAH) fun j hj σ hσ =>
    (hL j hj σ hσ).trans (linOK_LA C hP hw hgs hAH j hj σ hσ).symm

include C hP hw hgs in
/-- **The residual instance is valid** (`prop:affine-transporter-flag`). -/
theorem resAT_validFq (hR : (toRR J).Valid) (hx : xv J ∈ J.Nsp (decFp J.field.p))
    (hxl : J.x.length = J.D) (hfield : J.field = FieldPres.prime J.field.p)
    (hstab : ∀ s : genGroup J.m gs, Stab hρ (ρE := ρE) b (Subgroup.inclusion hAH s)) :
    (resAT J o gs P).ValidFq := by
  have hp : J.field.p.Prime := Fact.out
  have ht := tiles_boundsL J.dims o.ker
  have hflen : (resAT J o gs P).flag.length = (boundsL J.dims o.ker).length := by simp [resAT, flagL]
  refine ⟨MTC.primePres_valid hp, ?_⟩
  refine
    { perms := ?_, Lmat_len := by simp [resAT], c_len := by simp [resAT], Lmat_wf := ?_,
      vecs_wf := ?_, lin := ⟨_, linOK_LA C hP hw hgs hAH⟩, coc := ?_, chain := ?_, top := ?_,
      invariant := ?_, dims := ?_, budget := ?_ }
  · intro l hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi' : i < gs'.length := by rw [← hgs.length_eq]; exact hi
    exact ⟨_, (List.forall₂_iff_get.1 hgs).2 i hi hi'⟩
  · intro M hM
    simp only [resAT, List.mem_map, List.mem_range] at hM
    obtain ⟨k, -, rfl⟩ := hM
    exact resL_wf J o _
  · intro v hv
    simp only [resAT, List.mem_append, List.mem_cons, List.mem_map, List.mem_range,
      List.mem_flatten, flagL, List.not_mem_nil, or_false] at hv
    rcases hv with (⟨k, -, rfl⟩ | rfl | rfl) | ⟨l, ⟨b', -, rfl⟩, hl⟩
    · exact crdL_wf J _ _ _ _ _
    · exact zeros_wf J _
    · exact crdL_wf J _ _ _ _ _
    · simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨r, -, rfl⟩ := hl
      exact unitV_wf J _ _
  · intro L hL
    rw [linOK_eq C hP hw hgs hAH hL]
    exact ⟨_, cocOK_chA C hP hw hgs hAH hR hx hxl hstab⟩
  · intro j hj
    rw [hflen] at hj
    rw [Qj_resAT J o gs P j hj]
    have hg := ht.getElem j hj
    cases j with
    | zero =>
      have h0 : (resAT J o gs P).Qj (resAT J o gs P).field.dec 0 =
          Zsub (FieldPres.prime J.field.p).K (D1 J o) 0 := by
        rw [MTC.ATInst.Qj, Zsub_zero]
        rfl
      rw [h0]
      exact Zsub_lt (by simpa using hg.1) hg.2.2
    | succ j =>
      rw [Qj_resAT J o gs P j (by omega)]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hg
      rw [List.getD_eq_getElem _ _ (by omega)] at hg
      exact Zsub_lt hg.1 hg.2.2
  · rw [hflen]
    rcases Nat.eq_zero_or_pos (boundsL J.dims o.ker).length with h0 | hpos
    · have hbs : boundsL J.dims o.ker = [] := List.eq_nil_of_length_eq_zero h0
      rw [h0, MTC.ATInst.Qj]
      have hD : D1 J o = 0 := by
        have := ht; rw [hbs] at this; exact this.symm
      ext z
      simp only [Submodule.mem_bot, Submodule.mem_top, iff_true]
      funext i
      exact (Fin.cast hD i).elim0
    · obtain ⟨j, hj⟩ : ∃ j, (boundsL J.dims o.ker).length = j + 1 := ⟨(boundsL J.dims o.ker).length - 1, by omega⟩
      rw [hj, Qj_resAT J o gs P j (by omega)]
      have hlast := ht.getLast (List.ne_nil_of_length_pos hpos)
      rw [List.getLast_eq_getElem] at hlast
      simp only [hj, Nat.add_sub_cancel] at hlast
      rw [hlast]
      exact Zsub_self _
  · intro L hL h j hj
    rw [linOK_eq C hP hw hgs hAH hL]
    rw [hflen] at hj
    cases j with
    | zero => simp [MTC.ATInst.Qj]
    | succ j =>
      rw [Qj_resAT J o gs P j (by omega)]
      obtain ⟨e, k, hk, hb⟩ := mem_boundsL J.dims o.ker (List.getElem_mem (show j < (boundsL J.dims o.ker).length by omega))
      rw [hb]
      exact Zsub_map_le (K := (FieldPres.prime J.field.p).K) (D := D1 J o) (LA (o := o) hρ hAH h)
        (LA_Zsub hρ hAH h e hk)
  · intro j hj
    rw [hflen] at hj
    rw [Qj_resAT J o gs P j hj]
    have hg := ht.getElem j hj
    let prev := if j = 0 then 0 else (boundsL J.dims o.ker).getD (j - 1) 0
    have hQ : (resAT J o gs P).Qj (resAT J o gs P).field.dec j =
        Zsub (FieldPres.prime J.field.p).K (D1 J o) prev := by
      cases j with
      | zero =>
        simp only [prev, ↓reduceIte]
        rw [MTC.ATInst.Qj, Zsub_zero]
        rfl
      | succ j =>
        rw [Qj_resAT J o gs P j (by omega)]
        simp only [prev, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem _ _ (by omega)]
    rw [hQ]
    exact finrank_Zsub_le (K := (FieldPres.prime J.field.p).K) (D := D1 J o) hg.2.1
  · show J.field.p ^ (1 * (MTC.Alg.sumL J.dims + 1)) ≤ J.field.p * J.budget
    have hb := C.hV.budget
    rw [hfield] at hb
    simp only [FieldPres.prime] at hb
    rw [MTC.Alg.sumL_eq, one_mul, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by simpa [FieldPres.deg] using hb)

include C in
/-- The residual target `ι(α_{w⁻¹}(y) - x)` lies in `ker π`. -/
theorem target_ker (hx : xv J ∈ J.Nsp (decFp J.field.p)) (hy : yv J ∈ J.Nsp (decFp J.field.p))
    {w0 : J.H} (hw0 : (ρE (kap J hρ w0)).val *ᵥ Xv (o := o) b -
      (πM o *ᵥ (ιM o *ᵥ yv J) + bv o b) ∈ (toRR J).denOf o.modE)
    {vw : Fin J.D → ZMod J.field.p} (hvw : vw - ch w0 ∈ J.Psp (decFp J.field.p)) :
    ιM o *ᵥ (J.L ρ w0⁻¹ *ᵥ yv J - J.L ρ w0⁻¹ *ᵥ vw - xv J) ∈ (toRR J).numOf o.modI ∧
      (toRR J).matMap o.modE.dim o.modI.dim o.pi
        (ιM o *ᵥ (J.L ρ w0⁻¹ *ᵥ yv J - J.L ρ w0⁻¹ *ᵥ vw - xv J)) ∈ (toRR J).denOf o.modE := by
  have hvwN : vw ∈ J.Nsp (decFp J.field.p) := by
    have := add_mem (C.hV.P_le_N hvw) (C.hch.1 w0)
    rwa [sub_add_cancel] at this
  have hN : J.L ρ w0⁻¹ *ᵥ yv J - J.L ρ w0⁻¹ *ᵥ vw - xv J ∈ J.Nsp (decFp J.field.p) :=
    sub_mem (sub_mem (L_mem_N C.hV hρ _ hy) (L_mem_N C.hV hρ _ hvwN)) hx
  refine ⟨C.hM.ι_num _ hN, ?_⟩
  -- `ρE(κ w⁻¹) Y - X ∈ den E`
  have h1 := C.hM.E_den (kap J hρ w0⁻¹) _ (neg_mem hw0)
  have hinv : (ρE (kap J hρ w0⁻¹)).val * (ρE (kap J hρ w0)).val = 1 := by
    rw [← Units.val_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, Units.val_one]
  -- equivariance on `y`
  have h2 := proj_equivariant hρ C.hM w0⁻¹ hy
  -- the translation: `-L_{w⁻¹} vw ≡ c_{w⁻¹}`
  have h3 : -(J.L ρ w0⁻¹ *ᵥ vw) - ch w0⁻¹ ∈ J.Psp (decFp J.field.p) := by
    have e1 := C.hch.2.1 w0⁻¹ w0
    rw [inv_mul_cancel] at e1
    have e0 := ch_one_mem C.hch
    have e2 := L_mem_P C.hV hρ w0⁻¹ hvw
    have e : -(J.L ρ w0⁻¹ *ᵥ vw) - ch w0⁻¹ =
        (ch 1 - (ch w0⁻¹ + J.L ρ w0⁻¹ *ᵥ ch w0)) - ch 1 - J.L ρ w0⁻¹ *ᵥ (vw - ch w0) := by
      rw [mulVec_sub]; abel
    rw [e]
    exact sub_mem (sub_mem e1 e0) e2
  have h4 := C.hM.π_den _ (C.hM.ι_den _ h3)
  have h5 := origin_all hρ C.hM C.hV C.hch C.hPE C.hb w0⁻¹
  rw [mulVec_neg, mulVec_sub, mulVec_mulVec, hinv, one_mulVec] at h1
  show πM o *ᵥ (ιM o *ᵥ (J.L ρ w0⁻¹ *ᵥ yv J - J.L ρ w0⁻¹ *ᵥ vw - xv J)) ∈ _
  convert add_mem (add_mem (add_mem h1 h2) h4) h5 using 1
  simp only [Xv, bv, mulVec_sub, mulVec_add, mulVec_neg]
  abel

end Final2

end GroupIso.Deg2.Cl
