import GroupIso.MTC.Alg.StepDefs
import GroupIso.MTC.Alg.Combined
import GroupIso.GroupIsoSec.SmallSubset.Spec

/-!
# The point affine transporter along a flag: correctness of one step

`subsec:lifting`. The step `stepL` for the layer `Q_{j+1}/Q_j` maps a state describing the coset
`{g ∈ H : α_g(0) ∈ t + Q_{j+1}}` to one describing `{g ∈ H : α_g(0) ∈ t + Q_j}` (`stepL_spec`).
This is `transport:fiber`, in the form `AffAct.fiber_iff`, with the
transporter on the layer computed in the combined permutation action (`combined_spec`).

* `QL F D flag j`: the subspace `Q_j`, spanned by `wsOf flag j`.
* `EltOK A e g`: the listed element `e` is `g` with its matrix `A.mat g`.
* `Inv`: the invariant of the loop.
* `lpL_spec`, `tgtL_spec`: the layer permutations and the target point.
* `TrPSpec`: the specification of `sims71_transporter` on tuples, with its program. The
  succinct generating set is specified by `SmallSubsetAlg.SgSpec`.
-/

namespace GroupIso.MTC.Alg

open Equiv Matrix GroupIso.FqLA GroupIso.GroupIsoSec.SmallSubsetAlg

/-- The specification of the point transporter with its program, on tuples. -/
def TrPSpec (tr : TrPAlg) : Prop :=
  ∀ (n : ℕ) (gs : List (List ℕ)) (u v : ℕ) (hu : u < n) (hv : v < n), PermsOK n gs →
    TransOutSpec (genGroup n gs) {g | g ⟨u, hu⟩ = ⟨v, hv⟩} (tr ((n, gs), u, v)).1 ∧
    ∀ w ss, (tr ((n, gs), u, v)).1 = some (w, ss) → PermSLP n gs (tr ((n, gs), u, v)).2 (w :: ss)

/-- The subspace `Q_j` of the flag. -/
noncomputable def QL (F : FieldPres) (D : ℕ) (flag : List (List FVec)) (j : ℕ) : Submodule F.K (Fin D → F.K) :=
  spanVecs F.dec D (wsOf flag j)

theorem wsOf_succ (flag : List (List FVec)) (j : ℕ) : wsOf flag (j + 1) = flag.getD j [] := by
  simp [wsOf]

theorem QL_zero (F : FieldPres) (D : ℕ) (flag : List (List FVec)) : QL F D flag 0 = ⊥ := by
  simp [QL, wsOf, spanVecs]

variable {F : FieldPres} {m D : ℕ} {H : Subgroup (Perm (Fin m))} (A : AffAct H F.K D)

/-- The listed element `e` is `g`, with its affine matrix. -/
def EltOK (e : Elt) (g : H) : Prop :=
  PermRep m e.1 g.1 ∧ decMat F.dec (D + 1) (D + 1) e.2 = A.mat g

/-- **The invariant** at level `j`: the state describes the coset of the `g ∈ H` with
`α_g(0) ∈ tv + Q_j`, as a witness and generators of the stabilizer of `0 + Q_j`. -/
def Inv {Q : Submodule F.K (Fin D → F.K)} (hQ : A.Invariant Q) (tv : Fin D → F.K) : St → Prop
  | none => ∀ h : H, A.act h 0 - tv ∉ Q
  | some (a, gens) => ∃ ha : H, EltOK A a ha ∧ A.act ha 0 - tv ∈ Q ∧
      ∃ gs : List H, List.Forall₂ (EltOK A) gens gs ∧ (∀ g ∈ gs, g ∈ AffAct.stab hQ) ∧
        Subgroup.closure {x | x ∈ gs} = AffAct.stab hQ

theorem stab_congr {U U' : Submodule F.K (Fin D → F.K)} (hU : A.Invariant U)
    (hU' : A.Invariant U') (h : U = U') : AffAct.stab hU = AffAct.stab hU' := by
  subst h; rfl

/-! ### One layer -/

section Layer

variable {A} (hF : F.Valid) {L L' : List FVec}
  (hU : A.Invariant (Ulay (lbOf F D L) (lbOf F D L'))) (hW : A.Invariant (Wlay (lbOf F D L')))
  (hI : Indep (lbOf F D L) (lbOf F D L'))

/-- The action on the numbered points of the layer. -/
noncomputable def psi : AffAct.stab hU →* Perm (Fin (F.p ^ (L.length * F.deg))) :=
  (Equiv.permCongrHom (theta hF L.length).symm : Perm (Fin L.length → F.K) ≃*
    Perm (Fin (F.p ^ (L.length * F.deg)))).toMonoidHom.comp (lperm hI hU hW)

theorem psi_apply (g : AffAct.stab hU) (i : Fin (F.p ^ (L.length * F.deg))) :
    psi hF hU hW hI g i =
      (theta hF L.length).symm (lam (lbOf F D L) (lbOf F D L') (A.act g.1 (vec (lbOf F D L)
        (theta hF L.length i)))) := by
  simp [psi, Equiv.permCongrHom, Equiv.permCongr_apply, lperm_apply]

include hI in
/-- **The layer permutation.** `lpL` lists `m + ψ g` for the element `g` with matrix `Am`. -/
theorem lpL_spec {cap : ℕ} (hcap : F.p ^ (L.length * F.deg) ≤ cap) (m : ℕ) {g : H}
    (hg : g ∈ AffAct.stab hU) {Am : FMat} (hAm : decMat F.dec (D + 1) (D + 1) Am = A.mat g) :
    (lpL F D L.length (L ++ L').length (F.p ^ (L.length * F.deg)) cap m (colsToMat D L)
        (colsToMat D (L ++ L')) Am).length = F.p ^ (L.length * F.deg) ∧
      ∀ i : Fin (F.p ^ (L.length * F.deg)),
        (lpL F D L.length (L ++ L').length (F.p ^ (L.length * F.deg)) cap m (colsToMat D L)
          (colsToMat D (L ++ L')) Am).getD i 0 = m + psi hF hU hW hI ⟨g, hg⟩ i := by
  refine ⟨by simp [lpL], fun i => ?_⟩
  rw [lpL, getD_map_range _ _ _ i.2, psi_apply]
  congr 1
  set y := (mulVecR F (D + 1) (D + 1) Am
    (extL D (mulVecR F D L.length (colsToMat D L) (ptL F L.length i)))).take D
  have hy : decVec F.dec D y = A.act g (vec (lbOf F D L) (theta hF L.length i)) := by
    rw [decVec_take, decVec_mulVecR hF, decVec_extL, decVec_vecL D hF, hAm,
      AffAct.mat_mulVec_ext, pr_ext, decVec_ptL]
  have hyU : decVec F.dec D y ∈ Ulay (lbOf F D L) (lbOf F D L') := by
    rw [hy]; exact AffAct.act_mem hU hg (vec_mem _)
  obtain ⟨hlam, hred⟩ := decVec_lamL D hF L L' hI hyU
  rw [idxL_eq hF hred hcap, hlam, hy]

include hI in
/-- **The target point.** -/
theorem tgtL_spec {cap : ℕ} (hcap : F.p ^ (L.length * F.deg) ≤ cap) {a : H} {Aa : FMat}
    (hAa : decMat F.dec (D + 1) (D + 1) Aa = A.mat a) (t : FVec)
    (ht : A.act a⁻¹ (decVec F.dec D t) ∈ Ulay (lbOf F D L) (lbOf F D L')) :
    tgtL F D L.length (L ++ L').length cap (colsToMat D (L ++ L')) Aa t =
      ((theta hF L.length).symm (lam (lbOf F D L) (lbOf F D L') (A.act a⁻¹ (decVec F.dec D t))) :
        ℕ) := by
  set y := (mulVecR F (D + 1) (D + 1) (invMat F (D + 1) Aa) (extL D t)).take D
  have hinv : decMat F.dec (D + 1) (D + 1) (invMat F (D + 1) Aa) = A.mat a⁻¹ :=
    decMat_invMat hF _ _ (by rw [hAa, ← map_mul, mul_inv_cancel, map_one])
  have hy : decVec F.dec D y = A.act a⁻¹ (decVec F.dec D t) := by
    rw [decVec_take, decVec_mulVecR hF, decVec_extL, hinv, AffAct.mat_mulVec_ext, pr_ext]
  rw [← hy] at ht
  obtain ⟨hlam, hred⟩ := decVec_lamL D hF L L' hI ht
  rw [tgtL, idxL_eq hF hred hcap, hlam, hy]

include hI in
/-- The source point `0` is sent to the target exactly when `α_{a k}(0) ∈ t + W`. -/
theorem psi_zero_iff {a : H} (tv : Fin D → F.K)
    (ht : A.act a⁻¹ tv ∈ Ulay (lbOf F D L) (lbOf F D L')) (k : AffAct.stab hU) :
    psi hF hU hW hI k ((theta hF L.length).symm 0) =
        (theta hF L.length).symm (lam (lbOf F D L) (lbOf F D L') (A.act a⁻¹ tv)) ↔
      A.act (a * k.1) 0 - tv ∈ Wlay (lbOf F D L') := by
  rw [psi_apply, Equiv.apply_symm_apply, (theta hF L.length).symm.apply_eq_iff_eq]
  have hv0 : vec (lbOf F D L) (0 : Fin L.length → F.K) = 0 := by simp [vec]
  rw [hv0, lam_eq_iff hI ((AffAct.mem_stab hU k.1).1 k.2) ht, AffAct.fiber_iff hW]

end Layer

/-! ### The next state -/

section Post

variable {A} (hF : F.Valid) {sg : SgPAlg} (hsg : SgSpec sg)

theorem forall₂_getElem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) (i : ℕ) (h₁ : i < l₁.length) (h₂ : i < l₂.length) :
    R l₁[i] l₂[i] := by
  induction h generalizing i with
  | nil => simp at h₁
  | cons hab _ ih =>
    cases i with
    | zero => simpa using hab
    | succ i => simpa using ih i (by simpa using h₁) (by simpa using h₂)

include hF hsg in
/-- **The next state.** If the transporter answered with a witness `w` and generators `ss`
computed by its program from the generators `gs`, as `gw :: gl`, then `postL` gives the witness
`a gw` and a succinct subset of `gl` generating the same subgroup, all with their matrices. -/
theorem postL_spec {a : Elt} {ha : H} (haOK : EltOK A a ha) {gens : List Elt} {gs : List H}
    (hgsOK : List.Forall₂ (EltOK A) gens gs) {r : TransOut × SLP} {w : List ℕ}
    {ss : List (List ℕ)} (hr : r.1 = some (w, ss)) {gw : H} {gl : List H}
    (hev : r.2.eval gs = gw :: gl) (hw : PermRep m (w.take m) gw.1)
    (hss : List.Forall₂ (fun l g => PermRep m (l.take m) g.1) ss gl) :
    ∃ a' gens', postL F sg D m (a, gens) r = some (a', gens') ∧ EltOK A a' (ha * gw) ∧
      ∃ gs' : List H, List.Forall₂ (EltOK A) gens' gs' ∧ (∀ g ∈ gs', g ∈ gl) ∧
        Subgroup.closure {x | x ∈ gs'} = Subgroup.closure {x | x ∈ gl} := by
  -- the matrices of the outputs of the program
  have hmats : List.Forall₂ (Dec A.mat) (gens.map Prod.snd) gs := by
    rw [List.forall₂_map_left_iff]
    exact hgsOK.imp fun _ _ h => h.2
  have hvals := evalL_spec hF A.mat hmats r.2
  rw [hev] at hvals
  set vals := evalL F (D + 1) (gens.map Prod.snd) r.2
  have hid : Dec A.mat (idMat F (D + 1)) (1 : H) := by rw [Dec, decMat_idMat hF, map_one]
  have hval : ∀ i, decMat F.dec (D + 1) (D + 1) (getM F (D + 1) vals i) =
      A.mat ((gw :: gl).getD i 1) := fun i => by
    rw [getM_eq]; exact forall₂_getD hvals hid i
  -- the restricted generators
  set ssr := ss.map (List.take m)
  have hssr : List.Forall₂ (PermRep m) ssr (gl.map Subtype.val) := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hss
  have hlen : ssr.length = gl.length := by simpa using hssr.length_eq
  obtain ⟨hidx, hidxlen, hidxcl⟩ := hsg m ssr (permsOK_of_forall₂ hssr)
  have htake : (sg (m, ssr)).take (m * m) = sg (m, ssr) :=
    List.take_of_length_le (hidxlen.trans (log_card_le _))
  have hperm : ∀ i (hi : i < gl.length), PermRep m (ssr.getD i []) (gl.getD i 1).1 := by
    intro i hi
    have := forall₂_getElem hssr i (by omega) (by simpa using hi)
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
    simpa using this
  refine ⟨_, _, by rw [postL, hr]; rfl, ⟨?_, ?_⟩, (sg (m, ssr)).map fun i => gl.getD i 1, ?_, ?_, ?_⟩
  · rw [normL_eq (permRep_mulL haOK.1 hw)]
    exact permRep_mulL haOK.1 hw
  · rw [decMat_matMul hF, haOK.2, hval 0, ← map_mul]
    rfl
  · rw [htake, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun i hi => ⟨?_, ?_⟩
    · have hi' : i < gl.length := hlen ▸ hidx i hi
      rw [normL_eq (hperm i hi')]
      exact hperm i hi'
    · rw [decMat_normMat hF, hval (i + 1)]
      rfl
  · intro g hg
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
    have hi' : i < gl.length := hlen ▸ hidx i hi
    rw [List.getD_eq_getElem _ _ hi']
    exact List.getElem_mem hi'
  · apply Subgroup.map_injective H.subtype_injective
    rw [MonoidHom.map_closure, MonoidHom.map_closure]
    have h1 : H.subtype '' {x | x ∈ (sg (m, ssr)).map fun i => gl.getD i 1} =
        {g | ∃ i ∈ sg (m, ssr), decPerm m (ssr.getD i []) = g} := by
      ext g
      simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨i, hi, decPerm_eq (hperm i (hlen ▸ hidx i hi))⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨_, ⟨i, hi, rfl⟩, (decPerm_eq (hperm i (hlen ▸ hidx i hi))).symm⟩
    have h2 : H.subtype '' {x | x ∈ gl} = {g | g ∈ gl.map Subtype.val} := by
      ext g; simp
    rw [h1, hidxcl, h2, genGroup_eq_closure_of_forall₂ hssr]

end Post

/-! ### One step -/

theorem forall₂_and_mem {α β : Type*} {R : α → β → Prop} {P : β → Prop} {l₁ : List α}
    {l₂ : List β} (h : List.Forall₂ R l₁ l₂) (hP : ∀ b ∈ l₂, P b) :
    List.Forall₂ (fun a b => R a b ∧ P b) l₁ l₂ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons ⟨hab, hP _ List.mem_cons_self⟩
      (ih fun b hb => hP b (List.mem_cons_of_mem _ hb))

theorem exists_mem_of_forall₂' {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, R a b := by
  induction h with
  | nil => simp at ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, hr⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem stab_mono {U U' : Submodule F.K (Fin D → F.K)} (hU : A.Invariant U)
    (hU' : A.Invariant U') (h : U ≤ U') : AffAct.stab hU ≤ AffAct.stab hU' :=
  fun _ hg => h hg

section Step

variable {A} (hF : F.Valid) {tr : TrPAlg} {sg : SgPAlg} (htr : TrPSpec tr) (hsg : SgSpec sg)
include hF htr hsg

/-- **One step of the loop** (`prop:affine-transporter-flag`, `transport:fiber`): from the coset of the `g`
with `α_g(0) ∈ t + Q_{j+1}` to the coset of those with `α_g(0) ∈ t + Q_j`. -/
theorem stepL_spec (flag : List (List FVec)) (t : FVec) (cap : ℕ) {j : ℕ}
    (hQj : A.Invariant (QL F D flag j)) (hQj1 : A.Invariant (QL F D flag (j + 1)))
    (hle : QL F D flag j ≤ QL F D flag (j + 1))
    (hcap : F.p ^ ((cplL F D (flag.getD j []) (wsOf flag j)).length * F.deg) ≤ cap)
    {st : St} (hst : Inv A hQj1 (decVec F.dec D t) st) :
    Inv A hQj (decVec F.dec D t) (stepL tr sg ((F.p, F.poly), m, D, flag, t, cap) st j) := by
  rcases st with _ | ⟨a, gens⟩
  · intro h hh
    exact hst h (hle hh)
  obtain ⟨ha, haOK, hat, gs, hgsOK, hgsS, hgscl⟩ := hst
  set tv := decVec F.dec D t
  set L := cplL F D (flag.getD j []) (wsOf flag j)
  set L' := spanBasis F D (wsOf flag j)
  have hI : Indep (lbOf F D L) (lbOf F D L') := indep_cplL D _ _ hF
  have hUeq : Ulay (lbOf F D L) (lbOf F D L') = QL F D flag (j + 1) := by
    rw [Ulay_cplL D _ _ hF, ← wsOf_succ]
    exact sup_eq_left.2 hle
  have hWeq : Wlay (lbOf F D L') = QL F D flag j := Wlay_cplL D _ hF
  have hU : A.Invariant (Ulay (lbOf F D L) (lbOf F D L')) := hUeq ▸ hQj1
  have hW : A.Invariant (Wlay (lbOf F D L')) := hWeq ▸ hQj
  have hS : AffAct.stab hU = AffAct.stab hQj1 := stab_congr A hU hQj1 hUeq
  have hM : capPow F.p (L.length * F.deg) cap = F.p ^ (L.length * F.deg) := by
    rw [capPow_eq, min_eq_right hcap]
  have hdeg : F.poly.length - 1 = F.deg := rfl
  -- the target of the layer
  have htU : A.act ha⁻¹ tv ∈ Ulay (lbOf F D L) (lbOf F D L') := by
    rw [hUeq]; exact AffAct.fiber_target_mem hQj1 hat
  have htgt := tgtL_spec hF hI hcap haOK.2 t htU
  -- the combined generators
  have hrep : List.Forall₂ (fun l g => ∃ hg : g ∈ AffAct.stab hU,
      PermRep (m + F.p ^ (L.length * F.deg)) l
        (iota (AffAct.stab hU) H.subtype (psi hF hU hW hI) ⟨g, hg⟩))
      (gens.map (combL F D cap m (layerOf' F D cap L L'))) gs := by
    rw [List.forall₂_map_left_iff]
    refine (forall₂_and_mem hgsOK hgsS).imp fun e g ⟨hOK, hgS⟩ => ?_
    have hg : g ∈ AffAct.stab hU := hS ▸ hgS
    refine ⟨hg, ?_⟩
    have hlp := lpL_spec hF hU hW hI hcap m hg hOK.2
    simp only [combL, layerOf']
    rw [hM]
    exact permRep_combine hOK.1 hlp
  have hgsS' : ∀ g ∈ gs, g ∈ AffAct.stab hU := fun g hg => hS ▸ hgsS g hg
  have hgscl' : Subgroup.closure {x | x ∈ gs} = AffAct.stab hU := hS ▸ hgscl
  -- the step is one transporter call
  have hstep : stepL tr sg ((F.p, F.poly), m, D, flag, t, cap) (some (a, gens)) j =
      postL F sg D m (a, gens) (tr ((m + F.p ^ (L.length * F.deg),
        gens.map (combL F D cap m (layerOf' F D cap L L'))), m,
        m + ((theta hF L.length).symm (lam (lbOf F D L) (lbOf F D L') (A.act ha⁻¹ tv)) : ℕ))) := by
    show postL F sg D m (a, gens) (tr ((m + capPow F.p (L.length * F.deg) cap,
      gens.map (combL F D cap m (layerOf' F D cap L L'))), m,
      m + tgtL F D L.length (L ++ L').length cap (colsToMat D (L ++ L')) a.2 t)) = _
    rw [hM, htgt]
  rw [hstep]
  have hpos : 0 < F.p ^ (L.length * F.deg) := pow_pos hF.p_pos _
  have hu : m < m + F.p ^ (L.length * F.deg) := by omega
  have hv : m + ((theta hF L.length).symm (lam (lbOf F D L) (lbOf F D L') (A.act ha⁻¹ tv)) : ℕ) <
      m + F.p ^ (L.length * F.deg) := by
    have := ((theta hF L.length).symm (lam (lbOf F D L) (lbOf F D L') (A.act ha⁻¹ tv))).isLt
    omega
  have hperms : PermsOK (m + F.p ^ (L.length * F.deg))
      (gens.map (combL F D cap m (layerOf' F D cap L L'))) := by
    intro l hl
    obtain ⟨g, hg, hrel⟩ := exists_mem_of_forall₂' hrep hl
    obtain ⟨hgS, hp⟩ := hrel
    exact ⟨_, hp⟩
  obtain ⟨hspec, hslp⟩ := htr _ _ _ _ hu hv hperms
  have hpt1 : (⟨m, hu⟩ : Fin (m + F.p ^ (L.length * F.deg))) =
      Fin.natAdd m ((theta hF L.length).symm 0) := Fin.ext (by simp [theta_symm_zero])
  have hpt2 : (⟨_, hv⟩ : Fin (m + F.p ^ (L.length * F.deg))) =
      Fin.natAdd m ((theta hF L.length).symm (lam (lbOf F D L) (lbOf F D L') (A.act ha⁻¹ tv))) :=
    Fin.ext rfl
  rw [hpt1, hpt2] at hspec
  obtain ⟨hnone, hsome⟩ := combined_spec H.subtype_injective hgsS' hgscl' hrep hspec hslp
  generalize tr _ = r at hnone hsome hspec hslp ⊢
  rcases hr1 : r.1 with _ | ⟨w, ss⟩
  · -- no lift: the coset is empty
    have hpost : postL F sg D m (a, gens) r = none := by rw [postL, hr1]; rfl
    rw [hpost]
    intro h hh
    have hk : ha⁻¹ * h ∈ AffAct.stab hU := hS ▸ AffAct.fiber_mem_stab hQj1 hat (hle hh)
    apply hnone hr1 _ hk
    rw [psi_zero_iff hF hU hW hI tv htU ⟨_, hk⟩, hWeq]
    simpa [mul_inv_cancel_left] using hh
  · obtain ⟨gw, hgw, gl, hev, hglS, hgwab, hw, hss, hcl⟩ := hsome w ss hr1
    obtain ⟨a', gens', hpost, ha'OK, gs', hgs'OK, hgs'gl, hgs'cl⟩ :=
      postL_spec hF hsg haOK hgsOK hr1 hev hw hss
    rw [hpost]
    have hwit : A.act (ha * gw) 0 - tv ∈ QL F D flag j := by
      have := (psi_zero_iff hF hU hW hI tv htU ⟨gw, hgw⟩).1 hgwab
      rwa [hWeq] at this
    -- the subgroup generated by `gl` is the stabilizer of `0 + Q_j`
    have hcl' : Subgroup.closure {x | x ∈ gl} = AffAct.stab hQj := by
      ext g
      constructor
      · intro hg
        have hgS : g ∈ AffAct.stab hU :=
          (Subgroup.closure_le _).2 (fun x hx => hglS x hx) hg
        have h1 := (hcl g hgS).1 hg
        rw [psi_zero_iff hF hU hW hI tv htU, hWeq] at h1
        have h2 := AffAct.fiber_mem_stab hQj hwit (h := ha * gw * g) (by
          simpa [mul_assoc] using h1)
        simpa [mul_assoc] using h2
      · intro hg
        have hgS : g ∈ AffAct.stab hU := hS ▸ stab_mono A hQj hQj1 hle hg
        refine (hcl g hgS).2 ?_
        rw [psi_zero_iff hF hU hW hI tv htU, hWeq]
        have h1 : A.act (ha * gw) (A.act g 0) - A.act (ha * gw) 0 ∈ QL F D flag j :=
          (AffAct.act_sub_mem_iff hQj _ _ _).2 (by
            simpa using (AffAct.mem_stab hQj g).1 hg)
        have h2 := (QL F D flag j).add_mem h1 hwit
        simp only [Subgroup.coe_mul, ← mul_assoc]
        rw [AffAct.act_mul]
        simpa using h2
    refine ⟨ha * gw, ha'OK, hwit, gs', hgs'OK, fun g hg => ?_, by rw [hgs'cl, hcl']⟩
    rw [← hcl']
    exact Subgroup.subset_closure (hgs'gl g hg)

end Step

end GroupIso.MTC.Alg
