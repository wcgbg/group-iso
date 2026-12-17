import GroupIso.F3Enc.ResSpec

/-!
# Restriction of scalars of a degree-one instance: validity and transporter

Supporting lemmas for `thm:deg1` (`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`) over `F_q`, `q = p^f`, in the original
group encoding with an additive kernel (`prelim:group-encoding`). For a valid degree-one instance
`I` over `F_q` (`QTMTSymInst.ValidFq 1`):

* `resI_valid`: `resI I` is a valid degree-one instance over `F_p` (`QTMTSymInst.ValidFp 1`),
  with the same group encoding and the same budget (`p^{f Σ d_i} = q^d`);
* `resI_spec`: every answer for `resI I` is an answer for `I` (`SpecFp → SpecFq`): the
  representations over `F_p` are those of `Rm` (`rhoR`), the translations those of `PhiL`, and
  the two transporters are equal (`trans_eq`).
-/

namespace GroupIso.F3Enc

open GroupIso.FqLA GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.W3Eval Matrix

/-! ### The data of `resB` -/

theorem resB_d (B : QTMTInst) (i : ℕ) : (resB B).d i = B.d i * B.field.deg := by
  unfold QTMTInst.d resB
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases B.dims[i]? <;> simp

theorem resB_shape (B : QTMTInst) : (resB B).shape = resShape B.field.deg B.shape :=
  ofShT_resShapeT _ _

theorem resB_D (B : QTMTInst) (hZ : ∀ c ∈ B.shape, c.length ≤ 1) :
    (resB B).D = B.D * B.field.deg := by
  unfold QTMTInst.D
  rw [resB_shape]
  exact shapeDim_resShape (fun i => resB_d B i) hZ

theorem getD_map_resVec (F : FieldPres) (ks : List FT) (cs : List FVec) (j : ℕ) :
    (cs.map (resVec F ks)).getD j [] = resVec F ks (cs.getD j []) := by
  by_cases hj : j < cs.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (not_lt.mp hj)]
    simp [resVec]

theorem length_resVec (F : FieldPres) (ks : List FT) (v : FVec) :
    (resVec F ks v).length = v.length * F.deg := by
  simp [resVec]

theorem phiL_lt {F : FieldPres} (hF : F.Valid) (t : FT) (e : FElt) (k : ℕ) : phiL F t e k < F.p := by
  have hp := hF.p_pos
  unfold phiL
  split
  · cases h : red F (List.replicate k 0 ++ MTC.Alg.frobE F e ((F.deg - 1) * t.2.2)) with
    | nil => exact hp
    | cons a l => exact lt_of_mem_red hF (h ▸ List.mem_cons_self ..)
  · by_cases hk : k < (red F (MTC.Alg.frobE F e ((F.deg - 1) * t.2.2))).length
    · rw [List.getD_eq_getElem _ _ hk]; exact lt_of_mem_red hF (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (not_lt.mp hk)]; exact hp

theorem wf_resVec {F : FieldPres} (hF : F.Valid) (ks : List FT) {v : FVec} {D : ℕ}
    (hv : v.length = D) : WellFormedVec F.p (⟨F.p, [0, 1]⟩ : FieldPres).deg (D * F.deg) (resVec F ks v) := by
  refine ⟨by rw [length_resVec, hv], fun e he => ?_⟩
  simp only [resVec, List.mem_map, List.mem_range] at he
  obtain ⟨u, -, rfl⟩ := he
  exact ⟨rfl, fun a ha => by
    rw [List.mem_singleton] at ha; rw [ha]; exact phiL_lt hF _ _ _⟩

theorem wf_expandMat {F : FieldPres} (hF : F.Valid) (n : ℕ) (A : FMat) :
    WellFormedMat F.p (⟨F.p, [0, 1]⟩ : FieldPres).deg (n * F.deg) (n * F.deg) (expandMat F n n A) := by
  refine ⟨by simp [expandMat], fun r hr => ?_⟩
  simp only [expandMat, List.mem_map, List.mem_range] at hr
  obtain ⟨s, -, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨t, -, rfl⟩ := he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton] at ha
  rw [ha]
  set l := red F (List.replicate (t % F.deg) 0 ++ (A.getD (s / F.deg) []).getD (t / F.deg) [])
  by_cases hk : s % F.deg < l.length
  · rw [List.getD_eq_getElem _ _ hk]; exact lt_of_mem_red hF (List.getElem_mem _)
  · rw [List.getD_eq_default _ _ (not_lt.mp hk)]; exact hF.p_pos

theorem decMat_expandMat_eq {F : FieldPres} (hF : F.Valid) {m n : ℕ} (h : m * F.deg = n)
    (A : FMat) :
    decMat (decFp F.p) n n (expandMat F m m A) =
      reindex (finCongr h) (finCongr h) (Rm hF (decMat F.dec m m A)) := by
  subst h
  ext s t
  simp only [reindex_apply, submatrix_apply, finCongr_symm, finCongr_apply, Fin.cast_eq_self]
  exact decMat_expandMat hF m m A s t

/-! ### Representations -/

/-- `Matrix.reindex` along an equality of sizes, as a monoid homomorphism. -/
def reindexHom {R : Type*} [CommRing R] {a b : ℕ} (h : a = b) :
    Matrix (Fin a) (Fin a) R →* Matrix (Fin b) (Fin b) R where
  toFun A := reindex (finCongr h) (finCongr h) A
  map_one' := by simp only [reindex_apply, submatrix_one_equiv]
  map_mul' A B := by simp only [reindex_apply]; exact (submatrix_mul_equiv A B _ _ _).symm

variable {S : GrpEncScheme} (I : QTMTSymInst S)

section Closure

/-- The generators `genH j` generate `H`. -/
theorem closure_genH : Subgroup.closure {x : I.H | ∃ j, ∃ hj : j < I.gensE.length, I.genH j hj = x} =
    ⊤ := by
  set T : Set I.Γ := {g | ∃ j < I.gensE.length, I.gen j = g}
  have htop : Subgroup.closure (((↑) : I.H → I.Γ) ⁻¹' T) = ⊤ :=
    Subgroup.closure_closure_coe_preimage (k := T)
  rw [← htop]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, T]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, hx⟩; exact ⟨j, hj, Subtype.ext hx⟩

theorem hom_eq_of_gens {M : Type*} [Monoid M] {f g : I.H →* M}
    (h : ∀ j (hj : j < I.gensE.length), f (I.genH j hj) = g (I.genH j hj)) : f = g :=
  MonoidHom.eq_of_eqOn_dense (closure_genH I) fun _ ⟨j, hj, hx⟩ => hx ▸ h j hj

end Closure

variable {I} (hF : I.B.field.Valid)

/-- The representations over `F_p`: `Rm` of the representations over `F_q`. -/
noncomputable def rhoR {G : Type*} [Group G]
    (ρ : (i : ℕ) → G →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) I.B.field.K) (i : ℕ) :
    G →* Matrix (Fin ((resI I).B.d i)) (Fin ((resI I).B.d i)) (ZMod (resI I).B.field.p) :=
  (reindexHom (resB_d I.B i).symm).comp ((RmHom hF (I.B.d i)).comp (ρ i))

include hF

theorem rhoR_apply {G : Type*} [Group G]
    (ρ : (i : ℕ) → G →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) I.B.field.K) (i : ℕ) (g : G) :
    rhoR hF ρ i g = reindex (finCongr (resB_d I.B i).symm) (finCongr (resB_d I.B i).symm)
      (Rm hF (ρ i g)) := rfl

variable (hv : I.ValidOver I.B.field.dec 1)
include hv

theorem rhoR_repOK {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) I.B.field.K}
    (hρ : I.RepOK I.B.field.dec ρ) : (resI I).RepOK (decFp (resI I).B.field.p) (rhoR hF ρ) := by
  intro i hi j hj
  have hi' : i < I.B.dims.length := by simpa [resI, resB] using hi
  have hj' : j < I.B.reps.length := by rw [hv.reps_len, ← hv.gensE_len]; exact hj
  show rhoR hF ρ i (I.genH j hj) = _
  rw [rhoR_apply, hρ i hi' j hj]
  have e : (resReps I.B.field I.B.dims I.B.reps).getD j [] =
      (List.range I.B.dims.length).map fun i => expandMat I.B.field (I.B.dims.getD i 0)
        (I.B.dims.getD i 0) ((I.B.reps.getD j []).getD i []) := by
    rw [resReps, List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
      List.getD_eq_getElem _ _ hj']
  show _ = decMat (decFp I.B.field.p) ((resB I.B).d i) ((resB I.B).d i)
    (((resReps I.B.field I.B.dims I.B.reps).getD j []).getD i [])
  rw [e, getD_map_range _ _ _ hi', decMat_expandMat_eq hF]
  rfl

theorem rep_unique {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) I.B.field.K}
    (hρ : I.RepOK I.B.field.dec ρ)
    {ρ' : (i : ℕ) → (resI I).H →* Matrix (Fin ((resI I).B.d i)) (Fin ((resI I).B.d i))
      (ZMod (resI I).B.field.p)}
    (hρ' : (resI I).RepOK (decFp (resI I).B.field.p) ρ') : ρ' = rhoR hF ρ := by
  funext i
  by_cases hi : i < (resI I).B.dims.length
  · exact hom_eq_of_gens I fun j hj =>
      (hρ' i hi j hj).trans (rhoR_repOK hF hv hρ i hi j hj).symm
  · have h0 : (resI I).B.d i = 0 := by
      show (resB I.B).d i = 0
      unfold QTMTInst.d
      exact List.getD_eq_default _ _ (not_lt.mp hi)
    ext x a b
    exact absurd a.isLt (by omega)

/-! ### Vectors and subspaces -/

omit hF in
theorem hZ : ∀ c ∈ I.B.shape, c.length ≤ 1 := (degree_le_iff _ 1).1 hv.degree

/-- The factors read by the coordinates of `Z`. -/
abbrev ksI (I : QTMTSymInst S) : List FT := kindsT I.B.dims (toShT I.B.shape)

/-- The coordinate map of the instance. -/
noncomputable abbrev PhiB : (Fin I.B.D → I.B.field.K) →ₗ[ZMod I.B.field.p] (Fin (resB I.B).D → ZMod I.B.field.p) :=
  PhiL hF I.B.d I.B.shape I.B.D (resB I.B).D

omit hF in
theorem hksI : ∀ s < I.B.D, (ksI I).getD s ft0 = toT (kindAt I.B.d I.B.shape s) :=
  fun _ hs => kindsT_getD I.B.dims I.B.shape (hZ hv) hs

omit hF in
theorem hND : (resB I.B).D = I.B.D * I.B.field.deg := resB_D I.B (hZ hv)

theorem decVec_res (v : FVec) :
    decVec (decFp I.B.field.p) (resB I.B).D (resVec I.B.field (ksI I) v) =
      PhiB hF (decVec I.B.field.dec I.B.D v) :=
  decVec_resVec hF (hksI hv) (hND hv) v

theorem Psp_res : (resB I.B).Psp (decFp I.B.field.p) =
    ((I.B.Psp I.B.field.dec).restrictScalars (ZMod I.B.field.p)).map (PhiB hF) :=
  spanVecs_resSpan hF (hksI hv) (hND hv) I.B.P

theorem Nsp_res : (resB I.B).Nsp (decFp I.B.field.p) =
    ((I.B.Nsp I.B.field.dec).restrictScalars (ZMod I.B.field.p)).map (PhiB hF) :=
  spanVecs_resSpan hF (hksI hv) (hND hv) I.B.N

theorem mem_res_iff (P : Submodule I.B.field.K (Fin I.B.D → I.B.field.K)) (v : Fin I.B.D → I.B.field.K) :
    PhiB hF v ∈ (P.restrictScalars (ZMod I.B.field.p)).map (PhiB hF) ↔ v ∈ P :=
  mem_map_PhiL_iff hF (hND hv) P v

theorem L_res {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) I.B.field.K}
    (h : (resI I).H) (v : Fin I.B.D → I.B.field.K) :
    (resI I).L (rhoR hF ρ) h *ᵥ PhiB hF v = PhiB hF (I.L ρ h *ᵥ v) := by
  have := fact_prime hF
  exact (PhiL_mulVec hF (fun i => (resB_d I.B i).symm) (fun i => ρ i h)
    (fun i => (Group.isUnit (h : I.H)).map (ρ i)) (fun i => rhoR hF ρ i h) (fun i => rfl) (hZ hv)
    (resB_shape I.B) v).symm

/-- **The transporters agree.** -/
theorem trans_eq {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) I.B.field.K}
    (ch : I.H → Fin I.B.D → I.B.field.K) :
    (resI I).Trans (decFp (resI I).B.field.p) (rhoR hF ρ) (fun h => PhiB hF (ch h)) =
      I.Trans I.B.field.dec ρ ch := by
  ext g
  simp only [QTMTSymInst.Trans]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  show (resI I).L (rhoR hF ρ) h *ᵥ decVec (decFp I.B.field.p) (resB I.B).D
      (resVec I.B.field (ksI I) I.B.x) + PhiB hF (ch h) -
      decVec (decFp I.B.field.p) (resB I.B).D (resVec I.B.field (ksI I) I.B.y) ∈
      (resB I.B).Psp (decFp I.B.field.p) ↔ _
  rw [decVec_res hF hv, decVec_res hF hv, L_res hF hv, Psp_res hF hv, ← map_add, ← map_sub,
    mem_res_iff hF hv]

theorem cocycle_res {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.B.d i)) (Fin (I.B.d i)) I.B.field.K}
    {ch : I.H → Fin I.B.D → I.B.field.K} (hch : I.CocycleOK I.B.field.dec ρ ch) :
    (resI I).CocycleOK (decFp (resI I).B.field.p) (rhoR hF ρ) (fun h => PhiB hF (ch h)) := by
  obtain ⟨h1, h2, h3⟩ := hch
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj => ?_⟩
  · show PhiB hF (ch h) ∈ (resB I.B).Nsp (decFp I.B.field.p)
    rw [Nsp_res hF hv, mem_res_iff hF hv]; exact h1 h
  · show PhiB hF (ch (g * h)) - (PhiB hF (ch g) + (resI I).L (rhoR hF ρ) g *ᵥ PhiB hF (ch h)) ∈
      (resB I.B).Psp (decFp I.B.field.p)
    rw [L_res hF hv, Psp_res hF hv, ← map_add, ← map_sub, mem_res_iff hF hv]; exact h2 g h
  · show PhiB hF (ch (I.genH j hj)) - decVec (decFp I.B.field.p) (resB I.B).D
      ((I.B.c.map (resVec I.B.field (ksI I))).getD j []) ∈ (resB I.B).Psp (decFp I.B.field.p)
    rw [getD_map_resVec, decVec_res hF hv, Psp_res hF hv, ← map_sub, mem_res_iff hF hv]
    exact h3 j hj

end GroupIso.F3Enc
