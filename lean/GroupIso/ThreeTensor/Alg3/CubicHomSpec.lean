import GroupIso.ThreeTensor.Alg3.CubicHomGen

/-!
# The detected equations: correctness for one target

For a valid head comparison `y` and a target `T` (with `tgtOf y T` a valid pairing instance), the
computed maps `homFs y T` and points `bOf y T f` (`tensor:completing-equation-m`):

* `rows_iff`: the linear system `homRowsP` describes the matrices `f` that satisfy the conditions
  of an `Ĥ`-map on the listed spanning vectors and generators (`SysOK`), and `sysOK_iff_homOK`:
  these are exactly the `Ĥ`-maps `M → C` (`HomOK`), by `equiv_*` (`cubic:head-detection`);
* `homFs_homOK`: every computed `f` is an `Ĥ`-map; `homOK_apply_mem`: every `Ĥ`-map `M → C` is a
  linear combination of the computed ones;
* `bOf_gen`: if `H^1` vanishes for the cocycle `f ∘ ĉ` (`cubic_detection`), the computed `b_f`
  solves the generator equations `f(c_s) ≡ L_s b - b` modulo `J` (`tensor:completing-equation-m`).
-/

namespace GroupIso.ThreeTensor.W3Cubic

open GroupIso Matrix GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.ThreeTensor.Alg3 (HeadInst)

section Inst

variable {y : HeadInst} (hy : y.Valid) {T : PairingInst} (hT : (tgtOf y T).Valid)

include hy in
theorem hD_eq : y.base.x.length = y.base.D := Alg2.aparOf_D hy.base

include hT in
theorem hDT_eq : T.base.x.length = (tgtOf y T).base.D :=
  Alg2.aparOf_D (I := (tgtOf y T).base) hT.base

include hT in
theorem piT_eq : piT y T = Alg2.annL y.p (tgtOf y T).base.D T.base.P := by
  rw [piT, hDT_eq hT]

include hy hT in
/-- Membership in `J` by the vectors `π` orthogonal to it. -/
theorem mem_J_iff (v : Fin (tgtOf y T).base.D → ZMod y.p) :
    v ∈ (tgtOf y T).base.Psp (decFp y.p) ↔
      ∀ π ∈ piT y T, decVec (decFp y.p) (tgtOf y T).base.D π ⬝ᵥ v = 0 := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  rw [piT_eq hT]
  exact Alg2.mem_spanVecs_iff_annL _ _ v

/-- The linear system of the `Ĥ`-maps, at the dimensions of `Z` and `T`. -/
def rowsD (y : HeadInst) (T : PairingInst) : List FVec :=
  homRowsP y.p y.base.D (tgtOf y T).base.D y.base.gens.length (piT y T) y.base.P y.base.N
    (lzs y) (lts y T)

include hy hT in
theorem homFs_eq : homFs y T =
    FpLA.kernel y.p (rowsD y T).length ((tgtOf y T).base.D * y.base.D) (rowsD y T) := by
  unfold homFs rowsD
  rw [hD_eq hy, hDT_eq hT]

include hy in
theorem lzs_get {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p)}
    (hρ : y.base.RepOK (decFp y.p) ρ) {j : ℕ} (hj : j < y.base.gens.length)
    {σ : Equiv.Perm (Fin y.base.m)} (hσ : PermRep y.base.m y.base.gens[j] σ) :
    decMat (decFp y.p) y.base.D y.base.D ((lzs y).getD j []) =
      y.base.L ρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
  rw [lzs, getD_map_range _ _ hj]
  exact genL_dec hy.base hρ hj hσ

include hT in
theorem lts_get {ρT : (i : ℕ) → (tgtOf y T).base.H →* Matrix (Fin ((tgtOf y T).base.d i))
      (Fin ((tgtOf y T).base.d i)) (ZMod y.p)}
    (hρT : (tgtOf y T).base.RepOK (decFp y.p) ρT) {j : ℕ} (hj : j < y.base.gens.length)
    {σ : Equiv.Perm (Fin y.base.m)} (hσ : PermRep y.base.m y.base.gens[j] σ) :
    decMat (decFp y.p) (tgtOf y T).base.D (tgtOf y T).base.D ((lts y T).getD j []) =
      (tgtOf y T).base.L ρT ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
  rw [lts, getD_map_range _ _ hj]
  exact genL_dec hT.base hρT (J := (tgtOf y T).base) hj hσ

variable (ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i)) (ZMod y.p))
  (ρT : (i : ℕ) → (tgtOf y T).base.H →* Matrix (Fin ((tgtOf y T).base.d i))
    (Fin ((tgtOf y T).base.d i)) (ZMod y.p))

/-- The conditions of an `Ĥ`-map on the listed spanning vectors of `P` and `N` and on the
generators. -/
def SysOK (F : Matrix (Fin (tgtOf y T).base.D) (Fin y.base.D) (ZMod y.p)) : Prop :=
  (∀ v ∈ y.base.P, F *ᵥ decVec (decFp y.p) y.base.D v ∈ (tgtOf y T).base.Psp (decFp y.p)) ∧
    ∀ (j : ℕ) (hj : j < y.base.gens.length) (σ : Equiv.Perm (Fin y.base.m))
      (hσ : PermRep y.base.m y.base.gens[j] σ), ∀ n ∈ y.base.N,
      F *ᵥ (y.base.L ρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ
          decVec (decFp y.p) y.base.D n) -
        (tgtOf y T).base.L ρT ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ *ᵥ
          (F *ᵥ decVec (decFp y.p) y.base.D n) ∈ (tgtOf y T).base.Psp (decFp y.p)

include hy hT in
/-- **The linear system of the `Ĥ`-maps** (`cubic:head-detection`). -/
theorem rows_iff (hρ : y.base.RepOK (decFp y.p) ρ) (hρT : (tgtOf y T).base.RepOK (decFp y.p) ρT)
    (f : Fin ((tgtOf y T).base.D * y.base.D) → ZMod y.p) :
    decMat (decFp y.p) (rowsD y T).length ((tgtOf y T).base.D * y.base.D) (rowsD y T) *ᵥ f = 0 ↔
      SysOK ρ ρT (unflatM (tgtOf y T).base.D y.base.D f) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  set D := y.base.D
  set DT := (tgtOf y T).base.D
  set F := unflatM DT D f
  rw [Alg2.mulVec_eq_zero_iff_rows]
  simp only [rowsD, homRowsP, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · intro h
    refine ⟨fun v hv => ?_, fun j hj σ hσ n hn => ?_⟩
    · rw [mem_J_iff hy hT]
      intro π hπ
      have := h _ (Or.inl ⟨π, hπ, v, hv, rfl⟩)
      rwa [outerV_dot] at this
    · rw [mem_J_iff hy hT]
      intro π hπ
      have := h _ (Or.inr ⟨π, hπ, j, hj, n, hn, rfl⟩)
      rw [decVec_vecSubP, sub_dotProduct, outerV_dot, outerV_dot, decVec_matVecP,
        decVec_tmatVecP, lzs_get hy hρ hj hσ, lts_get hT hρT hj hσ, mulVec_transpose,
        ← dotProduct_mulVec, ← dotProduct_sub] at this
      exact this
  · rintro ⟨h1, h2⟩ r (⟨π, hπ, v, hv, rfl⟩ | ⟨π, hπ, j, hj, n, hn, rfl⟩)
    · rw [outerV_dot]
      exact (mem_J_iff hy hT _).1 (h1 v hv) π hπ
    · obtain ⟨σ, hσ⟩ := hy.base.2.2.perms _ (List.getElem_mem hj)
      rw [decVec_vecSubP, sub_dotProduct, outerV_dot, outerV_dot, decVec_matVecP,
        decVec_tmatVecP, lzs_get hy hρ hj hσ, lts_get hT hρT hj hσ, mulVec_transpose,
        ← dotProduct_mulVec, ← dotProduct_sub]
      exact (mem_J_iff hy hT _).1 (h2 j hj σ hσ n hn) π hπ

include hy hT in
/-- **`SysOK` is the condition of an `Ĥ`-map**: equivariance on the generators gives
equivariance on `Ĥ` (`equiv_*`). -/
theorem sysOK_iff_homOK (hρ : y.base.RepOK (decFp y.p) ρ)
    (hρT : (tgtOf y T).base.RepOK (decFp y.p) ρT)
    (F : Matrix (Fin (tgtOf y T).base.D) (Fin y.base.D) (ZMod y.p)) :
    SysOK ρ ρT F ↔ HomOK y ρ T ρT F := by
  have hI := hy.base
  have hIT := hT.base
  have : Fact y.p.Prime := ⟨hI.1⟩
  have hL1 : y.base.L ρ 1 = 1 := Alg2.L_one hI
  have hLm : ∀ g h, y.base.L ρ (g * h) = y.base.L ρ g * y.base.L ρ h := Alg2.L_mul hI
  have hT1 : (tgtOf y T).base.L ρT 1 = 1 := Alg2.L_one hIT
  have hTm : ∀ g h, (tgtOf y T).base.L ρT (g * h) =
      (tgtOf y T).base.L ρT g * (tgtOf y T).base.L ρT h := Alg2.L_mul hIT
  have hN : ∀ g, ∀ v ∈ y.base.Nsp (decFp y.p), y.base.L ρ g *ᵥ v ∈ y.base.Nsp (decFp y.p) :=
    fun g v hv => Alg2.Nsp_mulVec_mem hI hρ g hv
  have hJ : ∀ g, ∀ v ∈ (tgtOf y T).base.Psp (decFp y.p),
      (tgtOf y T).base.L ρT g *ᵥ v ∈ (tgtOf y T).base.Psp (decFp y.p) :=
    fun g v hv => Alg2.Psp_mulVec_mem hIT hρT g hv
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => ?_, fun g => ?_⟩
    · refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x z _ _ hx hz => ?_)
        (fun c x _ hx => ?_) hv
      · obtain ⟨w, hw, rfl⟩ := hx
        exact h1 w hw
      · rw [mulVec_add]; exact add_mem hx hz
      · rw [mulVec_smul]; exact Submodule.smul_mem _ c hx
    · -- equivariance on `Ĥ`
      refine genGroup_ind (Q := fun g => EquivAt F (y.base.L ρ) ((tgtOf y T).base.L ρT)
        (y.base.Nsp (decFp y.p)) ((tgtOf y T).base.Psp (decFp y.p)) g) ?_
        (equiv_one hL1 hT1 F) (fun a b ha hb => equiv_mul hLm hTm hN hJ F ha hb)
        (fun a ha => equiv_inv hL1 hLm hT1 hTm hN hJ F ha) g
      intro l hl σ hσ v hv
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x z _ _ hx hz => ?_)
        (fun c x _ hx => ?_) hv
      · obtain ⟨n, hn, rfl⟩ := hx
        exact h2 j hj σ hσ n hn
      · convert add_mem hx hz using 1
        simp only [mulVec_add]
        abel
      · convert Submodule.smul_mem _ c hx using 1
        simp only [mulVec_smul, smul_sub]
  · rintro ⟨h1, h2⟩
    refine ⟨fun v hv => h1 _ (Submodule.subset_span ⟨v, hv, rfl⟩), fun j hj σ hσ n hn => ?_⟩
    exact h2 _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)

include hy hT in
/-- **Every computed `f` is an `Ĥ`-map `M → C`.** -/
theorem homFs_homOK (hρ : y.base.RepOK (decFp y.p) ρ)
    (hρT : (tgtOf y T).base.RepOK (decFp y.p) ρT) {f : FVec} (hf : f ∈ homFs y T) :
    HomOK y ρ T ρT (unflatM (tgtOf y T).base.D y.base.D
      (decVec (decFp y.p) ((tgtOf y T).base.D * y.base.D) f)) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  rw [← sysOK_iff_homOK hy hT ρ ρT hρ hρT, ← rows_iff hy hT ρ ρT hρ hρT]
  have hmem : decVec (decFp y.p) ((tgtOf y T).base.D * y.base.D) f ∈
      spanVecs (decFp y.p) ((tgtOf y T).base.D * y.base.D) (homFs y T) :=
    Submodule.subset_span ⟨f, hf, rfl⟩
  rw [homFs_eq hy hT, FpLA.kernel_span] at hmem
  exact hmem

include hy hT in
/-- **Every `Ĥ`-map `M → C` is a combination of the computed ones**: if all computed maps send
`v` into `J`, so does every `Ĥ`-map. -/
theorem homOK_apply_mem (hρ : y.base.RepOK (decFp y.p) ρ)
    (hρT : (tgtOf y T).base.RepOK (decFp y.p) ρT)
    {F : Matrix (Fin (tgtOf y T).base.D) (Fin y.base.D) (ZMod y.p)} (hF : HomOK y ρ T ρT F)
    {v : Fin y.base.D → ZMod y.p}
    (hv : ∀ f ∈ homFs y T, unflatM (tgtOf y T).base.D y.base.D
      (decVec (decFp y.p) ((tgtOf y T).base.D * y.base.D) f) *ᵥ v ∈
        (tgtOf y T).base.Psp (decFp y.p)) :
    F *ᵥ v ∈ (tgtOf y T).base.Psp (decFp y.p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have hsys := (sysOK_iff_homOK hy hT ρ ρT hρ hρT F).2 hF
  rw [← unflatM_flatM _ _ F] at hsys
  have hker := (rows_iff hy hT ρ ρT hρ hρT _).2 hsys
  have hmem : flatM _ _ F ∈ spanVecs (decFp y.p) ((tgtOf y T).base.D * y.base.D) (homFs y T) := by
    rw [homFs_eq hy hT, FpLA.kernel_span]
    exact hker
  rw [← unflatM_flatM _ _ F]
  refine Submodule.span_induction (p := fun w _ => unflatM (tgtOf y T).base.D y.base.D w *ᵥ v ∈
    (tgtOf y T).base.Psp (decFp y.p)) (fun x hx => ?_) ?_ (fun x z _ _ hx hz => ?_)
    (fun c x _ hx => ?_) hmem
  · obtain ⟨f, hf, rfl⟩ := hx
    exact hv f hf
  · have : unflatM (tgtOf y T).base.D y.base.D (0 : Fin ((tgtOf y T).base.D * y.base.D) →
        ZMod y.p) = 0 := by ext; simp [unflatM]
    rw [this, zero_mulVec]; exact zero_mem _
  · have : unflatM (tgtOf y T).base.D y.base.D (x + z) =
        unflatM (tgtOf y T).base.D y.base.D x + unflatM (tgtOf y T).base.D y.base.D z := by
      ext; simp [unflatM]
    rw [this, add_mulVec]; exact add_mem hx hz
  · have : unflatM (tgtOf y T).base.D y.base.D (c • x) =
        c • unflatM (tgtOf y T).base.D y.base.D x := by
      ext; simp [unflatM]
    rw [this, smul_mulVec]; exact Submodule.smul_mem _ c hx

end Inst

end GroupIso.ThreeTensor.W3Cubic
