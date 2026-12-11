import GroupIso.ThreeTensor.Alg4.LowMain

/-!
# The quadratic fibre

`tensor:completing-equation-m`: "If that transporter is nonempty, Lemma `transport:fiber` leaves one affine
comparison on `M₂` under its full returned stabilizer. … Lemma `cubic:low-presentation` presents
`M₂` as a subquotient of fixed copies of `W₂` on those same natural spaces. Its maps are
`D`-equivariant and remain equivariant under the returned subgroup. Transfer the two points and
the actual generator translations through this presentation, and apply Theorem `thm:deg2`."

Given a valid `HeadInst` `y`, an `Ĥ`-invariant `N₂` with `M₂ = N₂/P` of degree at most two, the
complete answer `w ⟨gs⟩` modulo `N₂`, and a presentation (`PresOK`):

* `F = Alg2.fibInst …` is the fibre on `M₂` under `K = ⟨gs⟩` (`transport:fiber`);
* `degInst`: the degree-2 instance with group `K`, the natural modules as argument spaces (the
  matrices of the generators of `K` along straight-line programs in `Ĥ`, `natMats`), tensor
  module `W'`, `P'`, `N'`, and the points and translations of `F` mapped by `Θ`;
* `degInst_valid`, `degInst_spec`: it is a valid degree-2 instance, and its complete answers are
  those of `F`;
* `quadAlg`, `quadAlg_spec`, `quadAlg_polyTime`: the answer `w · deg2(degInst …)`.
-/

namespace GroupIso.ThreeTensor.Alg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso Matrix GroupIso.GroupIsoSec.CohomAlg2
open GroupIso.ThreeTensor.Alg (FibreOK FibPre quotInst NUsp)
open GroupIso.ThreeTensor.Alg2 (APar AData aparOf adataOf fibRep fibInst MembOK SuccOK ARel)

/-! ### Definitions -/

/-- The product of an `r × c` matrix and a vector of length `c`, over `F_p`. -/
def rmatVecP (p r c : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range r).map fun i => [dotP p c (A.getD i []) v]

/-- The natural modules as an instance: group `Ĥ`, argument spaces the natural modules, and the
zero tensor module (only its straight-line programs are used). -/
def natInst (z : HeadInst) : QTMTInst where
  field := z.base.field
  m := z.base.m
  gens := z.base.gens
  dims := z.natDims
  reps := z.natReps
  shape := []
  P := []
  N := []
  c := []
  x := []
  y := []
  budget := z.base.budget

/-- The matrices on the natural modules of the element of `Ĥ` listed by `l`, in normal form,
along its straight-line program in the generators of `Ĥ`. -/
def natMats (memb : PermGrp × List ℕ → Option SLP) (y : HeadInst) (l : List ℕ) : List FMat :=
  fibRep (aparOf (natInst y)) (adataOf memb (natInst y) l)

/-- `Θ v`, for the presentation `pr`. -/
def thV (y : HeadInst) (pr : PresOut) (v : FVec) : FVec :=
  rmatVecP y.p pr.2.2.2.length y.base.x.length pr.2.2.2 v

/-- **The degree-2 instance of the quadratic fibre** (`tensor:completing-equation-m`): group `K` of the
fibre `F`, the natural modules as argument spaces, tensor module `W'`, numerator `N'`,
denominator `P'`, and the translations and points of `F` mapped by `Θ`. -/
def degInst (memb : PermGrp × List ℕ → Option SLP) (y : HeadInst) (F : QTMTInst)
    (pr : PresOut) : QTMTInst where
  field := F.field
  m := F.m
  gens := F.gens
  dims := y.natDims
  reps := F.gens.map (natMats memb y)
  shape := shapeOfT pr.1
  P := pr.2.2.1
  N := pr.2.1
  c := F.c.map (thV y pr)
  x := thV y pr F.x
  y := thV y pr F.y
  budget := F.budget

/-- **The quadratic fibre** (`tensor:completing-equation-m`): the fibre `F` on `N₂/P` under the stabilizer,
its presentation, one degree-2 comparison, and the multiplication by the witness `w`. -/
def quadAlg (deg2 : QTMTInst → TransOut) (succ : PermGrp → List ℕ)
    (memb : PermGrp × List ℕ → Option SLP) (low : HeadInst × List FVec → PresOut)
    (z : HeadInst × List FVec × (List ℕ × List (List ℕ))) : TransOut :=
  Alg.mulOut z.1.base.m z.2.2.1 (deg2 (degInst memb z.1 (fibInst succ memb (z.1.base, z.2.1, z.2.2))
    (low (z.1, z.2.1))))

/-! ### Arithmetic -/

section Arith

variable {p : ℕ} [Fact p.Prime]

theorem decVec_rmatVecP (r c : ℕ) (A : FMat) (v : FVec) :
    decVec (decFp p) r (rmatVecP p r c A v) =
      (decMat (decFp p) r c A).mulVec (decVec (decFp p) c v) := by
  funext i
  simp only [decVec, rmatVecP, Matrix.mulVec, dotProduct]
  rw [getD_map_range _ _ i.2, decFp_singleton, cast_dotP]
  rfl

theorem foldl_dotStep_lt (r v : FVec) (L : List ℕ) {a : ℕ} (ha : a < p) :
    L.foldl (dotStep p r v) a < p := by
  induction L generalizing a with
  | nil => exact ha
  | cons l L ih => exact ih (md_lt _)

theorem wellFormed_rmatVecP (r c : ℕ) (A : FMat) (v : FVec) :
    WellFormedVec p 1 r (rmatVecP p r c A v) := by
  refine ⟨by simp [rmatVecP], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton.1 ha, dotP]
  exact foldl_dotStep_lt _ _ _ (Fact.out : p.Prime).pos

end Arith

/-! ### The natural modules along straight-line programs -/

section Nat

variable {y : HeadInst} (hy : y.Valid)

theorem mem_of_dim_zero {K : Type*} [Semiring K] {n : ℕ} (hn : n = 0) (S : Submodule K (Fin n → K))
    (v : Fin n → K) : v ∈ S := by
  subst hn
  rw [Subsingleton.elim v 0]
  exact zero_mem _

include hy in
/-- The instance of the natural modules is valid. -/
theorem natInst_valid : (natInst y).ValidFp 3 := by
  have hI := hy.base
  have hdeg : y.base.field.deg = 1 := by rw [hI.2.1]; rfl
  refine ⟨hI.1, hI.2.1, ?_⟩
  obtain ⟨ρN, hρN⟩ := hy.natRep
  refine
    { perms := hI.2.2.perms
      reps_len := hy.natReps_len
      reps_wf := fun r hr => ?_
      rep := ⟨ρN, hρN⟩
      factors := by simp [natInst]
      degree := by simp [natInst, TensorShape.degree]
      vecs_wf := ?_
      P_le_N := fun v _ => mem_of_dim_zero rfl _ v
      invariant := fun ρ _ h => ⟨fun v _ => mem_of_dim_zero rfl _ v,
        fun v _ => mem_of_dim_zero rfl _ v⟩
      cocycle := fun ρ _ => ⟨fun _ => 0, fun _ => zero_mem _, fun _ _ => mem_of_dim_zero rfl _ _,
        fun _ _ _ _ => mem_of_dim_zero rfl _ _⟩
      x_mem := mem_of_dim_zero rfl _ _
      y_mem := mem_of_dim_zero rfl _ _
      budget := ?_ }
  · obtain ⟨h1, h2⟩ := hy.natReps_wf r hr
    refine ⟨h1, fun i hi => ?_⟩
    show WellFormedMat y.p y.base.field.deg (y.nd i) (y.nd i) (r.getD i [])
    rw [hdeg]
    exact h2 i hi
  · intro v hv
    obtain rfl : v = [] := by simpa [natInst] using hv
    exact ⟨rfl, by simp⟩
  · show y.p ^ (y.base.field.deg * y.natDims.sum) ≤ y.base.budget
    rw [hdeg, one_mul]
    exact hy.natBudget

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : Alg2.MembOK memb)

include hy hmemb in
/-- **The matrices on the natural modules** of a listed element of `Ĥ`, along its straight-line
program, are those of the natural representations. -/
theorem natMats_spec {ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)}
    (hρN : y.NatRepOK ρN) {l : List ℕ} {σ : Equiv.Perm (Fin y.base.m)}
    (hl : PermRep y.base.m l σ) (hσ : σ ∈ y.base.H) (k : ℕ) (hk : k < y.natDims.length) :
    decMat (decFp y.p) (y.nd k) (y.nd k) ((natMats memb y l).getD k []) = ρN k ⟨σ, hσ⟩ := by
  have hI := natInst_valid hy
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have hch : (natInst y).CocycleOK (decFp y.p) ρN (fun _ => 0) :=
    ⟨fun _ => zero_mem _, fun _ _ => mem_of_dim_zero rfl _ _,
      fun _ _ _ _ => mem_of_dim_zero rfl _ _⟩
  have hA := Alg2.adataOf_rel hI hρN hch hmemb hl hσ
  have e : (natMats memb y l).getD k [] =
      normMatP y.p (y.natDims.getD k 0) ((adataOf memb (natInst y) l).1.1.getD k []) := by
    simp only [natMats, fibRep, aparOf]
    exact getD_map_range _ _ hk
  rw [e]
  refine Eq.trans (decMat_normMatP (y.natDims.getD k 0) _) ?_
  exact (hA.1 k).1

end Nat

/-! ### The degree-2 instance of the quadratic fibre -/

section Deg

variable {y : HeadInst} (hy : y.Valid) {N₂ : List FVec} {pr : PresOut} (hpr : PresOK y N₂ pr)

include hy hpr in
theorem decVec_thV (v : FVec) :
    decVec (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) (thV y pr v) =
      (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec
        (decVec (decFp y.p) y.base.D v) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have h1 : pr.2.2.2.length = shapeDim y.nd (shapeOfT pr.1) := hpr.theta_wf.1
  have h2 : y.base.x.length = y.base.D := Alg2.aparOf_D hy.base
  simp only [thV]
  rw [h1, h2]
  exact decVec_rmatVecP _ _ _ _

include hy hpr in
theorem decVec_thV_getD (L : List FVec) (j : ℕ) :
    decVec (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) ((L.map (thV y pr)).getD j []) =
      (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec
        (decVec (decFp y.p) y.base.D (L.getD j [])) := by
  by_cases hj : j < L.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
    exact decVec_thV hy hpr _
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]
    have h0 : ∀ n, decVec (decFp y.p) n ([] : FVec) = 0 := fun n => funext fun i => by
      simp [decVec, decFp]
    rw [h0, h0, mulVec_zero]

variable {succ : PermGrp → List ℕ} (hsucc : SuccOK succ) {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : Alg2.MembOK memb) (hpre : FibPre y.base N₂) {w : List ℕ} {gs : List (List ℕ)}
  (hq : (quotInst y.base N₂).SpecFp (some (w, gs)))

include hsucc hmemb hy hpre hq in
/-- The group of the fibre lies in `Ĥ`. -/
theorem fibGens_sub : genGroup y.base.m (Alg2.fibGens succ y.base.m gs) ≤ y.base.H :=
  (Alg2.fib_spec hsucc hmemb 3 y.base N₂ w gs hy.base hpre hq).1.sub

include hsucc hmemb hy hpre hq in
/-- **The listed matrices of the degree-2 instance** are those of the natural representations,
restricted to the group of the fibre. -/
theorem degInst_repOK {ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)}
    (hρN : y.NatRepOK ρN) :
    (degInst memb y (fibInst succ memb (y.base, N₂, (w, gs))) pr).RepOK (decFp y.p)
      (fun k => (ρN k).comp (Subgroup.inclusion (fibGens_sub hy hsucc hmemb hpre hq))) := by
  intro k hk j hj σ hσ
  have hj' : j < (Alg2.fibGens succ y.base.m gs).length := hj
  show ρN k ⟨σ, _⟩ = (((Alg2.fibGens succ y.base.m gs).map (natMats memb y)).map fun r =>
    decMat (decFp y.p) (y.nd k) (y.nd k) (r.getD k [])).getD j 1
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, List.getElem_map]
  exact (natMats_spec hy hmemb hρN hσ _ k hk).symm

include hsucc hmemb hy hpre hq in
theorem degInst_rep_unique {ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k))
      (ZMod y.p)} (hρN : y.NatRepOK ρN)
    (ρG : (i : ℕ) → (degInst memb y (fibInst succ memb (y.base, N₂, (w, gs))) pr).H →*
      Matrix (Fin ((degInst memb y (fibInst succ memb (y.base, N₂, (w, gs))) pr).d i))
        (Fin ((degInst memb y (fibInst succ memb (y.base, N₂, (w, gs))) pr).d i)) (ZMod y.p))
    (hρG : (degInst memb y (fibInst succ memb (y.base, N₂, (w, gs))) pr).RepOK (decFp y.p) ρG) :
    ρG = fun k => (ρN k).comp (Subgroup.inclusion (fibGens_sub hy hsucc hmemb hpre hq)) := by
  funext k
  by_cases hk : k < y.natDims.length
  · exact Alg2.homOnGens_unique' (hρG k hk) (degInst_repOK hy hsucc hmemb hpre hq hρN k hk)
  · exact MonoidHom.ext fun g => Alg2.matrix_subsingleton'
      (List.getD_eq_default _ _ (Nat.le_of_not_lt hk)) _ _

include hsucc hmemb hy hpre hq hpr in
/-- **The translations of the degree-2 instance**: `Θ ∘ ĉ_F` is a translation lift modulo `P'`. -/
theorem degInst_cocycle {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i))
      (ZMod y.p)} (hρ : y.base.RepOK (decFp y.p) ρ)
    {ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)}
    (hρN : y.NatRepOK ρN)
    {chF : genGroup y.base.m (Alg2.fibGens succ y.base.m gs) → Fin y.base.D → ZMod y.p}
    (hchF : (fibInst succ memb (y.base, N₂, (w, gs))).CocycleOK (decFp y.p)
      (fun i => (ρ i).comp (Subgroup.inclusion (fibGens_sub hy hsucc hmemb hpre hq))) chF) :
    (degInst memb y (fibInst succ memb (y.base, N₂, (w, gs))) pr).CocycleOK (decFp y.p)
      (fun k => (ρN k).comp (Subgroup.inclusion (fibGens_sub hy hsucc hmemb hpre hq)))
      (fun h => (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec
        (chF h)) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  set Θ := decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2
  set hsub := fibGens_sub hy hsucc hmemb hpre hq
  have hN : ∀ h, chF h ∈ NUsp y.base N₂ := hchF.1
  have hΘP : ∀ v ∈ y.base.Psp (decFp y.p), Θ.mulVec v ∈
      spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1 :=
    fun v hv => (hpr.ker v (hpre.P_le hv)).2 hv
  refine ⟨fun h => hpr.maps _ (hN h), fun g h => ?_, fun j hj σ hσ => ?_⟩
  · show Θ.mulVec (chF (g * h)) - (Θ.mulVec (chF g) +
      (shapeMat y.p y.nd (fun k => ρN k (Subgroup.inclusion hsub g)) (shapeOfT pr.1)).mulVec
        (Θ.mulVec (chF h))) ∈ spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1
    have h1 : chF (g * h) - (chF g + (y.base.L ρ (Subgroup.inclusion hsub g)).mulVec (chF h)) ∈
        y.base.Psp (decFp y.p) := hchF.2.1 g h
    have h2 := hpr.equivariant ρ hρ ρN hρN (Subgroup.inclusion hsub g) (chF h) (hN h)
    have e : Θ.mulVec (chF (g * h)) - (Θ.mulVec (chF g) +
        (shapeMat y.p y.nd (fun k => ρN k (Subgroup.inclusion hsub g)) (shapeOfT pr.1)).mulVec
          (Θ.mulVec (chF h))) =
        Θ.mulVec (chF (g * h) - (chF g + (y.base.L ρ (Subgroup.inclusion hsub g)).mulVec
          (chF h))) +
        (Θ.mulVec ((y.base.L ρ (Subgroup.inclusion hsub g)).mulVec (chF h)) -
          (shapeMat y.p y.nd (fun k => ρN k (Subgroup.inclusion hsub g)) (shapeOfT pr.1)).mulVec
            (Θ.mulVec (chF h))) := by
      simp only [mulVec_sub, mulVec_add]
      abel
    rw [e]
    exact add_mem (hΘP _ h1) h2
  · have hc : chF ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ -
        decVec (decFp y.p) y.base.D
          ((fibInst succ memb (y.base, N₂, (w, gs))).c.getD j []) ∈ y.base.Psp (decFp y.p) :=
      hchF.2.2 j hj σ hσ
    show Θ.mulVec (chF ⟨σ, _⟩) - decVec (decFp y.p) (shapeDim y.nd (shapeOfT pr.1))
      (((fibInst succ memb (y.base, N₂, (w, gs))).c.map (thV y pr)).getD j []) ∈
        spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1
    rw [decVec_thV_getD hy hpr, ← mulVec_sub]
    exact hΘP _ hc

include hsucc hmemb hy hpre hq hpr in
/-- **The transporter of the degree-2 instance** is that of the fibre: `Θ` is equivariant and
`Θ v ∈ P' ↔ v ∈ P` on `N₂`. -/
theorem degInst_mem_iff {ρ : (i : ℕ) → y.base.H →* Matrix (Fin (y.base.d i)) (Fin (y.base.d i))
      (ZMod y.p)} (hρ : y.base.RepOK (decFp y.p) ρ)
    {ρN : (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)}
    (hρN : y.NatRepOK ρN)
    {chF : genGroup y.base.m (Alg2.fibGens succ y.base.m gs) → Fin y.base.D → ZMod y.p}
    (hchF : (fibInst succ memb (y.base, N₂, (w, gs))).CocycleOK (decFp y.p)
      (fun i => (ρ i).comp (Subgroup.inclusion (fibGens_sub hy hsucc hmemb hpre hq))) chF)
    (h : genGroup y.base.m (Alg2.fibGens succ y.base.m gs)) :
    (shapeMat y.p y.nd (fun k => ρN k (Subgroup.inclusion (fibGens_sub hy hsucc hmemb hpre hq) h))
          (shapeOfT pr.1)).mulVec (decVec (decFp y.p) (shapeDim y.nd (shapeOfT pr.1))
            (thV y pr (fibInst succ memb (y.base, N₂, (w, gs))).x)) +
        (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec (chF h) -
        decVec (decFp y.p) (shapeDim y.nd (shapeOfT pr.1))
          (thV y pr (fibInst succ memb (y.base, N₂, (w, gs))).y) ∈
        spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.2.1 ↔
      (y.base.L ρ (Subgroup.inclusion (fibGens_sub hy hsucc hmemb hpre hq) h)).mulVec
          (decVec (decFp y.p) y.base.D (fibInst succ memb (y.base, N₂, (w, gs))).x) + chF h -
        decVec (decFp y.p) y.base.D (fibInst succ memb (y.base, N₂, (w, gs))).y ∈
          y.base.Psp (decFp y.p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  set Θ := decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2
  set hsub := fibGens_sub hy hsucc hmemb hpre hq
  set F := fibInst succ memb (y.base, N₂, (w, gs))
  have hFv : F.ValidFp 3 := Alg2.fib_valid hy.base hsucc hmemb hpre hq hsub
  have hX : decVec (decFp y.p) y.base.D F.x ∈ NUsp y.base N₂ := hFv.2.2.x_mem
  have hY : decVec (decFp y.p) y.base.D F.y ∈ NUsp y.base N₂ := hFv.2.2.y_mem
  set X := decVec (decFp y.p) y.base.D F.x
  set Y := decVec (decFp y.p) y.base.D F.y
  set g := Subgroup.inclusion hsub h
  have hLX : (y.base.L ρ g).mulVec X ∈ NUsp y.base N₂ := hpre.invariant ρ hρ g ⟨X, hX, rfl⟩
  have hv : (y.base.L ρ g).mulVec X + chF h - Y ∈ NUsp y.base N₂ :=
    sub_mem (add_mem hLX (hchF.1 h)) hY
  have heq := hpr.equivariant ρ hρ ρN hρN g X hX
  rw [decVec_thV hy hpr, decVec_thV hy hpr, ← hpr.ker _ hv]
  have e : (shapeMat y.p y.nd (fun k => ρN k g) (shapeOfT pr.1)).mulVec (Θ.mulVec X) +
      Θ.mulVec (chF h) - Θ.mulVec Y =
      Θ.mulVec ((y.base.L ρ g).mulVec X + chF h - Y) -
        (Θ.mulVec ((y.base.L ρ g).mulVec X) -
          (shapeMat y.p y.nd (fun k => ρN k g) (shapeOfT pr.1)).mulVec (Θ.mulVec X)) := by
    simp only [mulVec_sub, mulVec_add]
    abel
  rw [e]
  exact Submodule.sub_mem_iff_left _ heq

include hsucc hmemb hy hpre hq hpr in
/-- **The degree-2 instance is valid** (`def:QTMT-deg2`): its budget is `p^{Σ dim X_k}`
(`HeadInst.Valid.natBudget`). -/
theorem degInst_valid :
    (degInst memb y (fibInst succ memb (y.base, N₂, (w, gs))) pr).ValidFp 2 := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have hI := hy.base
  have hdeg : y.base.field.deg = 1 := by rw [hI.2.1]; rfl
  set hsub := fibGens_sub hy hsucc hmemb hpre hq
  set F := fibInst succ memb (y.base, N₂, (w, gs))
  have hFv : F.ValidFp 3 := Alg2.fib_valid hI hsucc hmemb hpre hq hsub
  obtain ⟨ρ₀, hρ₀⟩ := hI.2.2.rep
  obtain ⟨ρN, hρN⟩ := hy.natRep
  have hρF := Alg2.fib_repOK hI hsucc hmemb hpre hq hsub hρ₀
  obtain ⟨chF, hchF⟩ := hFv.2.2.cocycle _ hρF
  have huniq := degInst_rep_unique hy hsucc hmemb hpre hq (pr := pr) hρN
  have hD' : pr.2.2.2.length = shapeDim y.nd (shapeOfT pr.1) := hpr.theta_wf.1
  refine ⟨hI.1, hI.2.1, ?_⟩
  refine
    { perms := hFv.2.2.perms
      reps_len := by simp [degInst]
      reps_wf := ?_
      rep := ⟨_, degInst_repOK hy hsucc hmemb hpre hq hρN⟩
      factors := hpr.factors
      degree := hpr.degree
      vecs_wf := ?_
      P_le_N := hpr.P_le
      invariant := fun ρG hρG h => by
        rw [huniq ρG hρG]
        exact hpr.invariant ρN hρN (Subgroup.inclusion hsub h)
      cocycle := fun ρG hρG => by
        rw [huniq ρG hρG]
        exact ⟨_, degInst_cocycle hy hpr hsucc hmemb hpre hq hρ₀ hρN hchF⟩
      x_mem := ?_
      y_mem := ?_
      budget := ?_ }
  · intro r hr
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨?_, fun i hi => ?_⟩
    · show (natMats memb y l).length = y.natDims.length
      simp [natMats, fibRep, aparOf, natInst]
    have e : (natMats memb y l).getD i [] =
        normMatP y.p (y.natDims.getD i 0) ((adataOf memb (natInst y) l).1.1.getD i []) := by
      simp only [natMats, fibRep, aparOf]
      exact getD_map_range _ _ hi
    show WellFormedMat y.p y.base.field.deg (y.nd i) (y.nd i) _
    rw [e, hdeg]
    exact Alg2.wellFormed_normMatP _ _
  · intro v hv
    show WellFormedVec y.p y.base.field.deg (shapeDim y.nd (shapeOfT pr.1)) v
    rw [hdeg]
    simp only [degInst, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hv
    rcases hv with ((hv | hv) | hv) | hv | hv
    · exact hpr.vecs_wf v (List.mem_append_right _ hv)
    · exact hpr.vecs_wf v (List.mem_append_left _ hv)
    · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
      rw [← hD']
      exact wellFormed_rmatVecP _ _ _ _
    · rw [hv, ← hD']
      exact wellFormed_rmatVecP _ _ _ _
    · rw [hv, ← hD']
      exact wellFormed_rmatVecP _ _ _ _
  · show decVec (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) (thV y pr F.x) ∈
      spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.1
    rw [decVec_thV hy hpr]
    exact hpr.maps _ hFv.2.2.x_mem
  · show decVec (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) (thV y pr F.y) ∈
      spanVecs (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) pr.2.1
    rw [decVec_thV hy hpr]
    exact hpr.maps _ hFv.2.2.y_mem
  · show y.p ^ (y.base.field.deg * y.natDims.sum) ≤ y.base.budget
    rw [hdeg, one_mul]
    exact hy.natBudget

include hsucc hmemb hy hpre hq hpr in
/-- **A complete answer for the degree-2 instance is one for the fibre.** -/
theorem degInst_spec {out : TransOut}
    (hout : (degInst memb y (fibInst succ memb (y.base, N₂, (w, gs))) pr).SpecFp out) :
    (fibInst succ memb (y.base, N₂, (w, gs))).SpecFp out := by
  have hI := hy.base
  set hsub := fibGens_sub hy hsucc hmemb hpre hq
  obtain ⟨ρ₀, hρ₀⟩ := hI.2.2.rep
  obtain ⟨ρN, hρN⟩ := hy.natRep
  intro ρF hρF chF hchF
  obtain rfl := Alg2.fib_rep_unique hI hsucc hmemb hpre hq hsub hρ₀ ρF hρF
  have h := hout _ (degInst_repOK hy hsucc hmemb hpre hq (pr := pr) hρN) _
    (degInst_cocycle hy hpr hsucc hmemb hpre hq hρ₀ hρN hchF)
  have e : (degInst memb y (fibInst succ memb (y.base, N₂, (w, gs))) pr).Trans
      (decFp (degInst memb y (fibInst succ memb (y.base, N₂, (w, gs))) pr).field.p)
      (fun k => (ρN k).comp (Subgroup.inclusion hsub))
      (fun h => (decMat (decFp y.p) (shapeDim y.nd (shapeOfT pr.1)) y.base.D pr.2.2.2).mulVec
        (chF h)) =
      (fibInst succ memb (y.base, N₂, (w, gs))).Trans
        (decFp (fibInst succ memb (y.base, N₂, (w, gs))).field.p)
        (fun i => (ρ₀ i).comp (Subgroup.inclusion hsub)) chF := by
    ext σ
    constructor
    · rintro ⟨h, rfl, hm⟩
      exact ⟨h, rfl, (degInst_mem_iff hy hpr hsucc hmemb hpre hq hρ₀ hρN hchF h).1 hm⟩
    · rintro ⟨h, rfl, hm⟩
      exact ⟨h, rfl, (degInst_mem_iff hy hpr hsucc hmemb hpre hq hρ₀ hρN hchF h).2 hm⟩
  have key : ∀ {S T : Set (Equiv.Perm (Fin y.base.m))}, S = T →
      TransOutSpec (genGroup y.base.m (Alg2.fibGens succ y.base.m gs)) S out →
        TransOutSpec (genGroup y.base.m (Alg2.fibGens succ y.base.m gs)) T out :=
    fun hST hS => hST ▸ hS
  exact key e h

end Deg

/-! ### Correctness of the quadratic fibre -/

/-- **Correctness of the quadratic fibre** (`tensor:completing-equation-m`): from correct solvers for
`thm:deg2`, the succinct generating sets and the membership programs, and a correct presentation
algorithm (`cubic:low-presentation`), `quadAlg` computes the complete transporter. -/
theorem quadAlg_spec {deg2 : QTMTInst → TransOut}
    (hdeg2 : ∀ I : QTMTInst, Deg2.def_QTMT_deg2 I → I.SpecFp (deg2 I))
    {succ : PermGrp → List ℕ} (hsucc : SuccOK succ) {memb : PermGrp × List ℕ → Option SLP}
    (hmemb : Alg2.MembOK memb) {low : HeadInst × List FVec → PresOut}
    (hlow : ∀ (y : HeadInst) (N₂ : List FVec), y.Valid → FibPre y.base N₂ → LowOK y N₂ →
      PresOK y N₂ (low (y, N₂)))
    (y : HeadInst) (N₂ : List FVec) (w : List ℕ) (gs : List (List ℕ)) (hy : y.Valid)
    (hpre : FibPre y.base N₂) (hlo : LowOK y N₂) (hq : (quotInst y.base N₂).SpecFp (some (w, gs))) :
    y.base.SpecFp (quadAlg deg2 succ memb low (y, N₂, (w, gs))) := by
  have hpr := hlow y N₂ hy hpre hlo
  obtain ⟨hF, -⟩ := Alg2.fib_spec hsucc hmemb 3 y.base N₂ w gs hy.base hpre hq
  have hG := degInst_valid hy hpr hsucc hmemb hpre hq
  exact hF.spec _ (degInst_spec hy hpr hsucc hmemb hpre hq (hdeg2 _ hG))

/-! ### Polynomial time -/

theorem rmatVecP_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FVec => rmatVecP x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encFVec)))) encFVec := by
  unfold rmatVecP
  polytime

theorem thV_polyTime :
    ComputableInPolyTime (fun x : (HeadInst × PresOut) × FVec => thV x.1.1 x.1.2 x.2)
    (encPair (encPair HeadInst.enc encPresOut) encFVec) encFVec := by
  let E := encPair (encPair HeadInst.enc encPresOut) encFVec
  have hb : ComputableInPolyTime (fun x : (HeadInst × PresOut) × FVec => x.1.1.base) E
      QTMTInst.enc := headBase_polyTime.comp ((fst _ _).comp (fst _ _))
  have hp : ComputableInPolyTime (fun x : (HeadInst × PresOut) × FVec => x.1.1.p) E encUnary :=
    Alg2.qp_polyTime.comp hb
  have hx : ComputableInPolyTime (fun x : (HeadInst × PresOut) × FVec => x.1.1.base.x) E
      encFVec := Alg2.qx_polyTime.comp hb
  have hT : ComputableInPolyTime (fun x : (HeadInst × PresOut) × FVec => x.1.2.2.2.2)
      (encPair (encPair HeadInst.enc encPresOut) encFVec) encFMat :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp (fst _ _))))
  have hlen : ComputableInPolyTime (fun v : FMat => v.length) encFMat encUnary := by polytime
  have hlen' : ComputableInPolyTime (fun v : FVec => v.length) encFVec encUnary := by polytime
  have hTl : ComputableInPolyTime (fun x : (HeadInst × PresOut) × FVec => x.1.2.2.2.2.length)
      (encPair (encPair HeadInst.enc encPresOut) encFVec) encUnary := hlen.comp hT
  have hxl : ComputableInPolyTime (fun x : (HeadInst × PresOut) × FVec => x.1.1.base.x.length)
      (encPair (encPair HeadInst.enc encPresOut) encFVec) encUnary := hlen'.comp hx
  exact rmatVecP_polyTime.comp (g := fun x : (HeadInst × PresOut) × FVec =>
    (x.1.1.p, x.1.2.2.2.2.length, x.1.1.base.x.length, x.1.2.2.2.2, x.2))
    (hp.prod (hTl.prod (hxl.prod (hT.prod (snd _ _)))))

/-- The natural-module instance, in tuple form. -/
def natT (z : HeadInst) : QTMTInst.Tuple :=
  ((QTMTInst.equivTuple z.base).1, (QTMTInst.equivTuple z.base).2.1,
    (QTMTInst.equivTuple z.base).2.2.1, z.natDims, z.natReps, [], [], [], [], [], [],
    (QTMTInst.equivTuple z.base).2.2.2.2.2.2.2.2.2.2.2)

theorem natInst_eq (z : HeadInst) : natInst z = QTMTInst.equivTuple.symm (natT z) := by
  rw [← Equiv.symm_apply_apply QTMTInst.equivTuple (natInst z)]
  rfl

theorem natInst_polyTime : ComputableInPolyTime natInst HeadInst.enc QTMTInst.enc := by
  have ht : ComputableInPolyTime (fun z : HeadInst => QTMTInst.equivTuple z.base) HeadInst.enc
      Alg2.encQT := Alg2.qtup_polyTime.comp headBase_polyTime
  have hnd : ComputableInPolyTime (fun z : HeadInst => z.natDims) HeadInst.enc
      (encList encUnary) := (fst _ _).comp ((snd _ _).comp headTriple_polyTime)
  have hnr : ComputableInPolyTime (fun z : HeadInst => z.natReps) HeadInst.enc
      (encList (encList QTMTInst.encFMat)) := (snd _ _).comp ((snd _ _).comp headTriple_polyTime)
  have hT : ComputableInPolyTime natT HeadInst.enc MTC.Alg.encQTup := by
    unfold natT
    polytime
  have h := Alg2.qtupSymm_polyTime.comp hT
  convert h using 1
  funext z
  exact natInst_eq z

/-- The degree-2 instance, in tuple form. -/
def degT (memb : PermGrp × List ℕ → Option SLP) (q : HeadInst × QTMTInst × PresOut) :
    QTMTInst.Tuple :=
  ((QTMTInst.equivTuple q.2.1).1, q.2.1.m, q.2.1.gens, q.1.natDims,
    q.2.1.gens.map (natMats memb q.1), q.2.2.1, q.2.2.2.2.1, q.2.2.2.1,
    q.2.1.c.map (thV q.1 q.2.2), thV q.1 q.2.2 q.2.1.x, thV q.1 q.2.2 q.2.1.y, q.2.1.budget)

theorem degInst_eq (memb : PermGrp × List ℕ → Option SLP) (q : HeadInst × QTMTInst × PresOut) :
    degInst memb q.1 q.2.1 q.2.2 = QTMTInst.equivTuple.symm (degT memb q) := by
  rw [Equiv.eq_symm_apply]
  simp [QTMTInst.equivTuple, degInst, degT, shapeOfT, Function.comp_def]

section Memb

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))

include hmembPT in
theorem natMats_polyTime : ComputableInPolyTime (fun z : HeadInst × List ℕ => natMats memb z.1 z.2)
    (encPair HeadInst.enc encPermL) (encList encFMat) := by
  have hn : ComputableInPolyTime (fun z : HeadInst × List ℕ => natInst z.1)
      (encPair HeadInst.enc encPermL) QTMTInst.enc := natInst_polyTime.comp (fst _ _)
  exact Alg2.fibRep_polyTime.comp (g := fun z : HeadInst × List ℕ =>
    (aparOf (natInst z.1), adataOf memb (natInst z.1) z.2))
    ((Alg2.aparOf_polyTime.comp hn).prod ((Alg2.adataOf_polyTime hmembPT).comp
      (g := fun z : HeadInst × List ℕ => (natInst z.1, z.2)) (hn.prod (snd _ _))))

include hmembPT in
theorem degInst_polyTime : ComputableInPolyTime
    (fun q : HeadInst × QTMTInst × PresOut => degInst memb q.1 q.2.1 q.2.2)
    (encPair HeadInst.enc (encPair QTMTInst.enc encPresOut)) QTMTInst.enc := by
  let E := encPair HeadInst.enc (encPair QTMTInst.enc encPresOut)
  have hF : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.1) E
      QTMTInst.enc := (fst _ _).comp (snd _ _)
  have hFt : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut =>
      QTMTInst.equivTuple q.2.1) E Alg2.encQT := Alg2.qtup_polyTime.comp hF
  have hy : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.1) E HeadInst.enc :=
    fst _ _
  have hpr : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.2) E
      encPresOut := (snd _ _).comp (snd _ _)
  have hnd : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.1.natDims) E
      (encList encUnary) := (fst _ _).comp ((snd _ _).comp (headTriple_polyTime.comp hy))
  have hgens : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.1.gens) E
      encPermLs := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hFt))
  have hc : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.1.c) E
      (encList encFVec) := by
    have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.1) Alg2.encQT
        (encList encFVec) := by polytime
    exact h.comp hFt
  have hx : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.1.x) E encFVec :=
    Alg2.qx_polyTime.comp hF
  have hyy : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.1.y) E encFVec :=
    Alg2.qy_polyTime.comp hF
  have hreps : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut =>
      q.2.1.gens.map (natMats memb q.1)) E (encList (encList encFMat)) :=
    mapWithInput (f := fun (q : HeadInst × QTMTInst × PresOut) l => natMats memb q.1 l) hgens
      ((natMats_polyTime hmembPT).comp (g := fun z : (HeadInst × QTMTInst × PresOut) × List ℕ =>
        (z.1.1, z.2)) ((hy.comp (fst _ _)).prod (snd _ _)))
  have hthv : ComputableInPolyTime (fun z : (HeadInst × QTMTInst × PresOut) × FVec =>
      thV z.1.1 z.1.2.2 z.2) (encPair E encFVec) encFVec :=
    thV_polyTime.comp (g := fun z : (HeadInst × QTMTInst × PresOut) × FVec =>
      ((z.1.1, z.1.2.2), z.2)) (((hy.comp (fst _ _)).prod (hpr.comp (fst _ _))).prod (snd _ _))
  have hcs : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut =>
      q.2.1.c.map (thV q.1 q.2.2)) E (encList encFVec) :=
    mapWithInput (f := fun (q : HeadInst × QTMTInst × PresOut) v => thV q.1 q.2.2 v) hc hthv
  have htx : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut =>
      thV q.1 q.2.2 q.2.1.x) E encFVec :=
    hthv.comp (g := fun q : HeadInst × QTMTInst × PresOut => (q, q.2.1.x)) (id'.prod hx)
  have hty : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut =>
      thV q.1 q.2.2 q.2.1.y) E encFVec :=
    hthv.comp (g := fun q : HeadInst × QTMTInst × PresOut => (q, q.2.1.y)) (id'.prod hyy)
  have hfp : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut =>
      (QTMTInst.equivTuple q.2.1).1) E (encPair encUnary (encList encUnary)) := (fst _ _).comp hFt
  have hm : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.1.m) E encUnary :=
    (fst _ _).comp ((snd _ _).comp hFt)
  have hbud : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.1.budget) E
      encUnary := by
    have h : ComputableInPolyTime (fun t : QTMTInst.Tuple => t.2.2.2.2.2.2.2.2.2.2.2) Alg2.encQT
        encUnary := by polytime
    exact h.comp hFt
  have hp1 : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.2.1) E
      MTC.Alg.encShapeT := (fst _ _).comp hpr
  have hp2 : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.2.2.1) E
      (encList encFVec) := (fst _ _).comp ((snd _ _).comp hpr)
  have hp3 : ComputableInPolyTime (fun q : HeadInst × QTMTInst × PresOut => q.2.2.2.2.1) E
      (encList encFVec) := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hpr))
  have hT : ComputableInPolyTime (degT memb) E MTC.Alg.encQTup := by
    unfold degT
    exact hfp.prod (hm.prod (hgens.prod (hnd.prod (hreps.prod (hp1.prod (hp3.prod (hp2.prod
      (hcs.prod (htx.prod (hty.prod hbud))))))))))
  have h := Alg2.qtupSymm_polyTime.comp hT
  convert h using 1
  funext q
  exact degInst_eq memb q

variable {succ : PermGrp → List ℕ}
  (hsuccPT : ComputableInPolyTime succ PermGrp.enc (encList encUnary))
  {deg2 : QTMTInst → TransOut} (hdeg2PT : ComputableInPolyTime deg2 QTMTInst.enc QTMTInst.encOut)
  {low : HeadInst × List FVec → PresOut}
  (hlowPT : ComputableInPolyTime low (encPair HeadInst.enc (encList QTMTInst.encFVec)) encPresOut)

include hmembPT hsuccPT hdeg2PT hlowPT in
/-- **The quadratic fibre is polynomial-time.** -/
theorem quadAlg_polyTime : ComputableInPolyTime (quadAlg deg2 succ memb low)
    (encPair HeadInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs)))
    QTMTInst.encOut := by
  let E := encPair HeadInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs))
  have hy : ComputableInPolyTime (fun z : HeadInst × List FVec × (List ℕ × List (List ℕ)) => z.1)
      E HeadInst.enc := fst _ _
  have hb : ComputableInPolyTime (fun z : HeadInst × List FVec × (List ℕ × List (List ℕ)) =>
      z.1.base) E QTMTInst.enc := headBase_polyTime.comp hy
  have hF : ComputableInPolyTime (fun z : HeadInst × List FVec × (List ℕ × List (List ℕ)) =>
      fibInst succ memb (z.1.base, z.2.1, z.2.2)) E QTMTInst.enc :=
    (Alg2.fibInst_polyTime hsuccPT hmembPT).comp (g := fun z : HeadInst × List FVec ×
      (List ℕ × List (List ℕ)) => (z.1.base, z.2.1, z.2.2)) (hb.prod (snd _ _))
  have hL : ComputableInPolyTime (fun z : HeadInst × List FVec × (List ℕ × List (List ℕ)) =>
      low (z.1, z.2.1)) E encPresOut :=
    hlowPT.comp (g := fun z : HeadInst × List FVec × (List ℕ × List (List ℕ)) => (z.1, z.2.1))
      (hy.prod ((fst _ _).comp (snd _ _)))
  have hG : ComputableInPolyTime (fun z : HeadInst × List FVec × (List ℕ × List (List ℕ)) =>
      degInst memb z.1 (fibInst succ memb (z.1.base, z.2.1, z.2.2)) (low (z.1, z.2.1))) E
      QTMTInst.enc :=
    (degInst_polyTime hmembPT).comp (g := fun z : HeadInst × List FVec × (List ℕ × List (List ℕ)) =>
      (z.1, fibInst succ memb (z.1.base, z.2.1, z.2.2), low (z.1, z.2.1))) (hy.prod (hF.prod hL))
  have hm : ComputableInPolyTime (fun z : HeadInst × List FVec × (List ℕ × List (List ℕ)) =>
      z.1.base.m) E encUnary := Alg.qtmtM_polyTime.comp hb
  have hw : ComputableInPolyTime (fun z : HeadInst × List FVec × (List ℕ × List (List ℕ)) =>
      z.2.2.1) E encPermL := (fst _ _).comp ((snd _ _).comp (snd _ _))
  exact Alg.mulOut_polyTime.comp (g := fun z : HeadInst × List FVec × (List ℕ × List (List ℕ)) =>
    (z.1.base.m, z.2.2.1, deg2 (degInst memb z.1 (fibInst succ memb (z.1.base, z.2.1, z.2.2))
      (low (z.1, z.2.1))))) (hm.prod (hw.prod (hdeg2PT.comp hG)))

end Memb

/-- **The quadratic fibre** (`tensor:completing-equation-m`): the statement of `head_quadratic`, from
`thm:deg2`, `transport:fiber` (`Alg2.fibInst`), the presentation of `cubic:low-presentation`
(`cubic_low_presentation_alg`), and the cited `sims71_membership` and `sims71_succinctGens`. -/
theorem head_quadratic_alg (h2 : Alg.Deg2Solver) :
    ∃ alg : HeadInst × List FVec × (List ℕ × List (List ℕ)) → TransOut,
      ComputableInPolyTime alg
        (encPair HeadInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs)))
        QTMTInst.encOut ∧
      ∀ (y : HeadInst) (N₂ : List FVec) (w : List ℕ) (gs : List (List ℕ)), y.Valid →
        FibPre y.base N₂ → LowOK y N₂ → (quotInst y.base N₂).SpecFp (some (w, gs)) →
          y.base.SpecFp (alg (y, N₂, (w, gs))) := by
  obtain ⟨deg2, hdeg2PT, hdeg2⟩ := h2
  obtain ⟨succ, hsuccPT, hsucc⟩ := GroupIso.Cited.sims71_succinctGens
  obtain ⟨memb, hmembPT, hmemb⟩ := GroupIso.Cited.sims71_membership
  obtain ⟨low, hlowPT, hlow⟩ := cubic_low_presentation_alg
  have hmemb' : Alg2.MembOK memb := fun G σ hG hσ => hmemb G σ hG hσ
  exact ⟨quadAlg deg2 succ memb low, quadAlg_polyTime hmembPT hsuccPT hdeg2PT hlowPT,
    fun y N₂ w gs hy hpre hlo hq => quadAlg_spec hdeg2 hsucc hmemb' hlow y N₂ w gs hy hpre hlo hq⟩

end GroupIso.ThreeTensor.Alg3
