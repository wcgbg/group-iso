import GroupIso.Deg2.Ctrl.ExpandList
import GroupIso.Prelim.QTMT
import Mathlib.Algebra.Field.ZMod

/-!
# Evaluation on the bases of the argument factors: the instance

`transport:degree-two-evaluation` (proof of `transport:degree-two-evaluation`). For an instance `I` whose
auxiliary modules (`kinds`) are acted on trivially, `evInst I kinds` replaces every tensor summand
by the copies of its active part (`shapeL`), appends one summand `[V_i]` per auxiliary module and
one empty summand, and moves every listed vector by the coordinate change `phi`
(`Deg2/Ctrl/Expand.lean`): "Keep the exact images of the numerator, denominator, and
quotient-valued affine action under this identification" (`transport:degree-two-evaluation`).

* `decVec_vmQ`, `spanVecs_vmQ`: the listed vectors and their spans are moved by `phi`;
* `L_evInst_phi`: the matrices of `evInst I kinds` intertwine `phi` for every group element acting
  trivially on the auxiliary modules;
* `valid_evInst`, `trans_evInst`: if the whole group acts trivially on the auxiliary modules, the
  new instance is valid with at most two factors per summand (when every summand has at most two
  active factors), and has the same transporter.
-/

namespace GroupIso.Deg2.W3Eval

open GroupIso.GroupIsoSec.CohomAlg Matrix

variable (I : QTMTInst) (kinds : List ℕ)

/-- The cap of the capped computations: one more than the length of the source point. -/
def capQ : ℕ := I.x.length + 1

/-- The source coordinates of the coordinates of the expanded module. -/
def srcQ : List ℕ := srcList (capQ I) I.dims kinds I.shape I.x.length

/-- The dimension of the extra summands. -/
def exQ : ℕ := extraDim I.dims kinds

/-- The coordinate change of a listed vector. -/
def vmQ (v : FVec) : FVec := vmapL (srcQ I kinds) (exQ I kinds) v

/-- The expanded tensor module. -/
def shapeQ : TensorShape := shapeL (capQ I) I.dims kinds I.shape

/-- **The instance with the argument factors evaluated on their bases** (`transport:degree-two-evaluation`):
the same group, modules and representations; the expanded tensor module; the listed vectors moved
by the coordinate change; the budget raised to the fourth power. -/
def evInst : QTMTInst :=
  { I with
    shape := shapeQ I kinds
    P := I.P.map (vmQ I kinds)
    N := I.N.map (vmQ I kinds)
    c := I.c.map (vmQ I kinds)
    x := vmQ I kinds I.x
    y := vmQ I kinds I.y
    budget := I.budget ^ 4 }

/-- The source map of the coordinates. -/
def srcF : ℕ → ℕ := srcS (dL I.dims) (axL kinds) I.shape

variable {I kinds}

theorem shapeL_eq (cap : ℕ) (dims : List ℕ) (Z : TensorShape) :
    shapeL cap dims kinds Z = expZ (axL kinds) (nAc cap dims kinds) Z ++ extrasL kinds dims.length :=
  rfl

/-- On a valid instance, the summands have dimension at most `dim Z`. -/
theorem compDim_le_D {c : Component} (hc : c ∈ I.shape) : compDim (dL I.dims) c ≤ I.D := by
  unfold QTMTInst.D shapeDim
  exact List.le_sum_of_mem (List.mem_map.2 ⟨c, hc, rfl⟩)

theorem hcnt_Q (hx : I.x.length = I.D) :
    ∀ c ∈ I.shape, nAc (capQ I) I.dims kinds c * dA (dL I.dims) (axL kinds) c =
      compDim (dL I.dims) c := fun c hc =>
  nAc_mul (by unfold capQ; omega) c (by unfold capQ; have := compDim_le_D hc; omega)

theorem shapeDim_extrasL (dims : List ℕ) (n : ℕ) :
    shapeDim (dL dims) (extrasL kinds n) =
      ((auxIdx kinds n).map fun i => dims.getD i 0).foldl (· + ·) 0 + 1 := by
  unfold extrasL
  rw [shapeDim_append]
  have h1 : shapeDim (dL dims) [[]] = 1 := rfl
  rw [h1]
  congr 1
  generalize auxIdx kinds n = l
  have key : ∀ a : ℕ, shapeDim (dL dims) (l.map fun i => [(⟨i, false, 0⟩ : Factor)]) + a =
      (l.map fun i => dims.getD i 0).foldl (· + ·) a := by
    induction l with
    | nil => intro a; simp [shapeDim]
    | cons i l ih =>
      intro a
      rw [List.map_cons, shapeDim_cons, List.map_cons, List.foldl_cons, ← ih]
      simp [compDim, dL]
      ring
  simpa using key 0

/-- The dimension of the expanded module with its extra summands. -/
theorem D_evInst (hx : I.x.length = I.D) : (evInst I kinds).D = I.D + exQ I kinds := by
  show shapeDim (dL I.dims) (shapeQ I kinds) = _
  rw [shapeQ, shapeL_eq, shapeDim_append, shapeDim_expZ (hcnt_Q hx), shapeDim_extrasL]
  rfl

theorem srcF_lt {k : ℕ} (hk : k < I.D) : srcF I kinds k < I.D := srcS_lt I.shape hk

theorem srcF_inj (hx : I.x.length = I.D) {k l : ℕ} (hk : k < I.D) (hl : l < I.D)
    (h : srcF I kinds k = srcF I kinds l) : k = l :=
  srcS_inj (cnt := nAc (capQ I) I.dims kinds) I.shape (hcnt_Q hx) hk hl h

theorem srcQ_eq (hx : I.x.length = I.D) : srcQ I kinds = (List.range I.D).map (srcF I kinds) := by
  unfold srcQ srcList
  rw [hx]
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  have hD : I.D = shapeDim (dL I.dims) I.shape := rfl
  exact srcSF_eq I.shape (by unfold capQ; omega) (by omega)

theorem decFp_getD_zero (p : ℕ) (v : FVec) (s : ℕ) :
    decFp p (v.getD s [0]) = decFp p (v.getD s []) := by
  by_cases h : s < v.length
  · rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    simp [decFp]

/-- **The listed vectors are moved by the coordinate change.** -/
theorem decVec_vmQ (p : ℕ) (hx : I.x.length = I.D) {n' : ℕ} (hn' : n' = I.D + exQ I kinds)
    (v : FVec) :
    decVec (decFp p) n' (vmQ I kinds v) = phi I.D n' (srcF I kinds) (decVec (decFp p) I.D v) := by
  funext k
  have hlen : (srcQ I kinds).length = I.D := by rw [srcQ_eq hx]; simp
  simp only [decVec, phi, vmQ, vmapL]
  by_cases hk : (k : ℕ) < I.D
  · rw [ite_eq_left hk, List.getD_append _ _ _ _ (by rw [List.length_map, hlen]; exact hk)]
    have hs := srcF_lt (kinds := kinds) hk
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hk), List.getElem_map]
    have e : (srcQ I kinds)[(k : ℕ)]'(by rw [hlen]; exact hk) = srcF I kinds k := by
      simp [srcQ_eq hx]
    rw [e, decFp_getD_zero, vv, dite_eq_left hs]
    rfl
  · rw [ite_eq_right hk, List.getD_append_right _ _ _ _ (by rw [List.length_map, hlen]; omega)]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate, List.length_map, hlen]; omega),
      List.getElem_replicate]
    simp [decFp]

/-- Membership in the image under an injective linear map. -/
theorem mem_map_iff_of_injective {K M M' : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [AddCommGroup M'] [Module K M'] {f : M →ₗ[K] M'} (hf : Function.Injective f)
    {S : Submodule K M} {x : M} : f x ∈ S.map f ↔ x ∈ S := by
  refine ⟨fun h => ?_, Submodule.mem_map_of_mem⟩
  obtain ⟨y, hy, hxy⟩ := Submodule.mem_map.1 h
  rwa [← hf hxy]

/-- **The spans of the listed vectors are moved by the coordinate change.** -/
theorem spanVecs_vmQ (p : ℕ) (hx : I.x.length = I.D) {n' : ℕ} (hn' : n' = I.D + exQ I kinds)
    (vs : List FVec) :
    spanVecs (decFp p) n' (vs.map (vmQ I kinds)) =
      (spanVecs (decFp p) I.D vs).map (phiL I.D n' (srcF I kinds)) := by
  unfold spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image, phiL_apply]
  constructor
  · rintro ⟨v', ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (decVec_vmQ p hx hn' v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, decVec_vmQ p hx hn' v⟩

/-- A factor whose module acts trivially has the identity matrix. -/
theorem factorMat_of_one {p : ℕ} [Fact p.Prime] {d : ℕ → ℕ}
    {M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) (ZMod p)} {f : Factor} (h : M f.idx = 1) :
    factorMat p d M f = 1 := by
  have hp : p ^ f.twist ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hmap : (M f.idx).map (· ^ (p ^ f.twist)) = 1 := by
    rw [h]; exact Matrix.map_one _ (zero_pow hp) (one_pow _)
  unfold factorMat
  simp only [hmap]
  split <;> simp

/-! ### The matrices and the transporter -/

/-- **The coordinate change intertwines the actions** of an element acting trivially on the
auxiliary modules (`transport:degree-two-evaluation`). -/
theorem L_evInst_phi {p : ℕ} [Fact p.Prime] (hp : I.field.p = p) (hx : I.x.length = I.D)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)) (h : I.H)
    (haux : ∀ i, axL kinds i = true → ρ i h = 1) (v : Fin I.D → ZMod p) :
    (evInst I kinds).L ρ h *ᵥ phi I.D (evInst I kinds).D (srcF I kinds) v =
      phi I.D (evInst I kinds).D (srcF I kinds) (I.L ρ h *ᵥ v) := by
  subst hp
  have hD := D_evInst (kinds := kinds) hx
  have hM : ∀ c ∈ I.shape, ∀ f ∈ c, axL kinds f.idx = true →
      factorMat I.field.p I.d (fun i => ρ i h) f = 1 :=
    fun c _ f _ hf => factorMat_of_one (haux _ hf)
  have he := shapeDim_expZ (hcnt_Q (kinds := kinds) hx)
  refine mulVec_phi (I.L ρ h) ((evInst I kinds).L ρ h) (by rw [hD]; omega)
    (fun k hk => srcF_lt hk) (fun k l hk hl => srcF_inj hx hk hl) (fun k l hk hl => ?_)
    (fun k l hk hl => ?_) v
  · show mv (shapeMat I.field.p I.d (fun i => ρ i h)
        (expZ (axL kinds) (nAc (capQ I) I.dims kinds) I.shape ++ extrasL kinds I.dims.length)) k l =
      mv (shapeMat I.field.p I.d (fun i => ρ i h) I.shape) (srcF I kinds k) (srcF I kinds l)
    rw [mv_shapeMat_append' (d := I.d) _ _ _ _ he,
      ite_eq_left (show k < shapeDim (dL I.dims) I.shape from hk),
      ite_eq_left (show l < shapeDim (dL I.dims) I.shape from hl)]
    exact mv_shapeMat_expZ (d := I.d) _ _ I.shape (hcnt_Q hx) hM hk hl
  · show mv (shapeMat I.field.p I.d (fun i => ρ i h)
        (expZ (axL kinds) (nAc (capQ I) I.dims kinds) I.shape ++ extrasL kinds I.dims.length)) k l = 0
    rw [mv_shapeMat_append' (d := I.d) _ _ _ _ he,
      ite_eq_right (show ¬ k < shapeDim (dL I.dims) I.shape by change ¬ k < I.D; omega),
      ite_eq_left (show l < shapeDim (dL I.dims) I.shape from hl)]

/-- The coordinate change as a linear map commutes with the actions. -/
theorem toLin_comp_phiL {p : ℕ} [Fact p.Prime] (hp : I.field.p = p) (hx : I.x.length = I.D)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)) (h : I.H)
    (haux : ∀ i, axL kinds i = true → ρ i h = 1) :
    (Matrix.toLin' ((evInst I kinds).L ρ h)).comp (phiL I.D (evInst I kinds).D (srcF I kinds)) =
      (phiL I.D (evInst I kinds).D (srcF I kinds)).comp (Matrix.toLin' (I.L ρ h)) := by
  refine LinearMap.ext fun v => ?_
  show (evInst I kinds).L ρ h *ᵥ phi I.D (evInst I kinds).D (srcF I kinds) v =
    phi I.D (evInst I kinds).D (srcF I kinds) (I.L ρ h *ᵥ v)
  exact L_evInst_phi hp hx ρ h haux v

theorem map_phiL_invariant {p : ℕ} [Fact p.Prime] (hp : I.field.p = p) (hx : I.x.length = I.D)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)) (h : I.H)
    (haux : ∀ i, axL kinds i = true → ρ i h = 1) (S : Submodule (ZMod p) (Fin I.D → ZMod p))
    (hS : S.map (Matrix.toLin' (I.L ρ h)) ≤ S) :
    (S.map (phiL I.D (evInst I kinds).D (srcF I kinds))).map
        (Matrix.toLin' ((evInst I kinds).L ρ h)) ≤
      S.map (phiL I.D (evInst I kinds).D (srcF I kinds)) := by
  rw [← Submodule.map_comp, toLin_comp_phiL hp hx ρ h haux, Submodule.map_comp]
  exact Submodule.map_mono hS

theorem phi_injective_Q {p : ℕ} (hx : I.x.length = I.D) :
    Function.Injective (phiL (K := ZMod p) I.D (evInst I kinds).D (srcF I kinds)) := by
  have hD := D_evInst (kinds := kinds) hx
  exact phi_injective (by rw [hD]; omega) (fun k hk => srcF_lt hk)
    (fun k l hk hl => srcF_inj hx hk hl)

/-- **The translation lift moved by the coordinate change** is a cocycle for the new instance, and
the transporter is unchanged. -/
theorem cocycle_trans_evInst {p : ℕ} [Fact p.Prime] (hp : I.field.p = p) (hx : I.x.length = I.D)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (haux : ∀ h i, axL kinds i = true → ρ i h = 1) {ch : I.H → Fin I.D → ZMod p}
    (hch : I.CocycleOK (decFp p) ρ ch) :
    (evInst I kinds).CocycleOK (decFp p) ρ
        (fun h => phi I.D (evInst I kinds).D (srcF I kinds) (ch h)) ∧
      (evInst I kinds).Trans (decFp p) ρ
        (fun h => phi I.D (evInst I kinds).D (srcF I kinds) (ch h)) = I.Trans (decFp p) ρ ch := by
  have hD := D_evInst (kinds := kinds) hx
  set Φ := phiL (K := ZMod p) I.D (evInst I kinds).D (srcF I kinds) with hΦ
  have hN : (evInst I kinds).Nsp (decFp p) = (I.Nsp (decFp p)).map Φ := spanVecs_vmQ p hx hD I.N
  have hP : (evInst I kinds).Psp (decFp p) = (I.Psp (decFp p)).map Φ := spanVecs_vmQ p hx hD I.P
  have hinj := phi_injective_Q (p := p) (kinds := kinds) hx
  have hvec : ∀ v : FVec, decVec (decFp p) (evInst I kinds).D (vmQ I kinds v) =
      Φ (decVec (decFp p) I.D v) := fun v => decVec_vmQ p hx hD v
  have hL : ∀ h (v : Fin I.D → ZMod p), (evInst I kinds).L ρ h *ᵥ Φ v = Φ (I.L ρ h *ᵥ v) :=
    fun h v => L_evInst_phi hp hx ρ h (haux h) v
  refine ⟨⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩, ?_⟩
  · rw [hN]; exact Submodule.mem_map_of_mem (hch.1 h)
  · rw [hP]
    have e : phi I.D (evInst I kinds).D (srcF I kinds) (ch (g * h)) -
        (phi I.D (evInst I kinds).D (srcF I kinds) (ch g) +
          (evInst I kinds).L ρ g *ᵥ phi I.D (evInst I kinds).D (srcF I kinds) (ch h)) =
        Φ (ch (g * h) - (ch g + I.L ρ g *ᵥ ch h)) := by
      rw [← phiL_apply, ← phiL_apply, ← phiL_apply, ← hΦ, hL, map_sub, map_add]
    rw [e]
    exact Submodule.mem_map_of_mem (hch.2.1 g h)
  · rw [hP]
    have hc : decVec (decFp p) (evInst I kinds).D ((evInst I kinds).c.getD j []) =
        Φ (decVec (decFp p) I.D (I.c.getD j [])) := by
      show decVec (decFp p) (evInst I kinds).D ((I.c.map (vmQ I kinds)).getD j []) = _
      by_cases hj' : j < I.c.length
      · rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map,
          List.getD_eq_getElem _ _ hj', hvec]
      · rw [List.getD_eq_default _ _ (by simpa using hj'), List.getD_eq_default _ _ (by omega)]
        have h0 : ∀ n, decVec (decFp p) n ([] : FVec) = 0 := fun n => by
          funext k; simp [decVec, decFp]
        rw [h0, h0, map_zero]
    have hm := Submodule.mem_map_of_mem (f := Φ) (hch.2.2 j hj σ hσ)
    rw [map_sub, ← hc] at hm
    exact hm
  · ext σ
    simp only [QTMTInst.Trans, Set.mem_ofPred_eq]
    refine exists_congr fun h => and_congr_right fun _ => ?_
    have e : (evInst I kinds).L ρ h *ᵥ decVec (decFp p) (evInst I kinds).D (evInst I kinds).x +
        phi I.D (evInst I kinds).D (srcF I kinds) (ch h) -
          decVec (decFp p) (evInst I kinds).D (evInst I kinds).y =
        Φ (I.L ρ h *ᵥ decVec (decFp p) I.D I.x + ch h - decVec (decFp p) I.D I.y) := by
      show (evInst I kinds).L ρ h *ᵥ decVec (decFp p) (evInst I kinds).D (vmQ I kinds I.x) +
        phi I.D (evInst I kinds).D (srcF I kinds) (ch h) -
          decVec (decFp p) (evInst I kinds).D (vmQ I kinds I.y) = _
      rw [hvec, hvec, hL, map_sub, map_add]; rfl
    rw [e, hP]
    exact mem_map_iff_of_injective hinj

/-! ### Validity -/

/-- The degree of a tensor module is at most `k` when every summand has at most `k` factors. -/
theorem degree_le {Z : TensorShape} {k : ℕ} (h : ∀ c ∈ Z, c.length ≤ k) : Z.degree ≤ k := by
  induction Z with
  | nil => simp [TensorShape.degree]
  | cons c Z ih =>
    simp only [TensorShape.degree, List.map_cons, List.foldr_cons] at ih ⊢
    exact max_le (h c (List.mem_cons_self ..)) (ih fun c' hc' => h c' (List.mem_cons_of_mem _ hc'))

/-- The summands of the expanded module: active parts of old summands, the summands `[V_i]` of
the auxiliary modules, and the empty summand. -/
theorem mem_shapeQ {c : Component} (hc : c ∈ shapeQ I kinds) :
    (∃ c0 ∈ I.shape, c = c0.filter fun f => !axL kinds f.idx) ∨
      (∃ i ∈ auxIdx kinds I.dims.length, c = [(⟨i, false, 0⟩ : Factor)]) ∨ c = [] := by
  unfold shapeQ shapeL extrasL at hc
  simp only [List.mem_append, List.mem_flatMap, List.mem_replicate, List.mem_map,
    List.mem_singleton] at hc
  rcases hc with ⟨c0, hc0, -, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
  · exact Or.inl ⟨c0, hc0, rfl⟩
  · exact Or.inr (Or.inl ⟨i, hi, rfl⟩)
  · exact Or.inr (Or.inr rfl)

theorem wf_vmQ {p : ℕ} (hp : 0 < p) (hx : I.x.length = I.D) {u : FVec}
    (hu : WellFormedVec p 1 I.D u) : WellFormedVec p 1 (I.D + exQ I kinds) (vmQ I kinds u) := by
  have hlen : (srcQ I kinds).length = I.D := by rw [srcQ_eq hx]; simp
  refine ⟨by simp [vmQ, vmapL, hlen, exQ], fun e he => ?_⟩
  simp only [vmQ, vmapL, List.mem_append, List.mem_map, List.mem_replicate] at he
  have h0 : ([0] : FElt).length = 1 ∧ ∀ a ∈ ([0] : FElt), a < p := by simp [hp]
  rcases he with ⟨s, -, rfl⟩ | ⟨-, rfl⟩
  · by_cases hs : s < u.length
    · rw [List.getD_eq_getElem _ _ hs]; exact hu.2 _ (List.getElem_mem hs)
    · rw [List.getD_eq_default _ _ (by omega)]; exact h0
  · exact h0

/-- **The new instance is valid with at most two factors per summand** (`transport:degree-two-evaluation`):
for a valid instance over `F_p` whose group acts trivially on the auxiliary modules and whose
summands have at most two active factors. -/
theorem valid_evInst {p r : ℕ} [Fact p.Prime] (hfield : I.field = FieldPres.prime p)
    (hv : I.ValidOver (decFp p) r)
    (hact : ∀ c ∈ I.shape, (c.filter fun f => !axL kinds f.idx).length ≤ 2)
    (haux : ∀ ρ, I.RepOK (decFp p) ρ → ∀ h i, axL kinds i = true → ρ i h = 1) :
    (evInst I kinds).ValidOver (decFp p) 2 := by
  have hp : I.field.p = p := by rw [hfield]; rfl
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  have hx : I.x.length = I.D :=
    (hv.vecs_wf I.x (List.mem_append_right _ (List.mem_cons_self ..))).1
  have hD := D_evInst (kinds := kinds) hx
  have hN : (evInst I kinds).Nsp (decFp p) =
      (I.Nsp (decFp p)).map (phiL I.D (evInst I kinds).D (srcF I kinds)) :=
    spanVecs_vmQ p hx hD I.N
  have hP : (evInst I kinds).Psp (decFp p) =
      (I.Psp (decFp p)).map (phiL I.D (evInst I kinds).D (srcF I kinds)) :=
    spanVecs_vmQ p hx hD I.P
  have hvec : ∀ v : FVec, decVec (decFp p) (evInst I kinds).D (vmQ I kinds v) =
      phiL I.D (evInst I kinds).D (srcF I kinds) (decVec (decFp p) I.D v) :=
    fun v => decVec_vmQ p hx hD v
  have hpos : 0 < p := (Fact.out : p.Prime).pos
  refine
    { perms := hv.perms
      reps_len := hv.reps_len
      reps_wf := hv.reps_wf
      rep := hv.rep
      factors := fun c hc f hf => ?_
      degree := degree_le fun c hc => ?_
      vecs_wf := fun v hv' => ?_
      P_le_N := by rw [hN, hP]; exact Submodule.map_mono hv.P_le_N
      invariant := fun ρ hρ h => ⟨?_, ?_⟩
      cocycle := fun ρ hρ => ?_
      x_mem := by rw [hN]; show decVec _ _ (vmQ I kinds I.x) ∈ _; rw [hvec]
                  exact Submodule.mem_map_of_mem hv.x_mem
      y_mem := by rw [hN]; show decVec _ _ (vmQ I kinds I.y) ∈ _; rw [hvec]
                  exact Submodule.mem_map_of_mem hv.y_mem
      budget := ?_ }
  · rcases mem_shapeQ hc with ⟨c0, hc0, rfl⟩ | ⟨i, hi, rfl⟩ | rfl
    · exact hv.factors c0 hc0 f (List.mem_filter.1 hf).1
    · rw [List.mem_singleton] at hf
      subst hf
      exact List.mem_range.1 (List.mem_filter.1 hi).1
    · simp at hf
  · rcases mem_shapeQ hc with ⟨c0, hc0, rfl⟩ | ⟨i, -, rfl⟩ | rfl
    · exact hact c0 hc0
    · simp
    · simp
  · have e : (evInst I kinds).P ++ (evInst I kinds).N ++ (evInst I kinds).c ++
        [(evInst I kinds).x, (evInst I kinds).y] =
        (I.P ++ I.N ++ I.c ++ [I.x, I.y]).map (vmQ I kinds) := by simp [evInst]
    rw [e, List.mem_map] at hv'
    obtain ⟨u, hu, rfl⟩ := hv'
    have hu' := hv.vecs_wf u hu
    rw [hp, hdeg] at hu'
    show WellFormedVec I.field.p I.field.deg (evInst I kinds).D (vmQ I kinds u)
    rw [hp, hdeg, hD]
    exact wf_vmQ hpos hx hu'
  · rw [hN]; exact map_phiL_invariant hp hx ρ h (haux ρ hρ h) _ (hv.invariant ρ hρ h).1
  · rw [hP]; exact map_phiL_invariant hp hx ρ h (haux ρ hρ h) _ (hv.invariant ρ hρ h).2
  · obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    exact ⟨_, (cocycle_trans_evInst hp hx (haux ρ hρ) hch).1⟩
  · show I.field.p ^ (I.field.deg * I.dims.sum) ≤ I.budget ^ 4
    have hb := hv.budget
    have h1 : 1 ≤ I.budget := le_trans (Nat.one_le_pow _ _ (by rw [hp]; exact hpos)) hb
    exact hb.trans (Nat.le_self_pow (by norm_num) _)

end GroupIso.Deg2.W3Eval
