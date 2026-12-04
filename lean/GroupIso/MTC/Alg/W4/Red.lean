import GroupIso.MTC.Alg.W4.Quot
import GroupIso.MTC.Alg.W4.Apply
import GroupIso.MTC.Alg.W4.Fold

/-!
# The reduction of `thm:deg1` to `prop:affine-transporter-flag`: correctness

`linear:simple-extension-solving-degree-1-quotient-tensor-module-transporter`. For a valid instance of `def:QTMT-deg1` (`QTMTInst.ValidFq 1`), with
`π : N → Q = F_q^e` the coordinates modulo `P` in the basis `cplL N P` of `N` modulo `P`
(`piQ`):

* `intertwine`: `π(L_h z) = L̄_h π(z)` for `z ∈ N`, where `L̄_h` (`Lbar`) is the matrix with
  columns `π(L_h b_l)`; `LbarHom` is the induced representation of `H` on `Q`;
* `decMat_lbarL`: the matrices listed by `deg1Red` are the `L̄_s` of the generators;
* `cocOK_redNF`: `π ∘ ĉ` is a 1-cocycle with the listed translations;
* `trans_redNF`: the transporters agree (`thm:deg1`);
* `spanVecs_rawFlagL`: the raw flag terms span `π((N ∩ Z_k) + P)` (`lem:deg1-invariant-flag`).
-/

namespace GroupIso.W4MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.FqLA Matrix

/-! ### Homomorphisms on generators -/

theorem homOnGens_unique {m : ℕ} {M : Type*} [Monoid M] {gens : List (List ℕ)} {vals : List M}
    {f f' : genGroup m gens →* M} (hf : HomOnGens gens vals f) (hf' : HomOnGens gens vals f') :
    f = f' := by
  ext ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨l, hl, hrep⟩ := hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    exact (hf j hj s hrep).trans (hf' j hj s hrep).symm
  | one => exact (map_one f).trans (map_one f').symm
  | mul a b ha hb iha ihb =>
    change f (⟨a, ha⟩ * ⟨b, hb⟩) = f' (⟨a, ha⟩ * ⟨b, hb⟩)
    rw [map_mul, map_mul, iha, ihb]
  | inv a ha iha =>
    change f (⟨a, ha⟩⁻¹) = f' (⟨a, ha⟩⁻¹)
    set g : genGroup m gens := ⟨a, ha⟩
    calc f g⁻¹ = f g⁻¹ * (f' g * f' g⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one, mul_one]
      _ = f (g⁻¹ * g) * f' g⁻¹ := by rw [← iha, ← mul_assoc, ← map_mul]
      _ = f' g⁻¹ := by rw [inv_mul_cancel, map_one, one_mul]

theorem mulVec_mem_of_map_le {K : Type*} [CommRing K] {n : ℕ} {S : Submodule K (Fin n → K)}
    {A : Matrix (Fin n) (Fin n) K} (h : S.map (Matrix.toLin' A) ≤ S) {v : Fin n → K}
    (hv : v ∈ S) : A *ᵥ v ∈ S := by
  have := h (Submodule.mem_map_of_mem hv)
  rwa [Matrix.toLin'_apply] at this

/-! ### The coordinates modulo `P` -/

variable (x : QTMTInst)

/-- The basis of `N` modulo `P`. -/
abbrev cpQ : List FVec := cplL x.field x.D x.N x.P

/-- The basis of `P`. -/
abbrev bPQ : List FVec := spanBasis x.field x.D x.P

/-- The dimension of `Q = N/P`. -/
abbrev eQ : ℕ := (cpQ x).length

/-- The basis of `N` modulo `P`, decoded. -/
noncomputable abbrev b1Q : Fin (eQ x) → Fin x.D → x.field.K := lbOf x.field x.D (cpQ x)

/-- The basis of `P`, decoded. -/
noncomputable abbrev b2Q : Fin (bPQ x).length → Fin x.D → x.field.K := lbOf x.field x.D (bPQ x)

/-- The coordinates `π : N → Q`. -/
noncomputable def piQ (v : Fin x.D → x.field.K) : Fin (eQ x) → x.field.K := lam (b1Q x) (b2Q x) v

/-- The coordinates of a listed vector. -/
def lamQx (v : FVec) : FVec := lamQ x.field x.D (cpQ x) (bPQ x) v

variable {x}

section Coords

variable (hF : x.field.Valid) (hPN : x.Psp x.field.dec ≤ x.Nsp x.field.dec)
include hF

theorem indepQ : Indep (b1Q x) (b2Q x) := indep_cplL x.D x.N x.P hF

include hPN in
theorem UlayQ : Ulay (b1Q x) (b2Q x) = x.Nsp x.field.dec := by
  rw [Ulay_cplL x.D x.N x.P hF]
  exact sup_eq_left.2 hPN

theorem WlayQ : Wlay (b2Q x) = x.Psp x.field.dec := Wlay_cplL x.D x.P hF

include hPN

theorem mem_UlayQ {v : Fin x.D → x.field.K} (hv : v ∈ x.Nsp x.field.dec) : v ∈ Ulay (b1Q x) (b2Q x) := by
  rwa [UlayQ hF hPN]

theorem b1Q_mem (l : Fin (eQ x)) : b1Q x l ∈ x.Nsp x.field.dec := by
  rw [← UlayQ hF hPN]
  exact (le_sup_left : Submodule.span _ (Set.range (b1Q x)) ≤ _) (Submodule.subset_span ⟨l, rfl⟩)

theorem vec_memN (a : Fin (eQ x) → x.field.K) : vec (b1Q x) a ∈ x.Nsp x.field.dec := by
  rw [← UlayQ hF hPN]; exact vec_mem a

theorem decVec_lamQx {v : FVec} (hv : decVec x.field.dec x.D v ∈ x.Nsp x.field.dec) :
    decVec x.field.dec (eQ x) (lamQx x v) = piQ x (decVec x.field.dec x.D v) ∧
      Reduced x.field (eQ x) (lamQx x v) :=
  decVec_lamL x.D hF _ _ (indepQ hF) (mem_UlayQ hF hPN hv)

theorem piQ_add {v w : Fin x.D → x.field.K} (hv : v ∈ x.Nsp x.field.dec)
    (hw : w ∈ x.Nsp x.field.dec) : piQ x (v + w) = piQ x v + piQ x w :=
  lam_add (indepQ hF) (mem_UlayQ hF hPN hv) (mem_UlayQ hF hPN hw)

theorem piQ_eq_iff {v w : Fin x.D → x.field.K} (hv : v ∈ x.Nsp x.field.dec)
    (hw : w ∈ x.Nsp x.field.dec) : piQ x v = piQ x w ↔ v - w ∈ x.Psp x.field.dec := by
  rw [piQ, piQ, lam_eq_iff (indepQ hF) (mem_UlayQ hF hPN hv) (mem_UlayQ hF hPN hw), WlayQ hF]

omit hPN in
theorem piQ_vec (a : Fin (eQ x) → x.field.K) : piQ x (vec (b1Q x) a) = a :=
  lam_vec (indepQ hF) a

omit hF hPN in
theorem b1Q_eq_vec (l : Fin (eQ x)) : b1Q x l = vec (b1Q x) (Pi.single l 1) := by
  simp [GroupIso.MTC.Alg.vec, Pi.single_apply]

end Coords

/-! ### The induced representation on `Q` -/

section Rep

variable (ρ : (i : ℕ) → x.H →* Matrix (Fin (x.d i)) (Fin (x.d i)) x.field.K)

/-- The matrix of `L_h` on `Q`: its column `l` is `π(L_h b_l)`. -/
noncomputable def Lbar (h : x.H) : Matrix (Fin (eQ x)) (Fin (eQ x)) x.field.K :=
  Matrix.of fun i l => piQ x (x.L ρ h *ᵥ b1Q x l) i

variable {ρ}

theorem L_mul (hF : x.field.Valid) (g h : x.H) : x.L ρ (g * h) = x.L ρ g * x.L ρ h := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have : CharP x.field.K x.field.p :=
    charP_of_injective_algebraMap (algebraMap (ZMod x.field.p) x.field.K).injective _
  simp only [QTMTInst.L, map_mul]
  exact shapeMat_mul _ _ _

theorem L_one (hF : x.field.Valid) : x.L ρ 1 = 1 := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have : CharP x.field.K x.field.p :=
    charP_of_injective_algebraMap (algebraMap (ZMod x.field.p) x.field.K).injective _
  simp only [QTMTInst.L, map_one]
  exact shapeMat_one _

variable (hF : x.field.Valid) (V : x.ValidOver x.field.dec 1) (hρ : x.RepOK x.field.dec ρ)
include hF V hρ

omit hF in
theorem L_memN (h : x.H) {v : Fin x.D → x.field.K} (hv : v ∈ x.Nsp x.field.dec) :
    x.L ρ h *ᵥ v ∈ x.Nsp x.field.dec :=
  mulVec_mem_of_map_le (V.invariant ρ hρ h).1 hv

omit hF in
theorem L_memP (h : x.H) {v : Fin x.D → x.field.K} (hv : v ∈ x.Psp x.field.dec) :
    x.L ρ h *ᵥ v ∈ x.Psp x.field.dec :=
  mulVec_mem_of_map_le (V.invariant ρ hρ h).2 hv

/-- **Intertwining.** `π(L_h z) = L̄_h π(z)` for `z ∈ N`. -/
theorem intertwine (h : x.H) {v : Fin x.D → x.field.K} (hv : v ∈ x.Nsp x.field.dec) :
    piQ x (x.L ρ h *ᵥ v) = Lbar ρ h *ᵥ piQ x v := by
  have hPN := V.P_le_N
  have hI := indepQ hF (x := x)
  set a := piQ x v
  have h1 : v - vec (b1Q x) a ∈ x.Psp x.field.dec := by
    rw [← WlayQ hF]; exact sub_vec_lam_mem (mem_UlayQ hF hPN hv)
  have h2 : x.L ρ h *ᵥ v - x.L ρ h *ᵥ vec (b1Q x) a ∈ x.Psp x.field.dec := by
    rw [← mulVec_sub]; exact L_memP V hρ h h1
  rw [(piQ_eq_iff hF hPN (L_memN V hρ h hv) (L_memN V hρ h (vec_memN hF hPN a))).2 h2]
  have e : x.L ρ h *ᵥ vec (b1Q x) a = ∑ l, a l • (x.L ρ h *ᵥ b1Q x l) := by
    simp only [GroupIso.MTC.Alg.vec, mulVec_sum, mulVec_smul]
  rw [e, piQ, lam_sum_smul hI _ _ _ fun l => mem_UlayQ hF hPN (L_memN V hρ h (b1Q_mem hF hPN l))]
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Lbar, of_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_comm]
  rfl

/-- The induced representation `h ↦ L̄_h` of `H` on `Q`. -/
noncomputable def LbarHom : x.H →* Matrix (Fin (eQ x)) (Fin (eQ x)) x.field.K where
  toFun := Lbar ρ
  map_one' := by
    ext i l
    show piQ x (x.L ρ 1 *ᵥ b1Q x l) i = (1 : Matrix (Fin (eQ x)) (Fin (eQ x)) x.field.K) i l
    rw [L_one hF, one_mulVec, b1Q_eq_vec, piQ_vec hF, Pi.single_apply, Matrix.one_apply]
  map_mul' g h := by
    ext i l
    show piQ x (x.L ρ (g * h) *ᵥ b1Q x l) i = (Lbar ρ g * Lbar ρ h) i l
    rw [L_mul hF, ← mulVec_mulVec, intertwine hF V hρ g (L_memN V hρ h (b1Q_mem hF V.P_le_N l))]
    simp only [mulVec, dotProduct]
    rfl

theorem LbarHom_apply (h : x.H) : LbarHom hF V hρ h = Lbar ρ h := rfl

end Rep

/-! ### The reduced instance in normal form -/

variable (x) in
/-- `deg1Red x` with `dimL` replaced by `D` (`deg1Red_eq_redNF`). -/
def redNF : ATInst :=
  ⟨x.field, x.m, x.gens, eQ x, x.reps.map (lbarL x.field x.dims (shapeT x.shape) (cpQ x) (bPQ x)),
    (List.range x.gens.length).map fun j => lamQx x (x.c.getD j []),
    flagL x.field x.dims (shapeT x.shape) x.N (cpQ x) (bPQ x), lamQx x x.x, lamQx x x.y,
    sumL x.dims, x.budget⟩

theorem deg1Red_eq_redNF (hD : dimL x.dims (shapeT x.shape) = x.D) : deg1Red x = redNF x := by
  unfold deg1Red redNF lamQx
  rw [hD]

theorem degree_le_one (V : x.ValidOver x.field.dec 1) : ∀ c ∈ x.shape, c.length ≤ 1 :=
  fun _ hc => (TensorShape.length_le_degree hc).trans V.degree

theorem dimL_eqD (V : x.ValidOver x.field.dec 1) : dimL x.dims (shapeT x.shape) = x.D :=
  dimL_eq x.dims x.shape (degree_le_one V)

section Spec

variable {ρ : (i : ℕ) → x.H →* Matrix (Fin (x.d i)) (Fin (x.d i)) x.field.K}
  (hF : x.field.Valid) (V : x.ValidOver x.field.dec 1) (hρ : x.RepOK x.field.dec ρ)
include hF V hρ

omit hF in
theorem decMat_rep {j : ℕ} (hj : j < x.gens.length) {σ : Equiv.Perm (Fin x.m)}
    (hσ : PermRep x.m x.gens[j] σ) (i : ℕ) :
    decMat x.field.dec (dd x.dims i) (dd x.dims i) ((x.reps.getD j []).getD i []) =
      ρ i ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
  by_cases hi : i < x.dims.length
  · have h := hρ i hi j hj σ hσ
    have hj' : j < x.reps.length := by rw [V.reps_len]; exact hj
    rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map] at h
    rw [List.getD_eq_getElem _ _ hj']
    exact h.symm
  · ext a
    have h0 : dd x.dims i = 0 := List.getD_eq_default _ _ (Nat.le_of_not_lt hi)
    have := a.2
    omega

/-- The listed matrices of the reduced instance are the `L̄_s` of the generators. -/
theorem decMat_lbarL {j : ℕ} (hj : j < x.gens.length) {σ : Equiv.Perm (Fin x.m)}
    (hσ : PermRep x.m x.gens[j] σ) :
    decMat x.field.dec (eQ x) (eQ x)
        (lbarL x.field x.dims (shapeT x.shape) (cpQ x) (bPQ x) (x.reps.getD j [])) =
      Lbar ρ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ ∧
    WellFormedMat x.field.p x.field.deg (eQ x) (eQ x)
      (lbarL x.field x.dims (shapeT x.shape) (cpQ x) (bPQ x) (x.reps.getD j [])) := by
  set g : x.H := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩
  have hPN := V.P_le_N
  have happ : ∀ l : Fin (eQ x), decVec x.field.dec x.D
      (applyL x.field x.dims (shapeT x.shape) (x.reps.getD j []) ((cpQ x).getD l [])) =
        x.L ρ g *ᵥ b1Q x l := by
    intro l
    have h := decVec_applyL x.dims (x.reps.getD j []) (fun i => ρ i g) hF
      (decMat_rep V hρ hj hσ) (fun i => (Group.isUnit g).map (ρ i)) x.shape
      (degree_le_one V) ((cpQ x).getD l [])
    rw [List.getD_eq_getElem _ _ l.2] at h ⊢
    exact h
  have hmem : ∀ l : Fin (eQ x), decVec x.field.dec x.D
      (applyL x.field x.dims (shapeT x.shape) (x.reps.getD j []) ((cpQ x).getD l [])) ∈
        x.Nsp x.field.dec := fun l => by
    rw [happ]; exact L_memN V hρ g (b1Q_mem hF hPN l)
  have hcol : ∀ l : Fin (eQ x), (((List.range (eQ x)).map fun l =>
      lamQ x.field (dimL x.dims (shapeT x.shape)) (cpQ x) (bPQ x)
        (applyL x.field x.dims (shapeT x.shape) (x.reps.getD j []) ((cpQ x).getD l []))).getD l [])
      = lamQx x (applyL x.field x.dims (shapeT x.shape) (x.reps.getD j []) ((cpQ x).getD l [])) := by
    intro l
    rw [getD_map_range _ _ _ l.2, dimL_eqD V]
    rfl
  constructor
  · ext i l
    simp only [lbarL, decMat, colsToMat]
    rw [getD_getD_map_range _ _ _ _ i.2 (by simp), entry, hcol l]
    have h := congrFun (decVec_lamQx hF hPN (hmem l)).1 i
    simp only [decVec] at h
    rw [h, happ]
    rfl
  · refine ⟨by simp [lbarL, colsToMat], fun r hr => ?_⟩
    simp only [lbarL, colsToMat, List.mem_map, List.mem_range] at hr
    obtain ⟨i, hi, rfl⟩ := hr
    refine ⟨by simp, fun e he => ?_⟩
    simp only [List.mem_map, List.mem_range, List.length_map, List.length_range] at he
    obtain ⟨l, hl, rfl⟩ := he
    rw [entry, hcol ⟨l, hl⟩]
    have hred := (decVec_lamQx hF hPN (hmem ⟨l, hl⟩)).2
    have hi' : i < (lamQx x (applyL x.field x.dims (shapeT x.shape) (x.reps.getD j [])
        ((cpQ x).getD l []))).length := by rw [hred.1]; exact hi
    rw [List.getD_eq_getElem _ _ hi']
    exact hred.2 _ (List.getElem_mem hi')

theorem linOK_redNF : (redNF x).LinOK x.field.dec (LbarHom hF V hρ) := by
  intro j hj σ hσ
  have hj' : j < x.reps.length := by rw [V.reps_len]; exact hj
  show Lbar ρ _ = ((x.reps.map (lbarL x.field x.dims (shapeT x.shape) (cpQ x) (bPQ x))).map
    (decMat x.field.dec (eQ x) (eQ x))).getD j 1
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map, List.getElem_map,
    ← List.getD_eq_getElem _ [] hj']
  exact ((decMat_lbarL hF V hρ hj hσ).1).symm

theorem eq_LbarHom {L : (redNF x).H →* Matrix (Fin (redNF x).D) (Fin (redNF x).D) x.field.K}
    (hL : (redNF x).LinOK x.field.dec L) : L = LbarHom hF V hρ :=
  homOnGens_unique hL (linOK_redNF hF V hρ)

variable {ch : x.H → Fin x.D → x.field.K} (hch : x.CocycleOK x.field.dec ρ ch)
include hch

omit hF hρ in
theorem c_mem {j : ℕ} (hj : j < x.gens.length) :
    decVec x.field.dec x.D (x.c.getD j []) ∈ x.Nsp x.field.dec := by
  obtain ⟨σ, hσ⟩ := V.perms _ (List.getElem_mem hj)
  have h1 := hch.2.2 j hj σ hσ
  have h2 := hch.1 ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩
  have := sub_mem h2 (V.P_le_N h1)
  rwa [sub_sub_cancel] at this

/-- **The cocycle.** `π ∘ ĉ` is a 1-cocycle for `L̄` with the listed translations. -/
theorem cocOK_redNF : (redNF x).CocOK x.field.dec (LbarHom hF V hρ) (fun h => piQ x (ch h)) := by
  have hPN := V.P_le_N
  refine ⟨fun (g h : x.H) => ?_, fun j (hj : j < x.gens.length) (σ : Equiv.Perm (Fin x.m))
    (hσ : PermRep x.m x.gens[j] σ) => ?_⟩
  · show piQ x (ch (g * h)) = piQ x (ch g) + Lbar ρ g *ᵥ piQ x (ch h)
    have hgh := hch.2.1 g h
    have hm : ch g + x.L ρ g *ᵥ ch h ∈ x.Nsp x.field.dec :=
      add_mem (hch.1 g) (L_memN V hρ g (hch.1 h))
    rw [(piQ_eq_iff hF hPN (hch.1 _) hm).2 hgh, piQ_add hF hPN (hch.1 g) (L_memN V hρ g (hch.1 h)),
      intertwine hF V hρ g (hch.1 h)]
  · show piQ x (ch _) = decVec x.field.dec (eQ x)
      (((List.range x.gens.length).map fun j => lamQx x (x.c.getD j [])).getD j [])
    rw [getD_map_range _ _ _ hj, (decVec_lamQx hF hPN (c_mem V hch hj)).1]
    exact (piQ_eq_iff hF hPN (hch.1 _) (c_mem V hch hj)).2 (hch.2.2 j hj σ hσ)

/-- **The transporters agree** (`thm:deg1`). -/
theorem trans_redNF :
    (redNF x).Trans x.field.dec (LbarHom hF V hρ) (fun h => piQ x (ch h)) =
      x.Trans x.field.dec ρ ch := by
  have hPN := V.P_le_N
  have hx := (decVec_lamQx hF hPN V.x_mem).1
  have hy := (decVec_lamQx hF hPN V.y_mem).1
  ext σ
  show (∃ h : x.H, h.1 = σ ∧ Lbar ρ h *ᵥ decVec x.field.dec (eQ x) (lamQx x x.x) +
      piQ x (ch h) = decVec x.field.dec (eQ x) (lamQx x x.y)) ↔ _
  refine exists_congr fun h => and_congr_right fun _ => ?_
  have hLx := L_memN V hρ h V.x_mem
  rw [hx, hy, ← intertwine hF V hρ h V.x_mem, ← piQ_add hF hPN hLx (hch.1 h),
    piQ_eq_iff hF hPN (add_mem hLx (hch.1 h)) V.y_mem]

end Spec

end GroupIso.W4MTC
