import GroupIso.MatrixGroup.AltReal.Genuine
import GroupIso.MatrixGroup.AltReal.Defs
import GroupIso.MatrixGroup.Alg.OrbitSpec
import GroupIso.MatrixGroup.AltReal.Decode

/-!
# `app:matrix-alternating-realization`: the letters of the genuine candidate

`app:matrix-alternating-realization`. For the genuine candidate `v = ε((e_0 - e_1) ⊗ f_0)`, `w = ε((e_0 - e_2) ⊗ f_0)`
(as digit vectors, `encV`):

* `mem_orbO`: the orbit of `v` is the set of coordinate differences;
* `mem_orbG`: the orbit of `(v, w)` is the set of pairs `(root j k, root j l)`, `j, k, l` distinct
  (through the diagonal embedding `dmat`, `diagHom`);
* `starC_eq`: the star of such a pair is the star `T j` of the letter `j`;
* `imgC_T`: an element `s` of `S` maps `T j` to `T (ι s j)`.
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

/-! ### Digit vectors -/

/-- The digit vector of a vector. -/
def encV {n : ℕ} (x : Vec p n) : FVec := List.ofFn fun i => [(x i).val]

theorem encV_digit {n : ℕ} (x : Vec p n) : IsDigitVec p n (encV x) := by
  refine ⟨by simp [encV], fun e he => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 he
  exact ⟨_, ZMod.val_lt _, rfl⟩

theorem decVec_encV {n : ℕ} (x : Vec p n) : (V[n] (encV x)) = x := by
  funext i
  simp [decVec, decFp, encV]

omit [Fact p.Prime] in
theorem digit_eq_of_dec {n : ℕ} {v w : FVec} (hv : IsDigitVec p n v) (hw : IsDigitVec p n w)
    (h : (V[n] v) = (V[n] w)) : v = w := by
  apply List.ext_getElem (hv.1.trans hw.1.symm)
  intro i h1 h2
  obtain ⟨c, hc, hce⟩ := hv.2 _ (List.getElem_mem h1)
  obtain ⟨c', hc', hce'⟩ := hw.2 _ (List.getElem_mem h2)
  have := congrFun h ⟨i, hv.1 ▸ h1⟩
  simp only [decVec, decFp, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2, hce, hce',
    List.headD_cons] at this
  rw [hce, hce']
  congr 1
  have := (ZMod.natCast_eq_natCast_iff' c c' p).1 this
  rwa [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc'] at this

theorem encV_dec {n : ℕ} {v : FVec} (hv : IsDigitVec p n v) : encV (V[n] v) = v :=
  digit_eq_of_dec (encV_digit _) hv (decVec_encV _)

theorem encV_injective {n : ℕ} : Function.Injective (encV (p := p) (n := n)) := fun x y h => by
  rw [← decVec_encV x, ← decVec_encV y, h]

omit [Fact p.Prime] in
theorem length_encV {n : ℕ} (x : Vec p n) : (encV x).length = n := by simp [encV]

theorem mulVecF_encV {n : ℕ} (A : FMat) (x : Vec p n) :
    mulVecF p n A (encV x) = encV ((M[n, n] A) *ᵥ x) := by
  apply digit_eq_of_dec (Alg.mulVecF_isDigit A _) (encV_digit _)
  rw [mulVecF_dec, decVec_encV, decVec_encV]

theorem vadd_encV {n : ℕ} (x y : Vec p n) : vadd p n (encV x) (encV y) = encV (x + y) := by
  apply digit_eq_of_dec _ (encV_digit _)
  · funext i
    have hp : max p 1 = p := max_eq_left (Fact.out : p.Prime).one_lt.le
    simp only [vadd, decVec, decFp]
    rw [getD_map_range n _ _ i.2, List.headD_cons, hp, ZMod.natCast_mod, Nat.cast_add]
    have h1 := congrFun (decVec_encV (p := p) x) i
    have h2 := congrFun (decVec_encV (p := p) y) i
    have h3 := congrFun (decVec_encV (p := p) (x + y)) i
    simp only [decVec, decFp] at h1 h2 h3
    rw [h3, Pi.add_apply, ← h1, ← h2]; rfl
  · refine ⟨by simp [vadd], fun e he => ?_⟩
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
    exact ⟨_, Nat.mod_lt _ (by have := (Fact.out : p.Prime).pos; omega), by
      rw [max_eq_left (Fact.out : p.Prime).one_lt.le]⟩

omit [Fact p.Prime] in
theorem decVec_append {n : ℕ} {v w : FVec} (hv : v.length = n) :
    (V[n + n] (v ++ w)) = Fin.append (V[n] v) (V[n] w) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [Fin.append_left, decVec, Fin.val_castAdd]
    rw [List.getD_append _ _ _ _ (by rw [hv]; exact i.2)]
  · simp only [Fin.append_right, decVec, Fin.val_natAdd]
    rw [List.getD_append_right _ _ _ _ (by rw [hv]; omega), hv, Nat.add_sub_cancel_left]

omit [Fact p.Prime] in
theorem digit_append {n : ℕ} {v w : FVec} (hv : IsDigitVec p n v) (hw : IsDigitVec p n w) :
    IsDigitVec p (n + n) (v ++ w) :=
  ⟨by simp [hv.1, hw.1], fun e he => by
    rcases List.mem_append.1 he with h | h
    · exact hv.2 e h
    · exact hw.2 e h⟩

omit [Fact p.Prime] in
theorem append_eq_append_iff {n : ℕ} {v w v' w' : FVec} (hv : v.length = n) (hv' : v'.length = n) :
    v ++ w = v' ++ w' ↔ v = v' ∧ w = w' := by
  constructor
  · intro h
    exact List.append_inj h (hv.trans hv'.symm)
  · rintro ⟨rfl, rfl⟩; rfl

/-! ### The diagonal embedding -/

/-- `f ⊕ f` on `F_p^{n+n}`. -/
def dlin {n : ℕ} (f : Vec p n →ₗ[ZMod p] Vec p n) : Vec p (n + n) →ₗ[ZMod p] Vec p (n + n) where
  toFun z := Fin.append (f fun i => z (Fin.castAdd n i)) (f fun i => z (Fin.natAdd n i))
  map_add' z z' := by
    rw [show (fun i => (z + z') (Fin.castAdd n i)) = (fun i => z (Fin.castAdd n i)) +
      (fun i => z' (Fin.castAdd n i)) from rfl,
      show (fun i => (z + z') (Fin.natAdd n i)) = (fun i => z (Fin.natAdd n i)) +
      (fun i => z' (Fin.natAdd n i)) from rfl, map_add, map_add]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left, Pi.add_apply]
    · simp only [Fin.append_right, Pi.add_apply]
  map_smul' c z := by
    rw [show (fun i => (c • z) (Fin.castAdd n i)) = c • (fun i => z (Fin.castAdd n i)) from rfl,
      show (fun i => (c • z) (Fin.natAdd n i)) = c • (fun i => z (Fin.natAdd n i)) from rfl,
      map_smul, map_smul]
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left, Pi.smul_apply, RingHom.id_apply]
    · simp only [Fin.append_right, Pi.smul_apply, RingHom.id_apply]

theorem dlin_append {n : ℕ} (f : Vec p n →ₗ[ZMod p] Vec p n) (x y : Vec p n) :
    dlin f (Fin.append x y) = Fin.append (f x) (f y) := by
  simp only [dlin, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Fin.append_right]

theorem dlin_comp {n : ℕ} (f g : Vec p n →ₗ[ZMod p] Vec p n) : dlin (f ∘ₗ g) = dlin f ∘ₗ dlin g := by
  apply LinearMap.ext; intro z
  simp only [dlin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Fin.append_left,
    Fin.append_right]

theorem dlin_id {n : ℕ} : dlin (LinearMap.id : Vec p n →ₗ[ZMod p] Vec p n) = LinearMap.id := by
  apply LinearMap.ext; intro z
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [dlin, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, LinearMap.id_apply]
  · simp only [dlin, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right, LinearMap.id_apply]

/-- The diagonal embedding `GL(F_p^n) → GL(F_p^{n+n})`. -/
def diagHom {n : ℕ} : GLin (ZMod p) (Vec p n) →* GLin (ZMod p) (Vec p (n + n)) where
  toFun g := ⟨dlin (g : Vec p n →ₗ[ZMod p] Vec p n), dlin ((g⁻¹ : GLin (ZMod p) (Vec p n)) :
      Vec p n →ₗ[ZMod p] Vec p n), by
    rw [Module.End.mul_eq_comp, ← dlin_comp, ← Module.End.mul_eq_comp, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Module.End.one_eq_id, dlin_id]; rfl, by
    rw [Module.End.mul_eq_comp, ← dlin_comp, ← Module.End.mul_eq_comp, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Module.End.one_eq_id, dlin_id]; rfl⟩
  map_one' := Units.ext (by simp only [Units.val_one, Module.End.one_eq_id]; exact dlin_id)
  map_mul' g h := Units.ext (by
    simp only [Units.val_mul, Module.End.mul_eq_comp]; exact dlin_comp _ _)

theorem diagHom_apply {n : ℕ} (g : GLin (ZMod p) (Vec p n)) :
    ((diagHom g : GLin (ZMod p) (Vec p (n + n))) : Vec p (n + n) →ₗ[ZMod p] Vec p (n + n)) =
      dlin (g : Vec p n →ₗ[ZMod p] Vec p n) := rfl

theorem dmat_entry {n : ℕ} (g : FMat) (i j : ℕ) (hi : i < n + n) (hj : j < n + n) :
    (M[n + n, n + n] (dmat p n g)) ⟨i, hi⟩ ⟨j, hj⟩ =
      ((if i < n then (if j < n then FpLA.entry p g i j else 0)
        else (if j < n then 0 else FpLA.entry p g (i - n) (j - n)) : ℕ) : ZMod p) := by
  simp only [decMat, dmat, decFp]
  rw [getD_map_range (n + n) _ _ hi, getD_map_range (n + n) _ _ hj, List.headD_cons]

theorem matLin_dmat {n : ℕ} (g : FMat) :
    matLin p (n + n) (dmat p n g) = dlin (matLin p n g) := by
  apply LinearMap.ext; intro z
  funext i
  rw [Alg.matLin_apply]
  simp only [mulVec, dotProduct]
  rw [Fin.sum_univ_add]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [dlin, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Alg.matLin_apply, mulVec,
      dotProduct]
    have e1 : ∀ j : Fin n, (M[n + n, n + n] (dmat p n g)) (Fin.castAdd n i) (Fin.castAdd n j) =
        (M[n, n] g) i j := fun j => by
      have := dmat_entry (p := p) (n := n) g i j (by omega) (by omega)
      simp only [i.2, j.2, ↓reduceIte] at this
      rw [show (Fin.castAdd n i : Fin (n + n)) = ⟨i, by omega⟩ from rfl,
        show (Fin.castAdd n j : Fin (n + n)) = ⟨j, by omega⟩ from rfl, this, entry_dec]
    have e2 : ∀ j : Fin n, (M[n + n, n + n] (dmat p n g)) (Fin.castAdd n i) (Fin.natAdd n j) = 0 :=
      fun j => by
        have := dmat_entry (p := p) (n := n) g i (n + j) (by omega) (by omega)
        simp only [i.2, show ¬ n + (j : ℕ) < n by omega, ↓reduceIte, Nat.cast_zero] at this
        rw [show (Fin.castAdd n i : Fin (n + n)) = ⟨i, by omega⟩ from rfl,
          show (Fin.natAdd n j : Fin (n + n)) = ⟨n + j, by omega⟩ from rfl, this]
    simp only [e1, e2, zero_mul, Finset.sum_const_zero, add_zero]
  · simp only [dlin, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right, Alg.matLin_apply, mulVec,
      dotProduct]
    have e1 : ∀ j : Fin n, (M[n + n, n + n] (dmat p n g)) (Fin.natAdd n i) (Fin.castAdd n j) = 0 :=
      fun j => by
        have := dmat_entry (p := p) (n := n) g (n + i) j (by omega) (by omega)
        simp only [show ¬ n + (i : ℕ) < n by omega, j.2, ↓reduceIte, Nat.cast_zero] at this
        rw [show (Fin.natAdd n i : Fin (n + n)) = ⟨n + i, by omega⟩ from rfl,
          show (Fin.castAdd n j : Fin (n + n)) = ⟨j, by omega⟩ from rfl, this]
    have e2 : ∀ j : Fin n, (M[n + n, n + n] (dmat p n g)) (Fin.natAdd n i) (Fin.natAdd n j) =
        (M[n, n] g) i j := fun j => by
      have := dmat_entry (p := p) (n := n) g (n + i) (n + j) (by omega) (by omega)
      simp only [show ¬ n + (i : ℕ) < n by omega, show ¬ n + (j : ℕ) < n by omega, ↓reduceIte,
        Nat.add_sub_cancel_left] at this
      rw [show (Fin.natAdd n i : Fin (n + n)) = ⟨n + i, by omega⟩ from rfl,
        show (Fin.natAdd n j : Fin (n + n)) = ⟨n + j, by omega⟩ from rfl, this, entry_dec]
    simp only [e1, e2, zero_mul, Finset.sum_const_zero, zero_add]

theorem dmat_ok {n : ℕ} {gS : List FMat} (hgS : ∀ M ∈ gS, MatOK p n M) {M : FMat} (hM : M ∈ gS) :
    MatOK p (n + n) (dmat p n M) := by
  obtain ⟨g, -, hg⟩ := Alg.gen_mem gS hgS hM
  refine ⟨⟨by simp [dmat], fun r hr => ?_⟩, ?_⟩
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    refine ⟨by simp, fun e he => ?_⟩
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
    have hp := (Fact.out : p.Prime).pos
    refine ⟨by simp, fun x hx => ?_⟩
    simp only [List.mem_singleton] at hx
    subst hx
    split_ifs <;> first | exact hp | exact Nat.mod_lt _ hp
  · have hu : IsUnit (matLin p (n + n) (dmat p n M)) := by
      rw [matLin_dmat, ← hg, ← diagHom_apply]
      exact Units.isUnit _
    rw [← Matrix.isUnit_iff_isUnit_det]
    have := hu.map (Matrix.toLinAlgEquiv' : Matrix (Fin (n + n)) (Fin (n + n)) (ZMod p) ≃ₐ[ZMod p] _).symm
    simpa [matLin, Matrix.toLinAlgEquiv'_apply] using this

theorem matGroup_dmat {n : ℕ} {gS : List FMat} (hgS : ∀ M ∈ gS, MatOK p n M) :
    matGroup p (n + n) (gS.map (dmat p n)) = (matGroup p n gS).map diagHom := by
  rw [matGroup, matGroup, MonoidHom.map_closure]
  congr 1
  ext g'
  constructor
  · rintro ⟨M', hM', he⟩
    obtain ⟨M, hM, rfl⟩ := List.mem_map.1 hM'
    obtain ⟨g, -, hg⟩ := Alg.gen_mem gS hgS hM
    refine ⟨g, ⟨M, hM, hg⟩, Units.ext ?_⟩
    rw [diagHom_apply, he, hg, matLin_dmat]
  · rintro ⟨g, ⟨M, hM, hg⟩, rfl⟩
    exact ⟨dmat p n M, List.mem_map_of_mem hM, by rw [diagHom_apply, hg, matLin_dmat]⟩

end GroupIso.W4AltDom
