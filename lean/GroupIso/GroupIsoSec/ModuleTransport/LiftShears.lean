import GroupIso.GroupIsoSec.ModuleTransport.LiftOne
import GroupIso.GroupIsoSec.ModuleTransport.LiftCoset

/-!
# The shears: the kernel of the map to triples

`group:lifting-the-triples`, in the proof of `group:module-transport`: "The kernel of the map to triples
consists of the shears with `u = v = 1`, `g = 1`, and `t ∈ Hom_Q(V, U)`. A basis of this space
gives the remaining generators of the full source stabilizer."

In the adapted basis `P`, put `X_r = P⁻¹ θ(q_r) P`. The maps `Y` with `Y X_r = X_r Y` on the
generators and with nonzero entries only in the upper right block (`F Y E = Y` for the diagonal
projections `F = diag(1_s, 0)`, `E = diag(0, 1_{a-s})`) are the matrices `[[0, b], [0, 0]]` with
`b ∈ Hom_Q(V, U)`. `crossBasis` gives a basis of them, and the shears are `P (1 + Y) P⁻¹`
(`shearsCore`). Since `Y Y' = 0` for any two such maps, `1 + Y` is invertible and the shears
generate every `P (1 + Y) P⁻¹` (`shear_mem_closure`), which is every element of the source
stabilizer with trivial diagonal blocks over `g = 1`.
-/

namespace GroupIso.GroupIsoSec.ModAlg3

open GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.ModAlg2 Matrix Turing.MultiTapeTM
  GroupIso.CayleyTable

/-! ### The algorithm -/

/-- The projection `diag(1_s, 0)` onto the first `s` coordinates, `a × a`. -/
def eUL (a s : ℕ) : FMat :=
  (List.range a).map fun i => (List.range a).map fun j =>
    if i = j then (if i < s then [1] else [0]) else [0]

/-- The projection `diag(0, 1_{a-s})` onto the last `a - s` coordinates. -/
def eLR (a s : ℕ) : FMat :=
  (List.range a).map fun i => (List.range a).map fun j =>
    if i = j then (if i < s then [0] else [1]) else [0]

/-- The generator matrices in the adapted basis, `P⁻¹ T P`. -/
def conjXs (p a : ℕ) (θs : List FMat) (P : FMat) : List FMat :=
  θs.map fun T => matMulF p a (matMulF p a (invL p a P) T) P

/-- The shear `P (1 + Y) P⁻¹` of an `a²`-vector `Y`, in normal form. -/
def shearMat (p a : ℕ) (P : FMat) (b : FVec) : FMat :=
  normM p a (matMulF p a (matMulF p a P (matAddF p a (idMatL a) (vecToMat a b))) (invL p a P))

/-- **The shears** (`group:lifting-the-triples`), for a basis of `Hom_Q(V, U)` given by `crossBasis`. -/
def shearsCore (p a s : ℕ) (θs : List FMat) (P : FMat) : List FMat :=
  (crossBasis p a (conjXs p a θs P) (conjXs p a θs P) (eLR a s) (eUL a s)).map (shearMat p a P)

/-- The algorithm of `shears_step`. -/
def shearsL (x : ModuleCompatInst × (SocleOut × SocleOut)) : List FMat :=
  shearsCore x.1.base.p x.1.a x.2.1.s x.1.θ x.2.1.P

/-! ### Matrices supported on the upper right block -/

section Support

variable {K : Type*} [Field K] {a s : ℕ}

/-- The entries outside the upper right block vanish. -/
def URonly (s : ℕ) (Y : Matrix (Fin a) (Fin a) K) : Prop :=
  ∀ i j : Fin a, ¬ ((i : ℕ) < s ∧ s ≤ (j : ℕ)) → Y i j = 0

theorem URonly.mul_eq_zero {Y Y' : Matrix (Fin a) (Fin a) K} (hY : URonly s Y)
    (hY' : URonly s Y') : Y * Y' = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : s ≤ (k : ℕ)
  · rw [hY' k j (fun h => by omega), mul_zero]
  · rw [hY i k (fun h => hk h.2), zero_mul]

theorem URonly.add {Y Y' : Matrix (Fin a) (Fin a) K} (hY : URonly s Y) (hY' : URonly s Y') :
    URonly s (Y + Y') := fun i j h => by
  rw [Matrix.add_apply, hY i j h, hY' i j h, add_zero]

theorem URonly.smul {Y : Matrix (Fin a) (Fin a) K} (hY : URonly s Y) (c : K) :
    URonly s (c • Y) := fun i j h => by
  rw [Matrix.smul_apply, hY i j h, smul_zero]

/-- A matrix with trivial diagonal blocks and vanishing lower left block is `1 + Y` with `Y`
supported on the upper right block. -/
theorem uronly_sub_one (hs : s ≤ a) {W : Matrix (Fin a) (Fin a) K} (hW : LowerZero s W)
    (hU : upperLeft s W = 1) (hV : lowerRight s W = 1) : URonly s (W - 1) := by
  intro i j hij
  rw [Matrix.sub_apply]
  by_cases hi : (i : ℕ) < s
  · have hj : (j : ℕ) < s := by omega
    have := congrFun (congrFun hU ⟨i, hi⟩) ⟨j, hj⟩
    rw [upperLeft_apply hs] at this
    simp only [Matrix.one_apply, Fin.ext_iff, Fin.eta] at this ⊢
    rw [this, sub_self]
  · by_cases hj : (j : ℕ) < s
    · rw [hW i j (by omega) hj, Matrix.one_apply, ite_eq_right (fun h => by
        rw [h] at hi; exact hi hj), sub_zero]
    · have := congrFun (congrFun hV ⟨i - s, by omega⟩) ⟨j - s, by omega⟩
      simp only [lowerRight, Matrix.one_apply, Fin.ext_iff] at this ⊢
      have hi' : (⟨s + (i - s), by omega⟩ : Fin a) = i := Fin.ext (by simp only; omega)
      have hj' : (⟨s + (j - s), by omega⟩ : Fin a) = j := Fin.ext (by simp only; omega)
      rw [hi', hj'] at this
      rw [this]
      by_cases h : (i : ℕ) = j
      · rw [ite_eq_left (by omega : (i : ℕ) - s = j - s), ite_eq_left h, sub_self]
      · rw [ite_eq_right (by omega : ¬ (i : ℕ) - s = j - s), ite_eq_right h, sub_self]

/-- `(1 + Y)^n = 1 + n Y` when `Y² = 0`. -/
theorem one_add_pow_of_sq {Y : Matrix (Fin a) (Fin a) K} (hY : Y * Y = 0) (n : ℕ) :
    (1 + Y) ^ n = 1 + n • Y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, add_mul, one_mul, mul_add, mul_one, smul_mul_assoc, hY, smul_zero,
      add_zero, succ_nsmul]
    abel

/-- Conjugation commutes with powers. -/
theorem conj_pow_mat {P A : Matrix (Fin a) (Fin a) K} (hP : IsUnit P) (n : ℕ) :
    (P * A * P⁻¹) ^ n = P * A ^ n * P⁻¹ := by
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  induction n with
  | zero => simp [Matrix.mul_nonsing_inv _ hd]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ P⁻¹ P, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]

/-- `1 + Y` is invertible when `Y² = 0`. -/
theorem isUnit_one_add_of_sq {Y : Matrix (Fin a) (Fin a) K} (hY : Y * Y = 0) : IsUnit (1 + Y) :=
  ⟨⟨1 + Y, 1 - Y, by rw [add_mul, one_mul, mul_sub, mul_one, hY]; abel,
    by rw [sub_mul, one_mul, mul_add, mul_one, hY]; abel⟩, rfl⟩

end Support

/-! ### Decoding the projections -/

section Decode

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

theorem eUL_dec (a s : ℕ) :
    (M[a] (eUL a s)) = Matrix.diagonal fun i : Fin a => if (i : ℕ) < s then 1 else 0 := by
  ext i j
  simp only [decMat_apply, eUL, Matrix.diagonal_apply]
  rw [velt_mat a _ i.2 j.2]
  by_cases h : (i : ℕ) = j
  · rw [ite_eq_left h, ite_eq_left (Fin.ext h)]
    by_cases hs : (i : ℕ) < s <;> simp [hs]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (congrArg Fin.val h'))]
    simp

theorem eLR_dec (a s : ℕ) :
    (M[a] (eLR a s)) = Matrix.diagonal fun i : Fin a => if (i : ℕ) < s then 0 else 1 := by
  ext i j
  simp only [decMat_apply, eLR, Matrix.diagonal_apply]
  rw [velt_mat a _ i.2 j.2]
  by_cases h : (i : ℕ) = j
  · rw [ite_eq_left h, ite_eq_left (Fin.ext h)]
    by_cases hs : (i : ℕ) < s <;> simp [hs]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (congrArg Fin.val h'))]
    simp

/-- `F Y E = Y` exactly for the matrices supported on the upper right block. -/
theorem proj_eq_iff (a s : ℕ) (Y : Matrix (Fin a) (Fin a) (ZMod p)) :
    (M[a] (eUL a s)) * Y * (M[a] (eLR a s)) = Y ↔ URonly s Y := by
  rw [eUL_dec, eLR_dec]
  constructor
  · intro h i j hij
    have := congrFun (congrFun h i) j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    rw [← this]
    by_cases hi : (i : ℕ) < s
    · rw [ite_eq_left hi, ite_eq_left (by omega : (j : ℕ) < s)]
      simp
    · simp [hi]
  · intro h
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : (i : ℕ) < s ∧ s ≤ (j : ℕ)
    · simp [hij.1, show ¬ (j : ℕ) < s by omega]
    · rw [h i j hij]
      simp

theorem unvecM_add {a : ℕ} (y z : Fin (a * a) → ZMod p) : unvecM (y + z) = unvecM y + unvecM z :=
  rfl

theorem unvecM_smul {a : ℕ} (c : ZMod p) (y : Fin (a * a) → ZMod p) :
    unvecM (c • y) = c • unvecM y := rfl

theorem unvecM_zero {a : ℕ} : unvecM (0 : Fin (a * a) → ZMod p) = 0 := rfl

end Decode

/-! ### Correctness -/

section Correct

variable {I : ModuleCompatInst} [Fact I.base.p.Prime] {hQ : IsGroupTable I.base.Q}
  {θ : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

/-- The shear unit of a basis vector (the identity if the matrix is not invertible). -/
noncomputable def shearUnit (P : FMat) (b : FVec) : GL (Fin I.a) (ZMod I.base.p) :=
  if h : IsUnit (decMat (decFp I.base.p) I.a I.a (shearMat I.base.p I.a P b)) then h.unit else 1

omit [Fact I.base.p.Prime] in
theorem beta_one_apply (hg : (1 : Equiv.Perm (Fin I.base.m)) ∈ I.base.Γ)
    (q : letI := hQ.group; TableGroup I.base.Q) : β ⟨1, hg⟩ q = q := by
  have : (⟨1, hg⟩ : I.base.Γ) = 1 := rfl
  rw [this, map_one]
  rfl

theorem mem_srcStab_one_iff (X : GL (Fin I.a) (ZMod I.base.p)) :
    ((X, 1) : I.X) ∈ srcStab I hQ θ β ↔ letI := hQ.group; ∀ q, X.val * θ q = θ q * X.val := by
  constructor
  · rintro ⟨hg, hc⟩ q
    have := hc q
    rwa [beta_one_apply] at this
  · intro h
    exact ⟨I.base.Γ.one_mem, fun q => by rw [beta_one_apply]; exact h q⟩

local notation "V[" n "] " v => decVec (decFp I.base.p) n v
local notation "M[" n "] " A => decMat (decFp I.base.p) n n A

theorem shearMat_dec {P : FMat} (hP : IsUnit (M[I.a] P)) (b : FVec) :
    (M[I.a] (shearMat I.base.p I.a P b)) = (M[I.a] P) * (1 + unvecM (V[I.a * I.a] b)) * (M[I.a] P)⁻¹ := by
  rw [shearMat, normM_dec, matMulF_dec, matMulF_dec, matAddF_dec, idMatL_dec, vecToMat_dec',
    (invL_dec _ P hP).1]

theorem shearUnit_val {P : FMat} (hP : IsUnit (M[I.a] P)) {s : ℕ} {b : FVec}
    (hY : URonly s (unvecM (V[I.a * I.a] b))) :
    (shearUnit (I := I) P b).val = (M[I.a] P) * (1 + unvecM (V[I.a * I.a] b)) * (M[I.a] P)⁻¹ := by
  have hu : IsUnit (M[I.a] (shearMat I.base.p I.a P b)) := by
    rw [shearMat_dec hP]
    exact (hP.mul (isUnit_one_add_of_sq (hY.mul_eq_zero hY))).mul (Matrix.isUnit_nonsing_inv_iff.2 hP)
  rw [shearUnit, dite_eq_left hu, IsUnit.unit_spec, shearMat_dec hP]

/-- **The shears generate every `P (1 + Y) P⁻¹`** with `Y` in the span of the listed vectors,
when these are supported on the upper right block. -/
theorem shear_mem_closure {P : FMat} (hP : IsUnit (M[I.a] P)) {s : ℕ} {bs : List FVec}
    (hur : ∀ b ∈ bs, URonly s (unvecM (V[I.a * I.a] b)))
    {z : Fin (I.a * I.a) → ZMod I.base.p} (hz : z ∈ spanVecs (decFp I.base.p) (I.a * I.a) bs) :
    ∃ g ∈ Subgroup.closure {x | x ∈ (bs.map (shearUnit (I := I) P)).map fun X => ((X, 1) : I.X)},
      g.1.val = (M[I.a] P) * (1 + unvecM z) * (M[I.a] P)⁻¹ ∧ g.2 = 1 := by
  have hd : IsUnit (M[I.a] P).det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  set S := Subgroup.closure {x | x ∈ (bs.map (shearUnit (I := I) P)).map fun X => ((X, 1) : I.X)}
  have hspan : ∀ x ∈ spanVecs (decFp I.base.p) (I.a * I.a) bs, URonly s (unvecM x) := by
    intro x hx
    refine Submodule.span_induction (p := fun x _ => URonly s (unvecM x)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨b, hb, rfl⟩
      exact hur b hb
    · intro i j _
      rfl
    · intro x y _ _ hx hy
      rw [unvecM_add]
      exact hx.add hy
    · intro c x _ hx
      rw [unvecM_smul]
      exact hx.smul c
  refine Submodule.span_induction (p := fun x _ => ∃ g ∈ S,
    g.1.val = (M[I.a] P) * (1 + unvecM x) * (M[I.a] P)⁻¹ ∧ g.2 = 1) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨b, hb, rfl⟩
    refine ⟨(shearUnit P b, 1), Subgroup.subset_closure
      (List.mem_map.2 ⟨_, List.mem_map.2 ⟨b, hb, rfl⟩, rfl⟩), shearUnit_val hP (hur b hb), rfl⟩
  · refine ⟨1, S.one_mem, ?_, rfl⟩
    rw [unvecM_zero, add_zero, Matrix.mul_one, Matrix.mul_nonsing_inv _ hd]
    rfl
  · rintro x y hx hy ⟨g, hg, hg1, hg2⟩ ⟨h, hh, hh1, hh2⟩
    refine ⟨g * h, S.mul_mem hg hh, ?_, by rw [Prod.snd_mul, hg2, hh2, mul_one]⟩
    have hXY : unvecM x * unvecM y = 0 := (hspan x hx).mul_eq_zero (hspan y hy)
    have e : (1 + unvecM x) * (1 + unvecM y) = 1 + unvecM (x + y) := by
      rw [unvecM_add, add_mul, one_mul, mul_add, mul_one, hXY, add_zero]
      abel
    rw [Prod.fst_mul, Units.val_mul, hg1, hh1, ← e]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (M[I.a] P)⁻¹ (M[I.a] P), Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  · rintro c x hx ⟨g, hg, hg1, hg2⟩
    refine ⟨g ^ c.val, S.pow_mem hg _, ?_, by rw [Prod.pow_snd, hg2, one_pow]⟩
    rw [Prod.pow_fst, Units.val_pow_eq_pow_val, hg1, conj_pow_mat hP,
      one_add_pow_of_sq ((hspan x hx).mul_eq_zero (hspan x hx)), unvecM_smul,
      ← Nat.cast_smul_eq_nsmul (ZMod I.base.p), ZMod.natCast_zmod_val]

end Correct

/-! ### Polynomial time and size -/

section PolyTime

/-- The kernel has at most as many vectors as unknowns. -/
theorem length_kernel_le (p n m : ℕ) (A : FMat) : (FpLA.kernel p n m A).length ≤ m := by
  have key : ∀ (vs : List (List ℕ)) (st : FpLA.Basis × List (List ℕ)),
      (vs.foldl (FpLA.elimStep p n) st).2.length ≤ st.2.length + vs.length := by
    intro vs
    induction vs with
    | nil => intro st; simp
    | cons v vs ih =>
      intro st
      simp only [List.foldl_cons, List.length_cons]
      refine (ih _).trans ?_
      unfold FpLA.elimStep
      dsimp only
      split_ifs
      · simp
      · simp only [List.length_append, List.length_singleton]; omega
  have := key ((List.range m).map (FpLA.augCol p n m A)) ([], [])
  simpa [FpLA.kernel, FpLA.elimCols, FpLA.elim] using this

theorem shearsCore_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List FMat × FMat => shearsCore x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encPair (encList encFMat) encFMat))
    (encList encFMat) := by
  unfold shearsCore shearMat conjXs eUL eLR
  polytime

theorem shearsL_polyTime : ComputableInPolyTime shearsL
    (encPair ModuleCompatInst.enc SocleOut.encPair') (encList encFMat) := by
  let E := encPair ModuleCompatInst.enc SocleOut.encPair'
  have hI : ComputableInPolyTime (fun x : ModuleCompatInst × (SocleOut × SocleOut) => x.1) E
      ModuleCompatInst.enc := ComputableInPolyTime.fst _ _
  have hd1 : ComputableInPolyTime (fun x : ModuleCompatInst × (SocleOut × SocleOut) => x.2.1) E
      SocleOut.enc := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have h1 := (mc_p_polyTime.comp hI).prod ((mc_a_polyTime.comp hI).prod (so_s_polyTime.comp hd1))
  have h2 := (mc_θ_polyTime.comp hI).prod (so_P_polyTime.comp hd1)
  exact shearsCore_polyTime.comp (g := fun x : ModuleCompatInst × (SocleOut × SocleOut) =>
    ((x.1.base.p, x.1.a, x.2.1.s), x.1.θ, x.2.1.P)) (h1.prod h2)

theorem shearsL_size : ∃ c k, ∀ x, (encList encFMat (shearsL x)).length ≤
    c * ((ModuleCompatInst.enc x.1).length + 1) ^ k := by
  let N := fun x : ModuleCompatInst × (SocleOut × SocleOut) => (ModuleCompatInst.enc x.1).length
  have hp : PolyBounded N fun x => x.1.base.p :=
    PolyBounded.mono PolyBounded.self fun x => (le_length_mc_enc x.1).2.2.2.1
  have ha : PolyBounded N fun x => x.1.a :=
    PolyBounded.mono PolyBounded.self fun x => (le_length_mc_enc x.1).2.1
  have hM : PolyBounded N fun x => cleanMatSize x.1.base.p x.1.a := by
    unfold cleanMatSize
    exact ha.mul (((PolyBounded.const 2).mul (ha.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1))).add
        (PolyBounded.const 1)))).add (PolyBounded.const 1))
  have hB : PolyBounded N fun x => x.1.a * x.1.a * (2 * cleanMatSize x.1.base.p x.1.a + 1) :=
    (ha.mul ha).mul (((PolyBounded.const 2).mul hM).add (PolyBounded.const 1))
  obtain ⟨c, k, hck⟩ := hB.exists_le
  refine ⟨c, k, fun x => le_trans ?_ (hck x)⟩
  refine (length_encList_le encFMat _ (b := cleanMatSize x.1.base.p x.1.a) fun S hS => ?_).trans ?_
  · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hS
    exact length_normM_le _ _ _
  · refine Nat.mul_le_mul_right _ ?_
    simp only [shearsL, shearsCore, List.length_map, crossBasis]
    exact length_kernel_le _ _ _ _

end PolyTime

/-! ### The sub-step -/

/-- **The shears** (`group:lifting-the-triples`): the statement of `ModAlg2.shears_step`. The basis of
`Hom_Q(V, U)` is the kernel of a linear system (`crossBasis`, with the generator matrices in the
adapted basis and the projections onto the upper right block); the shears `P (1 + Y) P⁻¹` lie in
the source stabilizer over `g = 1`, and they generate its elements with trivial diagonal blocks
(`shear_mem_closure`). -/
theorem shears_exists : ∃ sh : ModuleCompatInst × (SocleOut × SocleOut) → List FMat,
    ComputableInPolyTime sh (encPair ModuleCompatInst.enc SocleOut.encPair') (encList encFMat) ∧
    (∃ c k, ∀ x, (encList encFMat (sh x)).length ≤
      c * ((ModuleCompatInst.enc x.1).length + 1) ^ k) ∧
    ∀ I d, LayerOK I d → ∀ (hQ : IsGroupTable I.base.Q) θ β,
      I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ → I.base.BetaOK hQ β →
      ∃ L : List (GL (Fin I.a) (ZMod I.base.p)),
        List.Forall₂ (fun S X => decMat (decFp I.base.p) I.a I.a S = X.val) (sh (I, d)) L ∧
        (∀ X ∈ L, ((X, 1) : I.X) ∈ srcStab I hQ θ β) ∧
        ∀ y ∈ srcStab I hQ θ β,
          upperLeft d.1.s ((srcP I d)⁻¹ * y.1.val * srcP I d) = 1 →
          lowerRight d.1.s ((srcP I d)⁻¹ * y.1.val * srcP I d) = 1 → y.2 = 1 →
            y ∈ Subgroup.closure {x | x ∈ L.map fun X => ((X, 1) : I.X)} := by
  refine ⟨shearsL, shearsL_polyTime, shearsL_size, ?_⟩
  intro I d hL hQ θ β hθ hβ
  have := Fact.mk hL.valid.base.prime
  let := hQ.group
  obtain ⟨θ', hθ'⟩ := hL.valid.theta'
  obtain ⟨S, -⟩ := hL.socle hQ θ θ' hθ hθ'
  have hP : IsUnit (srcP I d) := S.2.1
  have hs : d.1.s ≤ I.a := S.2.2.1
  have hcol : colSpan d.1.s (srcP I d) = socle θ := S.2.2.2.1
  have hd : IsUnit (srcP I d).det := (Matrix.isUnit_iff_isUnit_det _).1 hP
  set Xs := conjXs I.base.p I.a I.θ d.1.P with hXsdef
  set bs := crossBasis I.base.p I.a Xs Xs (eLR I.a d.1.s) (eUL I.a d.1.s) with hbsdef
  have hmem := mem_crossBasis_span (p := I.base.p) I.a Xs Xs (eLR I.a d.1.s) (eUL I.a d.1.s)
  have hXlen : Xs.length = I.θ.length := by simp [Xs, conjXs]
  have hXs : ∀ r < I.θ.length, decMat (decFp I.base.p) I.a I.a (Xs.getD r []) =
      (srcP I d)⁻¹ * decMat (decFp I.base.p) I.a I.a (I.θ.getD r []) * srcP I d := by
    intro r hr
    rw [hXsdef, conjXs, getD_map_lt _ _ [] [] hr, matMulF_dec, matMulF_dec,
      (invL_dec _ _ hP).1]
    rfl
  have hbs : ∀ b ∈ bs, decVec (decFp I.base.p) (I.a * I.a) b ∈
      spanVecs (decFp I.base.p) (I.a * I.a) bs := fun b hb => Submodule.subset_span ⟨b, hb, rfl⟩
  have hur : ∀ b ∈ bs, URonly d.1.s (unvecM (decVec (decFp I.base.p) (I.a * I.a) b)) :=
    fun b hb => (proj_eq_iff _ _ _).1 ((hmem _).1 (hbs b hb)).2
  have hiff := fun Y => intertwine_gens_iff hL.valid.base.gens hL.valid.theta_len.1
    hL.valid.theta_len.1 hθ hθ Y
  refine ⟨bs.map (shearUnit (I := I) d.1.P), ?_, fun X hX => ?_, fun y hy hU hV hy2 => ?_⟩
  · show List.Forall₂ _ (bs.map (shearMat I.base.p I.a d.1.P)) _
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro b hb
    rw [shearUnit_val hP (hur b hb), shearMat_dec hP]
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hX
    refine (mem_srcStab_one_iff _).2 ((hiff _).1 fun r hr => ?_)
    rw [shearUnit_val hP (hur b hb)]
    refine (conj_comm_iff hP hP).2 ?_
    rw [← hXs r hr]
    have hc := ((hmem _).1 (hbs b hb)).1 r (hXlen ▸ hr)
    rw [add_mul, mul_add, one_mul, mul_one, hc]
  · obtain ⟨y1, y2⟩ := y
    simp only at hy2 hU hV ⊢
    subst hy2
    set W := (srcP I d)⁻¹ * y1.val * srcP I d with hWdef
    have hW : LowerZero d.1.s W := srcStab_lowerZero hP hcol hy
    have hY : URonly d.1.s (W - 1) := uronly_sub_one hs hW hU hV
    have hyW : y1.val = srcP I d * W * (srcP I d)⁻¹ := by
      rw [hWdef]
      simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]
    have hyc := (hiff y1.val).2 ((mem_srcStab_one_iff y1).1 hy)
    have hz : vecM (W - 1) ∈ spanVecs (decFp I.base.p) (I.a * I.a) bs := by
      refine (hmem _).2 ⟨fun r hr => ?_, ?_⟩
      · rw [unvecM_vecM, hXs r (hXlen ▸ hr)]
        have h1 := hyc r (hXlen ▸ hr)
        rw [hyW] at h1
        have h2 := (conj_comm_iff hP hP).1 h1
        rw [sub_mul, mul_sub, one_mul, mul_one, h2]
      · rw [unvecM_vecM]
        exact (proj_eq_iff _ _ _).2 hY
    obtain ⟨g, hg, hg1, hg2⟩ := shear_mem_closure (I := I) hP hur hz
    have hgy : g = (y1, 1) := by
      refine Prod.ext (Units.ext ?_) hg2
      rw [hg1, unvecM_vecM, add_sub_cancel, hyW]
      rfl
    rw [← hgy]
    exact hg

end GroupIso.GroupIsoSec.ModAlg3
