import GroupIso.GroupIsoSec.CohomTransport.Restrict.Tensor
import Mathlib.FieldTheory.Finite.Basic

/-!
# Relabelling the factors of a tensor module

Tools for the proof of `Cl2.merge_rewrite` (`sec:deg2-classical`, `app:classical-transporter`), where the argument
spaces of a degree-2 instance are renumbered and some factors `V_k^{(δ)}` become `V_i^{(¬δ)}`:

* `shape_relabel`: if a map `g` of factors preserves the dimensions and the factor matrices (up to
  the identification of equal dimensions), then the tensor modules `Z` and `Z.map (map g)` have the
  same dimension and the same matrices (`HEq`);
* `factorMat_zmod`: over `F_p`, Frobenius twists act trivially on matrices, so the matrix of a
  factor is the matrix of its argument space or its inverse transpose;
* `decMat_tensorMatP'`: `tensorMatP` decodes to `shapeMat` for shapes with arbitrary twists (over
  `F_p`; `tensorMatP` ignores twists);
* `heq_mulVec`: matrices equal up to the identification of equal dimensions act on vectors
  compatibly with the reindexing `Fin.cast`.
-/

namespace GroupIso.Deg2.W3Cl

open GroupIso.GroupIsoSec.CohomAlg2 Matrix

section HEq

variable {K : Type*} [CommRing K]

theorem kron_heq {a a' b b' : ℕ} (ha : a = a') (hb : b = b') {A : Matrix (Fin a) (Fin a) K}
    {A' : Matrix (Fin a') (Fin a') K} {B : Matrix (Fin b) (Fin b) K}
    {B' : Matrix (Fin b') (Fin b') K} (hA : HEq A A') (hB : HEq B B') :
    HEq (kron A B) (kron A' B') := by
  subst ha hb
  rw [eq_of_heq hA, eq_of_heq hB]

theorem blockSum_heq {a a' b b' : ℕ} (ha : a = a') (hb : b = b') {A : Matrix (Fin a) (Fin a) K}
    {A' : Matrix (Fin a') (Fin a') K} {B : Matrix (Fin b) (Fin b) K}
    {B' : Matrix (Fin b') (Fin b') K} (hA : HEq A A') (hB : HEq B B') :
    HEq (blockSum A B) (blockSum A' B') := by
  subst ha hb
  rw [eq_of_heq hA, eq_of_heq hB]

variable (p : ℕ) {d d' : ℕ → ℕ} (M : (a : ℕ) → Matrix (Fin (d a)) (Fin (d a)) K)
  (M' : (a : ℕ) → Matrix (Fin (d' a)) (Fin (d' a)) K) (g : Factor → Factor)

/-- **Relabelling a component.** -/
theorem comp_relabel (c : Component) (hd : ∀ f ∈ c, d' (g f).idx = d f.idx)
    (hM : ∀ f ∈ c, HEq (factorMat p d' M' (g f)) (factorMat p d M f)) :
    compDim d' (c.map g) = compDim d c ∧ HEq (compMat p d' M' (c.map g)) (compMat p d M c) := by
  induction c with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons f c ih =>
    obtain ⟨h1, h2⟩ := ih (fun f' hf' => hd f' (List.mem_cons_of_mem _ hf'))
      (fun f' hf' => hM f' (List.mem_cons_of_mem _ hf'))
    have e := hd f (List.mem_cons_self ..)
    refine ⟨?_, ?_⟩
    · change d' (g f).idx * compDim d' (c.map g) = d f.idx * compDim d c
      rw [e, h1]
    · exact kron_heq e h1 (hM f (List.mem_cons_self ..)) h2

/-- **Relabelling a tensor module**: if `g` preserves the dimensions and the factor matrices, the
tensor modules `Z` and `Z.map (map g)` have the same dimension and the same matrix. -/
theorem shape_relabel (Z : TensorShape) (hd : ∀ c ∈ Z, ∀ f ∈ c, d' (g f).idx = d f.idx)
    (hM : ∀ c ∈ Z, ∀ f ∈ c, HEq (factorMat p d' M' (g f)) (factorMat p d M f)) :
    shapeDim d' (Z.map (List.map g)) = shapeDim d Z ∧
      HEq (shapeMat p d' M' (Z.map (List.map g))) (shapeMat p d M Z) := by
  induction Z with
  | nil => exact ⟨rfl, HEq.rfl⟩
  | cons c Z ih =>
    obtain ⟨h1, h2⟩ := ih (fun c' hc' => hd c' (List.mem_cons_of_mem _ hc'))
      (fun c' hc' => hM c' (List.mem_cons_of_mem _ hc'))
    obtain ⟨e1, e2⟩ := comp_relabel p M M' g c (hd c (List.mem_cons_self ..))
      (hM c (List.mem_cons_self ..))
    refine ⟨?_, ?_⟩
    · change compDim d' (c.map g) + shapeDim d' (Z.map (List.map g)) = compDim d c + shapeDim d Z
      rw [e1, h1]
    · exact blockSum_heq e1 h1 e2 h2

/-- The matrix of a factor, as a function of the matrix of its argument space. -/
noncomputable def facOf {n : ℕ} (X : Matrix (Fin n) (Fin n) K) (dual : Bool) (tw : ℕ) : Matrix (Fin n) (Fin n) K :=
  if dual then ((X.map (· ^ (p ^ tw)))⁻¹)ᵀ else X.map (· ^ (p ^ tw))

omit [CommRing K] in
theorem factorMat_eq_facOf [CommRing K] (f : Factor) :
    factorMat p d M f = facOf p (M f.idx) f.dual f.twist := rfl

theorem facOf_heq {n n' : ℕ} (e : n = n') {X : Matrix (Fin n) (Fin n) K}
    {X' : Matrix (Fin n') (Fin n') K} (hX : HEq X X') (dual : Bool) (tw : ℕ) :
    HEq (facOf p X dual tw) (facOf p X' dual tw) := by
  subst e
  rw [eq_of_heq hX]

end HEq

section ZModP

variable {p : ℕ} [Fact p.Prime]

/-- Over `F_p`, Frobenius twists act trivially: the matrix of a factor is the matrix of its
argument space or its inverse transpose. -/
theorem facOf_zmod {n : ℕ} (X : Matrix (Fin n) (Fin n) (ZMod p)) (dual : Bool) (tw : ℕ) :
    facOf p X dual tw = if dual then (X⁻¹)ᵀ else X := by
  have hX : X.map (· ^ (p ^ tw)) = X := by
    ext a b
    exact ZMod.pow_card_pow _
  rw [facOf, hX]

/-- The factor with its twist set to zero. -/
def zt (f : Factor) : Factor := ⟨f.idx, f.dual, 0⟩

/-- **Twists do not change the tensor module over `F_p`.** -/
theorem shape_zt {d : ℕ → ℕ} (M : (a : ℕ) → Matrix (Fin (d a)) (Fin (d a)) (ZMod p))
    (Z : TensorShape) :
    shapeDim d (Z.map (List.map zt)) = shapeDim d Z ∧
      HEq (shapeMat p d M (Z.map (List.map zt))) (shapeMat p d M Z) :=
  shape_relabel p M M zt Z (fun _ _ _ _ => rfl) fun _ _ f _ => by
    rw [factorMat_eq_facOf, factorMat_eq_facOf, facOf_zmod, facOf_zmod]
    rfl

/-- The tuple factor with its twist set to zero. -/
def ztT (f : ℕ × Bool × ℕ) : ℕ × Bool × ℕ := (f.1, f.2.1, 0)

omit [Fact p.Prime] in
theorem map_zt_toT (c : Component) : (c.map zt).map toT = (c.map toT).map ztT := by
  simp only [List.map_map]
  rfl

omit [Fact p.Prime] in
theorem compEntry_zt (dims : List ℕ) (as ais : List FMat) (c : Component) (i j : ℕ) :
    compEntry p dims as ais ((c.map zt).map toT) i j = compEntry p dims as ais (c.map toT) i j := by
  unfold compEntry
  rw [map_zt_toT, ← List.map_reverse, List.foldl_map]
  rfl

omit [Fact p.Prime] in
theorem capDim_zt (D : ℕ) (dims : List ℕ) (c : Component) :
    capDim D dims ((c.map zt).map toT) = capDim D dims (c.map toT) := by
  unfold capDim
  rw [map_zt_toT, List.foldl_map]
  rfl

omit [Fact p.Prime] in
theorem tensorMatP_zt (D : ℕ) (dims : List ℕ) (as ais : List FMat) (Z : TensorShape) :
    tensorMatP p D dims as ais (shapeT (Z.map (List.map zt))) =
      tensorMatP p D dims as ais (shapeT Z) := by
  unfold tensorMatP shapeEntry
  congr 1
  funext i
  congr 1
  funext j
  congr 2
  generalize ((0 : ℕ), (0 : ℕ)) = st
  induction Z generalizing st with
  | nil => rfl
  | cons c Z ih =>
    simp only [shapeT, List.map_cons, List.foldl_cons] at ih ⊢
    rw [← ih]
    congr 1
    simp only [shapeStep, capDim_zt, compEntry_zt]

omit [Fact p.Prime] in
theorem decMat_heq {n n' : ℕ} (e : n = n') (A : FMat) :
    HEq (decMat (decFp p) n n A) (decMat (decFp p) n' n' A) := by
  subst e
  rfl

/-- **`tensorMatP` decodes to `shapeMat`**, for shapes with arbitrary twists (over `F_p`). -/
theorem decMat_tensorMatP' {dims : List ℕ} {as ais : List FMat}
    {M : (k : ℕ) → Matrix (Fin (dims.getD k 0)) (Fin (dims.getD k 0)) (ZMod p)}
    (hM : FacOK p dims as ais M) (Z : TensorShape) :
    decMat (decFp p) (shapeDim (fun k => dims.getD k 0) Z) (shapeDim (fun k => dims.getD k 0) Z)
        (tensorMatP p (shapeDim (fun k => dims.getD k 0) Z) dims as ais (shapeT Z)) =
      shapeMat p (fun k => dims.getD k 0) M Z := by
  obtain ⟨e1, e2⟩ := shape_zt M Z
  have h := decMat_tensorMatP hM (Z.map (List.map zt)) (by
    intro c hc f hf
    obtain ⟨c', -, rfl⟩ := List.mem_map.1 hc
    obtain ⟨f', -, rfl⟩ := List.mem_map.1 hf
    rfl)
  rw [tensorMatP_zt] at h
  have key : ∀ (D0 : ℕ) (e : D0 = shapeDim (fun k => dims.getD k 0) Z)
      (S0 : Matrix (Fin D0) (Fin D0) (ZMod p)),
      decMat (decFp p) D0 D0 (tensorMatP p D0 dims as ais (shapeT Z)) = S0 → HEq S0
        (shapeMat p (fun k => dims.getD k 0) M Z) →
      decMat (decFp p) (shapeDim (fun k => dims.getD k 0) Z)
        (shapeDim (fun k => dims.getD k 0) Z)
        (tensorMatP p (shapeDim (fun k => dims.getD k 0) Z) dims as ais (shapeT Z)) =
        shapeMat p (fun k => dims.getD k 0) M Z := by
    intro D0 e S0 h1 h2
    subst e
    rw [h1, eq_of_heq h2]
  exact key _ e1 _ h e2

end ZModP

end GroupIso.Deg2.W3Cl
