import GroupIso.GroupIsoSec.CohomTransport.Grade.RhoAll

/-!
# Preimages and intersections of spans over `F_p`

Supporting linear algebra for the grade instances of the reduction to trivial coefficients
(`group:reduction-to-trivial-coefficients`: "Intersections, images and inverse images give its numerator, denominator
and coordinate maps by elimination", Fact `transport:preimage-quotient`). Subspaces of `F_p^N` are
given by spanning lists of vectors.

* `matVecR`: the product of a rectangular matrix and a vector.
* `lincomb p N S x`: the combination `Σ_c x_c S_c`.
* `preimSpan p M N S A B`: a spanning list of `{v ∈ span S : A v ∈ span B}`, from a kernel
  (`spanVecs_preimSpan`); `interSpan` is the case `A = 1` of intersections.
* `repIn p N Z P w`: an element `z ∈ span Z` with `w - z ∈ span P`, when `w ∈ span Z + span P`
  (`repIn_spec`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg3

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.CohomAlg
  GroupIso.GroupIsoSec.CohomAlg2 Matrix

/-! ### Definitions -/

/-- The product of an `r × c` matrix and a vector of length `c`. -/
def matVecR (p r c : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range r).map fun i => [dotP p c (A.getD i []) v]

/-- The combination `Σ_c x_c S_c` of vectors `S_c` of length `N`. -/
def lincomb (p N : ℕ) (S : List FVec) (x : FVec) : FVec :=
  (List.range N).map fun r => [dotP p S.length (colL S.length r S) x]

/-- The `M × (s + b)` matrix whose columns are the vectors `AS_c` (`c < s`) followed by `-B_c`. -/
def preimMat (p M s : ℕ) (AS B : List FVec) : FMat :=
  (List.range M).map fun r =>
    (List.range s).map (fun c => [md p (vel (AS.getD c []) r)]) ++
      (List.range B.length).map fun c => [md p (p - md p (vel (B.getD c []) r))]

/-- Spanning vectors of `{v ∈ span S : A v ∈ span B}`, for vectors `S_c` of length `N`, an
`M × N` matrix `A` and vectors `B_c` of length `M`. -/
def preimSpan (p M N : ℕ) (S : List FVec) (A : FMat) (B : List FVec) : List FVec :=
  (FpLA.kernel p M (S.length + B.length)
    (preimMat p M S.length (S.map (matVecR p M N A)) B)).map (lincomb p N S)

/-- The `N × N` identity matrix. -/
def idMatR (N : ℕ) : FMat :=
  (List.range N).map fun i => (List.range N).map fun j => [if i = j then 1 else 0]

/-- Spanning vectors of `span S ∩ span B`. -/
def interSpan (p N : ℕ) (S B : List FVec) : List FVec := preimSpan p N N S (idMatR N) B

/-- The `N × s` matrix with the vectors `ZP_c` as columns. -/
def repMat (N s : ℕ) (ZP : List FVec) : FMat :=
  (List.range N).map fun r => (List.range s).map fun c => ent ZP c r

/-- An element `z ∈ span Z` with `w - z ∈ span P`, or `0`. -/
def repIn (p N : ℕ) (Z P : List FVec) (w : FVec) : FVec :=
  lincomb p N Z ((FpLA.solve p N (Z.length + P.length)
    (repMat N (Z.length + P.length) (Z ++ P)) w).getD [])

/-! ### Correctness -/

section Spec

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

/-- The matrix with the decoded vectors as columns. -/
def colMat (N : ℕ) (S : List FVec) : Matrix (Fin N) (Fin S.length) (ZMod p) :=
  Matrix.of fun r c => (V[N] (S.getD c [])) r

theorem spanVecs_eq_range (N : ℕ) (S : List FVec) :
    spanVecs (decFp p) N S = LinearMap.range (colMat (p := p) N S).mulVecLin := by
  rw [Matrix.range_mulVecLin, spanVecs]
  congr 1
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hv
    exact ⟨⟨c, hc⟩, funext fun r => by simp [colMat, Matrix.col]⟩
  · rintro ⟨c, rfl⟩
    refine ⟨S.getD c [], ?_, funext fun r => by simp [colMat, Matrix.col]⟩
    rw [List.getD_eq_getElem _ _ c.2]
    exact List.getElem_mem _

theorem decVec_matVecR (r c : ℕ) (A : FMat) (v : FVec) :
    (V[r] (matVecR p r c A v)) = (decMat (decFp p) r c A) *ᵥ (V[c] v) := by
  funext i
  simp only [decVec, matVecR, Matrix.mulVec, dotProduct]
  rw [getD_map_range _ _ i.2, decFp_singleton, cast_dotP]
  rfl

theorem decVec_lincomb (N : ℕ) (S : List FVec) (x : FVec) :
    (V[N] (lincomb p N S x)) = (colMat N S) *ᵥ (V[S.length] x) := by
  funext r
  simp only [decVec, lincomb, Matrix.mulVec, dotProduct]
  rw [getD_map_range _ _ r.2, decFp_singleton, cast_dotP]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1
  simp only [vel, colL, colMat, Matrix.of_apply, decVec]
  rw [getD_map_range _ _ c.2]
  rfl

/-- Spans of mapped lists. -/
theorem spanVecs_map {n N : ℕ} (vs : List FVec) (f : FVec → FVec)
    (L : (Fin n → ZMod p) →ₗ[ZMod p] (Fin N → ZMod p)) (hf : ∀ v ∈ vs, (V[N] (f v)) = L (V[n] v)) :
    spanVecs (decFp p) N (vs.map f) = (spanVecs (decFp p) n vs).map L := by
  rw [spanVecs, spanVecs, Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact ⟨_, ⟨v, hv, rfl⟩, (hf v hv).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨f v, List.mem_map_of_mem hv, hf v hv⟩

/-- The decoded matrix of `preimMat`. -/
theorem decMat_preimMat (M s : ℕ) (AS B : List FVec) :
    decMat (decFp p) M (s + B.length) (preimMat p M s AS B) =
      Matrix.of fun r c => Fin.addCases (fun c => (V[M] (AS.getD c [])) r)
        (fun c => -(V[M] (B.getD c [])) r) c := by
  ext r c
  simp only [decMat, preimMat, Matrix.of_apply]
  rw [getD_map_range _ _ r.2]
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c
  · rw [Fin.addCases_left, Fin.val_castAdd, List.getD_append _ _ _ _ (by simp),
      getD_map_range _ _ c.2, decFp_singleton, cast_md]
    rfl
  · rw [Fin.addCases_right, List.getD_append_right _ _ _ _ (by simp), getD_map_range _ _
      (by simp), decFp_singleton, cast_md]
    simp only [List.length_map, List.length_range, Fin.natAdd, Nat.add_sub_cancel_left]
    rw [Nat.cast_sub (md_le p _), cast_md, ZMod.natCast_self, zero_sub]
    rfl

/-- **Preimages of spans.** -/
theorem spanVecs_preimSpan (M N : ℕ) (S : List FVec) (A : FMat) (B : List FVec) :
    spanVecs (decFp p) N (preimSpan p M N S A B) =
      spanVecs (decFp p) N S ⊓
        (spanVecs (decFp p) M B).comap (decMat (decFp p) M N A).mulVecLin := by
  set Am := decMat (decFp p) M N A
  -- the projection to the first `s` coordinates, followed by the columns of `S`
  let proj : (Fin (S.length + B.length) → ZMod p) →ₗ[ZMod p] (Fin S.length → ZMod p) :=
    { toFun := fun z c => z (Fin.castAdd B.length c)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hmap : spanVecs (decFp p) N (preimSpan p M N S A B) =
      (spanVecs (decFp p) (S.length + B.length) (FpLA.kernel p M (S.length + B.length)
        (preimMat p M S.length (S.map (matVecR p M N A)) B))).map ((colMat N S).mulVecLin ∘ₗ proj) := by
    refine spanVecs_map _ _ _ fun x _ => ?_
    rw [decVec_lincomb]
    rfl
  -- the matrix of the kernel
  have hC : ∀ z : Fin (S.length + B.length) → ZMod p,
      (decMat (decFp p) M (S.length + B.length)
        (preimMat p M S.length (S.map (matVecR p M N A)) B)) *ᵥ z =
        Am *ᵥ ((colMat N S) *ᵥ proj z) - (colMat M B) *ᵥ (fun c => z (Fin.natAdd S.length c)) := by
    intro z
    rw [decMat_preimMat, Matrix.mulVec_mulVec]
    funext r
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Fin.sum_univ_add,
      Fin.addCases_left, Fin.addCases_right, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, decVec_matVecR]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, colMat, Matrix.of_apply,
      Finset.sum_mul, proj, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [List.getD_eq_getElem _ _ c.2]
  rw [hmap, FpLA.spanVecs_kernel_eq_ker, spanVecs_eq_range, spanVecs_eq_range]
  ext v
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_inf, LinearMap.mem_range,
    Submodule.mem_comap, Matrix.mulVecLin_apply, LinearMap.coe_comp, Function.comp_apply]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [hC, sub_eq_zero] at hz
    exact ⟨⟨_, rfl⟩, ⟨_, hz.symm⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    refine ⟨Fin.append x y, ?_, ?_⟩
    · rw [hC, sub_eq_zero]
      have h1 : proj (Fin.append x y) = x := funext fun c => Fin.append_left x y c
      have h2 : (fun c => Fin.append x y (Fin.natAdd S.length c)) = y :=
        funext fun c => Fin.append_right x y c
      rw [h1, h2, hy]
    · show (colMat N S) *ᵥ (fun c => Fin.append x y (Fin.castAdd B.length c)) = _
      congr 1
      exact funext fun c => Fin.append_left x y c

theorem decMat_idMatR (N : ℕ) : decMat (decFp p) N N (idMatR N) = 1 := by
  ext i j
  simp only [decMat, idMatR]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2, decFp_singleton, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h, Nat.cast_zero]

/-- **Intersections of spans.** -/
theorem spanVecs_interSpan (N : ℕ) (S B : List FVec) :
    spanVecs (decFp p) N (interSpan p N S B) = spanVecs (decFp p) N S ⊓ spanVecs (decFp p) N B := by
  rw [interSpan, spanVecs_preimSpan, decMat_idMatR, Matrix.mulVecLin_one, Submodule.comap_id]

/-- The matrix of `repIn`, with the vectors of `Z` and then those of `P` as columns. -/
theorem mulVec_repMat (N : ℕ) (Z P : List FVec) (x : Fin (Z.length + P.length) → ZMod p) :
    (decMat (decFp p) N (Z.length + P.length) (repMat N (Z.length + P.length) (Z ++ P))) *ᵥ x =
      (colMat N Z) *ᵥ (fun c => x (Fin.castAdd _ c)) +
        (colMat N P) *ᵥ (fun c => x (Fin.natAdd _ c)) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fin.sum_univ_add, decMat, colMat,
    Matrix.of_apply, decVec, repMat]
  rw [getD_map_range _ _ r.2]
  congr 1
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [getD_map_range _ _ (by have := c.2; simp only [Fin.val_castAdd]; omega), Fin.val_castAdd,
      ent, List.getD_append _ _ _ _ c.2]
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [getD_map_range _ _ (by have := c.2; simp only [Fin.val_natAdd]; omega), Fin.val_natAdd,
      ent, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]

/-- **Representatives.** If `w ∈ span Z + span P`, then `repIn` returns an element of `span Z`
congruent to `w` modulo `span P`. -/
theorem repIn_spec (N : ℕ) (Z P : List FVec) (w : FVec)
    (hw : (V[N] w) ∈ spanVecs (decFp p) N Z ⊔ spanVecs (decFp p) N P) :
    (V[N] (repIn p N Z P w)) ∈ spanVecs (decFp p) N Z ∧
      (V[N] w) - (V[N] (repIn p N Z P w)) ∈ spanVecs (decFp p) N P := by
  set Mzp : FMat := repMat N (Z.length + P.length) (Z ++ P)
  rw [spanVecs_eq_range, spanVecs_eq_range] at hw
  obtain ⟨u, ⟨x, rfl⟩, v, ⟨y, rfl⟩, huv⟩ := Submodule.mem_sup.1 hw
  have hex : ∃ z, (decMat (decFp p) N (Z.length + P.length) Mzp) *ᵥ z = V[N] w := by
    refine ⟨Fin.append x y, ?_⟩
    rw [mulVec_repMat]
    have h1 : (fun c => Fin.append x y (Fin.castAdd P.length c)) = x :=
      funext fun c => Fin.append_left x y c
    have h2 : (fun c => Fin.append x y (Fin.natAdd Z.length c)) = y :=
      funext fun c => Fin.append_right x y c
    rw [h1, h2]
    exact huv
  rcases hs : FpLA.solve p N (Z.length + P.length) Mzp w with _ | z
  · exact absurd hex ((FpLA.solve_eq_none_iff _ _ _ _).1 hs)
  · have hz := (FpLA.solve_some hs).1
    rw [mulVec_repMat] at hz
    have hrep : (V[N] (repIn p N Z P w)) =
        (colMat N Z) *ᵥ (fun c => (V[Z.length + P.length] z) (Fin.castAdd _ c)) := by
      rw [repIn, hs, Option.getD_some, decVec_lincomb]
      rfl
    rw [hrep, spanVecs_eq_range, spanVecs_eq_range]
    refine ⟨⟨_, rfl⟩, ⟨fun c => (V[Z.length + P.length] z) (Fin.natAdd Z.length c), ?_⟩⟩
    rw [← hz]
    simp only [Matrix.mulVecLin_apply, add_sub_cancel_left]

end Spec

/-! ### Polynomial time -/

section PolyTime

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem kernel_polyTime' {p n m : γ → ℕ} {A : γ → FMat} (hp : ComputableInPolyTime p enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) :
    ComputableInPolyTime (fun a => FpLA.kernel (p a) (n a) (m a) (A a)) enc (encList encFVec) :=
  FpLA.kernel_polyTime.comp (g := fun a => (p a, n a, m a, A a)) (hp.prod (hn.prod (hm.prod hA)))

@[fun_prop]
theorem spanBasis_polyTime' {p n : γ → ℕ} {vs : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hvs : ComputableInPolyTime vs enc (encList encFVec)) :
    ComputableInPolyTime (fun a => FpLA.spanBasis (p a) (n a) (vs a)) enc (encList encFVec) :=
  FpLA.spanBasis_polyTime.comp (g := fun a => (p a, n a, vs a)) (hp.prod (hn.prod hvs))

theorem matVecR_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FVec => matVecR x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat encFVec)))) encFVec := by
  unfold matVecR
  polytime

@[fun_prop]
theorem matVecR_polyTime' {p r c : γ → ℕ} {A : γ → FMat} {v : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hA : ComputableInPolyTime A enc encFMat)
    (hv : ComputableInPolyTime v enc encFVec) :
    ComputableInPolyTime (fun a => matVecR (p a) (r a) (c a) (A a) (v a)) enc encFVec :=
  matVecR_polyTime.comp (g := fun a => (p a, r a, c a, A a, v a))
    (hp.prod (hr.prod (hc.prod (hA.prod hv))))

theorem lincomb_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × FVec => lincomb x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) encFVec))) encFVec := by
  unfold lincomb
  polytime

@[fun_prop]
theorem lincomb_polyTime' {p N : γ → ℕ} {S : γ → List FVec} {x : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hN : ComputableInPolyTime N enc encUnary)
    (hS : ComputableInPolyTime S enc (encList encFVec)) (hx : ComputableInPolyTime x enc encFVec) :
    ComputableInPolyTime (fun a => lincomb (p a) (N a) (S a) (x a)) enc encFVec :=
  lincomb_polyTime.comp (g := fun a => (p a, N a, S a, x a)) (hp.prod (hN.prod (hS.prod hx)))

theorem preimMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec × List FVec => preimMat x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFVec)
      (encList encFVec))))) encFMat := by
  unfold preimMat
  polytime

@[fun_prop]
theorem preimMat_polyTime' {p M s : γ → ℕ} {AS B : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hs : ComputableInPolyTime s enc encUnary) (hAS : ComputableInPolyTime AS enc (encList encFVec))
    (hB : ComputableInPolyTime B enc (encList encFVec)) :
    ComputableInPolyTime (fun a => preimMat (p a) (M a) (s a) (AS a) (B a)) enc encFMat :=
  preimMat_polyTime.comp (g := fun a => (p a, M a, s a, AS a, B a))
    (hp.prod (hM.prod (hs.prod (hAS.prod hB))))

theorem preimSpan_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × List FVec × FMat × List FVec =>
      preimSpan x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFVec)
      (encPair encFMat (encList encFVec)))))) (encList encFVec) := by
  unfold preimSpan
  polytime

@[fun_prop]
theorem preimSpan_polyTime' {p M N : γ → ℕ} {S : γ → List FVec} {A : γ → FMat}
    {B : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hM : ComputableInPolyTime M enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary) (hS : ComputableInPolyTime S enc (encList encFVec))
    (hA : ComputableInPolyTime A enc encFMat) (hB : ComputableInPolyTime B enc (encList encFVec)) :
    ComputableInPolyTime (fun a => preimSpan (p a) (M a) (N a) (S a) (A a) (B a)) enc
      (encList encFVec) :=
  preimSpan_polyTime.comp (g := fun a => (p a, M a, N a, S a, A a, B a))
    (hp.prod (hM.prod (hN.prod (hS.prod (hA.prod hB)))))

theorem idMatR_polyTime : ComputableInPolyTime idMatR encUnary encFMat := by
  unfold idMatR
  polytime

@[fun_prop]
theorem idMatR_polyTime' {N : γ → ℕ} (hN : ComputableInPolyTime N enc encUnary) :
    ComputableInPolyTime (fun a => idMatR (N a)) enc encFMat :=
  idMatR_polyTime.comp hN

theorem interSpan_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × List FVec => interSpan x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) (encList encFVec))))
    (encList encFVec) := by
  unfold interSpan
  polytime

@[fun_prop]
theorem interSpan_polyTime' {p N : γ → ℕ} {S B : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hN : ComputableInPolyTime N enc encUnary)
    (hS : ComputableInPolyTime S enc (encList encFVec))
    (hB : ComputableInPolyTime B enc (encList encFVec)) :
    ComputableInPolyTime (fun a => interSpan (p a) (N a) (S a) (B a)) enc (encList encFVec) :=
  interSpan_polyTime.comp (g := fun a => (p a, N a, S a, B a)) (hp.prod (hN.prod (hS.prod hB)))

theorem repMat_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec => repMat x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary (encList encFVec))) encFMat := by
  unfold repMat
  polytime

@[fun_prop]
theorem repMat_polyTime' {N s : γ → ℕ} {ZP : γ → List FVec}
    (hN : ComputableInPolyTime N enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hZP : ComputableInPolyTime ZP enc (encList encFVec)) :
    ComputableInPolyTime (fun a => repMat (N a) (s a) (ZP a)) enc encFMat :=
  repMat_polyTime.comp (g := fun a => (N a, s a, ZP a)) (hN.prod (hs.prod hZP))

theorem repIn_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List FVec × List FVec × FVec => repIn x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encFVec) (encPair (encList encFVec)
      encFVec)))) encFVec := by
  unfold repIn
  polytime

@[fun_prop]
theorem repIn_polyTime' {p N : γ → ℕ} {Z P : γ → List FVec} {w : γ → FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hN : ComputableInPolyTime N enc encUnary)
    (hZ : ComputableInPolyTime Z enc (encList encFVec))
    (hP : ComputableInPolyTime P enc (encList encFVec)) (hw : ComputableInPolyTime w enc encFVec) :
    ComputableInPolyTime (fun a => repIn (p a) (N a) (Z a) (P a) (w a)) enc encFVec :=
  repIn_polyTime.comp (g := fun a => (p a, N a, Z a, P a, w a))
    (hp.prod (hN.prod (hZ.prod (hP.prod hw))))

end PolyTime

end GroupIso.GroupIsoSec.CohomAlg3
