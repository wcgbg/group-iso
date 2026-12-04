import GroupIso.Deg2.LocalOpsDefs
import GroupIso.Deg2.Alg2.FibSize
import GroupIso.Cited.Algorithmic.KantorLuks90

/-!
# Elements of `M⁺ ⋊ G` on lists, along straight-line programs and words

Supporting definitions for `transport:local-size` (proof of `transport:local-size`, "Affine data
in quotient coordinates": `(L_g, c_g)(L_h, c_h) = (L_g L_h, c_g + L_g c_h)` and
`(L_g, c_g)⁻¹ = (L_g⁻¹, -L_g⁻¹ c_g)`), and `prelim:permutation-model` (straight-line programs evaluate
any additional action).

An element `(v, g)` of `M⁺ ⋊ G`, `M = F_p^n`, is listed by its data `(v, A)` with `A = ρ(g)`;
the permutation `g` itself is not needed by the algorithm.

* `affOne`, `affMul`, `affInv`: the data of `1`, of products and of inverses, in normal form.
* `AffRel ρ a x`: the data `a` are those of `x`; `affRel_one`, `affRel_mul`, `affRel_inv`.
* `affEval`: evaluation along a straight-line program; `affEval_spec`, `affEval_polyTime`.
* `affWord`: evaluation of a word over listed data (letters `(i, true)` for `x_i`, `(i, false)` for
  `x_i⁻¹`, letters `i ≥ t` read as `1`); `affWord_spec`, `affWord_polyTime`.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.CohomAlg2
  Turing.MultiTapeTM ComputableInPolyTime Matrix

/-- Element data `(v, ρ(g))`. -/
abbrev AData : Type := FVec × FMat

/-- The parameters `(p, n)`. -/
abbrev APar : Type := ℕ × ℕ

/-- The encoding of the parameters. -/
abbrev encAPar : APar ↪ List Bool := encPair encUnary encUnary

/-- The encoding of element data. -/
abbrev encAData : AData ↪ List Bool := encPair encFVec encFMat

/-- The data of `1`. -/
def affOne (par : APar) : AData := (normVecP par.1 par.2 [], idMatP par.1 par.2)

/-- The data of a product: `(v, A)(w, B) = (v + A w, A B)`. -/
def affMul (par : APar) (a b : AData) : AData :=
  (vecAddP par.1 par.2 a.1 (matVecP par.1 par.2 a.2 b.1), matMulP par.1 par.2 a.2 b.2)

/-- The data of an inverse: `(v, A)⁻¹ = (-A⁻¹ v, A⁻¹)`. -/
def affInv (par : APar) (a : AData) : AData :=
  (vecNegP par.1 par.2 (matVecP par.1 par.2 (matInvP par.1 par.2 a.2) a.1),
    matInvP par.1 par.2 a.2)

/-- Evaluation along a straight-line program. -/
def affEval (par : APar) (gens : List AData) (P : SLP) : List AData :=
  slpEval affOne affMul affInv par gens P

/-- The data of a letter of a word over listed data. -/
def affLetter (par : APar) (gens : List AData) (a : ℕ × Bool) : AData :=
  if a.1 < gens.length then
    (if a.2 then affMul par (affOne par) (gens.getD a.1 (affOne par))
      else affInv par (gens.getD a.1 (affOne par)))
  else affOne par

/-- Evaluation of a word over listed data, from the left. -/
def affWord (par : APar) (gens : List AData) (w : List (ℕ × Bool)) : AData :=
  w.foldl (fun acc a => affMul par acc (affLetter par gens a)) (affOne par)

/-! ### Correctness -/

section Spec

variable {p n : ℕ} {G : Type*} [Group G]
  (ρ : G →* Matrix (Fin n) (Fin n) (ZMod p))

/-- The listed data `a` are those of `x ∈ M⁺ ⋊ G`. -/
def AffRel (a : AData) (x : Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G) : Prop :=
  decVec (decFp p) n a.1 = Multiplicative.toAdd x.left ∧ decMat (decFp p) n n a.2 = ρ x.right

theorem toAdd_mul_left (x y : Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G) :
    Multiplicative.toAdd (x * y).left =
      Multiplicative.toAdd x.left + (ρ x.right).mulVec (Multiplicative.toAdd y.left) := by
  rw [SemidirectProduct.mul_left, toAdd_mul]
  rfl

theorem toAdd_inv_left (x : Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G) :
    Multiplicative.toAdd x⁻¹.left = -((ρ x.right⁻¹).mulVec (Multiplicative.toAdd x.left)) := by
  rw [SemidirectProduct.inv_left]
  show (ρ x.right⁻¹).mulVec (Multiplicative.toAdd x.left⁻¹) = _
  rw [toAdd_inv, Matrix.mulVec_neg]

theorem rho_inv_eq (g : G) : ρ g⁻¹ = (ρ g)⁻¹ :=
  (Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])).symm

variable [Fact p.Prime] {ρ}

theorem affRel_one : AffRel ρ (affOne (p, n)) 1 := by
  refine ⟨?_, ?_⟩
  · simp only [affOne, decVec_normVecP, decVec_nil, SemidirectProduct.one_left, toAdd_one]
  · simp only [affOne, decMat_idMatP, SemidirectProduct.one_right, map_one]

theorem affRel_mul {a b : AData} {x y : Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G}
    (ha : AffRel ρ a x) (hb : AffRel ρ b y) : AffRel ρ (affMul (p, n) a b) (x * y) := by
  refine ⟨?_, ?_⟩
  · simp only [affMul, decVec_vecAddP, decVec_matVecP, toAdd_mul_left, ha.1, ha.2, hb.1]
  · simp only [affMul, decMat_matMulP, ha.2, hb.2, SemidirectProduct.mul_right, map_mul]

theorem affRel_inv {a : AData} {x : Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G}
    (ha : AffRel ρ a x) : AffRel ρ (affInv (p, n) a) x⁻¹ := by
  have hinv : decMat (decFp p) n n (matInvP p n a.2) = ρ x.right⁻¹ := by
    rw [decMat_matInvP n a.2 (B := ρ x.right⁻¹) (by rw [ha.2, ← map_mul, mul_inv_cancel,
      map_one]), ha.2, rho_inv_eq]
  refine ⟨?_, ?_⟩
  · simp only [affInv, decVec_vecNegP, decVec_matVecP, hinv, ha.1, toAdd_inv_left]
  · simp only [affInv, hinv, SemidirectProduct.inv_right]

/-- **Evaluation along a straight-line program is correct.** -/
theorem affEval_spec {gens : List AData} {xs : List (Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G)}
    (hg : List.Forall₂ (AffRel ρ) gens xs) (P : SLP) :
    List.Forall₂ (AffRel ρ) (affEval (p, n) gens P) (P.eval xs) :=
  slpEval_spec (R := AffRel ρ) affRel_one (fun _ _ _ _ ha hb => affRel_mul ha hb)
    (fun _ _ ha => affRel_inv ha) hg P

theorem affLetter_spec {gens : List AData}
    {xs : List (Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G)}
    (hg : List.Forall₂ (AffRel ρ) gens xs) (a : ℕ × Bool) :
    AffRel ρ (affLetter (p, n) gens a)
      (if h : a.1 < xs.length then
        (if a.2 then xs[a.1] else (xs[a.1])⁻¹) else 1) := by
  have hlen := hg.length_eq
  unfold affLetter
  by_cases h : a.1 < gens.length
  · have h' : a.1 < xs.length := hlen ▸ h
    have hx : AffRel ρ (gens.getD a.1 (affOne (p, n))) xs[a.1] := by
      rw [List.getD_eq_getElem _ _ h]
      exact List.forall₂_iff_get.1 hg |>.2 _ _ _
    simp only [h, h', ↓reduceIte, ↓reduceDIte]
    cases a.2
    · simpa using affRel_inv hx
    · simpa using affRel_mul affRel_one hx
  · have h' : ¬ a.1 < xs.length := hlen ▸ h
    simp only [h, h', ↓reduceIte, ↓reduceDIte]
    exact affRel_one

/-- **Evaluation of a word is correct**: it computes the value of the word in the free group,
lifted to the listed elements (letters out of range read as `1`). -/
theorem affWord_spec {t : ℕ} {gens : List AData}
    {xs : List (Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G)}
    (hg : List.Forall₂ (AffRel ρ) gens xs) (ht : xs.length = t) (w : List (ℕ × Bool)) :
    AffRel ρ (affWord (p, n) gens w)
      (FreeGroup.lift (fun i : Fin t => xs.getD i 1) (QuotGrp.wordToFree t w)) := by
  subst ht
  have key : ∀ (acc : AData) (y : Multiplicative (Fin n → ZMod p) ⋊[matAut ρ] G),
      AffRel ρ acc y →
      AffRel ρ (w.foldl (fun acc a => affMul (p, n) acc (affLetter (p, n) gens a)) acc)
        (y * FreeGroup.lift (fun i : Fin xs.length => xs.getD i 1)
          (QuotGrp.wordToFree xs.length w)) := by
    induction w with
    | nil => intro acc y h; simpa [QuotGrp.wordToFree] using h
    | cons a w ih =>
      intro acc y h
      rw [List.foldl_cons]
      have h1 := affRel_mul h (affLetter_spec hg a)
      have h2 := ih _ _ h1
      convert h2 using 1
      rw [mul_assoc]
      congr 1
      simp only [QuotGrp.wordToFree, List.map_cons, List.prod_cons, map_mul]
      congr 1
      by_cases ha : a.1 < xs.length
      · simp only [ha, ↓reduceDIte]
        cases a.2
        · simp
        · simp
      · simp only [ha, ↓reduceDIte, map_one]
  simpa [affWord] using key _ _ affRel_one

end Spec

/-! ### Sizes -/

section Size

variable (par : APar)

theorem apar_N_pos : 1 ≤ (encAPar par).length := by simp; omega

theorem apar_p_le : par.1 ≤ (encAPar par).length := by simp; omega

theorem apar_n_le : par.2 ≤ (encAPar par).length := by simp

/-- Element data in normal form for the bound `N`. -/
def BA (N : ℕ) (a : AData) : Prop := BV N a.1 ∧ BM N a.2

theorem size_BA {N : ℕ} {a : AData} (h : BA N a) : (encAData a).length ≤ 30 * (N + 1) ^ 4 := by
  have h1 := size_BV h.1
  have h2 := size_BM h.2
  have h3 : (N + 1) ^ 3 ≤ (N + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : 1 ≤ (N + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  simp only [encAData, length_encPair]
  omega

theorem BA_affOne : BA (encAPar par).length (affOne par) :=
  ⟨BV_md (apar_N_pos par) (apar_p_le par) (apar_n_le par) _,
    BM_idMatP (apar_N_pos par) (apar_p_le par) (apar_n_le par)⟩

theorem BA_affMul (a b : AData) : BA (encAPar par).length (affMul par a b) :=
  ⟨BV_md (apar_N_pos par) (apar_p_le par) (apar_n_le par) _,
    BM_matMulP (apar_N_pos par) (apar_p_le par) (apar_n_le par) _ _⟩

theorem BA_affInv (a : AData) : BA (encAPar par).length (affInv par a) :=
  ⟨by
    unfold affInv vecNegP
    exact BV_md (apar_N_pos par) (apar_p_le par) (apar_n_le par) _,
    BM_matInvP (apar_N_pos par) (apar_p_le par) (apar_n_le par) _⟩

end Size

/-! ### Polynomial time -/

theorem affOne_polyTime : ComputableInPolyTime affOne encAPar encAData := by
  unfold affOne
  polytime

theorem affMul_polyTime : ComputableInPolyTime (fun x : APar × AData × AData => affMul x.1 x.2.1 x.2.2)
    (encPair encAPar (encPair encAData encAData)) encAData := by
  unfold affMul
  polytime

theorem affInv_polyTime : ComputableInPolyTime (fun x : APar × AData => affInv x.1 x.2)
    (encPair encAPar encAData) encAData := by
  unfold affInv
  polytime

/-- **Evaluation along a straight-line program** is polynomial-time. -/
theorem affEval_polyTime : ComputableInPolyTime
    (fun x : (APar × List AData) × SLP => affEval x.1.1 x.1.2 x.2)
    (encPair (encPair encAPar (encList encAData)) SLP.enc) (encList encAData) :=
  slpEval_polyTime affOne_polyTime affMul_polyTime affInv_polyTime
    (bound := fun par => 30 * ((encAPar par).length + 1) ^ 4)
    (PolyBounded.of_forall_le 30 4 fun _ => le_rfl) (fun par => size_BA (BA_affOne par))
    (fun par a b => size_BA (BA_affMul par a b)) (fun par a => size_BA (BA_affInv par a))

theorem affLetter_polyTime : ComputableInPolyTime
    (fun x : (APar × List AData) × (ℕ × Bool) => affLetter x.1.1 x.1.2 x.2)
    (encPair (encPair encAPar (encList encAData)) (encPair encUnary encBool)) encAData := by
  have h1 := affOne_polyTime
  have h2 := affMul_polyTime
  have h3 := affInv_polyTime
  unfold affLetter
  polytime

/-- **Evaluation of a word** is polynomial-time: every intermediate value is in normal form. -/
theorem affWord_polyTime : ComputableInPolyTime
    (fun x : (APar × List AData) × List (ℕ × Bool) => affWord x.1.1 x.1.2 x.2)
    (encPair (encPair encAPar (encList encAData)) (encList (encPair encUnary encBool)))
    encAData := by
  unfold affWord
  have hstep : ComputableInPolyTime
      (fun q : ((APar × List AData) × AData) × (ℕ × Bool) =>
        affMul q.1.1.1 q.1.2 (affLetter q.1.1.1 q.1.1.2 q.2))
      (encPair (encPair (encPair encAPar (encList encAData)) encAData) (encPair encUnary encBool))
      encAData :=
    affMul_polyTime.comp (g := fun q : ((APar × List AData) × AData) × (ℕ × Bool) =>
      (q.1.1.1, q.1.2, affLetter q.1.1.1 q.1.1.2 q.2))
      ((fst _ _).fst'.fst'.prod ((fst _ _).snd'.prod
        (affLetter_polyTime.comp (g := fun q : ((APar × List AData) × AData) × (ℕ × Bool) =>
          (q.1.1, q.2)) ((fst _ _).fst'.prod (snd _ _)))))
  refine foldlWith (par := fun x : (APar × List AData) × List (ℕ × Bool) => x.1)
    (list := fun x => x.2) (init := fun x => affOne x.1.1)
    (step := fun q acc a => affMul q.1 acc (affLetter q.1 q.2 a))
    (B := fun x => 30 * ((encPair (encPair encAPar (encList encAData))
      (encList (encPair encUnary encBool)) x).length + 1) ^ 4)
    (fst _ _) (snd _ _) (affOne_polyTime.comp (fst _ _).fst') hstep
    (PolyBounded.of_forall_le 30 4 fun _ => le_rfl) fun x i _ => ?_
  have hN : (encAPar x.1.1).length ≤ (encPair (encPair encAPar (encList encAData))
      (encList (encPair encUnary encBool)) x).length := by
    simp only [length_encPair]; omega
  have hmono : ∀ a, BA (encAPar x.1.1).length a → (encAData a).length ≤
      30 * ((encPair (encPair encAPar (encList encAData))
        (encList (encPair encUnary encBool)) x).length + 1) ^ 4 := fun a ha =>
    (size_BA ha).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  cases hl : x.2.take i with
  | nil => exact hmono _ (BA_affOne _)
  | cons a l =>
    obtain ⟨l', b, hlb⟩ : ∃ l' b, a :: l = l' ++ [b] :=
      ⟨(a :: l).dropLast, (a :: l).getLast (List.cons_ne_nil _ _),
        (List.dropLast_append_getLast (List.cons_ne_nil _ _)).symm⟩
    rw [hlb, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hmono _ (BA_affMul _ _ _)

end GroupIso.W4DMisc
