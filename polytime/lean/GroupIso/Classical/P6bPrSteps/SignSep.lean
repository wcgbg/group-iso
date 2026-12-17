import GroupIso.Classical.P6bPrSteps.SignAlg
import GroupIso.Classical.Comparison

/-!
# The central signs separate odd and even degree

Helper for `GroupIso.Classical.odd_constituent_basic` (`tensor:insertion-support`: "In odd
characteristic use the joint derived-to-full enveloping-algebra comparison in
Lemma `family:derived-transfer` on the sum of the tensor products being compared. The central
signs in the full classical groups separate the eigenspaces of those signs"), namespace
`GroupIso.Classical.P6bPrSteps`.

* `neg_one_mem_envFp`: for a valid derived classical group `F.derived ≤ GL(n, K)`, `n ≥ 15`, in odd
  characteristic, on a tensor module of shape `Z` of degree at most `3` the central sign `-I` of
  the full group acts as some element of `K[F.derived]` (`family_derived_transfer` for `SL`, `SU`,
  `Ω`; for `Sp`, `-I` lies in the group).
* `comp_sign_identity`: on the joint shape `[c, c']` this gives one `c₀ ∈ K[F.derived]` with
  `Σ_g c₀(g) compMat_c(g) = (-1)^{|c|} • 1` and the same for `c'`.
* `slot_sign_separation`: for a product `D = KProd K ns Fm` in the stable range, a factor `i`, a
  cubic module `T = T₁ ⊗ T₂ ⊗ T₃` of basic modules and a module `M = S₁ ⊗ S₂` of degree at most
  two (basic or trivial factors), some `c ∈ K[D]` acts on `T` as `(-1)^{a_i}` and on `M` as
  `(-1)^{b_i}`, where `a_i`, `b_i` count the positions belonging to factor `i`.

All proved from the statement of `family_derived_transfer`.
-/

namespace GroupIso.Classical.P6bPrSteps

open Matrix Module GroupIso GroupIso.Classical
open scoped TensorProduct

/-! ## The central sign in the enveloping algebra of one factor -/

section Factor

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

/-- An element of the additive closure of the image of `ρ` is the action of an element of
`K[H]`. -/
theorem exists_asAlgebraHom_of_mem_closure {H W : Type} [Group H] [AddCommGroup W] [Module K W]
    (ρ : Representation K H W) {A : Module.End K W}
    (hA : A ∈ AddSubgroup.closure (Set.range ρ)) : ∃ c : MonoidAlgebra K H, ρ.asAlgebraHom c = A := by
  induction hA using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨h, rfl⟩ := hx
    exact ⟨MonoidAlgebra.of K H h, Representation.asAlgebraHom_of ρ h⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    exact ⟨c + d, by rw [map_add, hc, hd]⟩
  | neg x _ hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨-c, by rw [map_neg, hc]⟩

theorem neg_one_mem_formStab (σ : K →+* K) {n : ℕ} (J : Matrix (Fin n) (Fin n) K) :
    (-1 : GL (Fin n) K) ∈ formStab σ J := by
  show (((-1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map σ)ᵀ * J *
    ((-1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) = J
  simp [Matrix.map_neg, Matrix.map_one]

theorem neg_one_mem_oG {n : ℕ} (Q : QuadraticForm K (Fin n → K)) : (-1 : GL (Fin n) K) ∈ oG Q := by
  intro v
  simp [Matrix.neg_mulVec]

/-- **The central sign acts through the derived group** (`tensor:insertion-support`, from
`family:derived-transfer`): on a tensor module of shape `Z` of degree at most `3`, the action of
`-I` is the action of some element of `K[F.derived]`. -/
theorem neg_one_mem_envFp [Fintype K] [CharP K p] (hp : p ≠ 2) {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hn : 15 ≤ n)
    (Z : TensorShape) (hZ : Z.degree ≤ 3) :
    ∃ c : MonoidAlgebra K F.derived,
      Representation.asAlgebraHom
        ((glTensorRep (K := K) (F := K) p n Z).comp F.derived.subtype) c =
        glTensorRep (K := K) (F := K) p n Z (-1) := by
  set ρ := glTensorRep (K := K) (F := K) p n Z
  obtain ⟨hSL, hSU, hO⟩ := family_derived_transfer (K := K) (p := p) n 3 Z hZ
  -- membership of `-I` in the closure of the image of the full group
  have hfull : ∀ (H : Subgroup (GL (Fin n) K)), (-1 : GL (Fin n) K) ∈ H →
      ρ (-1) ∈ envFp (ρ.comp H.subtype) := fun H hH =>
    AddSubgroup.subset_closure ⟨⟨-1, hH⟩, rfl⟩
  refine exists_asAlgebraHom_of_mem_closure _ ?_
  change ρ (-1) ∈ envFp (ρ.comp F.derived.subtype)
  cases F with
  | linear =>
    rw [show (ClForm.linear : ClForm K n).derived = slG K n from rfl, hSL (by omega)]
    exact AddSubgroup.subset_closure ⟨-1, rfl⟩
  | symplectic J => exact hfull _ (neg_one_mem_formStab _ J)
  | unitary σ H =>
    rw [show (ClForm.unitary σ H : ClForm K n).derived = suG σ H from rfl, hSU σ H hV (by omega)]
    exact hfull _ (neg_one_mem_formStab _ H)
  | orthogonal Q =>
    rw [show (ClForm.orthogonal Q : ClForm K n).derived = omegaG Q from rfl, hO hp Q hV hn]
    exact hfull _ (neg_one_mem_oG Q)

theorem neg_one_pow_prime_pow (hp : p ≠ 2) (r : ℕ) : (-1 : K) ^ p ^ r = -1 :=
  Odd.neg_one_pow ((Fact.out : p.Prime).odd_of_ne_two hp).pow

omit [Fact p.Prime] in
theorem glToF_neg_one {n : ℕ} :
    (glToF (K := K) (F := K) n (-1 : GL (Fin n) K)) = -1 := by
  simp [glToF, Algebra.algebraMap_self]

/-- **One element of `K[F.derived]` for the joint shape `[c, c']`** (`tensor:insertion-support`: "on the
sum of the tensor products being compared"): its component matrices are `(-1)^{|c|} • 1` and
`(-1)^{|c'|} • 1`. -/
theorem comp_sign_identity [Fintype K] [CharP K p] (hp : p ≠ 2) {n : ℕ} (F : ClForm K n) (hV : F.Valid) (hn : 15 ≤ n)
    (c c' : Component) (hc : c.length ≤ 3) (hc' : c'.length ≤ 3) :
    ∃ x : MonoidAlgebra K F.derived,
      (∑ g ∈ x.coeff.support, x.coeff g •
        compMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n (g : GL (Fin n) K)) c =
        ((-1 : K) ^ c.length) • 1) ∧
      (∑ g ∈ x.coeff.support, x.coeff g •
        compMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n (g : GL (Fin n) K)) c' =
        ((-1 : K) ^ c'.length) • 1) := by
  have hZ : TensorShape.degree [c, c'] ≤ 3 := by
    simp only [TensorShape.degree, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
    omega
  obtain ⟨x, hx⟩ := neg_one_mem_envFp hp F hV hn [c, c'] hZ
  refine ⟨x, ?_⟩
  -- the matrix identity on the whole shape
  have hmat : ∑ g ∈ x.coeff.support, x.coeff g •
      shapeMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n (g : GL (Fin n) K)) [c, c'] =
      shapeMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n (-1 : GL (Fin n) K)) [c, c'] := by
    apply Matrix.toLin'.injective
    rw [map_sum]
    simp only [map_smul]
    have h1 := hx
    simp only [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, Finsupp.sum] at h1
    exact h1
  rw [glToF_neg_one] at hmat
  simp only [shapeMat] at hmat
  have e1 := blockSum_sum (a := compDim (fun _ => n) c) (b := shapeDim (fun _ => n) [c'])
    x.coeff.support x.coeff
    (fun g => compMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n (g : GL (Fin n) K)) c)
    (fun g => blockSum
      (compMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n (g : GL (Fin n) K)) c')
      (1 : Matrix (Fin 0) (Fin 0) K))
  obtain ⟨h1, h2⟩ := blockSum_inj (e1.symm.trans hmat)
  have e2 := blockSum_sum (a := compDim (fun _ => n) c') (b := 0)
    x.coeff.support x.coeff
    (fun g => compMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n (g : GL (Fin n) K)) c')
    (fun _ => (1 : Matrix (Fin 0) (Fin 0) K))
  obtain ⟨h2, -⟩ := blockSum_inj (e2.symm.trans h2)
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  rw [compMat_neg_one p n hp0 (neg_one_pow_prime_pow hp)] at h1 h2
  exact ⟨h1, h2⟩

end Factor

/-! ## Positions of a tensor product -/

section Positions

variable {p : ℕ} {K : Type} [Field K] {H : Type} [Group H] {n : ℕ}

/-- The data of one position of a tensor product of matrix representations of `H`, relative to a
family `M g` of natural matrices: if `S` holds, the position is the factor `f` read through the
injective coordinate change `κ`; otherwise the position is trivial. -/
def PosData (M : H → ℕ → Matrix (Fin n) (Fin n) K) {a : ℕ} (ψ : H →* GL (Fin a) K) (S : Prop)
    (f : Factor) (κ : Fin a → Fin n) : Prop :=
  (S → ∀ g x y, ((ψ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) x y =
    factorMat p (fun _ => n) (M g) f (κ x) (κ y)) ∧ (S → Function.Injective κ) ∧
  (¬S → ∀ g x y, ((ψ g : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) x y = if x = y then 1 else 0)

theorem PosData.congr {M : H → ℕ → Matrix (Fin n) (Fin n) K} {a : ℕ} {ψ : H →* GL (Fin a) K}
    {S S' : Prop} {f : Factor} {κ : Fin a → Fin n} (h : PosData (p := p) M ψ S f κ) (e : S ↔ S') :
    PosData (p := p) M ψ S' f κ :=
  ⟨fun hS => h.1 (e.2 hS), fun hS => h.2.1 (e.2 hS), fun hS => h.2.2 (fun h' => hS (e.1 h'))⟩

theorem PosData.w_in {M : H → ℕ → Matrix (Fin n) (Fin n) K} {a : ℕ} {ψ : H →* GL (Fin a) K}
    {S : Prop} {f : Factor} {κ : Fin a → Fin n} (h : PosData (p := p) M ψ S f κ) (hS : S)
    (x y : Fin a) : (if x = y then (1 : K) else 0) = if κ x = κ y then 1 else 0 := by
  simp only [(h.2.1 hS).eq_iff]

/-- **A cubic tensor product on which `c` acts by a sign**: the positions in `S` form the
component `[F j : j ∈ S]`, on which `c` acts as `ε`; the other positions are trivial. -/
theorem cube_sign {a b c : ℕ} (M : H → ℕ → Matrix (Fin n) (Fin n) K)
    (ψ₁ : H →* GL (Fin a) K) (ψ₂ : H →* GL (Fin b) K) (ψ₃ : H →* GL (Fin c) K)
    (S : Finset (Fin 3)) (F : Fin 3 → Factor) (κ₁ : Fin a → Fin n) (κ₂ : Fin b → Fin n)
    (κ₃ : Fin c → Fin n) (h₁ : PosData (p := p) M ψ₁ (0 ∈ S) (F 0) κ₁)
    (h₂ : PosData (p := p) M ψ₂ (1 ∈ S) (F 1) κ₂) (h₃ : PosData (p := p) M ψ₃ (2 ∈ S) (F 2) κ₃)
    (x : MonoidAlgebra K H) (ε : K)
    (hid : ∑ g ∈ x.coeff.support, x.coeff g • compMat p (fun _ => n) (M g)
      (List.ofFn fun k : Fin S.card => F (S.equivFin.symm k)) = ε • 1) :
    ((matRep ψ₁).tprod ((matRep ψ₂).tprod (matRep ψ₃))).asAlgebraHom x = ε • 1 := by
  refine cube_asAlgebraHom_eq_smul ψ₁ ψ₂ ψ₃ x ε fun a₁ b₁ a₂ b₂ a₃ b₃ => ?_
  let w : Fin 3 → H → K := ![fun g => ((ψ₁ g : GL (Fin a) K) : Matrix _ _ K) a₁ b₁,
    fun g => ((ψ₂ g : GL (Fin b) K) : Matrix _ _ K) a₂ b₂,
    fun g => ((ψ₃ g : GL (Fin c) K) : Matrix _ _ K) a₃ b₃]
  let δ : Fin 3 → K := ![if a₁ = b₁ then 1 else 0, if a₂ = b₂ then 1 else 0,
    if a₃ = b₃ then 1 else 0]
  let a' : Fin 3 → Fin n := ![κ₁ a₁, κ₂ a₂, κ₃ a₃]
  let b' : Fin 3 → Fin n := ![κ₁ b₁, κ₂ b₂, κ₃ b₃]
  have hout : ∀ j ∉ S, ∀ g, w j g = δ j := by
    intro j hj g
    fin_cases j
    · exact h₁.2.2 hj g a₁ b₁
    · exact h₂.2.2 hj g a₂ b₂
    · exact h₃.2.2 hj g a₃ b₃
  have hw : ∀ j ∈ S, ∀ g, w j g = factorMat p (fun _ => n) (M g) (F j) (a' j) (b' j) := by
    intro j hj g
    fin_cases j
    · exact h₁.1 hj g a₁ b₁
    · exact h₂.1 hj g a₂ b₂
    · exact h₃.1 hj g a₃ b₃
  have hδ : ∀ j ∈ S, δ j = if a' j = b' j then 1 else 0 := by
    intro j hj
    fin_cases j
    · exact h₁.w_in hj a₁ b₁
    · exact h₂.w_in hj a₂ b₂
    · exact h₃.w_in hj a₃ b₃
  have hin : ∑ g ∈ x.coeff.support, x.coeff g * ∏ j ∈ S, w j g = ε * ∏ j ∈ S, δ j := by
    rw [Finset.prod_congr rfl hδ]
    rw [← comp_identity_finset p n x.coeff.support x.coeff M F S ε hid a' b']
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_congr rfl fun j hj => hw j hj g]
  have key := sum_prod_split x.coeff.support x.coeff w δ S ε hout hin
  simpa [w, δ, Fin.prod_univ_three, mul_assoc] using key

/-- The same for a tensor product of two positions. -/
theorem sq_sign {a b : ℕ} (M : H → ℕ → Matrix (Fin n) (Fin n) K)
    (ψ₁ : H →* GL (Fin a) K) (ψ₂ : H →* GL (Fin b) K)
    (S : Finset (Fin 2)) (F : Fin 2 → Factor) (κ₁ : Fin a → Fin n) (κ₂ : Fin b → Fin n)
    (h₁ : PosData (p := p) M ψ₁ (0 ∈ S) (F 0) κ₁) (h₂ : PosData (p := p) M ψ₂ (1 ∈ S) (F 1) κ₂)
    (x : MonoidAlgebra K H) (ε : K)
    (hid : ∑ g ∈ x.coeff.support, x.coeff g • compMat p (fun _ => n) (M g)
      (List.ofFn fun k : Fin S.card => F (S.equivFin.symm k)) = ε • 1) :
    ((matRep ψ₁).tprod (matRep ψ₂)).asAlgebraHom x = ε • 1 := by
  refine sq_asAlgebraHom_eq_smul ψ₁ ψ₂ x ε fun a₁ b₁ a₂ b₂ => ?_
  let w : Fin 2 → H → K := ![fun g => ((ψ₁ g : GL (Fin a) K) : Matrix _ _ K) a₁ b₁,
    fun g => ((ψ₂ g : GL (Fin b) K) : Matrix _ _ K) a₂ b₂]
  let δ : Fin 2 → K := ![if a₁ = b₁ then 1 else 0, if a₂ = b₂ then 1 else 0]
  let a' : Fin 2 → Fin n := ![κ₁ a₁, κ₂ a₂]
  let b' : Fin 2 → Fin n := ![κ₁ b₁, κ₂ b₂]
  have hout : ∀ j ∉ S, ∀ g, w j g = δ j := by
    intro j hj g
    fin_cases j
    · exact h₁.2.2 hj g a₁ b₁
    · exact h₂.2.2 hj g a₂ b₂
  have hw : ∀ j ∈ S, ∀ g, w j g = factorMat p (fun _ => n) (M g) (F j) (a' j) (b' j) := by
    intro j hj g
    fin_cases j
    · exact h₁.1 hj g a₁ b₁
    · exact h₂.1 hj g a₂ b₂
  have hδ : ∀ j ∈ S, δ j = if a' j = b' j then 1 else 0 := by
    intro j hj
    fin_cases j
    · exact h₁.w_in hj a₁ b₁
    · exact h₂.w_in hj a₂ b₂
  have hin : ∑ g ∈ x.coeff.support, x.coeff g * ∏ j ∈ S, w j g = ε * ∏ j ∈ S, δ j := by
    rw [Finset.prod_congr rfl hδ]
    rw [← comp_identity_finset p n x.coeff.support x.coeff M F S ε hid a' b']
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.prod_congr rfl fun j hj => hw j hj g]
  have key := sum_prod_split x.coeff.support x.coeff w δ S ε hout hin
  simpa [w, δ, Fin.prod_univ_two] using key

end Positions

/-! ## The slot modules of a product -/

section Slots

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {t : ℕ} {ns : Fin t → ℕ}
  {Fm : ∀ i, ClForm K (ns i)}

/-- The tensor factor of a slot `(i, r, dual)`: dual if `dual`, twisted by `r`. -/
def fac (s : Slot t) : Factor := ⟨0, s.2.2, s.2.1⟩

omit [Fact p.Prime] in
/-- The twisted dual matrix of `g` is the factor matrix of `⟨0, dual, r⟩` at `g`. -/
theorem twistDual_eq_factorMat [Fact p.Prime] (n r : ℕ) (d : Bool) (g : GL (Fin n) K) :
    ((twistDualHom p n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      factorMat p (fun _ => n) (fun _ => glToF (K := K) (F := K) n g) ⟨0, d, r⟩ := by
  have hT : (glToF (K := K) (F := K) n g).map (· ^ p ^ r) =
      ((twistHom p n r g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) := by
    ext x y
    simp [glToF, twistHom, Matrix.GeneralLinearGroup.map, iterateFrobenius_def]
  unfold factorMat
  cases d with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hT]
    rfl
  | true =>
    simp only [↓reduceIte]
    rw [hT]
    simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply, dualHom,
      MonoidHom.coe_mk, OneHom.coe_mk, Units.val_mk]
    rw [Matrix.coe_units_inv]

/-- The coordinate change `Fin (ns s.1) → Fin (ns i)` (the identity when `s.1 = i`). -/
def dcast (i : Fin t) (hn : 0 < ns i) (s : Slot t) (x : Fin (ns s.1)) : Fin (ns i) :=
  if h : s.1 = i then Fin.cast (congrArg ns h) x else ⟨0, hn⟩

/-- The natural matrices of the factor `i`. -/
noncomputable abbrev natM (i : Fin t) : (Fm i).derived → ℕ → Matrix (Fin (ns i)) (Fin (ns i)) K :=
  fun g _ => glToF (K := K) (F := K) (ns i) (g : GL (Fin (ns i)) K)

/-- The embedding of the factor `i` into the product. -/
abbrev embI (i : Fin t) : (Fm i).derived →* KProd K ns Fm :=
  MonoidHom.mulSingle (fun j => (Fm j).derived) i

/-- **A slot as a position** for the factor `i`: the factor `fac s` if `s` belongs to the factor
`i`, trivial otherwise. -/
theorem posData_slot (i : Fin t) (hn : 0 < ns i) (s : Slot t) :
    PosData (p := p) (natM (Fm := Fm) i) ((P6bPrSteps.slotHom (Fm := Fm) p s).comp (embI i))
      (s.1 = i) (fac s) (dcast i hn s) := by
  refine ⟨fun hs g x y => ?_, fun hs => ?_, fun hs g x y => ?_⟩
  · obtain ⟨k, r, d⟩ := s
    simp only at hs
    subst hs
    simp only [MonoidHom.comp_apply, MonoidHom.mulSingle_apply, dcast, ↓reduceDIte,
      Fin.cast_eq_self]
    rw [slotHom_mulSingle, twistDual_eq_factorMat]
    rfl
  · intro x y hxy
    unfold dcast at hxy
    split_ifs at hxy
    exact Fin.cast_injective _ hxy
  · have h1 : P6bPrSteps.slotHom (Fm := Fm) p s (Pi.mulSingle i g) = 1 := by
      simp [P6bPrSteps.slotHom, Pi.mulSingle_eq_of_ne hs]
    simp only [MonoidHom.comp_apply, MonoidHom.mulSingle_apply, h1, Units.val_one,
      Matrix.one_apply]

/-- The matrix representation of a basic or trivial slot. -/
noncomputable def oHom (p : ℕ) [Fact p.Prime] [CharP K p] :
    (o : Option (Slot t)) → KProd K ns Fm →* GL (Fin (o.elim 1 fun s => ns s.1)) K
  | none => 1
  | some s => P6bPrSteps.slotHom (Fm := Fm) p s

theorem slotRep_eq_matRep (o : Option (Slot t)) :
    slotRep (Fm := Fm) p o = matRep (oHom (Fm := Fm) p o) := by
  cases o with
  | none =>
    refine MonoidHom.ext fun g => LinearMap.ext fun v => ?_
    exact (Matrix.one_mulVec (v : Fin 1 → K)).symm
  | some s => rfl

/-- The coordinate change of a basic or trivial slot. -/
def κO (i : Fin t) (hn : 0 < ns i) : (o : Option (Slot t)) → Fin (o.elim 1 fun s => ns s.1) → Fin (ns i)
  | none => fun _ => ⟨0, hn⟩
  | some s => dcast i hn s

/-- **A basic or trivial slot as a position** for the factor `i`. -/
theorem posData_opt (i : Fin t) (hn : 0 < ns i) (o : Option (Slot t)) :
    PosData (p := p) (natM (Fm := Fm) i) ((oHom (Fm := Fm) p o).comp (embI i))
      (o.map Prod.fst = some i) ((o.map fac).getD ⟨0, false, 0⟩) (κO i hn o) := by
  cases o with
  | none =>
    refine ⟨fun h => by simp at h, fun h => by simp at h, fun _ g x y => ?_⟩
    simp only [oHom, MonoidHom.one_comp, MonoidHom.one_apply, Units.val_one, Matrix.one_apply]
  | some s =>
    exact (posData_slot i hn s).congr (by simp)

/-- **The central signs separate odd and even degree** (`tensor:insertion-support`). For a factor `i`
of a product in the stable range, in odd characteristic, some `c ∈ K[D]` acts on the cubic module
`T₁ ⊗ T₂ ⊗ T₃` as `(-1)^{a_i}` and on `S₁ ⊗ S₂` (basic or trivial factors) as `(-1)^{b_i}`, where
`a_i`, `b_i` are the numbers of positions belonging to the factor `i`: the image of the element of
`K[D_i]` acting on the joint sum as the central sign `-I` of the full group of the factor `i`
(`comp_sign_identity`). -/
theorem slot_sign_separation [Fintype K] (hp : p ≠ 2) (hF : KProd.InRange Fm 64 32) (i : Fin t)
    (s₁ s₂ s₃ : Slot t) (o₁ o₂ : Option (Slot t)) :
    ∃ c : MonoidAlgebra K (KProd K ns Fm),
      (cubeRep (sRep (Fm := Fm) p s₁) (sRep (Fm := Fm) p s₂)
        (sRep (Fm := Fm) p s₃)).asAlgebraHom c =
        ((-1 : K) ^ (Finset.univ.filter fun j : Fin 3 => (![s₁, s₂, s₃] j).1 = i).card) • 1 ∧
      ((slotRep (Fm := Fm) p o₁).tprod (slotRep (Fm := Fm) p o₂)).asAlgebraHom c =
        ((-1 : K) ^ (Finset.univ.filter fun j : Fin 2 =>
          (![o₁, o₂] j).map Prod.fst = some i).card) • 1 := by
  obtain ⟨hV, hn, -⟩ := hF i
  have hn0 : 0 < ns i := by omega
  set ST := Finset.univ.filter fun j : Fin 3 => (![s₁, s₂, s₃] j).1 = i with hST
  set SM := Finset.univ.filter fun j : Fin 2 => (![o₁, o₂] j).map Prod.fst = some i with hSM
  let FT : Fin 3 → Factor := fun j => fac (![s₁, s₂, s₃] j)
  let FM : Fin 2 → Factor := fun j => ((![o₁, o₂] j).map fac).getD ⟨0, false, 0⟩
  have hcT : (List.ofFn fun k : Fin ST.card => FT (ST.equivFin.symm k)).length ≤ 3 := by
    rw [List.length_ofFn]; exact (Finset.card_le_univ _).trans (by simp)
  have hcM : (List.ofFn fun k : Fin SM.card => FM (SM.equivFin.symm k)).length ≤ 3 := by
    rw [List.length_ofFn]; exact (Finset.card_le_univ _).trans (by simp)
  obtain ⟨x, hxT, hxM⟩ := comp_sign_identity hp (Fm i) hV (by omega) _ _ hcT hcM
  rw [List.length_ofFn] at hxT hxM
  refine ⟨liftMap (embI (Fm := Fm) i) x, ?_, ?_⟩
  · rw [asAlgebraHom_liftMap]
    exact cube_sign (p := p) (natM (Fm := Fm) i) _ _ _ ST FT _ _ _
      ((posData_slot i hn0 s₁).congr (by simp [hST]))
      ((posData_slot i hn0 s₂).congr (by simp [hST]))
      ((posData_slot i hn0 s₃).congr (by simp [hST])) x _ hxT
  · rw [asAlgebraHom_liftMap, slotRep_eq_matRep, slotRep_eq_matRep]
    exact sq_sign (p := p) (natM (Fm := Fm) i) _ _ SM FM _ _
      ((posData_opt i hn0 o₁).congr (by simp [hSM]))
      ((posData_opt i hn0 o₂).congr (by simp [hSM])) x _ hxM

end Slots

end GroupIso.Classical.P6bPrSteps
