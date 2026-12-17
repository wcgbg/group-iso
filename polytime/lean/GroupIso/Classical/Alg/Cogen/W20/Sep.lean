import GroupIso.Classical.Alg.Cogen.W20.Glue
import GroupIso.Classical.Alg.Cogen.W20.SLPieces
import GroupIso.Classical.Alg.Cogen.W20.Descent
import GroupIso.Classical.Alg.Cogen.W16.TypeNat
import GroupIso.Classical.Alg.Cogen.W15.FieldSplit
import GroupIso.Classical.Alg.Cogen.W4.FieldSpec

/-!
# Separating the square, dual-square and adjoint components of a special linear factor

A helper for `W17Cogen.envCoverK_fqOut_linear` (`family:binary-images`), namespace
`GroupIso.W20CogenSL`.

"Disjoint composition types separate by the two-sided Chinese remainder argument. [...] distinct
Frobenius conjugates share no nontrivial simple type. That construction separates their full
defining-field augmentation ideals" (`family:binary-images`). Let `a` be a special linear factor,
`p = 2`, with field `K = F_{2^f}` and natural module `V = K^n` (the field data of `W4Cogen`:
`natRep` maps `D` onto `SL_n(K)`, `W16Cogen.natRep_typed`). The components of the block of `a`
are `V^{δ₁} ⊗_{F_2} V^{δ₂}` (`δ = true`: the dual); over `K` they split into the twisted products
`V_{δ₁}^{[i]} ⊗_K V_{δ₂}^{[j]}` (`W15Cogen.twistSplit`). For each `δ`, the twisted squares
(`δ₁ = δ₂ = δ`) are composition-disjoint from all the other twisted products
(`sq_compDisjoint`), so some `z ∈ K[D]` acts as `1` on the former and `0` on the latter
(`exists_sep_family`), and the trace descent (`trace_descent`) gives `e_δ ∈ F_2[D]` acting as the
identity on every component `V^δ ⊗ V^δ` and as `0` on every other component of the block
(`sq_idem`).

* `dualAt`, `adjB`, `sqB`: the classes of the components of degree two.
* `mul_single_mul_transpose_apply`, `kron_apply_fpf`, `kron_sum_eq`: matrix entries.
* `twistDualHom_val`: a basic module as an entrywise Frobenius power.
* `sq_idem`: the separating elements.

All proved; the cited inputs are `Cited.steinberg_eqTwist_disjoint`,
`Cited.steinberg_twistProduct_absIrred` and `Cited.steinberg_leviSquare_disjoint`
(`SLPieces.lean`).
-/

namespace GroupIso.W20CogenSL

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W4Cogen GroupIso.MatrixGroup

/-- The duality bit of the factor at position `i` of a component. -/
def dualAt (c : Component) (i : ℕ) : Bool := (c.getD i ⟨0, false, 0⟩).dual

/-- **An adjoint component** `V^{(∗)} ⊗ V^{(∗)}` with one dual factor. -/
def adjB (c : Component) : Bool := xor (dualAt c 0) (dualAt c 1)

/-- **A square component**: both factors natural (`δ = false`) or both dual (`δ = true`). -/
def sqB (δ : Bool) (c : Component) : Bool := (dualAt c 0 == δ) && (dualAt c 1 == δ)

/-! ### Matrix entries -/

section Entries

variable {R : Type*} [CommRing R] {d : ℕ}

theorem mul_single_mul_transpose_apply (A B : Matrix (Fin d) (Fin d) R) (i j k l : Fin d) :
    (A * single k l (1 : R) * Bᵀ) i j = A i k * B j l := by
  have e1 : ∀ x, (A * single k l (1 : R)) i x = if x = l then A i k else 0 := by
    intro x
    split_ifs with hx
    · subst hx; rw [mul_single_apply_same, mul_one]
    · simp [mul_single_apply_of_ne, hx]
  simp only [Matrix.mul_apply (M := A * single k l (1 : R)), e1, Matrix.transpose_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem kron_apply_fpf {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R)
    (i k : Fin a) (j l : Fin b) :
    kron A B (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) = A i k * B j l := by
  simp [kron, Matrix.reindex_apply, Matrix.submatrix_apply, kroneckerMap_apply]

theorem one_apply_fpf {a b : ℕ} (i k : Fin a) (j l : Fin b) :
    (1 : Matrix (Fin (a * b)) (Fin (a * b)) R) (finProdFinEquiv (i, j)) (finProdFinEquiv (k, l)) =
      (1 : Matrix (Fin a) (Fin a) R) i k * (1 : Matrix (Fin b) (Fin b) R) j l := by
  simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, ite_and]
  split_ifs <;> simp

/-- **From the action on `Mat(d)` to the Kronecker coordinates of a component.** -/
theorem kron_sum_eq {G : Type*} (s : Finset G) (t : G → R) (B₁ B₂ : G → Matrix (Fin d) (Fin d) R)
    (ε : R) (h : ∀ X, ∑ g ∈ s, t g • (B₁ g * X * (B₂ g)ᵀ) = ε • X) :
    ∑ g ∈ s, t g • kron (B₁ g) (kron (B₂ g) (1 : Matrix (Fin 1) (Fin 1) R)) = ε • 1 := by
  ext u v
  obtain ⟨⟨i, w⟩, rfl⟩ := finProdFinEquiv.surjective u
  obtain ⟨⟨j, z₁⟩, rfl⟩ := finProdFinEquiv.surjective w
  obtain ⟨⟨k, w'⟩, rfl⟩ := finProdFinEquiv.surjective v
  obtain ⟨⟨l, z₂⟩, rfl⟩ := finProdFinEquiv.surjective w'
  have hz : z₁ = z₂ := Subsingleton.elim _ _
  subst hz
  have hX := congrFun (congrFun (h (single k l 1)) i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_single_mul_transpose_apply]
    at hX
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kron_apply_fpf, one_apply_fpf,
    Matrix.one_apply_eq, mul_one]
  rw [hX, single_apply]
  by_cases h1 : i = k <;> by_cases h2 : j = l <;> simp [h1, h2, Matrix.one_apply, eq_comm]

end Entries

/-! ### Basic modules as Frobenius powers -/

section Twist

variable {K : Type} [Field K] [CharP K 2] {n : ℕ}

theorem twistDualHom_val (i : ℕ) (δ : Bool) (u : GL (Fin n) K) :
    (twistDualHom 2 n i δ u : Matrix (Fin n) (Fin n) K) =
      ((if δ then dualHom n u else u : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map
        (iterateFrobenius K 2 i) := by
  cases δ
  · rfl
  · simp only [twistDualHom, ↓reduceIte, MonoidHom.comp_apply]
    change (((twistHom 2 n i u)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ =
      (((u⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ).map (iterateFrobenius K 2 i)
    rw [twistHom_inv, Matrix.transpose_map]
    rfl

end Twist

/-! ### The separating elements -/

variable (I : ReprRedInst) [Fact I.p.Prime]

theorem kerTypeRep_eq_natMat (a : ℕ) (δ : Bool) (g : I.grp) :
    ((I.kerTypeRep (some (a, δ)) g : GL _ _) : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) =
      natMat I a δ g := by
  cases δ <;> rfl

/-- **The square idempotents** (`family:binary-images`): for a special linear factor `a` in
characteristic two and `δ ∈ {natural, dual}`, some `e ∈ F_2[D]` acts as the identity on every
component `V_a^δ ⊗ V_a^δ` and as `0` on every other component of the block of `a`. -/
theorem sq_idem (hI : I.Valid) (hp : I.p = 2) (a : ℕ)
    (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (hlin : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, W16Cogen.clKind (Fs ⟨a, ha⟩).form = .SL) (δ : Bool) :
    ∃ e : kD I, ∀ c ∈ I.shape, actM I (W11Cogen.compRep I c) e = if sqB δ c then 1 else 0 := by
  classical
  by_cases hne : I.shape = []
  · exact ⟨0, fun c hc => by rw [hne] at hc; exact absurd hc List.not_mem_nil⟩
  obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil _ hne
  have ha : a < I.t := by
    obtain ⟨hne', hidx⟩ := (W12Cogen.blockB_iff a c₀).1 (hZ c₀ hc₀).1
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hne'
    rw [← hidx f hf]
    exact hI.factors c₀ hc₀ f hf
  -- the field of the factor
  set F := coordField I.p (iPoly I a) with hFdef
  have hFv : F.Valid := field_valid I hI ha
  have : Fact (Irreducible F.toPoly) := ⟨hFv.irreducible⟩
  let _ : Fintype F.K := Module.fintypeOfFintype (FqLA.powBasis hFv)
  have hcard : Fintype.card F.K = I.p ^ F.deg := card_K hFv
  have hcard2 : Fintype.card F.K = 2 ^ F.deg := by rw [hcard, hp]
  have hdeg : 1 ≤ F.deg := hFv.deg_pos
  set n := iN I a with hndef
  set ρ := natRep I hI ha with hρdef
  let ρM : Bool → I.grp → Matrix (Fin n) (Fin n) F.K := fun d g =>
    ((if d then dualHom n (ρ g) else ρ g : GL (Fin n) F.K) : Matrix (Fin n) (Fin n) F.K)
  -- the separating element of `K[D]` (characteristic two)
  obtain ⟨z, hz⟩ : ∃ z : MonoidAlgebra F.K I.grp, ∀ (d₁ d₂ : Bool) (i j : ℕ)
      (Y : Matrix (Fin n) (Fin n) F.K),
      ∑ g ∈ z.coeff.support, z.coeff g • ((ρM d₁ g).map (fun x => x ^ 2 ^ i) * Y *
        ((ρM d₂ g).map (fun x => x ^ 2 ^ j))ᵀ) =
        (if d₁ = δ ∧ d₂ = δ then (1 : F.K) else 0) • Y := by
    have : CharP F.K 2 := W3Cogen.charP_K F hp
    -- the natural dimension and the image of `D`
    obtain ⟨Fs, Φ, hw⟩ := hI.classical
    have hn : 64 ≤ n := by
      let _ : Algebra (ZMod I.p) (Fs ⟨a, ha⟩).K := ZMod.algebra (Fs ⟨a, ha⟩).K I.p
      obtain ⟨-, -, -, -, hn', -⟩ := witness_key I hI hw ha
      rw [hndef, hn']
      exact (hw.1 ⟨a, ha⟩).2.1
    have htyped := W16Cogen.natRep_typed I hI ha hw
    rw [hlin Fs Φ hw ha] at htyped
    have hmem : ∀ g, ρ g ∈ (ClForm.linear : ClForm F.K n).derived := fun g => by
      have h1 : ρ g ∈ (ρ.range : Set (GL (Fin n) F.K)) := ⟨g, rfl⟩
      rw [htyped] at h1
      exact MonoidHom.mem_ker.2 (Units.ext h1)
    let σ : I.grp →* (ClForm.linear : ClForm F.K n).derived := ρ.codRestrict _ hmem
    have hσv : ∀ g, ((σ g : (ClForm.linear : ClForm F.K n).derived) : GL (Fin n) F.K) = ρ g :=
      fun _ => rfl
    have hσ : Function.Surjective σ := by
      rintro ⟨h, hh⟩
      have h1 : h ∈ (ρ.range : Set (GL (Fin n) F.K)) := by
        rw [htyped]
        exact congrArg Units.val (MonoidHom.mem_ker.1 hh)
      obtain ⟨g, hg⟩ := h1
      exact ⟨g, Subtype.ext hg⟩
    -- the twisted pieces over `K`
    let Pc : ℕ → Bool → ℕ → Bool → Representation F.K I.grp (Matrix (Fin n) (Fin n) F.K) :=
      fun i d₁ j d₂ => (slPair (K := F.K) (n := n) i d₁ j d₂).comp σ
    obtain ⟨z, hz1, hz0⟩ := exists_sep_family (k := F.K) (G := I.grp)
      (fun ij : Fin F.deg × Fin F.deg => Pc ij.1 δ ij.2 δ)
      (fun x : {x : Fin F.deg × Fin F.deg × Bool × Bool // ¬(x.2.2.1 = δ ∧ x.2.2.2 = δ)} =>
        Pc x.1.1 x.1.2.2.1 x.1.2.1 x.1.2.2.2)
      (fun ij x => compDisjoint_comp_surj σ hσ (sq_compDisjoint hn hcard2 δ ij.1.2 ij.2.2
        x.1.1.2 x.1.2.1.2 _ _ x.2))
    have hact : ∀ (τ : Representation F.K I.grp (Matrix (Fin n) (Fin n) F.K)) Y,
        τ.asAlgebraHom z Y = ∑ g ∈ z.coeff.support, z.coeff g • τ g Y := by
      intro τ Y
      rw [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply]
      simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]
    have hfr : ∀ (d : Bool) (i : ℕ) (g : I.grp), (twistDualHom 2 n (i % F.deg) d (ρ g) :
        Matrix (Fin n) (Fin n) F.K) = (ρM d g).map (fun x => x ^ 2 ^ i) := by
      intro d i g
      rw [twistDualHom_val]
      ext x y
      simp only [map_apply, iterateFrobenius_def]
      have := (fr_mod (p := 2) hcard2 i (ρM d g x y)).symm
      simp only [fr_apply] at this
      exact this
    refine ⟨z, fun d₁ d₂ i j Y => ?_⟩
    let i' : Fin F.deg := ⟨i % F.deg, Nat.mod_lt _ hdeg⟩
    let j' : Fin F.deg := ⟨j % F.deg, Nat.mod_lt _ hdeg⟩
    have hP : (Pc i' d₁ j' d₂).asAlgebraHom z Y =
        (if d₁ = δ ∧ d₂ = δ then (1 : F.K) else 0) • Y := by
      by_cases h : d₁ = δ ∧ d₂ = δ
      · simp only [h.1, h.2, and_self, ↓reduceIte, one_smul]
        have := hz1 (i', j')
        rw [this]
        rfl
      · simp only [h, ↓reduceIte, zero_smul]
        have := hz0 ⟨(i', j', d₁, d₂), h⟩
        rw [this]
        rfl
    rw [hact] at hP
    rw [← hP]
    refine Finset.sum_congr rfl fun g _ => ?_
    congr 1
    show _ = (slPair (K := F.K) (n := n) i' d₁ j' d₂ (σ g)) Y
    rw [slPair_apply, hσv, hfr d₁ i g, hfr d₂ j g]
  have : CharP F.K I.p := W3Cogen.charP_K F rfl
  let ε : Bool → Bool → ZMod I.p := fun d₁ d₂ => if d₁ = δ ∧ d₂ = δ then 1 else 0
  have key : ∀ (d₁ d₂ : Bool) (i j : ℕ) (Y : Matrix (Fin n) (Fin n) F.K),
      ∑ g ∈ z.coeff.support, z.coeff g • ((ρM d₁ g).map (fr (p := I.p) i) * Y *
        ((ρM d₂ g).map (fr (p := I.p) j))ᵀ) = cL (p := I.p) (L := F.K) (ε d₁ d₂) • Y := by
    intro d₁ d₂ i j Y
    have h1 : ∀ (d : Bool) (r : ℕ) (g : I.grp), (ρM d g).map (fr (p := I.p) r) =
        (ρM d g).map (fun x => x ^ 2 ^ r) := by
      intro d r g
      ext x y
      simp only [map_apply, fr_apply, hp]
    simp only [h1]
    rw [hz]
    congr 1
    by_cases h : d₁ = δ ∧ d₂ = δ
    · simp [ε, h]
    · simp [ε, h]
  -- the coordinates of the natural module and its dual
  have hB : ∀ d : Bool, ∃ E : FMat, I.BasicOK F n (some (a, d)) E
      ((if d then (dualHom n).comp ρ else ρ : I.grp →* GL (Fin n) F.K)) := by
    intro d
    cases d
    · exact ⟨_, basicOK_nat I hI ha⟩
    · exact ⟨_, basicOK_dual I hI ha⟩
  choose E hE using hB
  have hU : ∀ d, CoordBij (p := I.p) (coordMat F n (I.d a) (E d)) := fun d =>
    coordBij_of_bijective (hE d).2.1
  have hint : ∀ d g, coordMat F n (I.d a) (E d) * (natMat I a d g).map cL =
      ρM d g * coordMat F n (I.d a) (E d) := by
    intro d g
    refine coordMat_intertwine _ _ fun v => ?_
    have := (hE d).2.2 g v
    cases d <;> simpa [natMat, ρM] using this
  -- the trace descent
  obtain ⟨μ, hμ⟩ := exists_trace_one (p := I.p) hcard hdeg
  let t : I.grp → ZMod I.p := fun g => Algebra.trace (ZMod I.p) F.K (μ * z.coeff g)
  have hdesc : ∀ d₁ d₂ (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)),
      ∑ g ∈ z.coeff.support, t g • (natMat I a d₁ g * X * (natMat I a d₂ g)ᵀ) = ε d₁ d₂ • X :=
    fun d₁ d₂ X => trace_descent hcard (hU d₁) (hU d₂) (natMat I a d₁) (natMat I a d₂) (ρM d₁)
      (ρM d₂) (hint d₁) (hint d₂) _ _ (ε d₁ d₂) (key d₁ d₂) μ hμ X
  refine ⟨∑ g ∈ z.coeff.support, t g • MonoidAlgebra.of (ZMod I.p) I.grp g, fun c hc => ?_⟩
  -- the components of the block
  obtain ⟨hcb, hc2⟩ := hZ c hc
  obtain ⟨-, hidx⟩ := (W12Cogen.blockB_iff a c).1 hcb
  rcases c with _ | ⟨⟨i₁, d₁, t₁⟩, _ | ⟨⟨i₂, d₂, t₂⟩, _ | ⟨f, c⟩⟩⟩
  · simp at hc2
  · simp at hc2
  · have e1 : a = i₁ := (hidx ⟨i₁, d₁, t₁⟩ (by simp)).symm
    have e2 : a = i₂ := (hidx ⟨i₂, d₂, t₂⟩ (by simp)).symm
    subst e1 e2
    have hcomp : ∀ g, W11Cogen.compRep I [⟨a, d₁, t₁⟩, ⟨a, d₂, t₂⟩] g =
        kron (natMat I a d₁ g)
          (kron (natMat I a d₂ g) (1 : Matrix (Fin 1) (Fin 1) (ZMod I.p))) := by
      intro g
      rw [W12Cogen.compRep_cons, W12Cogen.compRep_cons, kerTypeRep_eq_natMat,
        kerTypeRep_eq_natMat]
      rfl
    rw [map_sum]
    simp only [map_smul, actM_of, hcomp]
    change (∑ x ∈ z.coeff.support, t x • kron (natMat I a d₁ x)
      (kron (natMat I a d₂ x) (1 : Matrix (Fin 1) (Fin 1) (ZMod I.p))) :
        Matrix (Fin (I.d a * (I.d a * 1))) (Fin (I.d a * (I.d a * 1))) (ZMod I.p)) =
      (if sqB δ [⟨a, d₁, t₁⟩, ⟨a, d₂, t₂⟩] = true then 1 else 0 :
        Matrix (Fin (I.d a * (I.d a * 1))) (Fin (I.d a * (I.d a * 1))) (ZMod I.p))
    rw [kron_sum_eq _ t _ _ (ε d₁ d₂) (hdesc d₁ d₂)]
    simp only [sqB, dualAt, List.getD_cons_zero, List.getD_cons_succ, ε]
    by_cases h1 : d₁ = δ <;> by_cases h2 : d₂ = δ <;> simp [h1, h2]
  · simp at hc2

end GroupIso.W20CogenSL
