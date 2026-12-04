import GroupIso.Classical.Alg.Cogen.W21SU.Std
import GroupIso.Prelim.TensorModule
import GroupIso.Classical.Alg.Cogen.W15.FieldSplit
import GroupIso.Classical.Alg.Cogen.W11.BasicOf
import GroupIso.Classical.Alg.Cogen.W19.UnitH1
import GroupIso.Classical.Alg.Cogen.W10.LinSpan

/-!
# The components of a special unitary factor in the coordinates of the standard model

A helper for `W20CogenSU.su_fqOut_injective_models` (`family:combined-characteristic-two-action`, `family:binary-acyclic`),
namespace `GroupIso.W21CogenSU`.

Let `a` be a factor of a reduction instance whose classical witness has a special unitary factor
`SU(σ, H)` at `a`, with field `K`, `|K| = p^e`, natural dimension `n` and natural representation
`ν = ClProd.nat` of the witness group. Over `F_p` every basic module of the factor `a` (the
natural module and its dual, in the coordinates of the instance) is isomorphic to the natural
module `K^n` itself: `IsBasicOf` (`W11Cogen.isBasicOf_facRep`) identifies it with a twisted
natural module or its dual, the dual of a twisted natural module is a twisted natural module
(`W19CogenTy.twistDual_conj`), and a Frobenius twist is undone by an entrywise Frobenius power,
which is `F_p`-linear (`exists_natCoord`). Hence every component `V_a^{(∗)} ⊗ V_a^{(∗)}` is
isomorphic, through `W15Cogen.twistSplit`, to the standard model `stdRep` of `Std.lean`
(`exists_compIso`).

* `twistDualHom_val`: the matrix of a basic factor action.
* `kron_flat_mulVec`, `compMat_flat`: a component acts on `Mat(d, F_p)` by `X ↦ A X Bᵀ`.
* `exists_natCoord`: `F_p`-coordinates of `K^n` intertwining the basic modules with `ν`.
* `exists_compIso`: the component as the standard model.

All proved; no citation.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix GroupIso.W15Cogen

section Mat

variable {K : Type*} [Field K] {n : ℕ}

/-- The matrix of a basic factor action. -/
theorem twistDualHom_val (p : ℕ) [Fact p.Prime] [CharP K p] (r : ℕ) (d : Bool)
    (g : GL (Fin n) K) :
    ((twistDualHom p n r d g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      if d then (((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).map fun z => z ^ p ^ r)ᵀ
      else (g : Matrix (Fin n) (Fin n) K).map fun z => z ^ p ^ r := by
  cases d
  · simp only [twistDualHom, Bool.false_eq_true, ↓reduceIte]
    exact twistHom_val p r g
  · simp only [twistDualHom, ↓reduceIte, MonoidHom.coe_comp, Function.comp_apply]
    change (((twistHom p n r g)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)ᵀ = _
    rw [← map_inv, twistHom_val]

end Mat

section Flat

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The decoding of the coordinates `Fin (d (d 1))` of a component of degree two. -/
def decE2 : Fin (d * (d * 1)) ≃ Fin d × Fin d where
  toFun k := ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).1)
  invFun ij := finProdFinEquiv (ij.1, finProdFinEquiv (ij.2, 0))
  left_inv k := by
    have h0 : (finProdFinEquiv.symm (finProdFinEquiv.symm k).2).2 = (0 : Fin 1) :=
      Subsingleton.elim _ _
    simp only
    rw [← h0, Prod.mk.eta, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  right_inv ij := by simp

/-- **The flattening** `Mat(d, R) ≃ R^{d (d 1)}`. -/
def flat2 : Matrix (Fin d) (Fin d) R ≃+ (Fin (d * (d * 1)) → R) where
  toFun X k := X (decE2 k).1 (decE2 k).2
  invFun v i j := v (decE2.symm (i, j))
  left_inv X := by ext i j; simp
  right_inv v := by funext k; simp
  map_add' X Y := by funext k; simp

theorem flat2_apply (X : Matrix (Fin d) (Fin d) R) (k : Fin (d * (d * 1))) :
    flat2 X k = X (decE2 k).1 (decE2 k).2 := rfl

theorem decE2_symm_apply (i j : Fin d) :
    (decE2.symm (i, j) : Fin (d * (d * 1))) = finProdFinEquiv (i, finProdFinEquiv (j, 0)) := rfl

theorem decE2_enc (i j : Fin d) :
    decE2 (finProdFinEquiv (i, finProdFinEquiv (j, (0 : Fin 1)))) = (i, j) :=
  decE2.apply_symm_apply (i, j)

/-- **The action of `kron A (kron B 1)` on `Mat(d, R)` is `X ↦ A X Bᵀ`.** -/
theorem kron_flat_mulVec (A B X : Matrix (Fin d) (Fin d) R) :
    kron A (kron B (1 : Matrix (Fin 1) (Fin 1) R)) *ᵥ flat2 X = flat2 (A * X * Bᵀ) := by
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := decE2.symm.surjective k
  simp only [Matrix.mulVec, dotProduct]
  rw [← decE2.symm.sum_comp]
  simp only [flat2_apply, Equiv.apply_symm_apply, decE2_symm_apply]
  simp only [kron, Matrix.reindex_apply, Matrix.submatrix_apply, decE2_symm_apply, decE2_enc,
    Equiv.symm_apply_apply, kroneckerMap_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Finset.sum_mul]
  have h1 : ∀ a b : Fin 1, (1 : Matrix (Fin 1) (Fin 1) R) a b = 1 := fun a b => by
    rw [Subsingleton.elim a b, Matrix.one_apply_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [h1]
  ring

end Flat

section Inst

/-- Rewriting the base of an iterated power. -/
theorem pow_pow_eq_of {M : Type*} [Monoid M] {q q' : ℕ} (h : q = q') (z : M) (r : ℕ) :
    z ^ q ^ r = z ^ q' ^ r := by
  subst h
  rfl

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- **A component of degree two acts on `Mat(d, F_p)` by `X ↦ A X Bᵀ`**, `A`, `B` the matrices of
the natural module or its dual (Frobenius twists are trivial over `F_p`). -/
theorem compMat_flat (a : ℕ) (δ₁ δ₂ : Bool) (t₁ t₂ : ℕ) (g : I.grp)
    (X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) :
    compMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)))
        [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩] *ᵥ flat2 X =
      flat2 (natMat I a δ₁ g * X * (natMat I a δ₂ g)ᵀ) := by
  have e : ∀ δ t, factorMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)))
      ⟨a, δ, t⟩ = natMat I a δ g := by
    intro δ t
    rw [W10Cogen.factorMat_eq]
    cases δ <;> rfl
  change kron (factorMat I.p I.d (fun i => ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)))
      ⟨a, δ₁, t₁⟩) (kron (factorMat I.p I.d (fun i => ((I.natGL i g : GL _ _) :
        Matrix _ _ (ZMod I.p))) ⟨a, δ₂, t₂⟩) 1) *ᵥ flat2 X = _
  rw [e, e]
  exact kron_flat_mulVec _ _ _

/-- The element `g` of the witness group lies in `U(σ, H)` at a special unitary factor. -/
theorem nat_mem_uG {p t : ℕ} {Fs : Fin t → ClFactor p} {i : Fin t} {σ : (Fs i).K ≃+* (Fs i).K}
    {H : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K} (hF : (Fs i).form = .unitary σ H)
    (h : ClProd Fs) : ClProd.nat Fs i h ∈ suG σ H := by
  have key : ∀ F : ClForm (Fs i).K (Fs i).n, F = .unitary σ H → ∀ x, x ∈ F.derived →
      x ∈ suG σ H := by
    rintro F rfl x hx
    exact hx
  exact key _ hF _ (h i).2

/-- **`F_p`-coordinates of the natural module intertwining a basic module with `ν`.** For a
special unitary factor `a` (`p = 2`), and the natural module (`δ = false`) or its dual
(`δ = true`) of the factor in the coordinates of the instance, there is `U ∈ Mat(n × d, K)`
whose columns form an `F_p`-basis of `K^n` and with `U X(g) = ν(h) U` for `g = Φ(h)`: the basis of
`IsBasicOf` identifies the module with `(V^{[r]})^{(∗)}`, the Hermitian form identifies that with
`P V^{[s]} Q` (`W19CogenTy.twistDual_conj`), and the entrywise Frobenius power `z ↦ z^{p^t}`,
`s + t ≡ 0` modulo the degree, undoes the twist. -/
theorem exists_natCoord (hp : I.p = 2) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) {a : ℕ} (ha : a < I.t)
    {σ : (Fs ⟨a, ha⟩).K ≃+* (Fs ⟨a, ha⟩).K}
    {H : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K}
    (hF : (Fs ⟨a, ha⟩).form = .unitary σ H) (hV : (Fs ⟨a, ha⟩).form.Valid) {e : ℕ}
    (he : Fintype.card (Fs ⟨a, ha⟩).K = I.p ^ e) (δ : Bool) :
    ∃ U : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (I.d a)) (Fs ⟨a, ha⟩).K, CoordBij (p := I.p) U ∧
      ∀ h, U * (natMat I a δ (Φ h)).map cL =
        ((ClProd.nat Fs ⟨a, ha⟩ h : GL _ _) : Matrix _ _ (Fs ⟨a, ha⟩).K) * U := by
  classical
  set ν := ClProd.nat Fs ⟨a, ha⟩ with hν
  have hV' : (ClForm.unitary σ H).Valid := by rw [← hF]; exact hV
  obtain ⟨hσ, hσσ, -, hHu⟩ := hV'
  obtain ⟨f, hσf⟩ : ∃ f : ℕ, ∀ x : (Fs ⟨a, ha⟩).K, σ x = x ^ 2 ^ f := by
    have : CharP (Fs ⟨a, ha⟩).K 2 := hp ▸ (inferInstance : CharP (Fs ⟨a, ha⟩).K I.p)
    obtain ⟨f, -, -, -, hσf⟩ := P6bC2BA.unitary_frob σ hσ hσσ
    exact ⟨f, hσf⟩
  obtain ⟨e', r, d, b, hb⟩ := W11Cogen.isBasicOf_facRep I hw (f := ⟨a, δ, 0⟩) ha
  let _ : Module (ZMod I.p) (Fin (Fs ⟨a, ha⟩).n → (Fs ⟨a, ha⟩).K) := Module.compHom _ e'
  have he' : e' = cL := RingHom.ext_zmod _ _
  -- the basis matrix
  set B : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (I.d a)) (Fs ⟨a, ha⟩).K :=
    Matrix.of fun i k => b k i with hBdef
  have hsum : ∀ c : Fin (I.d a) → ZMod I.p, (∑ k, c k • b k) = B *ᵥ fun k => cL (c k) := by
    intro c
    funext i
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, hBdef, Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change e' (c k) * b k i = _
    rw [show e' (c k) = cL (c k) from RingHom.congr_fun he' _, mul_comm]
  have hfac : ∀ g, (((W5Cogen.facRep I ⟨a, δ, 0⟩).comp Φ g : GL _ _) : Matrix _ _ (ZMod I.p)) =
      natMat I a δ (Φ g) := by
    intro g
    cases δ <;> rfl
  -- the matrix of the basic module
  set T : ClProd Fs → Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K := fun h =>
    ((twistDualHom I.p (Fs ⟨a, ha⟩).n r d (ν h) : GL _ _) : Matrix _ _ (Fs ⟨a, ha⟩).K) with hTdef
  have hB : ∀ h, B * (natMat I a δ (Φ h)).map cL = T h * B := by
    intro h
    have key : ∀ c : Fin (I.d a) → ZMod I.p, (B * (natMat I a δ (Φ h)).map cL) *ᵥ
        (fun k => cL (c k)) = (T h * B) *ᵥ fun k => cL (c k) := by
      intro c
      have := hb h c
      rw [hfac, hsum, hsum] at this
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← this]
      congr 1
      funext k
      exact (RingHom.map_mulVec (cL (p := I.p) (L := (Fs ⟨a, ha⟩).K)) _ c k).symm
    ext i l
    have := congrFun (key (Pi.single l 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  -- the dual of a twisted natural module is a twisted natural module
  obtain ⟨s, P, Q, hPQ, hQP, hconj⟩ : ∃ (s : ℕ)
      (P Q : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K),
      P * Q = 1 ∧ Q * P = 1 ∧ ∀ g ∈ uG σ H,
        ((twistDualHom I.p (Fs ⟨a, ha⟩).n r d g : GL _ _) :
          Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K) =
          P * (g : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K).map
            (fun z => z ^ I.p ^ s) * Q := by
    have : CharP (Fs ⟨a, ha⟩).K 2 := hp ▸ (inferInstance : CharP (Fs ⟨a, ha⟩).K I.p)
    obtain ⟨s, P, Q, hPQ, hQP, hc⟩ := W19CogenTy.twistDual_conj σ H hHu f hσf r d
    refine ⟨s, P, Q, hPQ, hQP, fun g hg => ?_⟩
    have := hc g hg
    rw [twistDualHom_val, twistHom_val] at this
    rw [twistDualHom_val]
    simp only [pow_pow_eq_of hp]
    exact this
  have hT : ∀ h, T h = P * (ν h : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n)
      (Fs ⟨a, ha⟩).K).map (fun z => z ^ I.p ^ s) * Q :=
    fun h => hconj (ν h) (nat_mem_uG hF h).1
  -- undoing the twist
  have he1 : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, pow_zero] at he
      have := Fintype.one_lt_card (α := (Fs ⟨a, ha⟩).K)
      omega
    · exact h0
  set t := e * s - s with htdef
  set φ : (Fs ⟨a, ha⟩).K →+* (Fs ⟨a, ha⟩).K := iterateFrobenius (Fs ⟨a, ha⟩).K I.p t with hφdef
  have hφs : ∀ z : (Fs ⟨a, ha⟩).K, φ (z ^ I.p ^ s) = z := by
    intro z
    rw [hφdef, iterateFrobenius_def, ← pow_mul, ← pow_add]
    have : s + t = e * s := by
      rw [htdef]
      have : s ≤ e * s := Nat.le_mul_of_pos_left s he1
      omega
    rw [this, pow_mul, ← he]
    exact FiniteField.pow_card_pow s z
  have hφc : ∀ c : ZMod I.p, φ (cL c) = cL c := by
    intro c
    rw [hφdef, iterateFrobenius_def]
    exact cL_pow_pow t c
  have hφbij : Function.Bijective φ := by
    have : Finite (Fs ⟨a, ha⟩).K := inferInstance
    exact φ.injective.bijective_of_finite
  refine ⟨(Q * B).map φ, ?_, fun h => ?_⟩
  · -- `c ↦ U c` is bijective
    have hfun : (fun c : Fin (I.d a) → ZMod I.p => (Q * B).map φ *ᵥ fun l => cL (c l)) =
        (fun w : Fin (Fs ⟨a, ha⟩).n → (Fs ⟨a, ha⟩).K => fun i => φ (w i)) ∘ (fun v => Q *ᵥ v) ∘
          (fun c : Fin (I.d a) → ZMod I.p => ∑ k, c k • b k) := by
      funext c i
      simp only [Function.comp_apply]
      rw [hsum, Matrix.mulVec_mulVec, RingHom.map_mulVec]
      congr 1
      funext l
      exact (hφc (c l)).symm
    change Function.Bijective (fun c : Fin (I.d a) → ZMod I.p =>
      (Q * B).map φ *ᵥ fun l => cL (c l))
    rw [hfun]
    refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)
    · exact (Equiv.piCongrRight fun _ : Fin (Fs ⟨a, ha⟩).n => Equiv.ofBijective φ hφbij).bijective
    · refine ⟨fun v w hvw => ?_, fun w => ⟨P *ᵥ w, ?_⟩⟩
      · have := congrArg (fun x => P *ᵥ x) hvw
        simpa [Matrix.mulVec_mulVec, hPQ] using this
      · simp [Matrix.mulVec_mulVec, hQP]
    · have : (fun c : Fin (I.d a) → ZMod I.p => ∑ k, c k • b k) = b.equivFun.symm := by
        funext c
        rw [Module.Basis.equivFun_symm_apply]
      rw [this]
      exact b.equivFun.symm.bijective
  · -- the intertwining
    have hN : ((natMat I a δ (Φ h)).map cL).map φ = (natMat I a δ (Φ h)).map cL := by
      ext i j
      exact hφc _
    have hG : ((ν h : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K).map
        fun z => z ^ I.p ^ s).map φ =
        (ν h : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K) := by
      ext i j
      exact hφs _
    set Gs := (ν h : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K).map
      fun z => z ^ I.p ^ s with hGs
    calc (Q * B).map φ * (natMat I a δ (Φ h)).map cL
        = (Q * B).map φ * ((natMat I a δ (Φ h)).map cL).map φ := by rw [hN]
      _ = (Q * B * (natMat I a δ (Φ h)).map cL).map φ := by simp only [Matrix.map_mul]
      _ = (Gs * (Q * B)).map φ := by
        rw [Matrix.mul_assoc, hB, hT]
        congr 1
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQP, Matrix.one_mul,
          Matrix.mul_assoc]
      _ = Gs.map φ * (Q * B).map φ := Matrix.map_mul
      _ = _ := by rw [hG]

/-- `Ψ` as an additive map. -/
noncomputable def twistSplitHom {L : Type*} [Field L] {p : ℕ} [Fact p.Prime] [CharP L p] {n d : ℕ}
    (f : ℕ) (U V : Matrix (Fin n) (Fin d) L) :
    Matrix (Fin d) (Fin d) (ZMod p) →+ (Fin f → Matrix (Fin n) (Fin n) L) where
  toFun := twistSplit (p := p) f U V
  map_zero' := by funext j; ext a b; simp [twistSplit]
  map_add' X Y := by
    funext j
    have hm : (X + Y).map (cL (p := p) (L := L)) = X.map cL + Y.map cL := by ext a b; simp
    simp only [twistSplit, Pi.add_apply, hm, Matrix.mul_add, Matrix.add_mul]

/-- **A component of degree two of a special unitary factor is the standard model**: for
`c = [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]` there is an additive bijection `Ψ` from the coordinates of `c` to
`Mat(n, K)^e` carrying the action of `Φ(h)` to `stdRep` at `ν(h)`. -/
theorem exists_compIso (hp : I.p = 2) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) {a : ℕ} (ha : a < I.t)
    {σ : (Fs ⟨a, ha⟩).K ≃+* (Fs ⟨a, ha⟩).K}
    {H : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K}
    (hF : (Fs ⟨a, ha⟩).form = .unitary σ H) (hV : (Fs ⟨a, ha⟩).form.Valid) {e : ℕ}
    (he : Fintype.card (Fs ⟨a, ha⟩).K = I.p ^ e) (δ₁ δ₂ : Bool) (t₁ t₂ : ℕ) :
    ∃ Ψ : (Fin (I.d a * (I.d a * 1)) → ZMod I.p) ≃+
        (Fin e → Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K),
      ∀ h v, Ψ (compMat I.p I.d (fun i => ((I.natGL i (Φ h) : GL _ _) : Matrix _ _ (ZMod I.p)))
          [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩] *ᵥ v) =
        stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e h (Ψ v) := by
  obtain ⟨U₁, hU₁, hi₁⟩ := exists_natCoord I hp hw ha hF hV he δ₁
  obtain ⟨U₂, hU₂, hi₂⟩ := exists_natCoord I hp hw ha hF hV he δ₂
  let ψ := AddEquiv.ofBijective (twistSplitHom (p := I.p) e U₁ U₂)
    (twistSplit_bijective he hU₁ hU₂)
  refine ⟨flat2.symm.trans ψ, fun h v => ?_⟩
  obtain ⟨X, rfl⟩ : ∃ X : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p), flat2 X = v :=
    flat2.surjective v
  have hc := compMat_flat I a δ₁ δ₂ t₁ t₂ (Φ h) X
  erw [hc]
  simp only [AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  funext j
  change twistSplit e U₁ U₂ _ j = stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e h (twistSplit e U₁ U₂ X) j
  rw [twistSplit_equivariant e (hi₁ h) (hi₂ h), stdRep_apply]

/-- The split `R^{m₁ + m₂} = R^{m₁} × R^{m₂}`. -/
def splitV {R : Type*} [CommRing R] (m₁ m₂ : ℕ) :
    (Fin (m₁ + m₂) → R) ≃+ (Fin m₁ → R) × (Fin m₂ → R) where
  toFun v := (fun k => v (finSumFinEquiv (Sum.inl k)), fun k => v (finSumFinEquiv (Sum.inr k)))
  invFun x := W10Cogen.inlV m₁ m₂ x.1 + W10Cogen.inrV m₁ m₂ x.2
  left_inv v := by
    funext k
    obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
    rcases k' with k' | k' <;> simp [W10Cogen.inlV, W10Cogen.inrV]
  right_inv x := by
    ext k <;> simp [W10Cogen.inlV, W10Cogen.inrV]
  map_add' v w := rfl

theorem splitV_blockSum {R : Type*} [CommRing R] {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₁) R)
    (B : Matrix (Fin m₂) (Fin m₂) R) (v : Fin (m₁ + m₂) → R) :
    splitV m₁ m₂ (blockSum A B *ᵥ v) = (A *ᵥ (splitV m₁ m₂ v).1, B *ᵥ (splitV m₁ m₂ v).2) := by
  obtain ⟨x, rfl⟩ := (splitV m₁ m₂).symm.surjective v
  rw [AddEquiv.apply_symm_apply]
  change splitV m₁ m₂ (blockSum A B *ᵥ (W10Cogen.inlV m₁ m₂ x.1 + W10Cogen.inrV m₁ m₂ x.2)) = _
  rw [Matrix.mulVec_add, W10Cogen.blockSum_mulVec_inlV, W10Cogen.blockSum_mulVec_inrV]
  exact (splitV m₁ m₂).apply_symm_apply (A *ᵥ x.1, B *ᵥ x.2)

/-- The split `W^{L+1} = W × W^L` by the first coordinate. -/
def consE (W : Type*) [AddCommGroup W] (L : ℕ) : W × (Fin L → W) ≃+ (Fin (L + 1) → W) where
  toFun x := Fin.cons x.1 x.2
  invFun w := (w 0, Fin.tail w)
  left_inv x := by simp
  right_inv w := by simp
  map_add' x y := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp

/-- **The module `M` as a power of the standard model.** If every component of `Z` is a product
`V_a^{(∗)} ⊗ V_a^{(∗)}` of the special unitary factor `a`, the coordinates of `Z` are identified
with `(Mat(n, K)^e)^{|Z|}`, carrying the action of `Φ(h)` to the diagonal action of `stdRep` at
`ν(h)`. -/
theorem exists_shapeIso (hp : I.p = 2) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) {a : ℕ} (ha : a < I.t)
    {σ : (Fs ⟨a, ha⟩).K ≃+* (Fs ⟨a, ha⟩).K}
    {H : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K}
    (hF : (Fs ⟨a, ha⟩).form = .unitary σ H) (hV : (Fs ⟨a, ha⟩).form.Valid) {e : ℕ}
    (he : Fintype.card (Fs ⟨a, ha⟩).K = I.p ^ e) :
    ∀ Z : TensorShape, (∀ c ∈ Z, ∃ δ₁ t₁ δ₂ t₂, c = [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩]) →
      ∃ Θ : (Fin (shapeDim I.d Z) → ZMod I.p) ≃+
          (Fin Z.length → Fin e → Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K),
        ∀ h v, Θ (shapeMat I.p I.d (fun i => ((I.natGL i (Φ h) : GL _ _) : Matrix _ _ (ZMod I.p)))
            Z *ᵥ v) =
          P6bC2Img.piRep (Fin Z.length) (stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e) h (Θ v) := by
  intro Z
  induction Z with
  | nil =>
    intro _
    refine ⟨{ toFun := fun _ => 0, invFun := fun _ => 0, left_inv := fun v => funext fun k =>
        k.elim0, right_inv := fun y => funext fun k => k.elim0, map_add' := fun _ _ => by simp },
      fun h v => funext fun k => k.elim0⟩
  | cons c Z ih =>
    intro hZ
    obtain ⟨Θ, hΘ⟩ := ih fun c' hc' => hZ c' (List.mem_cons_of_mem _ hc')
    obtain ⟨δ₁, t₁, δ₂, t₂, rfl⟩ := hZ c List.mem_cons_self
    obtain ⟨Ψ, hΨ⟩ := exists_compIso I hp hw ha hF hV he δ₁ δ₂ t₁ t₂
    refine ⟨((splitV _ _).trans (AddEquiv.prodCongr Ψ Θ)).trans (consE _ _), fun h v => ?_⟩
    set A := compMat I.p I.d (fun i => ((I.natGL i (Φ h) : GL _ _) : Matrix _ _ (ZMod I.p)))
      [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩] with hA
    set B := shapeMat I.p I.d (fun i => ((I.natGL i (Φ h) : GL _ _) : Matrix _ _ (ZMod I.p)))
      Z with hB
    have key := splitV_blockSum A B v
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · change Ψ (splitV _ _ (blockSum A B *ᵥ v)).1 =
        stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e h (Ψ (splitV _ _ v).1)
      rw [key]
      exact hΨ h _
    · change Θ (splitV _ _ (blockSum A B *ᵥ v)).2 k =
        stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e h (Θ (splitV _ _ v).2 k)
      rw [key]
      exact congrFun (hΘ h _) k

end Inst

end GroupIso.W21CogenSU
