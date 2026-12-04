import GroupIso.Classical.W6CubH1.Core
import GroupIso.Classical.PrCubB.GLDet
import GroupIso.Classical.Comparison

/-!
# Determinant characters and the Levi modules of the odd-dimensional unitary parabolic
(wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. In odd dimension the Levi subgroup `L ≅ GL(m, K)` acts on the middle line
`K t` of each factor through a determinant character `χ^{±2^r}`, `χ = det^{2^f - 1}` (`tensor:su-cubic-cohomology`). Every Levi block of the modules of the paper's calculation is then a determinant
character times a tensor product of natural modules, duals and twists:

* `scl ψ ρ`: the twist `g ↦ ψ(g) ρ(g)` of a representation by a character, `chr ψ` the character
  module; `RepIso`: equivariant linear isomorphisms;
* `dch N`: the character `det^N` of `L = ⊤ ≤ GL(m, K)`;
* `twist_h0`, `twist_h1`: `tensor:gl-cohomology` (i), (ii), (iii) and its determinant-character
  assertion (`family:cohomology-cubic-pairing-quotients`) for `det^N` times a tensor product of length at most five
  (`H^0`) or three (`H^1`);
* `chr_h2`: `H^2(GL(m, K), K_ψ) = 0` for a determinant character, by restriction to `SL_m(K)`
  (`group:restriction-average`, odd index) and `family:trivial-h2` for `SL_m(K)` (`family:trivial-h2`, `tensor:gl-cohomology`: "The same lemma gives `H^2(L, J(T)) = 0`, including the one-dimensional
  characters", `tensor:su-cubic-cohomology`).

The inputs of `tensor:gl-cohomology` for `G = GL(m, K)` are hypotheses (`GLInputs ⊤`).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

noncomputable section Scl

variable {K L : Type} [Field K] [Group L]

/-- The twist `g ↦ ψ(g) ρ(g)` of a representation by a character. -/
noncomputable def scl {V : Type} [AddCommGroup V] [Module K V] (ψ : L →* Kˣ)
    (ρ : Representation K L V) : Representation K L V where
  toFun g := ((ψ g : Kˣ) : K) • ρ g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Units.val_mul]
    rw [smul_mul_smul_comm]

theorem scl_apply {V : Type} [AddCommGroup V] [Module K V] (ψ : L →* Kˣ)
    (ρ : Representation K L V) (g : L) (x : V) : scl ψ ρ g x = ((ψ g : Kˣ) : K) • ρ g x := rfl

/-- The trivial one-dimensional representation. -/
noncomputable abbrev triv (K L : Type) [Field K] [Group L] : Representation K L K :=
  Representation.trivial K L K

/-- The character module `K_ψ`. -/
noncomputable abbrev chr (ψ : L →* Kˣ) : Representation K L K := scl ψ (triv K L)

theorem chr_apply (ψ : L →* Kˣ) (g : L) (x : K) : chr ψ g x = ((ψ g : Kˣ) : K) * x := rfl

/-- An equivariant linear isomorphism. -/
def RepIso {V V' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    (ρ : Representation K L V) (ρ' : Representation K L V') : Type :=
  {e : V ≃ₗ[K] V' // ∀ g x, e (ρ g x) = ρ' g (e x)}

variable {V V' V'' W W' : Type} [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  [AddCommGroup V''] [Module K V''] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

/-- The identity. -/
def RepIso.refl (ρ : Representation K L V) : RepIso ρ ρ := ⟨LinearEquiv.refl K V, fun _ _ => rfl⟩

/-- Composition. -/
def RepIso.trans {ρ : Representation K L V} {ρ' : Representation K L V'}
    {ρ'' : Representation K L V''} (e : RepIso ρ ρ') (e' : RepIso ρ' ρ'') : RepIso ρ ρ'' :=
  ⟨e.1.trans e'.1, fun g x => by simp [e.2, e'.2]⟩

/-- Transport of a `RepProp` backwards along an equivariant isomorphism. -/
theorem RepProp.of_iso (H : RepProp K L) {ρ : Representation K L V}
    {ρ' : Representation K L V'} (e : RepIso ρ ρ') (h : H.P _ ρ') : H.P _ ρ :=
  H.equiv _ _ ρ ρ' e.1 e.2 h

/-- Tensor products of isomorphisms. -/
def RepIso.tp {ρ : Representation K L V} {ρ' : Representation K L V'}
    {σ : Representation K L W} {σ' : Representation K L W'} (e : RepIso ρ ρ') (f : RepIso σ σ') :
    RepIso (W6CubH1.tp ρ σ) (W6CubH1.tp ρ' σ') :=
  ⟨TensorProduct.congr e.1 f.1, congr_equivariant ρ σ ρ' σ' e.1 f.1 e.2 f.2⟩

/-- Twists of isomorphisms. -/
def RepIso.scl (ψ : L →* Kˣ) {ρ : Representation K L V} {ρ' : Representation K L V'}
    (e : RepIso ρ ρ') : RepIso (W6CubH1.scl ψ ρ) (W6CubH1.scl ψ ρ') :=
  ⟨e.1, fun g x => by simp [scl_apply, e.2]⟩

/-- Associativity. -/
def RepIso.assoc (ρ : Representation K L V) (σ : Representation K L V')
    (τ : Representation K L W) : RepIso (W6CubH1.tp (W6CubH1.tp ρ σ) τ)
      (W6CubH1.tp ρ (W6CubH1.tp σ τ)) :=
  ⟨TensorProduct.assoc K V V' W, assoc_equivariant ρ σ τ⟩

/-- A twist commutes with tensor products (left factor). -/
def RepIso.sclLeft (ψ : L →* Kˣ) (ρ : Representation K L V) (σ : Representation K L W) :
    RepIso (W6CubH1.tp (W6CubH1.scl ψ ρ) σ) (W6CubH1.scl ψ (W6CubH1.tp ρ σ)) :=
  ⟨LinearEquiv.refl K _, fun g x => by
    simp only [LinearEquiv.refl_apply, tp_apply, scl_apply]
    change TensorProduct.map (((ψ g : Kˣ) : K) • ρ g) (σ g) x = _
    rw [TensorProduct.map_smul_left]
    rfl⟩

/-- A twist commutes with tensor products (right factor). -/
def RepIso.sclRight (ψ : L →* Kˣ) (ρ : Representation K L V) (σ : Representation K L W) :
    RepIso (W6CubH1.tp ρ (W6CubH1.scl ψ σ)) (W6CubH1.scl ψ (W6CubH1.tp ρ σ)) :=
  ⟨LinearEquiv.refl K _, fun g x => by
    simp only [LinearEquiv.refl_apply, tp_apply, scl_apply]
    change TensorProduct.map (ρ g) (((ψ g : Kˣ) : K) • σ g) x = _
    rw [TensorProduct.map_smul_right]
    rfl⟩

/-- Twists compose. -/
def RepIso.sclScl (ψ ψ' : L →* Kˣ) (ρ : Representation K L V) :
    RepIso (W6CubH1.scl ψ (W6CubH1.scl ψ' ρ)) (W6CubH1.scl (ψ * ψ') ρ) :=
  ⟨LinearEquiv.refl K _, fun g x => by
    simp only [LinearEquiv.refl_apply, scl_apply, smul_smul, MonoidHom.mul_apply,
      Units.val_mul]⟩

/-- The trivial twist. -/
def RepIso.sclOne (ρ : Representation K L V) : RepIso (W6CubH1.scl 1 ρ) ρ :=
  ⟨LinearEquiv.refl K _, fun g x => by simp [scl_apply]⟩

/-- The trivial factor on the left. -/
def RepIso.trivLeft (ρ : Representation K L V) : RepIso (W6CubH1.tp (triv K L) ρ) ρ :=
  ⟨TensorProduct.lid K V, fun g x => by
    induction x using TensorProduct.inductionOn with
    | tmul a v => simp [tp_apply]
    | add x y hx hy => simp only [map_add, hx, hy]⟩

/-- The trivial factor on the right. -/
def RepIso.trivRight (ρ : Representation K L V) : RepIso (W6CubH1.tp ρ (triv K L)) ρ :=
  ⟨TensorProduct.rid K V, fun g x => by
    induction x using TensorProduct.inductionOn with
    | tmul v a => simp [tp_apply]
    | add x y hx hy => simp only [map_add, hx, hy]⟩

/-- A character on the left. -/
def RepIso.chrLeft (ψ : L →* Kˣ) (ρ : Representation K L V) :
    RepIso (W6CubH1.tp (chr ψ) ρ) (W6CubH1.scl ψ ρ) :=
  (RepIso.sclLeft ψ (triv K L) ρ).trans (RepIso.scl ψ (RepIso.trivLeft ρ))

/-- A character on the right. -/
def RepIso.chrRight (ψ : L →* Kˣ) (ρ : Representation K L V) :
    RepIso (W6CubH1.tp ρ (chr ψ)) (W6CubH1.scl ψ ρ) :=
  (RepIso.sclRight ψ ρ (triv K L)).trans (RepIso.scl ψ (RepIso.trivRight ρ))

/-- Symmetry of a tensor product. -/
def RepIso.comm (ρ : Representation K L V) (σ : Representation K L W) :
    RepIso (W6CubH1.tp ρ σ) (W6CubH1.tp σ ρ) :=
  ⟨TensorProduct.comm K V W, fun g x => by
    induction x using TensorProduct.inductionOn with
    | tmul v w => simp [tp_apply]
    | add x y hx hy => simp only [map_add, hx, hy]⟩

end Scl

/-! ## Determinant characters -/

section Det

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

/-- The determinant character `det^N` of `L = ⊤ ≤ GL(m, K)`. -/
noncomputable def dch (K : Type) [Field K] (m : ℕ) (N : ℤ) :
    (⊤ : Subgroup (GL (Fin m) K)) →* Kˣ :=
  (zpowGroupHom N).comp (Matrix.GeneralLinearGroup.det.comp (⊤ : Subgroup (GL (Fin m) K)).subtype)

omit [Fintype K] [CharP K 2] in
theorem dch_apply (N : ℤ) (A : (⊤ : Subgroup (GL (Fin m) K))) :
    dch K m N A = (Matrix.GeneralLinearGroup.det (A : GL (Fin m) K)) ^ N := rfl

omit [Fintype K] [CharP K 2] in
theorem dch_add (N N' : ℤ) : dch K m (N + N') = dch K m N * dch K m N' := by
  ext A
  simp [dch_apply, _root_.zpow_add]

omit [Fintype K] [CharP K 2] in
theorem dch_sl (N : ℤ) (A : (⊤ : Subgroup (GL (Fin m) K))) (hA : (A : GL (Fin m) K) ∈ slG K m) :
    dch K m N A = 1 := by
  rw [dch_apply, MonoidHom.mem_ker.1 hA, _root_.one_zpow]

/-- **The determinant-character assertion of `tensor:gl-cohomology`** (`family:cohomology-cubic-pairing-quotients`) for
`L = ⊤`: a nontrivial `det^N` times a tensor product of length `r` has zero `H^0` for `m > r` and
zero `H^1` for `m > r + 2` (`P6bPrCubB.det_twist_h0_h1`, transported from `GL(m, K)` to `⊤`). -/
theorem det_leaf (N : ℤ) (hN : dch K m N ≠ 1) (c : Component) :
    (c.length < m → H0Zero (scl (dch K m N)
      ((glTensorRep (K := K) (F := K) 2 m [c]).comp (⊤ : Subgroup (GL (Fin m) K)).subtype))) ∧
    (c.length + 2 < m → H1Zero (scl (dch K m N)
      ((glTensorRep (K := K) (F := K) 2 m [c]).comp (⊤ : Subgroup (GL (Fin m) K)).subtype))) := by
  set θ : Kˣ →* Kˣ := zpowGroupHom N
  have hθ : θ ≠ 1 := fun h => hN (by
    ext A
    have := DFunLike.congr_fun h (Matrix.GeneralLinearGroup.det (A : GL (Fin m) K))
    simp only [θ, zpowGroupHom_apply, MonoidHom.one_apply] at this
    simp [dch_apply, this])
  let ρθ : Representation K (GL (Fin m) K) (Fin (shapeDim (fun _ => m) [c]) → K) :=
    { toFun := fun g => ((θ (Matrix.GeneralLinearGroup.det g) : Kˣ) : K) •
        glTensorRep (K := K) (F := K) 2 m [c] g
      map_one' := by simp
      map_mul' := fun g h => by
        simp only [map_mul, Units.val_mul]
        rw [smul_mul_smul_comm] }
  obtain ⟨h0, h1⟩ := P6bPrCubB.det_twist_h0_h1 θ hθ c ρθ fun _ _ => rfl
  have hEq : scl (dch K m N) ((glTensorRep (K := K) (F := K) 2 m [c]).comp
      (⊤ : Subgroup (GL (Fin m) K)).subtype) = ρθ.comp Subgroup.topEquiv.toMonoidHom := rfl
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · rw [hEq]
    exact h0QuotZero_comp_of_surj ρθ _ (fun g => ⟨⟨g, trivial⟩, rfl⟩) (h0 hc)
  · rw [hEq]
    exact h1QuotZero_comp_mulEquiv ρθ _ (h1 hc)

omit [Fintype K] [CharP K 2] in
/-- `H^2` of a character module, by restriction to a subgroup of index invertible in `K` on which
the character is trivial and whose trivial module has no `H^2` (`group:restriction-average`). -/
theorem chr_h2_of_sub {Q : Type} [Group Q] (S : Subgroup Q) (hidx : IsUnit (S.index : K))
    (hD : H2QuotZero (toIntRep (triv K S)) ⊤ ⊥) (ψ : Q →* Kˣ) (hψ : ∀ s : S, ψ s = 1) :
    H2Zero (chr ψ) := by
  classical
  have hfi : S.FiniteIndex :=
    ⟨fun h => by rw [h, Nat.cast_zero] at hidx; exact not_isUnit_zero hidx⟩
  let _ : DistribMulAction Q K :=
    { smul := fun g x => ((ψ g : Kˣ) : K) * x
      one_smul := fun x => by
        change ((ψ 1 : Kˣ) : K) * x = x
        simp
      mul_smul := fun g h x => by
        change ((ψ (g * h) : Kˣ) : K) * x = ((ψ g : Kˣ) : K) * (((ψ h : Kˣ) : K) * x)
        rw [map_mul, Units.val_mul, mul_assoc]
      smul_zero := fun g => mul_zero _
      smul_add := fun g x y => mul_add _ _ _ }
  have hsm : ∀ (g : Q) (x : K), g • x = ((ψ g : Kˣ) : K) * x := fun _ _ => rfl
  have : SMulCommClass Q K K := ⟨fun g c x => by
    rw [hsm, hsm, smul_eq_mul, smul_eq_mul]; ring⟩
  intro f _ hf
  set F : Q × Q → K := fun x => f x.1 x.2
  have hF : groupCohomology.IsCocycle₂ F := fun g h l => by
    have := hf g h l
    rw [AddSubgroup.mem_bot, chr_apply] at this
    simp only [F, hsm]
    linear_combination (-1 : K) * this
  have hres : groupCohomology.IsCoboundary₂ fun x : S × S => F (x.1, x.2) := by
    obtain ⟨b, -, hb⟩ := hD (fun d d' => f d d') (fun _ _ => AddSubgroup.mem_top _)
      (fun d d' d'' => by
        have := hf d d' d''
        rw [AddSubgroup.mem_bot, chr_apply, hψ d, Units.val_one, one_mul] at this
        rw [AddSubgroup.mem_bot, toIntRep_apply, Representation.trivial_apply]
        simpa using this)
    refine ⟨b, fun s t => ?_⟩
    have := hb s t
    rw [AddSubgroup.mem_bot, toIntRep_apply, Representation.trivial_apply, sub_eq_zero] at this
    change (s : Q) • b t - b (s * t) + b s = f s t
    rw [hsm, hψ s, Units.val_one, one_mul, this]
  obtain ⟨x, hx⟩ := restriction_average_two_of_isUnit (k := K) S hidx hF hres
  refine ⟨x, fun _ => AddSubgroup.mem_top _, fun g h => ?_⟩
  rw [AddSubgroup.mem_bot, chr_apply]
  have := hx g h
  simp only [hsm, F] at this
  rw [← this]
  ring

/-- **`H^2` of a character module trivial on `SL_m(K)`** (`tensor:su-cubic-cohomology`, "including the
one-dimensional characters"): restriction to `SL_m(K)`, of index dividing `|K^×|` (odd), is
injective on `H^2` (`group:restriction-average`), and `H^2(SL_m(K), K) = 0` (`family:trivial-h2`, `tensor:gl-cohomology`, in the proof of `tensor:gl-cohomology`: `SL_m(K)` is perfect and its central extensions by elementary
abelian `2`-groups split, [SteinbergCoveringsII, Thm 1.1]). -/
theorem chr_h2 (hm : 8 ≤ m) (ψ : (⊤ : Subgroup (GL (Fin m) K)) →* Kˣ)
    (hψ : ∀ A : (⊤ : Subgroup (GL (Fin m) K)), (A : GL (Fin m) K) ∈ slG K m → ψ A = 1) :
    H2Zero (chr ψ) := by
  classical
  let S : Subgroup (⊤ : Subgroup (GL (Fin m) K)) :=
    (Matrix.GeneralLinearGroup.det.comp (⊤ : Subgroup (GL (Fin m) K)).subtype).ker
  -- the index of `S` is odd
  have hidx : IsUnit (S.index : K) := by
    have h1 : Odd S.index := by
      rw [Subgroup.index_ker]
      have hdvd : Nat.card (Matrix.GeneralLinearGroup.det.comp
          (⊤ : Subgroup (GL (Fin m) K)).subtype).range ∣ Nat.card Kˣ :=
        Subgroup.card_subgroup_dvd_card _
      have hq : Odd (Nat.card Kˣ) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_units]
        have h2 : 2 ∣ Fintype.card K :=
          (CharP.cast_eq_zero_iff K 2 _).1 (FiniteField.cast_card_eq_zero K)
        have hpos := Fintype.card_pos (α := K)
        obtain ⟨t, ht⟩ := h2
        exact ⟨t - 1, by omega⟩
      exact Odd.of_dvd_nat hq hdvd
    obtain ⟨k, hk⟩ := h1
    rw [hk]
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    exact isUnit_one
  -- `SL_m(K)`: perfect, central extensions split; `S ≅ SL_m(K)`
  have hst := Cited.steinberg81_derived_perfect_centralExt_split (p := 2)
    (ClForm.linear (K := K) (n := m)) trivial (Or.inr ⟨rfl, hm⟩)
  have hP : IsPerfect (slG K m) := hst.1
  have hCS : CentralSplitP 2 (slG K m) := hst.2
  have hD0 := (h1_h2_trivial_of_split (p := 2) hP hCS (toIntRep (triv K (slG K m)))
    (⊤ : AddSubgroup K) (Set.toFinite _) (fun x _ => by
      rw [two_nsmul, CharTwo.add_self_eq_zero]) (fun _ _ _ => rfl)).2
  let ι : S →* slG K m :=
    { toFun := fun A => ⟨((A : (⊤ : Subgroup (GL (Fin m) K))) : GL (Fin m) K), A.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  let ι' : slG K m →* S :=
    { toFun := fun A => ⟨⟨A, trivial⟩, A.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hD : H2QuotZero (toIntRep (triv K S)) ⊤ ⊥ := by
    intro f _ hf
    obtain ⟨b, -, hb⟩ := hD0 (fun d d' => f (ι' d) (ι' d')) (fun _ _ => AddSubgroup.mem_top _)
      (fun d d' d'' => by simpa [map_mul] using hf (ι' d) (ι' d') (ι' d''))
    refine ⟨fun s => b (ι s), fun _ => AddSubgroup.mem_top _, fun s t => ?_⟩
    have e : ∀ s, ι' (ι s) = s := fun _ => rfl
    have := hb (ι s) (ι t)
    simpa [map_mul, e] using this
  exact chr_h2_of_sub S hidx hD ψ fun s => hψ _ s.2

end Det

/-! ## Kronecker coordinates of four basic modules and of the empty tensor product -/

section Kron

variable {K : Type} [Field K] [CharP K 2]

/-- The component of four basic factors. -/
def comp4 (s₁ s₂ s₃ s₄ : ℕ × Bool) : Component :=
  [⟨0, s₁.2, s₁.1⟩, ⟨0, s₂.2, s₂.1⟩, ⟨0, s₃.2, s₃.1⟩, ⟨0, s₄.2, s₄.1⟩]

/-- **Kronecker coordinates of four basic modules**. -/
theorem quad_glTensor_equiv {n : ℕ} {G : Type} [Group G] (φ : G →* GL (Fin n) K)
    (s₁ s₂ s₃ s₄ : ℕ × Bool) :
    ∃ e : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) ≃ₗ[K]
        (Fin (shapeDim (fun _ => n) [comp4 s₁ s₂ s₃ s₄]) → K),
      ∀ g x, e ((tp (basic 2 φ s₁) (tp (basic 2 φ s₂) (tp (basic 2 φ s₃) (basic 2 φ s₄)))) g x) =
        glTensorRep (K := K) (F := K) 2 n [comp4 s₁ s₂ s₃ s₄] (φ g) (e x) := by
  let e₄ : (Fin n → K) ≃ₗ[K] (Fin (n * 1) → K) := kronOneE (LinearEquiv.refl K _)
  let e₃ : (Fin n → K) ⊗[K] (Fin n → K) ≃ₗ[K] (Fin (n * (n * 1)) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₄).trans (kronE K n (n * 1))
  let e₂ : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) ≃ₗ[K]
      (Fin (n * (n * (n * 1))) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₃).trans (kronE K n (n * (n * 1)))
  let e : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K))) ≃ₗ[K]
      (Fin (n * (n * (n * (n * 1)))) → K) :=
    (TensorProduct.congr (LinearEquiv.refl K _) e₂).trans (kronE K n (n * (n * (n * 1))))
  refine ⟨e, fun g x => ?_⟩
  set A : ℕ × Bool → Matrix (Fin n) (Fin n) K :=
    fun s => ((twistDualHom 2 n s.1 s.2 (φ g) : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  have hA : ∀ s v, basic 2 φ s g v = A s *ᵥ v := fun _ _ => rfl
  have h₄ : ∀ y, e₄ (basic 2 φ s₄ g y) = kron (A s₄) (1 : Matrix (Fin 1) (Fin 1) K) *ᵥ e₄ y :=
    kronOneE_map _ _ _ fun y => hA s₄ y
  have h₃ : ∀ y, e₃ (TensorProduct.map (basic 2 φ s₃ g) (basic 2 φ s₄ g) y) =
      kron (A s₃) (kron (A s₄) 1) *ᵥ e₃ y :=
    kronE_coords _ _ _ _ _ _ (fun y => hA s₃ y) h₄
  have h₂ : ∀ y, e₂ (TensorProduct.map (basic 2 φ s₂ g)
      (TensorProduct.map (basic 2 φ s₃ g) (basic 2 φ s₄ g)) y) =
      kron (A s₂) (kron (A s₃) (kron (A s₄) 1)) *ᵥ e₂ y :=
    kronE_coords _ _ _ _ _ _ (fun y => hA s₂ y) h₃
  have h := kronE_coords (LinearEquiv.refl K (Fin n → K)) e₂ (basic 2 φ s₁ g)
    (TensorProduct.map (basic 2 φ s₂ g) (TensorProduct.map (basic 2 φ s₃ g) (basic 2 φ s₄ g)))
    (A s₁) (kron (A s₂) (kron (A s₃) (kron (A s₄) 1))) (fun y => hA s₁ y) h₂ x
  have hgl : ∀ v : Fin (n * (n * (n * (n * 1)))) → K,
      glTensorRep (K := K) (F := K) 2 n [comp4 s₁ s₂ s₃ s₄] (φ g) v =
        kron (A s₁) (kron (A s₂) (kron (A s₃) (kron (A s₄) 1))) *ᵥ v := by
    intro v
    let Fa := fun s : ℕ × Bool =>
      factorMat 2 (fun _ => n) (fun _ => glToF (F := K) n (φ g)) ⟨0, s.2, s.1⟩
    show Matrix.toLin' (blockSum (kron (Fa s₁) (kron (Fa s₂) (kron (Fa s₃)
      (kron (Fa s₄) (1 : Matrix (Fin 1) (Fin 1) K))))) (1 : Matrix (Fin 0) (Fin 0) K)) v = _
    rw [blockSum_one_zero']
    simp only [Fa, factorMat_slot, Matrix.toLin'_apply, A]
  have : tp (basic 2 φ s₁) (tp (basic 2 φ s₂) (tp (basic 2 φ s₃) (basic 2 φ s₄))) g x =
      TensorProduct.map (basic 2 φ s₁ g) (TensorProduct.map (basic 2 φ s₂ g)
        (TensorProduct.map (basic 2 φ s₃ g) (basic 2 φ s₄ g))) x := rfl
  rw [this]
  exact h.trans (hgl (e x)).symm

/-- **Coordinates of the empty tensor product**: the trivial module. -/
theorem nil_glTensor_equiv {n : ℕ} {G : Type} [Group G] (φ : G →* GL (Fin n) K) :
    ∃ e : K ≃ₗ[K] (Fin (shapeDim (fun _ => n) [[]]) → K),
      ∀ g x, e (triv K G g x) = glTensorRep (K := K) (F := K) 2 n [[]] (φ g) (e x) := by
  have hρ : ∀ g, glTensorRep (K := K) (F := K) 2 n [[]] g = 1 := fun g => by
    show Matrix.toLinAlgEquiv' (shapeMat 2 (fun _ => n) (fun _ => glToF (F := K) n g) [[]]) = 1
    rw [show shapeMat 2 (fun _ => n) (fun _ => glToF (F := K) n g) [[]] = 1 from blockSum_one]
    exact map_one _
  have hd : Module.finrank K K = Module.finrank K (Fin (shapeDim (fun _ => n) [[]]) → K) := by
    rw [Module.finrank_self, Module.finrank_fin_fun]
    rfl
  refine ⟨LinearEquiv.ofFinrankEq K _ hd, fun g x => ?_⟩
  rw [hρ]
  rfl

end Kron

/-! ## The Levi blocks: determinant characters times tensor products -/

section Leaves

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

omit [Fintype K] in
/-- **A block `det^N ⊗ M`** with `M ≅ glTensorRep [c]`: a property of `M` (the trivial character)
and of every nontrivial twist of `glTensorRep [c]` gives the property of the block. -/
theorem leaf (H : RepProp K (⊤ : Subgroup (GL (Fin m) K))) {V : Type} [AddCommGroup V]
    [Module K V] (ρ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V) (N : ℤ) (h₁ : H.P _ ρ)
    (c : Component) (e : V ≃ₗ[K] (Fin (shapeDim (fun _ => m) [c]) → K))
    (he : ∀ g x, e (ρ g x) = glTensorRep (K := K) (F := K) 2 m [c] (g : GL (Fin m) K) (e x))
    (h₂ : dch K m N ≠ 1 → H.P _ (scl (dch K m N)
      ((glTensorRep (K := K) (F := K) 2 m [c]).comp (⊤ : Subgroup (GL (Fin m) K)).subtype))) :
    H.P _ (scl (dch K m N) ρ) := by
  by_cases hN : dch K m N = 1
  · rw [hN]
    exact H.of_iso (RepIso.sclOne ρ) h₁
  · exact H.of_iso (RepIso.scl (dch K m N) ⟨e, he⟩) (h₂ hN)

local notation "LG" => (⊤ : Subgroup (GL (Fin m) K))

theorem leaf_h1_0 (hm : 8 ≤ m) (N : ℤ) : H1Zero (scl (dch K m N) (triv K LG)) := by
  obtain ⟨e, he⟩ := nil_glTensor_equiv (K := K) (n := m) (⊤ : Subgroup (GL (Fin m) K)).subtype
  exact leaf (rpH1 K LG) _ N ((rpH1 K LG).of_iso ⟨e, he⟩
      ((family_finite_gl (p := 2) m hm LG le_top).1 [] (by simp)))
    [] e he fun hN => (det_leaf N hN []).2 (by simp; omega)

theorem leaf_h1_1 (hm : 8 ≤ m) (N : ℤ) (s : ℕ × Bool) : H1Zero (scl (dch K m N) (bas LG s)) := by
  obtain ⟨e, he⟩ := one_glTensor_equiv (p := 2) (⊤ : Subgroup (GL (Fin m) K)).subtype s
  exact leaf (rpH1 K LG) _ N ((rpH1 K LG).of_iso ⟨e, he⟩
      ((family_finite_gl (p := 2) m hm LG le_top).1 _ (by simp [comp1])))
    _ e he fun hN => (det_leaf N hN _).2 (by simp [comp1]; omega)

theorem leaf_h1_2 (hm : 8 ≤ m) (N : ℤ) (s₁ s₂ : ℕ × Bool) :
    H1Zero (scl (dch K m N) (tp (bas LG s₁) (bas LG s₂))) := by
  obtain ⟨e, he⟩ := pair_glTensor_equiv (⊤ : Subgroup (GL (Fin m) K)).subtype s₁ s₂
  exact leaf (rpH1 K LG) _ N ((rpH1 K LG).of_iso ⟨e, he⟩
      ((family_finite_gl (p := 2) m hm LG le_top).1 _ (by simp [comp2])))
    _ e he fun hN => (det_leaf N hN _).2 (by simp [comp2]; omega)

theorem leaf_h0_1 (hGL : GLInputs (K := K) LG) (hm : 2 ≤ m) (N : ℤ) (s : ℕ × Bool) :
    H0Zero (scl (dch K m N) (bas LG s)) := by
  obtain ⟨e, he⟩ := one_glTensor_equiv (p := 2) (⊤ : Subgroup (GL (Fin m) K)).subtype s
  exact leaf (rpH0 K LG) _ N ((rpH0 K LG).of_iso ⟨e, he⟩ (hGL.h0 _ (by simp [comp1])
      (by simp [comp1]))) _ e he fun hN => (det_leaf N hN _).1 (by simp [comp1]; omega)

theorem leaf_h0_2 (hm : 4 ≤ m) (N : ℤ) (s₁ s₂ : ℕ × Bool) (h : dch K m N ≠ 1 ∨ s₁.2 = s₂.2) :
    H0Zero (scl (dch K m N) (tp (bas LG s₁) (bas LG s₂))) := by
  obtain ⟨e, he⟩ := pair_glTensor_equiv (⊤ : Subgroup (GL (Fin m) K)).subtype s₁ s₂
  by_cases hN : dch K m N = 1
  · rw [hN]
    refine (rpH0 K LG).of_iso (RepIso.sclOne _) ?_
    obtain ⟨a, d⟩ := s₁
    obtain ⟨b, d'⟩ := s₂
    have hd : d = d' := h.resolve_left (not_not.2 hN)
    subst hd
    exact pair_h0 le_top hm a b d
  · exact (rpH0 K LG).of_iso (RepIso.scl (dch K m N) ⟨e, he⟩)
      ((det_leaf N hN _).1 (by simp [comp2]; omega))

theorem leaf_h0_3 (hGL : GLInputs (K := K) LG) (hm : 4 ≤ m) (N : ℤ) (s₁ s₂ s₃ : ℕ × Bool) :
    H0Zero (scl (dch K m N) (tp (bas LG s₁) (tp (bas LG s₂) (bas LG s₃)))) := by
  obtain ⟨e, he⟩ := cube_glTensor_equiv (p := 2) (⊤ : Subgroup (GL (Fin m) K)).subtype s₁ s₂ s₃
  exact leaf (rpH0 K LG) _ N ((rpH0 K LG).of_iso ⟨e, he⟩ (hGL.h0 _ ⟨1, by simp [comp3]⟩
      (by simp [comp3]))) _ e he fun hN => (det_leaf N hN _).1 (by simp [comp3]; omega)

theorem leaf_h0_4 (hm : 5 ≤ m) (N : ℤ) (hN : dch K m N ≠ 1) (s₁ s₂ s₃ s₄ : ℕ × Bool) :
    H0Zero (scl (dch K m N) (tp (bas LG s₁) (tp (bas LG s₂) (tp (bas LG s₃) (bas LG s₄))))) := by
  obtain ⟨e, he⟩ := quad_glTensor_equiv (⊤ : Subgroup (GL (Fin m) K)).subtype s₁ s₂ s₃ s₄
  exact (rpH0 K LG).of_iso (RepIso.scl (dch K m N) ⟨e, he⟩)
    ((det_leaf N hN _).1 (by simp [comp4]; omega))

end Leaves

end GroupIso.W6CubH1
