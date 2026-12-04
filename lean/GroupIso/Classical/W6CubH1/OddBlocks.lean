import GroupIso.Classical.W6CubH1.OddMods

/-!
# Three-block modules over the Levi subgroup of the odd unitary parabolic (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`), namespace
`GroupIso.W6CubH1`. Over the Levi subgroup `L = GL(m, K)` each factor `V_i` of the cubic module
splits as `A^{[a_i]} ⊕ K_{θ_i} ⊕ (A^{[b_i]})^*` ("their Levi constituents are `A^{[r_i]}`,
`K_{χ^{2^{r_i}}}`, `(A^{[r_i+f]})^*`", `tensor:su-cubic-cohomology`), with `θ_i = det^{N_i}`
(`IsBlock3`). A property of representations closed under isomorphisms and products holds for a
tensor product of such modules once it holds for every product of blocks (`split₁`, `split₂`,
`split₃`, with or without a prefix factor); the blocks are brought to the normal form `det^N ⊗ M`
of `OddMods.lean` by the isomorphisms `pat_*`.

All proved; no cited axiom.
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

section Split

variable {K L : Type} [Field K] [Group L] {V A M B W X : Type} [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A] [AddCommGroup M] [Module K M] [AddCommGroup B] [Module K B]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]
  {ρ : Representation K L V} {α : Representation K L A} {μ : Representation K L M}
  {β : Representation K L B} {e : V ≃ₗ[K] A × (M × B)}

theorem split₁ (H : RepProp K L) (he : IsProdEquiv ρ α (μ.prod β) e)
    (Y : Representation K L W) (hα : H.P _ (tp α Y)) (hμ : H.P _ (tp μ Y))
    (hβ : H.P _ (tp β Y)) : H.P _ (tp ρ Y) :=
  H.of_prodEquiv (prodEquiv_left he Y) hα
    (H.of_prodEquiv (prodEquiv_left (isProdEquiv_prod μ β) Y) hμ hβ)

theorem split₂ (H : RepProp K L) (he : IsProdEquiv ρ α (μ.prod β) e)
    (Y : Representation K L W) (Z : Representation K L X) (hα : H.P _ (tp Y (tp α Z)))
    (hμ : H.P _ (tp Y (tp μ Z))) (hβ : H.P _ (tp Y (tp β Z))) : H.P _ (tp Y (tp ρ Z)) :=
  H.of_prodEquiv (prodEquiv_right (prodEquiv_left he Z) Y) hα
    (H.of_prodEquiv (prodEquiv_right (prodEquiv_left (isProdEquiv_prod μ β) Z) Y) hμ hβ)

theorem split₃ (H : RepProp K L) (he : IsProdEquiv ρ α (μ.prod β) e)
    (Y : Representation K L W) (Z : Representation K L X) (hα : H.P _ (tp Y (tp Z α)))
    (hμ : H.P _ (tp Y (tp Z μ))) (hβ : H.P _ (tp Y (tp Z β))) : H.P _ (tp Y (tp Z ρ)) :=
  H.of_prodEquiv (prodEquiv_right (prodEquiv_right he Z) Y) hα
    (H.of_prodEquiv (prodEquiv_right (prodEquiv_right (isProdEquiv_prod μ β) Z) Y) hμ hβ)

variable {D : Type} [AddCommGroup D] [Module K D]

theorem splitP₁ (H : RepProp K L) (he : IsProdEquiv ρ α (μ.prod β) e)
    (τ : Representation K L D) (Y : Representation K L W) (hα : H.P _ (tp τ (tp α Y)))
    (hμ : H.P _ (tp τ (tp μ Y))) (hβ : H.P _ (tp τ (tp β Y))) : H.P _ (tp τ (tp ρ Y)) :=
  H.of_prodEquiv (prodEquiv_right (prodEquiv_left he Y) τ) hα
    (H.of_prodEquiv (prodEquiv_right (prodEquiv_left (isProdEquiv_prod μ β) Y) τ) hμ hβ)

theorem splitP₂ (H : RepProp K L) (he : IsProdEquiv ρ α (μ.prod β) e)
    (τ : Representation K L D) (Y : Representation K L W) (Z : Representation K L X)
    (hα : H.P _ (tp τ (tp Y (tp α Z)))) (hμ : H.P _ (tp τ (tp Y (tp μ Z))))
    (hβ : H.P _ (tp τ (tp Y (tp β Z)))) : H.P _ (tp τ (tp Y (tp ρ Z))) :=
  H.of_prodEquiv (prodEquiv_right (prodEquiv_right (prodEquiv_left he Z) Y) τ) hα
    (H.of_prodEquiv (prodEquiv_right (prodEquiv_right (prodEquiv_left (isProdEquiv_prod μ β) Z)
      Y) τ) hμ hβ)

theorem splitP₃ (H : RepProp K L) (he : IsProdEquiv ρ α (μ.prod β) e)
    (τ : Representation K L D) (Y : Representation K L W) (Z : Representation K L X)
    (hα : H.P _ (tp τ (tp Y (tp Z α)))) (hμ : H.P _ (tp τ (tp Y (tp Z μ))))
    (hβ : H.P _ (tp τ (tp Y (tp Z β)))) : H.P _ (tp τ (tp Y (tp Z ρ))) :=
  H.of_prodEquiv (prodEquiv_right (prodEquiv_right (prodEquiv_right he Z) Y) τ) hα
    (H.of_prodEquiv (prodEquiv_right (prodEquiv_right (prodEquiv_right (isProdEquiv_prod μ β) Z)
      Y) τ) hμ hβ)

theorem splitP (H : RepProp K L) (he : IsProdEquiv ρ α (μ.prod β) e)
    (τ : Representation K L D) (hα : H.P _ (tp τ α)) (hμ : H.P _ (tp τ μ))
    (hβ : H.P _ (tp τ β)) : H.P _ (tp τ ρ) :=
  H.of_prodEquiv (prodEquiv_right he τ) hα
    (H.of_prodEquiv (prodEquiv_right (isProdEquiv_prod μ β) τ) hμ hβ)

theorem split₀ (H : RepProp K L) (he : IsProdEquiv ρ α (μ.prod β) e) (hα : H.P _ α)
    (hμ : H.P _ μ) (hβ : H.P _ β) : H.P _ ρ :=
  H.of_prodEquiv he hα (H.of_prodEquiv (isProdEquiv_prod μ β) hμ hβ)

end Split

/-! ## Normal forms -/

noncomputable section Patterns

variable {K L : Type} [Field K] [Group L] {V W X : Type} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup X] [Module K X]

/-- `K_ψ ⊗ X ⊗ Y ≅ ψ (X ⊗ Y)`. -/
def pat_cbb (ψ : L →* Kˣ) (ρ : Representation K L V) (σ : Representation K L W) :
    RepIso (tp (chr ψ) (tp ρ σ)) (scl ψ (tp ρ σ)) :=
  RepIso.chrLeft ψ _

/-- `X ⊗ K_ψ ⊗ Y ≅ ψ (X ⊗ Y)`. -/
def pat_bcb (ψ : L →* Kˣ) (ρ : Representation K L V) (σ : Representation K L W) :
    RepIso (tp ρ (tp (chr ψ) σ)) (scl ψ (tp ρ σ)) :=
  (RepIso.tp (RepIso.refl ρ) (RepIso.chrLeft ψ σ)).trans (RepIso.sclRight ψ ρ σ)

/-- `X ⊗ Y ⊗ K_ψ ≅ ψ (X ⊗ Y)`. -/
def pat_bbc (ψ : L →* Kˣ) (ρ : Representation K L V) (σ : Representation K L W) :
    RepIso (tp ρ (tp σ (chr ψ))) (scl ψ (tp ρ σ)) :=
  (RepIso.tp (RepIso.refl ρ) (RepIso.chrRight ψ σ)).trans (RepIso.sclRight ψ ρ σ)

/-- `K_ψ ⊗ K_ψ' ⊗ Y ≅ ψψ' Y`. -/
def pat_ccb (ψ ψ' : L →* Kˣ) (σ : Representation K L W) :
    RepIso (tp (chr ψ) (tp (chr ψ') σ)) (scl (ψ * ψ') σ) :=
  (RepIso.chrLeft ψ _).trans ((RepIso.scl ψ (RepIso.chrLeft ψ' σ)).trans (RepIso.sclScl ψ ψ' σ))

/-- `K_ψ ⊗ X ⊗ K_ψ' ≅ ψψ' X`. -/
def pat_cbc (ψ ψ' : L →* Kˣ) (ρ : Representation K L V) :
    RepIso (tp (chr ψ) (tp ρ (chr ψ'))) (scl (ψ * ψ') ρ) :=
  (RepIso.chrLeft ψ _).trans ((RepIso.scl ψ (RepIso.chrRight ψ' ρ)).trans (RepIso.sclScl ψ ψ' ρ))

/-- `X ⊗ K_ψ ⊗ K_ψ' ≅ ψψ' X`. -/
def pat_bcc (ψ ψ' : L →* Kˣ) (ρ : Representation K L V) :
    RepIso (tp ρ (tp (chr ψ) (chr ψ'))) (scl (ψ * ψ') ρ) :=
  (RepIso.tp (RepIso.refl ρ) ((RepIso.chrLeft ψ _).trans (RepIso.sclScl ψ ψ' _))).trans
    ((RepIso.sclRight _ ρ _).trans (RepIso.scl _ (RepIso.trivRight ρ)))

/-- `K_ψ ⊗ K_ψ' ⊗ K_ψ'' ≅ K_{ψψ'ψ''}`. -/
def pat_ccc (ψ ψ' ψ'' : L →* Kˣ) :
    RepIso (tp (chr ψ) (tp (chr ψ') (chr ψ''))) (scl (ψ * (ψ' * ψ'')) (triv K L)) :=
  (RepIso.chrLeft ψ _).trans ((RepIso.scl ψ ((RepIso.chrLeft ψ' _).trans
    (RepIso.sclScl ψ' ψ'' _))).trans (RepIso.sclScl ψ _ _))

/-- A prefix factor in front of a twisted module. -/
def pat_pre {D : Type} [AddCommGroup D] [Module K D] (τ : Representation K L D) (ψ : L →* Kˣ)
    {ρ : Representation K L V} {σ : Representation K L W} (e : RepIso ρ (scl ψ σ)) :
    RepIso (tp τ ρ) (scl ψ (tp τ σ)) :=
  (RepIso.tp (RepIso.refl τ) e).trans (RepIso.sclRight ψ τ σ)

end Patterns

/-! ## The Levi computations of the odd unitary parabolic -/

section Facts

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

local notation "LG" => (⊤ : Subgroup (GL (Fin m) K))

/-- `V` is `A^{[a]} ⊕ K_{det^N} ⊕ (A^{[b]})^*` over `L = GL(m, K)` (`tensor:su-cubic-cohomology`). -/
def IsBlock3 {V : Type} [AddCommGroup V] [Module K V] (ρ : Representation K LG V)
    (e : V ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))) (a : ℕ) (N : ℤ) (b : ℕ) : Prop :=
  IsProdEquiv ρ (bas LG (a, false)) ((chr (dch K m N)).prod (bas LG (b, true))) e

/-! ### `H^1` of the cubic module over the Levi subgroup -/

section LeviH1

omit [Fintype K] in
theorem fin1_bbb (hGL : GLInputs (K := K) LG) (_hm : 8 ≤ m) (s₁ s₂ s₃ : ℕ × Bool) :
    H1Zero (tp (bas LG s₁) (tp (bas LG s₂) (bas LG s₃))) :=
  bas_cube_h1 hGL _ _ _

theorem fin1_cbb (_hGL : GLInputs (K := K) LG) (hm : 8 ≤ m)
    (N : ℤ) (s₂ s₃ : ℕ × Bool) :
    H1Zero (tp (chr (dch K m N)) (tp (bas LG s₂) (bas LG s₃))) :=
  (rpH1 K LG).of_iso (pat_cbb _ _ _) (leaf_h1_2 hm N _ _)

theorem fin1_bcb (_hGL : GLInputs (K := K) LG) (hm : 8 ≤ m)
    (N : ℤ) (s₁ s₃ : ℕ × Bool) :
    H1Zero (tp (bas LG s₁) (tp (chr (dch K m N)) (bas LG s₃))) :=
  (rpH1 K LG).of_iso (pat_bcb _ _ _) (leaf_h1_2 hm N _ _)

theorem fin1_bbc (_hGL : GLInputs (K := K) LG) (hm : 8 ≤ m)
    (N : ℤ) (s₁ s₂ : ℕ × Bool) :
    H1Zero (tp (bas LG s₁) (tp (bas LG s₂) (chr (dch K m N)))) :=
  (rpH1 K LG).of_iso (pat_bbc _ _ _) (leaf_h1_2 hm N _ _)

theorem fin1_ccb (_hGL : GLInputs (K := K) LG) (hm : 8 ≤ m)
    (N N' : ℤ) (s : ℕ × Bool) :
    H1Zero (tp (chr (dch K m N)) (tp (chr (dch K m N')) (bas LG s))) :=
  (rpH1 K LG).of_iso (pat_ccb _ _ _) (by rw [← dch_add]; exact leaf_h1_1 hm _ _)

theorem fin1_cbc (_hGL : GLInputs (K := K) LG) (hm : 8 ≤ m)
    (N N' : ℤ) (s : ℕ × Bool) :
    H1Zero (tp (chr (dch K m N)) (tp (bas LG s) (chr (dch K m N')))) :=
  (rpH1 K LG).of_iso (pat_cbc _ _ _) (by rw [← dch_add]; exact leaf_h1_1 hm _ _)

theorem fin1_bcc (_hGL : GLInputs (K := K) LG) (hm : 8 ≤ m)
    (N N' : ℤ) (s : ℕ × Bool) :
    H1Zero (tp (bas LG s) (tp (chr (dch K m N)) (chr (dch K m N')))) :=
  (rpH1 K LG).of_iso (pat_bcc _ _ _) (by rw [← dch_add]; exact leaf_h1_1 hm _ _)

theorem fin1_ccc (_hGL : GLInputs (K := K) LG) (hm : 8 ≤ m)
    (N N' N'' : ℤ) :
    H1Zero (tp (chr (dch K m N)) (tp (chr (dch K m N')) (chr (dch K m N'')))) :=
  (rpH1 K LG).of_iso (pat_ccc _ _ _) (by rw [← dch_add, ← dch_add]; exact leaf_h1_0 hm _)

/-- **Levi `H^1` of `T`** (`tensor:su-cubic-cohomology`): "Levi `H^1` of `T` vanishes on each summand",
by cubic `H^1`, natural `H^1`, `H^1` of length two (`family:finite-gl`) and the
determinant-character assertion. -/
theorem levi3_h1 (hGL : GLInputs (K := K) LG) (hm : 8 ≤ m) {V₁ V₂ V₃ : Type} [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    {ρ₁ : Representation K LG V₁} {ρ₂ : Representation K LG V₂}
    {ρ₃ : Representation K LG V₃} {e₁ e₂ e₃} {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} {N₁ N₂ N₃ : ℤ}
    (h₁ : IsBlock3 ρ₁ e₁ a₁ N₁ b₁) (h₂ : IsBlock3 ρ₂ e₂ a₂ N₂ b₂)
    (h₃ : IsBlock3 ρ₃ e₃ a₃ N₃ b₃) : H1Zero (tp ρ₁ (tp ρ₂ ρ₃)) := by
  refine split₁ (rpH1 K LG) h₁ _ ?_ ?_ ?_ <;> refine split₂ (rpH1 K LG) h₂ _ _ ?_ ?_ ?_ <;>
    refine split₃ (rpH1 K LG) h₃ _ _ ?_ ?_ ?_ <;>
    first
    | exact fin1_bbb hGL hm _ _ _
    | exact fin1_cbb hGL hm _ _ _
    | exact fin1_bcb hGL hm _ _ _
    | exact fin1_bbc hGL hm _ _ _
    | exact fin1_ccb hGL hm _ _ _
    | exact fin1_cbc hGL hm _ _ _
    | exact fin1_bcc hGL hm _ _ _
    | exact fin1_ccc hGL hm _ _ _

end LeviH1

/-- **Levi `H^2` of a factor** (`tensor:su-cubic-cohomology`): natural `H^2` and the one-dimensional
character. -/
theorem levi3_h2 (hGL : GLInputs (K := K) LG) (hm : 8 ≤ m) {V : Type} [AddCommGroup V]
    [Module K V] {ρ : Representation K LG V} {e}
    {a b : ℕ} {N : ℤ} (h : IsBlock3 ρ e a N b) : H2Zero ρ :=
  split₀ (rpH2 K LG) h (bas_h2 hGL _) (chr_h2 hm _ fun A hA => dch_sl N A hA) (bas_h2 hGL _)

end Facts

end GroupIso.W6CubH1
