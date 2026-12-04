import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Tup

/-!
# A large simple constituent of a commuting family gives a field quotient

The commuting-family argument of `tensor:field-quotient-alternative` controls the simple subquotients in the bad-tuple branch of Step G7.

Let `Σ` be a family of linear maps of `V = K^n` commuting with a matrix algebra `B`, and let `U/L`
be a simple `Σ`-invariant subquotient with `2 dim(U/L) > n`. Then `B` has a field quotient whose
kernel annihilates a subspace of dimension at least `dim(U/L)`. Take the least `Σ`-invariant subspace `U₀` that
covers `U/L`. By minimality, every element of `B` either kills `U₀` or maps it
bijectively onto itself, so `B` acts on `U₀` through a finite domain, a field.

* `cover_inf`: two `Σ`-invariant subspaces covering `U/L` meet in one covering `U/L`;
* `exists_least`: the least covering subspace `U₀`;
* `kill_or_bij`: an element commuting with `Σ` kills `U₀` or maps it injectively onto itself;
* `qpass_of_simple`: the field quotient (`W17Bal.QPass`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W19NatSmall

open Matrix Module

variable {K : Type} [Field K] [Finite K] {n : ℕ}
  (Sg : Set ((Fin n → K) →ₗ[K] (Fin n → K)))

/-- `M` is invariant under the family `Sg`. -/
def Inv (M : Submodule K (Fin n → K)) : Prop := ∀ σ ∈ Sg, ∀ v ∈ M, σ v ∈ M

/-- `M` covers the subquotient `U/L`: it is invariant and `M ⊓ U ⊄ L`. -/
def Covers (L U M : Submodule K (Fin n → K)) : Prop := Inv Sg M ∧ ¬ M ⊓ U ≤ L

variable {Sg} {L U : Submodule K (Fin n → K)}

omit [Finite K] in
/-- A covering subspace maps onto the simple subquotient. -/
theorem sup_eq_of_covers (hL : Inv Sg L) (hU : Inv Sg U) (hLU : L ≤ U)
    (hsimple : ∀ M, Inv Sg M → L ≤ M → M ≤ U → M = L ∨ M = U) {M : Submodule K (Fin n → K)}
    (hM : Covers Sg L U M) : M ⊓ U ⊔ L = U := by
  have hinv : Inv Sg (M ⊓ U ⊔ L) := by
    intro σ hσ v hv
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
    rw [map_add]
    exact Submodule.add_mem_sup ⟨hM.1 σ hσ x hx.1, hU σ hσ x hx.2⟩ (hL σ hσ y hy)
  rcases hsimple _ hinv le_sup_right (sup_le inf_le_right hLU) with h | h
  · exact absurd (le_sup_left.trans h.le) hM.2
  · exact h

omit [Finite K] in
/-- The dimension count of a covering subspace: `dim (M ⊓ U) - dim (M ⊓ U ⊓ L) = dim U - dim L`. -/
theorem finrank_covers (hL : Inv Sg L) (hU : Inv Sg U) (hLU : L ≤ U)
    (hsimple : ∀ M, Inv Sg M → L ≤ M → M ≤ U → M = L ∨ M = U) {M : Submodule K (Fin n → K)}
    (hM : Covers Sg L U M) :
    finrank K (M ⊓ U : Submodule K (Fin n → K)) + finrank K L =
      finrank K U + finrank K (M ⊓ U ⊓ L : Submodule K (Fin n → K)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (M ⊓ U) L
  rw [sup_eq_of_covers hL hU hLU hsimple hM] at h
  omega

variable (hL : Inv Sg L) (hU : Inv Sg U) (hLU : L ≤ U)
  (hsimple : ∀ M, Inv Sg M → L ≤ M → M ≤ U → M = L ∨ M = U)
  (hbig : n < 2 * (finrank K U - finrank K L))
include hL hU hLU hsimple hbig

omit [Finite K] hL hU hsimple in
/-- A subspace of dimension at least `dim U - dim L` meeting `U` inside `L` is impossible. -/
theorem not_le_of_big {Y : Submodule K (Fin n → K)}
    (hY : finrank K U - finrank K L ≤ finrank K Y) (hYU : Y ⊓ U ≤ L) : False := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq Y U
  have h1 : finrank K (Y ⊔ U : Submodule K (Fin n → K)) ≤ n := by
    simpa using Submodule.finrank_le (Y ⊔ U)
  have h2 : finrank K (Y ⊓ U : Submodule K (Fin n → K)) ≤ finrank K L := Submodule.finrank_mono hYU
  have h3 : finrank K L ≤ finrank K U := Submodule.finrank_mono hLU
  omega

omit [Finite K] in
/-- **Two covering subspaces meet in a covering subspace** (one copy of `U/L`). -/
theorem cover_inf {M₁ M₂ : Submodule K (Fin n → K)} (h₁ : Covers Sg L U M₁)
    (h₂ : Covers Sg L U M₂) : Covers Sg L U (M₁ ⊓ M₂) := by
  refine ⟨fun σ hσ v hv => ⟨h₁.1 σ hσ v hv.1, h₂.1 σ hσ v hv.2⟩, fun hle => ?_⟩
  have e₁ := finrank_covers hL hU hLU hsimple h₁
  have e₂ := finrank_covers hL hU hLU hsimple h₂
  -- `W₁ = M₁ ⊓ U`, `W₂ = M₂ ⊓ U` with `W₁ ⊓ W₂ ≤ L`
  set W₁ : Submodule K (Fin n → K) := M₁ ⊓ U
  set W₂ : Submodule K (Fin n → K) := M₂ ⊓ U
  have h12 : W₁ ⊓ W₂ ≤ W₁ ⊓ L := le_inf inf_le_left (le_trans (by
    intro v hv; exact ⟨⟨hv.1.1, hv.2.1⟩, hv.1.2⟩) hle)
  have hd12 : finrank K (W₁ ⊓ W₂ : Submodule K (Fin n → K)) ≤
      finrank K (W₁ ⊓ L : Submodule K (Fin n → K)) := Submodule.finrank_mono h12
  have hs := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  -- `W₁ ⊔ W₂` has dimension at least `2 (dim U - dim L)`
  have hY : finrank K U - finrank K L ≤ finrank K W₂ := by
    have : finrank K (W₂ ⊓ L : Submodule K (Fin n → K)) ≤ finrank K W₂ :=
      Submodule.finrank_mono inf_le_left
    omega
  have hn : finrank K (W₁ ⊔ W₂ : Submodule K (Fin n → K)) ≤ n := by
    simpa using Submodule.finrank_le (W₁ ⊔ W₂)
  omega

omit [Finite K] in
/-- **The least covering subspace** `U₀`: it covers `U/L` and lies in every covering subspace. -/
theorem exists_least (hlt : L < U) :
    ∃ U₀, Covers Sg L U U₀ ∧ ∀ M, Covers Sg L U M → U₀ ≤ M := by
  classical
  have hex : ∃ k, ∃ M, Covers Sg L U M ∧ finrank K M = k :=
    ⟨_, ⊤, ⟨fun _ _ _ _ => Submodule.mem_top, by rw [top_inf_eq]; exact not_le_of_gt hlt⟩, rfl⟩
  obtain ⟨U₀, hU₀, hk⟩ := Nat.find_spec hex
  refine ⟨U₀, hU₀, fun M hM => ?_⟩
  have hc := cover_inf hL hU hLU hsimple hbig hU₀ hM
  have hle : finrank K U₀ ≤ finrank K (U₀ ⊓ M : Submodule K (Fin n → K)) := by
    rw [hk]; exact Nat.find_min' hex ⟨_, hc, rfl⟩
  have e := Submodule.eq_of_le_of_finrank_le (inf_le_left : U₀ ⊓ M ≤ U₀) hle
  rw [← e]; exact inf_le_right

omit [Finite K] in
/-- **An element commuting with `Σ` kills `U₀` or maps it injectively onto itself.** -/
theorem kill_or_bij {U₀ : Submodule K (Fin n → K)} (hU₀ : Covers Sg L U U₀)
    (hmin : ∀ M, Covers Sg L U M → U₀ ≤ M) (b : (Fin n → K) →ₗ[K] (Fin n → K))
    (hb : ∀ σ ∈ Sg, ∀ v, σ (b v) = b (σ v)) :
    (∀ v ∈ U₀, b v = 0) ∨ (U₀.map b = U₀ ∧ ∀ v ∈ U₀, b v = 0 → v = 0) := by
  set T₀ : Submodule K (Fin n → K) := U₀ ⊓ LinearMap.ker b
  have hT₀ : Inv Sg T₀ := fun σ hσ v hv =>
    ⟨hU₀.1 σ hσ v hv.1, by
      have h2 : b v = 0 := hv.2
      show b (σ v) = 0
      rw [← hb σ hσ, h2, map_zero]⟩
  by_cases hcov : ¬ T₀ ⊓ U ≤ L
  · left
    intro v hv
    exact (hmin T₀ ⟨hT₀, hcov⟩ hv).2
  push Not at hcov
  right
  -- the image of `U₀` covers `U/L`
  set Mb : Submodule K (Fin n → K) := U₀.map b
  have hMb : Inv Sg Mb := by
    rintro σ hσ _ ⟨v, hv, rfl⟩
    exact ⟨σ v, hU₀.1 σ hσ v hv, (hb σ hσ v).symm⟩
  set W : Submodule K (Fin n → K) := U₀ ⊓ U
  have hW := finrank_covers hL hU hLU hsimple hU₀
  -- `dim b(W) ≥ dim W - dim (W ⊓ L) = dim U - dim L`
  have hkerW : W ⊓ LinearMap.ker b ≤ W ⊓ L := fun v hv =>
    ⟨hv.1, hcov ⟨⟨hv.1.1, hv.2⟩, hv.1.2⟩⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (b.domRestrict W)
  have hker : finrank K (LinearMap.ker (b.domRestrict W)) =
      finrank K (W ⊓ LinearMap.ker b : Submodule K (Fin n → K)) := by
    rw [LinearMap.ker_domRestrict]
    have e : (LinearMap.ker b).comap W.subtype = (W ⊓ LinearMap.ker b).comap W.subtype := by
      ext v; simp
    rw [e]
    exact (Submodule.comapSubtypeEquivOfLe (inf_le_left : W ⊓ LinearMap.ker b ≤ W)).finrank_eq
  have hrange : finrank K (LinearMap.range (b.domRestrict W)) = finrank K (W.map b) := by
    rw [LinearMap.range_domRestrict]
  have hYdim : finrank K U - finrank K L ≤ finrank K (W.map b) := by
    have h1 : finrank K (W ⊓ LinearMap.ker b : Submodule K (Fin n → K)) ≤
        finrank K (W ⊓ L : Submodule K (Fin n → K)) := Submodule.finrank_mono hkerW
    have hW' : finrank K W + finrank K L = finrank K U + finrank K (W ⊓ L : Submodule K _) := hW
    omega
  have hWMb : W.map b ≤ Mb := Submodule.map_mono inf_le_left
  have hMbcov : Covers Sg L U Mb := ⟨hMb, fun hle =>
    not_le_of_big hLU hbig hYdim (le_trans (inf_le_inf_right _ hWMb) hle)⟩
  have hle : U₀ ≤ Mb := hmin Mb hMbcov
  -- dimensions force equality and injectivity
  have hrk0 := LinearMap.finrank_range_add_finrank_ker (b.domRestrict U₀)
  have hr0 : LinearMap.range (b.domRestrict U₀) = Mb := by rw [LinearMap.range_domRestrict]
  rw [hr0] at hrk0
  have hfle : finrank K U₀ ≤ finrank K Mb := Submodule.finrank_mono hle
  have hk0 : finrank K (LinearMap.ker (b.domRestrict U₀)) = 0 := by omega
  rw [Submodule.finrank_eq_zero] at hk0
  refine ⟨(Submodule.eq_of_le_of_finrank_le hle (by omega)).symm, fun v hv hbv => ?_⟩
  have : (⟨v, hv⟩ : U₀) ∈ LinearMap.ker (b.domRestrict U₀) := by
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply]; exact hbv
  rw [hk0, Submodule.mem_bot] at this
  exact congrArg Subtype.val this

omit [Finite K] hbig in
/-- A covering subspace has dimension at least `dim U - dim L`. -/
theorem le_finrank_of_covers {M : Submodule K (Fin n → K)} (hM : Covers Sg L U M) :
    finrank K U - finrank K L ≤ finrank K M := by
  have h := finrank_covers hL hU hLU hsimple hM
  have h1 : finrank K (M ⊓ U : Submodule K (Fin n → K)) ≤ finrank K M :=
    Submodule.finrank_mono inf_le_left
  omega

/-- **A large simple constituent of a family commuting with `B` gives a field quotient of `B`**
(`tensor:field-quotient-alternative`): if `Σ` commutes with every element of the matrix algebra
`B` and `U/L` is a simple `Σ`-invariant subquotient with `2 dim(U/L) > n` and
`dim(U/L) ≥ need`, then `B` has a field quotient whose kernel annihilates a subspace of dimension
at least `need`. -/
theorem qpass_of_simple (B : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (hcomm : ∀ σ ∈ Sg, ∀ X ∈ B, ∀ v, σ (X *ᵥ v) = X *ᵥ σ v) {need : ℕ}
    (hneed : need ≤ finrank K U - finrank K L) :
    GroupIso.W17Bal.QPass need B := by
  classical
  have hlt : L < U := by
    refine lt_of_le_of_ne hLU fun e => ?_
    rw [e] at hbig; omega
  obtain ⟨U₀, hU₀, hmin⟩ := exists_least hL hU hLU hsimple hbig hlt
  have hdim := le_finrank_of_covers hL hU hLU hsimple hU₀
  have hpos : 0 < finrank K U₀ := by
    have : finrank K L < finrank K U := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  -- every element of `B` kills `U₀` or maps it bijectively onto itself
  have hkb : ∀ X : B, (∀ v ∈ U₀, (X : Matrix (Fin n) (Fin n) K) *ᵥ v = 0) ∨
      (U₀.map (Matrix.toLin' (X : Matrix (Fin n) (Fin n) K)) = U₀ ∧
        ∀ v ∈ U₀, (X : Matrix (Fin n) (Fin n) K) *ᵥ v = 0 → v = 0) := fun X => by
    have h := kill_or_bij hL hU hLU hsimple hbig hU₀ hmin
      (Matrix.toLin' (X : Matrix (Fin n) (Fin n) K)) fun σ hσ v => by
        simp only [Matrix.toLin'_apply]; exact hcomm σ hσ X X.2 v
    simpa only [Matrix.toLin'_apply] using h
  have hmaps : ∀ X : B, ∀ v ∈ U₀, (X : Matrix (Fin n) (Fin n) K) *ᵥ v ∈ U₀ := by
    intro X v hv
    rcases hkb X with h | h
    · rw [h v hv]; exact U₀.zero_mem
    · rw [← h.1]; exact ⟨v, hv, by simp [Matrix.toLin'_apply]⟩
  -- the restriction to `U₀`
  let res : B →+* Module.End K U₀ :=
    { toFun := fun X => (Matrix.toLin' (X : Matrix (Fin n) (Fin n) K)).restrict
        (fun v hv => hmaps X v hv)
      map_one' := by
        apply LinearMap.ext; intro v; apply Subtype.ext
        show ((1 : B) : Matrix (Fin n) (Fin n) K) *ᵥ (v : Fin n → K) = v
        simp
      map_mul' := fun X Y => by
        apply LinearMap.ext; intro v; apply Subtype.ext
        show ((X * Y : B) : Matrix (Fin n) (Fin n) K) *ᵥ (v : Fin n → K) =
          (X : Matrix (Fin n) (Fin n) K) *ᵥ ((Y : Matrix (Fin n) (Fin n) K) *ᵥ (v : Fin n → K))
        rw [Subalgebra.coe_mul, Matrix.mulVec_mulVec]
      map_zero' := by
        apply LinearMap.ext; intro v; apply Subtype.ext
        show ((0 : B) : Matrix (Fin n) (Fin n) K) *ᵥ (v : Fin n → K) = 0
        simp
      map_add' := fun X Y => by
        apply LinearMap.ext; intro v; apply Subtype.ext
        show ((X + Y : B) : Matrix (Fin n) (Fin n) K) *ᵥ (v : Fin n → K) =
          (X : Matrix (Fin n) (Fin n) K) *ᵥ (v : Fin n → K) +
            (Y : Matrix (Fin n) (Fin n) K) *ᵥ (v : Fin n → K)
        rw [Subalgebra.coe_add, Matrix.add_mulVec] }
  have hres : ∀ X : B, ∀ v : U₀, ((res X v : U₀) : Fin n → K) =
      (X : Matrix (Fin n) (Fin n) K) *ᵥ (v : Fin n → K) := fun X v => rfl
  set R := res.range
  -- nonzero elements of the image are injective
  have hinj : ∀ X : B, res X ≠ 0 → Function.Injective (res X) := by
    intro X hX
    rcases hkb X with h | h
    · exact absurd (LinearMap.ext fun v => Subtype.ext (by rw [hres, h v v.2]; rfl)) hX
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have : (v : Fin n → K) = 0 := h.2 v v.2 (by rw [← hres, hv]; rfl)
      rw [Submodule.mem_bot]; exact Subtype.ext this
  have hne : Nontrivial U₀ := by
    rw [← Module.finrank_pos_iff (R := K)]; exact hpos
  have : Nontrivial R := ⟨⟨0, 1, fun h => by
    have h1 : ((1 : R) : Module.End K U₀) = 0 := (congrArg Subtype.val h).symm
    obtain ⟨w, hw⟩ := exists_ne (0 : U₀)
    exact hw (by simpa using congrArg (fun f : Module.End K U₀ => f w) h1)⟩⟩
  have : NoZeroDivisors R := ⟨fun {x y} hxy => by
    by_contra hne'
    push Not at hne'
    obtain ⟨_, X, rfl⟩ := x
    obtain ⟨_, Y, rfl⟩ := y
    have hx : res X ≠ 0 := fun h => hne'.1 (Subtype.ext h)
    have hy : res Y ≠ 0 := fun h => hne'.2 (Subtype.ext h)
    obtain ⟨v, hv⟩ : ∃ v, res Y v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy (LinearMap.ext hall)
    have h1 : res X (res Y v) = 0 := by
      have := congrArg (fun f : R => (f : Module.End K U₀) v) hxy
      simpa using this
    exact hv (hinj X hx (by rw [h1, map_zero]))⟩
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  have : Finite (Module.End K U₀) := Module.finite_of_finite K
  have : Finite R := Subtype.finite
  have hfield : IsField R := Finite.isDomain_to_isField R
  let _ : Field R := hfield.toField
  refine ⟨R, inferInstance, res.rangeRestrict, ?_⟩
  refine le_trans hneed (le_trans hdim (Submodule.finrank_mono fun v hv X hX => ?_))
  have h0 : res X = 0 := congrArg Subtype.val hX
  have := congrArg (fun f : Module.End K U₀ => ((f ⟨v, hv⟩ : U₀) : Fin n → K)) h0
  simpa [hres] using this

end GroupIso.W19NatSmall
