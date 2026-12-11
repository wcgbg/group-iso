import GroupIso.ThreeTensor.TTI2.Deep.W17Bal.Tup

/-!
# The balanced one-pair pattern: the quotient-value maps are not all zero

The last case of the balanced one-pair pattern of `tensor:affine-reduction` ("If every orientation has zero quotient-value map, every field value lies in the
original defining field ... The source belongs to the explicitly tested domain `Ω`"), in the
abstract setting of `TTI2/Deep/W17Bal/Math.lean` and `TTI2/Deep/W17Bal/Tup.lean`: outside the
domain `Ω` some mark has a quotient value outside `𝕂`.

* `finrank_comm_dvd`: `f = dim_{F} 𝕂` divides `dim V` when `V` is irreducible under `D`
  (`𝕂 = End_D(V)` is a division ring by Schur's lemma, and `V` is a `𝕂`-vector space);
* `NZ D A N₀ need T`: some mark `ξ` has, for every field quotient `φ` of its singleton algebra
  `⟨𝕂, M(ξ)⟩` whose annihilator has dimension at least `need`, a value `φ(M(ξ))` outside `φ(𝕂)`
  (the quotient-value map of `ξ` is nonzero);
* `nz_of_not_om`: if `3 (dim V - need) < dim V`, every tensor outside `Ω` has this property (a
  value `φ(M(ξ)) = φ(c)` with `c ∈ 𝕂` puts `M(ξ) - c` in the kernel of `φ`, so
  `rank(T(ξ) - c N₀) ≤ dim V - need`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W17Bal

open Matrix Module GroupIso.W16Jz

variable {K : Type*} [Field K] {G : Type*} [Group G] {m a b : ℕ}

/-! ### `dim 𝕂` divides `dim V` -/

/-- **`dim_F 𝕂` divides `dim V`** for `𝕂 = End_D(V)` and `V` irreducible under `D` (Schur's lemma:
`𝕂` is a division ring and `V` is a `𝕂`-vector space). -/
theorem finrank_comm_dvd {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K} (hA : IrrOn D A) :
    finrank K (commSub D A) ∣ a := by
  rcases Nat.eq_zero_or_pos a with rfl | hpos
  · exact dvd_zero _
  have : Nonempty (Fin a) := ⟨⟨0, hpos⟩⟩
  have : Nontrivial (commSub D A) := ⟨⟨0, 1, fun h => by
    have h1 := congrArg Subtype.val h
    exact (one_ne_zero (α := Matrix (Fin a) (Fin a) K)) (by simpa using h1.symm)⟩⟩
  let _ : DivisionRing (commSub D A) := DivisionRing.ofIsUnitOrEqZero fun x => by
    by_cases h : x = 0
    · exact Or.inr h
    · exact Or.inl (isUnit_of_mem_comm hA x h)
  let φ : commSub D A →+* Module.End K (Fin a → K) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin a) (Fin a) K ≃ₐ[K] _).toRingEquiv.toRingHom.comp
      (commSub D A).val.toRingHom
  let _ : Module (commSub D A) (Fin a → K) := Module.compHom _ φ
  have hT : IsScalarTower K (commSub D A) (Fin a → K) := ⟨fun r c v => by
    show φ (r • c) v = r • φ c v
    simp [φ]⟩
  have h := @Module.finrank_mul_finrank K (commSub D A) (Fin a → K) _ _ _ _ _ _ hT _ _ _ _
  rw [finrank_fin_fun] at h
  exact Dvd.intro _ h

/-! ### Nonzero quotient values -/

/-- **Some mark has a nonzero quotient-value map**: for some mark `ξ`, every field quotient `φ` of
the singleton algebra `⟨𝕂, M(ξ)⟩` (`tAlg` of the triple `(ξ, ξ, ξ)`) whose annihilator has
dimension at least `need` maps the operator `M(ξ)` (`M(ξ) N₀ = T(ξ)`) outside `φ(𝕂)`. -/
def NZ (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) K) (N₀ : Matrix (Fin a) (Fin b) K)
    (need : ℕ) (T : Ten K m a b) : Prop :=
  ∃ ξ : Fin m → K, ∀ (L : Type) (_ : Field L) (φ : tAlg D A N₀ T (fun _ => ξ) →+* L),
    need ≤ finrank K (GroupIso.W14T23.annKer (tAlg D A N₀ T (fun _ => ξ)) φ) →
    ∀ u v : tAlg D A N₀ T (fun _ => ξ), (u : Matrix (Fin a) (Fin a) K) * N₀ = con T ξ →
      (v : Matrix (Fin a) (Fin a) K) ∈ commSub D A → φ u ≠ φ v

/-- A matrix killing a subspace of dimension at least `need` has rank at most `a - need`. -/
theorem rank_le_of_ann {X : Matrix (Fin a) (Fin a) K} {W : Submodule K (Fin a → K)}
    (hW : ∀ w ∈ W, X *ᵥ w = 0) {need : ℕ} (hn : need ≤ finrank K W) : X.rank ≤ a - need := by
  have hle : W ≤ LinearMap.ker (Matrix.mulVecLin X) := fun w hw => hW w hw
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin X)
  rw [finrank_fin_fun] at h2
  rw [Matrix.rank]
  omega

variable {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) K} {N₀ : Matrix (Fin a) (Fin b) K}

/-- **Outside the domain `Ω` some quotient-value map is nonzero** (`tensor:affine-reduction`, for one
pair): if `3 (a - need) < a` and `T ∉ Ω`, then `NZ D A N₀ need T`. -/
theorem nz_of_not_om {need : ℕ} (hneed : 3 * (a - need) < a) {T : Ten K m a b}
    (hT : T ∉ Om A D N₀) : NZ D A N₀ need T := by
  simp only [Om, Set.mem_ofPred_eq, not_forall] at hT
  obtain ⟨ξ, hξ⟩ := hT
  refine ⟨ξ, fun L _ φ hφ u v hu hv he => hξ ⟨v, hv, ?_⟩⟩
  have hk : φ (u - v) = 0 := by rw [map_sub, he, sub_self]
  have hr : ((u : Matrix (Fin a) (Fin a) K) - (v : Matrix (Fin a) (Fin a) K)).rank ≤ a - need :=
    rank_le_of_ann (fun w hw => by simpa using hw (u - v) hk) hφ
  have e : con T ξ - (v : Matrix (Fin a) (Fin a) K) * N₀ =
      ((u : Matrix (Fin a) (Fin a) K) - (v : Matrix (Fin a) (Fin a) K)) * N₀ := by
    rw [Matrix.sub_mul, hu]
  show 3 * (con T ξ - (v : Matrix (Fin a) (Fin a) K) * N₀).rank < a
  rw [e]
  have := Matrix.rank_mul_le_left
    ((u : Matrix (Fin a) (Fin a) K) - (v : Matrix (Fin a) (Fin a) K)) N₀
  omega

end GroupIso.W17Bal
