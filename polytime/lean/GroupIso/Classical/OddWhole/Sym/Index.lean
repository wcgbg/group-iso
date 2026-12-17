import GroupIso.Classical.OddWhole.Sym.Parabolic

/-!
# The Siegel parabolic has index prime to `p`

Helpers for `odd_whole_hom_symplectic` (`family:odd-whole-hom`, "In either case the parabolic index
is prime to `p`", `family:odd-whole-hom`).

* `eq_L0_of_stable`: an `m`-dimensional subspace stable under every `u(S) = [[1, S], [0, 1]]`
  (`S` symmetric) is `L0`.
* `parP_index_modEq`: `[Sp(J0) : P] ≡ 1 (mod p)`: the `p`-group `U = {u(S)}` acts on `Sp(J0)/P`,
  and a fixed coset `gP` has `U g L0 = g L0`, hence `g L0 = L0` and `g ∈ P`.
* `affCoboundary_of_restrict`: `group:restriction-average` in degree one
  (`restriction_average_one_of_isUnit`, `group:restriction-average`) for the cocycles `AffCocycle` of a
  representation.
-/

namespace GroupIso.Classical.P6Sym

open GroupIso.Classical Matrix

section Index

variable {K : Type} [Field K] (m : ℕ)

/-- An `m`-dimensional subspace of `K^{m ⊕ m}` stable under every `u(S)`, `S` symmetric, is
`L0`: if it is not contained in `L0`, it contains some `w` with `y = (w_{m+k})_k ≠ 0`, and
`u(S) w - w = (S y, 0)` runs over all of `L0` (for `y_i ≠ 0` and every `j`,
`S = y_i⁻¹ (E_{ji} + E_{ij}) - y_j y_i⁻² E_{ii}` gives `S y = e_j`). -/
theorem eq_L0_of_stable (W : Submodule K (Ix m → K)) (hdim : Module.finrank K W = m)
    (hW : ∀ S : gammaSq (F := K) m, ∀ w ∈ W, uMat m (S : Matrix (Fin m) (Fin m) K) *ᵥ w ∈ W) :
    W = L0 m := by
  classical
  by_cases hle : W ≤ L0 m
  · exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim, finrank_L0])
  obtain ⟨w, hwW, hw0⟩ := Set.not_subset.1 hle
  obtain ⟨i, hi⟩ : ∃ i, w (Sum.inr i) ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 h
  set y : Fin m → K := fun k => w (Sum.inr k) with hy
  have hyi : y i ≠ 0 := hi
  have hsingle : ∀ j, (Pi.single (Sum.inl j) 1 : Ix m → K) ∈ W := by
    intro j
    set S0 : Matrix (Fin m) (Fin m) K := (y i)⁻¹ • (single j i 1 + single i j 1) -
      (y j * ((y i)⁻¹) ^ 2) • single i i 1 with hS0
    have hS0t : S0ᵀ = S0 := by
      simp only [hS0, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_add,
        Matrix.transpose_single]
      rw [add_comm (single i j (1 : K))]
    have hS0y : S0 *ᵥ y = Pi.single j 1 := by
      ext k
      simp only [hS0, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.add_mulVec,
        Matrix.single_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul,
        Pi.single_apply, Function.update_apply, Pi.zero_apply]
      by_cases hkj : k = j <;> by_cases hki : k = i
      · subst hkj; subst hki; simp only [ite_true]; field_simp; ring
      · subst hkj; simp only [hki, ite_true, ite_false]; field_simp; ring
      · subst hki; simp only [hkj, ite_true, ite_false]; field_simp; ring
      · simp [hkj, hki]
    have hu := hW ⟨S0, hS0t⟩ w hwW
    have hdiff : uMat m S0 *ᵥ w - w = Pi.single (Sum.inl j) 1 := by
      ext (k | k)
      · have := congrFun hS0y k
        simp only [uMat, fromBlocks_mulVec, Sum.elim_inl, Matrix.one_mulVec, Matrix.zero_mulVec,
          Pi.sub_apply, Pi.add_apply, Function.comp_apply, add_sub_cancel_left]
        rw [show (Pi.single (Sum.inl j) (1 : K) : Ix m → K) (Sum.inl k) =
          (Pi.single j (1 : K) : Fin m → K) k by simp [Pi.single_apply]]
        exact this
      · simp [uMat, fromBlocks_mulVec]
    rw [← hdiff]
    exact W.sub_mem hu hwW
  have hL0 : L0 m ≤ W := by
    intro v hv
    have hv' : v = ∑ j, v (Sum.inl j) • (Pi.single (Sum.inl j) 1 : Ix m → K) := by
      ext (k | k)
      · simp [Finset.sum_apply, Pi.single_apply]
      · simp [Finset.sum_apply, show v (Sum.inr k) = 0 from hv k]
    rw [hv']
    exact W.sum_mem fun j _ => W.smul_mem _ (hsingle j)
  exact (Submodule.eq_of_le_of_finrank_eq hL0 (by rw [hdim, finrank_L0])).symm

/-- If `g⁻¹ u(S) g ∈ P` for every symmetric `S`, then `g ∈ P`. -/
theorem mem_parP_of_conj (g : sp0 (K := K) m)
    (h : ∀ S : gammaSq (F := K) m, g⁻¹ * uHom m (Multiplicative.ofAdd S) * g ∈ parP m) :
    g ∈ parP m := by
  set W := gmap m (g : GL (Ix m) K) (L0 m) with hWdef
  have hdim : Module.finrank K W = m := by rw [finrank_gmap, finrank_L0]
  refine eq_L0_of_stable m W hdim fun S w hw => ?_
  have hS : gmap m ((g⁻¹ * uHom m (Multiplicative.ofAdd S) * g : sp0 (K := K) m) : GL (Ix m) K)
      (L0 m) = L0 m := h S
  have hstab : gmap m ((uHom m (Multiplicative.ofAdd S) : sp0 (K := K) m) : GL (Ix m) K) W = W := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, gmap_mul] at hS
    calc gmap m ((uHom m (Multiplicative.ofAdd S) : sp0 (K := K) m) : GL (Ix m) K) W
        = gmap m (g : GL (Ix m) K) (gmap m (g : GL (Ix m) K)⁻¹
            (gmap m ((uHom m (Multiplicative.ofAdd S) : sp0 (K := K) m) : GL (Ix m) K)
              (gmap m (g : GL (Ix m) K) (L0 m)))) := by
          rw [← gmap_mul m (g : GL (Ix m) K), mul_inv_cancel, gmap_one]
      _ = W := by rw [hS]
  rw [← hstab]
  exact Submodule.mem_map_of_mem hw

variable [Fintype K]

/-- **The Siegel parabolic has index prime to `p`** (`family:odd-whole-hom`): `[Sp(J0) : P] ≡ 1 (mod p)`.
The radical `U = {u(S)}` is a `p`-group (`u(S)^p = u(p S) = 1`), and its only fixed point on
`Sp(J0)/P` is the trivial coset (`mem_parP_of_conj`), so the index is `≡ 1 (mod p)`
(`IsPGroup.card_modEq_card_fixedPoints`). -/
theorem parP_index_modEq (p : ℕ) [Fact p.Prime] [CharP K p] :
    (parP (K := K) m).index ≡ 1 [MOD p] := by
  classical
  let U : Subgroup (sp0 (K := K) m) := (uHom m).range
  have hU : IsPGroup p U := by
    rintro ⟨_, x, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    simp only [pow_one, Subgroup.coe_pow, OneMemClass.coe_one]
    rw [← map_pow]
    have : x ^ p = 1 := by
      change Multiplicative.ofAdd (p • x.toAdd) = Multiplicative.ofAdd 0
      congr 1
      ext i j
      simp [nsmul_eq_mul]
    rw [this, map_one]
  have hfix : MulAction.fixedPoints U (sp0 (K := K) m ⧸ parP m) =
      {((1 : sp0 (K := K) m) : sp0 (K := K) m ⧸ parP m)} := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    simp only [MulAction.mem_fixedPoints, Set.mem_singleton_iff]
    constructor
    · intro hx
      rw [QuotientGroup.eq, mul_one, inv_mem_iff]
      refine mem_parP_of_conj m g fun S => ?_
      have := hx ⟨(uHom m (Multiplicative.ofAdd S))⁻¹, U.inv_mem ⟨_, rfl⟩⟩
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq] at this
      simpa [mul_assoc] using this
    · intro hx u
      obtain ⟨_, x, rfl⟩ := u
      rw [QuotientGroup.eq, mul_one, inv_mem_iff] at hx
      rw [Subgroup.smul_def, MulAction.Quotient.smul_mk, QuotientGroup.eq]
      refine (parP m).mul_mem ((parP m).inv_mem ((parP m).mul_mem ?_ hx)) hx
      exact uHom_mem_parP m (Multiplicative.toAdd x)
  have h := hU.card_modEq_card_fixedPoints (sp0 (K := K) m ⧸ parP m)
  have h1 : Nat.card ↥({((1 : sp0 (K := K) m) : sp0 (K := K) m ⧸ parP m)} :
      Set (sp0 (K := K) m ⧸ parP m)) = 1 := Nat.card_unique
  rw [hfix, h1] at h
  exact h

/-- The index of the Siegel parabolic is a unit of `K`. -/
theorem parP_index_isUnit (p : ℕ) [Fact p.Prime] [CharP K p] :
    IsUnit ((parP (K := K) m).index : K) := by
  have h := parP_index_modEq (K := K) m p
  have hp1 : 1 % p = 1 := Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [CharP.cast_eq_zero_iff K p] at h0
  have : (parP (K := K) m).index % p = 0 := Nat.mod_eq_zero_of_dvd h0
  rw [Nat.ModEq, this, hp1] at h
  exact zero_ne_one h

end Index

/-- `group:restriction-average` in degree one (`restriction_average_one_of_isUnit`, `group:restriction-average`)
for the cocycles of a representation: if `S ≤ G` has finite index invertible in `k`, a cocycle
that is a coboundary on `S` is a coboundary. -/
theorem affCoboundary_of_restrict {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W]
    [Module k W] (ρ : Representation k G W) (S : Subgroup G) [S.FiniteIndex]
    (hS : IsUnit (S.index : k)) {c : G → W} (hc : AffCocycle ρ c) (b : W)
    (hres : ∀ s ∈ S, c s = ρ s b - b) : AffCoboundary ρ c := by
  let _ : DistribMulAction G W :=
    { smul := fun g x => ρ g x
      one_smul := fun x => show ρ 1 x = x by simp
      mul_smul := fun g h x => show ρ (g * h) x = ρ g (ρ h x) by rw [map_mul]; rfl
      smul_zero := fun g => show ρ g 0 = 0 from map_zero _
      smul_add := fun g x y => show ρ g (x + y) = ρ g x + ρ g y from map_add _ _ _ }
  have : SMulCommClass G k W := ⟨fun g c x => (ρ g).map_smul c x⟩
  obtain ⟨b', hb'⟩ := restriction_average_one_of_isUnit (k := k) S hS (z := c)
    (fun g h => by rw [hc g h, add_comm]; rfl) ⟨b, fun s => (hres s s.2).symm⟩
  exact ⟨b', fun g => (hb' g).symm⟩

end GroupIso.Classical.P6Sym
