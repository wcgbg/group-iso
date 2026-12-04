import GroupIso.ThreeTensor.Alg3.W5Cubic.Lonely
import GroupIso.ThreeTensor.Alg3.W5Cubic.SlotBase
import GroupIso.Deg2.W4Bridge.NatIrred
import GroupIso.Deg2.Cl2.Perfect
import GroupIso.ThreeTensor.Alg3.W6Cubic.OneFactor

/-!
# `tensor:cubic-cohomology` after prime-field descent, on the cover of a central product

The sub-step `fp_cubic_h1` of `GroupIso.W4Cubic.cubic_targets_h1` (`H^1(D, C_j) = 0`, `cubic:detection`): the vanishing of `H^1(D, T/J(T))` of `tensor:cubic-cohomology` for
a cubic tensor product over `F_p` of natural or dual modules of the factors of an explicit central
product in the stable range, acting through its cover `∏ G_i`. `tensor:cubic-cohomology` states that
the assertions of `tensor:cubic-cohomology` "hold after prime-field descent, with fixed
multiplicities, and for a central-product image given with its quotient map".

* `fp_cubic_h1` (reduced): a position whose factor occurs in no other position splits off
  (`lonely₁`, `₂`, `₃`, over `F_p`, `app:classical-cohomology-proof`, `tensor:cubic-cohomology`), using that the cover is
  perfect (`Deg2.Cl2.group_perfect`) and that a natural module has no fixed vectors under its
  factor (`fp_h0Zero_single`, from the irreducibility over `F_p`,
  `GroupIso.W4Bridge.natActD_addIrreducible`).
* `fp_cubic_h1_one` (proved, through `GroupIso.Classical.tensor_cubic_one_factor`): the three
  positions on one factor, by the field descent of `tensor:cubic-cohomology` (`W6Cubic.h1_descent`,
  `ThreeTensor/Alg3/W6Cubic/*.lean`).
-/

namespace GroupIso.W5Cubic

open GroupIso.Classical GroupIso.Deg2 Matrix

/-- **`H^1(D, T/J(T)) = 0` after prime-field descent, one factor** (the field descent of the
proof of `tensor:cubic-cohomology`, applied to the defining-field
statement `GroupIso.Classical.tensor_cubic_one_factor` for one factor, `tensor:cubic-cohomology`; this
is the prime-field form asserted at `tensor:cubic-cohomology`, used by `cubic:detection` at `cubic:detection`). Let `cp` be a valid explicit central product of classical groups in the
stable range in characteristic `p`, `j` one of its factors, and let `V₁, V₂, V₃` be
`F_p`-representations of its cover `∏ G_i` such that each `V_r` is, through an additive (hence
`F_p`-linear) isomorphism `e_r`, the natural module `K_j^{n_j}` of the factor `G_j`
(`b_r = false`) or its dual (`b_r = true`). Then the cubic module `T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃`
satisfies `H^1(∏ G_i, T/J(T)) = 0`, where `J(T)` is the pairing submodule over `F_p`
(`tensor:pairing-submodule`).

Proof (`ThreeTensor/Alg3/W6Cubic/*.lean`): with `K = K_j` of degree `f` over `F_p`, the
`F_p`-tensor product decomposes, as `K ⊗_{F_p} K ≅ ∏_{r < f} K` (`a ⊗ b ↦ (a b^{p^r})_r`), into
the `K`-tensor products `V^{[0]} ⊗_K V^{[r]} ⊗_K V^{[s]}` of Frobenius twists of the natural or
dual module (`W6Cubic.triMap`, bijective and equivariant), and `J(T)` decomposes accordingly
(`W6Cubic.mem_pairingSub_iff`: an invariant pairing over `F_p` is, componentwise, an invariant
pairing of the twisted components), so `H^1` descends (`W6Cubic.h1_descent`). For each component,
`G_j` is the derived group of the classical form `Deg2.Cl2.toClForm` (valid, in the stable
range), the twisted action is `oneRep (r, b)` (`W6Cubic.natActD_map_fr`), and
`tensor_cubic_one_factor` gives `H^1 = 0` for the factor, which inflates to `∏ G_i`
(`W6Cubic.comp_cubic_h1`). In characteristic two, `tensor_cubic_one_factor` rests on the
parabolic steps `GroupIso.Classical.su_cubic_h1_stab_trivChar` and
`GroupIso.Classical.omega_cubic_h1_stab` of Appendix C.5. -/
theorem fp_cubic_h1_one {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} (hcp : cp.Valid p)
    (hst : ∀ F ∈ cp.factors, F.Stable) {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]
    (ρ₁ : Representation (ZMod p) cp.Cover V₁) (ρ₂ : Representation (ZMod p) cp.Cover V₂)
    (ρ₃ : Representation (ZMod p) cp.Cover V₃) (j : cp.ι) (b₁ b₂ b₃ : Bool)
    (e₁ : V₁ ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (e₂ : V₂ ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (e₃ : V₃ ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
    (he₁ : ∀ x v, e₁ (ρ₁ x v) = Alg.natActD cp j b₁ x *ᵥ e₁ v)
    (he₂ : ∀ x v, e₂ (ρ₂ x v) = Alg.natActD cp j b₂ x *ᵥ e₂ v)
    (he₃ : ∀ x v, e₃ (ρ₃ x v) = Alg.natActD cp j b₃ x *ᵥ e₃ v) :
    H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  obtain ⟨hFv, hFp⟩ := hcp.factors _ (List.getElem_mem j.2)
  have hS := hst _ (List.getElem_mem j.2)
  subst hFp
  have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
  have : CharP (cp.factors[j]).K (cp.factors[j]).field.p := Cl2.charP_K
  let _ : Fintype (cp.factors[j]).K := Cl2.fintypeK hFv.field
  have hd := Cl2.toClForm_derived hFv.field hFv.form
  exact W6Cubic.h1_descent (Cl2.card_K hFv.field)
    ⟨W6Cubic.twist_slot hd ρ₁ b₁ e₁ he₁, W6Cubic.twist_slot hd ρ₂ b₂ e₂ he₂,
      W6Cubic.twist_slot hd ρ₃ b₃ e₃ he₃⟩
    fun r s => W6Cubic.comp_cubic_h1 hd (Cl2.toClForm_valid hFv.field hFv.form)
      (Cl2.toClForm_stable hFv.field hFv.form hS) b₁ b₂ b₃ r s

section Natural

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} {V : Type} [AddCommGroup V]
  [Module (ZMod p) V] {ρ : Representation (ZMod p) cp.Cover V} {j : cp.ι} {b : Bool}
  {e : V ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)}

/-- A natural or dual module of the factor `j` depends only on the coordinate `j`. -/
theorem depOn_of (he : ∀ x v, e (ρ x v) = Alg.natActD cp j b x *ᵥ e v) : DepOn ρ j := by
  intro x x' hx
  refine LinearMap.ext fun v => e.injective ?_
  rw [he, he]
  simp only [Alg.natActD, hx]

/-- **A natural or dual module of a stable factor has no fixed vectors under that factor**: the
fixed vectors form an invariant additive subgroup, so they are `0` or everything
(`GroupIso.W4Bridge.natActD_addIrreducible`); if everything were fixed, every additive subgroup
would be invariant, which is impossible in dimension `≥ 2`. -/
theorem fp_h0Zero_single (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    (he : ∀ x v, e (ρ x v) = Alg.natActD cp j b x *ᵥ e v) :
    H0Zero (ρ.comp (MonoidHom.mulSingle (fun i : cp.ι => ↥(cp.factors[i]).group) j)) := by
  have hdep := depOn_of he
  obtain ⟨hFv, -⟩ := hcp.factors _ (List.getElem_mem j.2)
  have : Fact (cp.factors[j]).field.p.Prime := ⟨hFv.field.prime⟩
  have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
  -- fixed under the factor means fixed under the whole cover
  have hall : ∀ v, (∀ x, ρ x v = v) → v = 0 := by
    intro v hv
    let W : AddSubgroup (Fin (cp.factors[j]).n → (cp.factors[j]).K) :=
      { carrier := {w | ∀ x, ρ x (e.symm w) = e.symm w}
        add_mem' := fun {w w'} hw hw' x => by rw [map_add, map_add, hw x, hw' x]
        zero_mem' := fun x => by rw [map_zero, map_zero]
        neg_mem' := fun {w} hw x => by rw [map_neg, map_neg, hw x] }
    have hW : ∀ x : cp.Cover, ∀ w ∈ W, Alg.natActD cp j b x *ᵥ w ∈ W := by
      intro x w hw
      have : Alg.natActD cp j b x *ᵥ w = w := by
        conv_lhs => rw [← e.apply_symm_apply w]
        rw [← he, hw x, e.apply_symm_apply]
      rw [this]; exact hw
    rcases W4Bridge.natActD_addIrreducible cp hcp hst j b W hW with h | h
    · have : e v ∈ W := fun x => by rw [e.symm_apply_apply]; exact hv x
      rw [h, AddSubgroup.mem_bot] at this
      exact (e.map_eq_zero_iff).1 this
    · -- every vector is fixed, so every additive subgroup is invariant
      have hfix : ∀ x : cp.Cover, ∀ w, Alg.natActD cp j b x *ᵥ w = w := by
        intro x w
        have hw : w ∈ W := h ▸ AddSubgroup.mem_top w
        conv_lhs => rw [← e.apply_symm_apply w]
        rw [← he, hw x, e.apply_symm_apply]
      have hn : 2 ≤ (cp.factors[j]).n :=
        le_trans (by norm_num) (hst _ (List.getElem_mem j.2)).1
      let U : AddSubgroup (Fin (cp.factors[j]).n → (cp.factors[j]).K) :=
        { carrier := {w | w ⟨0, by omega⟩ = 0}
          add_mem' := fun {w w'} hw hw' => by simp only [Set.mem_ofPred_eq, Pi.add_apply] at *; rw [hw, hw', add_zero]
          zero_mem' := rfl
          neg_mem' := fun {w} hw => by simp only [Set.mem_ofPred_eq, Pi.neg_apply] at *; rw [hw, neg_zero] }
      rcases W4Bridge.natActD_addIrreducible cp hcp hst j b U
          (fun x w hw => by rw [hfix x w]; exact hw) with hU | hU
      · have : (Pi.single ⟨1, by omega⟩ 1 : Fin (cp.factors[j]).n → (cp.factors[j]).K) ∈ U := by
          show (Pi.single (⟨1, by omega⟩ : Fin (cp.factors[j]).n) (1 : (cp.factors[j]).K))
            ⟨0, by omega⟩ = 0
          exact Pi.single_eq_of_ne (fun h => by simp [Fin.ext_iff] at h) _
        rw [hU, AddSubgroup.mem_bot] at this
        have h1 := congrFun this ⟨1, by omega⟩
        simp only [Pi.single_eq_same, Pi.zero_apply] at h1
        exact absurd h1 one_ne_zero
      · have : (Pi.single ⟨0, by omega⟩ 1 : Fin (cp.factors[j]).n → (cp.factors[j]).K) ∈ U :=
          hU ▸ AddSubgroup.mem_top _
        have h1 : (Pi.single ⟨0, by omega⟩ 1 : Fin (cp.factors[j]).n → (cp.factors[j]).K)
            ⟨0, by omega⟩ = 0 := this
        simp only [Pi.single_eq_same] at h1
        exact absurd h1 one_ne_zero
  intro v _ hv
  rw [AddSubgroup.mem_bot]
  refine hall v fun x => ?_
  have h := hv (x j)
  rw [AddSubgroup.mem_bot, sub_eq_zero] at h
  rw [hdep x (MonoidHom.mulSingle _ j (x j)) (by simp)]
  exact h

/-- A natural module is finite-dimensional over `F_p`. -/
theorem finiteDimensional_of (hcp : cp.Valid p)
    (e : V ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)) : FiniteDimensional (ZMod p) V := by
  have : Finite (cp.factors[j]).K := (factor_field cp hcp j).1
  have : Finite V := Finite.of_equiv _ e.toEquiv.symm
  exact Module.Finite.of_finite

end Natural

/-- The cover of a valid central product in the stable range is perfect
(`Deg2.Cl2.group_perfect`, from `Cited.kleidmanLiebeck90_classical_quasisimple`). -/
theorem cover_perfect {p : ℕ} {cp : CentralProductPres} (hcp : cp.Valid p)
    (hst : ∀ F ∈ cp.factors, F.Stable) : commutator cp.Cover = ⊤ :=
  commutator_pi_eq_top fun i =>
    Cl2.group_perfect (hcp.factors _ (List.getElem_mem i.2)).1 (hst _ (List.getElem_mem i.2))

/-- **`H^1(D, T/J(T)) = 0` after prime-field descent** (`tensor:cubic-cohomology`, used by
`cubic:detection` at `cubic:detection`). Let `cp` be a valid explicit central product
of classical groups in the stable range in characteristic `p`, and let `V₁, V₂, V₃` be
`F_p`-representations of its cover `∏ G_i` such that each `V_r` is, through an additive (hence
`F_p`-linear) isomorphism `e_r`, the natural module `K_{j_r}^{n_{j_r}}` of the factor `G_{j_r}`
(`b_r = false`) or its dual (`b_r = true`). Then the cubic module `T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃`
satisfies `H^1(∏ G_i, T/J(T)) = 0`, where `J(T)` is the pairing submodule over `F_p`
(`tensor:pairing-submodule`).

Reduced, as in `app:classical-cohomology-proof`, `tensor:cubic-cohomology`: a position whose factor occurs in no other
position splits off (`lonely₁`, `₂`, `₃`); otherwise the three positions lie on one factor
(`fp_cubic_h1_one`, by field descent from `GroupIso.Classical.tensor_cubic_one_factor`). -/
theorem fp_cubic_h1 {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} (hcp : cp.Valid p)
    (hst : ∀ F ∈ cp.factors, F.Stable) {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module (ZMod p) V₁]
    [AddCommGroup V₂] [Module (ZMod p) V₂] [AddCommGroup V₃] [Module (ZMod p) V₃]
    (ρ₁ : Representation (ZMod p) cp.Cover V₁) (ρ₂ : Representation (ZMod p) cp.Cover V₂)
    (ρ₃ : Representation (ZMod p) cp.Cover V₃) (j₁ j₂ j₃ : cp.ι) (b₁ b₂ b₃ : Bool)
    (e₁ : V₁ ≃+ (Fin (cp.factors[j₁]).n → (cp.factors[j₁]).K))
    (e₂ : V₂ ≃+ (Fin (cp.factors[j₂]).n → (cp.factors[j₂]).K))
    (e₃ : V₃ ≃+ (Fin (cp.factors[j₃]).n → (cp.factors[j₃]).K))
    (he₁ : ∀ x v, e₁ (ρ₁ x v) = Alg.natActD cp j₁ b₁ x *ᵥ e₁ v)
    (he₂ : ∀ x v, e₂ (ρ₂ x v) = Alg.natActD cp j₂ b₂ x *ᵥ e₂ v)
    (he₃ : ∀ x v, e₃ (ρ₃ x v) = Alg.natActD cp j₃ b₃ x *ᵥ e₃ v) :
    H1QuotZero (cubeRep ρ₁ ρ₂ ρ₃) ⊤ (pairingSub ρ₁ ρ₂ ρ₃).toAddSubgroup := by
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have hperf := cover_perfect hcp hst
  by_cases h1 : j₁ ≠ j₂ ∧ j₁ ≠ j₃
  · exact lonely₁ hperf h1.1 h1.2 (depOn_of he₁) (depOn_of he₂) (depOn_of he₃)
      (fp_h0Zero_single hcp hst he₁)
  by_cases h2 : j₂ ≠ j₁ ∧ j₂ ≠ j₃
  · exact lonely₂ hperf h2.1 h2.2 (depOn_of he₁) (depOn_of he₂) (depOn_of he₃)
      (fp_h0Zero_single hcp hst he₂)
  by_cases h3 : j₃ ≠ j₁ ∧ j₃ ≠ j₂
  · exact lonely₃ hperf h3.1 h3.2 (depOn_of he₁) (depOn_of he₂) (depOn_of he₃)
      (fp_h0Zero_single hcp hst he₃)
  have e₂₁ : j₂ = j₁ := by
    by_contra hne
    exact h2 ⟨hne, fun h23 => h1 ⟨Ne.symm hne, fun h13 => hne (h23.trans h13.symm)⟩⟩
  subst e₂₁
  have e₃₂ : j₃ = j₂ := by
    by_contra hne
    exact h3 ⟨hne, hne⟩
  subst e₃₂
  exact fp_cubic_h1_one hcp hst ρ₁ ρ₂ ρ₃ j₃ b₁ b₂ b₃ e₁ e₂ e₃ he₁ he₂ he₃

end GroupIso.W5Cubic
