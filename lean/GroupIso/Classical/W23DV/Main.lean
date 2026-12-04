import GroupIso.Classical.W23DV.Group
import GroupIso.Classical.W23DV.Final
import GroupIso.Classical.PrCubB.SpPair

/-!
# The dimension count for the symplectic cubic module (wave 23, key DV)

`tensor:sp-cubic-cohomology`, the step at `tensor:sp-cubic-cohomology`: by
[DV10, Cor 3.33] (`Cited.djamentVespa10_sp_h1_ext`, through `finrank_h1_cube` and
`finrank_h1_twist`) and the functor computation (display (tensor:sp-functor), `tensor:sp-cubic-cohomology`, proved as `tensor_sp_functor_le` in `GroupIso/Classical/W23DV/Final.lean`),
`dim H^1(G, V^{[a]} ⊗ V^{[b]} ⊗ V^{[c]}) ≤ Σ_{eligible j} dim H^1(G, V^{[a_j]})`
(`sp_cubic_h1_finrank_le`). With the injectivity in degree one this gives the surjectivity of
`H^1(G, J(T)) → H^1(G, T)` (`sp_pairing_h1_surj_le`); only the inequality is needed
(`P6bPrCubB.sp_h1_surj_aux` already used only this direction).
-/

namespace GroupIso.W23DV

open GroupIso.Classical GroupIso.Cited GroupIso.Classical.P6bPrCubB
open scoped TensorProduct

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- First cohomology of a finite group with finite-dimensional coefficients is
finite-dimensional. -/
theorem finiteDimensional_h1 {G V : Type} [Group G] [Finite G] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ρ : Representation K G V) :
    FiniteDimensional K (groupCohomology (Rep.of ρ) 1) := by
  have hs : Function.Surjective (groupCohomology.H1π (Rep.of ρ)) :=
    (ModuleCat.epi_iff_surjective _).1 inferInstance
  exact Module.Finite.of_surjective (groupCohomology.H1π (Rep.of ρ)).hom hs

/-- `Ext¹_𝓕(K[Λ²], I_a)` is finite-dimensional (it is `H^1(Sp_{2m}(K), V^{[a]})` by
[DV10, Cor 3.33]). -/
theorem finiteDimensional_ext_twist {m : ℕ} (hm : 9 ≤ m)
    (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (hJ : (ClForm.symplectic J).Valid) (a : ℕ) :
    FiniteDimensional K (Ext1 (altA K) (twT K ![a])) := by
  obtain ⟨e⟩ := djamentVespa10_sp_h1_ext (r := 1) (by omega) J hJ ![a]
  have : FiniteDimensional K ((twT K ![a]).obj (FinV.ofFin (2 * m))) :=
    inferInstanceAs (FiniteDimensional K ((Fin 1 → Fin (2 * m)) → K))
  have := finiteDimensional_h1 (K := K) (evalRep (twT K ![a]) (spG J))
  exact e.finiteDimensional

open _root_.Classical in
/-- **Dimension count of `tensor:sp-cubic-cohomology`**:
`dim H^1(G, V^{[a]} ⊗ V^{[b]} ⊗ V^{[c]}) ≤ Σ_j dim H^1(G, V^{[a_j]})` over the positions `j` whose
other two twists agree on `K`, for `G = Sp(J) ≤ GL(2m, K)`, `m ≥ 18`. From [DV10, Cor 3.33] and the
functor computation of `tensor:sp-cubic-cohomology` (`tensor_sp_functor_le`). -/
theorem sp_cubic_h1_finrank_le {m : ℕ} (hm : 18 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid) (a b c : ℕ) :
    Module.finrank K (groupCohomology (Rep.of
        ((spTwistRep J a).tprod ((spTwistRep J b).tprod (spTwistRep J c)))) 1) ≤
      (if ∀ x : K, x ^ 2 ^ b = x ^ 2 ^ c then
        Module.finrank K (groupCohomology (Rep.of (spTwistRep J a)) 1) else 0) +
      (if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ c then
        Module.finrank K (groupCohomology (Rep.of (spTwistRep J b)) 1) else 0) +
      (if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ b then
        Module.finrank K (groupCohomology (Rep.of (spTwistRep J c)) 1) else 0) := by
  rw [finrank_h1_cube (by omega) J hJ, finrank_h1_twist (by omega) J hJ a,
    finrank_h1_twist (by omega) J hJ b, finrank_h1_twist (by omega) J hJ c]
  have := finiteDimensional_ext_twist (by omega) J hJ a
  have := finiteDimensional_ext_twist (by omega) J hJ b
  have := finiteDimensional_ext_twist (by omega) J hJ c
  convert tensor_sp_functor_le (K := K) a b c

/-- `P6bPrCubB.sp_h1_surj_aux` with the dimension hypothesis as an inequality (its proof only uses
this direction). -/
theorem sp_h1_surj_le_aux {N : ℕ} (J : Matrix (Fin N) (Fin N) K)
    (hV : (ClForm.symplectic J).Valid) (hN : 10 ≤ N) (a b c : ℕ)
    [Decidable (∀ x : K, x ^ 2 ^ b = x ^ 2 ^ c)] [Decidable (∀ x : K, x ^ 2 ^ a = x ^ 2 ^ c)]
    [Decidable (∀ x : K, x ^ 2 ^ a = x ^ 2 ^ b)]
    (hinj : H1MapInj (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c))
      (pairingSub (spTwistRep J a) (spTwistRep J b) (spTwistRep J c)).toAddSubgroup ⊤)
    (hdim : Module.finrank K (groupCohomology (Rep.of
        ((spTwistRep J a).tprod ((spTwistRep J b).tprod (spTwistRep J c)))) 1) ≤
      (if ∀ x : K, x ^ 2 ^ b = x ^ 2 ^ c then
        Module.finrank K (groupCohomology (Rep.of (spTwistRep J a)) 1) else 0) +
      (if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ c then
        Module.finrank K (groupCohomology (Rep.of (spTwistRep J b)) 1) else 0) +
      (if ∀ x : K, x ^ 2 ^ a = x ^ 2 ^ b then
        Module.finrank K (groupCohomology (Rep.of (spTwistRep J c)) 1) else 0)) :
    H1MapSurj (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c))
      (pairingSub (spTwistRep J a) (spTwistRep J b) (spTwistRep J c)).toAddSubgroup ⊤ := by
  classical
  obtain ⟨η, hη⟩ := sp_setup J hV hN a b c
  obtain ⟨-, -, -, h0', h1', h2'⟩ := id hη
  rw [pairingSub_eq_range hη] at hinj ⊢
  set ι := {j : Fin 3 // η j ≠ 0}
  have hF : ∀ (i : ι) g v, insF η i.1 (spTwistRep J (rr a b c i.1) g v) =
      cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c) g (insF η i.1 v) :=
    fun i g v => insF_equivariant hη i.1 g v
  have hinjF := fsum_insF_injective hV hN hη
  have helig : ∀ {B : Submodule K ((Fin N → K) ⊗[K] (Fin N → K))}
      {ζ : (Fin N → K) ⊗[K] (Fin N → K)}, B ≤ K ∙ ζ → (∃ ω ∈ B, ω ≠ 0) → ζ ≠ 0 := by
    rintro B ζ hB ⟨ω, hω, hω0⟩ rfl
    have := hB hω
    rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at this
    exact hω0 this
  set f : Fin 3 → ℕ := fun j => Module.finrank K (groupCohomology
    (Rep.of (spTwistRep J (rr a b c j))) 1)
  have hle : Module.finrank K (groupCohomology (Rep.of
      (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c))) 1) ≤
      ∑ i : ι, f i.1 := by
    rw [sum_elig (fun j => η j ≠ 0) (fun j => if η j ≠ 0 then f j else 0)
      (fun j hj => ite_eq_right hj)
      |>.symm.trans (Finset.sum_congr rfl fun i _ => ite_eq_left i.2) |>.symm, Fin.sum_univ_three]
    refine le_trans hdim (add_le_add (add_le_add ?_ ?_) ?_)
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (helig h0' (sp_inv_exists J hV (by omega) b c h1)) h2
      · exact Nat.zero_le _
      · exact le_rfl
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (helig h1' (sp_inv_exists J hV (by omega) a c h1)) h2
      · exact Nat.zero_le _
      · exact le_rfl
    · split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (helig h2' (sp_inv_exists J hV (by omega) a b h1)) h2
      · exact Nat.zero_le _
      · exact le_rfl
  exact glue_h1MapSurj (fun i : ι => spTwistRep J (rr a b c i.1)) _ (fun i : ι => insF η i.1)
    hF hinjF hinj hle

open _root_.Classical in
/-- **Surjectivity in degree one** for `tensor:sp-cubic-cohomology`, from the injectivity in degree one and the dimension count
`sp_cubic_h1_finrank_le`. -/
theorem sp_pairing_h1_surj_le {m : ℕ} (hm : 18 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hJ : (ClForm.symplectic J).Valid) (a b c : ℕ)
    (hinj : H1MapInj (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c))
      (pairingSub (spTwistRep J a) (spTwistRep J b) (spTwistRep J c)).toAddSubgroup ⊤) :
    H1MapSurj (cubeRep (spTwistRep J a) (spTwistRep J b) (spTwistRep J c))
      (pairingSub (spTwistRep J a) (spTwistRep J b) (spTwistRep J c)).toAddSubgroup ⊤ :=
  sp_h1_surj_le_aux J hJ (by omega) a b c hinj (sp_cubic_h1_finrank_le hm J hJ a b c)

end GroupIso.W23DV
