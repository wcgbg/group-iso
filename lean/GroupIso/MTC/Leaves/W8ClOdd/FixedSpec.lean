import GroupIso.MTC.Leaves.W8ClOdd.FixedAlg
import Mathlib.Algebra.CharP.Algebra

/-!
# The odd semisimple step on a fixed factor: correctness

For `GroupIso.W8ClOdd.starq_fixed_odd` (`linear:represented-algebra-outputs`). `fixedOddAlg_spec`: on a factor `j`
with `τ(e_j) = e_j`, over an odd prime, with the budget `|K_j|^{a_j} ≤ |gens|`, `fixedOddAlg`
satisfies `OrbSpec x [j]`. With `D` from `dL_spec` (`τ_j(Y) = D⁻¹ Y^{σt} D`, `D^{σt} = ε D`):

* `τ_j(Y) Y = h_j` exactly when `Y^{σt} D Y = D h_j` (`lem:semisimple-quotient`, `linear:represented-algebra-outputs`), so an
  isometry from `D` to `D h_j` (`formL_spec`), embedded with identity components outside `j`,
  solves `τ(w) w = h̄` on the factor `j`, and there is no solution when there is no isometry;
* the unitary units with identity components outside `j` are the embeddings of the isometries of
  `D` (`embJ`), so the embedded generators generate them.

The helpers `decT_padI_self`, `decT_padI_ne`, `decT_padI_eq_embJ`, `eq_embJ_compU` and the
structure of the proof are copied from `GroupIso.W8MTC.fixedAlg_spec` (`MTC/Leaves/W8/
SQFixedSpec.lean`, key MTC, wave 8, not merged when this file was written).
-/

namespace GroupIso.W8ClOdd

open GroupIso.MTC.Leaves GroupIso.W7MTC GroupIso.FqLA GroupIso.MTC.Alg Matrix

section Spec

variable {x : StarQInst} {j : Fin x.Q.t}

theorem decT_padI_self {i : ℕ} (hi : (j : ℕ) = i) (M : FMat) :
    x.decT (padI x.sizes i M) j = decMat (x.Q.field x.p j).dec (x.Q.a j) (x.Q.a j) M := by
  subst hi
  rw [decT_apply, padI, getD_map_range x.sizes.length _ _ j.isLt, ite_eq_left rfl]

theorem decT_padI_ne {i : ℕ} (hi : (j : ℕ) = i) (M : FMat) {k : Fin x.Q.t} (hk : k ≠ j) :
    x.decT (padI x.sizes i M) k = 1 := by
  subst hi
  rw [decT_apply, padI, getD_map_range x.sizes.length _ _ k.isLt,
    ite_eq_right (fun h => hk (Fin.ext h))]
  exact decMat_idF _

theorem decT_padI_eq_embJ {i : ℕ} (hi : (j : ℕ) = i) (A : FMat)
    (g : (Matrix (Fin (x.Q.a j)) (Fin (x.Q.a j)) (x.Q.field x.p j).K)ˣ)
    (hA : decMat (x.Q.field x.p j).dec (x.Q.a j) (x.Q.a j) A = g) :
    x.decT (padI x.sizes i A) = (embJ j g : x.Target) := by
  funext k
  by_cases hk : k = j
  · subst hk
    rw [decT_padI_self hi, hA, embJ_apply_self]
  · rw [decT_padI_ne hi A hk, supp_embJ g k hk]

theorem eq_embJ_compU {u : x.Targetˣ} (hu : SuppIn u (· = j)) : u = embJ j (compU j u) := by
  refine Units.ext (funext fun k => ?_)
  by_cases hk : k = j
  · subst hk; rw [embJ_apply_self]; rfl
  · rw [hu k hk, supp_embJ _ k hk]

end Spec

/-- **The odd semisimple step on a fixed factor is correct** (`linear:represented-algebra-outputs`). -/
theorem fixedOddAlg_spec (x : StarQInst) (j : ℕ) (hx : SValid x) (hp2 : x.p ≠ 2)
    (hj : j < x.Q.t)
    (hN : x.p ^ (x.Q.a ⟨j, hj⟩ * (x.Q.field x.p ⟨j, hj⟩).deg) ≤ x.gens.length)
    (hfix : ∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j, hj⟩)) :
    OrbSpec x [j] (fixedOddAlg (x, j)) := by
  set J : Fin x.Q.t := ⟨j, hj⟩ with hJ
  have hF := field_valid_g hx J
  have : Fact (x.Q.field x.p J).p.Prime := ⟨hF.prime⟩
  have : Fact (Irreducible (x.Q.field x.p J).toPoly) := ⟨hF.irreducible⟩
  have : Fintype (x.Q.field x.p J).K := Fintype.ofEquiv _ (FqLA.coord hF).symm.toEquiv
  have h2 : (2 : (x.Q.field x.p J).K) ≠ 0 := by
    have : CharP (x.Q.field x.p J).K (x.Q.field x.p J).p :=
      charP_of_injective_algebraMap (algebraMap (ZMod (x.Q.field x.p J).p) _).injective _
    intro h
    have h' : ((2 : ℕ) : (x.Q.field x.p J).K) = 0 := by exact_mod_cast h
    rw [CharP.cast_eq_zero_iff _ (x.Q.field x.p J).p] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hF.prime Nat.prime_two).1 h')
  obtain ⟨τ0, hτ0, hhu, hhs⟩ := hx.2.2.2.2.2
  have hhJ : IsUnit (x.decT x.h J) := hhu.map (Pi.evalMonoidHom _ J)
  have hB' : decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J)
      (matMul (x.Q.field x.p J) (x.Q.a J) (dL x J) (x.h.getD J [])) =
      decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J) (dL x J) * x.decT x.h J := by
    rw [decMat_matMul hF]
    rfl
  intro τ hτ
  have hjτ := hfix τ hτ
  have hφ := tauJ_invol hτ hjτ
  obtain ⟨hsol, hu, ε, hε⟩ := dL_spec hx hτ hjτ
  set σ := sigma hφ (iZ hx J)
  have hσ : SigOK (x.Q.field x.p J) (sigL x J) σ :=
    ⟨sigma_sigma hφ (iZ hx J), sigL_spec hx hτ hjτ⟩
  have hspec := formL_spec (N := x.gens.length) hF h2 hσ length_sigL hN hu hε
    (G := matMul (x.Q.field x.p J) (x.Q.a J) (dL x J) (x.h.getD J []))
    (by rw [hB']; exact hu.mul hhJ)
  rw [hB'] at hspec
  have e0 : formL (x.Q.field x.p J) (x.Q.a J) x.gens.length (sigL x J) (dL x J)
      (matMul (x.Q.field x.p J) (x.Q.a J) (dL x J) (x.h.getD J [])) = formJ x j := rfl
  rw [e0] at hspec
  obtain ⟨h1, gs, hgs1, hgs2, hgs3⟩ := hspec
  set dJ : FMat → Matrix (Fin (x.Q.a J)) (Fin (x.Q.a J)) (x.Q.field x.p J).K :=
    decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J) with hdJ
  have hmem : ∀ k : Fin x.Q.t, (k : ℕ) ∈ [j] ↔ k = J := fun k => by
    rw [List.mem_singleton, hJ, Fin.ext_iff]
  have e1 : (fixedOddAlg (x, j)).1 = (formJ x j).1.map (padI x.sizes j) := rfl
  have e2 : (fixedOddAlg (x, j)).2 = (formJ x j).2.map (padI x.sizes j) := rfl
  refine ⟨?_, gs.map (embJ J), ?_, ?_, ?_⟩
  · rw [e1]
    cases hout : (formJ x j).1 with
    | none =>
      rw [hout] at h1
      rintro ⟨y, hy⟩
      have hyJ := hy J ((hmem J).2 rfl)
      rw [Pi.mul_apply, tau_apply_self hτ hjτ, phi_mul_iff hφ (iZ hx J) hsol hu] at hyJ
      exact h1 ⟨(y : x.Target) J, hyJ⟩
    | some P =>
      rw [hout] at h1
      have hPu : IsUnit (decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J) P) := by
        have h2 : IsUnit (conjT σ (decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J) P) *
            decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J) (dL x J) *
            decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J) P) := by
          rw [h1]; exact hu.mul hhJ
        exact isUnit_of_mul_isUnit_right h2
      refine ⟨Pi.isUnit_iff.2 fun k => ?_, fun k hk => ?_⟩
      · by_cases hk : k = J
        · rw [hk, decT_padI_self (j := J) (i := j) rfl]; exact hPu
        · rw [decT_padI_ne (j := J) (i := j) rfl P hk]; exact isUnit_one
      · rw [(hmem k).1 hk, Pi.mul_apply, tau_apply_self hτ hjτ,
          decT_padI_self (j := J) (i := j) rfl,
          phi_mul_iff hφ (iZ hx J) hsol hu]
        exact h1
  · rw [e2, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine forall₂_imp_mem hgs1 fun A _ g hAg => ?_
    exact decT_padI_eq_embJ (j := J) (i := j) rfl A g hAg
  · intro u hu'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hu'
    refine ⟨funext fun k => ?_, fun k hk => supp_embJ g k fun h => hk ((hmem k).2 h)⟩
    rw [Pi.mul_apply, Pi.one_apply]
    by_cases hk : k = J
    · subst hk
      rw [tau_apply_self hτ hjτ, embJ_apply_self, phi_mul_iff hφ (iZ hx J) hsol hu, mul_one]
      exact hgs2 g hg
    · rw [tau_embJ_apply_ne hτ hjτ (supp_embJ g) hk, supp_embJ g k hk, mul_one]
  · intro u hu1 hsupp
    have hsuppJ : SuppIn u (· = J) := fun k hk => hsupp k fun h => hk ((hmem k).1 h)
    have hg : conjT σ ((compU J u : Matrix (Fin (x.Q.a J)) (Fin (x.Q.a J)) (x.Q.field x.p J).K)) *
        dJ (dL x J) * (compU J u : Matrix _ _ _) = dJ (dL x J) := by
      have h := congrFun hu1 J
      rw [Pi.mul_apply, tau_apply_self hτ hjτ, Pi.one_apply,
        phi_mul_iff hφ (iZ hx J) hsol hu, mul_one] at h
      exact h
    have hcl := hgs3 _ hg
    rw [eq_embJ_compU hsuppJ]
    have : embJ J (compU J u) ∈ (Subgroup.closure {v | v ∈ gs}).map (embJ J) :=
      Subgroup.mem_map_of_mem _ hcl
    rw [MonoidHom.map_closure] at this
    convert this using 2
    ext v
    simp [List.mem_map]

end GroupIso.W8ClOdd
