import GroupIso.MTC.Leaves.W8.SQFixedAlg

/-!
# The semisimple step on a fixed factor: correctness

For `GroupIso.W7MTC.starq_fixed` (`lem:semisimple-quotient`). `fixedAlg_spec`: if `fB` satisfies the
specification of `form_isom`, then `fixedAlg fB` satisfies `OrbSpec x [j]` on a factor `j` with
`τ(e_j) = e_j`. With `D` from `dL_spec` (`τ_j(Y) = D⁻¹ Y^{σt} D`, `D^{σt} = D`):

* `τ_j(Y) Y = h_j` exactly when `Y^{σt} D Y = D h_j` (`lem:semisimple-quotient`), so an isometry from
  `D` to `D h_j`, embedded with identity components outside `j`, solves `τ(w) w = h̄` on the
  factor `j`, and there is no solution when there is no isometry;
* the unitary units with identity components outside `j` are the embeddings of the isometries of
  `D` (`embJ`), so the embedded generators generate them.

All proved.
-/

namespace GroupIso.W8MTC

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

/-- **The semisimple step on a fixed factor is correct** (`lem:semisimple-quotient`), for an algorithm
`fB` satisfying the specification of `form_isom`. -/
theorem fixedAlg_spec {fB : HermInst → HermOut} (hfB : ∀ y : HermInst, y.Valid → y.Spec (fB y))
    (x : StarQInst) (j : ℕ) (hx : x.Valid) (hj : j < x.Q.t)
    (hfix : ∀ τ, x.InvOK τ → τ (eP x (· = ⟨j, hj⟩)) = eP x (· = ⟨j, hj⟩)) :
    OrbSpec x [j] (fixedAlg fB (x, j)) := by
  set J : Fin x.Q.t := ⟨j, hj⟩ with hJ
  have hF := field_valid hx J
  have : Fact (x.Q.field x.p J).p.Prime := ⟨hF.prime⟩
  have : Fact (Irreducible (x.Q.field x.p J).toPoly) := ⟨hF.irreducible⟩
  have hB : (hermL x j).dM (hermL x j).B = decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J)
      (dL x J) := rfl
  have hB' : (hermL x j).dM (hermL x j).B' =
      decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J) (dL x J) * x.decT x.h J := by
    change decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J)
      (matMul (x.Q.field x.p J) (x.Q.a J) (dL x J) (x.h.getD J [])) = _
    rw [decMat_matMul hF]
    rfl
  obtain ⟨τ0, hτ0, hhu, hhs⟩ := hx.2.2.2.2.2
  have hhJ : IsUnit (x.decT x.h J) := hhu.map (Pi.evalMonoidHom _ J)
  -- the form instance is valid
  have hval : (hermL x j).Valid := by
    have hj0 := hfix τ0 hτ0
    obtain ⟨hsol, hu, hsym⟩ := dL_spec hx hτ0 hj0
    have hhτ : tauJ τ0 J (x.decT x.h J) = x.decT x.h J := by
      rw [← tau_apply_self hτ0 hj0, hhs]
    have hσ0 : (hermL x j).SigOK (sigma (K := (x.Q.field x.p J).K) (tauJ_invol hτ0 hj0) (iZ hx J)) :=
      ⟨sigma_sigma (tauJ_invol hτ0 hj0) (iZ hx J), sigL_spec hx hτ0 hj0⟩
    refine ⟨hx.1, hF, _, hσ0, hu, ?_, hsym, ?_⟩
    · rw [hB']; exact hu.mul hhJ
    · rw [hB']; exact conjT_mul_symm (tauJ_invol hτ0 hj0) (iZ hx J) hsol hsym hhτ
  have hspec := hfB _ hval
  intro τ hτ
  have hjτ := hfix τ hτ
  have hφ := tauJ_invol hτ hjτ
  obtain ⟨hsol, hu, -⟩ := dL_spec hx hτ hjτ
  set σ := sigma hφ (iZ hx J)
  set dJ : FMat → Matrix (Fin (x.Q.a J)) (Fin (x.Q.a J)) (x.Q.field x.p J).K :=
    decMat (x.Q.field x.p J).dec (x.Q.a J) (x.Q.a J) with hdJ
  obtain ⟨h1, gs, hgs1, hgs2, hgs3⟩ : (match (fB (hermL x j)).1 with
      | none => ¬∃ P : Matrix (Fin (x.Q.a J)) (Fin (x.Q.a J)) (x.Q.field x.p J).K,
          conjT σ P * dJ (dL x J) * P = dJ (dL x J) * x.decT x.h J
      | some P => conjT σ (dJ P) * dJ (dL x J) * dJ P = dJ (dL x J) * x.decT x.h J) ∧
    ∃ gs : List (Matrix (Fin (x.Q.a J)) (Fin (x.Q.a J)) (x.Q.field x.p J).K)ˣ,
      List.Forall₂ (fun (A : FMat)
        (g : (Matrix (Fin (x.Q.a J)) (Fin (x.Q.a J)) (x.Q.field x.p J).K)ˣ) => dJ A = g)
        (fB (hermL x j)).2 gs ∧
      (∀ g ∈ gs, conjT σ (g : Matrix _ _ _) * dJ (dL x J) * (g : Matrix _ _ _) = dJ (dL x J)) ∧
      ∀ g : (Matrix (Fin (x.Q.a J)) (Fin (x.Q.a J)) (x.Q.field x.p J).K)ˣ,
        conjT σ (g : Matrix _ _ _) * dJ (dL x J) * (g : Matrix _ _ _) = dJ (dL x J) →
          g ∈ Subgroup.closure {v | v ∈ gs} := by
    have := hspec σ ⟨sigma_sigma hφ (iZ hx J), sigL_spec hx hτ hjτ⟩
    rw [hB, hB'] at this
    exact this
  have hmem : ∀ k : Fin x.Q.t, (k : ℕ) ∈ [j] ↔ k = J := fun k => by
    rw [List.mem_singleton, hJ, Fin.ext_iff]
  have e1 : (fixedAlg fB (x, j)).1 = (fB (hermL x j)).1.map (padI x.sizes j) := rfl
  have e2 : (fixedAlg fB (x, j)).2 = (fB (hermL x j)).2.map (padI x.sizes j) := rfl
  refine ⟨?_, gs.map (embJ J), ?_, ?_, ?_⟩
  · rw [e1]
    cases hout : (fB (hermL x j)).1 with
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
      · rw [(hmem k).1 hk, Pi.mul_apply, tau_apply_self hτ hjτ, decT_padI_self (j := J) (i := j) rfl,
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

end GroupIso.W8MTC
