import GroupIso.GroupIsoSec.Layer.Desc
import GroupIso.GroupIsoSec.Layer.Shrink
import GroupIso.GroupIsoSec.Layer.AutPairs
import GroupIso.GroupIsoSec.Layer.Shears
import GroupIso.GroupIsoSec.Layer.LiftSpec
import GroupIso.GroupIsoSec.Layer.LiftPolyTime
import GroupIso.GroupIsoSec.ModuleTransport
import GroupIso.GroupIsoSec.CohomTransport

/-!
# The lifting step of `group:main` (proof of `group:main`): lift the coset `Iso(G / E(G), H / E(H))` to
`Iso(G, H)`.

The lifting itself is `lift0_exists`. Its output is then shrunk to a witness and at most `n²`
generators (`shrinkCos`, `group:main`), so that the cosets passed between layers have
polynomial size whatever the lifting produced (`lift_exists`).

## Main results

* `pairOfAut` (`Layer/Pairs.lean`): an automorphism restricted to `E(G)` and induced on `G / E(G)`.
* `liftIso_exists`, `liftImage_exists`: one isomorphism, and lifts of generators of the pair
  group, from the concrete algorithms `liftIsoAlg`, `liftImageAlg` (`Layer/LiftDefs.lean`, polynomial
  time in `Layer/LiftPolyTime.lean`) and the stages of their correctness (`Layer/LiftSpec.lean`).
  They consume `GroupIsoSec.group_module_transport` and `GroupIsoSec.group_h2_transport`.
* `liftKer_exists`: generators of the kernel (the shears), from `shearGens` and its correctness
  `shearGens_spec` (`Layer/Shears.lean`).
* `lift0_exists`: the lifting step, from the three sub-steps.
* `lift_exists`: the lifting step with polynomially bounded output, as required by
  `LayerOps.Spec`.
-/

namespace GroupIso.Layer

open CayleyTable Turing.MultiTapeTM

/-! ### The three sub-steps -/

/-- **An isomorphism of the lifted groups** (`group:main`): for group tables `T`, `S` with
nontrivial radicals and the complete coset `Iso(G / E(G), H / E(H))`, decide whether `G ≅ H`
and, if so, list one isomorphism.

The proof in main.tex: identify `E(G)`, `E(H)` with `A = F_p^a` (rejecting unequal orders) and
the quotients with `Q` through the coset witness; compute `(θ_G, f_G)`, `(θ_H, f_H)` of equation
`group:product` from sections with `s(1) = 1`; `group:module-transport` with `Γ = Aut(Q)` gives
the coset `k₀ K` of compatible pairs; `group:h2-transport` (`K` acting on `A ⊔ Q`, `N` spanned by
the 2-cocycles, `P = 0`, `c = 0`, `x = f_G`, `y = T_{k₀}⁻¹ f_H`) gives a liftable pair; equation
`group:lift-equation` is solved over `F_p` for it (`GroupIsoSec.gq17_iso_iff`,
`GroupIsoSec.lift_solvable_iff`); the solution is listed on the elements of `G` through
`extEquivOf`.

Proved from the concrete algorithm `liftIsoAlg` (`Layer/LiftDefs.lean`): its polynomial time is
proved (`liftIsoAlg_polyTime`), its correctness is split into the stages of `Layer/LiftSpec.lean`
(`modInst_valid`, `modInst_none`, `cohInst_valid`, `cohInst_none`, `cohInst_some`,
`dimsOK_of_iso`). It consumes `GroupIsoSec.group_module_transport`,
`GroupIsoSec.group_h2_transport` and `Algo/FpLinAlg`. -/
theorem liftIso_exists : ∃ alg : (CayleyTable × CayleyTable) × IsoCosetOut → Option (List ℕ),
    ComputableInPolyTime alg (encPair encTablePair encIsoCosetOut) (encOption (encList encUnary)) ∧
      ∀ (T S : CayleyTable) (hT : IsGroupTable T) (hS : IsGroupTable S)
        (hT' : IsGroupTable (desc T)) (hS' : IsGroupTable (desc S)),
        hasRad T = true → hasRad S = true → ∀ cos, IsoCosetSpec hT' hS' cos →
        (alg ((T, S), cos) = none → IsEmpty (TableIso hT hS)) ∧
        ∀ w, alg ((T, S), cos) = some w →
          ∃ ψ : TableIso hT hS, Represents (n := T.length) (m := S.length) w ψ := by
  obtain ⟨modA, hmodP, hmodS⟩ := GroupIsoSec.group_module_transport
  obtain ⟨h2A, hh2P, hh2S⟩ := GroupIsoSec.group_h2_transport
  refine ⟨liftIsoAlg modA h2A, liftIsoAlg_polyTime hmodP hh2P, ?_⟩
  intro T S hT hS hT' hS' hrT hrS cos hcos
  cases cos with
  | none =>
    refine ⟨fun _ => ⟨fun ψ => ?_⟩, fun w hw => ?_⟩
    · exact hcos.false (Classical.choice (desc_iso hT hS hT' hS' hrT hrS ⟨ψ⟩))
    · simp [liftIsoAlg] at hw
  | some c =>
    obtain ⟨ψL, gens⟩ := c
    by_cases hd : dimsOK T S = true
    · have hm := hmodS _ (modInst_valid hT hS hT' hS' hrT hrS hd hcos)
      simp only [liftIsoAlg, Option.elim_some, hd, ite_true, liftIsoCore]
      cases hmo : modA (modInst T S ψL gens) with
      | none =>
        rw [hmo] at hm
        exact ⟨fun _ => modInst_none hT hS hT' hS' hrT hrS hd hcos hm, fun w hw => by simp at hw⟩
      | some m =>
        obtain ⟨k₀, Kgens⟩ := m
        rw [hmo] at hm
        have h2 := hh2S _ (cohInst_valid hT hS hT' hS' hrT hrS hd hcos hm) rfl
        simp only [Option.elim_some]
        cases hto : h2A (cohInst T S ψL k₀ Kgens) with
        | none =>
          rw [hto] at h2
          exact ⟨fun _ => cohInst_none hT hS hT' hS' hrT hrS hd hcos hm h2,
            fun w hw => by simp at hw⟩
        | some t =>
          obtain ⟨w, gs⟩ := t
          rw [hto] at h2
          refine ⟨fun h => by simp at h, fun w' hw' => ?_⟩
          simp only [Option.elim_some, Option.some.injEq] at hw'
          subst hw'
          exact cohInst_some hT hS hT' hS' hrT hrS hd hcos hm h2
    · refine ⟨fun _ => ⟨fun ψ => hd (dimsOK_of_iso hT hS hrT ⟨ψ⟩)⟩, fun w hw => ?_⟩
      simp [liftIsoAlg, hd] at hw

/-- **Lifts of the pair group** (`group:main`): for a group table `T` with nontrivial radical
and generators of `Aut(G / E(G))` (as automorphisms of the quotient table), list automorphisms of
`G` whose pairs generate the image of `pairOfAut`, the group of pairs `(α, β)` induced by
automorphisms.

The proof in main.tex: with `Γ = Aut(Q)`, `group:module-transport` on `(θ_G, θ_G)` gives the
group `K` of compatible pairs, and `group:h2-transport` on `[f_G]` gives its stabilizer, which is
the image of `pairOfAut` (`GroupIsoSec.gq17_iso_iff`, `GroupIsoSec.lift_solvable_iff`); equation
`group:lift-equation` with `G` on both sides is solved for each stabilizer generator.

Proved from the concrete algorithm `liftImageAlg` (`Layer/LiftDefs.lean`): its polynomial time is
proved (`liftImageAlg_polyTime`), its correctness reduces to the stages of `Layer/LiftSpec.lean`
with `G` on both sides (`modInst_valid`, `modInst_none`, `cohInst_valid`, `cohInst_none`,
`cohInst_self_lifts`). It consumes `GroupIsoSec.group_module_transport`,
`GroupIsoSec.group_h2_transport` and `Algo/FpLinAlg`. -/
theorem liftImage_exists : ∃ alg : CayleyTable × List (List ℕ) → List (List ℕ),
    ComputableInPolyTime alg (encPair encTable encPermLs) encPermLs ∧
      ∀ (T : CayleyTable) (hT : IsGroupTable T) (hT' : IsGroupTable (desc T)),
        hasRad T = true → ∀ (gens : List (List ℕ)) (auts : List (TableAut hT')),
        (letI := hT'.group; List.Forall₂ (fun (l : List ℕ) (σ : TableAut hT') =>
          Represents (n := (desc T).length) (m := (desc T).length) l σ) gens auts) →
        (letI := hT'.group; Subgroup.closure {σ | σ ∈ auts} = ⊤) →
        letI := hT.group
        ∃ lifts : List (TableAut hT),
          List.Forall₂ (fun (l : List ℕ) (σ : TableAut hT) =>
            Represents (n := T.length) (m := T.length) l σ) (alg (T, gens)) lifts ∧
          (pairOfAut (G := TableGroup T)).range ≤
            Subgroup.closure (pairOfAut (G := TableGroup T) '' {σ | σ ∈ lifts}) := by
  obtain ⟨modA, hmodP, hmodS⟩ := GroupIsoSec.group_module_transport
  obtain ⟨h2A, hh2P, hh2S⟩ := GroupIsoSec.group_h2_transport
  refine ⟨liftImageAlg modA h2A, liftImageAlg_polyTime hmodP hh2P, ?_⟩
  intro T hT hT' hr gens auts hauts hgen
  have hcos := isoCosetSpec_self hT' auts hauts hgen
  have hd : dimsOK T T = true := by simp [dimsOK]
  have hm := hmodS _ (modInst_valid hT hT hT' hT' hr hr hd hcos)
  have hid : Nonempty (TableIso hT hT) := by
    let _ := hT.group
    exact ⟨MulEquiv.refl _⟩
  simp only [liftImageAlg]
  cases hmo : modA (modInst T T (List.range (desc T).length) gens) with
  | none =>
    rw [hmo] at hm
    exact ((modInst_none hT hT hT' hT' hr hr hd hcos hm).false (Classical.choice hid)).elim
  | some m =>
    obtain ⟨k₀, Kgens⟩ := m
    rw [hmo] at hm
    have h2 := hh2S _ (cohInst_valid hT hT hT' hT' hr hr hd hcos hm) rfl
    simp only [Option.elim_some]
    cases hto : h2A (cohInst T T (List.range (desc T).length) k₀ Kgens) with
    | none =>
      rw [hto] at h2
      exact ((cohInst_none hT hT hT' hT' hr hr hd hcos hm h2).false (Classical.choice hid)).elim
    | some t =>
      obtain ⟨w, gs⟩ := t
      rw [hto] at h2
      exact cohInst_self_lifts hT hT' hr hcos hm h2

/-- **The kernel: shears** (`group:main`): for a group table `T` with nontrivial radical,
list automorphisms of `G` generating the kernel of `pairOfAut`, the automorphisms inducing the
identity on `A = E(G)` and on `G / A`.

The proof in main.tex: these are the shears `(u, q) ↦ (u + z(q), q)`, `z ∈ Z¹(Q, A)`
(`GroupIsoSec.shear_aut_iff`, `mem_ker_pairHom`); a basis of `Z¹(Q, A)`, the kernel of a linear
map over `F_p` (`FpLA.kernel`), supplies generators (`shear_mem_closure`). In `G` the shear of a
crossed homomorphism `ζ : G / A → A` is `x ↦ ζ(xA) x`, so no section is needed.

Proved from the concrete algorithm `shearGens` (`Layer/Shears.lean`): its polynomial time is
proved, its correctness is `shearGens_spec`. -/
theorem liftKer_exists : ∃ alg : CayleyTable → List (List ℕ),
    ComputableInPolyTime alg encTable encPermLs ∧
      ∀ (T : CayleyTable) (hT : IsGroupTable T), hasRad T = true →
        letI := hT.group
        ∃ ks : List (TableAut hT),
          List.Forall₂ (fun (l : List ℕ) (σ : TableAut hT) =>
            Represents (n := T.length) (m := T.length) l σ) (alg T) ks ∧
          (pairOfAut (G := TableGroup T)).ker ≤ Subgroup.closure {σ | σ ∈ ks} := by
  exact ⟨shearGens, shearGens_polyTime, shearGens_spec⟩

/-! ### The lifting step -/

/-- The lifting step from its three sub-steps: an isomorphism, lifts of the pair group, and the
shears. -/
def lift0Of (iso : (CayleyTable × CayleyTable) × IsoCosetOut → Option (List ℕ))
    (img : CayleyTable × List (List ℕ) → List (List ℕ)) (ker : CayleyTable → List (List ℕ))
    (x : (CayleyTable × CayleyTable) × IsoCosetOut) : IsoCosetOut :=
  (iso x).elim none fun w => some (w, img (x.1.1, x.2.elim [] Prod.snd) ++ ker x.1.1)

theorem forall₂_append {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact List.Forall₂.cons h ih

/-- **The lifting step** (`group:main`), before shrinking. For group tables `T`, `S` with
nontrivial radicals and the complete coset `Iso(G / E(G), H / E(H))` of their quotient tables,
the complete coset `Iso(G, H)` is computable in polynomial time: one isomorphism
(`liftIso_exists`), and generators of `Aut(G)`, namely lifts of generators of the pair group
(`liftImage_exists`) together with the shears (`liftKer_exists`), which generate by
`closure_eq_top_of_range_ker`. -/
theorem lift0_exists : ∃ lift0 : (CayleyTable × CayleyTable) × IsoCosetOut → IsoCosetOut,
    ComputableInPolyTime lift0 (encPair encTablePair encIsoCosetOut) encIsoCosetOut ∧
      ∀ (T S : CayleyTable) (hT : IsGroupTable T) (hS : IsGroupTable S)
        (hT' : IsGroupTable (desc T)) (hS' : IsGroupTable (desc S)),
        hasRad T = true → hasRad S = true →
        ∀ cos, IsoCosetSpec hT' hS' cos → IsoCosetSpec hT hS (lift0 ((T, S), cos)) := by
  obtain ⟨iso, hiso, hisoSpec⟩ := liftIso_exists
  obtain ⟨img, himg, himgSpec⟩ := liftImage_exists
  obtain ⟨ker, hker, hkerSpec⟩ := liftKer_exists
  refine ⟨lift0Of iso img ker, ?_, ?_⟩
  · have h1 : ComputableInPolyTime
        (fun q : ((CayleyTable × CayleyTable) × IsoCosetOut) × List ℕ =>
          img (q.1.1.1, q.1.2.elim [] Prod.snd))
        (encPair (encPair encTablePair encIsoCosetOut) (encList encUnary)) encPermLs :=
      himg.comp (g := fun q : ((CayleyTable × CayleyTable) × IsoCosetOut) × List ℕ =>
        (q.1.1.1, q.1.2.elim [] Prod.snd)) (by polytime)
    have h2 : ComputableInPolyTime
        (fun q : ((CayleyTable × CayleyTable) × IsoCosetOut) × List ℕ => ker q.1.1.1)
        (encPair (encPair encTablePair encIsoCosetOut) (encList encUnary)) encPermLs :=
      hker.comp (g := fun q : ((CayleyTable × CayleyTable) × IsoCosetOut) × List ℕ => q.1.1.1)
        (by polytime)
    have hbody : ComputableInPolyTime
        (fun q : ((CayleyTable × CayleyTable) × IsoCosetOut) × List ℕ =>
          some (q.2, img (q.1.1.1, q.1.2.elim [] Prod.snd) ++ ker q.1.1.1))
        (encPair (encPair encTablePair encIsoCosetOut) (encList encUnary)) encIsoCosetOut := by
      polytime
    exact ComputableInPolyTime.optionElimWithInput (value := iso) (fallback := fun _ => none)
      hiso (by polytime) hbody
  · intro T S hT hS hT' hS' hrT hrS cos hcos
    obtain ⟨hnone, hsome⟩ := hisoSpec T S hT hS hT' hS' hrT hrS cos hcos
    simp only [lift0Of]
    cases hw : iso ((T, S), cos) with
    | none => exact hnone hw
    | some w =>
      simp only [Option.elim_some]
      obtain ⟨ψ, hψ⟩ := hsome w hw
      refine ⟨⟨ψ, hψ⟩, ?_⟩
      -- the coset of the quotients is nonempty, since `G ≅ H`
      cases cos with
      | none =>
        exact (hcos.false (Classical.choice
          (desc_iso hT hS hT' hS' hrT hrS ⟨ψ⟩))).elim
      | some p =>
        obtain ⟨-, auts, hauts, hclos⟩ := hcos
        let _ := hT.group
        obtain ⟨lifts, hlifts, hrange⟩ := himgSpec T hT hT' hrT p.2 auts hauts hclos
        obtain ⟨ks, hks, hkernel⟩ := hkerSpec T hT hrT
        refine ⟨lifts ++ ks, forall₂_append hlifts hks, ?_⟩
        refine closure_eq_top_of_range_ker pairOfAut _ ?_ ?_
        · refine hrange.trans ?_
          rw [← MonoidHom.map_closure]
          exact Subgroup.map_mono (Subgroup.closure_mono fun σ hσ =>
            List.mem_append_left _ hσ)
        · exact hkernel.trans (Subgroup.closure_mono fun σ hσ => List.mem_append_right _ hσ)

/-- The lifting step followed by shrinking. -/
def lift (succ : PermGrp → List ℕ) (lift0 : (CayleyTable × CayleyTable) × IsoCosetOut →
    IsoCosetOut) (x : (CayleyTable × CayleyTable) × IsoCosetOut) : IsoCosetOut :=
  shrinkCos succ x.1.1.length (lift0 x)

/-- **The lifting step with succinct output**: polynomial time, output length polynomial in the
tables alone, and correct on the layers of `group:main`. -/
theorem lift_exists : ∃ lift : (CayleyTable × CayleyTable) × IsoCosetOut → IsoCosetOut,
    ComputableInPolyTime lift (encPair encTablePair encIsoCosetOut) encIsoCosetOut ∧
      (∃ c d, ∀ x, (encIsoCosetOut (lift x)).length ≤
        c * ((encTablePair x.1).length + 1) ^ d) ∧
      ∀ (T S : CayleyTable) (hT : IsGroupTable T) (hS : IsGroupTable S)
        (hT' : IsGroupTable (desc T)) (hS' : IsGroupTable (desc S)),
        hasRad T = true → hasRad S = true →
        ∀ cos, IsoCosetSpec hT' hS' cos → IsoCosetSpec hT hS (lift ((T, S), cos)) := by
  obtain ⟨lift0, hpoly, hspec⟩ := lift0_exists
  obtain ⟨succ, hsucc, hsuccSpec⟩ := Cited.sims71_succinctGens
  refine ⟨lift succ lift0, ?_, ⟨15, 4, fun x => ?_⟩, ?_⟩
  · have hs := shrinkCos_polyTime hsucc
    have hlen : ComputableInPolyTime
        (fun x : (CayleyTable × CayleyTable) × IsoCosetOut => x.1.1.length)
        (encPair encTablePair encIsoCosetOut) encUnary := by polytime
    exact hs.comp (g := fun x => (x.1.1.length, lift0 x)) (hlen.prod hpoly)
  · refine (shrinkCos_size succ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 4))
    have h1 := length_le_encTable x.1.1
    have h2 : (encTable x.1.1).length ≤ (encTablePair x.1).length :=
      length_le_encPair_left encTable encTable x.1
    omega
  · intro T S hT hS hT' hS' hrT hrS cos hcos
    exact shrinkCos_spec hsuccSpec hT hS (hspec T S hT hS hT' hS' hrT hrS cos hcos)

end GroupIso.Layer
