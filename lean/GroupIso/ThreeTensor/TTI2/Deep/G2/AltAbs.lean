import GroupIso.ThreeTensor.TTI2.Deep.G2.AltDefs
import GroupIso.Deg2.Cl2.MergeRep
import GroupIso.ThreeTensor.TTI2.Deep.G2.Rep

/-!
# Step G2 for an alternating component: the subquotient presentation, abstractly

`tensor:degree-two-exit`: "The substitutions give an invariant subspace
`Ũ ≤ Z'` and an equivariant surjection `q : Ũ ↠ Z`. Then `N ≅ q^{-1}(N)/ker q`." Here, for the
presentation `J = altBase I k o` of a call `I` with `P = 0`, the data are linear maps
`S : Z → Z'` (a section), `q : Z' → Z` and `Σ : Z' → W` (`Ũ = ker Σ`) with (`SubqOK`):

* `q S = 1`, `Σ S = 0`;
* `P' = ker Σ ∩ ker q` and `N' = S(N) + P'`;
* `Ũ` is invariant and `q` is equivariant on `Ũ`;
* the listed lifts decode to `S` of the decoded vectors.

Then (`mem_N`) `N' = {u ∈ Ũ : q u ∈ N}`, and:

* `subq_invariant`, `subq_P_le_N`: `P' ≤ N'` are invariant;
* `cocycle_lift`, `cocycle_down`: translation lifts of the call give translation lifts of `J`
  through `S`, and conversely through `q`;
* `trans_lift`, `trans_down`: the transporters correspond;
* `tr_subq`: the presentation has the transporter of the call.
-/

namespace GroupIso.W11DeepG2

open Matrix
open GroupIso.Deg2.Alg (CallSt instM tr pOf)
open GroupIso.MatrixGroup (AltRealOut)

section Abs

variable {I : QTMTInst} {k : ℕ} {o : AltRealOut} {F : Type*} [Field F] {dec : FElt → F}
  {W : Type*} [AddCommGroup W] [Module F W]

/-- **The subquotient conditions** for the presentation `J = altBase I k o` of the call `I`, the
representations `ρ` of `I` and `ρJ` of `J`, and the linear maps `S`, `q`, `Σ` (`Sg`). -/
structure SubqOK (dec : FElt → F)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) F)
    (ρJ : (i : ℕ) → (altBase I k o).H →*
      Matrix (Fin ((altBase I k o).d i)) (Fin ((altBase I k o).d i)) F)
    (S : (Fin I.D → F) →ₗ[F] (Fin (altBase I k o).D → F))
    (q : (Fin (altBase I k o).D → F) →ₗ[F] (Fin I.D → F))
    (Sg : (Fin (altBase I k o).D → F) →ₗ[F] W) : Prop where
  qS : ∀ v, q (S v) = v
  SgS : ∀ v, Sg (S v) = 0
  P_eq : (altBase I k o).Psp dec = LinearMap.ker Sg ⊓ LinearMap.ker q
  N_eq : (altBase I k o).Nsp dec = (I.Nsp dec).map S ⊔ (altBase I k o).Psp dec
  PI : I.Psp dec = ⊥
  SgL : ∀ h u, Sg u = 0 → Sg ((altBase I k o).L ρJ h *ᵥ u) = 0
  qL : ∀ h u, Sg u = 0 → q ((altBase I k o).L ρJ h *ᵥ u) = I.L ρ h *ᵥ q u
  dec_lift : ∀ v, decVec dec (altBase I k o).D (liftZ I k o v) = S (decVec dec I.D v)
  dec_nil : dec [] = 0

variable {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) F}
  {ρJ : (i : ℕ) → (altBase I k o).H →*
      Matrix (Fin ((altBase I k o).d i)) (Fin ((altBase I k o).d i)) F}
  {S : (Fin I.D → F) →ₗ[F] (Fin (altBase I k o).D → F)}
  {q : (Fin (altBase I k o).D → F) →ₗ[F] (Fin I.D → F)}
  {Sg : (Fin (altBase I k o).D → F) →ₗ[F] W}

theorem SubqOK.mem_P (hs : SubqOK dec ρ ρJ S q Sg) {u : Fin (altBase I k o).D → F} :
    u ∈ (altBase I k o).Psp dec ↔ Sg u = 0 ∧ q u = 0 := by
  rw [hs.P_eq, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker]

/-- **`N' = {u ∈ Ũ : q u ∈ N}`.** -/
theorem SubqOK.mem_N (hs : SubqOK dec ρ ρJ S q Sg) {u : Fin (altBase I k o).D → F} :
    u ∈ (altBase I k o).Nsp dec ↔ Sg u = 0 ∧ q u ∈ I.Nsp dec := by
  constructor
  · intro hu
    rw [hs.N_eq] at hu
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨hz1, hz2⟩ := hs.mem_P.1 hz
    refine ⟨?_, ?_⟩
    · rw [map_add, hs.SgS, hz1, add_zero]
    · rw [map_add, hs.qS, hz2, add_zero]; exact hv
  · rintro ⟨h1, h2⟩
    rw [hs.N_eq]
    have hP : u - S (q u) ∈ (altBase I k o).Psp dec := by
      rw [hs.mem_P, map_sub, map_sub, hs.SgS, hs.qS, h1, sub_zero, sub_self]
      exact ⟨rfl, rfl⟩
    have : u = S (q u) + (u - S (q u)) := by abel
    rw [this]
    exact Submodule.add_mem_sup (Submodule.mem_map_of_mem h2) hP

theorem SubqOK.S_mem_N (hs : SubqOK dec ρ ρJ S q Sg) {v : Fin I.D → F} (hv : v ∈ I.Nsp dec) :
    S v ∈ (altBase I k o).Nsp dec := by
  rw [hs.mem_N, hs.SgS, hs.qS]
  exact ⟨rfl, hv⟩

theorem SubqOK.P_le_N (hs : SubqOK dec ρ ρJ S q Sg) :
    (altBase I k o).Psp dec ≤ (altBase I k o).Nsp dec := by
  intro u hu
  rw [hs.mem_P] at hu
  rw [hs.mem_N, hu.1, hu.2]
  exact ⟨rfl, Submodule.zero_mem _⟩

/-- **`N'` and `P'` are invariant** when `N` is. -/
theorem SubqOK.invariant (hs : SubqOK dec ρ ρJ S q Sg)
    (hN : ∀ h, (I.Nsp dec).map (Matrix.toLin' (I.L ρ h)) ≤ I.Nsp dec) (h : I.H) :
    ((altBase I k o).Nsp dec).map (Matrix.toLin' ((altBase I k o).L ρJ h)) ≤
        (altBase I k o).Nsp dec ∧
      ((altBase I k o).Psp dec).map (Matrix.toLin' ((altBase I k o).L ρJ h)) ≤
        (altBase I k o).Psp dec := by
  constructor
  · rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, hs.mem_N] at hu
    rw [Matrix.toLin'_apply, hs.mem_N, hs.qL h u hu.1]
    exact ⟨hs.SgL h u hu.1, hN h ⟨q u, hu.2, rfl⟩⟩
  · rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, hs.mem_P] at hu
    rw [Matrix.toLin'_apply, hs.mem_P, hs.qL h u hu.1, hu.2, Matrix.mulVec_zero]
    exact ⟨hs.SgL h u hu.1, rfl⟩

theorem SubqOK.dec_c (hs : SubqOK dec ρ ρJ S q Sg) (j : ℕ) :
    decVec dec (altBase I k o).D ((I.c.map (liftZ I k o)).getD j []) =
      S (decVec dec I.D (I.c.getD j [])) := by
  by_cases hj : j < I.c.length
  · rw [GroupIso.W10DeepG2.getD_map_lt _ _ _ [] hj, hs.dec_lift]
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]
    have h0 : ∀ n, decVec dec n ([] : FVec) = 0 := fun n => funext fun _ => by
      simp [decVec, hs.dec_nil]
    rw [h0, h0, map_zero]

/-- **A translation lift of the call gives one of the presentation** through `S`. -/
theorem SubqOK.cocycle_lift (hs : SubqOK dec ρ ρJ S q Sg) {ch : I.H → Fin I.D → F}
    (hc : I.CocycleOK dec ρ ch) :
    (altBase I k o).CocycleOK dec ρJ (fun h => S (ch h)) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun h => hs.S_mem_N (h1 h), fun g h => ?_, fun j hj σ hσ => ?_⟩
  · have e := h2 g h
    rw [hs.PI, Submodule.mem_bot] at e
    have hSg : Sg (S (ch h)) = 0 := hs.SgS _
    rw [hs.mem_P, map_sub, map_sub, map_add, map_add, hs.SgS, hs.SgS, hs.SgL g _ hSg,
      hs.qS, hs.qS, hs.qL g _ hSg, hs.qS]
    exact ⟨by simp, e⟩
  · have e := h3 j hj σ hσ
    rw [hs.PI, Submodule.mem_bot, sub_eq_zero] at e
    change S (ch _) - decVec dec (altBase I k o).D ((I.c.map (liftZ I k o)).getD j []) ∈ _
    rw [hs.dec_c j]
    have e2 := congrArg S (sub_eq_zero.2 e)
    rw [map_sub, map_zero] at e2
    convert Submodule.zero_mem ((altBase I k o).Psp dec) using 1
    exact e2

/-- **A translation lift of the presentation gives one of the call** through `q`. -/
theorem SubqOK.cocycle_down (hs : SubqOK dec ρ ρJ S q Sg)
    {ch : (altBase I k o).H → Fin (altBase I k o).D → F}
    (hc : (altBase I k o).CocycleOK dec ρJ ch) :
    I.CocycleOK dec ρ (fun h => q (ch h)) := by
  obtain ⟨h1, h2, h3⟩ := hc
  refine ⟨fun h => (hs.mem_N.1 (h1 h)).2, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · have e := (hs.mem_P.1 (h2 g h)).2
    have hSg : Sg (ch h) = 0 := (hs.mem_N.1 (h1 h)).1
    rw [map_sub, map_add, hs.qL g _ hSg] at e
    rw [hs.PI, Submodule.mem_bot]
    exact e
  · have e := (hs.mem_P.1 (h3 j hj σ hσ)).2
    change q (ch _ - decVec dec (altBase I k o).D ((I.c.map (liftZ I k o)).getD j [])) = 0 at e
    rw [hs.dec_c j, map_sub, hs.qS] at e
    rw [hs.PI, Submodule.mem_bot]
    exact e

theorem SubqOK.trans_lift (hs : SubqOK dec ρ ρJ S q Sg) (ch : I.H → Fin I.D → F)
    (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ (altBase I k o).Trans dec ρJ (fun h => S (ch h)) ↔ σ ∈ I.Trans dec ρ ch := by
  have key : ∀ h : I.H, (altBase I k o).L ρJ h *ᵥ decVec dec (altBase I k o).D
      (altBase I k o).x + S (ch h) - decVec dec (altBase I k o).D (altBase I k o).y ∈
        (altBase I k o).Psp dec ↔
      I.L ρ h *ᵥ decVec dec I.D I.x + ch h - decVec dec I.D I.y ∈ I.Psp dec := by
    intro h
    change (altBase I k o).L ρJ h *ᵥ decVec dec (altBase I k o).D (liftZ I k o I.x) + S (ch h) -
      decVec dec (altBase I k o).D (liftZ I k o I.y) ∈ _ ↔ _
    rw [hs.dec_lift, hs.dec_lift, hs.mem_P, hs.PI, Submodule.mem_bot, map_sub, map_add, map_sub,
      map_add, hs.SgS, hs.SgS, hs.SgL h _ (hs.SgS _), hs.qS, hs.qS, hs.qL h _ (hs.SgS _), hs.qS]
    simp
  constructor
  · rintro ⟨h, rfl, hm⟩
    exact ⟨h, rfl, (key h).1 hm⟩
  · rintro ⟨h, rfl, hm⟩
    exact ⟨h, rfl, (key h).2 hm⟩

theorem SubqOK.trans_down (hs : SubqOK dec ρ ρJ S q Sg)
    {ch : (altBase I k o).H → Fin (altBase I k o).D → F}
    (hc : ∀ h, ch h ∈ (altBase I k o).Nsp dec) (σ : Equiv.Perm (Fin I.m)) :
    σ ∈ (altBase I k o).Trans dec ρJ ch ↔ σ ∈ I.Trans dec ρ (fun h => q (ch h)) := by
  have key : ∀ h : I.H, (altBase I k o).L ρJ h *ᵥ decVec dec (altBase I k o).D
      (altBase I k o).x + ch h - decVec dec (altBase I k o).D (altBase I k o).y ∈
        (altBase I k o).Psp dec ↔
      I.L ρ h *ᵥ decVec dec I.D I.x + q (ch h) - decVec dec I.D I.y ∈ I.Psp dec := by
    intro h
    have hSg : Sg (ch h) = 0 := (hs.mem_N.1 (hc h)).1
    change (altBase I k o).L ρJ h *ᵥ decVec dec (altBase I k o).D (liftZ I k o I.x) + ch h -
      decVec dec (altBase I k o).D (liftZ I k o I.y) ∈ _ ↔ _
    rw [hs.dec_lift, hs.dec_lift, hs.mem_P, hs.PI, Submodule.mem_bot, map_sub, map_add, map_sub,
      map_add, hs.SgS, hs.SgL h _ (hs.SgS _), hSg, hs.qS, hs.qL h _ (hs.SgS _), hs.qS]
    simp
  constructor
  · rintro ⟨h, rfl, hm⟩
    exact ⟨h, rfl, (key h).1 hm⟩
  · rintro ⟨h, rfl, hm⟩
    exact ⟨h, rfl, (key h).2 hm⟩

end Abs

/-! ### The transporter -/

/-- **The presentation has the transporter of the call** when every representation of the call
has a representation of the presentation with the subquotient conditions. -/
theorem tr_subq {I : QTMTInst} [Fact I.field.p.Prime] {k : ℕ} {o : AltRealOut} {W : Type*}
    [AddCommGroup W]
    [Module (ZMod I.field.p) W] (bk bk' : GroupIso.Deg2.Alg.Book)
    {S : (Fin I.D → ZMod I.field.p) →ₗ[ZMod I.field.p] (Fin (altBase I k o).D → ZMod I.field.p)}
    {q : (Fin (altBase I k o).D → ZMod I.field.p) →ₗ[ZMod I.field.p] (Fin I.D → ZMod I.field.p)}
    {Sg : (Fin (altBase I k o).D → ZMod I.field.p) →ₗ[ZMod I.field.p] W}
    (hrep : ∃ ρ, I.RepOK (decFp I.field.p) ρ)
    (hsub : ∀ ρ, I.RepOK (decFp I.field.p) ρ → ∃ ρJ,
      (altBase I k o).RepOK (decFp I.field.p) ρJ ∧ SubqOK (decFp I.field.p) ρ ρJ S q Sg) :
    tr (altBase I k o, bk) I.m = tr (I, bk') I.m := by
  ext σ
  simp only [tr, Set.mem_ofPred_eq]
  constructor
  · intro H ρ ch hρ hch
    obtain ⟨ρJ, hρJ, hs⟩ := hsub ρ hρ
    exact (hs.trans_lift ch σ).1 (H _ _ hρJ (hs.cocycle_lift hch))
  · intro H ρ' ch' hρ' hch'
    obtain ⟨ρ, hρ⟩ := hrep
    obtain ⟨ρJ, hρJ, hs⟩ := hsub ρ hρ
    have e := GroupIso.Deg2.W3Cl.repOK_unique hρ' hρJ
    subst e
    exact (hs.trans_down hch'.1 σ).2 (H _ _ hρ (hs.cocycle_down hch'))

end GroupIso.W11DeepG2
