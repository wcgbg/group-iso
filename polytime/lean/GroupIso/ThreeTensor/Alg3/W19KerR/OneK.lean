import GroupIso.ThreeTensor.Alg3.W19KerR.Ann
import GroupIso.ThreeTensor.Alg3.W8Cubic.KDetect

/-!
# Degree at most two over the defining field from annihilation by prime-field elements

A step of the prime-field descent of the socle assertion of `tensor:insertion-support` (ii) for
one classical factor (`tensor:insertion-support`). Let `D = F.derived` be a derived classical
group over a finite field `K` of characteristic `p` (`|K| = p^f`), acting through `π : G → D`.

* `wrep o r`: the trivial line (`o = none`) or the `p^r`-th Frobenius twist of the natural
  (`o = some false`) or dual (`o = some true`) module, as a representation of `G`; `wpair` the
  tensor product of two of them (the modules of degree at most two, `Classical.OccursDeg2`).
* `fvT u`: the Frobenius map `v ⊗ w ↦ v^{[u]} ⊗ w^{[u]}` of a tensor product of coordinate spaces,
  semilinear for `a ↦ a^{p^u}`, carrying `wpair o o' r r'` to `wpair o o' (r + u) (r' + u)`.
* `kdeg_of_kill`: a `K`-simple subquotient annihilated by every element of `F_p[G]` that
  annihilates all the modules `wpair` is isomorphic to a simple subquotient of one of them
  (`sq_of_ann` for the finitely many twists `r < f`, with the Galois descent `gal_desc` of the
  annihilating elements of `K[G]` to `F_p[G]`).
-/

namespace GroupIso.W19KerR

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W6Cubic Matrix
open scoped TensorProduct

section Slots

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} (F : ClForm K n)
  {G : Type} [Group G] (π : G →* F.derived)

/-- The trivial line (`none`) or the `p^r`-th Frobenius twist of the natural (`some false`) or
dual (`some true`) module of `D = F.derived`, pulled back along `π`. -/
noncomputable def wrep : (o : Option Bool) → ℕ → Representation K G (Fin (o.elim 1 fun _ => n) → K)
  | none, _ => 1
  | some b, r => (basicRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p 0 r b).comp (piOne F π)

/-- The tensor product of two of the modules `wrep`. -/
noncomputable abbrev wpair (o o' : Option Bool) (r r' : ℕ) :
    Representation K G ((Fin (o.elim 1 fun _ => n) → K) ⊗[K] (Fin (o'.elim 1 fun _ => n) → K)) :=
  (wrep F π o r).tprod (wrep F π o' r')

theorem fr_fr (r u : ℕ) (x : K) : fr p u (fr p r x) = fr p (r + u) x := by
  simp only [fr_apply, ← pow_mul, pow_add]

theorem fv_basic (b : Bool) (r u : ℕ) (g : G) (v : Fin n → K) :
    fv p u (basicRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p 0 r b (piOne F π g) v) =
      basicRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p 0 (r + u) b (piOne F π g)
        (fv p u v) := by
  simp only [basicRep, MonoidHom.comp_apply, matRep_apply]
  rw [fv_mulVec, twistDualHom_val, twistDualHom_val, Matrix.map_map]
  congr 2
  funext x
  exact fr_fr r u x

theorem fv_wrep (o : Option Bool) (r u : ℕ) (g : G) (v : Fin (o.elim 1 fun _ => n) → K) :
    fv p u (wrep F π o r g v) = wrep F π o (r + u) g (fv p u v) := by
  cases o with
  | none => rfl
  | some b => exact fv_basic F π b r u g v

variable {f : ℕ}

theorem wrep_mod [Fintype K] (hK : Fintype.card K = p ^ f) (o : Option Bool) (r : ℕ) :
    wrep F π o r = wrep F π o (r % f) := by
  cases o with
  | none => rfl
  | some b =>
    have h : iterateFrobenius K p r = iterateFrobenius K p (r % f) :=
      RingHom.ext fun x => fr_mod hK r x
    show (basicRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p 0 r b).comp (piOne F π) =
      (basicRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p 0 (r % f) b).comp (piOne F π)
    unfold basicRep twistDualHom twistHom
    rw [h]

/-! ### The Frobenius map of a tensor product -/

/-- The Frobenius map `v ⊗ w ↦ v^{[u]} ⊗ w^{[u]}`. -/
noncomputable def fvT (a b u : ℕ) : (Fin a → K) ⊗[K] (Fin b → K) →+ (Fin a → K) ⊗[K] (Fin b → K) :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w => fv p u v ⊗ₜ fv p u w)
      (fun w w' => by simp [fv_add, TensorProduct.tmul_add]))
      (fun v v' => by ext w; simp [fv_add, TensorProduct.add_tmul]))
    (fun c v w => by simp [fv_smul, TensorProduct.smul_tmul])

@[simp] theorem fvT_tmul (a b u : ℕ) (v : Fin a → K) (w : Fin b → K) :
    fvT (p := p) a b u (v ⊗ₜ w) = fv p u v ⊗ₜ fv p u w := rfl

theorem fvT_smul (a b u : ℕ) (c : K) (t : (Fin a → K) ⊗[K] (Fin b → K)) :
    fvT (p := p) a b u (c • t) = c ^ p ^ u • fvT (p := p) a b u t := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    rw [TensorProduct.smul_tmul', fvT_tmul, fvT_tmul, fv_smul, TensorProduct.smul_tmul',
      fr_apply]
  | add s t hs ht => rw [smul_add, map_add, hs, ht, map_add, smul_add]

theorem fvT_fvT (a b u u' : ℕ) (t : (Fin a → K) ⊗[K] (Fin b → K)) :
    fvT (p := p) a b u' (fvT (p := p) a b u t) = fvT (p := p) a b (u + u') t := by
  induction t using TensorProduct.inductionOn with
  | tmul v w => simp [GroupIso.W9Cubic.fv_fv]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]

theorem fvT_injective [Fintype K] (hK : Fintype.card K = p ^ f) (a b u : ℕ) :
    Function.Injective (fvT (p := p) (K := K) a b u) := by
  have hf : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · exfalso
      have := Fintype.one_lt_card (α := K)
      rw [hK, h, pow_zero] at this
      exact lt_irrefl _ this
    · exact h
  have hid : ∀ t, fvT (p := p) (K := K) a b (u + (f - 1) * u) t = t := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul v w =>
      have e : (u + (f - 1) * u) % f = 0 := by
        have : u + (f - 1) * u = f * u := by
          rcases f with _ | f
          · omega
          · simp only [Nat.add_sub_cancel]; ring
        rw [this, Nat.mul_mod_right]
      rw [fvT_tmul, fv_mod hK _ v, fv_mod hK _ w, e, fv_zero, fv_zero]
    | add s t hs ht => rw [map_add, hs, ht]
  intro t t' h
  have := congrArg (fvT (p := p) a b ((f - 1) * u)) h
  rwa [fvT_fvT, fvT_fvT, hid, hid] at this

/-- The Frobenius map intertwines the twists. -/
theorem fvT_wpair (o o' : Option Bool) (r r' u : ℕ) (g : G)
    (t : (Fin (o.elim 1 fun _ => n) → K) ⊗[K] (Fin (o'.elim 1 fun _ => n) → K)) :
    fvT (p := p) _ _ u (wpair F π o o' r r' g t) =
      wpair F π o o' (r + u) (r' + u) g (fvT (p := p) _ _ u t) := by
  induction t using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [wpair, Representation.tprod_apply, TensorProduct.map_tmul, fvT_tmul, fv_wrep]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, map_add]

end Slots

/-! ### Degree at most two from annihilation -/

section Kill

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] [Algebra (ZMod p) K]
  {n f : ℕ} (F : ClForm K n) {G : Type} [Group G] (π : G →* F.derived)

/-- **Galois descent for the modules `wpair`**: if `c ∈ K[G]` annihilates every `wpair`, so does
every element `c^{(β)}` of coefficients `Tr(c(g) β) ∈ F_p`. -/
theorem kill_desc (hK : Fintype.card K = p ^ f) (c : G →₀ K)
    (hc : ∀ (o o' : Option Bool) (r r' : ℕ) w, gact (fun g => wpair F π o o' r r' g) c w = 0)
    (β : K) (o o' : Option Bool) (r r' : ℕ) (w) :
    gact (fun g => wpair F π o o' r r' g) (cK (coefTr (p := p) β c)) w = 0 :=
  gal_desc hK (fun u g => wpair F π o o' (r + u) (r' + u) g) (fun u => fvT (p := p) _ _ u)
    (fun u a t => fvT_smul _ _ u a t) (fun u => fvT_injective hK _ _ u)
    (fun u g t => fvT_wpair F π o o' r r' u g t) c (fun _ w => hc o o' _ _ w) β w

/-- **Degree at most two from annihilation by prime-field elements** (the descent step of
`tensor:insertion-support`). A nonzero `K`-simple subquotient `N/P` of a finite-dimensional
representation annihilated by every `d ∈ F_p[G]` that annihilates all the modules `wpair` is
isomorphic to a simple subquotient of one of them. -/
theorem kdeg_of_kill (hK : Fintype.card K = p ^ f) {V : Type} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (σ : Representation K G V) {N P : Submodule K V}
    (hs : SQ (fun g => σ g) N P) (hne : N ≠ P)
    (hkill : ∀ d : G →₀ ZMod p,
      (∀ (o o' : Option Bool) (r r' : ℕ) w, gact (fun g => wpair F π o o' r r' g) (cK d) w = 0) →
      ∀ x ∈ N, gact (fun g => σ g) (cK d) x ∈ P) :
    ∃ (o o' : Option Bool) (r r' : ℕ)
      (N' P' : Submodule K ((Fin (o.elim 1 fun _ => n) → K) ⊗[K] (Fin (o'.elim 1 fun _ => n) → K))),
      SQ (fun g => wpair F π o o' r r' g) N' P' ∧ N' ≠ P' ∧
        SQIso (fun g => σ g) N P (fun g => wpair F π o o' r r' g) N' P' := by
  have hf : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · exfalso
      have := Fintype.one_lt_card (α := K)
      rw [hK, h, pow_zero] at this
      exact lt_irrefl _ this
    · exact h
  have : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  obtain ⟨m, b, b', h1, -⟩ := GroupIso.W9Cubic.trace_dual_K (q := p) (K := K)
  obtain ⟨t, N', P', h1', h2', h3'⟩ := sq_of_ann (ι := Option Bool × Option Bool × Fin f × Fin f)
    (W := fun t => (Fin (t.1.elim 1 fun _ => n) → K) ⊗[K] (Fin (t.2.1.elim 1 fun _ => n) → K))
    (fun t => wpair F π t.1 t.2.1 t.2.2.1 t.2.2.2) σ hs hne (fun c hc x hx => by
      have hall : ∀ (o o' : Option Bool) (r r' : ℕ) w,
          gact (fun g => wpair F π o o' r r' g) c w = 0 := by
        intro o o' r r' w
        have e : wpair F π o o' r r' = wpair F π o o' (⟨r % f, Nat.mod_lt _ hf⟩ : Fin f)
            (⟨r' % f, Nat.mod_lt _ hf⟩ : Fin f) := by
          simp only [wpair]
          rw [wrep_mod F π hK o r, wrep_mod F π hK o' r']
        rw [e]
        exact hc (o, o', ⟨r % f, Nat.mod_lt _ hf⟩, ⟨r' % f, Nat.mod_lt _ hf⟩) w
      rw [gact_trace_decomp h1]
      exact Submodule.sum_mem _ fun i _ =>
        P.smul_mem _ (hkill _ (kill_desc F π hK c hall (b' i)) x hx))
  exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2, N', P', h1', h2', h3'⟩

end Kill

end GroupIso.W19KerR
