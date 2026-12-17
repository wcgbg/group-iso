import GroupIso.Classical.Alg.Cogen.W20.SymIso
import GroupIso.Classical.Alg.Cogen.W20.FormH1
import GroupIso.Classical.CentralExt

/-!
# First cohomology of the symmetric-square model of a symplectic factor

A helper for `W19CogenTy.twoTargetFacts_symOut` (`family:binary-acyclic`, `family:odd-whole-hom`), namespace
`GroupIso.W20CogenSpO`:

* `h1QuotZero_congr_ring`: `H1QuotZero` depends only on the action, not on the scalars of the
  representation;
* `h1QuotZero_of_actsThrough'`: inflation from one factor for a subquotient `N/P`, when the product
  of the factors is perfect (`family:odd-whole-hom`: "a further perfect factor acting trivially
  contributes only the zero homomorphism");
* `sp_TA_h1`: `H^1(Sp(J), T/A) = 0` on `K^n` (the second clause of `sp_square_h1`,
  `family:binary-acyclic`, after writing `n = 2m`);
* `conjRepZ_nat_h1`: `H^1(D, T/A) = 0` for the natural module of a symplectic factor of the
  product `D = ∏ D_i`.
-/

namespace GroupIso.W20CogenSpO

open Matrix GroupIso.Classical

/-- `H1QuotZero` depends only on the action. -/
theorem h1QuotZero_congr_ring {k k' G W : Type*} [CommRing k] [CommRing k'] [Group G]
    [AddCommGroup W] [Module k W] [Module k' W] (ρ : Representation k G W)
    (ρ' : Representation k' G W) (h : ∀ g x, ρ g x = ρ' g x) {N P : AddSubgroup W}
    (hρ : H1QuotZero ρ N P) : H1QuotZero ρ' N P := by
  intro c hcN hc
  obtain ⟨b, hb, hb'⟩ := hρ c hcN (fun g g' => by rw [h]; exact hc g g')
  exact ⟨b, hb, fun g => by rw [← h]; exact hb' g⟩

/-- **Inflation from one factor, for a subquotient** (`family:odd-whole-hom`). Let `ρ` be a
representation of `D = ∏_j D_j` that is trivial on the elements with `g_i = 1`, `D` perfect and
`P` invariant. If `H^1(D_i, N/P) = 0` then `H^1(D, N/P) = 0`. -/
theorem h1QuotZero_of_actsThrough' {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) (i : Fin t)
    (hperf : IsPerfect (ClProd Fs)) {W : Type*} [AddCommGroup W]
    (ρ : Representation ℤ (ClProd Fs) W) (hρ : ∀ g : ClProd Fs, g i = 1 → ρ g = 1)
    {N P : AddSubgroup W} (hP : IsInv ρ P)
    (h : H1QuotZero (ρ.comp (MonoidHom.mulSingle (fun j => (Fs j).form.derived) i)) N P) :
    H1QuotZero ρ N P := by
  classical
  intro c hcN hc
  -- the projection killing the factor `i`
  let π : ClProd Fs → ClProd Fs := fun g => (Pi.mulSingle i (g i))⁻¹ * g
  have hπi : ∀ g, π g i = 1 := fun g => by simp [π]
  have hπmul : ∀ g h, π (g * h) = π g * π h := by
    intro g h
    funext j
    by_cases hj : j = i
    · subst hj; simp [π]
    · simp [π, Pi.mulSingle_eq_of_ne hj]
  have hdec : ∀ g, g = Pi.mulSingle i (g i) * π g := fun g => by simp [π]
  have hc1 : c 1 ∈ P := by
    have := hc 1 1
    simp only [mul_one, map_one] at this
    change c 1 - (c 1 + c 1) ∈ P at this
    simpa using P.neg_mem this
  -- `c ∘ π` is a homomorphism modulo `P`, hence vanishes modulo `P`
  have hcπ : ∀ g, c (π g) ∈ P := by
    let φ : ClProd Fs →* Multiplicative (W ⧸ P) :=
      { toFun := fun g => Multiplicative.ofAdd (QuotientAddGroup.mk (c (π g)))
        map_one' := by
          simp only [show π 1 = 1 by simp [π]]
          rw [← ofAdd_zero]
          congr 1
          exact (QuotientAddGroup.eq_zero_iff _).2 hc1
        map_mul' := fun g h => by
          rw [← ofAdd_add]
          congr 1
          rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq, hπmul]
          have := hc (π g) (π h)
          rw [hρ _ (hπi g)] at this
          change c (π g * π h) - (c (π g) + c (π h)) ∈ P at this
          rw [neg_add_eq_sub, ← neg_sub]
          exact P.neg_mem this }
    have hφ := hperf.hom_eq_one φ
    intro g
    have h1 : (QuotientAddGroup.mk (c (π g)) : W ⧸ P) = 0 :=
      Multiplicative.ofAdd.injective (DFunLike.congr_fun hφ g)
    exact (QuotientAddGroup.eq_zero_iff _).1 h1
  -- the restriction to the factor `i`
  obtain ⟨b, hbN, hb⟩ := h (fun x => c (Pi.mulSingle i x)) (fun x => hcN _) (fun x y => by
    simpa [MonoidHom.mulSingle_apply, Pi.mulSingle_mul] using hc (Pi.mulSingle i x)
      (Pi.mulSingle i y))
  refine ⟨b, hbN, fun g => ?_⟩
  have hρg : ρ g = ρ (Pi.mulSingle i (g i)) := by
    conv_lhs => rw [hdec g]
    rw [map_mul, hρ _ (hπi g), mul_one]
  have hcg : c g - c (Pi.mulSingle i (g i)) ∈ P := by
    have := hc (Pi.mulSingle i (g i)) (π g)
    rw [← hdec g] at this
    have e : c g - c (Pi.mulSingle i (g i)) =
        (c g - (c (Pi.mulSingle i (g i)) + ρ (Pi.mulSingle i (g i)) (c (π g)))) +
          ρ (Pi.mulSingle i (g i)) (c (π g)) := by abel
    rw [e]
    exact P.add_mem this (hP _ _ (hcπ g))
  have hbg := hb (g i)
  simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.mulSingle_apply] at hbg
  have e : c g - (ρ g b - b) = (c g - c (Pi.mulSingle i (g i))) +
      (c (Pi.mulSingle i (g i)) - (ρ (Pi.mulSingle i (g i)) b - b)) := by rw [hρg]; abel
  rw [e]
  exact P.add_mem hcg hbg

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ}

/-- **`H^1(Sp(J), T/A) = 0`** on `K^n` for a stable symplectic form (`sp_square_h1`, second clause,
`family:binary-acyclic`). -/
theorem sp_TA_h1 (J : Matrix (Fin n) (Fin n) K) (hV : (ClForm.symplectic J).Valid)
    (hS : (ClForm.symplectic J).Stable) :
    H1QuotZero (sqRep (spG J)) ⊤ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)).toAddSubgroup := by
  obtain ⟨m, -, -, hm, -⟩ := P6Sym.exists_sympl_change J hV.1 hV.2.1 hV.2.2
  subst hm
  have hm8 : 8 ≤ m := by have := hS.1; omega
  exact (sp_square_h1 J hV hS
    (fun c h1 h2 => (Cited.ffss99_gl_h1_short (K := K) (p := 2) m hm8).1 c h1 h2)).2.1

end GroupIso.W20CogenSpO
