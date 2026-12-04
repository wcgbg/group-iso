import GroupIso.Classical.W4OddR.Emb.Cross
import GroupIso.Classical.W4OddR.Assemble
import GroupIso.Classical.Alg.Cogen.Dual

/-!
# The decomposition of a `HomSum` into a semisimple part and copies of the `M_i`

Helpers for `chain_injectives_embedding` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`),
namespace `GroupIso.Classical.W4OddR`.

* `summand_decomp`: a tensor product `X ⊗ Y` of two basic modules is `S ⊕ Σ_k R_k` with `S`
  semisimple and each `R_k ≅ M_{i_k}`, `p ∣ n_{i_k}`: a same-factor product by
  `family:odd-image` (`SameFactorDecomp`), a product of modules of distinct factors by
  `crossFactor_semisimple`, a trivial module directly.
* `homSum_decomp`: the same for the ambient module `B = ⊕_j Hom(X_j, Y_j)` of a `HomSum`
  (`Hom(X, Y) = Y ⊗ X^*`, and the contragredient of a basic module is basic,
  `W3Cogen.isBasicRep_dual`), summand by summand.
* `embeds_of_odd_image`: with `embeds_of_decomp`, every subquotient of `B` embeds in an
  odd-characteristic target model. This is `chain_injectives_embedding`.

All proved (`crossFactor_semisimple` in wave 5).
-/

namespace GroupIso.Classical.W4OddR

open Matrix

variable {p t : ℕ} [Fact p.Prime] {Fs : Fin t → ClFactor p}

/-- The data of a decomposition `S ⊕ Σ_k R_k` of an invariant module, `S` semisimple and
`R_k ≅ M_{i_k}` (`p ∣ n_{i_k}`), indexed by `κ`. -/
def ChainDecomp {W : Type*} [AddCommGroup W] (ρ : Representation ℤ (ClProd Fs) W) (κ : Type) :
    Prop :=
  ∃ (R : κ → AddSubgroup W) (ix : κ → Fin t)
    (f : ∀ k, W →+ Matrix (Fin (Fs (ix k)).n) (Fin (Fs (ix k)).n) (Fs (ix k)).K)
    (S : AddSubgroup W), (∀ k, IsInv ρ (R k)) ∧ (∀ k, p ∣ (Fs (ix k)).n) ∧
    (∀ k, ∀ x ∈ R k, f k x = 0 → x = 0) ∧ (∀ k, (R k).map (f k) = adjM (Fs (ix k)).form) ∧
    (∀ k g, ∀ x ∈ R k, f k (ρ g x) = conjRep (Fs (ix k)).form (g (ix k)) (f k x)) ∧
    IsInv ρ S ∧ IsSemisimpleAdd ρ S ∧ S ⊓ (⨆ k, R k) = ⊥ ∧ S ⊔ (⨆ k, R k) = ⊤

omit [Fact p.Prime] in
/-- A trivial representation on a finite elementary abelian group (here over a finite field) is
semisimple: no `R_k`. -/
theorem chainDecomp_triv {L : Type} [Field L] [Fintype L] {a b : ℕ}
    (ρ₁ : ClProd Fs →* GL (Fin a) L) (ρ₂ : ClProd Fs →* GL (Fin b) L)
    (h₁ : ∀ g, ρ₁ g = 1) (h₂ : ∀ g, ρ₂ g = 1) :
    ChainDecomp (Fs := Fs) (twoSidedRep (s := 1) (L := fun _ => L) (a := fun _ => a)
      (b := fun _ => b) (fun _ => ρ₁) (fun _ => ρ₂)) (Fin 0) := by
  obtain ⟨q, hq⟩ := CharP.exists L
  have := Fact.mk (CharP.char_is_prime L q)
  refine ⟨Fin.elim0, Fin.elim0, fun k => k.elim0, ⊤, fun k => k.elim0, fun k => k.elim0,
    fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, isInv_top _,
    ss_of_sumSimple (sumSimple_of_trivial (p := q) (fun x => ?_) _ fun g x => ?_), ?_, ?_⟩
  · funext j
    ext k l
    simp [nsmul_eq_mul, CharP.cast_eq_zero]
  · funext j
    simp [h₁, h₂]
  · rw [iSup_of_empty, inf_bot_eq]
  · rw [top_sup_eq]

omit [Fact p.Prime] in
/-- A semisimple module: no `R_k`. -/
theorem chainDecomp_of_ss {W : Type*} [AddCommGroup W] {ρ : Representation ℤ (ClProd Fs) W}
    (h : IsSemisimpleAdd ρ ⊤) : ChainDecomp ρ (Fin 0) :=
  ⟨Fin.elim0, Fin.elim0, fun k => k.elim0, ⊤, fun k => k.elim0, fun k => k.elim0,
    fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, isInv_top _, h,
    by rw [iSup_of_empty, inf_bot_eq], by rw [top_sup_eq]⟩

/-- A basic module of the factor `i` is trivial on the kernel of the projection to `D_i`. -/
theorem loc_of_basicOf {i : Fin t} {L : Type} [Field L] [Fintype L] {a : ℕ}
    {ρ : ClProd Fs →* GL (Fin a) L} (h : IsBasicOf Fs i ρ) : ∀ g : ClProd Fs, g i = 1 → ρ g = 1 :=
  fun g hg => by rw [basic_eq_of_eval Fs h (g' := 1) (by rw [hg]; rfl), map_one]

/-- **One summand** `X ⊗ Y` of basic modules (`family:odd-image`). -/
theorem summand_decomp (hp : p ≠ 2) (hF : ClProd.Stable Fs) (hsame : ∀ i, SameFactorDecomp Fs i)
    {L : Type} [Field L] [Fintype L] {a b : ℕ} (ρ₁ : ClProd Fs →* GL (Fin a) L)
    (ρ₂ : ClProd Fs →* GL (Fin b) L) (h₁ : IsBasicRep Fs ρ₁) (h₂ : IsBasicRep Fs ρ₂) :
    ∃ k : ℕ, ChainDecomp (Fs := Fs) (twoSidedRep (s := 1) (L := fun _ => L) (a := fun _ => a)
      (b := fun _ => b) (fun _ => ρ₁) (fun _ => ρ₂)) (Fin k) := by
  have hsf : ∀ i, (∀ g : ClProd Fs, g i = 1 → ρ₁ g = 1) → (∀ g : ClProd Fs, g i = 1 → ρ₂ g = 1) →
      ∃ k : ℕ, ChainDecomp (Fs := Fs) (twoSidedRep (s := 1) (L := fun _ => L) (a := fun _ => a)
        (b := fun _ => b) (fun _ => ρ₁) (fun _ => ρ₂)) (Fin k) := by
    intro i hl₁ hl₂
    obtain ⟨S, k, R, hS, hR, -, hSR, hSR', hss, hdiv, hf⟩ :=
      hsame i L a b ρ₁ ρ₂ h₁ h₂ fun g hg => ⟨hl₁ g hg, hl₂ g hg⟩
    choose f hfinj hfmap hfeq using hf
    exact ⟨k, R, fun _ => i, f, S, hR, fun m => hdiv (Fin.pos_iff_nonempty.2 ⟨m⟩), hfinj,
      hfmap, hfeq, hS, hss, hSR, hSR'⟩
  rcases (isBasicRep_iff Fs ρ₁).1 h₁ with ht₁ | ⟨i₁, hb₁⟩ <;>
    rcases (isBasicRep_iff Fs ρ₂).1 h₂ with ht₂ | ⟨i₂, hb₂⟩
  · exact ⟨0, chainDecomp_triv ρ₁ ρ₂ ht₁ ht₂⟩
  · exact hsf i₂ (fun g _ => ht₁ g) (loc_of_basicOf hb₂)
  · exact hsf i₁ (loc_of_basicOf hb₁) (fun g _ => ht₂ g)
  · by_cases h : i₁ = i₂
    · subst h
      exact hsf i₁ (loc_of_basicOf hb₁) (loc_of_basicOf hb₂)
    · exact ⟨0, chainDecomp_of_ss (crossFactor_semisimple hp Fs hF h L a b ρ₁ ρ₂ h₁ h₂
        (loc_of_basicOf hb₁) (loc_of_basicOf hb₂))⟩

section Sum

variable (Hs : HomSum Fs)

/-- The `j`-th summand of a `HomSum`, as a one-summand tensor product `Y_j ⊗ X_j^*`. -/
noncomputable abbrev sumRep (j : Fin Hs.s) :
    Representation ℤ (ClProd Fs) (Fin 1 → Matrix (Fin (Hs.a j)) (Fin (Hs.b j)) (Hs.L j)) :=
  twoSidedRep (s := 1) (L := fun _ => Hs.L j) (a := fun _ => Hs.a j) (b := fun _ => Hs.b j)
    (fun _ => Hs.ρY j) (fun _ => (dualHom (Hs.b j)).comp (Hs.ρX j))

/-- The inclusion of the `j`-th summand. -/
noncomputable def sumInc (j : Fin Hs.s) :
    (Fin 1 → Matrix (Fin (Hs.a j)) (Fin (Hs.b j)) (Hs.L j)) →+ Hs.B :=
  (AddMonoidHom.single (fun j => Matrix (Fin (Hs.a j)) (Fin (Hs.b j)) (Hs.L j)) j).comp
    (Pi.evalAddMonoidHom (fun _ : Fin 1 => Matrix (Fin (Hs.a j)) (Fin (Hs.b j)) (Hs.L j)) 0)

/-- The projection to the `j`-th summand. -/
def sumProj (j : Fin Hs.s) :
    Hs.B →+ (Fin 1 → Matrix (Fin (Hs.a j)) (Fin (Hs.b j)) (Hs.L j)) where
  toFun B _ := B j
  map_zero' := rfl
  map_add' _ _ := rfl

theorem sumProj_sumInc (j : Fin Hs.s) (A : Fin 1 → Matrix (Fin (Hs.a j)) (Fin (Hs.b j)) (Hs.L j)) :
    sumProj Hs j (sumInc Hs j A) = A := by
  funext x
  rw [Fin.fin_one_eq_zero x]
  simp [sumProj, sumInc]

theorem sumProj_sumInc_ne {j j' : Fin Hs.s} (h : j ≠ j')
    (A : Fin 1 → Matrix (Fin (Hs.a j')) (Fin (Hs.b j')) (Hs.L j')) :
    sumProj Hs j (sumInc Hs j' A) = 0 := by
  funext x
  simp [sumProj, sumInc, Pi.single_eq_of_ne h]

theorem sumProj_rep (j : Fin Hs.s) (g : ClProd Fs) (B : Hs.B) :
    sumProj Hs j (Hs.rep g B) = sumRep Hs j g (sumProj Hs j B) := rfl

theorem rep_sumInc (j : Fin Hs.s) (g : ClProd Fs)
    (A : Fin 1 → Matrix (Fin (Hs.a j)) (Fin (Hs.b j)) (Hs.L j)) :
    Hs.rep g (sumInc Hs j A) = sumInc Hs j (sumRep Hs j g A) := by
  funext j'
  by_cases h : j' = j
  · subst h
    simp [sumInc, HomSum.rep, twoSidedRep_apply]
  · simp [sumInc, HomSum.rep, twoSidedRep_apply, Pi.single_eq_of_ne h]

theorem eq_sum_sumInc (B : Hs.B) : B = ∑ j, sumInc Hs j (sumProj Hs j B) := by
  conv_lhs => rw [← Finset.univ_sum_single B]
  rfl

/-- **The decomposition of a `HomSum`** (`family:odd-image`, `family:chain-injectives`), summand by summand. -/
theorem homSum_decomp (hp : p ≠ 2) (hF : ClProd.Stable Fs) (hsame : ∀ i, SameFactorDecomp Fs i) :
    ∃ (κ : Type) (_ : Fintype κ), ChainDecomp Hs.rep κ := by
  classical
  choose k hk using fun j => summand_decomp hp hF hsame (Hs.ρY j)
    ((dualHom (Hs.b j)).comp (Hs.ρX j)) (Hs.basicY j) (W3Cogen.isBasicRep_dual Fs _ (Hs.basicX j))
  choose R ix f S hR hdiv hinj himg heq hS hss hSR hSR' using hk
  refine ⟨Σ j, Fin (k j), inferInstance, fun m => (R m.1 m.2).map (sumInc Hs m.1),
    fun m => ix m.1 m.2, fun m => (f m.1 m.2).comp (sumProj Hs m.1),
    ⨆ j, (S j).map (sumInc Hs j), fun m => ?_, fun m => hdiv m.1 m.2, fun m => ?_, fun m => ?_,
    fun m g => ?_, ?_, ?_, ?_, ?_⟩
  · rintro g _ ⟨A, hA, rfl⟩
    exact ⟨_, hR m.1 m.2 g A hA, (rep_sumInc Hs m.1 g A).symm⟩
  · rintro _ ⟨A, hA, rfl⟩ h0
    rw [AddMonoidHom.coe_comp, Function.comp_apply, sumProj_sumInc] at h0
    rw [hinj m.1 m.2 A hA h0, map_zero]
  · rw [AddSubgroup.map_map, ← himg m.1 m.2]
    congr 1
    ext A
    simp [sumProj_sumInc]
  · rintro _ ⟨A, hA, rfl⟩
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [rep_sumInc, sumProj_sumInc, sumProj_sumInc]
    exact heq m.1 m.2 g A hA
  · refine isInv_sSup _ ?_
    rintro _ ⟨j, rfl⟩ g _ ⟨A, hA, rfl⟩
    exact ⟨_, hS j g A hA, (rep_sumInc Hs j g A).symm⟩
  · refine ss_of_sumSimple (sumSimple_iSup fun j => ?_)
    refine sumSimple_comap id Function.surjective_id (sumProj Hs j) (N' := S j) ?_ ?_ ?_
      (fun g x _ => sumProj_rep Hs j g x) (sumSimple_of_ss (hss j))
    · rintro g _ ⟨A, hA, rfl⟩
      exact ⟨_, hS j g A hA, (rep_sumInc Hs j g A).symm⟩
    · rintro _ ⟨A, -, rfl⟩ h0
      rw [sumProj_sumInc] at h0
      rw [h0, map_zero]
    · rw [AddSubgroup.map_map]
      conv_rhs => rw [← AddSubgroup.map_id (S j)]
      congr 1
      ext A
      simp [sumProj_sumInc]
  · -- coordinatewise
    have hSco : ∀ x ∈ ⨆ j, (S j).map (sumInc Hs j), ∀ j, sumProj Hs j x ∈ S j := by
      intro x hx
      refine AddSubgroup.iSup_induction _ (C := fun x => ∀ j, sumProj Hs j x ∈ S j) hx ?_
        (fun j => by rw [map_zero]; exact zero_mem _)
        (fun x y hx hy j => by rw [map_add]; exact add_mem (hx j) (hy j))
      rintro j' _ ⟨A, hA, rfl⟩ j
      by_cases h : j = j'
      · subst h
        rw [sumProj_sumInc]
        exact hA
      · rw [sumProj_sumInc_ne Hs h]
        exact zero_mem _
    have hRco : ∀ x ∈ ⨆ m : (Σ j, Fin (k j)), (R m.1 m.2).map (sumInc Hs m.1), ∀ j,
        sumProj Hs j x ∈ ⨆ m, R j m := by
      intro x hx
      refine AddSubgroup.iSup_induction _ (C := fun x => ∀ j, sumProj Hs j x ∈ ⨆ m, R j m) hx ?_
        (fun j => by rw [map_zero]; exact zero_mem _)
        (fun x y hx hy j => by rw [map_add]; exact add_mem (hx j) (hy j))
      rintro m _ ⟨A, hA, rfl⟩ j
      by_cases h : j = m.1
      · subst h
        rw [sumProj_sumInc]
        exact AddSubgroup.mem_iSup_of_mem m.2 hA
      · rw [sumProj_sumInc_ne Hs h]
        exact zero_mem _
    rw [eq_bot_iff]
    rintro x ⟨hxS, hxR⟩
    rw [AddSubgroup.mem_bot]
    funext j
    have := (hSR j).le ⟨hSco x hxS j, hRco x hxR j⟩
    rw [AddSubgroup.mem_bot] at this
    exact congrFun this 0
  · rw [eq_top_iff]
    intro x _
    rw [eq_sum_sumInc Hs x]
    refine sum_mem fun j _ => ?_
    have : sumProj Hs j x ∈ S j ⊔ ⨆ m, R j m := by rw [hSR' j]; exact AddSubgroup.mem_top _
    obtain ⟨s, hs, r, hr, hsr⟩ := AddSubgroup.mem_sup.1 this
    rw [← hsr, map_add]
    refine AddSubgroup.add_mem_sup (AddSubgroup.mem_iSup_of_mem j ⟨s, hs, rfl⟩) ?_
    have hr' : sumInc Hs j r ∈ (⨆ m, R j m).map (sumInc Hs j) := ⟨r, hr, rfl⟩
    rw [AddSubgroup.map_iSup] at hr'
    exact (iSup_le fun m => le_iSup (fun m' : (Σ j, Fin (k j)) =>
      (R m'.1 m'.2).map (sumInc Hs m'.1)) ⟨j, m⟩) hr'

end Sum

/-- **`chain_injectives_embedding`** (`family:chain-injectives`), from the decomposition
`homSum_decomp` (which uses `crossFactor_semisimple`). -/
theorem embeds_of_odd_image (hp : p ≠ 2) (hF : ClProd.Stable Fs)
    (hf : ∀ i, OddFactorFacts p (Fs i).form) (hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n))
    (hsame : ∀ i, SameFactorDecomp Fs i)
    (hs : ∀ i, p ∣ (Fs i).n → SingleChainAlgebra (Fs i).form) (Hs : HomSum Fs)
    (N P : AddSubgroup Hs.B) (hPN : P ≤ N) (hN : IsInv Hs.rep N) (hP : IsInv Hs.rep P) :
    ∃ Mo : OddTargetModel Fs, EmbedsAdd Hs.rep N P Mo.rep ⊤ Mo.C := by
  obtain ⟨κ, _, R, ix, f, S, hR, hdiv, hinj, himg, heq, hS, hss, hSR, hSR'⟩ :=
    homSum_decomp Hs hp hF hsame
  exact embeds_of_decomp hp hF hf hc hs Hs R ix f hR hdiv hinj himg heq S hS hss hSR hSR' N P hPN
    hN hP

end GroupIso.Classical.W4OddR
