import GroupIso.ThreeTensor.Alg3.W8Cubic.SQ
import GroupIso.ThreeTensor.Alg3.W10Ax.Cube
import GroupIso.Classical.Pairing.InsertionSupport
import GroupIso.Classical.Pairing.Assembly

/-!
# Detection over the defining field, for one classical factor

A step of `GroupIso.W4Cubic.target_simple_detect` (`cubic:detection`): over
the defining field `K` of one stable classical factor `D = F.derived`, acting on the cubic module
`T = V_{s₁} ⊗_K V_{s₂} ⊗_K V_{s₃}` of twisted natural or dual modules through a surjection
`π : G → D`, every simple subquotient `N/P` not annihilated by an element `c` of the group
algebra that annihilates all tensor products of at most two twisted natural or dual modules
embeds in `T/J(T)` (`comp_detect_K`).

Proof: `N/P` does not occur in degree at most two (`OccursDeg2`), since `c` annihilates every
such type; `W10Ax.cubic_witness` (`cubic:detection`: the highest-weight construction in one
twist class, `W11Ax.cubic_witness_eqTwist` (proved for `SL_n(K)`, `SU(σ, H)`, `Sp(J)` and `Ω(Q)` in
characteristic `p > 3` and in characteristic `2` and `3`, citing only
`Cited.steinberg_su_mixed_restrict` for `SU_n(3)`), and the square
submodules tensored with an occurrence at a new exponent, proved) gives an actual submodule
`Q ≤ T` with exactly one composition type outside degree two, that of `N/P`;
`tensor:insertion-support` (ii) (`tensor_insertion_support`: `J(T)` has only lower-degree
composition factors, `pairingSub_occursDeg2`, and the socle of `T/J(T)` has none) and the socle argument (`socle_argument`, `cubic:socle-witness`) embed `N/P`
in `T/J(T)`.

The generic facts about subquotients along a surjection of groups (`isSimpleSubquot_iff`,
`inv_comp_iff`, `sq_comp_iff`, `sqIso_comp`) are in `W10Ax/Cube.lean`.
-/

namespace GroupIso.W8Cubic

open GroupIso.Classical GroupIso.W7Cubic
open scoped TensorProduct

section Detect

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Fintype K] [CharP K p] {n : ℕ}
  {G : Type} [Group G]

/-- The diagonal map of `G` into the one-factor product `KProd K (fun _ => n) (fun _ => F)`. -/
abbrev piOne (F : ClForm K n) (π : G →* F.derived) :
    G →* KProd K (fun _ : Fin 1 => n) (fun _ => F) :=
  MonoidHom.pi fun _ => π

omit [Fintype K] in
theorem piOne_surjective (F : ClForm K n) {π : G →* F.derived} (hπ : Function.Surjective π) :
    Function.Surjective (piOne F π) := by
  intro h
  obtain ⟨g, hg⟩ := hπ (h 0)
  refine ⟨g, funext fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  exact hg

/-- **Detection over the defining field, one classical factor** (`cubic:detection` for one
factor; the socle argument `cubic:socle-witness` with `W10Ax.cubic_witness` and
`tensor_insertion_support` (ii)). Let `D = F.derived` be a stable derived classical group over a
finite field `K` of characteristic `p`, `π : G → D` surjective, and `T = V_{s₁} ⊗ V_{s₂} ⊗ V_{s₃}`
a cubic module of twisted natural or dual modules (`oneRep p F s_i ∘ π`). Let `c ∈ K[G]`
annihilate every tensor product of at most two twisted natural or dual modules of `D` (the
trivial module included, `slotRep`), and let `N/P` be a nonzero simple subquotient of `T` not
annihilated by `c`. Then a `K`-linear map `φ` induces a nonzero equivariant map
`N/P → T/J(T)`. -/
theorem comp_detect_K (F : ClForm K n) (hV : F.Valid) (hS : F.Stable) {π : G →* F.derived}
    (hπ : Function.Surjective π) (s₁ s₂ s₃ : ℕ × Bool) (c : G →₀ K)
    (hc : ∀ s s' : Option (Fin 1 × ℕ × Bool), ∀ v,
      gact (fun g => ((slotRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s).tprod
        (slotRep (ns := fun _ : Fin 1 => n) (Fm := fun _ => F) p s')) (piOne F π g)) c v = 0)
    {N P : Submodule K ((Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)))}
    (hs : SQ (fun g => cubeRep ((oneRep p F s₁).comp π) ((oneRep p F s₂).comp π)
      ((oneRep p F s₃).comp π) g) N P) (hne : N ≠ P)
    (hcN : ∃ x ∈ N, gact (fun g => cubeRep ((oneRep p F s₁).comp π) ((oneRep p F s₂).comp π)
      ((oneRep p F s₃).comp π) g) c x ∉ P) :
    ∃ φ : (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)) →ₗ[K]
        (Fin n → K) ⊗[K] ((Fin n → K) ⊗[K] (Fin n → K)),
      (∀ x ∈ P, φ x ∈ pairingSub ((oneRep p F s₁).comp π) ((oneRep p F s₂).comp π)
        ((oneRep p F s₃).comp π)) ∧
      (∀ g, ∀ x ∈ N, φ (cubeRep ((oneRep p F s₁).comp π) ((oneRep p F s₂).comp π)
          ((oneRep p F s₃).comp π) g x) - cubeRep ((oneRep p F s₁).comp π)
          ((oneRep p F s₂).comp π) ((oneRep p F s₃).comp π) g (φ x) ∈
        pairingSub ((oneRep p F s₁).comp π) ((oneRep p F s₂).comp π)
          ((oneRep p F s₃).comp π)) ∧
      ∃ x ∈ N, φ x ∉ pairingSub ((oneRep p F s₁).comp π) ((oneRep p F s₂).comp π)
        ((oneRep p F s₃).comp π) := by
  set ns : Fin 1 → ℕ := fun _ => n
  set Fm : ∀ i : Fin 1, ClForm K (ns i) := fun _ => F
  set π1 := piOne F π
  have hπ1 : Function.Surjective π1 := piOne_surjective F hπ
  set t₁ : Slot 1 := ((0 : Fin 1), s₁.1, s₁.2)
  set t₂ : Slot 1 := ((0 : Fin 1), s₂.1, s₂.2)
  set t₃ : Slot 1 := ((0 : Fin 1), s₃.1, s₃.2)
  set ρT := cubeRep (sRep (ns := ns) (Fm := Fm) p t₁) (sRep (ns := ns) (Fm := Fm) p t₂)
    (sRep (ns := ns) (Fm := Fm) p t₃) with hρT
  have hF : KProd.InRange Fm 64 32 := fun _ => ⟨hV, hS.1, hS.2⟩
  -- the pairing submodules agree
  have hev : Function.Surjective (Pi.evalMonoidHom (fun _ : Fin 1 => F.derived) 0) :=
    fun a => ⟨fun _ => a, rfl⟩
  have hJ : pairingSub ((oneRep p F s₁).comp π) ((oneRep p F s₂).comp π)
      ((oneRep p F s₃).comp π) = pairingSub (sRep (ns := ns) (Fm := Fm) p t₁)
        (sRep (ns := ns) (Fm := Fm) p t₂) (sRep (ns := ns) (Fm := Fm) p t₃) := by
    rw [pairingSub_comp_surj π hπ]
    exact (pairingSub_comp_surj _ hev _ _ _).symm
  rw [hJ]
  set J := pairingSub (sRep (ns := ns) (Fm := Fm) p t₁) (sRep (ns := ns) (Fm := Fm) p t₂)
    (sRep (ns := ns) (Fm := Fm) p t₃)
  have hA : ∀ g, cubeRep ((oneRep p F s₁).comp π) ((oneRep p F s₂).comp π)
      ((oneRep p F s₃).comp π) g = ρT (π1 g) := fun g => rfl
  have hs' : SQ (fun h => ρT h) N P := (sq_comp_iff ρT hπ1 N P).1 hs
  have hins := tensor_insertion_support (p := p) hF t₁ t₂ t₃
  -- `N/P` does not occur in degree at most two
  have hnd : ¬OccursDeg2 (p := p) ρT N P := by
    rintro ⟨s, s', N'', P'', -, hiso⟩
    have hiso' := sqIso_comp ρT _ π1 hiso
    obtain ⟨y, -, hy⟩ := gact_sqIso hs.invN hiso' c hcN
    exact hy (by rw [hc s s' y]; exact P''.zero_mem)
  obtain ⟨Q, hQ, hocc, hone⟩ := W10Ax.cubic_witness F hV hS t₁ t₂ t₃ N P
    ((isSimpleSubquot_iff ρT N P).2 ⟨hs', hne⟩) hnd
  have hJinv : Inv (fun h => ρT h) J := by
    intro h x hx
    obtain ⟨w, rfl⟩ := hx
    exact ⟨paramRep _ _ _ h w, by
      rw [← LinearMap.comp_apply, pairingMap_equivariant]; rfl⟩
  obtain ⟨φ, h1, h2, h3⟩ := socle_argument (A := fun h => ρT h)
    (fun N P => OccursDeg2 (p := p) ρT N P)
    (fun N P N' P' _ hs' hiso hd => by
      obtain ⟨s, s', N'', P'', h1, h2⟩ := hd
      exact ⟨s, s', N'', P'', h1, sqIso_trans hs'.le hiso h2⟩)
    hJinv
    (fun N P hNJ hs hne => pairingSub_occursDeg2 t₁ t₂ t₃ N P (hNJ.trans le_sup_right)
      ((isSimpleSubquot_iff ρT N P).2 ⟨hs, hne⟩))
    (fun Z hs hne => hins.2.2 Z ((isSimpleSubquot_iff ρT Z J).2 ⟨hs, hne⟩))
    hs' hne hnd hQ
    (by
      obtain ⟨N', P', hN'Q, hsN', hiso⟩ := hocc
      obtain ⟨hsN'', hneN'⟩ := (isSimpleSubquot_iff ρT N' P').1 hsN'
      exact ⟨N', P', hN'Q, hsN'', hneN', hiso⟩)
    (fun N' P' hN'Q hsN' hneN' => hone N' P' hN'Q ((isSimpleSubquot_iff ρT N' P').2 ⟨hsN', hneN'⟩))
  exact ⟨φ, h1, fun g x hx => h2 (π1 g) x hx, h3⟩

end Detect

end GroupIso.W8Cubic
