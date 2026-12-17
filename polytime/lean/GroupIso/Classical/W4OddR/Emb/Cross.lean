import GroupIso.Classical.W4OddR.Emb.Core
import GroupIso.Classical.W5HomRange.Cross

/-!
# Products of basic modules of distinct factors

A sub-step of `chain_injectives_embedding` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`),
namespace `GroupIso.Classical.W4OddR`: `crossFactor_semisimple`, the semisimplicity of a tensor
product `X ⊗ Y` of basic modules belonging to two different factors (or trivial). Proved (wave 5,
`W5HomRange.sumSimple_rectZ_of_ne`, helpers in `Classical/W5HomRange/RectSimple.lean` and
`Cross.lean`); no citation.
-/

namespace GroupIso.Classical.W4OddR

open Matrix

/-- **Products of basic modules of distinct factors are semisimple** (`family:odd-image`: the only nonsemisimple components of a joint sum of tensor products of degree at most
two are same-factor components, and the remaining simple types give separate semisimple algebra
factors; used in `family:chain-injectives`). If `ρX` and `ρY` are basic modules (`family:representation-reduction`, `family:odd-target-models`) that factor through the projections of `D` onto two different factors `i ≠ i'`
(this includes trivial modules), the tensor product `X ⊗ Y`, in its tensor basis `Mat(a × b, L)`
with `g · A = ρX(g) A ρY(g)ᵀ`, is semisimple over `F_p`.

Proof (`W5HomRange.sumSimple_rectZ_of_ne`): a basic module of another factor that is trivial off
its own factor is trivial (`trivial_of_basic_ne`), and one trivial factor gives copies of an
irreducible module (`decomp_basic_triv`). Otherwise the basis of `X` identifies `X ⊗_L Y` with
`V ⊗_{K_i} (K_i ⊗_L Y)`, `V = V_d^{[r]}` over the field `K_i` of the factor `i`. Here `V` is
irreducible with scalar centralizer under `D_i` (`clForm_twistDual_irr_cent`), which acts trivially
on `Y`, and `K_i ⊗_L Y` is a sum of copies `κ e(Y)` of the semisimple `F_p`-module `Y`; averaging an
equivariant projection over `K_iˣ` (of order prime to `p`) shows that `K_i ⊗_L Y` is a sum of simple
`K_i`-modules `Z`, and each `V ⊗ Z` is simple over `K_i` (a submodule contains a rank-one tensor by
Schur's lemma), hence semisimple over `F_p` (`sumSimple_of_irred`). The paper leaves this step
implicit (`family:odd-image` only says that the remaining simple types give separate semisimple
algebra factors); the averaging replaces the separability argument proposed in the earlier Lean
classification text. The hypothesis `hp` is not used; it is kept only for the statement. -/
theorem crossFactor_semisimple {p t : ℕ} [Fact p.Prime] (hp : p ≠ 2) (Fs : Fin t → ClFactor p)
    (hF : ClProd.Stable Fs) {i i' : Fin t} (hii' : i ≠ i') (L : Type) [Field L] [Fintype L]
    (a b : ℕ) (ρX : ClProd Fs →* GL (Fin a) L) (ρY : ClProd Fs →* GL (Fin b) L)
    (hX : IsBasicRep Fs ρX) (hY : IsBasicRep Fs ρY) (hXi : ∀ g : ClProd Fs, g i = 1 → ρX g = 1)
    (hYi : ∀ g : ClProd Fs, g i' = 1 → ρY g = 1) :
    IsSemisimpleAdd (twoSidedRep (s := 1) (L := fun _ => L) (a := fun _ => a) (b := fun _ => b)
      (fun _ => ρX) (fun _ => ρY)) ⊤ := by
  -- the characteristic is not needed
  let _ := hp
  refine ss_of_sumSimple (sumSimple_comap id Function.surjective_id
    (AddEquiv.funUnique (Fin 1) (Matrix (Fin a) (Fin b) L)).toAddMonoidHom (isInv_top _)
    (fun x _ hx => (AddEquiv.funUnique (Fin 1) _).injective (by rw [map_zero]; exact hx)) ?_
    (fun g x _ => rfl) (W5HomRange.sumSimple_rectZ_of_ne Fs hF hii' ρX ρY hX hY hXi hYi))
  rw [eq_top_iff]
  intro y _
  exact ⟨(AddEquiv.funUnique (Fin 1) _).symm y, trivial, by simp⟩

end GroupIso.Classical.W4OddR
