import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

/-!
# Affine actions, 1-cocycles and affine transport

`prelim:group-extensions` (1-cocycles and affine actions), `prelim:affine-cocycles` ("Affine actions and
1-cocycles"), `prelim:quotients-and-fibers` (`transport:fiber`, Luks's quotient–fibre reduction) and `prelim:translations-from-linear-kernel` with
Appendix A, `app:preliminary-translation-kernel` (`transport:translation-kernel`, mathematical part).

Throughout, `L : Representation k G W` is the linear part and `c : G → W` the translation part
of `α_h(w) = L_h(w) + c_h`.

* `affAct_mul_iff`: the maps `α_h` form an action exactly when `c` is a 1-cocycle.
* `affAct_shift`: changing the origin to `b` replaces `c_h` by `c_h + L_h(b) - b`.
* `exists_fixed_iff`: the affine action has a fixed point exactly when `c` is a coboundary.
* `transport_fiber` (**`transport:fiber`**): Luks's quotient–fibre reduction.
* `translationKernel_*` (**`transport:translation-kernel`**): `τ(u) = c_u` is additive on the
  linear kernel, its image is `L(G)`-invariant, and the action modulo the image factors through
  the quotient.
-/

namespace GroupIso

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- The affine map `α_h(w) = L_h(w) + c_h`. -/
def affAct (L : Representation k G W) (c : G → W) (h : G) (w : W) : W := L h w + c h

/-- The 1-cocycle identity `c_{gh} = c_g + L_g(c_h)`. -/
def AffCocycle (L : Representation k G W) (c : G → W) : Prop :=
  ∀ g h : G, c (g * h) = c g + L g (c h)

/-- The 1-coboundaries `c_h = L_h(b) - b`. -/
def AffCoboundary (L : Representation k G W) (c : G → W) : Prop :=
  ∃ b : W, ∀ h : G, c h = L h b - b

/-- The affine transporter `Trans_{G,α}(x, y)`. -/
def ATrans (L : Representation k G W) (c : G → W) (x y : W) : Set G :=
  {h | affAct L c h x = y}

variable {L : Representation k G W} {c : G → W}

theorem AffCocycle.map_one (hc : AffCocycle L c) : c 1 = 0 := by
  have := hc 1 1
  simp only [mul_one] at this
  simpa using this

/-- The maps `α_h` compose as an action exactly when `c` is a 1-cocycle (`prelim:affine-cocycles`). -/
theorem affAct_mul_iff :
    (∀ g h w, affAct L c (g * h) w = affAct L c g (affAct L c h w)) ↔ AffCocycle L c := by
  constructor
  · intro H g h
    have := H g h 0
    simp only [affAct, map_zero, zero_add] at this
    rw [this, add_comm]
  · intro hc g h w
    simp only [affAct, map_mul, mul_apply_eq_comp, map_add, hc g h]
    abel

theorem affAct_one (hc : AffCocycle L c) (w : W) : affAct L c 1 w = w := by
  simp [affAct, hc.map_one]

theorem affAct_inv_affAct (hc : AffCocycle L c) (h : G) (w : W) :
    affAct L c h⁻¹ (affAct L c h w) = w := by
  rw [← affAct_mul_iff.2 hc, inv_mul_cancel, affAct_one hc]

theorem affAct_affAct_inv (hc : AffCocycle L c) (h : G) (w : W) :
    affAct L c h (affAct L c h⁻¹ w) = w := by
  rw [← affAct_mul_iff.2 hc, mul_inv_cancel, affAct_one hc]

/-- Changing the origin to `b` replaces `c_h` by `c_h + L_h(b) - b` (`prelim:affine-cocycles`). -/
theorem affAct_shift (h : G) (b w : W) :
    affAct L c h (w + b) - b = affAct L (fun g => c g + L g b - b) h w := by
  simp only [affAct, map_add]; abel

/-- The affine action has a fixed point exactly when `c` is a coboundary (`prelim:affine-cocycles`). -/
theorem exists_fixed_iff : (∃ b : W, ∀ h : G, affAct L c h b = b) ↔ AffCoboundary L c := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨-b, fun h => ?_⟩
    have := hb h
    simp only [affAct] at this
    rw [map_neg]
    calc c h = L h b + c h - L h b := by abel
      _ = b - L h b := by rw [this]
      _ = -(L h b) - -b := by abel
  · rintro ⟨b, hb⟩
    refine ⟨-b, fun h => ?_⟩
    simp only [affAct, hb h, map_neg]; abel

/-- A coboundary is a cocycle. -/
theorem AffCoboundary.affCocycle (hc : AffCoboundary L c) : AffCocycle L c := by
  obtain ⟨b, hb⟩ := hc
  intro g h
  simp only [hb, map_mul, mul_apply_eq_comp, map_sub]; abel

section Fiber

variable (L c)

/-- The translation part `c'_h = α_h(x) - x` of the fibre action `β` of `transport:fiber`. -/
def fiberCocycle (x : W) (h : G) : W := affAct L c h x - x

variable {L c}

/-- **`transport:fiber`**, Luks's quotient–fibre reduction.

Let `T` be an `L(G)`-invariant submodule and let `a` transport `x + T` to `y + T`. Put
`y_T = α_{a⁻¹}(y) - x` and `c'_h = α_h(x) - x`. Then:

1. `y_T ∈ T`, and `c'_h ∈ T` for `h` in the stabilizer `G_quot` of `x + T`;
2. `c'` is a 1-cocycle for `L`, so `β_h(t) = L_h(t) + c'_h` is an affine action on `T`;
3. `Trans_G(x, y) = a · {h ∈ G_quot : β_h(0) = y_T}`;
4. `Stab_G(x) = {h ∈ G_quot : β_h(0) = 0}`. -/
theorem transport_fiber (hc : AffCocycle L c) (T : Submodule k W)
    (hT : ∀ g : G, ∀ t ∈ T, L g t ∈ T) {x y : W} {a : G} (ha : affAct L c a x - y ∈ T) :
    affAct L c a⁻¹ y - x ∈ T ∧
    AffCocycle L (fiberCocycle L c x) ∧
    ATrans L c x y =
      (fun h => a * h) '' {h | fiberCocycle L c x h ∈ T ∧
        fiberCocycle L c x h = affAct L c a⁻¹ y - x} ∧
    ATrans L c x x = {h | fiberCocycle L c x h ∈ T ∧ fiberCocycle L c x h = 0} := by
  have hyT : affAct L c a⁻¹ y - x ∈ T := by
    have := hT a⁻¹ _ ha
    rw [map_sub] at this
    have e : affAct L c a⁻¹ y - x = -(L a⁻¹ (affAct L c a x) - L a⁻¹ y) := by
      rw [show affAct L c a⁻¹ y - x =
          affAct L c a⁻¹ y - affAct L c a⁻¹ (affAct L c a x) by rw [affAct_inv_affAct hc]]
      simp only [affAct]; abel
    rw [e]; exact T.neg_mem this
  refine ⟨hyT, fun g h => ?_, ?_, ?_⟩
  · simp only [fiberCocycle, affAct_mul_iff.2 hc g h, map_sub]
    simp only [affAct]; abel
  · ext h
    simp only [ATrans, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hh
      refine ⟨a⁻¹ * h, ?_, by group⟩
      have e : fiberCocycle L c x (a⁻¹ * h) = affAct L c a⁻¹ y - x := by
        simp only [fiberCocycle, affAct_mul_iff.2 hc, hh]
      exact ⟨e ▸ hyT, e⟩
    · rintro ⟨h', ⟨-, he⟩, rfl⟩
      simp only [fiberCocycle, sub_left_inj] at he
      rw [affAct_mul_iff.2 hc, he, affAct_affAct_inv hc]
  · ext h
    simp only [ATrans, Set.mem_ofPred_eq, fiberCocycle, sub_eq_zero]
    exact ⟨fun hh => ⟨by rw [hh, sub_self]; exact T.zero_mem, hh⟩, fun hh => hh.2⟩

end Fiber

section TranslationKernel

variable {J : Type*} [Group J] (lam : G →* J)

/-- **`transport:translation-kernel`** (Appendix A, `app:preliminary-translation-kernel`), first part:
if the linear part is trivial on `K_lin = ker λ`, then `τ(u) = c_u` is additive on `K_lin`. -/
theorem translationKernel_add (hc : AffCocycle L c) (hlin : ∀ u ∈ lam.ker, L u = 1)
    {u v : G} (hu : u ∈ lam.ker) : c (u * v) = c u + c v := by
  rw [hc u v, hlin u hu, one_apply_eq_self]

/-- `transport:translation-kernel`, invariance: `L_g(τ(u)) = τ(g u g⁻¹)`, so the image
`E = τ(K_lin)` is `L(G)`-invariant. -/
theorem translationKernel_conj (hc : AffCocycle L c) (hlin : ∀ u ∈ lam.ker, L u = 1)
    (g : G) {u : G} (hu : u ∈ lam.ker) : c (g * u * g⁻¹) = L g (c u) := by
  have h0 : c g + L g (c g⁻¹) = 0 := by rw [← hc, mul_inv_cancel, hc.map_one]
  rw [hc, hc g u, map_mul, mul_apply_eq_comp, hlin u hu, one_apply_eq_self]
  calc c g + L g (c u) + L g (c g⁻¹) = L g (c u) + (c g + L g (c g⁻¹)) := by abel
    _ = L g (c u) := by rw [h0, add_zero]

theorem translationKernel_mem_ker (g : G) {u : G} (hu : u ∈ lam.ker) :
    g * u * g⁻¹ ∈ lam.ker :=
  (lam.normal_ker).conj_mem u hu g

/-- `transport:translation-kernel`, factorization: elements with the same image under `λ` have
the same linear part, and their affine maps differ by a translation in `E = τ(K_lin)`. Hence the
affine action on `W / E` factors through `J`. -/
theorem translationKernel_factor (hc : AffCocycle L c) (hlin : ∀ u ∈ lam.ker, L u = 1)
    {g g' : G} (hg : lam g = lam g') :
    L g' = L g ∧ ∃ u ∈ lam.ker, ∀ w, affAct L c g' w - affAct L c g w = c u := by
  have hu : g⁻¹ * g' ∈ lam.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hg, inv_mul_cancel]
  have hg' : g' = g * (g⁻¹ * g') := by group
  refine ⟨by rw [hg', map_mul, hlin _ hu, mul_one], g * (g⁻¹ * g') * g⁻¹,
    translationKernel_mem_ker lam g hu, fun w => ?_⟩
  rw [translationKernel_conj lam hc hlin g hu, hg']
  simp only [affAct, map_mul, mul_apply_eq_comp, hlin _ hu, one_apply_eq_self,
    hc g (g⁻¹ * g')]
  rw [← hg']; abel

end TranslationKernel

end GroupIso
