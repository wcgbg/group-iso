import GroupIso.GroupIsoSec.ExtensionIso

/-!
# Degree two: the central flag

`group:degree-two` ("Degree two", in the proof of `group:h1-transport` and `group:h2-transport`;
not a numbered environment).

Let `D` be an `F_p`-module on which a group `R` acts trivially, and let `C` be a central subgroup
of `R` of exponent `p`; the paper takes `C = {c ∈ Z(R) : c^p = 1}`, which is such a subgroup. A
normalised 2-cocycle `f` gives the extension `E = D × R` of equation `group:product` with trivial
action (`ExtData`, `ExtGroup`). Write `ũ = (0, u)`.

* `κ` (`group:degree-two`): the commutator `[ũ, c̃]` is `(f(u, c) - f(c, u), 1)`.
* `λ` (`group:degree-two`): `c̃^p = (Σ_{i<p} f(c^i, c), 1)`.
* The claim `ker λ = im(inf)` (`group:degree-two`): `κ` and `λ` vanish exactly when `f` is
  cohomologous to the inflation of a normalised 2-cocycle of `R/C`.

All three are `h2_central_flag`. The proof of the claim follows the paper at the level of
cocycles. If both maps vanish, the preimage `D × C` of `C` is an elementary abelian `p`-group
(`TwistedProd`); a linear retraction onto `D` gives `σ` with `δσ = f` on `C × C`
(`exists_split_of_symm`; the paper's complement `C'` is the graph of `-σ`). Correcting `f` by
`δb`, `b(t c) = σ(c) - f(t, c)` for a transversal `t` with `t(1) = 1`, makes it vanish on
`R × C` and `C × R`, hence constant on cosets of `C`: it is inflated from `R/C`.

That `κ` is biadditive and factors through `V_R ⊗ C`, that `λ` is additive on `ker κ`, their
equivariance, and the use of the flag `0 ≤ im(inf) ≤ ker κ ≤ H^2(R, D)` (`group:degree-two`) are
in `GroupIsoSec/CohomTransport/Deg2Triv/` (`Grades.lean`, `Levels.lean`, `Loop.lean`).
-/

namespace GroupIso.GroupIsoSec

open ExtGroup

/-- The set `D × C` with the twisted law `(d, c) + (d', c') = (d + d' + f(c, c'), c c')`: the
preimage of `C` in a central extension (used in the proof of `exists_split_of_symm`). -/
@[ext] structure TwistedProd (D C : Type*) where
  /-- The `D`-coordinate. -/
  d : D
  /-- The `C`-coordinate. -/
  c : C

variable {p : ℕ} [Fact p.Prime] {D : Type*} [AddCommGroup D] [Module (ZMod p) D]

/-- `p • x = 0` in an `F_p`-module. -/
theorem nsmul_prime_eq_zero {p : ℕ} {D : Type*} [AddCommGroup D] [Module (ZMod p) D] (x : D) :
    p • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]

/-- **The preimage of `C` splits** (`group:degree-two`). Let `f` be a symmetric normalised
2-cocycle, with trivial coefficients in an `F_p`-module `D`, on a commutative group `C` of exponent
`p`, and assume `Σ_{i<p} f(c^i, c) = 0`. The extension `D × C` it defines is then an elementary
abelian `p`-group, and a linear retraction onto `D` splits it: some `σ` has
`σ(c c') = σ(c) + σ(c') - f(c, c')`. -/
theorem exists_split_of_symm {C : Type*} [Group C] (hcomm : ∀ a b : C, a * b = b * a)
    (hexp : ∀ c : C, c ^ p = 1) (f : C → C → D)
    (hf : ∀ q r s, f q r + f (q * r) s = f r s + f q (r * s)) (hn : ∀ q, f 1 q = 0 ∧ f q 1 = 0)
    (hs : ∀ q r, f q r = f r q) (hl : ∀ c, ∑ i ∈ Finset.range p, f (c ^ i) c = 0) :
    ∃ σ : C → D, ∀ c c', σ (c * c') = σ c + σ c' - f c c' := by
  let _ : Zero (TwistedProd D C) := ⟨⟨0, 1⟩⟩
  let _ : Add (TwistedProd D C) := ⟨fun x y => ⟨x.d + y.d + f x.c y.c, x.c * y.c⟩⟩
  let _ : Neg (TwistedProd D C) := ⟨fun x => ⟨-x.d - f x.c⁻¹ x.c, x.c⁻¹⟩⟩
  let _ : AddCommGroup (TwistedProd D C) :=
    { nsmul := nsmulRec
      zsmul := zsmulRec
      add_assoc := fun x y z => by
        ext
        · show x.d + y.d + f x.c y.c + z.d + f (x.c * y.c) z.c =
            x.d + (y.d + z.d + f y.c z.c) + f x.c (y.c * z.c)
          have h := hf x.c y.c z.c
          rw [← sub_eq_zero] at h ⊢
          rw [← h]; abel
        · exact mul_assoc x.c y.c z.c
      zero_add := fun x => by
        ext
        · show 0 + x.d + f 1 x.c = x.d
          rw [(hn _).1]; abel
        · exact one_mul x.c
      add_zero := fun x => by
        ext
        · show x.d + 0 + f x.c 1 = x.d
          rw [(hn _).2]; abel
        · exact mul_one x.c
      neg_add_cancel := fun x => by
        ext
        · show -x.d - f x.c⁻¹ x.c + x.d + f x.c⁻¹ x.c = 0
          abel
        · exact inv_mul_cancel x.c
      add_comm := fun x y => by
        ext
        · show x.d + y.d + f x.c y.c = y.d + x.d + f y.c x.c
          rw [hs, add_comm x.d]
        · exact hcomm x.c y.c }
  have hsmul : ∀ (n : ℕ) (x : TwistedProd D C),
      n • x = ⟨n • x.d + ∑ i ∈ Finset.range n, f (x.c ^ i) x.c, x.c ^ n⟩ := by
    intro n x
    induction n with
    | zero =>
      rw [zero_nsmul]
      ext
      · show (0 : D) = 0 • x.d + ∑ i ∈ Finset.range 0, f (x.c ^ i) x.c
        simp
      · show (1 : C) = x.c ^ 0
        rw [pow_zero]
    | succ n ih =>
      rw [succ_nsmul, ih]
      ext
      · show n • x.d + ∑ i ∈ Finset.range n, f (x.c ^ i) x.c + x.d + f (x.c ^ n) x.c =
          (n + 1) • x.d + ∑ i ∈ Finset.range (n + 1), f (x.c ^ i) x.c
        rw [Finset.sum_range_succ, succ_nsmul]; abel
      · show x.c ^ n * x.c = x.c ^ (n + 1)
        rw [pow_succ]
  have hp : ∀ x : TwistedProd D C, p • x = 0 := by
    intro x
    rw [hsmul]
    ext
    · show p • x.d + ∑ i ∈ Finset.range p, f (x.c ^ i) x.c = 0
      rw [nsmul_prime_eq_zero, hl, add_zero]
    · exact hexp x.c
  let _ : Module (ZMod p) (TwistedProd D C) := AddCommGroup.zmodModule hp
  let ι : D →+ TwistedProd D C :=
    { toFun := fun d => ⟨d, 1⟩
      map_zero' := rfl
      map_add' := fun d d' => by
        ext
        · show d + d' = d + d' + f 1 1
          rw [(hn 1).1, add_zero]
        · show (1 : C) = 1 * 1
          rw [one_mul] }
  have hinj : LinearMap.ker (ι.toZModLinearMap p) = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    intro d d' h
    exact congrArg TwistedProd.d h
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  -- `r` as an additive map (its `ZMod p`-structure is not needed below)
  let r0 : TwistedProd D C →+ D := r.toAddMonoidHom
  have hrι : ∀ d, r0 ⟨d, 1⟩ = d := fun d => LinearMap.congr_fun hr d
  refine ⟨fun c => r0 ⟨0, c⟩, fun c c' => ?_⟩
  have h1 : (⟨0, c⟩ : TwistedProd D C) + ⟨0, c'⟩ = ⟨f c c', 1⟩ + ⟨0, c * c'⟩ := by
    ext
    · show 0 + 0 + f c c' = f c c' + 0 + f 1 (c * c')
      rw [(hn _).1]; abel
    · show c * c' = 1 * (c * c')
      rw [one_mul]
  have h2 := congrArg r0 h1
  rw [map_add, map_add, hrι] at h2
  show r0 ⟨0, c * c'⟩ = r0 ⟨0, c⟩ + r0 ⟨0, c'⟩ - f c c'
  rw [h2]; abel

variable {R : Type*} [Group R]

/-- **The degree-two maps `κ, λ` and `ker λ = im(inf)`** (`group:degree-two`, in the proof of
`group:h2-transport`). Let `D` be an `F_p`-module with trivial `R`-action, let `E = D × R` be the
extension of a normalised 2-cocycle `f` (`E : ExtData D R` with trivial `θ`), and let `C` be a
central subgroup of exponent `p` (the paper takes `C = {c ∈ Z(R) : c^p = 1}`). Write
`ũ = (0, u)`.

1. `κ`: `ũ c̃ = (f(u, c) - f(c, u), 1) c̃ ũ`, so the commutator `[ũ, c̃]` is `f(u, c) - f(c, u)`.
2. `λ`: `c̃^p = (Σ_{i<p} f(c^i, c), 1)`.
3. **`ker λ = im(inf)`**: `κ` and `λ` vanish exactly when `f = inf(g) + δb` for a normalised
   2-cocycle `g` of `R/C` and a cochain `b`, `(δb)(u, v) = b(v) - b(uv) + b(u)`. With `g = 0`
   this shows that `κ` and `λ` vanish on coboundaries, so they are maps on classes. -/
theorem h2_central_flag (E : ExtData D R) (hθ : ∀ q d, E.θ q d = d) (C : Subgroup R) [C.Normal]
    (hC : ∀ c ∈ C, ∀ u : R, c * u = u * c) (hCp : ∀ c ∈ C, c ^ p = 1) :
    (∀ u, ∀ c ∈ C, mk E 0 u * mk E 0 c = mk E (E.f u c - E.f c u) 1 * (mk E 0 c * mk E 0 u)) ∧
    (∀ c ∈ C, mk E 0 c ^ p = mk E (∑ i ∈ Finset.range p, E.f (c ^ i) c) 1) ∧
    (((∀ u, ∀ c ∈ C, E.f u c - E.f c u = 0) ∧
        ∀ c ∈ C, ∑ i ∈ Finset.range p, E.f (c ^ i) c = 0) ↔
      ∃ g : R ⧸ C → R ⧸ C → D,
        (∀ x y z, g x y + g (x * y) z = g y z + g x (y * z)) ∧ (∀ x, g 1 x = 0 ∧ g x 1 = 0) ∧
        ∃ b : R → D, ∀ u v, E.f u v = g u v + (b v - b (u * v) + b u)) := by
  have hf : ∀ q r s, E.f q r + E.f (q * r) s = E.f r s + E.f q (r * s) := fun q r s => by
    rw [E.cocycle, hθ]
  have hn := E.norm
  refine ⟨fun u c hc => ?_, fun c _ => ?_, ?_⟩
  · -- `κ` is the commutator
    rw [mk_mul_mk, mk_mul_mk, mk_mul_mk]
    ext
    · simp only [fst_mk, hθ, (hn _).1]; abel
    · simp only [snd_mk, one_mul, hC c hc u]
  · -- `λ` is the `p`-th power
    have : ∀ n : ℕ, mk E 0 c ^ n = mk E (∑ i ∈ Finset.range n, E.f (c ^ i) c) (c ^ n) := by
      intro n
      induction n with
      | zero => ext <;> simp [one_fst, one_snd]
      | succ n ih =>
        rw [pow_succ, ih, mk_mul_mk, Finset.sum_range_succ, pow_succ, map_zero, add_zero]
    exact this p ▸ by rw [hCp c ‹_›]
  constructor
  · -- `ker λ ⊆ im(inf)`
    rintro ⟨hkap, hlam⟩
    -- Step 1: the preimage of `C` splits
    obtain ⟨σ, hσ⟩ := exists_split_of_symm (C := C) (fun a b => Subtype.ext (hC a a.2 b))
      (fun a => Subtype.ext (by rw [Subgroup.coe_pow, hCp a a.2, Subgroup.coe_one]))
      (fun a b => E.f a b) (fun q r s => hf q r s) (fun q => hn q)
      (fun q r => sub_eq_zero.1 (hkap q r r.2)) (fun c => by
        simpa only [Subgroup.coe_pow] using hlam c c.2)
    -- Step 2: a transversal with `t 1 = 1`, and `b(t c) = σ(c) - f(t, c)`
    classical
    let t : R ⧸ C → R := fun x => if x = 1 then 1 else x.out
    have ht : ∀ x, (t x : R ⧸ C) = x := fun x => by
      by_cases hx : x = 1
      · simp [t, hx]
      · simp only [t, hx, ite_false, QuotientGroup.out_eq']
    have ht1 : t 1 = 1 := by simp [t]
    have hmem : ∀ u : R, (t (u : R ⧸ C))⁻¹ * u ∈ C := fun u => QuotientGroup.eq.1 (ht u)
    let cu : R → C := fun u => ⟨(t (u : R ⧸ C))⁻¹ * u, hmem u⟩
    let b : R → D := fun u => σ (cu u) - E.f (t (u : R ⧸ C)) (cu u)
    have hcoset : ∀ u, ∀ c ∈ C, ((u * c : R) : R ⧸ C) = u := fun u c hc => by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff c).2 hc, mul_one]
    have hcu : ∀ u c (hc : c ∈ C), cu (u * c) = cu u * ⟨c, hc⟩ := fun u c hc => Subtype.ext (by
      show (t ((u * c : R) : R ⧸ C))⁻¹ * (u * c) = (t (u : R ⧸ C))⁻¹ * u * c
      rw [hcoset u c hc, mul_assoc])
    have hbc : ∀ c (hc : c ∈ C), b c = σ ⟨c, hc⟩ := fun c hc => by
      have h1 : ((c : R) : R ⧸ C) = 1 := (QuotientGroup.eq_one_iff c).2 hc
      have : cu c = ⟨c, hc⟩ := Subtype.ext (by
        show (t (c : R ⧸ C))⁻¹ * c = c
        rw [h1, ht1, inv_one, one_mul])
      show σ (cu c) - E.f (t (c : R ⧸ C)) (cu c) = _
      rw [this, h1, ht1, (hn _).1, sub_zero]
    have hbmul : ∀ u c (hc : c ∈ C), b (u * c) = b u + b c - E.f u c := fun u c hc => by
      rw [hbc c hc]
      show σ (cu (u * c)) - E.f (t ((u * c : R) : R ⧸ C)) (cu (u * c)) =
        σ (cu u) - E.f (t (u : R ⧸ C)) (cu u) + σ ⟨c, hc⟩ - E.f u c
      rw [hcu u c hc, hσ, hcoset u c hc]
      have hu : t (u : R ⧸ C) * (cu u : R) = u := mul_inv_cancel_left _ _
      have h := hf (t (u : R ⧸ C)) (cu u) c
      rw [hu] at h
      simp only [Subgroup.coe_mul]
      rw [← sub_eq_zero] at h ⊢
      rw [← h]; abel
    -- Step 3: `f' = f - δb` vanishes on `R × C` and `C × R`, so it is constant on cosets
    let f' : R → R → D := fun u v => E.f u v - (b v - b (u * v) + b u)
    have hf' : ∀ q r s, f' q r + f' (q * r) s = f' r s + f' q (r * s) := fun q r s => by
      simp only [f']
      have h := hf q r s
      rw [mul_assoc]
      rw [← sub_eq_zero] at h ⊢
      rw [← h]; abel
    have hright : ∀ u, ∀ c ∈ C, f' u c = 0 := fun u c hc => by
      simp only [f']; rw [hbmul u c hc]; abel
    have hleft : ∀ u, ∀ c ∈ C, f' c u = 0 := fun u c hc => by
      simp only [f']
      rw [hC c hc u, ← sub_eq_zero.1 (hkap u c hc), hbmul u c hc]; abel
    have hconstR : ∀ u v, ∀ c ∈ C, f' u (v * c) = f' u v := fun u v c hc => by
      have h := hf' u v c
      rw [hright _ c hc, hright v c hc, add_zero, zero_add] at h
      exact h.symm
    have hconstL : ∀ u v, ∀ c ∈ C, f' (u * c) v = f' u v := fun u v c hc => by
      have h := hf' u c v
      rw [hright u c hc, hleft v c hc, zero_add, zero_add, hC c hc v, hconstR u v c hc] at h
      exact h
    have hconst : ∀ u u' v v' : R, (u : R ⧸ C) = u' → (v : R ⧸ C) = v' → f' u v = f' u' v' := by
      intro u u' v v' hu hv
      calc f' u v = f' (u * (u⁻¹ * u')) v := (hconstL u v _ (QuotientGroup.eq.1 hu)).symm
        _ = f' u' v := by rw [mul_inv_cancel_left]
        _ = f' u' (v * (v⁻¹ * v')) := (hconstR u' v _ (QuotientGroup.eq.1 hv)).symm
        _ = f' u' v' := by rw [mul_inv_cancel_left]
    refine ⟨fun x y => f' (t x) (t y), fun x y z => ?_, fun x => ⟨?_, ?_⟩, b, fun u v => ?_⟩
    · show f' (t x) (t y) + f' (t (x * y)) (t z) = f' (t y) (t z) + f' (t x) (t (y * z))
      rw [hconst (t (x * y)) (t x * t y) (t z) (t z) (by rw [QuotientGroup.mk_mul, ht, ht, ht]) rfl,
        hconst (t x) (t x) (t (y * z)) (t y * t z) rfl (by rw [QuotientGroup.mk_mul, ht, ht, ht])]
      exact hf' _ _ _
    · show f' (t 1) (t x) = 0
      rw [ht1]; exact hleft _ 1 C.one_mem
    · show f' (t x) (t 1) = 0
      rw [ht1]; exact hright _ 1 C.one_mem
    · show E.f u v = f' (t (u : R ⧸ C)) (t (v : R ⧸ C)) + (b v - b (u * v) + b u)
      rw [← hconst u (t (u : R ⧸ C)) v (t (v : R ⧸ C)) (ht u).symm (ht v).symm]
      simp only [f']; abel
  · -- `im(inf) ⊆ ker λ`
    rintro ⟨g, -, hgn, b, hb⟩
    have h1 : ∀ c ∈ C, ((c : R) : R ⧸ C) = 1 := fun c hc => (QuotientGroup.eq_one_iff c).2 hc
    refine ⟨fun u c hc => ?_, fun c hc => ?_⟩
    · rw [hb u c, hb c u, h1 c hc, (hgn _).1, (hgn _).2, hC c hc u]; abel
    · have : ∀ i, E.f (c ^ i) c = b c + (b (c ^ i) - b (c ^ (i + 1))) := fun i => by
        rw [hb, h1 c hc, (hgn _).2, pow_succ]; abel
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_prime_eq_zero, Finset.sum_range_sub', pow_zero, hCp c hc,
        sub_self, add_zero]

end GroupIso.GroupIsoSec
