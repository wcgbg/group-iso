import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.Levels
import GroupIso.GroupIsoSec.CentralFlag

/-!
# Degree two with trivial coefficients: the maps `κ` and `λ`

`group:degree-two` (the paragraph "Degree two" of the proof of `group:h2-transport`). Let `R` be
the table group, `M ⊴ R` characteristic (`CharL`), `M' = nextL M` the preimage of
`C = Ω_1(Z(R/M))`, and `f` a 2-cocycle constant on the cosets of `M` (`infl M`, a cocycle of
`R/M`). In the coordinates of the paper:

* `kapF f u c = f(u, c) - f(c, u)`, the commutator `[ũ, c̃]` (`group:degree-two`);
* `lamF f c = Σ_{i<p} f(c^i, c)`, the power `c̃^p` (`group:degree-two`).

Main results:

* `kapF_mul_left`, `kapF_mul_right`, `kapF_mem_left`, `kapF_mem_right`: `κ` is biadditive on
  `R × M'` and vanishes when an argument lies in `M`, so it factors through `V_{R/M} ⊗ C`
  (`group:degree-two`);
* `lamF_mul`, `lamF_mem`: on `ker κ`, `λ` is additive on `M'` and vanishes on `M`, so it is a map
  `C → D` (`group:degree-two`);
* `kapF_act`, `lamF_act`: both are equivariant under `Γ` (`group:degree-two`);
* `mem_lev0_next_of_lamF` (the claim `ker λ = im(inf)`, `group:degree-two`, through
  `h2_central_flag` applied to `R/M` and `C`): a cocycle of `R/M` with `κ = λ = 0` is, as a
  cochain on `R`, inflated from `R/M'` up to a coboundary;
* `kap_grade`, `lam_grade` (`group:degree-two`): the transporter identities. On the numerator,
  the term of the next level is detected by `κ` (respectively `λ`) modulo the image of the
  denominator, so that the grades `lev0 M / lev1 M M'` and `lev1 M M' / lev0 M'` of `W = N/P`
  are `κ(N ∩ infl M)/κ(P ∩ infl M)` and `λ(N ∩ X)/λ(P ∩ X)`, `X = infl M ∩ kapZero M'`
  (`mem_grade_iff`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg4

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable
  GroupIso.Layer Matrix GroupIso.GroupIsoSec.ExtGroup

/-! ### Definitions -/

section Defs

variable (I : CohomTransInst) (hQ : IsGroupTable I.base.Q)

/-- `κ_f(u, c) = f(u, c) - f(c, u)` (`group:degree-two`). -/
def kapF (f : I.Cochain hQ) (u c : TableGroup I.base.Q) : I.Vec := f (pr u c) - f (pr c u)

/-- `λ_f(c) = Σ_{i<p} f(c^i, c)` (`group:degree-two`). -/
noncomputable def lamF (f : I.Cochain hQ) (c : TableGroup I.base.Q) : I.Vec :=
  letI := hQ.group
  ∑ i ∈ Finset.range I.base.p, f (pr (c ^ i) c)

/-- `κ` as a linear map: the function `(u, c) ↦ κ_f(u, c)` for `c ∈ M'`, and `0` otherwise. -/
noncomputable def kapL (M' : List ℕ) :
    I.Cochain hQ →ₗ[ZMod I.base.p] (TableGroup I.base.Q → TableGroup I.base.Q → I.Vec) where
  toFun f u c := if c.1 ∈ M' then kapF I hQ f u c else 0
  map_add' f g := by
    funext u c
    simp only [kapF, Pi.add_apply]
    split_ifs <;> abel
  map_smul' a f := by
    funext u c
    show (if c.1 ∈ M' then kapF I hQ (a • f) u c else 0) =
      a • (if c.1 ∈ M' then kapF I hQ f u c else 0)
    split_ifs <;> simp [kapF, smul_sub]

/-- `λ` as a linear map: the function `c ↦ λ_f(c)` for `c ∈ M'`, and `0` otherwise. -/
noncomputable def lamL (M' : List ℕ) : I.Cochain hQ →ₗ[ZMod I.base.p] (TableGroup I.base.Q → I.Vec) where
  toFun f c := if c.1 ∈ M' then lamF I hQ f c else 0
  map_add' f g := by
    funext c
    simp only [lamF, Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> simp
  map_smul' a f := by
    funext c
    show (if c.1 ∈ M' then lamF I hQ (a • f) c else 0) = a • (if c.1 ∈ M' then lamF I hQ f c else 0)
    split_ifs <;> simp [lamF, Finset.smul_sum]

end Defs

/-! ### Cochains inflated from `R/M` -/

section Infl

variable {I : CohomTransInst} {hQ : IsGroupTable I.base.Q}

theorem infl_pr {M : List ℕ} {f : I.Cochain hQ} (hf : f ∈ infl I hQ M)
    {a a' b b' : TableGroup I.base.Q} (ha : (letI := hQ.group; a⁻¹ * a').1 ∈ M)
    (hb : (letI := hQ.group; b⁻¹ * b').1 ∈ M) : f (pr a b) = f (pr a' b') :=
  hf _ _ fun t => by
    simp only [pr]
    split_ifs
    · exact ha
    · exact hb

end Infl

/-! ### Cocycles of a quotient -/

section Generic

variable {G V : Type*} [Group G] [AddCommGroup V] {p : ℕ} [Module (ZMod p) V]
  (K : Subgroup G) [K.Normal] (F : G → G → V)
  (hF : ∀ a a' b b', a⁻¹ * a' ∈ K → b⁻¹ * b' ∈ K → F a b = F a' b')
  (hcoc : ∀ a b c, F b c - F (a * b) c + F a (b * c) - F a b = 0)

omit [AddCommGroup V] in
/-- An element of `nextSub p K` commutes with every element modulo `K`. -/
theorem comm_mem_of_nextSub {c : G} (hc : c ∈ nextSub p K) (s : G) :
    (s * c)⁻¹ * (c * s) ∈ K ∧ (c * s)⁻¹ * (s * c) ∈ K := by
  have h := (mem_nextSub.1 ((nextSub p K).inv_mem hc)).1 s⁻¹
  rw [commutatorElement_def] at h
  have h1 : (s * c)⁻¹ * (c * s) ∈ K := by convert h using 1; group
  refine ⟨h1, ?_⟩
  convert K.inv_mem h1 using 1
  group

include hcoc in
theorem F_one_right (a : G) : F a 1 = F 1 1 := by
  have := hcoc a 1 1
  rw [mul_one, mul_one, sub_add_cancel] at this
  exact (sub_eq_zero.1 this).symm

include hcoc in
theorem F_one_left (a : G) : F 1 a = F 1 1 := by
  have := hcoc 1 1 a
  rw [one_mul, one_mul, sub_self, zero_add] at this
  exact sub_eq_zero.1 this

include hF in
omit [AddCommGroup V] [K.Normal] in
theorem F_mk_out (a b : G) : F (QuotientGroup.mk (s := K) a).out (QuotientGroup.mk (s := K) b).out =
    F a b :=
  hF _ _ _ _ (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))
    (QuotientGroup.eq.1 (QuotientGroup.out_eq' _))

/-- The extension of `G/K` with trivial action and normalized cocycle `F(x̂, ŷ) - F(1, 1)`, for a
cocycle `F` of `G` constant on the cosets of `K`. -/
noncomputable def extOf : ExtData V (G ⧸ K) where
  θ := 1
  f x y := F x.out y.out - F 1 1
  cocycle x y z := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective z
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, F_mk_out K F hF, F_mk_out K F hF,
      F_mk_out K F hF, F_mk_out K F hF, MonoidHom.one_apply]
    show _ = (F b c - F 1 1) + (F a (b * c) - F 1 1)
    have h := hcoc a b c
    rw [← sub_eq_zero]
    calc _ = -(F b c - F (a * b) c + F a (b * c) - F a b) := by abel
      _ = 0 := by rw [h, neg_zero]
  norm x := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    have h1 : F (QuotientGroup.mk (s := K) 1).out (QuotientGroup.mk (s := K) a).out = F 1 1 := by
      rw [F_mk_out K F hF, F_one_left F hcoc]
    have h2 : F (QuotientGroup.mk (s := K) a).out (QuotientGroup.mk (s := K) 1).out = F 1 1 := by
      rw [F_mk_out K F hF, F_one_right F hcoc]
    exact ⟨by show F _ _ - F 1 1 = 0; rw [← QuotientGroup.mk_one, h1, sub_self],
      by show F _ _ - F 1 1 = 0; rw [← QuotientGroup.mk_one, h2, sub_self]⟩

theorem extOf_f (a b : G) : (extOf K F hF hcoc).f a b = F a b - F 1 1 := by
  show F _ _ - F 1 1 = _
  rw [F_mk_out K F hF]

theorem extOf_θ (q : G ⧸ K) (v : V) : (extOf K F hF hcoc).θ q v = v := rfl

/-- `λ` on `G`: `Σ_{i<p} F(c^i, c)`. -/
def lamG (p : ℕ) (F : G → G → V) (c : G) : V := ∑ i ∈ Finset.range p, F (c ^ i) c

variable [Fact p.Prime]

theorem extOf_pow {x : G} (hx : x ∈ nextSub p K) :
    mk (extOf K F hF hcoc) 0 (x : G ⧸ K) ^ p = mk (extOf K F hF hcoc) (lamG p F x) 1 := by
  have hxC : (x : G ⧸ K) ∈ omegaZ p (G ⧸ K) := hx
  rw [(h2_central_flag (p := p) (extOf K F hF hcoc) (extOf_θ K F hF hcoc) (omegaZ p (G ⧸ K))
    (fun c hc u => hc.1 u) (fun c hc => hc.2)).2.1 _ hxC]
  congr 1
  simp only [lamG]
  rw [Finset.sum_congr rfl fun i _ => by rw [← QuotientGroup.mk_pow, extOf_f],
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_prime_eq_zero, sub_zero]

theorem extOf_central (d : V) (z : ExtGroup (extOf K F hF hcoc)) :
    mk (extOf K F hF hcoc) d 1 * z = z * mk (extOf K F hF hcoc) d 1 := by
  ext
  · simp only [mul_fst, fst_mk, snd_mk, ((extOf K F hF hcoc).norm _).1,
      ((extOf K F hF hcoc).norm _).2, extOf_θ]
    abel
  · simp [mul_snd, snd_mk]

theorem extOf_pow_central (d : V) (n : ℕ) :
    mk (extOf K F hF hcoc) d 1 ^ n = mk (extOf K F hF hcoc) (n • d) 1 := by
  induction n with
  | zero => rw [pow_zero, zero_nsmul]; rfl
  | succ n ih =>
    rw [pow_succ, ih, mk_mul_mk, succ_nsmul, ((extOf K F hF hcoc).norm _).1, mul_one, extOf_θ,
      add_zero]

theorem extOf_mk_one_mul (a b : V) (x : G ⧸ K) :
    mk (extOf K F hF hcoc) a 1 * mk (extOf K F hF hcoc) b x = mk (extOf K F hF hcoc) (a + b) x := by
  rw [mk_mul_mk, ((extOf K F hF hcoc).norm _).1, one_mul, extOf_θ, add_zero]

include hF hcoc in
/-- **`λ` is additive** on the preimage of `Ω_1(Z(G/K))` when `κ = 0` (`group:degree-two`): in
the extension `E` of `G/K`, the preimage of `C` is abelian and `c̃^p = λ(c)`. -/
theorem lamG_mul (hk : ∀ u, ∀ c ∈ nextSub p K, F u c = F c u) {c c' : G}
    (hc : c ∈ nextSub p K) (hc' : c' ∈ nextSub p K) :
    lamG p F (c * c') = lamG p F c + lamG p F c' := by
  set E := extOf K F hF hcoc
  have hθ : ∀ q v, E.θ q v = v := extOf_θ K F hF hcoc
  have hcomm : mk E 0 (c' : G ⧸ K) * mk E 0 (c : G ⧸ K) =
      mk E 0 (c : G ⧸ K) * mk E 0 (c' : G ⧸ K) := by
    have hxC : (c : G ⧸ K) ∈ omegaZ p (G ⧸ K) := hc
    rw [(h2_central_flag (p := p) E hθ (omegaZ p (G ⧸ K))
      (fun c hc u => hc.1 u) (fun c hc => hc.2)).1 (c' : G ⧸ K) _ hxC]
    have hz : E.f (c' : G ⧸ K) (c : G ⧸ K) - E.f (c : G ⧸ K) (c' : G ⧸ K) = 0 := by
      rw [extOf_f, extOf_f, hk c' c hc]
      abel
    rw [hz]
    ext
    · simp only [mul_fst, fst_mk, snd_mk, (E.norm _).1, hθ]
      abel
    · simp [mul_snd, snd_mk]
  have hprod : mk E 0 (c : G ⧸ K) * mk E 0 (c' : G ⧸ K) =
      mk E (E.f (c : G ⧸ K) (c' : G ⧸ K)) 1 * mk E 0 ((c * c' : G) : G ⧸ K) := by
    rw [mk_mul_mk, extOf_mk_one_mul, QuotientGroup.mk_mul, hθ, zero_add, zero_add, add_zero]
  have hL : (mk E 0 (c : G ⧸ K) * mk E 0 (c' : G ⧸ K)) ^ p =
      mk E (lamG p F (c * c')) 1 := by
    rw [hprod, (show Commute (mk E (E.f (c : G ⧸ K) (c' : G ⧸ K)) 1)
        (mk E 0 ((c * c' : G) : G ⧸ K)) from extOf_central K F hF hcoc _ _).mul_pow,
      extOf_pow_central, extOf_pow K F hF hcoc (Subgroup.mul_mem _ hc hc'), nsmul_prime_eq_zero,
      extOf_mk_one_mul, zero_add]
  have hR : mk E 0 (c : G ⧸ K) ^ p * mk E 0 (c' : G ⧸ K) ^ p =
      mk E (lamG p F c + lamG p F c') 1 := by
    rw [extOf_pow K F hF hcoc hc, extOf_pow K F hF hcoc hc', extOf_mk_one_mul]
  have h1 := Commute.mul_pow (show Commute (mk E 0 (c : G ⧸ K)) (mk E 0 (c' : G ⧸ K)) from
    hcomm.symm) p
  rw [hL, hR] at h1
  exact congrArg ExtGroup.fst h1

include hF hcoc in
/-- **`ker λ = im(inf)`** (`group:degree-two`), for a cocycle `F` of `G` constant on the cosets
of `K`, through `h2_central_flag` applied to `G/K` and `C = Ω_1(Z(G/K))`: if `κ = 0` and `λ = 0`
on the preimage `K'` of `C`, then `F(u, v) = F(1, 1) + g(u, v) + (b(v) - b(uv) + b(u))` with `g`
constant on the cosets of `K'`. -/
theorem lamG_ker (hk : ∀ u, ∀ c ∈ nextSub p K, F u c = F c u)
    (hl : ∀ c ∈ nextSub p K, lamG p F c = 0) :
    ∃ g : G → G → V, (∀ a a' b b', a⁻¹ * a' ∈ nextSub p K → b⁻¹ * b' ∈ nextSub p K →
      g a b = g a' b') ∧ ∃ b : G → V, ∀ u v, F u v = F 1 1 + g u v + (b v - b (u * v) + b u) := by
  set E := extOf K F hF hcoc
  set C := omegaZ p (G ⧸ K)
  have hflag := (h2_central_flag (p := p) E (extOf_θ K F hF hcoc) C (fun c hc u => hc.1 u)
    (fun c hc => hc.2)).2.2
  have hkap : ∀ u, ∀ c ∈ C, E.f u c - E.f c u = 0 := by
    intro u c hc
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective u
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    rw [extOf_f, extOf_f, hk a x hc, sub_self]
  have hlam : ∀ c ∈ C, ∑ i ∈ Finset.range p, E.f (c ^ i) c = 0 := by
    intro c hc
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    have := hl x hc
    simp only [lamG] at this
    rw [Finset.sum_congr rfl fun i _ => by rw [← QuotientGroup.mk_pow, extOf_f],
      Finset.sum_sub_distrib, this, Finset.sum_const, Finset.card_range, nsmul_prime_eq_zero,
      sub_zero]
  obtain ⟨g', -, -, b', hb'⟩ := hflag.1 ⟨hkap, hlam⟩
  refine ⟨fun a b => g' ((a : G ⧸ K) : (G ⧸ K) ⧸ C) ((b : G ⧸ K) : (G ⧸ K) ⧸ C),
    fun a a' b b' ha hb => ?_, fun u => b' (u : G ⧸ K), fun u v => ?_⟩
  · have e1 : ((a : G ⧸ K) : (G ⧸ K) ⧸ C) = ((a' : G ⧸ K) : (G ⧸ K) ⧸ C) := by
      rw [QuotientGroup.eq]
      show ((a⁻¹ * a' : G) : G ⧸ K) ∈ C
      exact ha
    have e2 : ((b : G ⧸ K) : (G ⧸ K) ⧸ C) = ((b' : G ⧸ K) : (G ⧸ K) ⧸ C) := by
      rw [QuotientGroup.eq]
      show ((b⁻¹ * b' : G) : G ⧸ K) ∈ C
      exact hb
    simp only [e1, e2]
  · have := hb' (u : G ⧸ K) (v : G ⧸ K)
    rw [extOf_f, ← QuotientGroup.mk_mul] at this
    beta_reduce
    rw [add_assoc, ← this, add_sub_cancel]

end Generic

section Maps

variable {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β)
  {M : List ℕ} (hM : CharL I.base.Q M)

/-! ### Equivariance -/

omit hI in
/-- **`κ` is equivariant** (`group:degree-two`). -/
theorem kapF_act (g : I.base.Γ) (f : I.Cochain hQ) (u c : TableGroup I.base.Q) :
    kapF I hQ (I.act hQ α β g f) u c =
      I.LΓ α g *ᵥ kapF I hQ f ((β g)⁻¹ u) ((β g)⁻¹ c) := by
  simp only [kapF, CohomTransInst.act, map_pr, Matrix.mulVec_sub]

omit hI in
/-- **`λ` is equivariant** (`group:degree-two`). -/
theorem lamF_act (g : I.base.Γ) (f : I.Cochain hQ) (c : TableGroup I.base.Q) :
    lamF I hQ (I.act hQ α β g f) c = I.LΓ α g *ᵥ lamF I hQ f ((β g)⁻¹ c) := by
  let _ := hQ.group
  simp only [lamF, CohomTransInst.act, map_pr, map_pow, Matrix.mulVec_sum]

include hI hj htriv hA hM

/-! ### `κ` is biadditive -/

/-- `κ` is additive in its first argument, for `c ∈ M'` (`group:degree-two`). -/
theorem kapF_mul_left {f : I.Cochain hQ} (hf : f ∈ infl I hQ M) (hc : f ∈ cocyc I hQ ρ)
    (u v : TableGroup I.base.Q) {c : TableGroup I.base.Q}
    (hcM : c.1 ∈ nextL I.base.Q I.base.p M) :
    (letI := hQ.group; kapF I hQ f (u * v) c = kapF I hQ f u c + kapF I hQ f v c) := by
  let _ := hQ.group
  obtain ⟨K, hK, -, rfl⟩ := hM hQ
  rw [nextL_eq hQ _ K rfl, val_mem_subList] at hcM
  have hcomm : ∀ s : TableGroup I.base.Q,
      ((s * c)⁻¹ * (c * s)).1 ∈ subList (K : Set (TableGroup I.base.Q)) := fun s =>
    val_mem_subList.2 (comm_mem_of_nextSub K hcM s).1
  have hone : ∀ x : TableGroup I.base.Q, (x⁻¹ * x).1 ∈ subList (K : Set (TableGroup I.base.Q)) := fun x => by
    rw [inv_mul_cancel, val_mem_subList]; exact K.one_mem
  have h := (mem_cocyc_iff hI hj htriv hA).1 hc
  have e1 := h u v c
  have e2 := h u c v
  have e3 := h c u v
  have hA1 : f (pr u (v * c)) = f (pr u (c * v)) := infl_pr hf (hone u) (hcomm v)
  have hB1 : f (pr (u * c) v) = f (pr (c * u) v) := infl_pr hf (hcomm u) (hone v)
  simp only [kapF]
  rw [hA1] at e1
  rw [hB1] at e2
  rw [← sub_eq_zero]
  have key : f (pr (u * v) c) - f (pr c (u * v)) -
      (f (pr u c) - f (pr c u) + (f (pr v c) - f (pr c v))) =
      -(f (pr v c) - f (pr (u * v) c) + f (pr u (c * v)) - f (pr u v)) +
        (f (pr c v) - f (pr (c * u) v) + f (pr u (c * v)) - f (pr u c)) -
        (f (pr u v) - f (pr (c * u) v) + f (pr c (u * v)) - f (pr c u)) := by abel
  rw [key, e1, e2, e3]
  simp

/-- `κ` is additive in its second argument on `M'` (`group:degree-two`). -/
theorem kapF_mul_right {f : I.Cochain hQ} (hf : f ∈ infl I hQ M) (hc : f ∈ cocyc I hQ ρ)
    (u : TableGroup I.base.Q) {c c' : TableGroup I.base.Q}
    (hcM : c.1 ∈ nextL I.base.Q I.base.p M) (hcM' : c'.1 ∈ nextL I.base.Q I.base.p M) :
    (letI := hQ.group; kapF I hQ f u (c * c') = kapF I hQ f u c + kapF I hQ f u c') := by
  let _ := hQ.group
  obtain ⟨K, hK, -, rfl⟩ := hM hQ
  rw [nextL_eq hQ _ K rfl, val_mem_subList] at hcM hcM'
  have hcomm : ∀ (x s : TableGroup I.base.Q), x ∈ nextSub I.base.p K →
      ((s * x)⁻¹ * (x * s)).1 ∈ subList (K : Set (TableGroup I.base.Q)) := fun x s hx =>
    val_mem_subList.2 (comm_mem_of_nextSub K hx s).1
  have hone : ∀ x : TableGroup I.base.Q, (x⁻¹ * x).1 ∈ subList (K : Set (TableGroup I.base.Q)) := fun x => by
    rw [inv_mul_cancel, val_mem_subList]; exact K.one_mem
  have h := (mem_cocyc_iff hI hj htriv hA).1 hc
  have e1 := h u c c'
  have e2 := h c c' u
  have e3 := h c u c'
  -- `u c ~ c u` and `c' u ~ u c'`
  have hB : f (pr (u * c) c') = f (pr (c * u) c') := infl_pr hf (hcomm c u hcM) (hone c')
  have hA' : f (pr c (c' * u)) = f (pr c (u * c')) :=
    infl_pr hf (hone c) (val_mem_subList.2 (comm_mem_of_nextSub K hcM' u).2)
  simp only [kapF]
  rw [hB] at e1
  rw [hA'] at e2
  rw [← sub_eq_zero]
  have key : f (pr u (c * c')) - f (pr (c * c') u) -
      (f (pr u c) - f (pr c u) + (f (pr u c') - f (pr c' u))) =
      (f (pr c c') - f (pr (c * u) c') + f (pr u (c * c')) - f (pr u c)) +
        (f (pr c' u) - f (pr (c * c') u) + f (pr c (u * c')) - f (pr c c')) -
        (f (pr u c') - f (pr (c * u) c') + f (pr c (u * c')) - f (pr c u)) := by abel
  rw [key, e1, e2, e3]
  simp

/-- `κ` vanishes when its first argument lies in `M`. -/
theorem kapF_mem_left {f : I.Cochain hQ} (hf : f ∈ infl I hQ M) (hc : f ∈ cocyc I hQ ρ)
    {m : TableGroup I.base.Q} (hm : m.1 ∈ M) (c : TableGroup I.base.Q) :
    kapF I hQ f m c = 0 := by
  let _ := hQ.group
  obtain ⟨K, hK, -, rfl⟩ := hM hQ
  rw [val_mem_subList] at hm
  have hone : ∀ x : TableGroup I.base.Q, (x⁻¹ * x).1 ∈ subList (K : Set (TableGroup I.base.Q)) := fun x => by
    rw [inv_mul_cancel, val_mem_subList]; exact K.one_mem
  have hm1 : (m⁻¹ * 1).1 ∈ subList (K : Set (TableGroup I.base.Q)) := by
    rw [mul_one, val_mem_subList]; exact K.inv_mem hm
  obtain ⟨h1, h2⟩ := cocyc_eq_of_one hI hj htriv hA hc c
  rw [kapF, infl_pr hf hm1 (hone c), infl_pr hf (hone c) hm1, h1, h2, sub_self]

/-- `κ` vanishes when its second argument lies in `M`. -/
theorem kapF_mem_right {f : I.Cochain hQ} (hf : f ∈ infl I hQ M) (hc : f ∈ cocyc I hQ ρ)
    (u : TableGroup I.base.Q) {m : TableGroup I.base.Q} (hm : m.1 ∈ M) :
    kapF I hQ f u m = 0 := by
  have := kapF_mem_left hI hj htriv hA hM hf hc hm u
  rw [kapF] at this ⊢
  rw [← neg_sub, this, neg_zero]

/-! ### `λ` is additive -/

/-- **`λ` is additive on `M'`** on `ker κ` (`group:degree-two`), by `lamG_mul`. -/
theorem lamF_mul {f : I.Cochain hQ} (hf : f ∈ infl I hQ M)
    (hk : f ∈ kapZero I hQ (nextL I.base.Q I.base.p M)) (hc : f ∈ cocyc I hQ ρ)
    {c c' : TableGroup I.base.Q} (hcM : c.1 ∈ nextL I.base.Q I.base.p M)
    (hcM' : c'.1 ∈ nextL I.base.Q I.base.p M) :
    (letI := hQ.group; lamF I hQ f (c * c') = lamF I hQ f c + lamF I hQ f c') := by
  let _ := hQ.group
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  obtain ⟨K, hK, -, rfl⟩ := hM hQ
  have hnext := nextL_eq hQ I.base.p K rfl
  rw [hnext] at hk hcM hcM'
  rw [val_mem_subList] at hcM hcM'
  exact lamG_mul K (fun a b => f (pr a b))
    (fun a a' b b' ha hb => infl_pr hf (val_mem_subList.2 ha) (val_mem_subList.2 hb))
    ((mem_cocyc_iff hI hj htriv hA).1 hc) (fun u c hc => hk u c (val_mem_subList.2 hc)) hcM hcM'

omit hI hj htriv hA in
/-- `λ` vanishes on `M`. -/
theorem lamF_mem {f : I.Cochain hQ} (hf : f ∈ infl I hQ M) {m : TableGroup I.base.Q} (hm : m.1 ∈ M) : lamF I hQ f m = 0 := by
  let _ := hQ.group
  obtain ⟨K, hK, -, rfl⟩ := hM hQ
  rw [val_mem_subList] at hm
  have hmem : ∀ i, ((m ^ i)⁻¹ * 1).1 ∈ subList (K : Set (TableGroup I.base.Q)) := fun i => by
    rw [mul_one, val_mem_subList]; exact K.inv_mem (K.pow_mem hm i)
  have hm1 : (m⁻¹ * 1).1 ∈ subList (K : Set (TableGroup I.base.Q)) := by
    rw [mul_one, val_mem_subList]; exact K.inv_mem hm
  simp only [lamF]
  rw [Finset.sum_congr rfl fun i _ => infl_pr hf (hmem i) hm1, Finset.sum_const,
    Finset.card_range, nsmul_prime_eq_zero]

/-- **`ker λ = im(inf)`** (`group:degree-two`), at the level of cochains: a cocycle inflated from
`R/M` with `κ = 0` and `λ = 0` lies in `lev0 M' = infl M' + T`, `M' = nextL M`. By `lamG_ker`
(`h2_central_flag` applied to `R/M` and `C`), `f(u, v) = f(1, 1) + g(u, v) + (δb)(u, v)` with `g`
inflated from `R/M'`; the constant `f(1, 1)` is a coboundary. -/
theorem mem_lev0_next_of_lamF {f : I.Cochain hQ} (hf : f ∈ infl I hQ M)
    (hk : f ∈ kapZero I hQ (nextL I.base.Q I.base.p M)) (hc : f ∈ cocyc I hQ ρ)
    (hl : ∀ c : TableGroup I.base.Q, c.1 ∈ nextL I.base.Q I.base.p M → lamF I hQ f c = 0) :
    f ∈ lev0 I hQ ρ (nextL I.base.Q I.base.p M) := by
  let _ := hQ.group
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  obtain ⟨K, hK, -, rfl⟩ := hM hQ
  have hnext := nextL_eq hQ I.base.p K rfl
  rw [hnext] at hk hl ⊢
  obtain ⟨g, hg, b, hb⟩ := lamG_ker K (fun a b => f (pr a b))
    (fun a a' b b' ha hb => infl_pr hf (val_mem_subList.2 ha) (val_mem_subList.2 hb))
    ((mem_cocyc_iff hI hj htriv hA).1 hc) (fun u c hc => hk u c (val_mem_subList.2 hc))
    (fun c hc => hl c (val_mem_subList.2 hc))
  -- the three parts
  let i : I.Cochain hQ := fun q => g (q ⟨0, by omega⟩) (q ⟨1, by omega⟩)
  let c0 : I.Cochain hQ := fun _ => f (pr 1 1)
  let t : I.Cochain hQ := fun q =>
    b (q ⟨1, by omega⟩) - b (q ⟨0, by omega⟩ * q ⟨1, by omega⟩) + b (q ⟨0, by omega⟩)
  have hsplit : f = c0 + i + t := by
    funext q
    have h := hb (q ⟨0, by omega⟩) (q ⟨1, by omega⟩)
    beta_reduce at h
    rw [← pr_eta hj q] at h
    rw [h]
    rfl
  have hi : i ∈ infl I hQ (subList (nextSub I.base.p K : Set (TableGroup I.base.Q))) := by
    intro q q' h
    exact hg _ _ _ _ (val_mem_subList.1 (h _)) (val_mem_subList.1 (h _))
  have hc0 : c0 ∈ I.Trivial hQ ρ := const_mem_trivial hI hj htriv hA fun _ _ => rfl
  have ht : t ∈ I.Trivial hQ ρ := by
    refine Submodule.subset_span (Or.inl ⟨1, by omega, fun r => b (r 0),
      fun _ => by rw [NBsp_eq_top hI hj]; trivial, fun q => ?_⟩)
    simp only [CohomTransInst.δ]
    rw [pr_eta hj q, cobdry_one _ rfl _ (by omega)]
    simp only [LinearMap.toAddMonoidHom_coe, Matrix.toLin'_apply]
    rw [LQ_triv hI hj htriv hA]
    simp only [t, pr]
    simp
  rw [hsplit, lev0, add_comm c0, add_assoc]
  exact add_mem (Submodule.mem_sup_left hi) (Submodule.mem_sup_right (add_mem hc0 ht))

omit hI hj htriv hA in
/-- Cocycles inflated from `R/M'` have `λ = 0` (`group:degree-two`: an inflated extension
contains a central copy of `C`). -/
theorem lamF_eq_zero_of_infl {f : I.Cochain hQ}
    (hf : f ∈ infl I hQ (nextL I.base.Q I.base.p M)) {c : TableGroup I.base.Q} (hcM : c.1 ∈ nextL I.base.Q I.base.p M) :
    lamF I hQ f c = 0 :=
  lamF_mem (charL_nextL _ hM) hf hcM

/-! ### The transporter identities -/

omit hI hj htriv hA hM in
/-- The coboundaries lie in `N` and in `P`: `(N ∩ (X + T)) + P = (N ∩ X) + P`. -/
theorem lvU_sup_trivial (X : Submodule (ZMod I.base.p) (I.Cochain hQ)) :
    lvU I hQ ρ (X ⊔ I.Trivial hQ ρ) = (I.Nsp hQ ρ ⊓ X) ⊔ I.Psp hQ ρ := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le_sup_right (inf_le_inf_left _ le_sup_left) _)
  rintro f ⟨hfN, hf⟩
  obtain ⟨x, hx, t, ht, rfl⟩ := Submodule.mem_sup.1 hf
  have htN : t ∈ I.Nsp hQ ρ := Submodule.mem_sup_right ht
  have hxN : x ∈ I.Nsp hQ ρ := by simpa using sub_mem hfN htN
  exact Submodule.mem_sup.2 ⟨x, ⟨hxN, hx⟩, t, Submodule.mem_sup_right ht, rfl⟩

omit hI hj htriv hA hM in
theorem ker_kapL (M' : List ℕ) (f : I.Cochain hQ) :
    kapL I hQ M' f = 0 ↔ f ∈ kapZero I hQ M' := by
  constructor
  · intro h u c hc
    have := congrFun (congrFun h u) c
    simp only [kapL, LinearMap.coe_mk, AddHom.coe_mk, hc, ↓reduceIte, Pi.zero_apply,
      kapF] at this
    exact sub_eq_zero.1 this
  · intro h
    funext u c
    simp only [kapL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, kapF]
    split_ifs with hc
    · rw [h u c hc, sub_self]
    · rfl

omit hI hj htriv hA hM in
/-- **The transporter identity through `κ`** (`group:degree-two`): for `f ∈ N` inflated from
`R/M`, `f` lies in the term `lvU (lev1 M M')` exactly when `κ_f` lies in the image under `κ` of
`P ∩ infl M`. So the grade `lev0 M / lev1 M M'` of `W = N/P` is `κ(N ∩ infl M)/κ(P ∩ infl M)`. -/
theorem kap_grade (hPN : I.Psp hQ ρ ≤ I.Nsp hQ ρ) (M' : List ℕ) {f : I.Cochain hQ}
    (hfN : f ∈ I.Nsp hQ ρ) (hfX : f ∈ infl I hQ M) :
    f ∈ lvU I hQ ρ (lev1 I hQ ρ M M') ↔
      kapL I hQ M' f ∈ (I.Psp hQ ρ ⊓ infl I hQ M).map (kapL I hQ M') := by
  set X := infl I hQ M
  set φ := X.subtype
  set lam := kapL I hQ M' ∘ₗ φ
  have hker : (LinearMap.ker lam).map φ = X ⊓ kapZero I hQ M' := by
    ext g
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.2, (ker_kapL M' _).1 hx⟩
    · rintro ⟨hgX, hgK⟩
      exact ⟨⟨g, hgX⟩, (ker_kapL M' g).2 hgK, rfl⟩
  have himg : ((I.Psp hQ ρ).comap φ).map lam = (I.Psp hQ ρ ⊓ X).map (kapL I hQ M') := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, x.2⟩, rfl⟩
    · rintro ⟨y, ⟨hyP, hyX⟩, rfl⟩
      exact ⟨⟨y, hyX⟩, hyP, rfl⟩
  have key := mem_grade_iff φ lam hPN (u := ⟨f, hfX⟩) hfN
  rw [hker, himg] at key
  rw [lev1, lvU_sup_trivial]
  exact key

/-- **The transporter identity through `λ`** (`group:degree-two`): for `f ∈ N` in
`X = infl M ∩ kapZero M'`, `M' = nextL M`, `f` lies in the term `lvU (lev0 M')` exactly when `λ_f`
lies in the image under `λ` of `P ∩ X`. So the grade `lev1 M M' / lev0 M'` of `W = N/P` is
`λ(N ∩ X)/λ(P ∩ X)`. The kernel of `λ` on the numerator is the image of `H^2(R/M', D)`
(`mem_lev0_next_of_lamF`, `lamF_eq_zero_of_infl`). -/
theorem lam_grade {f : I.Cochain hQ} (hfN : f ∈ I.Nsp hQ ρ)
    (hfX : f ∈ infl I hQ M ⊓ kapZero I hQ (nextL I.base.Q I.base.p M)) :
    f ∈ lvU I hQ ρ (lev0 I hQ ρ (nextL I.base.Q I.base.p M)) ↔
      lamL I hQ (nextL I.base.Q I.base.p M) f ∈
        (I.Psp hQ ρ ⊓ (infl I hQ M ⊓ kapZero I hQ (nextL I.base.Q I.base.p M))).map
          (lamL I hQ (nextL I.base.Q I.base.p M)) := by
  set M' := nextL I.base.Q I.base.p M
  set X := infl I hQ M ⊓ kapZero I hQ M'
  set φ := X.subtype
  set lam := lamL I hQ M' ∘ₗ φ
  have hPN := (hI.subquotient ρ α β hA).2.1
  have hlam0 : ∀ g : I.Cochain hQ, lamL I hQ M' g = 0 ↔ ∀ c : TableGroup I.base.Q, c.1 ∈ M' →
      lamF I hQ g c = 0 := by
    intro g
    constructor
    · intro h c hc
      have := congrFun h c
      simpa only [lamL, LinearMap.coe_mk, AddHom.coe_mk, hc, ↓reduceIte, Pi.zero_apply] using this
    · intro h
      funext c
      simp only [lamL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with hc
      · exact h c hc
      · rfl
  -- the term of `lev0 M'` on the numerator is the kernel of `λ`
  have hterm : lvU I hQ ρ (lev0 I hQ ρ M') =
      (I.Nsp hQ ρ ⊓ (LinearMap.ker lam).map φ) ⊔ I.Psp hQ ρ := by
    rw [lev0, lvU_sup_trivial]
    refine le_antisymm (sup_le_sup_right ?_ _) (sup_le ?_ le_sup_right)
    · rintro g ⟨hgN, hgI⟩
      have hgc := Nsp_le_cocyc hI hj htriv hA hgN
      have hgX : g ∈ X := ⟨infl_anti (fun z hz => mem_nextL_of_mem hQ _ hM hz) hgI,
        kapZero_of_infl hI hj htriv hA (charL_nextL _ hM) hgI hgc⟩
      refine ⟨hgN, ⟨g, hgX⟩, ?_, rfl⟩
      exact (hlam0 g).2 fun c hc => lamF_eq_zero_of_infl hM hgI hc
    · rintro _ ⟨hgN, ⟨g, hgX⟩, hg, rfl⟩
      have hgN' : g ∈ I.Nsp hQ ρ := hgN
      have hgc := Nsp_le_cocyc hI hj htriv hA hgN'
      have hmem := mem_lev0_next_of_lamF hI hj htriv hA hM hgX.1 hgX.2 hgc
        ((hlam0 g).1 hg)
      rw [lev0] at hmem
      obtain ⟨i, hi, t, ht, hit⟩ := Submodule.mem_sup.1 hmem
      have htN : t ∈ I.Nsp hQ ρ := Submodule.mem_sup_right ht
      have hiN : i ∈ I.Nsp hQ ρ := by
        have := sub_mem hgN' htN
        rwa [← hit, add_sub_cancel_right] at this
      show g ∈ _
      exact Submodule.mem_sup.2 ⟨i, ⟨hiN, hi⟩, t, Submodule.mem_sup_right ht, hit⟩
  have himg : ((I.Psp hQ ρ).comap φ).map lam = (I.Psp hQ ρ ⊓ X).map (lamL I hQ M') := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, ⟨hx, x.2⟩, rfl⟩
    · rintro ⟨y, ⟨hyP, hyX⟩, rfl⟩
      exact ⟨⟨y, hyX⟩, hyP, rfl⟩
  have key := mem_grade_iff φ lam hPN (u := ⟨f, hfX⟩) hfN
  rw [himg] at key
  rw [hterm]
  exact key

end Maps

end GroupIso.GroupIsoSec.CohomAlg4
