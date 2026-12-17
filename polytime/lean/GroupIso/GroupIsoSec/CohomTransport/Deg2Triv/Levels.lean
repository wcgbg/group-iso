import GroupIso.GroupIsoSec.CohomTransport.Deg2Triv.Cochains

/-!
# Degree two with trivial coefficients: the levels of the recursion

`group:degree-two` (the paragraph "Degree two" of the proof of `group:h2-transport`) and
`prelim:successive-equations` (`transport:successive`). For an instance of degree two over a `p`-group `R` with
trivial coefficients `D`, the recursion of the paper runs through the quotients
`R = R/M_0, R/M_1, …, R/M_k = 1` (`M_0 = 1`, `M_{i+1} = nextL M_i`, `Deg2Triv/Next.lean`). At the
quotient `R/M`, with `C = M'/M = Ω_1(Z(R/M))`, it uses the flag
`0 ≤ im(inf) ≤ ker κ ≤ H^2(R/M, D)` (`h2_central_flag`), and the bottom grade is the image of
`H^2(R/M', D)`. Pulled back to cochains on `R`, all these grades are grades of one decreasing
sequence of subspaces of `H^2(R, D)`, described at the cochain level:

* `infl M`: the cochains constant on the cosets of `M`, the inflations from `R/M`;
* `kapZero M'`: the cochains with `f(u, c) = f(c, u)` for `c ∈ M'`, the kernel of `κ` in
  normalized cocycle coordinates (`group:degree-two`);
* `lev0 M = infl M + T` (the image of `H^2(R/M, D)`, with `T` the coboundaries) and
  `lev1 M M' = (infl M ∩ kapZero M') + T` (the image of `ker κ`);
* `levS M st`: `lev0 M` for `st = false` and `lev1 M (nextL M)` for `st = true`;
* `lvU S = (N ∩ S) + P`: the preimage of the induced term of `W = N/P`;
* `TL S`: the transporter modulo that term, `{g ∈ Γ : ψ_g(x) - y ∈ lvU S}`.

Main results:

* `tl_init`: at `M = 1`, every element of `Γ` lies in the transporter modulo `lev0 1`;
* `tl_final`: when `M` lists all of `R`, `TL (lev0 M) = Trans_Γ(x, y)` (`H^2(1, D) = 0`);
* `lvU_lev0_next_le`, `lvU_lev1_le`: the levels decrease, `lev0 M' ≤ lev1 M M' ≤ lev0 M` on the
  numerator; the first inclusion holds because inflated cocycles from `R/M'` lie in `ker κ`;
* `lvU_act`: the terms are `Γ`-invariant, for `M` characteristic (`CharL`);
* `ch_sub_mem`: two lifts of the translations agree modulo `P`;
* `coset_level`: the coset equation of `group:restriction-sylow-subgroup` modulo any invariant term.
-/

namespace GroupIso.GroupIsoSec.CohomAlg4

open GroupIso.GroupIsoSec.CohomAlg GroupIso.GroupIsoSec.CohomAlg2 GroupIso.CayleyTable
  GroupIso.Layer Matrix

/-! ### Definitions -/

section Defs

variable (I : CohomTransInst) (hQ : IsGroupTable I.base.Q)
  (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)))
  (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))
  (β : I.base.Γ →* TableAut hQ) (ch : I.base.Γ → I.Cochain hQ)

/-- The cochains constant on the cosets of the listed subset `M`: the cochains inflated from
`R/M` when `M` lists a normal subgroup (`group:degree-two`). -/
def infl (M : List ℕ) : Submodule (ZMod I.base.p) (I.Cochain hQ) :=
  letI := hQ.group
  { carrier := {f | ∀ q q' : Fin I.j → TableGroup I.base.Q,
      (∀ t, ((q t)⁻¹ * q' t).1 ∈ M) → f q = f q'}
    add_mem' := fun {f g} hf hg q q' h => by
      simp only [Set.mem_ofPred_eq, Pi.add_apply] at hf hg ⊢
      rw [hf q q' h, hg q q' h]
    zero_mem' := fun _ _ _ => rfl
    smul_mem' := fun c f hf q q' h => by
      simp only [Set.mem_ofPred_eq, Pi.smul_apply] at hf ⊢
      rw [hf q q' h] }

/-- The cochains with `f(u, c) = f(c, u)` for `c ∈ M'`: in normalized cocycle coordinates, the
kernel of `κ` (`group:degree-two`). -/
def kapZero (M' : List ℕ) : Submodule (ZMod I.base.p) (I.Cochain hQ) where
  carrier := {f | ∀ u c : TableGroup I.base.Q, c.1 ∈ M' → f (pr u c) = f (pr c u)}
  add_mem' := fun {f g} hf hg u c hc => by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hf hg ⊢
    rw [hf u c hc, hg u c hc]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun a f hf u c hc => by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply] at hf ⊢
    rw [hf u c hc]

/-- The image of `H^2(R/M, D)`: inflated cochains plus coboundaries. -/
def lev0 (M : List ℕ) : Submodule (ZMod I.base.p) (I.Cochain hQ) :=
  infl I hQ M ⊔ I.Trivial hQ ρ

/-- The image of `ker κ ≤ H^2(R/M, D)`, for `C = M'/M`. -/
def lev1 (M M' : List ℕ) : Submodule (ZMod I.base.p) (I.Cochain hQ) :=
  (infl I hQ M ⊓ kapZero I hQ M') ⊔ I.Trivial hQ ρ

/-- The level of the stage `st` at `M`: `lev0 M` before the comparison through `κ`, and
`lev1 M (nextL M)` between the comparisons through `κ` and `λ`. -/
def levS (M : List ℕ) (st : Bool) : Submodule (ZMod I.base.p) (I.Cochain hQ) :=
  if st then lev1 I hQ ρ M (nextL I.base.Q I.base.p M) else lev0 I hQ ρ M

/-- The preimage `(N ∩ S) + P` of the term of `W = N/P` induced by `S`. -/
def lvU (S : Submodule (ZMod I.base.p) (I.Cochain hQ)) : Submodule (ZMod I.base.p) (I.Cochain hQ) :=
  (I.Nsp hQ ρ ⊓ S) ⊔ I.Psp hQ ρ

/-- The transporter modulo the term induced by `S`: `{g ∈ Γ : ψ_g(x) - y ∈ (N ∩ S) + P}`. -/
def TL (S : Submodule (ZMod I.base.p) (I.Cochain hQ)) : Set (Equiv.Perm (Fin I.base.m)) :=
  {σ | ∃ g : I.base.Γ, g.1 = σ ∧
    I.act hQ α β g (I.decCochain hQ I.x) + ch g - I.decCochain hQ I.y ∈ lvU I hQ ρ S}

/-- The transporter modulo the level of the stage `st` at `M`. -/
def TLs (M : List ℕ) (st : Bool) : Set (Equiv.Perm (Fin I.base.m)) :=
  TL I hQ ρ α β ch (levS I hQ ρ M st)

end Defs

/-- Every element of `Γ` lies in the transporter modulo the level of the stage `st` at `M`, for
all action data and lifts of the translations. -/
def Full (I : CohomTransInst) (M : List ℕ) (st : Bool) : Prop :=
  ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch, I.CocycleOK hQ ρ α β ch →
    ∀ g ∈ I.base.Γ, g ∈ TLs I hQ ρ α β ch M st

/-- `out` is a complete answer for the transporter modulo the level of the stage `st` at `M`. -/
def LSpec (I : CohomTransInst) (M : List ℕ) (st : Bool) (out : TransOut) : Prop :=
  ∀ (hQ : IsGroupTable I.base.Q) ρ α β, I.ActionsOK hQ ρ α β → ∀ ch, I.CocycleOK hQ ρ α β ch →
    TransOutSpec I.base.Γ (TLs I hQ ρ α β ch M st) out

/-! ### The first and the last level -/

section Ends

variable {I : CohomTransInst} (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} {ch : I.base.Γ → I.Cochain hQ}

theorem P_le_lvU (S : Submodule (ZMod I.base.p) (I.Cochain hQ)) :
    I.Psp hQ ρ ≤ lvU I hQ ρ S := le_sup_right

/-- At `M = 1` every cochain is inflated. -/
theorem infl_initL : infl I hQ (initL I.base.Q) = ⊤ := by
  let _ := hQ.group
  refine eq_top_iff.2 fun f _ q q' h => congrArg f (funext fun t => ?_)
  have := h t
  rw [initL_eq hQ, val_mem_subList, SetLike.mem_coe, Subgroup.mem_bot, inv_mul_eq_one] at this
  exact this

include hI in
/-- **The first level** (`group:degree-two`, at `R/M = R`): every element of `Γ` lies in the
transporter modulo `lev0 1`, since `N ≤ lvU (lev0 1)`. -/
theorem tl_init (hA : I.ActionsOK hQ ρ α β) (hch : I.CocycleOK hQ ρ α β ch) (g : I.base.Γ) :
    g.1 ∈ TL I hQ ρ α β ch (lev0 I hQ ρ (initL I.base.Q)) := by
  obtain ⟨-, -, hN, -, -, hx, hy⟩ := hI.subquotient ρ α β hA
  refine ⟨g, rfl, Submodule.mem_sup_left ⟨?_, ?_⟩⟩
  · exact sub_mem (add_mem (hN g _ hx) (hch.1 g)) hy
  · rw [lev0, infl_initL]
    exact Submodule.mem_sup_left Submodule.mem_top

variable (hj : I.j = 2)
include hI hj

/-- When `M` lists all of `R`, the inflated cochains are constant, hence coboundaries:
`H^2(1, D) = 0`. -/
theorem infl_le_trivial (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) {M : List ℕ}
    (hM : ∀ x : TableGroup I.base.Q, x.1 ∈ M) : infl I hQ M ≤ I.Trivial hQ ρ :=
  fun _ hf => const_mem_trivial hI hj htriv hA fun q q' => hf q q' fun _ => hM _

/-- **The last level** (`group:degree-two`: "At `R = 1` the cohomology is zero"): when `M` lists all
of `R`, the transporter modulo `lev0 M` is `Trans_Γ(x, y)`. -/
theorem tl_final (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) {M : List ℕ}
    (hM : ∀ x : TableGroup I.base.Q, x.1 ∈ M) :
    TL I hQ ρ α β ch (lev0 I hQ ρ M) = I.Trans hQ ρ α β ch := by
  have h : lvU I hQ ρ (lev0 I hQ ρ M) = I.Psp hQ ρ := by
    refine le_antisymm (sup_le ?_ le_rfl) le_sup_right
    refine inf_le_right.trans (sup_le ?_ le_sup_right)
    exact (infl_le_trivial hI hj htriv hA hM).trans le_sup_right
  simp only [TL, h, CohomTransInst.Trans]

end Ends

/-! ### The levels decrease -/

section Mono

variable {I : CohomTransInst} (hI : I.Valid) (hj : I.j = 2) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ} {ch : I.base.Γ → I.Cochain hQ}

/-- Inflation from a smaller quotient: `M ⊆ M'` gives `infl M' ≤ infl M`. -/
theorem infl_anti {M M' : List ℕ} (h : ∀ z ∈ M, z ∈ M') : infl I hQ M' ≤ infl I hQ M :=
  fun _ hf q q' hqq => hf q q' fun t => h _ (hqq t)

/-- `lev1 M M' ≤ lev0 M`. -/
theorem lev1_le (M M' : List ℕ) : lev1 I hQ ρ M M' ≤ lev0 I hQ ρ M :=
  sup_le_sup_right inf_le_left _

include hI hj

/-- **Inflated cocycles lie in `ker κ`** (`group:degree-two`: an inflated extension contains a
central copy of `C`): a cocycle constant on the cosets of `M'` satisfies `f(u, c) = f(u, 1) =
f(1, 1) = f(1, u) = f(c, u)` for `c ∈ M'`. -/
theorem kapZero_of_infl (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) {M' : List ℕ}
    (hM' : CharL I.base.Q M') {f : I.Cochain hQ} (hf : f ∈ infl I hQ M')
    (hc : f ∈ cocyc I hQ ρ) : f ∈ kapZero I hQ M' := by
  let _ := hQ.group
  obtain ⟨K, -, -, rfl⟩ := hM' hQ
  intro u c hc'
  rw [val_mem_subList] at hc'
  obtain ⟨h1, h2⟩ := cocyc_eq_of_one hI hj htriv hA hc u
  have e1 : f (pr u c) = f (pr u 1) := hf _ _ fun t => by
    rw [val_mem_subList]
    simp only [pr]
    split_ifs
    · rw [inv_mul_cancel]; exact K.one_mem
    · rw [mul_one]; exact K.inv_mem hc'
  have e2 : f (pr c u) = f (pr 1 u) := hf _ _ fun t => by
    rw [val_mem_subList]
    simp only [pr]
    split_ifs
    · rw [mul_one]; exact K.inv_mem hc'
    · rw [inv_mul_cancel]; exact K.one_mem
  rw [e1, e2, h1, h2]

/-- **The bottom grade lies below `ker κ`**: on the numerator, `lev0 M' ≤ lev1 M M'` for
`M' = nextL M`. A cocycle `i + t` with `i` inflated from `R/M'` and `t` a coboundary has `i` a
cocycle (`δ ∘ δ = 0`), so `i` is inflated from `R/M` and lies in `ker κ`. -/
theorem nsp_inf_lev0_le (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) {M : List ℕ}
    (hM : CharL I.base.Q M) :
    I.Nsp hQ ρ ⊓ lev0 I hQ ρ (nextL I.base.Q I.base.p M) ≤
      lev1 I hQ ρ M (nextL I.base.Q I.base.p M) := by
  rintro f ⟨hfN, hf⟩
  obtain ⟨i, hi, t, ht, rfl⟩ := Submodule.mem_sup.1 hf
  have hic : i ∈ cocyc I hQ ρ := by
    have h1 := Nsp_le_cocyc hI hj htriv hA hfN
    have h2 := trivial_le_cocyc hI hj htriv hA ht
    have := sub_mem h1 h2
    rwa [add_sub_cancel_right] at this
  refine Submodule.mem_sup.2 ⟨i, ⟨infl_anti (fun z hz => mem_nextL_of_mem hQ _ hM hz) hi,
    kapZero_of_infl hI hj htriv hA (charL_nextL _ hM) hi hic⟩, t, ht, rfl⟩

theorem lvU_lev0_next_le (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) {M : List ℕ}
    (hM : CharL I.base.Q M) :
    lvU I hQ ρ (lev0 I hQ ρ (nextL I.base.Q I.base.p M)) ≤
      lvU I hQ ρ (lev1 I hQ ρ M (nextL I.base.Q I.base.p M)) :=
  sup_le_sup_right (le_inf inf_le_left (nsp_inf_lev0_le hI hj htriv hA hM)) _

omit hI hj in
theorem lvU_lev1_le (M M' : List ℕ) :
    lvU I hQ ρ (lev1 I hQ ρ M M') ≤ lvU I hQ ρ (lev0 I hQ ρ M) :=
  sup_le_sup_right (inf_le_inf_left _ (lev1_le M M')) _

omit hI hj in
theorem TL_mono {S S' : Submodule (ZMod I.base.p) (I.Cochain hQ)}
    (h : lvU I hQ ρ S ≤ lvU I hQ ρ S') : TL I hQ ρ α β ch S ⊆ TL I hQ ρ α β ch S' := by
  rintro σ ⟨g, rfl, hg⟩
  exact ⟨g, rfl, h hg⟩

/-- **The levels decrease** along the stages: from `(M, false)` to `(M, true)` and from
`(M, true)` to `(nextL M, false)`. -/
theorem tls_next_subset (htriv : I.TrivialCoeff) (hA : I.ActionsOK hQ ρ α β) {M : List ℕ}
    (hM : CharL I.base.Q M) (st : Bool) :
    TLs I hQ ρ α β ch (if st then nextL I.base.Q I.base.p M else M) (!st) ⊆
      TLs I hQ ρ α β ch M st := by
  cases st with
  | false => exact TL_mono (lvU_lev1_le M _)
  | true => exact TL_mono (lvU_lev0_next_le hI hj htriv hA hM)

omit hI hj in
theorem TLs_subset (M : List ℕ) (st : Bool) : TLs I hQ ρ α β ch M st ⊆ I.base.Γ := by
  rintro σ ⟨g, rfl, -⟩
  exact g.2

end Mono

/-! ### Invariance -/

section Invariance

variable {I : CohomTransInst} (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}

theorem infl_act {M : List ℕ} (hM : CharL I.base.Q M) (g : I.base.Γ) {f : I.Cochain hQ}
    (hf : f ∈ infl I hQ M) : I.act hQ α β g f ∈ infl I hQ M := by
  let _ := hQ.group
  obtain ⟨K, -, hKφ, rfl⟩ := hM hQ
  intro q q' h
  show I.LΓ α g *ᵥ f (fun t => (β g)⁻¹ (q t)) = I.LΓ α g *ᵥ f (fun t => (β g)⁻¹ (q' t))
  congr 1
  refine hf _ _ fun t => ?_
  have := h t
  rw [val_mem_subList] at this ⊢
  rw [← map_inv, ← map_mul]
  exact (hKφ _ _).2 this

theorem kapZero_act {M' : List ℕ} (hM' : CharL I.base.Q M') (g : I.base.Γ) {f : I.Cochain hQ}
    (hf : f ∈ kapZero I hQ M') : I.act hQ α β g f ∈ kapZero I hQ M' := by
  let _ := hQ.group
  obtain ⟨K, -, hKφ, rfl⟩ := hM' hQ
  intro u c hc
  show I.LΓ α g *ᵥ f (fun t => (β g)⁻¹ ((pr u c : Fin I.j → TableGroup I.base.Q) t)) =
    I.LΓ α g *ᵥ f (fun t => (β g)⁻¹ ((pr c u : Fin I.j → TableGroup I.base.Q) t))
  rw [map_pr, map_pr]
  congr 1
  refine hf _ _ ?_
  rw [val_mem_subList] at hc ⊢
  exact (hKφ _ _).2 hc

include hI

theorem levS_act (hA : I.ActionsOK hQ ρ α β) {M : List ℕ} (hM : CharL I.base.Q M) (st : Bool)
    (g : I.base.Γ) {f : I.Cochain hQ} (hf : f ∈ levS I hQ ρ M st) :
    I.act hQ α β g f ∈ levS I hQ ρ M st := by
  cases st with
  | false =>
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    rw [act_add]
    exact add_mem (Submodule.mem_sup_left (infl_act hM g ha))
      (Submodule.mem_sup_right (act_trivial hI hA g hb))
  | true =>
    obtain ⟨a, ⟨ha1, ha2⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
    rw [act_add]
    exact add_mem (Submodule.mem_sup_left ⟨infl_act hM g ha1,
      kapZero_act (charL_nextL _ hM) g ha2⟩) (Submodule.mem_sup_right (act_trivial hI hA g hb))

/-- **The terms are `Γ`-invariant** (`group:degree-two`: `κ` and `λ` are equivariant), for `M`
characteristic. -/
theorem lvU_act (hA : I.ActionsOK hQ ρ α β) {M : List ℕ} (hM : CharL I.base.Q M) (st : Bool)
    (g : I.base.Γ) {f : I.Cochain hQ} (hf : f ∈ lvU I hQ ρ (levS I hQ ρ M st)) :
    I.act hQ α β g f ∈ lvU I hQ ρ (levS I hQ ρ M st) := by
  obtain ⟨hsub1, -, hN, hP, -⟩ := hI.subquotient ρ α β hA
  obtain ⟨a, ⟨haN, haS⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hf
  rw [act_add]
  exact add_mem (Submodule.mem_sup_left ⟨hN g a haN, levS_act hI hA hM st g haS⟩)
    (Submodule.mem_sup_right (hP g b hb))

end Invariance

/-! ### Lifts of the translations and cosets -/

section Coset

variable {I : CohomTransInst} (hI : I.Valid) {hQ : IsGroupTable I.base.Q}
  {ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))}
  {α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)}
  {β : I.base.Γ →* TableAut hQ}
include hI

/-- **Two lifts of the translations agree modulo `P`**: they agree modulo `P` on the generators,
and both are cocycles modulo `P`. -/
theorem ch_sub_mem (hA : I.ActionsOK hQ ρ α β) {ch₁ ch₂ : I.base.Γ → I.Cochain hQ}
    (h₁ : I.CocycleOK hQ ρ α β ch₁) (h₂ : I.CocycleOK hQ ρ α β ch₂) (g : I.base.Γ) :
    ch₁ g - ch₂ g ∈ I.Psp hQ ρ := by
  set P := I.Psp hQ ρ
  have htop : Subgroup.closure (((↑) : I.base.Γ → Equiv.Perm (Fin I.base.m)) ⁻¹'
      {σ | ∃ l ∈ I.base.Γgens, PermRep I.base.m l σ}) = ⊤ :=
    Subgroup.closure_closure_coe_preimage
  have hg : g ∈ Subgroup.closure (((↑) : I.base.Γ → Equiv.Perm (Fin I.base.m)) ⁻¹'
      {σ | ∃ l ∈ I.base.Γgens, PermRep I.base.m l σ}) := htop ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨l, hl, hrep⟩ := hg
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    have e : g = ⟨g.1, mem_genGroup_of_permRep (List.getElem_mem hr) hrep⟩ := rfl
    have := sub_mem (h₁.2.2 r hr g.1 hrep) (h₂.2.2 r hr g.1 hrep)
    rw [← e] at this
    rwa [sub_sub_sub_cancel_right] at this
  | one => exact sub_mem (ch_one_mem hI h₁) (ch_one_mem hI h₂)
  | mul g h _ _ ihg ihh =>
    have e : ch₁ (g * h) - ch₂ (g * h) =
        (ch₁ (g * h) - (ch₁ g + I.act hQ α β g (ch₁ h))) -
          (ch₂ (g * h) - (ch₂ g + I.act hQ α β g (ch₂ h))) +
          (ch₁ g - ch₂ g) + I.act hQ α β g (ch₁ h - ch₂ h) := by
      rw [act_sub]; abel
    rw [e]
    exact add_mem (add_mem (sub_mem (h₁.2.1 g h) (h₂.2.1 g h)) ihg) (act_mem_Psp hI hA g ihh)
  | inv g _ ih =>
    have e : ch₁ g⁻¹ - ch₂ g⁻¹ = (ch₁ g⁻¹ + I.act hQ α β g⁻¹ (ch₁ g)) -
        (ch₂ g⁻¹ + I.act hQ α β g⁻¹ (ch₂ g)) - I.act hQ α β g⁻¹ (ch₁ g - ch₂ g) := by
      rw [act_sub]; abel
    rw [e]
    exact sub_mem (sub_mem (ch_inv_mem hI h₁ g) (ch_inv_mem hI h₂ g)) (act_mem_Psp hI hA _ ih)

omit hI in
/-- The transporter modulo a term depends only on the lift of the translations modulo `P`. -/
theorem TL_congr_ch {ch₁ ch₂ : I.base.Γ → I.Cochain hQ} (h : ∀ g, ch₁ g - ch₂ g ∈ I.Psp hQ ρ)
    (S : Submodule (ZMod I.base.p) (I.Cochain hQ)) :
    TL I hQ ρ α β ch₁ S = TL I hQ ρ α β ch₂ S := by
  ext σ
  refine exists_congr fun g => and_congr_right fun _ => ?_
  have e : I.act hQ α β g (I.decCochain hQ I.x) + ch₁ g - I.decCochain hQ I.y =
      (I.act hQ α β g (I.decCochain hQ I.x) + ch₂ g - I.decCochain hQ I.y) + (ch₁ g - ch₂ g) := by
    abel
  rw [e]
  exact ⟨fun h' => by simpa using sub_mem h' (P_le_lvU S (h g)),
    fun h' => add_mem h' (P_le_lvU S (h g))⟩

/-- **The coset equation modulo an invariant term** (`group:restriction-sylow-subgroup`, `transport:fiber`): for
`y' ≡ ψ_{t⁻¹}(y)` modulo `P` and a `Γ`-invariant `U ⊇ P`, `ψ_k(x) - y' ∈ U` exactly when
`ψ_{t k}(x) - y ∈ U`. -/
theorem coset_level (hA : I.ActionsOK hQ ρ α β) {ch : I.base.Γ → I.Cochain hQ}
    (hch : I.CocycleOK hQ ρ α β ch) {t : I.base.Γ} {y' : I.Cochain hQ}
    (hy' : y' - (I.act hQ α β t⁻¹ (I.decCochain hQ I.y) + ch t⁻¹) ∈ I.Psp hQ ρ)
    {U : Submodule (ZMod I.base.p) (I.Cochain hQ)} (hPU : I.Psp hQ ρ ≤ U)
    (hU : ∀ g, ∀ f ∈ U, I.act hQ α β g f ∈ U) (k : I.base.Γ) :
    I.act hQ α β k (I.decCochain hQ I.x) + ch k - y' ∈ U ↔
      I.act hQ α β (t * k) (I.decCochain hQ I.x) + ch (t * k) - I.decCochain hQ I.y ∈ U := by
  set P := I.Psp hQ ρ
  set X := I.decCochain hQ I.x
  set Y := I.decCochain hQ I.y
  set u := I.act hQ α β k X + ch k
  have h1 : I.act hQ α β t u + ch t - (I.act hQ α β (t * k) X + ch (t * k)) ∈ P := by
    have := neg_mem (hch.2.1 t k)
    convert this using 1
    simp only [u, act_add, act_mul hI]
    abel
  have h2 : I.act hQ α β t y' + ch t - Y ∈ P := by
    have hy1 := act_mem_Psp hI hA t hy'
    have hc1 := hch.2.1 t t⁻¹
    rw [mul_inv_cancel] at hc1
    have h0 := ch_one_mem hI hch
    rw [act_sub, act_add, ← act_mul hI, mul_inv_cancel, act_one hI] at hy1
    have e : I.act hQ α β t y' + ch t - Y =
        (I.act hQ α β t y' - (Y + I.act hQ α β t (ch t⁻¹))) + ch 1 -
          (ch 1 - (ch t + I.act hQ α β t (ch t⁻¹))) := by abel
    rw [e]
    exact sub_mem (add_mem hy1 h0) hc1
  have hdiff : I.act hQ α β t (u - y') - ((I.act hQ α β (t * k) X + ch (t * k)) - Y) ∈ P := by
    rw [act_sub]
    have e : I.act hQ α β t u - I.act hQ α β t y' - (I.act hQ α β (t * k) X + ch (t * k) - Y) =
        (I.act hQ α β t u + ch t - (I.act hQ α β (t * k) X + ch (t * k))) -
          (I.act hQ α β t y' + ch t - Y) := by abel
    rw [e]
    exact sub_mem h1 h2
  constructor
  · intro h
    have := sub_mem (hU t _ h) (hPU hdiff)
    simpa using this
  · intro h
    have h3 := add_mem (hPU hdiff) h
    simp only [sub_add_cancel] at h3
    have h4 := hU t⁻¹ _ h3
    rwa [← act_mul hI, inv_mul_cancel, act_one hI] at h4

end Coset

end GroupIso.GroupIsoSec.CohomAlg4
