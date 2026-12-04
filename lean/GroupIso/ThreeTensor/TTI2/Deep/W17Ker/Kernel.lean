import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.Ker

/-!
# The kernel `R` of the action on the original flag quotients

The group `R` of the proof of `tensor:affine-normalization` (`tensor:restriction-c-r`, defined at
`tensor:pairing-map-its-parameters` as the kernel of the action of `H` on the flag quotients `X_{a,j}` of the original
spaces): "The group `R` acts linearly as the identity on `Z`" (`tensor:restriction-c-r`).

The flag of the original spaces is not recorded on a call. Its kernel is described without it:
an element acts trivially on the composition factors of an `H`-module if and only if it acts
trivially on every irreducible `H`-invariant subquotient (the kernel on the factors of one
composition series is a normal subgroup acting unipotently, hence a normal `p`-subgroup of the
image, which acts trivially on every irreducible module). So `R` is defined here as the set of
elements acting trivially on every irreducible `H`-invariant subquotient `W/W'` of the three
original spaces.

* `Inv ρ j W`: the subspace `W` of the module `j` is `H`-invariant.
* `IrrSub ρ j W' W`: `W' < W` are `H`-invariant and `W/W'` is irreducible.
* `TrivOn ρ j κ`: `κ` acts trivially on every irreducible invariant subquotient of the module `j`.
* `rSub ρ o`: the elements acting trivially on the irreducible invariant subquotients of the
  modules `o 0`, `o 1`, `o 2`, a normal subgroup of `H` (`rSub_normal`).
* `trivOn_nilpotent`, `trivOn_pow_eq_one`: such an element is unipotent, so it has `p`-power order
  on the module.
* `rSub_trivial`: on a call on which the elements acting trivially on the original spaces act
  trivially on the arguments (`W13Glue.KerI`), with irreducible arguments, `R` acts trivially on
  the three arguments: its image on an argument is a normal `p`-subgroup, whose fixed vectors form
  a nonzero invariant subspace.
* `kSub ρ`: the kernel `K` of the action on the three arguments; `ch_kSub_mul`, `ch_kSub_inv`:
  the translations are additive on `K` for an exact cocycle; `ch_commutator`: they vanish on
  `[K, K]`; `ch_sup_mem`: if they lie in a subgroup `J` on `R`, they lie in `J` on `R [K, K]`.
-/

namespace GroupIso.W17Ker

open Matrix
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI2

section Generic

variable {I : QTMTInst} [Fact I.field.p.Prime]
  (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))

/-- The subspace `W` of the module `j` is `H`-invariant. -/
def Inv (j : ℕ) (W : Submodule (ZMod I.field.p) (Fin (I.d j) → ZMod I.field.p)) : Prop :=
  ∀ h : I.H, W.map (Matrix.toLin' (ρ j h)) ≤ W

/-- **An irreducible invariant subquotient** `W/W'` of the module `j`: `W' < W` are
`H`-invariant and every invariant subspace between them is `W'` or `W`. -/
def IrrSub (j : ℕ) (W' W : Submodule (ZMod I.field.p) (Fin (I.d j) → ZMod I.field.p)) : Prop :=
  Inv ρ j W' ∧ Inv ρ j W ∧ W' < W ∧
    ∀ X, Inv ρ j X → W' ≤ X → X ≤ W → X = W' ∨ X = W

/-- **`κ` acts trivially on the composition factors of the module `j`**: on every irreducible
invariant subquotient `W/W'`, `ρ_j(κ) v - v ∈ W'` for `v ∈ W`. -/
def TrivOn (j : ℕ) (κ : I.H) : Prop :=
  ∀ W' W, IrrSub ρ j W' W → ∀ v ∈ W, ρ j κ *ᵥ v - v ∈ W'

variable {ρ}

theorem inv_mem {j : ℕ} {W : Submodule (ZMod I.field.p) (Fin (I.d j) → ZMod I.field.p)}
    (hW : Inv ρ j W) (h : I.H) {v} (hv : v ∈ W) : ρ j h *ᵥ v ∈ W :=
  hW h ⟨v, hv, rfl⟩

theorem trivOn_one (j : ℕ) : TrivOn ρ j 1 := fun W' _ _ v _ => by
  simp

theorem trivOn_mul {j : ℕ} {κ κ' : I.H} (h : TrivOn ρ j κ) (h' : TrivOn ρ j κ') :
    TrivOn ρ j (κ * κ') := by
  intro W' W hW v hv
  have e : ρ j (κ * κ') *ᵥ v - v = ρ j κ *ᵥ (ρ j κ' *ᵥ v - v) + (ρ j κ *ᵥ v - v) := by
    rw [map_mul, ← mulVec_mulVec, mulVec_sub]; abel
  rw [e]
  exact add_mem (inv_mem hW.1 κ (h' W' W hW v hv)) (h W' W hW v hv)

theorem trivOn_inv {j : ℕ} {κ : I.H} (h : TrivOn ρ j κ) : TrivOn ρ j κ⁻¹ := by
  intro W' W hW v hv
  have hu : ρ j κ⁻¹ *ᵥ v ∈ W := inv_mem hW.2.1 κ⁻¹ hv
  have e : ρ j κ⁻¹ *ᵥ v - v = -(ρ j κ *ᵥ (ρ j κ⁻¹ *ᵥ v) - ρ j κ⁻¹ *ᵥ v) := by
    rw [mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, one_mulVec]; abel
  rw [e]
  exact neg_mem (h W' W hW _ hu)

theorem trivOn_conj {j : ℕ} {κ : I.H} (h : TrivOn ρ j κ) (g : I.H) :
    TrivOn ρ j (g * κ * g⁻¹) := by
  intro W' W hW v hv
  have hu : ρ j g⁻¹ *ᵥ v ∈ W := inv_mem hW.2.1 g⁻¹ hv
  have e : ρ j (g * κ * g⁻¹) *ᵥ v - v =
      ρ j g *ᵥ (ρ j κ *ᵥ (ρ j g⁻¹ *ᵥ v) - ρ j g⁻¹ *ᵥ v) := by
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul,
      ← map_mul, mul_inv_cancel, map_one, one_mulVec]
  rw [e]
  exact inv_mem hW.1 g (h W' W hW _ hu)

/-- **The kernel `R` on the irreducible invariant subquotients of the modules `o 0`, `o 1`,
`o 2`** (`tensor:pairing-map-its-parameters` for the original spaces), as a subgroup of `H`. -/
def rSub (o : ℕ → ℕ) : Subgroup I.H where
  carrier := {κ | ∀ i < 3, TrivOn ρ (o i) κ}
  one_mem' := fun i _ => trivOn_one (o i)
  mul_mem' := fun ha hb i hi => trivOn_mul (ha i hi) (hb i hi)
  inv_mem' := fun ha i hi => trivOn_inv (ha i hi)

theorem rSub_normal (o : ℕ → ℕ) : (rSub (ρ := ρ) o).Normal :=
  ⟨fun _ hκ g i hi => trivOn_conj (hκ i hi) g⟩

/-- An invariant proper subspace of an invariant subspace `W ≠ ⊥`, maximal among them, gives an
irreducible invariant subquotient. -/
theorem exists_irrSub {j : ℕ} {W : Submodule (ZMod I.field.p) (Fin (I.d j) → ZMod I.field.p)}
    (hW : Inv ρ j W) (hne : W ≠ ⊥) : ∃ W', IrrSub ρ j W' W := by
  have := Fact.out (p := I.field.p.Prime)
  have hS : ({X | Inv ρ j X ∧ X < W} : Set (Submodule (ZMod I.field.p) _)).Nonempty :=
    ⟨⊥, fun h => by simp, bot_lt_iff_ne_bot.2 hne⟩
  obtain ⟨X, ⟨hXi, hXW⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 inferInstance _ hS
  refine ⟨X, hXi, hW, hXW, fun Y hYi hXY hYW => ?_⟩
  by_cases hY : Y = W
  · exact Or.inr hY
  · left
    have hYlt : Y < W := lt_of_le_of_ne hYW hY
    by_contra hne'
    exact hmax Y ⟨hYi, hYlt⟩ (lt_of_le_of_ne hXY (Ne.symm hne'))

/-- **An element acting trivially on the composition factors is unipotent**: on every invariant
subspace `W`, some power of `ρ_j(κ) - 1` vanishes (induction on the dimension, along a maximal
invariant subspace). -/
theorem trivOn_nilpotent_on {j : ℕ} {κ : I.H} (h : TrivOn ρ j κ) :
    ∀ (n : ℕ) (W : Submodule (ZMod I.field.p) (Fin (I.d j) → ZMod I.field.p)),
      Module.finrank (ZMod I.field.p) W = n → Inv ρ j W →
      ∃ m, ∀ v ∈ W, (ρ j κ - 1) ^ m *ᵥ v = 0 := by
  have := Fact.out (p := I.field.p.Prime)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hW
    by_cases hb : W = ⊥
    · refine ⟨0, fun v hv => ?_⟩
      rw [hb, Submodule.mem_bot] at hv
      simp [hv]
    obtain ⟨X, hX⟩ := exists_irrSub hW hb
    have hlt : Module.finrank (ZMod I.field.p) X < n :=
      hn ▸ Submodule.finrank_lt_finrank_of_lt hX.2.2.1
    obtain ⟨m, hm⟩ := ih _ hlt X rfl hX.1
    refine ⟨m + 1, fun v hv => ?_⟩
    rw [pow_succ, ← mulVec_mulVec, sub_mulVec, one_mulVec]
    exact hm _ (h X W hX v hv)

theorem trivOn_nilpotent {j : ℕ} {κ : I.H} (h : TrivOn ρ j κ) :
    ∃ m, (ρ j κ - 1) ^ m = 0 := by
  obtain ⟨m, hm⟩ := trivOn_nilpotent_on h _ ⊤ rfl (fun _ => le_top)
  refine ⟨m, ?_⟩
  ext a b
  have := congrFun (hm (Pi.single b 1) Submodule.mem_top) a
  rwa [mulVec_single_one] at this

/-- A unipotent matrix over `F_p` has `p`-power order. -/
theorem pow_eq_one_of_nilpotent {n : ℕ} {A : Matrix (Fin n) (Fin n) (ZMod I.field.p)} {m : ℕ}
    (hA : (A - 1) ^ m = 0) : A ^ (I.field.p ^ m) = 1 := by
  have hp := Fact.out (p := I.field.p.Prime)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; exact Subsingleton.elim _ _
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have e := sub_pow_char_pow_of_commute (p := I.field.p) (n := m) (Commute.one_right A)
    rw [one_pow] at e
    have hz : (A - 1) ^ (I.field.p ^ m) = 0 := by
      have hle : m ≤ I.field.p ^ m := (Nat.lt_pow_self hp.one_lt).le
      rw [← Nat.add_sub_cancel' hle, pow_add, hA, zero_mul]
    rw [hz] at e
    exact (sub_eq_zero.1 e.symm)

end Generic

/-! ### The kernel on a call -/

section Call

variable {f : CallSt} [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}

/-- **The kernel `K` of the action on the three arguments**, as a subgroup of `H`. -/
def kSub (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))) :
    Subgroup f.1.H where
  carrier := {k | ∀ i < 3, ρ i k = 1}
  one_mem' := fun i _ => map_one _
  mul_mem' := fun ha hb i hi => by rw [map_mul, ha i hi, hb i hi, mul_one]
  inv_mem' := fun {x} ha i hi => by
    have : ρ i x * ρ i x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rwa [ha i hi, one_mul] at this

theorem kSub_normal : (kSub ρ).Normal :=
  ⟨fun k hk g i hi => by
    change ρ i (g * k * g⁻¹) = 1
    rw [map_mul, map_mul, hk i hi, mul_one, ← map_mul, mul_inv_cancel, map_one]⟩

/-- An element of `R` has `p`-power order on the three original spaces. -/
theorem rSub_pow_orig {κ : f.1.H} (hκ : κ ∈ rSub (ρ := ρ) (origIdx f)) :
    ∃ M, ∀ i < 3, ρ (origIdx f i) (κ ^ (pOf f ^ M)) = 1 := by
  choose m hm using fun (i : Fin 3) => trivOn_nilpotent (hκ i i.2)
  refine ⟨m 0 + m 1 + m 2, fun i hi => ?_⟩
  have hle : m ⟨i, hi⟩ ≤ m 0 + m 1 + m 2 := by
    interval_cases i <;> simp <;> omega
  rw [map_pow]
  apply pow_eq_one_of_nilpotent (I := f.1)
  exact pow_eq_zero_of_le hle (hm ⟨i, hi⟩)

/-- **`R` acts trivially on the irreducible arguments** (`tensor:restriction-c-r`): on a call on
which the elements acting trivially on the original spaces act trivially on the arguments
(`W13Glue.KerI`), every element of `R` (acting trivially on the composition factors of the
original spaces) acts trivially on every irreducible argument. Its image there is a normal
`p`-subgroup (`rSub_pow_orig`), whose fixed vectors form a nonzero invariant subspace. -/
theorem rSub_trivial (hk : GroupIso.W13Glue.KerI f) (hρ : f.1.RepOK (decFp (pOf f)) ρ)
    {ch : f.1.H → Fin f.1.D → ZMod (pOf f)} (hch : f.1.CocycleOK (decFp (pOf f)) ρ ch)
    {k : ℕ} (hk3 : k < 3) (hirr : IrredArg f k) {κ : f.1.H}
    (hκ : κ ∈ rSub (ρ := ρ) (origIdx f)) : ρ k κ = 1 := by
  have hp := Fact.out (p := (pOf f).Prime)
  rcases Nat.eq_zero_or_pos (f.1.d k) with hd | hd
  · exact Subsingleton.elim (h := by rw [hd]; infer_instance) _ _
  -- the elements of `R` have `p`-power order on the argument `k`
  have hpow : ∀ x ∈ rSub (ρ := ρ) (origIdx f), ∃ M, ρ k x ^ (pOf f ^ M) = 1 := by
    intro x hx
    obtain ⟨M, hM⟩ := rSub_pow_orig hx
    exact ⟨M, by rw [← map_pow]; exact (hk ρ hρ ch hch _ hM).1 k hk3⟩
  -- the image of `R` on the argument `k`, a `p`-group of units
  let P : Subgroup (Matrix (Fin (f.1.d k)) (Fin (f.1.d k)) (ZMod (pOf f)))ˣ :=
    (rSub (ρ := ρ) (origIdx f)).map (ρ k).toHomUnits
  have hP : IsPGroup (pOf f) P := by
    rintro ⟨u, hu⟩
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 hu
    obtain ⟨M, hM⟩ := hpow x hx
    refine ⟨M, Subtype.ext (Units.ext ?_)⟩
    simp [hM]
  let act : MulAction P (Fin (f.1.d k) → ZMod (pOf f)) :=
    { smul := fun u v => (((u : (Matrix (Fin (f.1.d k)) (Fin (f.1.d k)) (ZMod (pOf f)))ˣ) :
          Matrix (Fin (f.1.d k)) (Fin (f.1.d k)) (ZMod (pOf f)))) *ᵥ v
      one_smul := fun v => by
        change (((1 : P) : (Matrix (Fin (f.1.d k)) (Fin (f.1.d k)) (ZMod (pOf f)))ˣ) :
          Matrix (Fin (f.1.d k)) (Fin (f.1.d k)) (ZMod (pOf f))) *ᵥ v = v
        simp
      mul_smul := fun u w v => by
        change (((u * w : P) : (Matrix (Fin (f.1.d k)) (Fin (f.1.d k)) (ZMod (pOf f)))ˣ) :
          Matrix (Fin (f.1.d k)) (Fin (f.1.d k)) (ZMod (pOf f))) *ᵥ v = _
        simp only [Subgroup.coe_mul, Units.val_mul, ← mulVec_mulVec]
        rfl }
  -- the fixed vectors of `R` form an invariant subspace
  let Wf : Submodule (ZMod (pOf f)) (Fin (f.1.d k) → ZMod (pOf f)) :=
    { carrier := {v | ∀ x ∈ rSub (ρ := ρ) (origIdx f), ρ k x *ᵥ v = v}
      add_mem' := fun ha hb x hx => by rw [mulVec_add, ha x hx, hb x hx]
      zero_mem' := fun x _ => mulVec_zero _
      smul_mem' := fun c v hv x hx => by rw [mulVec_smul, hv x hx] }
  have hWinv : ∀ h : f.1.H, Wf.map (Matrix.toLin' (ρ k h)) ≤ Wf := by
    rintro h _ ⟨v, hv, rfl⟩ x hx
    have hc : h⁻¹ * x * h⁻¹⁻¹ ∈ rSub (ρ := ρ) (origIdx f) := (rSub_normal _).conj_mem x hx h⁻¹
    have e := hv _ hc
    simp only [Matrix.toLin'_apply]
    rw [map_mul, map_mul, inv_inv, ← mulVec_mulVec, ← mulVec_mulVec] at e
    have e2 := congrArg (fun w => ρ k h *ᵥ w) e
    simp only [mulVec_mulVec, ← map_mul, mul_inv_cancel_left] at e2
    simpa [mulVec_mulVec, ← map_mul] using e2
  have hWtop : Wf = ⊤ := by
    rcases hirr ρ hρ Wf hWinv with hb | ht
    · exfalso
      have hdvd : pOf f ∣ Nat.card (Fin (f.1.d k) → ZMod (pOf f)) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        exact dvd_pow_self _ (by omega)
      have h0 : (0 : Fin (f.1.d k) → ZMod (pOf f)) ∈ MulAction.fixedPoints P _ :=
        fun u => mulVec_zero _
      obtain ⟨b, hb', hne⟩ := hP.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hdvd h0
      have hbW : b ∈ Wf := fun x hx => hb' ⟨(ρ k).toHomUnits x, Subgroup.mem_map_of_mem _ hx⟩
      rw [hb, Submodule.mem_bot] at hbW
      exact hne hbW.symm
    · exact ht
  ext a b
  have := (hWtop ▸ Submodule.mem_top : Pi.single b 1 ∈ Wf) κ hκ
  have := congrFun this a
  rw [mulVec_single_one] at this
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

/-! ### The translations on the kernel -/

section Trans

variable {ch : f.1.H → Fin f.1.D → ZMod (pOf f)}
  (hmul : ∀ g h, ch (g * h) = ch g + f.1.L ρ g *ᵥ ch h)
  (hL : ∀ k ∈ kSub ρ, f.1.L ρ k = 1)
include hmul hL

theorem ch_one : ch 1 = 0 := by
  have e := hmul 1 1
  rw [mul_one, hL 1 (kSub ρ).one_mem, one_mulVec] at e
  have : ch 1 + ch 1 - ch 1 = ch 1 - ch 1 := by rw [← e]
  simpa using this

/-- The translations are additive on `K` (for an exact cocycle, `K` acting trivially on `Z`). -/
theorem ch_kSub_mul {a : f.1.H} (ha : a ∈ kSub ρ) (b : f.1.H) : ch (a * b) = ch a + ch b := by
  rw [hmul, hL a ha, one_mulVec]

theorem ch_kSub_inv {a : f.1.H} (ha : a ∈ kSub ρ) : ch a⁻¹ = - ch a := by
  have e := ch_kSub_mul hmul hL ha a⁻¹
  rw [mul_inv_cancel, ch_one hmul hL] at e
  exact (neg_eq_of_add_eq_zero_right e.symm).symm

/-- The translations vanish on `[K, K]`. -/
theorem ch_commutator {x : f.1.H} (hx : x ∈ ⁅kSub ρ, kSub ρ⁆) : x ∈ kSub ρ ∧ ch x = 0 := by
  rw [Subgroup.commutator_def] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    refine ⟨?_, ?_⟩
    · rw [commutatorElement_def]
      exact (kSub ρ).mul_mem ((kSub ρ).mul_mem ((kSub ρ).mul_mem ha hb) ((kSub ρ).inv_mem ha))
        ((kSub ρ).inv_mem hb)
    rw [commutatorElement_def]
    have hab : a * b ∈ kSub ρ := (kSub ρ).mul_mem ha hb
    have hai : a⁻¹ ∈ kSub ρ := (kSub ρ).inv_mem ha
    rw [ch_kSub_mul hmul hL ((kSub ρ).mul_mem hab hai), ch_kSub_mul hmul hL hab,
      ch_kSub_mul hmul hL ha, ch_kSub_inv hmul hL ha, ch_kSub_inv hmul hL hb]
    abel
  | one => exact ⟨(kSub ρ).one_mem, ch_one hmul hL⟩
  | mul x y _ _ hx hy =>
    exact ⟨(kSub ρ).mul_mem hx.1 hy.1, by rw [ch_kSub_mul hmul hL hx.1, hx.2, hy.2, add_zero]⟩
  | inv x _ hx =>
    exact ⟨(kSub ρ).inv_mem hx.1, by rw [ch_kSub_inv hmul hL hx.1, hx.2, neg_zero]⟩

/-- **The translations of `R [K, K]` lie in `J` when those of `R` do**, for `R ≤ K` and any
subspace `J`. -/
theorem ch_sup_mem {Rs : Subgroup f.1.H} (hRK : Rs ≤ kSub ρ)
    {J : Submodule (ZMod (pOf f)) (Fin f.1.D → ZMod (pOf f))} (hR : ∀ r ∈ Rs, ch r ∈ J)
    {x : f.1.H} (hx : x ∈ Rs ⊔ ⁅kSub ρ, kSub ρ⁆) : x ∈ kSub ρ ∧ ch x ∈ J := by
  rw [Subgroup.sup_eq_closure] at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    rcases hy with hy | hy
    · exact ⟨hRK hy, hR y hy⟩
    · obtain ⟨h1, h2⟩ := ch_commutator hmul hL hy
      exact ⟨h1, h2 ▸ J.zero_mem⟩
  | one => exact ⟨(kSub ρ).one_mem, (ch_one hmul hL) ▸ J.zero_mem⟩
  | mul x y _ _ hx hy =>
    exact ⟨(kSub ρ).mul_mem hx.1 hy.1, by rw [ch_kSub_mul hmul hL hx.1]; exact add_mem hx.2 hy.2⟩
  | inv x _ hx =>
    exact ⟨(kSub ρ).inv_mem hx.1, by rw [ch_kSub_inv hmul hL hx.1]; exact neg_mem hx.2⟩

end Trans

end Call

end GroupIso.W17Ker
