import GroupIso.Classical.Alg.Cogen.W21SU.SocleGen
import GroupIso.Classical.Alg.Cogen.W21SU.TwBlock

/-!
# The slot filtration of the standard model

A helper for `W21CogenSU.su_std_socle` (`family:combined-characteristic-two-action`, `family:binary-images`, the slots `V ⊗ V^{[j]}` of `V ⊗_{F_2} V`), namespace `GroupIso.W21CogenSU`.

The standard model `E = ⊕_{j < e} V ⊗_K V^{[j]}` (`stdRep`) is a `K`-representation
(`stdRepK`). A filtration `D` of one slot `m` gives the `K`-subrepresentations `blk m D` of `E`
(the slots below `m` arbitrary, the slot `m` in `D`, the slots above `m` zero), and these refine
the filtration of `E` by the slots: `blk m ⊤ = blk (m + 1) ⊥`, `blk 0 ⊥ = 0`, `blk e ⊥ = E`.
The factor `blk m D' / blk m D` is the factor `D'/D` of the slot `m`, so the facts making a slot
factor good (`SocleGen.lean`) transfer to `E`:

* `blk_simple`: a `K`-simple slot factor gives a `K`-simple factor of `E`;
* `goodFac_blk_triv`, `goodFac_blk_embed`, `goodFac_blk_nat`: trivial factors, `K`-simple factors
  embedding into a slot subquotient with fixed denominator, and `K`-simple images of the natural
  module are good;
* `goodFac_std`: if every slot is good, every simple subquotient of `E` without type images embeds
  into `E/E^G`.

All proved; no citation.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical Matrix

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {n : ℕ} {G : Type} [Group G]
  (ρ : G →* GL (Fin n) K)

/-- **The standard model over `K`**: `G` acts on the slot `j` of `Mat(n, K)^e` through
`slotRepK ρ j` (`Y ↦ ρ(g) Y (ρ(g)^{[j]})ᵀ`). -/
noncomputable def stdRepK (e : ℕ) : Representation K G (Fin e → Matrix (Fin n) (Fin n) K) where
  toFun g := LinearMap.pi fun j => (slotRepK ρ (j : ℕ) g).comp (LinearMap.proj j)
  map_one' := by
    refine LinearMap.ext fun w => ?_
    funext j
    simp
  map_mul' g h := by
    refine LinearMap.ext fun w => ?_
    funext j
    simp

omit [Fintype K] in
theorem stdRepK_apply {e : ℕ} (g : G) (w : Fin e → Matrix (Fin n) (Fin n) K) (j : Fin e) :
    stdRepK ρ e g w j = slotRepK ρ (j : ℕ) g (w j) := rfl

omit [Fintype K] in
theorem toIntRep_stdRepK (e : ℕ) : toIntRep (stdRepK ρ e) = stdRep 2 ρ e :=
  MonoidHom.ext fun _ => LinearMap.ext fun _ => funext fun _ => rfl

omit [Fintype K] in
theorem stdRep_single {e : ℕ} (g : G) (i : Fin e) (y : Matrix (Fin n) (Fin n) K) :
    stdRep 2 ρ e g (Pi.single i y) = Pi.single i (slotRep ρ (i : ℕ) g y) := by
  funext j
  rw [stdRep_slot]
  by_cases h : j = i
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]

/-- The slots below `m` arbitrary, the slot `m` in `D`, the slots above `m` zero. -/
def blk {e : ℕ} (m : ℕ) (D : Submodule K (Matrix (Fin n) (Fin n) K)) :
    Submodule K (Fin e → Matrix (Fin n) (Fin n) K) where
  carrier := {w | (∀ i : Fin e, (i : ℕ) = m → w i ∈ D) ∧ ∀ i : Fin e, m < (i : ℕ) → w i = 0}
  add_mem' {a b} ha hb := ⟨fun i hi => D.add_mem (ha.1 i hi) (hb.1 i hi),
    fun i hi => by simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨fun _ _ => D.zero_mem, fun _ _ => rfl⟩
  smul_mem' c w hw := ⟨fun i hi => D.smul_mem c (hw.1 i hi), fun i hi => by simp [hw.2 i hi]⟩

omit [Fintype K] [CharP K 2] in
theorem mem_blk {e m : ℕ} {D : Submodule K (Matrix (Fin n) (Fin n) K)}
    {w : Fin e → Matrix (Fin n) (Fin n) K} :
    w ∈ blk m D ↔ (∀ i : Fin e, (i : ℕ) = m → w i ∈ D) ∧ ∀ i : Fin e, m < (i : ℕ) → w i = 0 :=
  Iff.rfl

omit [Fintype K] [CharP K 2] in
theorem blk_zero_bot {e : ℕ} : blk (e := e) (K := K) (n := n) 0 ⊥ = ⊥ := by
  refine eq_bot_iff.2 fun w hw => ?_
  rw [Submodule.mem_bot]
  funext i
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · exact (Submodule.mem_bot K).1 (hw.1 i h)
  · exact hw.2 i h

omit [Fintype K] [CharP K 2] in
theorem blk_top {e : ℕ} (m : ℕ) : blk (e := e) (K := K) (n := n) m ⊤ = blk (m + 1) ⊥ := by
  ext w
  simp only [mem_blk, Submodule.mem_top, implies_true, true_and, Submodule.mem_bot]
  constructor
  · intro h
    exact ⟨fun i hi => h i (by omega), fun i hi => h i (by omega)⟩
  · intro h i hi
    rcases Nat.lt_or_ge (m + 1) (i : ℕ) with h' | h'
    · exact h.2 i h'
    · exact h.1 i (by omega)

omit [Fintype K] [CharP K 2] in
theorem blk_e_bot {e : ℕ} : blk (e := e) (K := K) (n := n) e ⊥ = ⊤ := by
  refine eq_top_iff.2 fun w _ => ⟨fun i hi => absurd hi (by omega), fun i hi => absurd hi
    (by omega)⟩

omit [Fintype K] [CharP K 2] in
theorem blk_mono {e m : ℕ} {D D' : Submodule K (Matrix (Fin n) (Fin n) K)} (h : D ≤ D') :
    blk (e := e) m D ≤ blk m D' :=
  fun _ hw => ⟨fun i hi => h (hw.1 i hi), hw.2⟩

omit [Fintype K] in
theorem blk_inv {e m : ℕ} {D : Submodule K (Matrix (Fin n) (Fin n) K)}
    (hD : ∀ g, ∀ x ∈ D, slotRepK ρ m g x ∈ D) :
    ∀ g, ∀ w ∈ blk (e := e) m D, stdRepK ρ e g w ∈ blk m D := by
  intro g w hw
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · rw [stdRepK_apply, hi]
    exact hD g _ (hw.1 i hi)
  · rw [stdRepK_apply, hw.2 i hi, map_zero]

omit [Fintype K] in
theorem blk_isInv {e m : ℕ} {D : Submodule K (Matrix (Fin n) (Fin n) K)}
    (hD : ∀ g, ∀ x ∈ D, slotRepK ρ m g x ∈ D) :
    IsInv (stdRep 2 ρ e) (blk (e := e) m D).toAddSubgroup := by
  rw [← toIntRep_stdRepK]
  exact fun g w hw => blk_inv ρ hD g w hw

omit [Fintype K] [CharP K 2] in
theorem single_mem_blk {e m : ℕ} (hm : m < e) {D : Submodule K (Matrix (Fin n) (Fin n) K)}
    {x : Matrix (Fin n) (Fin n) K} (hx : x ∈ D) :
    (Pi.single (⟨m, hm⟩ : Fin e) x : Fin e → Matrix (Fin n) (Fin n) K) ∈ blk m D := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have : i = ⟨m, hm⟩ := Fin.ext hi
    subst this
    simpa using hx
  · have : i ≠ ⟨m, hm⟩ := fun h => by rw [h] at hi; exact lt_irrefl _ hi
    rw [Pi.single_eq_of_ne this]

omit [Fintype K] in
/-- **A `K`-simple slot factor is a `K`-simple factor of the standard model.** -/
theorem blk_simple {e m : ℕ} (hm : m < e) {D D' : Submodule K (Matrix (Fin n) (Fin n) K)}
    (hs : IsSimpleSubquot (slotRepK ρ m) D' D) :
    IsSimpleSubquot (stdRepK ρ e) (blk m D') (blk m D) := by
  set i₀ : Fin e := ⟨m, hm⟩
  refine ⟨lt_of_le_of_ne (blk_mono hs.le.le) fun h => ?_, blk_inv ρ hs.invN, blk_inv ρ hs.invP,
    fun X hX1 hX2 hX => ?_⟩
  · obtain ⟨x, hx', hx⟩ := IsConcreteLE.exists_of_lt hs.le
    have h1 := single_mem_blk hm hx'
    rw [← h] at h1
    exact hx (by simpa [i₀] using h1.1 i₀ rfl)
  · set Xm : Submodule K (Matrix (Fin n) (Fin n) K) := X.map (LinearMap.proj i₀) with hXm
    have hDX : D ≤ Xm := fun x hx => ⟨Pi.single i₀ x, hX1 (single_mem_blk hm hx), by simp⟩
    have hXD : Xm ≤ D' := by
      rintro _ ⟨w, hw, rfl⟩
      exact (hX2 hw).1 i₀ rfl
    have hXi : ∀ g, ∀ x ∈ Xm, slotRepK ρ m g x ∈ Xm := by
      rintro g _ ⟨w, hw, rfl⟩
      exact ⟨stdRepK ρ e g w, hX g w hw, rfl⟩
    rcases hs.simple Xm hDX hXD hXi with h | h
    · left
      refine le_antisymm (fun w hw => ⟨fun i hi => ?_, (hX2 hw).2⟩) hX1
      have : i = i₀ := Fin.ext hi
      subst this
      rw [← h]
      exact ⟨w, hw, rfl⟩
    · right
      refine le_antisymm hX2 fun w' hw' => ?_
      have hm' : w' i₀ ∈ Xm := by rw [h]; exact hw'.1 i₀ rfl
      obtain ⟨w, hw, hww⟩ := hm'
      have hd : w' - w ∈ blk m D := by
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · have : i = i₀ := Fin.ext hi
          subst this
          have : w' i₀ - w i₀ = 0 := by
            rw [← hww]
            exact sub_self _
          rw [Pi.sub_apply, this]
          exact D.zero_mem
        · rw [Pi.sub_apply, hw'.2 i hi, (hX2 hw).2 i hi, sub_zero]
      have := X.add_mem (hX1 hd) hw
      rwa [sub_add_cancel] at this

variable {e : ℕ}

omit [Fintype K] in
/-- **A trivial slot factor is good.** -/
theorem goodFac_blk_triv {m : ℕ} {D D' : Submodule K (Matrix (Fin n) (Fin n) K)}
    (htriv : ∀ c ∈ D', ∀ g, slotRepK ρ m g c - c ∈ D) :
    GoodFac ρ (stdRep 2 ρ e) (blk m D').toAddSubgroup (blk m D).toAddSubgroup := by
  refine goodFac_triv ρ fun w hw g => ⟨fun i hi => ?_, fun i hi => ?_⟩
  · change stdRep 2 ρ e g w i - w i ∈ D
    rw [stdRep_slot]
    have := htriv _ (hw.1 i hi) g
    rwa [hi]
  · change stdRep 2 ρ e g w i - w i = 0
    rw [stdRep_slot, hw.2 i hi, map_zero, sub_zero]

/-- **A `K`-simple slot factor embedding into a slot subquotient with fixed denominator is
good.** -/
theorem goodFac_blk_embed {m : ℕ} (hm : m < e) {D D' : Submodule K (Matrix (Fin n) (Fin n) K)}
    (hs : IsSimpleSubquot (slotRepK ρ m) D' D) {Z Q : AddSubgroup (Matrix (Fin n) (Fin n) K)}
    (hemb : EmbedsAdd (slotRep ρ m) D'.toAddSubgroup D.toAddSubgroup (slotRep ρ m) Z Q)
    (hQ : Q ≤ fixedSub (slotRep ρ m)) :
    GoodFac ρ (stdRep 2 ρ e) (blk m D').toAddSubgroup (blk m D).toAddSubgroup := by
  set i₀ : Fin e := ⟨m, hm⟩
  obtain ⟨f, -, hfinj, hfP, hfeq⟩ := hemb
  set s : Matrix (Fin n) (Fin n) K →+ (Fin e → Matrix (Fin n) (Fin n) K) :=
    AddMonoidHom.single (fun _ : Fin e => Matrix (Fin n) (Fin n) K) i₀ with hs_def
  set Q' : AddSubgroup (Fin e → Matrix (Fin n) (Fin n) K) := Q.map s
  have hsg : ∀ g y, stdRep 2 ρ e g (s y) = s (slotRep ρ m g y) := fun g y =>
    stdRep_single ρ g i₀ y
  have hQ' : Q' ≤ fixedSub (stdRep 2 ρ e) := by
    rintro _ ⟨q, hq, rfl⟩ g
    rw [hsg, hQ hq g]
  let f' : (Fin e → Matrix (Fin n) (Fin n) K) →+ (Fin e → Matrix (Fin n) (Fin n) K) :=
    s.comp (f.comp (Pi.evalAddMonoidHom _ i₀))
  have hf' : ∀ w, f' w = s (f (w i₀)) := fun _ => rfl
  refine goodFac_embed ρ 2 (stdRepK ρ e) (toIntRep_stdRepK ρ e) (blk_simple ρ hm hs)
    (Z := ⊤) (Q := Q') ⟨f', fun _ _ => AddSubgroup.mem_top _, fun w hw hfw => ?_,
      fun w hw => ?_, fun g w hw => ?_⟩ hQ'
  · obtain ⟨q, hq, hqw⟩ := hfw
    rw [hf'] at hqw
    have hq' : q = f (w i₀) :=
      Pi.single_injective (M := fun _ : Fin e => Matrix (Fin n) (Fin n) K) i₀ hqw
    refine ⟨fun i hi => ?_, hw.2⟩
    have : i = i₀ := Fin.ext hi
    subst this
    exact hfinj _ (hw.1 _ rfl) (hq' ▸ hq)
  · exact ⟨f (w i₀), hfP _ (hw.1 i₀ rfl), rfl⟩
  · rw [hf', hf', hsg, ← map_sub]
    refine ⟨_, hfeq g _ (hw.1 i₀ rfl), ?_⟩
    rw [stdRep_slot]

/-- **A `K`-simple slot factor that is an image of the natural module is good.** -/
theorem goodFac_blk_nat {m : ℕ} (hm : m < e) {D D' : Submodule K (Matrix (Fin n) (Fin n) K)}
    (hs : IsSimpleSubquot (slotRepK ρ m) D' D) (ψ : (Fin n → K) →+ Matrix (Fin n) (Fin n) K)
    (hψM : ∀ v, ψ v ∈ D')
    (hψeq : ∀ g v, ψ ((ρ g : Matrix (Fin n) (Fin n) K) *ᵥ v) - slotRepK ρ m g (ψ v) ∈ D)
    (hψs : ∀ c ∈ D', ∃ v, ψ v - c ∈ D) :
    GoodFac ρ (stdRep 2 ρ e) (blk m D').toAddSubgroup (blk m D).toAddSubgroup := by
  set i₀ : Fin e := ⟨m, hm⟩
  set s : Matrix (Fin n) (Fin n) K →+ (Fin e → Matrix (Fin n) (Fin n) K) :=
    AddMonoidHom.single (fun _ : Fin e => Matrix (Fin n) (Fin n) K) i₀ with hs_def
  refine goodFac_nat ρ 2 (stdRepK ρ e) (toIntRep_stdRepK ρ e) (blk_simple ρ hm hs) (s.comp ψ)
    (fun v => single_mem_blk hm (hψM v)) (fun g v => ?_) (fun c hc => ?_)
  · have e1 : stdRepK ρ e g (s (ψ v)) = s (slotRepK ρ m g (ψ v)) := stdRep_single ρ g i₀ (ψ v)
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [e1, ← map_sub]
    exact single_mem_blk hm (hψeq g v)
  · obtain ⟨v, hv⟩ := hψs (c i₀) (hc.1 i₀ rfl)
    refine ⟨v, fun i hi => ?_, fun i hi => ?_⟩
    · have : i = i₀ := Fin.ext hi
      subst this
      simpa [s] using hv
    · have hne : i ≠ i₀ := fun h => by rw [h] at hi; exact lt_irrefl _ hi
      simp [s, Pi.single_eq_of_ne hne, hc.2 i hi]

omit [Fintype K] in
/-- **If every slot is good, every simple subquotient of `E` without type images embeds into
`E/E^G`.** -/
theorem goodFac_std
    (hslot : ∀ m < e, GoodFac ρ (stdRep 2 ρ e) (blk m ⊤).toAddSubgroup (blk m ⊥).toAddSubgroup) :
    ∀ X₁ X₀ : AddSubgroup (Fin e → Matrix (Fin n) (Fin n) K),
      IsSimpleAdd (stdRep 2 ρ e) X₁ X₀ → StdNoType ρ (stdRep 2 ρ e) X₁ X₀ →
        EmbedsAdd (stdRep 2 ρ e) X₁ X₀ (stdRep 2 ρ e) ⊤ (fixedSub (stdRep 2 ρ e)) := by
  have hbot : ∀ m : ℕ, IsInv (stdRep 2 ρ e) (blk (e := e) m ⊥).toAddSubgroup := fun m =>
    blk_isInv ρ fun g x hx => by
      rw [(Submodule.mem_bot K).1 hx, map_zero]; exact Submodule.zero_mem _
  have key : ∀ k ≤ e, GoodFac ρ (stdRep 2 ρ e) (blk k ⊥).toAddSubgroup
      (blk 0 ⊥).toAddSubgroup := by
    intro k
    induction k with
    | zero => exact fun _ => goodFac_self ρ _
    | succ k ih =>
      intro hk
      have h1 := hslot k (by omega)
      rw [blk_top] at h1
      exact goodFac_trans ρ (hbot k) h1 (ih (by omega))
  have := key e le_rfl
  rw [blk_e_bot, blk_zero_bot, Submodule.top_toAddSubgroup, Submodule.bot_toAddSubgroup] at this
  exact goodFac_top_bot ρ this

end GroupIso.W21CogenSU
