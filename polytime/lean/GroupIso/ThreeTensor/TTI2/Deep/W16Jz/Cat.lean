import GroupIso.ThreeTensor.TTI2.Deep.W16Jz.Valid

/-!
# The invariant pairings form a controlled catalogue

`evaluation:controlled-catalogue` for the catalogue `B_0, B_1, B_2` of
`jzCat C I` (`tensor:pairing-map-its-parameters`: "These fields, bases of `Hom_D(V_j^*, V_ℓ)`, and generator
actions are obtained from the given natural coordinates by linear equations. The sum of their
prime-field dimensions is `O(d)`, and their joint image is solvable. They therefore form a
controlled catalogue"): each `B_i` is one summand (none if `B_i = 0`) fixed by `H`; the image of
`H` on `B_i` has at most `p^{2 dim B_i} ≤ p^{2d}` elements (`JzFacts.card`, from
`W16Jz.card_range_le`); `Σ_i dim B_i ≤ 3d` (`JzFacts.dim`); and the joint image has at most
`p^{6d}` elements, so its simple sections have order at most `p^{C' d}` for `C' ≥ 6`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W16Jz

open Matrix
open GroupIso.Deg2 (CataloguePres CatalogueOK dimFn SimpleSectionBound)
open GroupIso.W9Deep (othJ othL)
open GroupIso.W10DeepG2 (unitRows spanVecs_unitRows simpleSectionBound_of_card
  ncard_range_le_of_factor range_toLin'_hom)
open GroupIso.ThreeTensor.TTI (rootShape)

section Generic

variable {p : ℕ} [Fact p.Prime]

/-- A catalogue module with one summand (none if it is zero) is an internal direct sum of
nonzero summands. -/
theorem gen_mod (L : List (List FVec)) (n e : ℕ)
    (hL : L = if e = 0 then [] else [unitRows e]) (hn : n = e) :
    DirectSum.IsInternal (fun α : Fin L.length => spanVecs (decFp p) n (L.getD α [])) ∧
      ∀ α : Fin L.length, spanVecs (decFp p) n (L.getD α []) ≠ ⊥ := by
  subst hn
  by_cases he : n = 0
  · simp only [he, ↓reduceIte] at hL
    subst hL
    have : Subsingleton (Fin ([] : List (List FVec)).length) := ⟨fun a => absurd a.2 (by simp)⟩
    refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_subsingleton _) ?_, fun α => absurd α.2 (by simp)⟩
    rw [eq_top_iff]
    intro x _
    have : x = 0 := funext fun i => absurd i.2 (by omega)
    rw [this]
    exact Submodule.zero_mem _
  · simp only [he, ↓reduceIte] at hL
    subst hL
    have hsub : ∀ α : Fin [unitRows n].length, (α : ℕ) = 0 := fun α => by
      have h : (α : ℕ) < 1 := α.2; omega
    have : Subsingleton (Fin [unitRows n].length) := ⟨fun a b => Fin.ext (by rw [hsub a, hsub b])⟩
    have htop : ∀ α : Fin [unitRows n].length,
        spanVecs (decFp p) n ([unitRows n].getD α []) = ⊤ := by
      intro α
      rw [hsub α]
      exact spanVecs_unitRows rfl
    refine ⟨DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (iSupIndep_subsingleton _) ?_, fun α => ?_⟩
    · rw [eq_top_iff]
      exact le_trans (htop ⟨0, by simp⟩).symm.le (le_iSup_of_le ⟨0, by simp⟩ le_rfl)
    · rw [htop α]
      have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      exact top_ne_bot

/-- The identity permutation of the summands. -/
theorem gen_perm (l : List ℕ) (k e : ℕ) (hl : l = if e = 0 then [] else [0])
    (hk : k = (if e = 0 then ([] : List (List FVec)) else [unitRows e]).length) :
    PermRep k l 1 := by
  by_cases he : e = 0
  · simp only [he, ↓reduceIte] at hl hk
    subst hl; subst hk
    exact ⟨rfl, fun i => absurd i.2 (by simp)⟩
  · simp only [he, ↓reduceIte] at hl hk
    subst hl; subst hk
    refine ⟨rfl, fun i => ?_⟩
    have hi : (i : ℕ) = 0 := by have h : (i : ℕ) < 1 := i.2; omega
    rw [Equiv.Perm.one_apply, hi]; rfl

/-- The summands are preserved by the invertible matrices of the group. -/
theorem gen_inv {G : Type*} [Group G] (L : List (List FVec)) (n e : ℕ)
    (hL : L = if e = 0 then [] else [unitRows e]) (hn : n = e)
    (φ : G →* Matrix (Fin n) (Fin n) (ZMod p)) (g : G) (α : Fin L.length) :
    (spanVecs (decFp p) n (L.getD α [])).map (Matrix.toLin' (φ g)) =
      spanVecs (decFp p) n (L.getD α []) := by
  subst hn
  by_cases he : n = 0
  · simp only [he, ↓reduceIte] at hL
    subst hL
    exact absurd α.2 (by simp)
  · simp only [he, ↓reduceIte] at hL
    subst hL
    have hα : (α : ℕ) = 0 := by have h : (α : ℕ) < 1 := α.2; omega
    rw [hα]
    show (spanVecs (decFp p) n (unitRows n)).map _ = spanVecs (decFp p) n (unitRows n)
    rw [spanVecs_unitRows rfl, Submodule.map_top]
    exact range_toLin'_hom φ g

end Generic

variable {C : ℕ} {I : QTMTInst} [Fact I.field.p.Prime]
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}

theorem jz_take3 (C : ℕ) (I : QTMTInst) :
    ((jzInst C I).dims.take 3).sum = I.d 0 + I.d 1 + I.d 2 := by
  simp [jzInst]; ring

theorem jz_drop3 (C : ℕ) (I : QTMTInst) :
    ((jzInst C I).dims.drop 3).sum = eB C I 0 + eB C I 1 + eB C I 2 := by
  simp [jzInst]; ring

/-- The image of a summand stabilizer is at most the image of `H`. -/
theorem stab_le (hF : JzFacts C I ρ) (t : ℕ) (α : Fin ((jzCat C I).nSummands t))
    (σt : genGroup I.m I.gens →* Equiv.Perm (Fin ((jzCat C I).nSummands t))) :
    (Set.range fun h : {h : genGroup I.m I.gens // σt h α = α} =>
      fun v : spanVecs (decFp I.field.p) (dimFn (jzInst C I).dims (3 + t))
        (((jzCat C I).summands.getD t []).getD α []) =>
          (rhoJz hF.binv (3 + t) h.1).mulVec v.1).ncard ≤
      Nat.card (Set.range (rhoJz hF.binv (3 + t))) :=
  ncard_range_le_of_factor (rhoJz hF.binv (3 + t)) (fun M v => M *ᵥ Subtype.val v)
    (fun h => h.1) (fun _ => rfl)

theorem card_rhoJz (hF : JzFacts C I ρ) (t : ℕ) (ht : t < 3) :
    Nat.card (Set.range (rhoJz hF.binv (3 + t))) ≤ I.field.p ^ (2 * eB C I t) := by
  interval_cases t
  · exact hF.card 0 (by norm_num)
  · exact hF.card 1 (by norm_num)
  · exact hF.card 2 (by norm_num)

/-- **The invariant pairings form a controlled catalogue** with `κ = 3`, `β = 2` and every
threshold constant `C' ≥ 6`. -/
theorem jz_catalogue (hρ : I.RepOK (decFp I.field.p) ρ) (hF : JzFacts C I ρ)
    (hlen : I.reps.length = I.gens.length) (h3 : 3 ≤ I.dims.length) {C' : ℕ} (hC' : 6 ≤ C')
    (ρ' : (i : ℕ) → (jzInst C I).H →*
      Matrix (Fin ((jzInst C I).d i)) (Fin ((jzInst C I).d i)) (ZMod I.field.p))
    (hρ' : (jzInst C I).RepOK (decFp I.field.p) ρ') :
    CatalogueOK I.field.p I.m I.gens (jzInst C I).dims 3 (jzCat C I) ρ' 3 2 C' := by
  have hρJ := repOK_rhoJz (C := C) hF.binv hρ hlen h3
  obtain rfl : ρ' = rhoJz hF.binv := GroupIso.Deg2.Alg.rep_unique hρ' hρJ
  have hp := (Fact.out : I.field.p.Prime)
  set d := I.d 0 + I.d 1 + I.d 2 with hd
  have hdim : ∀ t < 3, eB C I t ≤ d := by
    intro t ht
    have := hF.dim t ht
    have hj : othJ t = 0 ∨ othJ t = 1 := by unfold othJ; split_ifs <;> simp
    rcases hj with h | h <;> rw [h] at this <;> omega
  have hcard : ∀ t < 3, Nat.card (Set.range (rhoB hF.binv t)) ≤ I.field.p ^ (2 * d) :=
    fun t ht => (hF.card t ht).trans (Nat.pow_le_pow_right hp.pos (by have := hdim t ht; omega))
  have hsum : eB C I 0 + eB C I 1 + eB C I 2 ≤ 3 * (I.d 0 + I.d 1 + I.d 2) := by
    have := hdim 0 (by norm_num); have := hdim 1 (by norm_num); have := hdim 2 (by norm_num)
    omega
  dsimp only [CatalogueOK]
  rw [jz_take3, jz_drop3]
  refine ⟨rfl, rfl, ?_, ⟨fun _ => 1, ?_, ?_, ?_⟩, fun ℓ hℓ => absurd hℓ (by simp [jzCat,
    CataloguePres.nL]), hsum, ?_⟩
  · intro t ht
    have ht' : t < 3 := ht
    interval_cases t
    · exact gen_mod _ _ (eB C I 0) rfl rfl
    · exact gen_mod _ _ (eB C I 1) rfl rfl
    · exact gen_mod _ _ (eB C I 2) rfl rfl
  · intro t ht g hg π hπ
    have ht' : t < 3 := ht
    have e : ((jzCat C I).perms.getD g []) = [catPerm C I 0, catPerm C I 1, catPerm C I 2] := by
      show (I.gens.map fun _ => [catPerm C I 0, catPerm C I 1, catPerm C I 2]).getD g [] = _
      rw [getD_map_lt' _ _ _ [] hg]
    rw [e]
    interval_cases t
    · exact gen_perm _ _ (eB C I 0) rfl rfl
    · exact gen_perm _ _ (eB C I 1) rfl rfl
    · exact gen_perm _ _ (eB C I 2) rfl rfl
  · intro t ht h α
    have ht' : t < 3 := ht
    interval_cases t
    · exact gen_inv _ _ (eB C I 0) rfl rfl (rhoB hF.binv 0) h α
    · exact gen_inv _ _ (eB C I 1) rfl rfl (rhoB hF.binv 1) h α
    · exact gen_inv _ _ (eB C I 2) rfl rfl (rhoB hF.binv 2) h α
  · intro t ht α
    have ht' : t < 3 := ht
    exact (stab_le hF t α 1).trans ((card_rhoJz hF t ht').trans
      (Nat.pow_le_pow_right hp.pos (by have := hdim t ht'; omega)))
  · -- the joint image is small
    refine simpleSectionBound_of_card ?_
    let i0 : Fin ((jzCat C I).nR + (jzCat C I).nL) := ⟨0, by simp [jzCat, CataloguePres.nL]⟩
    let i1 : Fin ((jzCat C I).nR + (jzCat C I).nL) := ⟨1, by simp [jzCat, CataloguePres.nL]⟩
    let i2 : Fin ((jzCat C I).nR + (jzCat C I).nL) := ⟨2, by simp [jzCat, CataloguePres.nL]⟩
    have hall : ∀ i : Fin ((jzCat C I).nR + (jzCat C I).nL), i = i0 ∨ i = i1 ∨ i = i2 := by
      intro i
      have := i.2
      simp only [jzCat, CataloguePres.nL, List.length_nil, add_zero] at this
      rcases i with ⟨_ | _ | _ | k, hk⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exfalso; simp only [jzCat, CataloguePres.nL, List.length_nil, add_zero] at hk; omega
    let F : (MonoidHom.pi fun i : Fin ((jzCat C I).nR + (jzCat C I).nL) =>
        rhoJz hF.binv (3 + i)).toHomUnits.range →
        Set.range (rhoB hF.binv 0) × Set.range (rhoB hF.binv 1) × Set.range (rhoB hF.binv 2) :=
      fun u => (⟨u.1.val i0, by obtain ⟨h, hh⟩ := u.2; exact ⟨h, congrArg (fun x => x.val i0) hh⟩⟩,
        ⟨u.1.val i1, by obtain ⟨h, hh⟩ := u.2; exact ⟨h, congrArg (fun x => x.val i1) hh⟩⟩,
        ⟨u.1.val i2, by obtain ⟨h, hh⟩ := u.2; exact ⟨h, congrArg (fun x => x.val i2) hh⟩⟩)
    have hF' : Function.Injective F := by
      intro u v huv
      simp only [F, Prod.mk.injEq] at huv
      obtain ⟨e0, e1, e2⟩ := huv
      refine Subtype.ext (Units.ext (funext fun i => ?_))
      rcases hall i with rfl | rfl | rfl
      · exact congrArg Subtype.val e0
      · exact congrArg Subtype.val e1
      · exact congrArg Subtype.val e2
    calc Nat.card _ ≤ Nat.card (Set.range (rhoB hF.binv 0) × Set.range (rhoB hF.binv 1) ×
          Set.range (rhoB hF.binv 2)) := Nat.card_le_card_of_injective F hF'
      _ = Nat.card (Set.range (rhoB hF.binv 0)) * (Nat.card (Set.range (rhoB hF.binv 1)) *
          Nat.card (Set.range (rhoB hF.binv 2))) := by rw [Nat.card_prod, Nat.card_prod]
      _ ≤ I.field.p ^ (2 * d) * (I.field.p ^ (2 * d) * I.field.p ^ (2 * d)) :=
          Nat.mul_le_mul (hcard 0 (by norm_num))
            (Nat.mul_le_mul (hcard 1 (by norm_num)) (hcard 2 (by norm_num)))
      _ = I.field.p ^ (6 * d) := by rw [← pow_add, ← pow_add]; ring_nf
      _ ≤ I.field.p ^ (C' * d) := Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_right _ hC')

end GroupIso.W16Jz
