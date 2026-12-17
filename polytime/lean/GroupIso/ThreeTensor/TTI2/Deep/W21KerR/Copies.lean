import GroupIso.ThreeTensor.TTI2.Deep.W21KerR.Flag
import GroupIso.MatrixGroup.LC.SelClassical

/-!
# The copies of a natural block module as natural layers

Item 1 of `thm:large-component` gives explicit coordinates
`W_s = U/L ≅ X_s^{⊕ m}` of an unbounded block; when `X_s` is the natural module of a classical
group (the definition of a standard module, `matrix:step-1-invariant-subspaces-imprimitive-systems`), the copies of `X_s` give a flag
of `W_s` whose layers are natural modules. This is the refinement step in the proof of
`W20KerR.orig_blocks` (`tensor:restriction-c-r`).

* `coords_indep`: the coordinate vectors `w a l` are linearly independent modulo `L`
  (`CoordsOK`: they span `U` modulo `L`, and their number is `dim U/L`).
* `exists_pi_of_natural`: the matrices of a classical natural module give a homomorphism to
  `GL(a, K)` with classical image, along any surjection onto the acting group.
* `copies_goodFlag`: the flag `L ≤ L + ⟨w 0 ·⟩ ≤ L + ⟨w 0 ·, w 1 ·⟩ ≤ ⋯ ≤ U` is good when
  one `Q_{j₀}` acts on the copies through a natural module and the others act trivially on `U/L`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21KerR

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel Matrix Module

/-- The action of `Γ` on `F_p^n` through `ψ`. -/
def actJ {p n : ℕ} {Γ : Type*} [Group Γ] (ψ : Γ →* GLin (ZMod p) (Vec p n)) :
    Γ → Vec p n →ₗ[ZMod p] Vec p n :=
  fun h => (ψ h : Vec p n →ₗ[ZMod p] Vec p n)

section Indep

variable {p n : ℕ} [Fact p.Prime]

/-- The coordinate family `(a, l) ↦ w a l` as a function on `Fin m × Fin n'`. -/
noncomputable def cvec (w : List (List FVec)) : Fin (coordM w) × Fin (coordN w) → Vec p n :=
  fun al => coordVec (p := p) (d := n) w al.1 al.2

/-- **The coordinate vectors are linearly independent modulo `L`.** -/
theorem coords_indep {L U : Submodule (ZMod p) (Vec p n)} (hLU : L ≤ U) {w : List (List FVec)}
    (hco : CoordsOK L U (finrank (ZMod p) U - finrank (ZMod p) L) w)
    (c : Fin (coordM w) × Fin (coordN w) → ZMod p)
    (hc : Fintype.linearCombination (ZMod p) (cvec (p := p) (n := n) w) c ∈ L) : c = 0 := by
  classical
  set Φ := Fintype.linearCombination (ZMod p) (cvec (p := p) (n := n) w)
  set Φ' := L.mkQ ∘ₗ Φ
  have hset : {v | ∃ a < coordM w, ∃ k < coordN w, coordVec (p := p) (d := n) w a k = v} =
      Set.range (cvec (p := p) (n := n) w) := by
    ext v
    constructor
    · rintro ⟨a, ha, k, hk, rfl⟩; exact ⟨(⟨a, ha⟩, ⟨k, hk⟩), rfl⟩
    · rintro ⟨⟨a, k⟩, rfl⟩; exact ⟨a, a.2, k, k.2, rfl⟩
  have hrange : LinearMap.range Φ' = U.map L.mkQ := by
    rw [LinearMap.range_comp, Fintype.range_linearCombination, ← hco.span, hset,
      Submodule.map_sup, Submodule.mkQ_map_self, bot_sup_eq]
  have hfU : finrank (ZMod p) (U.map L.mkQ) + finrank (ZMod p) L = finrank (ZMod p) U := by
    have h := LinearMap.finrank_range_add_finrank_ker (L.mkQ.domRestrict U)
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, Submodule.ker_mkQ,
      (Submodule.comapSubtypeEquivOfLe hLU).finrank_eq] at h
    exact h
  have hdom : finrank (ZMod p) (Fin (coordM w) × Fin (coordN w) → ZMod p) =
      finrank (ZMod p) U - finrank (ZMod p) L := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, hco.card]
  have hker := LinearMap.finrank_range_add_finrank_ker Φ'
  rw [hrange, hdom] at hker
  have h0 : finrank (ZMod p) (LinearMap.ker Φ') = 0 := by omega
  have hbot : LinearMap.ker Φ' = ⊥ := Submodule.finrank_eq_zero.1 h0
  have : c ∈ LinearMap.ker Φ' := by
    rw [LinearMap.mem_ker]
    show L.mkQ (Φ c) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hc
  rw [hbot] at this
  exact this

end Indep

section Pi

variable {p : ℕ} [Fact p.Prime]

/-- **The natural matrices as a homomorphism**: if `ρ` is a classical natural module, then along
a surjection `φ : Q → S` the matrices of `ρ ∘ φ` in the natural coordinates `e` form a
homomorphism `π : Q → GL(a, K)` with classical image. -/
theorem exists_pi_of_natural {S Q X : Type*} [Group S] [Group Q] [AddCommGroup X]
    [Module (ZMod p) X] (ρ : S →* (X →ₗ[ZMod p] X)) (hρ : IsClassicalNatural 0 0 ρ)
    (φ : Q →* S) (hφ : Function.Surjective φ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod p) K) (a : ℕ)
      (e : X ≃ₗ[ZMod p] (Fin a → K)) (π : Q →* GL (Fin a) K),
      IsClassicalMatrixGroup 0 0 π.range ∧
      ∀ q y, e (ρ (φ q) (e.symm y)) =
        ((π q : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ y := by
  classical
  obtain ⟨K, _, _, _, a, e, T, hT, h1, h2⟩ := hρ
  choose θ hθT hθ using h1
  have hmul : ∀ g h, θ (g * h) = θ g * θ h := by
    intro g h
    apply glin_ext_mulVec
    intro y
    rw [← hθ, Units.val_mul, ← Matrix.mulVec_mulVec, ← hθ, ← hθ, map_mul,
      mul_apply_eq_comp, LinearEquiv.symm_apply_apply]
  have hone : θ 1 = 1 := by
    apply glin_ext_mulVec
    intro y
    rw [← hθ, map_one, one_apply_eq_self, LinearEquiv.apply_symm_apply, Units.val_one,
      Matrix.one_mulVec]
  let θ' : S →* GL (Fin a) K := { toFun := θ, map_one' := hone, map_mul' := hmul }
  refine ⟨K, inferInstance, inferInstance, inferInstance, a, e, θ'.comp φ, ?_,
    fun q y => (hθ (φ q) y)⟩
  have hr : (θ'.comp φ).range = T := by
    ext g
    constructor
    · rintro ⟨q, rfl⟩; exact hθT (φ q)
    · intro hg
      obtain ⟨s, hs⟩ := h2 g hg
      obtain ⟨q, rfl⟩ := hφ s
      refine ⟨q, ?_⟩
      apply glin_ext_mulVec
      intro y
      show (θ (φ q) : Matrix (Fin a) (Fin a) K) *ᵥ y = _
      rw [← hθ, hs]
  rw [hr]; exact hT

end Pi

section Copies

variable {p n : ℕ} [Fact p.Prime] {Γ : Type*} [Group Γ] (ψ : Γ →* GLin (ZMod p) (Vec p n))
  {O : Subgroup Γ} {r : ℕ} {Q : Fin r → Subgroup Γ}

/-- The flag of the first `k` copies. -/
noncomputable def copyF (L : Submodule (ZMod p) (Vec p n)) (w : List (List FVec)) (k : ℕ) :
    Submodule (ZMod p) (Vec p n) :=
  L ⊔ Submodule.span (ZMod p)
    {u | ∃ a < k, ∃ l < coordN w, coordVec (p := p) (d := n) w a l = u}

/-- The `k`-th copy as a linear map. -/
noncomputable def copyL (w : List (List FVec)) (k : ℕ) :
    (Fin (coordN w) → ZMod p) →ₗ[ZMod p] Vec p n :=
  Fintype.linearCombination (ZMod p) fun l : Fin (coordN w) => coordVec (p := p) (d := n) w k l

theorem copyL_apply (w : List (List FVec)) (k : ℕ) (c : Fin (coordN w) → ZMod p) :
    copyL (p := p) (n := n) w k c = ∑ l, c l • coordVec (p := p) (d := n) w k l := rfl

theorem mem_copyF {L : Submodule (ZMod p) (Vec p n)} {w : List (List FVec)} {k a l : ℕ}
    (ha : a < k) (hl : l < coordN w) : coordVec (p := p) (d := n) w a l ∈ copyF L w k :=
  Submodule.mem_sup_right (Submodule.subset_span ⟨a, ha, l, hl, rfl⟩)

theorem copyL_mem {L : Submodule (ZMod p) (Vec p n)} {w : List (List FVec)} {k j : ℕ}
    (hk : k < j) (c : Fin (coordN w) → ZMod p) :
    copyL (p := p) (n := n) w k c ∈ copyF L w j := by
  rw [copyL_apply]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (mem_copyF hk l.2)

theorem copyF_zero (L : Submodule (ZMod p) (Vec p n)) (w : List (List FVec)) :
    copyF L w 0 = L :=
  le_antisymm (sup_le le_rfl (Submodule.span_le.2 fun _ ⟨a, ha, _⟩ => absurd ha (by omega)))
    le_sup_left

theorem copyF_mono (L : Submodule (ZMod p) (Vec p n)) (w : List (List FVec)) {k j : ℕ}
    (h : k ≤ j) : copyF L w k ≤ copyF L w j :=
  sup_le_sup_left (Submodule.span_mono (by
    rintro _ ⟨a, ha, l, hl, e⟩; exact ⟨a, by omega, l, hl, e⟩)) _

theorem copyF_le {L U : Submodule (ZMod p) (Vec p n)} (hLU : L ≤ U) {w : List (List FVec)}
    {ds : ℕ}
    (hco : CoordsOK L U ds w) {k : ℕ} (hk : k ≤ coordM w) : copyF L w k ≤ U :=
  sup_le hLU (Submodule.span_le.2 (by
    rintro _ ⟨a, ha, l, hl, rfl⟩; exact hco.mem a (by omega) l hl))

/-- The span of the first `k` copies is the image of the coefficient vectors vanishing on the
copies `≥ k`. -/
theorem span_copies {w : List (List FVec)} {k : ℕ} (hk : k ≤ coordM w) {s : Vec p n}
    (hs : s ∈ Submodule.span (ZMod p)
      {u | ∃ a < k, ∃ l < coordN w, coordVec (p := p) (d := n) w a l = u}) :
    ∃ d : Fin (coordM w) × Fin (coordN w) → ZMod p,
      (∀ al, k ≤ (al.1 : ℕ) → d al = 0) ∧
      Fintype.linearCombination (ZMod p) (cvec (p := p) (n := n) w) d = s := by
  classical
  induction hs using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, ha, l, hl, rfl⟩ := hu
    refine ⟨Pi.single (⟨a, by omega⟩, ⟨l, hl⟩) 1, fun al hal => ?_, ?_⟩
    · refine Pi.single_eq_of_ne ?_ _
      rintro rfl; simp at hal; omega
    · rw [Fintype.linearCombination_apply_single, one_smul]; rfl
  | zero => exact ⟨0, fun _ _ => rfl, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, e₁⟩ := hx
    obtain ⟨d₂, h₂, e₂⟩ := hy
    exact ⟨d₁ + d₂, fun al hal => by simp [h₁ al hal, h₂ al hal],
      by rw [map_add, e₁, e₂]⟩
  | smul c x _ hx =>
    obtain ⟨d, h, e⟩ := hx
    exact ⟨c • d, fun al hal => by simp [h al hal], by rw [map_smul, e]⟩

/-- A copy meets the span of the earlier copies (modulo `L`) only in `0`. -/
theorem copyL_indep {L U : Submodule (ZMod p) (Vec p n)} (hLU : L ≤ U) {w : List (List FVec)}
    (hco : CoordsOK L U (finrank (ZMod p) U - finrank (ZMod p) L) w) {k : ℕ}
    (hk : k < coordM w) (c : Fin (coordN w) → ZMod p)
    (hc : copyL (p := p) (n := n) w k c ∈ copyF L w k) : c = 0 := by
  classical
  obtain ⟨l₀, hl₀, s, hs, hls⟩ := Submodule.mem_sup.1 hc
  obtain ⟨d, hd0, hds⟩ := span_copies hk.le hs
  let c' : Fin (coordM w) × Fin (coordN w) → ZMod p :=
    fun al => if (al.1 : ℕ) = k then c al.2 else 0
  have hc' : Fintype.linearCombination (ZMod p) (cvec (p := p) (n := n) w) c' =
      copyL (p := p) (n := n) w k c := by
    rw [Fintype.linearCombination_apply, copyL_apply, Fintype.sum_prod_type,
      Finset.sum_eq_single (⟨k, hk⟩ : Fin (coordM w))]
    · simp [c', cvec]
    · intro b _ hb
      refine Finset.sum_eq_zero fun l _ => ?_
      have : (b : ℕ) ≠ k := fun h => hb (Fin.ext h)
      simp [c', this]
    · simp
  have hz := coords_indep hLU hco (c' - d) (by
    rw [map_sub, hc', ← hls, hds]
    have e : l₀ + s - s = l₀ := by abel
    rw [e]; exact hl₀)
  funext l
  have := congrFun hz (⟨k, hk⟩, l)
  have h1 : c' (⟨k, hk⟩, l) = c l := by simp [c']
  have h2 : d (⟨k, hk⟩, l) = 0 := hd0 (⟨k, hk⟩, l) (le_refl k)
  rw [Pi.sub_apply, h1, h2, sub_zero] at this
  exact this

/-- The next copy fills the layer modulo the earlier copies. -/
theorem copyF_succ_le (L : Submodule (ZMod p) (Vec p n)) (w : List (List FVec)) (k : ℕ) :
    copyF L w (k + 1) ≤ copyF L w k ⊔ LinearMap.range (copyL (p := p) (n := n) w k) := by
  classical
  refine sup_le (le_sup_left.trans le_sup_left) (Submodule.span_le.2 ?_)
  rintro _ ⟨a, ha, l, hl, rfl⟩
  rcases Nat.lt_or_ge a k with h | h
  · exact Submodule.mem_sup_left (mem_copyF h hl)
  · obtain rfl : a = k := by omega
    refine Submodule.mem_sup_right ⟨Pi.single ⟨l, hl⟩ 1, ?_⟩
    rw [copyL, Fintype.linearCombination_apply_single, one_smul]

/-- The action on a copy in the coordinates of `CoordRep`. -/
theorem copyL_act {L : Submodule (ZMod p) (Vec p n)} {S : Subgroup (GLin (ZMod p) (Vec p n))}
    {w : List (List FVec)} {x : S →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)}
    (hx : CoordRep L S w x) (s : S) {k : ℕ} (hk : k < coordM w) (c : Fin (coordN w) → ZMod p) :
    ((s : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n)
        (copyL (p := p) (n := n) w k c) -
      copyL (p := p) (n := n) w k (x s *ᵥ c) ∈ L := by
  have e : copyL (p := p) (n := n) w k (x s *ᵥ c) =
      ∑ l, c l • ∑ l', x s l' l • coordVec (p := p) (d := n) w k l' := by
    rw [copyL_apply]
    simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
    rw [mul_comm]
  rw [e, copyL_apply, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul, ← smul_sub]
  exact Submodule.smul_mem _ _ (hx s k hk l)

/-- **The flag of copies is good.** -/
theorem copies_goodFlag {L U : Submodule (ZMod p) (Vec p n)} (hLU : L ≤ U) {w : List (List FVec)}
    (hco : CoordsOK L U (finrank (ZMod p) U - finrank (ZMod p) L) w)
    {S : Subgroup (GLin (ZMod p) (Vec p n))}
    (x : S →* Matrix (Fin (coordN w)) (Fin (coordN w)) (ZMod p)) (hx : CoordRep L S w x)
    (j₀ : Fin r) (hqS : ∀ q ∈ Q j₀, ψ q ∈ S)
    (hLq : ∀ j, ∀ q ∈ Q j, ∀ v ∈ L, actJ ψ q v ∈ L)
    (hO : ∀ o ∈ O, ∀ v ∈ U, actJ ψ o v - v ∈ L)
    (hoth : ∀ j, j ≠ j₀ → ∀ q ∈ Q j, ∀ v ∈ U, actJ ψ q v - v ∈ L)
    {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K] {a : ℕ}
    (e : Vec p (coordN w) ≃ₗ[ZMod p] (Fin a → K)) (π : ↥(Q j₀) →* GL (Fin a) K)
    (hcl : IsClassicalMatrixGroup 0 0 π.range)
    (hπ : ∀ (q : ↥(Q j₀)) y, e (x ⟨ψ q, hqS q q.2⟩ *ᵥ e.symm y) =
      ((π q : GL (Fin a) K) : Matrix (Fin a) (Fin a) K) *ᵥ y) :
    GoodFlag (actJ ψ) O Q L U := by
  classical
  have hchar : CharP K p := charP_of_injective_algebraMap (algebraMap (ZMod p) K).injective p
  set m := coordM w
  have hLC : ∀ k, L ≤ copyF L w k := fun k => le_sup_left
  have hCU : ∀ k ≤ m, copyF L w k ≤ U := fun k hk => copyF_le hLU hco hk
  -- invariance
  have hinv : ∀ k ≤ m, QInv (actJ ψ) Q (copyF L w k) := by
    intro k hk j q hq v hv
    by_cases hj : j = j₀
    · subst hj
      have hle : copyF L w k ≤ (copyF L w k).comap (actJ ψ q) := by
        refine sup_le (fun u hu => Submodule.mem_sup_left (hLq _ q hq u hu))
          (Submodule.span_le.2 ?_)
        rintro _ ⟨a', ha', l, hl, rfl⟩
        have h1 := hx ⟨ψ q, hqS q hq⟩ a' (by omega) ⟨l, hl⟩
        have e : actJ ψ q (coordVec (p := p) (d := n) w a' l) =
            (actJ ψ q (coordVec (p := p) (d := n) w a' l) -
              ∑ l' : Fin (coordN w), x ⟨ψ q, hqS q hq⟩ l' ⟨l, hl⟩ •
                coordVec (p := p) (d := n) w a' l') +
            ∑ l' : Fin (coordN w), x ⟨ψ q, hqS q hq⟩ l' ⟨l, hl⟩ •
              coordVec (p := p) (d := n) w a' l' := by abel
        show actJ ψ q _ ∈ copyF L w k
        rw [e]
        exact (copyF L w k).add_mem (hLC k h1)
          (Submodule.sum_mem _ fun l' _ => Submodule.smul_mem _ _ (mem_copyF ha' l'.2))
      exact hle hv
    · have h1 := hoth j hj q hq v (hCU k hk hv)
      have e : actJ ψ q v = (actJ ψ q v - v) + v := by abel
      rw [e]; exact (copyF L w k).add_mem (hLC k h1) hv
  -- the layers
  have hlayer : ∀ k < m, GoodLayer (actJ ψ) O Q (copyF L w k) (copyF L w (k + 1)) := by
    intro k hk
    refine ⟨fun o ho v hv => hLC k (hO o ho v (hCU (k + 1) hk hv)), some j₀,
      fun j hj q hq v hv => hLC k (hoth j (fun h => hj (h ▸ rfl)) q hq v (hCU (k + 1) hk hv)),
      fun j hj => Or.inr ?_⟩
    obtain rfl : j = j₀ := (Option.some_injective _ hj).symm
    let ψN : (Fin a → K) →+ Vec p n :=
      ((copyL (p := p) (n := n) w k).comp e.symm.toLinearMap).toAddMonoidHom
    have hψN : ∀ y, ψN y = copyL (p := p) (n := n) w k (e.symm y) := fun _ => rfl
    refine ⟨K, inferInstance, inferInstance, hchar, a, π, ψN, hcl,
      fun y => by rw [hψN]; exact copyL_mem (Nat.lt_succ_self k) _, fun y hy => ?_,
      fun u hu => ?_, fun q y => ?_⟩
    · rw [hψN] at hy
      have := copyL_indep hLU hco hk _ hy
      rw [LinearEquiv.map_eq_zero_iff] at this
      exact this
    · obtain ⟨c₀, hc₀, _, ⟨c, rfl⟩, rfl⟩ :=
        Submodule.mem_sup.1 (copyF_succ_le L w k hu)
      refine ⟨e c, ?_⟩
      rw [hψN, LinearEquiv.symm_apply_apply, add_sub_cancel_right]
      exact hc₀
    · rw [hψN, hψN, ← hπ, LinearEquiv.symm_apply_apply]
      exact hLC k (copyL_act hx ⟨ψ q, hqS q q.2⟩ hk _)
  have hC := goodFlag_chain (copyF L w) (hinv 0 (Nat.zero_le _)) m fun k hk =>
    goodFlag_single (copyF_mono L w (Nat.le_succ k)) (hinv k hk.le) (hinv (k + 1) hk)
      (hlayer k hk)
  rwa [copyF_zero, show copyF L w m = U from hco.span] at hC

end Copies

end GroupIso.W21KerR
