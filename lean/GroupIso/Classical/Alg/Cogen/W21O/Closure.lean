import GroupIso.Classical.Alg.Cogen.W18.DegOne
import GroupIso.Classical.Alg.Cogen.W20SU.HomH1

/-!
# Type images in a submodule, pulled back along a map with a small kernel

A helper for `W19CogenTy.envCoverK_fqOut_omega` (`family:combined-characteristic-two-action`, `family:representation-reduction`), namespace
`GroupIso.W21CogenO`. The variant of `W18Cogen.mem_closure_of_inj` for a map `ι : W' → W` that is
injective only modulo a subgroup `N` of `S'`: if `ι(S')` lies in the span of the type images of
`W`, `N` lies in the span of the type images of `W'`, and every type map into `ι(S')` lifts to
`S'` modulo `N` and can then be corrected by `H^1(G, Hom(U_τ, N)) = 0`
(`W20CogenSU.exists_equivariant_of_h1`), then `S'` lies in the span of the type images of `W'`.

In the application `N` is the trivial-type socle of the injective `I_0` of
`family:orthogonal-image` (`I_0` at `family:orthogonal-image`): a line of fixed vectors
of `D(A_ρ)`, with `H^1(G, Hom(U_τ, F_2)) = H^1(G, U_τ^*) = 0` for the type modules
(`family:orthogonal-h1`).

* `mem_closure_of_ker`: the statement.

All proved; no citation.
-/

namespace GroupIso.W21CogenO

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen
  GroupIso.W20CogenSU Matrix

variable (J : ReprRedInst) [Fact J.p.Prime]

/-- **Type images in a submodule, along a map with a small kernel.** -/
theorem mem_closure_of_ker (hI : J.Valid) {W W' : Type} [AddCommGroup W] [AddCommGroup W']
    [Module (ZMod J.p) W'] [Finite W] (σ : Representation ℤ J.grp W)
    (σ' : Representation ℤ J.grp W') (ι : W' →+ W) (hιe : ∀ g x, ι (σ' g x) = σ g (ι x))
    (S' N : AddSubgroup W') (hS' : IsInv σ' S') (hN : IsInv σ' N) (hNS : N ≤ S')
    (hNι : ∀ x ∈ N, ι x = 0) (hker : ∀ x ∈ S', ι x = 0 → x ∈ N)
    (hNK : ∀ x ∈ N, x ∈ AddSubgroup.closure (typeImgs J σ'))
    (hH1 : ∀ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < J.t) →
      (∀ Y : (Fin (J.udim τ) → ZMod J.p) →+ W,
        (∀ (g : J.grp) x, Y (((J.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod J.p)) *ᵥ x) =
          σ g (Y x)) → Y = 0) ∨
      H1QuotZero (homRep (J.kerTypeRep τ) σ') (NS N) ⊥)
    (hSK : ∀ x ∈ S', ι x ∈ AddSubgroup.closure (typeImgs J σ)) :
    ∀ x ∈ S', x ∈ AddSubgroup.closure (typeImgs J σ') := by
  classical
  set S : AddSubgroup W := S'.map ι
  have hSinv : IsInv σ S := by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨_, hS' g y hy, hιe g y⟩
  set T : Set (AddSubgroup W) := {Y | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < J.t) ∧
    ∃ X : (Fin (J.udim τ) → ZMod J.p) →+ W,
      (∀ (g : J.grp) x, X (((J.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod J.p)) *ᵥ x) =
        σ g (X x)) ∧ Y = X.range}
  have hTi : ∀ Y ∈ T, IsInv σ Y := by
    rintro _ ⟨τ, hτ, X, hX, rfl⟩ g _ ⟨x, rfl⟩
    exact ⟨_, hX g x⟩
  have hT : ∀ Y ∈ T, ∀ Z, IsInv σ Z → Y ⊓ Z = ⊥ ∨ Y ≤ Z := by
    rintro _ ⟨τ, hτ, X, hX, rfl⟩ Z hZ
    rcases GroupIso.W7Cogen.kerType_simple J hI τ hτ (Z.comap X) (fun g x hx => by
        change X _ ∈ Z
        rw [hX]
        exact hZ g _ hx) with h | h
    · left
      rw [eq_bot_iff]
      rintro _ ⟨⟨x, rfl⟩, hxZ⟩
      have : x ∈ Z.comap X := hxZ
      rw [h, AddSubgroup.mem_bot] at this
      rw [this, map_zero]
      exact zero_mem _
    · right
      rintro _ ⟨x, rfl⟩
      have : x ∈ Z.comap X := by rw [h]; trivial
      exact this
  obtain ⟨C, hCi, hSC, hYC⟩ := exists_compl_of_simple σ T hTi hT S hSinv
  have hX_SC : ∀ τ (hτ : ∀ u, τ = some u → u.1 < J.t) (X : (Fin (J.udim τ) → ZMod J.p) →+ W)
      (hX : ∀ (g : J.grp) x, X (((J.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod J.p)) *ᵥ x) =
        σ g (X x)) (x : Fin (J.udim τ) → ZMod J.p), X x ∈ S ⊔ C :=
    fun τ hτ X hX x => hYC _ ⟨τ, hτ, X, hX, rfl⟩ ⟨x, rfl⟩
  have hK_SC : AddSubgroup.closure (typeImgs J σ) ≤ S ⊔ C := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨τ, hτ, X, hX, x, rfl⟩
    exact hX_SC τ hτ X hX x
  set U' : Set W := {u | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < J.t) ∧
    ∃ Y : (Fin (J.udim τ) → ZMod J.p) →+ W,
      (∀ (g : J.grp) x, Y (((J.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod J.p)) *ᵥ x) =
        σ g (Y x)) ∧ (∀ x, Y x ∈ S) ∧ ∃ x, u = Y x}
  have hpr : ∀ w ∈ AddSubgroup.closure (typeImgs J σ), pr S C w ∈ AddSubgroup.closure U' := by
    intro w hw
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨τ, hτ, X, hX, x, rfl⟩ := hw
      refine AddSubgroup.subset_closure ⟨τ, hτ, prMap hSC X (hX_SC τ hτ X hX), fun g x => ?_,
        fun x => pr_mem (hX_SC τ hτ X hX x), x, rfl⟩
      rw [prMap_apply, prMap_apply, hX, pr_rep σ hSC hSinv hCi g (hX_SC τ hτ X hX x)]
    | zero => rw [pr_zero hSC]; exact zero_mem _
    | add a b ha hb iha ihb =>
      rw [pr_add hSC (hK_SC ha) (hK_SC hb)]
      exact add_mem iha ihb
    | neg a ha iha =>
      rw [pr_neg hSC (hK_SC ha)]
      exact neg_mem iha
  -- the scalar multiplication of `W'` is the `ℕ`-multiplication by representatives
  have hsm : ∀ (c : ZMod J.p) (y : W'), c • y = c.val • y := by
    intro c y
    conv_lhs => rw [← ZMod.natCast_zmod_val c]
    exact Nat.cast_smul_eq_nsmul (ZMod J.p) c.val y
  -- lifting the type maps into `S` to type maps into `S'`
  have hlift : ∀ u ∈ AddSubgroup.closure U', ∃ v ∈ AddSubgroup.closure (typeImgs J σ'),
      v ∈ S' ∧ ι v = u := by
    intro u hu
    induction hu using AddSubgroup.closure_induction with
    | mem u hu =>
      obtain ⟨τ, hτ, Y, hY, hYS, x, rfl⟩ := hu
      rcases hH1 τ hτ with h0 | h1
      · refine ⟨0, zero_mem _, zero_mem _, ?_⟩
        rw [h0 Y hY, map_zero, AddMonoidHom.zero_apply]
      -- preimages of the images of the basis vectors
      have hpre : ∀ k : Fin (J.udim τ), ∃ s ∈ S', ι s = Y (Pi.single k 1) := fun k => by
        obtain ⟨s, hs, he⟩ := hYS (Pi.single k 1)
        exact ⟨s, hs, he⟩
      choose s hsS hsι using hpre
      let Y' : (Fin (J.udim τ) → ZMod J.p) →+ W' :=
        { toFun := fun x => ∑ k, x k • s k
          map_zero' := by simp
          map_add' := fun x y => by simp [add_smul, Finset.sum_add_distrib] }
      have hY'S : ∀ x, Y' x ∈ S' := by
        intro x
        change ∑ k, x k • s k ∈ S'
        refine AddSubgroup.sum_mem _ fun k _ => ?_
        rw [hsm]
        exact AddSubgroup.nsmul_mem _ (hsS k) _
      have hY'ι : ∀ x, ι (Y' x) = Y x := by
        intro x
        have hx : x = ∑ k, (x k).val • (Pi.single k 1 : Fin (J.udim τ) → ZMod J.p) := by
          ext l
          rw [Finset.sum_apply, Finset.sum_eq_single l (fun k _ hk => by
            rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hk), smul_zero]) (by simp)]
          rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        change ι (∑ k, x k • s k) = Y x
        conv_rhs => rw [hx]
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hsm, map_nsmul, map_nsmul, hsι]
      have hY'eq : ∀ (g : J.grp) x,
          Y' (((J.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod J.p)) *ᵥ x) - σ' g (Y' x) ∈ N := by
        intro g x
        refine hker _ (S'.sub_mem (hY'S _) (hS' g _ (hY'S x))) ?_
        rw [map_sub, hY'ι, hιe, hY'ι, hY, sub_self]
      obtain ⟨b, hbN, hb⟩ := exists_equivariant_of_h1 (J.kerTypeRep τ) σ' N hN h1 Y' hY'eq
      refine ⟨(Y' - b) x, AddSubgroup.subset_closure ⟨τ, hτ, Y' - b, hb, x, rfl⟩,
        S'.sub_mem (hY'S x) (hNS (hbN x)), ?_⟩
      rw [AddMonoidHom.sub_apply, map_sub, hY'ι, hNι _ (hbN x), sub_zero]
    | zero => exact ⟨0, zero_mem _, zero_mem _, map_zero ι⟩
    | add a b _ _ iha ihb =>
      obtain ⟨v, hv, hvS, rfl⟩ := iha
      obtain ⟨v', hv', hvS', rfl⟩ := ihb
      exact ⟨v + v', add_mem hv hv', add_mem hvS hvS', map_add ι v v'⟩
    | neg a _ iha =>
      obtain ⟨v, hv, hvS, rfl⟩ := iha
      exact ⟨-v, neg_mem hv, neg_mem hvS, map_neg ι v⟩
  intro x hx
  obtain ⟨v, hv, hvS, hve⟩ := hlift (ι x) (by
    rw [← pr_self hSC (⟨x, hx, rfl⟩ : ι x ∈ S)]
    exact hpr _ (hSK x hx))
  have hxv : x - v ∈ N := hker _ (S'.sub_mem hx hvS) (by rw [map_sub, hve, sub_self])
  have := add_mem (hNK _ hxv) hv
  rwa [sub_add_cancel] at this

end GroupIso.W21CogenO
