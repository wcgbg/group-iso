import GroupIso.Classical.Alg.Cogen.W8.TwoDefs
import GroupIso.Classical.Alg.Cogen.W7.KerHom
import GroupIso.Classical.Alg.Cogen.W9.Compl

/-!
# The kernel clause of the characteristic-two target model from a semisimple kernel

A helper for `W8Cogen.twoTarget_alg` (`family:representation-reduction`), namespace `GroupIso.W9Cogen`.

The paper constructs `Q ↪ I → E` with `I` an injective cogenerator and `ker π` a direct sum of
natural, dual, Frobenius-twisted natural and trivial modules (`family:representation-reduction`). The clause
`W8Cogen.JointKerSpanned` asks that the joint kernel of all admissible maps `Q → E₀` be, modulo
`P`, spanned by the images of maps from these types into it. This file derives it from the
paper's data (`TwoCover`): a finite module `W` with an injection `ι : Q ↪ W` and finitely many
maps `π_k : W → E₀` whose common kernel lies in the span of the images of the kernel types.

Proof (`family:representation-reduction`, "The ambient degree-one module is semisimple, so `ker π` is a direct
sum of the same simple types"): every `π_k ∘ ι` is an admissible map (`admMap_of_cover`), so `ι`
carries the joint kernel `J` (an invariant subspace, `jointKer_inv`) into the span `K` of the
images of the kernel types. These types are simple (`W7Cogen.kerType_simple`), so `ι(J)` has an
invariant complement in `K` (`W9Cogen.exists_compl_of_simple`); projecting the type maps onto
`ι(J)` and lifting along `ι` gives maps from the types into `J`, equivariant modulo `P`, whose
images span `J` modulo `P` (`jointKerSpanned_of_cover`).

* `typeImgs`: the images in `W` of the equivariant maps from the trivial line, the natural
  modules of the factors and their duals.
* `TwoCover`: the data `(W, ι, π_k)` of the paper's construction for the target `E₀`.
* `jointKerSpanned_of_cover`: `TwoTargetFacts` and `TwoCover` give `JointKerSpanned`.
-/

namespace GroupIso.W9Cogen

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W8Cogen Matrix

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The images in `W` of the equivariant maps `U_τ → W` from the trivial line (`τ = none`) and the
natural modules of the factors and their duals (`τ = some (i, δ)`, action
`ReprRedInst.kerTypeRep`). -/
def typeImgs {W : Type} [AddCommGroup W] (σ : Representation ℤ I.grp W) : Set W :=
  {v | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
    ∃ X : (Fin (I.udim τ) → ZMod I.p) →+ W,
      (∀ (g : I.grp) x, X (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
        σ g (X x)) ∧ ∃ x, v = X x}

/-- **The paper's data for the target `E₀`** (`family:representation-reduction`): a finite module `W` with a
representation `σ` of `D` (the paper's injective cogenerator `I`), an additive map `ι` from `M`
that vanishes on `P`, is equivariant on `N` and is injective on `N/P`, and finitely many additive
maps `π_k : W → E₀` into the numerator of `E₀`, compatible with the listed generators modulo the
denominator, whose common kernel (modulo the denominator) lies in the span of the images of the
trivial line, the natural modules of the factors and their duals (`typeImgs`): "`ker π` is a direct
sum of natural, dual, Frobenius-twisted natural and trivial modules" (`family:representation-reduction`; over
`F_p` a twisted natural module is isomorphic to the natural one by the coordinate Frobenius, and
the defining-field dual to the `F_p`-dual by the trace form). With the paper's `I = C^s` and
`E = E_C^s` (`family:cogenerator`), the `π_k` are the components of `π` and `E₀ = E_C`. -/
def TwoCover (o : ReprRedOut) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Finite W) (σ : Representation ℤ I.grp W)
    (ι : (Fin I.D → ZMod I.p) →+ W) (s : ℕ) (π : Fin s → W →+ (Fin o.modI.dim → ZMod I.p)),
    (∀ y ∈ I.Psp, ι y = 0) ∧
    (∀ (g : I.grp), ∀ y ∈ I.Nsp, ι (I.repM g y) = σ g (ι y)) ∧
    (∀ y ∈ I.Nsp, ι y = 0 → y ∈ I.Psp) ∧
    (∀ k w, π k w ∈ I.numOf o.modI) ∧
    (∀ k, ∀ j < I.gens.length, ∀ g : I.grp, (∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
        Matrix _ _ (ZMod I.p)) =
          decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) →
      ∀ w, π k (σ g w) - decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ
        π k w ∈ I.denOf o.modI) ∧
    ∀ w, (∀ k, π k w ∈ I.denOf o.modI) → w ∈ AddSubgroup.closure (typeImgs I σ)

/-- An additive map from an `F_p`-vector space turns scalars into multiples. -/
theorem map_zmod_smul {p : ℕ} [NeZero p] {V W : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [AddCommGroup W] (f : V →+ W) (c : ZMod p) (v : V) : f (c • v) = c.val • f v := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
  exact map_nsmul f _ _

/-- **`π_k ∘ ι` is admissible**: an additive map `π' ∘ ι : M → E₀` with `ι` vanishing on `P` and
equivariant on `N`, and `π'` into the numerator and compatible with the listed generators modulo
the denominator, is given by an admissible matrix. -/
theorem admMap_of_cover (hI : I.Valid) (o : ReprRedOut) {W : Type} [AddCommGroup W]
    (σ : Representation ℤ I.grp W) (ι : (Fin I.D → ZMod I.p) →+ W)
    (π' : W →+ (Fin o.modI.dim → ZMod I.p)) (hP : ∀ y ∈ I.Psp, ι y = 0)
    (hN : ∀ (g : I.grp), ∀ y ∈ I.Nsp, ι (I.repM g y) = σ g (ι y))
    (hnum : ∀ w, π' w ∈ I.numOf o.modI)
    (hgen : ∀ j < I.gens.length, ∀ g : I.grp, (∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
        Matrix _ _ (ZMod I.p)) =
          decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) →
      ∀ w, π' (σ g w) - decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ
        π' w ∈ I.denOf o.modI) :
    ∃ F, AdmMap I o F ∧ ∀ y, F *ᵥ y = π' (ι y) := by
  have : NeZero I.p := ⟨hI.prime.ne_zero⟩
  set F := LinearMap.toMatrix' ((π'.comp ι).toZModLinearMap I.p)
  have hF : ∀ y, F *ᵥ y = π' (ι y) := fun y => by
    rw [LinearMap.toMatrix'_mulVec]; rfl
  refine ⟨F, ⟨fun y _ => hF y ▸ hnum _, fun y hy => ?_, fun j hj y hy => ?_⟩, hF⟩
  · rw [hF, hP y hy, map_zero]
    exact zero_mem _
  · obtain ⟨g, hg⟩ := GroupIso.W7Cogen.exists_gen I hI hj
    rw [hF, hF, ← Alg.repM_gen I hg, hN g y hy]
    exact hgen j hj g hg (ι y)

/-- **The joint kernel is invariant** under `D`: an admissible map is compatible with all of `D`
modulo the denominator (`Alg.equivariant_of_gens`), and the denominator is invariant. -/
theorem jointKer_inv (hI : I.Valid) (o : ReprRedOut) (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (h1 : I.PresRep o.modI ρI) (h4 : IsInv (matRepZ ρI) (I.denOf o.modI)) :
    ∀ g, ∀ y ∈ jointKer I o, I.repM g y ∈ jointKer I o := by
  rintro g y ⟨hyN, hy⟩
  refine ⟨hI.inv.1 g y hyN, fun F hF => ?_⟩
  have he := equivariant_of_gens I hI ρI (I.denOf o.modI) h4 (Matrix.mulVecLin F).toAddMonoidHom
    (fun g hg x hx => by
      obtain ⟨j, hj, hgj⟩ := hg
      change F *ᵥ (I.repM g x) - ((ρI g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ (F *ᵥ x) ∈ _
      rw [Alg.repM_gen I hgj, h1 j g hgj hj]
      exact hF.2.2 j hj x hx) g y hyN
  change F *ᵥ (I.repM g y) - matRepZ ρI g (F *ᵥ y) ∈ _ at he
  have := AddSubgroup.add_mem _ he (h4 g _ (hy F hF))
  rwa [sub_add_cancel] at this

/-- **The kernel clause from the paper's data** (`family:representation-reduction`): for a target model `E₀`
in explicit coordinates (`TwoTargetFacts`) with the paper's data `Q ↪ W → E₀` (`TwoCover`), the
joint kernel of all admissible maps `Q → E₀` is, modulo `P`, spanned by the images of the maps
into it from the trivial line, the natural modules of the factors and their duals. -/
theorem jointKerSpanned_of_cover (hI : I.Valid) (o : ReprRedOut) (ho : TwoTargetFacts I o)
    (hc : TwoCover I o) : JointKerSpanned I o := by
  have : NeZero I.p := ⟨hI.prime.ne_zero⟩
  obtain ⟨-, -, -, ρI, ρE, c1, -, -, c4, -⟩ := ho
  obtain ⟨W, _, _, σ, ι, s, π, h1, h2, h3, h4, h5, h6⟩ := hc
  have hadm : ∀ k, ∃ F, AdmMap I o F ∧ ∀ y, F *ᵥ y = π k (ι y) := fun k =>
    admMap_of_cover I hI o σ ι (π k) h1 h2 (h4 k) (h5 k)
  set J := jointKer I o
  have hJN : ∀ y ∈ J, y ∈ I.Nsp := fun y hy => hy.1
  have hJinv := jointKer_inv I hI o ρI c1 c4
  set S : AddSubgroup W := J.map ι
  have hSinv : IsInv σ S := by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨_, hJinv g y hy, h2 g y (hJN y hy)⟩
  have hSK : ∀ y ∈ J, ι y ∈ AddSubgroup.closure (typeImgs I σ) := fun y hy =>
    h6 _ fun k => by
      obtain ⟨F, hF, hFe⟩ := hadm k
      rw [← hFe]
      exact hy.2 F hF
  -- the images of the kernel types are simple relative to invariant subgroups
  set T : Set (AddSubgroup W) := {Y | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
    ∃ X : (Fin (I.udim τ) → ZMod I.p) →+ W,
      (∀ (g : I.grp) x, X (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
        σ g (X x)) ∧ Y = X.range}
  have hTi : ∀ Y ∈ T, IsInv σ Y := by
    rintro _ ⟨τ, hτ, X, hX, rfl⟩ g _ ⟨x, rfl⟩
    exact ⟨_, hX g x⟩
  have hT : ∀ Y ∈ T, ∀ Z, IsInv σ Z → Y ⊓ Z = ⊥ ∨ Y ≤ Z := by
    rintro _ ⟨τ, hτ, X, hX, rfl⟩ Z hZ
    rcases GroupIso.W7Cogen.kerType_simple I hI τ hτ (Z.comap X) (fun g x hx => by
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
  have hX_SC : ∀ τ (hτ : ∀ u, τ = some u → u.1 < I.t) (X : (Fin (I.udim τ) → ZMod I.p) →+ W)
      (hX : ∀ (g : I.grp) x, X (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
        σ g (X x)) (x : Fin (I.udim τ) → ZMod I.p), X x ∈ S ⊔ C :=
    fun τ hτ X hX x => hYC _ ⟨τ, hτ, X, hX, rfl⟩ ⟨x, rfl⟩
  have hK_SC : AddSubgroup.closure (typeImgs I σ) ≤ S ⊔ C := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨τ, hτ, X, hX, x, rfl⟩
    exact hX_SC τ hτ X hX x
  -- the type maps projected onto `S = ι(J)`
  set U' : Set W := {u | ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
    ∃ Y : (Fin (I.udim τ) → ZMod I.p) →+ W,
      (∀ (g : I.grp) x, Y (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) =
        σ g (Y x)) ∧ (∀ x, Y x ∈ S) ∧ ∃ x, u = Y x}
  have hpr : ∀ w ∈ AddSubgroup.closure (typeImgs I σ), pr S C w ∈ AddSubgroup.closure U' := by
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
  -- lifting the projected type maps along `ι`
  have hlift : ∀ u ∈ AddSubgroup.closure U', ∃ v ∈ J, v ∈ Submodule.span (ZMod I.p)
      ((I.Psp : Set (Fin I.D → ZMod I.p)) ∪ {v | ∃ τ : Option (ℕ × Bool),
        (∀ u, τ = some u → u.1 < I.t) ∧ ∃ X, TypeMap I o τ X ∧ ∃ x, v = X *ᵥ x}) ∧ ι v = u := by
    intro u hu
    induction hu using AddSubgroup.closure_induction with
    | mem u hu =>
      obtain ⟨τ, hτ, Y, hY, hYS, x, rfl⟩ := hu
      classical
      have hl : ∀ b : Fin (I.udim τ), ∃ y ∈ J,
          ι y = Y (fun j => if b = j then (1 : ZMod I.p) else 0) := fun b => hYS _
      choose yb hybJ hyb using hl
      let X' : Matrix (Fin I.D) (Fin (I.udim τ)) (ZMod I.p) := fun i b => yb b i
      have hX'e : ∀ x', X' *ᵥ x' = ∑ b, x' b • yb b := by
        intro x'
        funext i
        simp [X', Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
      have hX'J : ∀ x', X' *ᵥ x' ∈ J := fun x' => by
        rw [hX'e]
        exact sum_mem fun b _ => ZMod.smul_mem (hybJ b) _
      have hιX : ∀ x', ι (X' *ᵥ x') = Y x' := by
        intro x'
        rw [hX'e, map_sum]
        conv_rhs => rw [pi_eq_sum_univ x', map_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_zmod_smul ι, map_zmod_smul Y, hyb]
      have hTM : TypeMap I o τ X' := by
        refine ⟨hX'J, fun g x' => ?_⟩
        have hdN : X' *ᵥ (((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x') -
            I.repM g (X' *ᵥ x') ∈ I.Nsp :=
          sub_mem (hJN _ (hX'J _)) (hI.inv.1 g _ (hJN _ (hX'J _)))
        refine h3 _ hdN ?_
        rw [map_sub, hιX, h2 g _ (hJN _ (hX'J _)), hιX, hY, sub_self]
      exact ⟨X' *ᵥ x, hX'J x, Submodule.subset_span (Or.inr ⟨τ, hτ, X', hTM, x, rfl⟩), hιX x⟩
    | zero => exact ⟨0, zero_mem _, zero_mem _, map_zero ι⟩
    | add a b _ _ iha ihb =>
      obtain ⟨v, hv, hvS, rfl⟩ := iha
      obtain ⟨v', hv', hvS', rfl⟩ := ihb
      exact ⟨v + v', add_mem hv hv', add_mem hvS hvS', map_add ι v v'⟩
    | neg a _ iha =>
      obtain ⟨v, hv, hvS, rfl⟩ := iha
      exact ⟨-v, neg_mem hv, neg_mem hvS, map_neg ι v⟩
  intro y hy
  obtain ⟨v, hvJ, hvS, hv⟩ := hlift (ι y) (by
    rw [← pr_self hSC (⟨y, hy, rfl⟩ : ι y ∈ S)]
    exact hpr _ (hSK y hy))
  have hd : y - v ∈ I.Psp := h3 _ (sub_mem (hJN y hy) (hJN v hvJ)) (by rw [map_sub, hv, sub_self])
  have : y = (y - v) + v := by abel
  rw [this]
  exact Submodule.add_mem _ (Submodule.subset_span (Or.inl hd)) hvS

end GroupIso.W9Cogen
