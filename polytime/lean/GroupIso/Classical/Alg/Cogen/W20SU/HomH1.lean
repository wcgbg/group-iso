import GroupIso.Classical.Alg.Cogen.W9.Compl
import GroupIso.Classical.OddWhole.Basic
import GroupIso.Classical.BinaryTools
import GroupIso.Classical.Alg.Cogen.W20SU.Lin

/-!
# Splitting extensions of a simple module by a sum of simple modules

A helper for `W19CogenTy.envCoverK_fqOut_unitary` (`family:combined-characteristic-two-action`, `family:representation-reduction`),
namespace `GroupIso.W20CogenSU`. For a module `U = F_p^u` with action `ρ_U` and a module `W`, the
group acts on the additive maps `U → W` by `(g · h)(x) = σ(g) h(ρ_U(g)^{-1} x)` (`homRep`); `NS S`
is the subgroup of maps into `S ≤ W`.

* `exists_equivariant_of_h1`: if `H^1(G, Hom(U, S)) = 0`, a map `U → W` that is equivariant
  modulo `S` becomes equivariant after subtracting a map into `S`;
* `h1_NS_sup`: `H^1(G, Hom(U, R ⊕ S')) = 0` from the two summands;
* `h1_NS_range`: `H^1(G, Hom(U, X(U'))) = 0` for an injective equivariant `X : U' → W`, from
  `H^1(G, Hom(U, U')) = 0` in matrix form (`sideRep`, the form of `family:odd-whole-hom`).

All proved.
-/

namespace GroupIso.W20CogenSU

open GroupIso.Classical GroupIso.W9Cogen Matrix

variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {u : ℕ} (ρU : G →* GL (Fin u) (ZMod p))
  {W : Type*} [AddCommGroup W] (σ : Representation ℤ G W)

/-- The action `(g · h)(x) = σ(g) h(ρ_U(g)^{-1} x)` on additive maps `U → W`. -/
noncomputable def homRep : Representation ℤ G ((Fin u → ZMod p) →+ W) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun h => ((σ g).toAddMonoidHom.comp h).comp
        (Matrix.mulVecLin ((ρU g⁻¹ : GL (Fin u) (ZMod p)) :
          Matrix (Fin u) (Fin u) (ZMod p))).toAddMonoidHom
      map_zero' := by ext; simp
      map_add' := fun h h' => by ext; simp }
  map_one' := by ext h x; simp
  map_mul' g g' := by ext h x; simp

theorem homRep_apply (g : G) (h : (Fin u → ZMod p) →+ W) (x : Fin u → ZMod p) :
    homRep ρU σ g h x = σ g (h (((ρU g⁻¹ : GL (Fin u) (ZMod p)) :
      Matrix (Fin u) (Fin u) (ZMod p)) *ᵥ x)) := rfl

/-- The maps `U → W` with values in `S`. -/
def NS (S : AddSubgroup W) : AddSubgroup ((Fin u → ZMod p) →+ W) where
  carrier := {h | ∀ x, h x ∈ S}
  add_mem' ha hb x := S.add_mem (ha x) (hb x)
  zero_mem' _ := S.zero_mem
  neg_mem' ha x := S.neg_mem (ha x)

theorem mem_NS {S : AddSubgroup W} {h : (Fin u → ZMod p) →+ W} : h ∈ NS (u := u) S ↔ ∀ x, h x ∈ S :=
  Iff.rfl

theorem mulVec_inv_mulVec (g : G) (x : Fin u → ZMod p) :
    ((ρU g⁻¹ : GL (Fin u) (ZMod p)) : Matrix (Fin u) (Fin u) (ZMod p)) *ᵥ
      (((ρU g : GL (Fin u) (ZMod p)) : Matrix (Fin u) (Fin u) (ZMod p)) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
    Matrix.one_mulVec]

theorem mulVec_mulVec_inv (g : G) (x : Fin u → ZMod p) :
    ((ρU g : GL (Fin u) (ZMod p)) : Matrix (Fin u) (Fin u) (ZMod p)) *ᵥ
      (((ρU g⁻¹ : GL (Fin u) (ZMod p)) : Matrix (Fin u) (Fin u) (ZMod p)) *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
    Matrix.one_mulVec]

/-- **Splitting**: if `H^1(G, Hom(U, S)) = 0`, a map `T : U → W` equivariant modulo `S` differs
from an equivariant map by a map into `S`. -/
theorem exists_equivariant_of_h1 (S : AddSubgroup W) (hS : IsInv σ S)
    (h1 : H1QuotZero (homRep ρU σ) (NS S) ⊥) (T : (Fin u → ZMod p) →+ W)
    (hT : ∀ g x, T (((ρU g : GL (Fin u) (ZMod p)) : Matrix (Fin u) (Fin u) (ZMod p)) *ᵥ x) -
      σ g (T x) ∈ S) :
    ∃ b : (Fin u → ZMod p) →+ W, (∀ x, b x ∈ S) ∧ ∀ g x,
      (T - b) (((ρU g : GL (Fin u) (ZMod p)) : Matrix (Fin u) (Fin u) (ZMod p)) *ᵥ x) =
        σ g ((T - b) x) := by
  let _ := hS
  set c : G → ((Fin u → ZMod p) →+ W) := fun g => homRep ρU σ g T - T with hc
  have hcN : ∀ g, c g ∈ NS S := by
    intro g x
    have := S.neg_mem (hT g (((ρU g⁻¹ : GL (Fin u) (ZMod p)) :
      Matrix (Fin u) (Fin u) (ZMod p)) *ᵥ x))
    rw [mulVec_mulVec_inv, neg_sub] at this
    simpa [hc, homRep_apply] using this
  obtain ⟨b, hbN, hb⟩ := h1 c hcN fun g h => by
    rw [AddSubgroup.mem_bot]
    simp only [hc, map_mul, map_sub, mul_apply_eq_comp]
    abel
  refine ⟨b, hbN, fun g x => ?_⟩
  have e := hb g
  rw [AddSubgroup.mem_bot, hc] at e
  have e' : homRep ρU σ g (T - b) = T - b := by
    rw [map_sub]
    rw [sub_eq_zero] at e
    rw [sub_eq_iff_eq_add] at e
    rw [e]; abel
  have := congrArg (fun F => F (((ρU g : GL (Fin u) (ZMod p)) :
    Matrix (Fin u) (Fin u) (ZMod p)) *ᵥ x)) e'
  simp only [homRep_apply, mulVec_inv_mulVec] at this
  exact this.symm

/-- **`H^1` of maps into a direct sum**: `H^1(G, Hom(U, R ⊕ S')) = 0` when it vanishes for `R`
and for `S'`. -/
theorem h1_NS_sup (R S' : AddSubgroup W) (hR : IsInv σ R) (hS' : IsInv σ S')
    (hRS : R ⊓ S' = ⊥) (h1R : H1QuotZero (homRep ρU σ) (NS R) ⊥)
    (h1S : H1QuotZero (homRep ρU σ) (NS S') ⊥) :
    H1QuotZero (homRep ρU σ) (NS (R ⊔ S')) ⊥ := by
  refine h1QuotZero_trans (homRep ρU σ) bot_le
    (fun h (hh : h ∈ NS S') x => AddSubgroup.mem_sup_right (hh x)) ?_ h1S
  intro c hcN hc
  set cR : G → ((Fin u → ZMod p) →+ W) := fun g => prMap hRS (c g) (hcN g) with hcR
  have hcR_apply : ∀ g x, cR g x = pr R S' (c g x) := fun g x => rfl
  -- `cR` is a cocycle
  have hcoc : ∀ g h, cR (g * h) - (cR g + homRep ρU σ g (cR h)) ∈ (⊥ : AddSubgroup _) := by
    intro g h
    rw [AddSubgroup.mem_bot]
    refine AddMonoidHom.ext fun x => ?_
    have hs := hc g h x
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, homRep_apply] at hs
    set y := ((ρU g⁻¹ : GL (Fin u) (ZMod p)) : Matrix (Fin u) (Fin u) (ZMod p)) *ᵥ x
    have hm1 : c g x ∈ R ⊔ S' := hcN g x
    have hm2 : σ g (c h y) ∈ R ⊔ S' := isInv_sup σ hR hS' g _ (hcN h y)
    have hm3 : c (g * h) x - (c g x + σ g (c h y)) ∈ R ⊔ S' :=
      AddSubgroup.mem_sup_right hs
    have hpr0 : pr R S' (c (g * h) x - (c g x + σ g (c h y))) = 0 :=
      pr_eq hRS hm3 (zero_mem _) (by rw [sub_zero]; exact hs)
    have e : c (g * h) x = (c (g * h) x - (c g x + σ g (c h y))) + c g x + σ g (c h y) := by
      abel
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, homRep_apply, hcR_apply,
      AddMonoidHom.zero_apply]
    rw [e, pr_add hRS (add_mem hm3 hm1) hm2, pr_add hRS hm3 hm1, hpr0, zero_add,
      pr_rep σ hRS hR hS' g (hcN h y)]
    abel
  obtain ⟨b, hbN, hb⟩ := h1R cR (fun g x => pr_mem (hcN g x)) hcoc
  refine ⟨b, fun x => AddSubgroup.mem_sup_left (hbN x), fun g x => ?_⟩
  have e := hb g
  rw [AddSubgroup.mem_bot] at e
  have ex := congrArg (fun F => F x) e
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.zero_apply, hcR_apply] at ex
  set w := c g x - (homRep ρU σ g b x - b x)
  have hb1 : homRep ρU σ g b x ∈ R := by rw [homRep_apply]; exact hR g _ (hbN _)
  have hw : w ∈ R ⊔ S' := sub_mem (hcN g x)
    (AddSubgroup.mem_sup_left (sub_mem hb1 (hbN x)))
  have hprw : pr R S' w = 0 := by
    change pr R S' (c g x - (homRep ρU σ g b x - b x)) = 0
    have h1 : c g x - (homRep ρU σ g b x - b x) =
        c g x + -(homRep ρU σ g b x - b x) := sub_eq_add_neg _ _
    rw [h1, pr_add hRS (hcN g x) (neg_mem (AddSubgroup.mem_sup_left (sub_mem hb1 (hbN x)))),
      pr_self hRS (neg_mem (sub_mem hb1 (hbN x)))]
    rw [← sub_eq_add_neg]
    exact ex
  have := sub_pr_mem hw
  rwa [hprw, sub_zero] at this

/-- **`H^1` of maps into the image of a module**: for an injective equivariant `X : U' → W`,
`H^1(G, Hom(U, X(U'))) = 0` follows from `H^1(G, Hom(U, U')) = 0` in matrix form. -/
theorem h1_NS_range {u' : ℕ} (ρ' : G →* GL (Fin u') (ZMod p))
    (X : (Fin u' → ZMod p) →+ W) (hXinj : Function.Injective X)
    (hX : ∀ g x, X (((ρ' g : GL (Fin u') (ZMod p)) : Matrix (Fin u') (Fin u') (ZMod p)) *ᵥ x) =
      σ g (X x))
    (h1 : H1Zero (sideRep ρ' ((dualHom u).comp ρU))) :
    H1QuotZero (homRep ρU σ) (NS X.range) ⊥ := by
  classical
  -- matrices of maps with values in the range of `X`
  have hsm : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] (f : V →+ W) (c : ZMod p) (v : V),
      f (c • v) = c.val • f v := by
    intro V _ _ f c v
    conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
    exact map_nsmul f _ _
  set Xinv : W → (Fin u' → ZMod p) := fun w =>
    if h : ∃ v, X v = w then Classical.choose h else 0 with hXinv
  have hXXinv : ∀ w ∈ X.range, X (Xinv w) = w := by
    rintro w ⟨v, rfl⟩
    have h : ∃ v', X v' = X v := ⟨v, rfl⟩
    simp only [hXinv, dite_eq_left h]
    exact Classical.choose_spec h
  set mat : ((Fin u → ZMod p) →+ W) → Matrix (Fin u') (Fin u) (ZMod p) :=
    fun h => Matrix.of fun i j => Xinv (h (Pi.single j 1)) i with hmat
  have hmatX : ∀ h, h ∈ NS X.range → ∀ x, X (mat h *ᵥ x) = h x := by
    intro h hh x
    have hx : x = ∑ j, x j • (Pi.single j 1 : Fin u → ZMod p) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    have hmv : mat h *ᵥ x = ∑ j, x j • Xinv (h (Pi.single j 1)) := by
      ext i
      simp [Matrix.mulVec, dotProduct, hmat, Finset.sum_apply, mul_comm]
    rw [hmv, map_sum]
    conv_rhs => rw [hx, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsm, hXXinv _ (hh _), hsm]
  -- equality of matrices from equality of the maps
  have hmat_ext : ∀ A B : Matrix (Fin u') (Fin u) (ZMod p),
      (∀ x, X (A *ᵥ x) = X (B *ᵥ x)) → A = B := by
    intro A B hAB
    ext i j
    have := hXinj (hAB (Pi.single j 1))
    have := congrFun this i
    simpa [Matrix.mulVec_single] using this
  have hinv : ∀ g : G, ((ρU g⁻¹ : GL (Fin u) (ZMod p)) : Matrix (Fin u) (Fin u) (ZMod p)) =
      (((dualHom u).comp ρU) g : Matrix (Fin u) (Fin u) (ZMod p))ᵀ := by
    intro g
    simp only [MonoidHom.comp_apply, map_inv]
    rfl
  intro c hcN hc
  obtain ⟨B, -, hB⟩ := h1 (fun g => mat (c g)) (fun _ => AddSubgroup.mem_top _) fun g h => by
    rw [AddSubgroup.mem_bot, sub_eq_zero]
    refine hmat_ext _ _ fun x => ?_
    have e := hc g h
    rw [AddSubgroup.mem_bot, sub_eq_zero] at e
    have ex := congrArg (fun F => F x) e
    simp only [AddMonoidHom.add_apply, homRep_apply] at ex
    rw [hmatX _ (hcN _) x, ex, Matrix.add_mulVec, map_add, hmatX _ (hcN _) x]
    congr 1
    rw [← hmatX _ (hcN h), ← hX, sideRep_apply, ← hinv, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec]
  set b : (Fin u → ZMod p) →+ W := X.comp (Matrix.mulVecLin B).toAddMonoidHom
  refine ⟨b, fun x => ⟨_, rfl⟩, fun g => ?_⟩
  have e := hB g
  rw [AddSubgroup.mem_bot, sub_eq_zero] at e
  rw [AddSubgroup.mem_bot, sub_eq_zero]
  refine AddMonoidHom.ext fun x => ?_
  rw [← hmatX _ (hcN g) x, e]
  simp only [b, AddMonoidHom.sub_apply, homRep_apply, AddMonoidHom.coe_comp,
    Function.comp_apply, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply, sideRep_apply,
    Matrix.sub_mulVec, map_sub, ← hX, ← hinv, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end GroupIso.W20CogenSU
