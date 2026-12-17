import GroupIso.Classical.CharTwo.OrthImage
import GroupIso.Classical.CharTwo.P6bC2Img.DualRegular
import GroupIso.Classical.Alg.Cogen.Dual

/-!
# Characteristic two (Appendix C.4): part BinaryImages

Split verbatim from `GroupIso/Classical/CharTwo.lean`
(statements unchanged); see the first part for the module overview. The original module
imports all parts.

`family:binary-images` is proved here: `binary_injective_cogenerator` (through
the dual of the joint enveloping algebra, `P6bC2Img.exists_dualReg_model`) and
`binary_embed_of_cogenerator` (powers of injective models, `P6bC2Img.powX`).
-/

namespace GroupIso.Classical

open Matrix

/-! ## `family:binary-images`: cogenerator and powers -/

/-- The data of an injective model for `family:binary-images`: a `BinaryTargetModel`, orthogonal
summands `I_W`, `I_0` (`OrthSummand`) and a relation subspace `Cr` (`family:binary-images`). -/
structure BinaryInjModel {t : ℕ} (Fs : Fin t → ClFactor 2) where
  Mo : BinaryTargetModel Fs
  s₃ : ℕ
  Or : Fin s₃ → OrthSummand Fs
  Cr : AddSubgroup (Mo.Amb × ∀ j, Matrix (Fin (Fs (Or j).i).n) (Fin (Fs (Or j).i).n)
    (Fs (Or j).i).K × Matrix (Fin (Fs (Or j).i).n) (Fin (Fs (Or j).i).n) (Fs (Or j).i).K)

namespace BinaryInjModel

variable {t : ℕ} {Fs : Fin t → ClFactor 2} (X : BinaryInjModel Fs)

/-- The ambient space of the orthogonal summands. -/
abbrev OAmb : Type := ∀ j, Matrix (Fin (Fs (X.Or j).i).n) (Fin (Fs (X.Or j).i).n)
  (Fs (X.Or j).i).K × Matrix (Fin (Fs (X.Or j).i).n) (Fin (Fs (X.Or j).i).n) (Fs (X.Or j).i).K

/-- The action on the orthogonal summands, `Y ↦ M Y Mᵀ` on both copies. -/
noncomputable def ρO : Representation ℤ (ClProd Fs) X.OAmb :=
  { toFun := fun g => AddMonoidHom.toIntLinearMap
      { toFun := fun Y j =>
          let M := ((twistDualHom 2 _ (X.Or j).r (X.Or j).dual (ClProd.nat Fs (X.Or j).i g) :
            GL _ _) : Matrix _ _ _)
          (M * (Y j).1 * Mᵀ, M * (Y j).2 * Mᵀ)
        map_zero' := by ext j : 1; simp
        map_add' := fun Y Y' => by ext j : 1; simp [Matrix.mul_add, Matrix.add_mul] }
    map_one' := by ext <;> simp
    map_mul' := fun g h => by ext <;> simp [Matrix.mul_assoc, Matrix.transpose_mul] }

/-- The whole action. -/
noncomputable def ρI : Representation ℤ (ClProd Fs) (X.Mo.Amb × X.OAmb) := prodRep X.Mo.rep X.ρO

/-- The numerator. -/
noncomputable def NI : AddSubgroup (X.Mo.Amb × X.OAmb) :=
  X.Mo.num.prod (AddSubgroup.pi Set.univ fun j =>
    ((orthInjModelsJX (X.Or j).J (X.Or j).X)[if (X.Or j).isI0 then 2 else 1]!.1).toAddSubgroup)

/-- The denominator. -/
noncomputable def PI : AddSubgroup (X.Mo.Amb × X.OAmb) :=
  X.Mo.den.prod (AddSubgroup.pi Set.univ fun j =>
    ((orthInjModelsJX (X.Or j).J (X.Or j).X)[if (X.Or j).isI0 then 2 else 1]!.2).toAddSubgroup) ⊔
    X.Cr

end BinaryInjModel


/-! ### Powers of injective models, and the model of the dual enveloping algebra -/

namespace P6bC2Img

variable {t : ℕ} {Fs : Fin t → ClFactor 2}

/-- The target-model part of the `k`-th power of an injective model: `k` copies of every square and
matrix summand, and no relations (they go into the relation subspace of the power). -/
abbrev powMo (X : BinaryInjModel Fs) (k : ℕ) : BinaryTargetModel Fs where
  s₁ := k * X.Mo.s₁
  sq := fun l => X.Mo.sq (finProdFinEquiv.symm l).2
  s₂ := k * X.Mo.s₂
  mat := fun l => X.Mo.mat (finProdFinEquiv.symm l).2
  C := ⊥

/-- The orthogonal summands of the `k`-th power: `k` copies of each. -/
abbrev powOr (X : BinaryInjModel Fs) (k : ℕ) : Fin (k * X.s₃) → OrthSummand Fs :=
  fun l => X.Or (finProdFinEquiv.symm l).2

/-- The ambient space of the orthogonal summands of the power. -/
abbrev powOAmb (X : BinaryInjModel Fs) (k : ℕ) : Type :=
  ∀ l, Matrix (Fin (Fs (powOr X k l).i).n) (Fin (Fs (powOr X k l).i).n) (Fs (powOr X k l).i).K ×
    Matrix (Fin (Fs (powOr X k l).i).n) (Fin (Fs (powOr X k l).i).n) (Fs (powOr X k l).i).K

/-- The identification of `k` copies of the ambient space with the ambient space of the power. -/
def powE (X : BinaryInjModel Fs) (k : ℕ) :
    (Fin k → X.Mo.Amb × X.OAmb) ≃+ (powMo X k).Amb × powOAmb X k where
  toFun y :=
    ((powPiEquiv k (fun j => (X.Mo.sq j).Amb) (fun i => (y i).1.1),
      powPiEquiv k (fun j => Matrix (Fin (X.Mo.mat j).a) (Fin (X.Mo.mat j).b) (X.Mo.mat j).L)
        (fun i => (y i).1.2)),
     powPiEquiv k (fun j => Matrix (Fin (Fs (X.Or j).i).n) (Fin (Fs (X.Or j).i).n)
        (Fs (X.Or j).i).K × Matrix (Fin (Fs (X.Or j).i).n) (Fin (Fs (X.Or j).i).n)
        (Fs (X.Or j).i).K) (fun i => (y i).2))
  invFun z i :=
    (((powPiEquiv k (fun j => (X.Mo.sq j).Amb)).symm z.1.1 i,
      (powPiEquiv k (fun j => Matrix (Fin (X.Mo.mat j).a) (Fin (X.Mo.mat j).b)
        (X.Mo.mat j).L)).symm z.1.2 i),
     (powPiEquiv k (fun j => Matrix (Fin (Fs (X.Or j).i).n) (Fin (Fs (X.Or j).i).n)
        (Fs (X.Or j).i).K × Matrix (Fin (Fs (X.Or j).i).n) (Fin (Fs (X.Or j).i).n)
        (Fs (X.Or j).i).K)).symm z.2 i)
  left_inv y := by
    funext i
    simp only [AddEquiv.symm_apply_apply]
  right_inv z := Prod.ext (Prod.ext (AddEquiv.apply_symm_apply _ _) (AddEquiv.apply_symm_apply _ _))
    (AddEquiv.apply_symm_apply _ _)
  map_add' _ _ := rfl

/-- The `k`-th power of an injective model, with relation subspace `R` (in `k` copies). -/
abbrev powX (X : BinaryInjModel Fs) (k : ℕ) (R : AddSubgroup (Fin k → X.Mo.Amb × X.OAmb)) :
    BinaryInjModel Fs where
  Mo := powMo X k
  s₃ := k * X.s₃
  Or := powOr X k
  Cr := R.comap (powE X k).symm.toAddMonoidHom

/-- The denominator of an injective model without its relations. -/
noncomputable def baseDen (X : BinaryInjModel Fs) : AddSubgroup (X.Mo.Amb × X.OAmb) :=
  ((AddSubgroup.pi Set.univ fun j => (X.Mo.sq j).den).prod ⊥).prod
    (AddSubgroup.pi Set.univ fun j =>
      ((orthInjModelsJX (X.Or j).J (X.Or j).X)[if (X.Or j).isI0 then 2 else 1]!.2).toAddSubgroup)

theorem baseDen_le_PI (X : BinaryInjModel Fs) : baseDen X ≤ X.PI := by
  intro z hz
  refine AddSubgroup.mem_sup_left (AddSubgroup.mem_prod.2 ⟨?_, (AddSubgroup.mem_prod.1 hz).2⟩)
  exact AddSubgroup.mem_sup_left (AddSubgroup.mem_prod.1 hz).1

theorem powE_equivariant (X : BinaryInjModel Fs) (k : ℕ)
    (R : AddSubgroup (Fin k → X.Mo.Amb × X.OAmb)) (g : ClProd Fs) (y : Fin k → X.Mo.Amb × X.OAmb) :
    powE X k (piRep (Fin k) X.ρI g y) = (powX X k R).ρI g (powE X k y) := rfl

theorem powE_mem_NI (X : BinaryInjModel Fs) (k : ℕ)
    (R : AddSubgroup (Fin k → X.Mo.Amb × X.OAmb)) (y : Fin k → X.Mo.Amb × X.OAmb) :
    powE X k y ∈ (powX X k R).NI ↔ ∀ i, y i ∈ X.NI := by
  have h1 := powPiEquiv_mem_pi k (fun j => (X.Mo.sq j).Amb) (fun j => (X.Mo.sq j).num)
    (fun i => (y i).1.1)
  have h2 := powPiEquiv_mem_pi k
    (fun j => Matrix (Fin (X.Mo.mat j).a) (Fin (X.Mo.mat j).b) (X.Mo.mat j).L)
    (fun j => (X.Mo.mat j).num) (fun i => (y i).1.2)
  have h3 := powPiEquiv_mem_pi k (fun j => Matrix (Fin (Fs (X.Or j).i).n) (Fin (Fs (X.Or j).i).n)
      (Fs (X.Or j).i).K × Matrix (Fin (Fs (X.Or j).i).n) (Fin (Fs (X.Or j).i).n) (Fs (X.Or j).i).K)
    (fun j =>
      ((orthInjModelsJX (X.Or j).J (X.Or j).X)[if (X.Or j).isI0 then 2 else 1]!.1).toAddSubgroup)
    (fun i => (y i).2)
  constructor
  · intro h i
    obtain ⟨hab, hc⟩ := AddSubgroup.mem_prod.1 h
    obtain ⟨ha, hb⟩ := AddSubgroup.mem_prod.1 hab
    exact AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_prod.2 ⟨h1.1 ha i, h2.1 hb i⟩, h3.1 hc i⟩
  · intro h
    have h' := fun i => AddSubgroup.mem_prod.1 (h i)
    exact AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_prod.2 ⟨h1.2 fun i =>
      (AddSubgroup.mem_prod.1 (h' i).1).1, h2.2 fun i => (AddSubgroup.mem_prod.1 (h' i).1).2⟩,
      h3.2 fun i => (h' i).2⟩

theorem powE_mem_PI (X : BinaryInjModel Fs) (k : ℕ)
    (R : AddSubgroup (Fin k → X.Mo.Amb × X.OAmb)) (hR : ∀ y, (∀ i, y i ∈ baseDen X) → y ∈ R)
    (y : Fin k → X.Mo.Amb × X.OAmb) : powE X k y ∈ (powX X k R).PI ↔ y ∈ R := by
  have hCr : ∀ y, powE X k y ∈ (powX X k R).Cr ↔ y ∈ R := by
    intro y
    change (powE X k).symm (powE X k y) ∈ R ↔ _
    rw [AddEquiv.symm_apply_apply]
  have hle : (powX X k R).Mo.den.prod (AddSubgroup.pi Set.univ fun j =>
      ((orthInjModelsJX ((powX X k R).Or j).J ((powX X k R).Or j).X)[if ((powX X k R).Or j).isI0
        then 2 else 1]!.2).toAddSubgroup) ≤ (powX X k R).Cr := by
    intro z hz
    obtain ⟨y, rfl⟩ := (powE X k).surjective z
    rw [hCr]
    refine hR y fun i => ?_
    obtain ⟨hz1, hz2⟩ := AddSubgroup.mem_prod.1 hz
    have hden : (powX X k R).Mo.den =
        (AddSubgroup.pi Set.univ fun j => ((powMo X k).sq j).den).prod ⊥ := by
      change _ ⊔ ⊥ = _
      rw [sup_bot_eq]
    rw [hden] at hz1
    obtain ⟨ha, hb⟩ := AddSubgroup.mem_prod.1 hz1
    have h1 := (powPiEquiv_mem_pi k (fun j => (X.Mo.sq j).Amb) (fun j => (X.Mo.sq j).den)
      (fun i => (y i).1.1)).1 ha
    have h2 : (fun i => (y i).1.2) = 0 :=
      (powPiEquiv k (fun j => Matrix (Fin (X.Mo.mat j).a) (Fin (X.Mo.mat j).b)
        (X.Mo.mat j).L)).map_eq_zero_iff.1 (AddSubgroup.mem_bot.1 hb)
    have h3 := (powPiEquiv_mem_pi k (fun j => Matrix (Fin (Fs (X.Or j).i).n)
        (Fin (Fs (X.Or j).i).n) (Fs (X.Or j).i).K × Matrix (Fin (Fs (X.Or j).i).n)
        (Fin (Fs (X.Or j).i).n) (Fs (X.Or j).i).K)
      (fun j =>
        ((orthInjModelsJX (X.Or j).J (X.Or j).X)[if (X.Or j).isI0 then 2 else 1]!.2).toAddSubgroup)
      (fun i => (y i).2)).1 hz2
    exact AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_prod.2 ⟨h1 i,
      AddSubgroup.mem_bot.2 (congrFun h2 i)⟩, h3 i⟩
  rw [BinaryInjModel.PI, sup_eq_right.2 hle, hCr]

/-- The base model of the dual enveloping algebra: one matrix summand `Hom(X_j, Y_j)` for each
summand of `B` (`ρ₂ = ρ_X^{-t}`, a basic module by `isBasicRep_dual`), nothing else. -/
noncomputable def baseX (Hs : HomSum Fs) : BinaryInjModel Fs where
  Mo :=
    { s₁ := 0
      sq := Fin.elim0
      s₂ := Hs.s
      mat := fun j =>
        { L := Hs.L j
          a := Hs.a j
          b := Hs.b j
          ρ₁ := Hs.ρY j
          ρ₂ := (dualHom (Hs.b j)).comp (Hs.ρX j)
          basic₁ := Hs.basicY j
          basic₂ := W3Cogen.isBasicRep_dual Fs _ (Hs.basicX j)
          herm := none
          hermOK := fun _ h => by cases h }
      C := ⊥ }
  s₃ := 0
  Or := Fin.elim0
  Cr := ⊥

/-- `B` is the ambient space of the base model. -/
noncomputable def baseE (Hs : HomSum Fs) : Hs.B ≃+ (baseX Hs).Mo.Amb × (baseX Hs).OAmb where
  toFun y := ((fun j => j.elim0, y), fun j => j.elim0)
  invFun z := z.1.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Prod.ext (funext fun j => j.elim0) rfl) (funext fun j => j.elim0)
  map_add' _ _ := Prod.ext (Prod.ext (funext fun j => j.elim0) rfl) (funext fun j => j.elim0)

theorem baseE_equivariant (Hs : HomSum Fs) (g : ClProd Fs) (y : Hs.B) :
    baseE Hs (Hs.rep g y) = (baseX Hs).ρI g (baseE Hs y) :=
  Prod.ext (Prod.ext (funext fun j => j.elim0) rfl) (funext fun j => j.elim0)

theorem mem_baseX_NI (Hs : HomSum Fs) (z : (baseX Hs).Mo.Amb × (baseX Hs).OAmb) :
    z ∈ (baseX Hs).NI :=
  AddSubgroup.mem_prod.2 ⟨AddSubgroup.mem_prod.2 ⟨fun j => j.elim0, fun _ _ => trivial⟩,
    fun j => j.elim0⟩

theorem eq_zero_of_mem_baseDen (Hs : HomSum Fs) {z : (baseX Hs).Mo.Amb × (baseX Hs).OAmb}
    (hz : z ∈ baseDen (baseX Hs)) : z = 0 := by
  obtain ⟨hz1, -⟩ := AddSubgroup.mem_prod.1 hz
  obtain ⟨-, hb⟩ := AddSubgroup.mem_prod.1 hz1
  exact Prod.ext (Prod.ext (funext fun j => j.elim0) (AddSubgroup.mem_bot.1 hb))
    (funext fun j => j.elim0)

end P6bC2Img

/-- **The injective cogenerator in characteristic 2** (`family:combined-characteristic-two-action`). For a product of
stable characteristic-2 classical groups and a joint sum `B` of tensor products of degree at most
two, there is one injective model (square and matrix summands of a `BinaryTargetModel`, orthogonal
summands, and a relation subspace) that is injective over the joint enveloping algebra of `B` and
cogenerates the subquotients of `B`: every nonzero vector of an invariant subquotient `N/P`
survives some equivariant map into the model.

Proof (deviation from the paper, recorded): the model is the dual `D(A) = Hom_{F_2}(A, F_2)` of the
joint enveloping algebra `A ≤ End_{F_2}(B)` itself (`family:cogenerators`), realized as the quotient of
`m = dim_{F_2} B` copies of `B` by the kernel of `y ↦ (a ↦ Σ_k b_k^*(a y_k))`
(`P6bC2Img.exists_dualReg_model`): each copy of `B = ⊕_j Hom(X_j, Y_j)` is a sum of matrix summands
`A ↦ ρ_Y(g) A ρ_X(g)^{-t}` (`ρ_X^{-t}` is basic by `W3Cogen.isBasicRep_dual`), and the kernel is
the relation subspace. `D(A)` is injective by extension of functionals and cogenerates by
dualizing a functional (`Duality.lean`, redone for subquotients over `ℤ`). The paper's assembly
from the square, adjoint and orthogonal lemmas yields an explicit cogenerator of dimension
`O(d²)` per module type; the Lean statement records no size bound, so the generic model (of
dimension `(dim_{F_2} B)²`) suffices, and the stable range `hF` is not used. -/
theorem binary_injective_cogenerator {t : ℕ} (Fs : Fin t → ClFactor 2)
    (hF : ClProd.Stable Fs) (Hs : HomSum Fs) :
    ∃ X : BinaryInjModel Fs, IsAInjective Hs.rep X.ρI X.NI X.PI ∧
      ∀ N P : AddSubgroup Hs.B, P ≤ N → IsInv Hs.rep N → IsInv Hs.rep P → ∀ x ∈ N, x ∉ P →
        ∃ f : Hs.B →+ X.Mo.Amb × X.OAmb, (∀ y ∈ N, f y ∈ X.NI) ∧ (∀ y ∈ P, f y ∈ X.PI) ∧
          (∀ g, ∀ y ∈ N, f (Hs.rep g y) - X.ρI g (f y) ∈ X.PI) ∧ f x ∉ X.PI := by
  classical
  -- the stable range `hF` is not needed: the model below is the dual of the enveloping algebra
  have _ := hF
  -- `B` is an `F_2`-space
  have h2 : ∀ x : Hs.B, 2 • x = 0 := fun x => by
    funext j a b
    simp only [Pi.smul_apply, Matrix.smul_apply, Pi.zero_apply, Matrix.zero_apply, two_nsmul]
    exact CharTwo.add_self_eq_zero _
  -- `D(A)` as a quotient of `B^m`
  let _inst : Module (ZMod 2) Hs.B := AddCommGroup.zmodModule h2
  obtain ⟨m, Cr, hinj, hcog⟩ := P6bC2Img.exists_dualReg_model (p := 2) (ρ := Hs.rep)
  -- realized as the `m`-th power of the base model, with relations `Cr`
  let X₀ := P6bC2Img.baseX Hs
  let T₀ : (Fin m → Hs.B) ≃+ (Fin m → X₀.Mo.Amb × X₀.OAmb) :=
    AddEquiv.piCongrRight fun _ => P6bC2Img.baseE Hs
  let R := Cr.comap T₀.symm.toAddMonoidHom
  let T := T₀.trans (P6bC2Img.powE X₀ m)
  have hR : ∀ y, (∀ i, y i ∈ P6bC2Img.baseDen X₀) → y ∈ R := by
    intro y hy
    have : y = 0 := funext fun i => P6bC2Img.eq_zero_of_mem_baseDen Hs (hy i)
    rw [this]
    exact R.zero_mem
  have hT : ∀ g y, T (P6bC2Img.piRep (Fin m) Hs.rep g y) =
      (P6bC2Img.powX X₀ m R).ρI g (T y) := by
    intro g y
    change P6bC2Img.powE X₀ m (T₀ _) = (P6bC2Img.powX X₀ m R).ρI g (P6bC2Img.powE X₀ m (T₀ y))
    rw [← P6bC2Img.powE_equivariant X₀ m R]
    congr 1
    funext i
    exact P6bC2Img.baseE_equivariant Hs g (y i)
  have hTN : ∀ y, T y ∈ (P6bC2Img.powX X₀ m R).NI := fun y =>
    (P6bC2Img.powE_mem_NI X₀ m R _).2 fun i => P6bC2Img.mem_baseX_NI Hs _
  have hTP : ∀ y, T y ∈ (P6bC2Img.powX X₀ m R).PI ↔ y ∈ Cr := by
    intro y
    rw [show T y = P6bC2Img.powE X₀ m (T₀ y) from rfl, P6bC2Img.powE_mem_PI X₀ m R hR]
    change T₀.symm (T₀ y) ∈ Cr ↔ _
    rw [AddEquiv.symm_apply_apply]
  refine ⟨P6bC2Img.powX X₀ m R, P6bC2Img.isAInjective_of_equiv Hs.rep _ _ ⊤ Cr _ _ T hT
    (fun y => ⟨fun _ => AddSubgroup.mem_top _, fun _ => hTN y⟩) hTP hinj, ?_⟩
  intro N P _ _ hP x _ hxP
  obtain ⟨f, hfP, hfeq, hfx⟩ := hcog P hP x hxP
  refine ⟨T.toAddMonoidHom.comp f, fun y _ => hTN _, fun y hy => (hTP _).2 (hfP y hy),
    fun g y _ => ?_, fun h => hfx ((hTP _).1 h)⟩
  have := (hTP _).2 (hfeq g y)
  rwa [map_sub, hT] at this

/-- **Embedding into a power of a cogenerator** (`family:binary-images`, as in
`family:cogenerator`). If an injective model cogenerates the subquotients of `B`, every invariant
subquotient `N/P` embeds equivariantly into a finite power of it, which is again an injective
model: take one map for each vector of the finite set `N \ P`.

Proof: the `k`-th power (`P6bC2Img.powX`, `k = |B|`) repeats every square, matrix and orthogonal
summand `k` times and takes the power of the denominators as its relation subspace
(`P6bC2Img.powE_mem_NI`, `P6bC2Img.powE_mem_PI`); a power of an injective subquotient is
injective (`P6bC2Img.isAInjective_pi`, transported by `P6bC2Img.isAInjective_of_equiv`); and the
map `x ↦ (f_b x)_{b ∈ B}`, with `f_b` detecting `b` when `b ∈ N \ P` and `f_b = 0` otherwise, is
an embedding of `N/P`. -/
theorem binary_embed_of_cogenerator {t : ℕ} (Fs : Fin t → ClFactor 2) (Hs : HomSum Fs)
    (X : BinaryInjModel Fs) (hX : IsAInjective Hs.rep X.ρI X.NI X.PI)
    (hcog : ∀ N P : AddSubgroup Hs.B, P ≤ N → IsInv Hs.rep N → IsInv Hs.rep P → ∀ x ∈ N, x ∉ P →
        ∃ f : Hs.B →+ X.Mo.Amb × X.OAmb, (∀ y ∈ N, f y ∈ X.NI) ∧ (∀ y ∈ P, f y ∈ X.PI) ∧
          (∀ g, ∀ y ∈ N, f (Hs.rep g y) - X.ρI g (f y) ∈ X.PI) ∧ f x ∉ X.PI)
    (N P : AddSubgroup Hs.B) (hPN : P ≤ N) (hN : IsInv Hs.rep N) (hP : IsInv Hs.rep P) :
    ∃ (Mo : BinaryTargetModel Fs) (s₃ : ℕ) (Or : Fin s₃ → OrthSummand Fs)
      (Cr : AddSubgroup (Mo.Amb × ∀ j, Matrix (Fin (Fs (Or j).i).n) (Fin (Fs (Or j).i).n)
        (Fs (Or j).i).K × Matrix (Fin (Fs (Or j).i).n) (Fin (Fs (Or j).i).n) (Fs (Or j).i).K)),
      let ρO : Representation ℤ (ClProd Fs) (∀ j, Matrix (Fin (Fs (Or j).i).n)
          (Fin (Fs (Or j).i).n) (Fs (Or j).i).K × Matrix (Fin (Fs (Or j).i).n)
          (Fin (Fs (Or j).i).n) (Fs (Or j).i).K) :=
        { toFun := fun g => AddMonoidHom.toIntLinearMap
            { toFun := fun Y j =>
                let M := ((twistDualHom 2 _ (Or j).r (Or j).dual (ClProd.nat Fs (Or j).i g) :
                  GL _ _) : Matrix _ _ _)
                (M * (Y j).1 * Mᵀ, M * (Y j).2 * Mᵀ)
              map_zero' := by ext j : 1; simp
              map_add' := fun Y Y' => by ext j : 1; simp [Matrix.mul_add, Matrix.add_mul] }
          map_one' := by ext <;> simp
          map_mul' := fun g h => by ext <;> simp [Matrix.mul_assoc, Matrix.transpose_mul] }
      let ρI := prodRep Mo.rep ρO
      let NI := Mo.num.prod (AddSubgroup.pi Set.univ fun j =>
        ((orthInjModelsJX (Or j).J (Or j).X)[if (Or j).isI0 then 2 else 1]!.1).toAddSubgroup)
      let PI := Mo.den.prod (AddSubgroup.pi Set.univ fun j =>
        ((orthInjModelsJX (Or j).J (Or j).X)[if (Or j).isI0 then 2 else 1]!.2).toAddSubgroup) ⊔ Cr
      IsAInjective Hs.rep ρI NI PI ∧ EmbedsAdd Hs.rep N P ρI NI PI := by
  classical
  -- one map into the model for each vector of `N \ P`
  have hf : ∀ b : Hs.B, ∃ f : Hs.B →+ X.Mo.Amb × X.OAmb, (∀ y ∈ N, f y ∈ X.NI) ∧
      (∀ y ∈ P, f y ∈ X.PI) ∧ (∀ g, ∀ y ∈ N, f (Hs.rep g y) - X.ρI g (f y) ∈ X.PI) ∧
      (b ∈ N → b ∉ P → f b ∉ X.PI) := by
    intro b
    by_cases hb : b ∈ N ∧ b ∉ P
    · obtain ⟨f, h1, h2, h3, h4⟩ := hcog N P hPN hN hP b hb.1 hb.2
      exact ⟨f, h1, h2, h3, fun _ _ => h4⟩
    · exact ⟨0, fun _ _ => X.NI.zero_mem, fun _ _ => X.PI.zero_mem,
        fun g y _ => by simp, fun h1 h2 => (hb ⟨h1, h2⟩).elim⟩
  choose F hF using hf
  let k := Nat.card Hs.B
  let en : Fin k ≃ Hs.B := (Finite.equivFin Hs.B).symm
  let R : AddSubgroup (Fin k → X.Mo.Amb × X.OAmb) := AddSubgroup.pi Set.univ fun _ => X.PI
  have hR : ∀ y, (∀ i, y i ∈ P6bC2Img.baseDen X) → y ∈ R :=
    fun y hy i _ => P6bC2Img.baseDen_le_PI X (hy i)
  have hPI' : ∀ y, P6bC2Img.powE X k y ∈ (P6bC2Img.powX X k R).PI ↔ y ∈ R :=
    P6bC2Img.powE_mem_PI X k R hR
  have hPI : ∀ y, P6bC2Img.powE X k y ∈ (P6bC2Img.powX X k R).PI ↔ ∀ i, y i ∈ X.PI := by
    intro y
    rw [hPI']
    exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  refine ⟨(P6bC2Img.powX X k R).Mo, (P6bC2Img.powX X k R).s₃, (P6bC2Img.powX X k R).Or,
    (P6bC2Img.powX X k R).Cr, ?_⟩
  change IsAInjective Hs.rep (P6bC2Img.powX X k R).ρI (P6bC2Img.powX X k R).NI
      (P6bC2Img.powX X k R).PI ∧
    EmbedsAdd Hs.rep N P (P6bC2Img.powX X k R).ρI (P6bC2Img.powX X k R).NI
      (P6bC2Img.powX X k R).PI
  refine ⟨P6bC2Img.isAInjective_of_equiv Hs.rep (P6bC2Img.piRep (Fin k) X.ρI) _ _ _ _ _
    (P6bC2Img.powE X k) (fun g y => P6bC2Img.powE_equivariant X k R g y)
    (fun y => by rw [P6bC2Img.powE_mem_NI]; exact ⟨fun h i _ => h i, fun h i => h i trivial⟩)
    hPI' (P6bC2Img.isAInjective_pi Hs.rep X.ρI X.NI X.PI (Fin k) hX), ?_⟩
  -- the embedding `x ↦ (f_b x)_b`
  refine ⟨(P6bC2Img.powE X k).toAddMonoidHom.comp (AddMonoidHom.pi fun i => F (en i)),
    fun x hx => ?_, fun x hx hxP => ?_, fun x hx => ?_, fun g x hx => ?_⟩
  · exact (P6bC2Img.powE_mem_NI X k R _).2 fun i => (hF (en i)).1 x hx
  · by_contra hxn
    apply (hF x).2.2.2 hx hxn
    have := (hPI _).1 hxP (en.symm x)
    simpa [en.apply_symm_apply] using this
  · exact (hPI _).2 fun i => (hF (en i)).2.1 x hx
  · exact (hPI (fun i => F (en i) (Hs.rep g x) - X.ρI g (F (en i) x))).2
      fun i => (hF (en i)).2.2.1 g x hx


/-- **`family:binary-images`**, `p = 2`. For a product of stable classical groups
and any joint sum `B` of tensor products of degree at most two (a `HomSum` of basic modules),
every invariant subquotient `N/P` embeds equivariantly into an injective module (over the joint
enveloping algebra) assembled from the explicit models: the square and matrix summands of a
`BinaryTargetModel` (general linear, unitary, symplectic squares and adjoints, semisimple
summands), the orthogonal injectives `I_W, I_0` (`OrthSummand`), and the single trace relation
of the trivial type, recorded in the relation subspace. The paper also bounds the size
polynomially (each module type occurs once; dimensions are `O(d^2)`); this Lean statement does not
record a size bound. A size bound polynomial in `dim B` (not in `d` alone) is
`family_binary_images_card` (`Classical/F1ClMod/BinaryDim.lean`, wave F1); one cogenerator of
`F_2`-dimension `(2d+1)⁴`, independent of `B`, is `family_binary_images_poly`
(`Classical/F2ClMod/BinaryPoly.lean`, wave F2).

Proof (`family:combined-characteristic-two-action`): one injective model cogenerates the subquotients of `B`
(`binary_injective_cogenerator`; the Lean proof uses the dual of the joint enveloping algebra
instead of the paper's assembly, see there), and every `N/P` embeds into a finite power of it
(`binary_embed_of_cogenerator`). -/
theorem family_binary_images {t : ℕ} (Fs : Fin t → ClFactor 2)
    (hF : ClProd.Stable Fs) (Hs : HomSum Fs) (N P : AddSubgroup Hs.B) (hPN : P ≤ N)
    (hN : IsInv Hs.rep N) (hP : IsInv Hs.rep P) :
    ∃ (Mo : BinaryTargetModel Fs) (s₃ : ℕ) (Or : Fin s₃ → OrthSummand Fs)
      (Cr : AddSubgroup (Mo.Amb × ∀ j, Matrix (Fin (Fs (Or j).i).n) (Fin (Fs (Or j).i).n)
        (Fs (Or j).i).K × Matrix (Fin (Fs (Or j).i).n) (Fin (Fs (Or j).i).n) (Fs (Or j).i).K)),
      let ρO : Representation ℤ (ClProd Fs) (∀ j, Matrix (Fin (Fs (Or j).i).n)
          (Fin (Fs (Or j).i).n) (Fs (Or j).i).K × Matrix (Fin (Fs (Or j).i).n)
          (Fin (Fs (Or j).i).n) (Fs (Or j).i).K) :=
        { toFun := fun g => AddMonoidHom.toIntLinearMap
            { toFun := fun Y j =>
                let M := ((twistDualHom 2 _ (Or j).r (Or j).dual (ClProd.nat Fs (Or j).i g) :
                  GL _ _) : Matrix _ _ _)
                (M * (Y j).1 * Mᵀ, M * (Y j).2 * Mᵀ)
              map_zero' := by ext j : 1; simp
              map_add' := fun Y Y' => by ext j : 1; simp [Matrix.mul_add, Matrix.add_mul] }
          map_one' := by ext <;> simp
          map_mul' := fun g h => by ext <;> simp [Matrix.mul_assoc, Matrix.transpose_mul] }
      let ρI := prodRep Mo.rep ρO
      let NI := Mo.num.prod (AddSubgroup.pi Set.univ fun j =>
        ((orthInjModelsJX (Or j).J (Or j).X)[if (Or j).isI0 then 2 else 1]!.1).toAddSubgroup)
      let PI := Mo.den.prod (AddSubgroup.pi Set.univ fun j =>
        ((orthInjModelsJX (Or j).J (Or j).X)[if (Or j).isI0 then 2 else 1]!.2).toAddSubgroup) ⊔ Cr
      IsAInjective Hs.rep ρI NI PI ∧ EmbedsAdd Hs.rep N P ρI NI PI := by
  have h := binary_injective_cogenerator Fs hF Hs
  exact binary_embed_of_cogenerator Fs Hs h.choose h.choose_spec.1 h.choose_spec.2 N P hPN hN hP

end GroupIso.Classical
