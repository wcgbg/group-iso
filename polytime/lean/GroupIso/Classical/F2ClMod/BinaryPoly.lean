import GroupIso.Classical.F1ClMod.BinaryDim
import GroupIso.Classical.F2ClMod.Univ

/-!
# A cogenerator of polynomial dimension in `d` for `family:binary-images` (wave F2, `ClMod`)

`family:binary-images`: "Its injective cogenerator has polynomial dimension in `d`". Wave F1 bounded
the cogenerator of `family_binary_images` by `(dim_{F_2} B)²`, which depends on the multiplicities
in the joint sum `B`. Here one injective model, depending only on the factors, serves every joint
sum, and it has `F_2`-dimension `(2d + 1)⁴`, `d = Σ_i [K_i : F_2] n_i`:

* `F2ClMod.isAInjective_of_rel`: injectivity over a larger enveloping algebra (more relations
  on the test modules) implies injectivity over a smaller one;
* `binary_injective_cogenerator_poly`: the dual `D(A_Z)` of the enveloping algebra of the
  universal joint sum `Z = F2ClMod.uniHS` (`⊕_{x, y} Hom_{F_2}(U_x, U_y)` over
  `U_x ∈ {F_2, V_i, V_i^*}`, of `F_2`-dimension `(2d+1)²`), realized on `(2d+1)²` copies of `Z`,
  is injective over the enveloping algebra of every joint sum `B` and cogenerates its invariant
  subquotients. The enveloping algebra of `B` is a quotient of that of `Z`
  (`F2ClMod.rel_uniHS`: "identifying isomorphic occurrences", `family:binary-images`), and `D(A_Z)`
  cogenerates every `A_Z`-module (`F2ClMod.exists_dualReg_model_gen`);
* `family_binary_images_poly`: every invariant subquotient `N/P` of a joint sum embeds into `k`
  copies of this cogenerator, `2^k |P| ≤ |N|` (so `k ≤ dim(N/P)`), with
  `binary_embed_of_cogenerator_card`.

Deviation (recorded): the paper assembles its cogenerator from the explicit quotient models of
Lemmas `family:gl-square`, `family:sp-square`, `family:su-square`,
Proposition `family:orthogonal-image` and the adjoint cases of `family:binary-adjoint`, each of
dimension `O(d²)`, one per module type. The model here is `D(A_Z)`, a quotient of copies of the
matrix summands `Hom_{F_2}(U_x, U_y)`; its dimension is polynomial in `d` (degree 4) but it is not
built from those explicit models. `F4Inj.family_binary_images_assembly` proves the assembly
operations of `family:binary-images`, including identification of isomorphic modules and separation
of different types.

All proved, without axioms beyond Lean's core (the stable range is not used).
-/

namespace GroupIso.F2ClMod

open GroupIso.Classical

/-- Injectivity transfers to an enveloping algebra with more relations: if every relation of
`ρA` holds for `ρB`, an injective module over the algebra of `ρA` is injective over that of
`ρB` (its test modules satisfy the relations of `ρB`, hence those of `ρA`). -/
theorem isAInjective_of_rel {D W WA WB : Type*} [Group D] [AddCommGroup W] [AddCommGroup WA]
    [AddCommGroup WB] (ρA : Representation ℤ D WA) (ρB : Representation ℤ D WB)
    (ρ : Representation ℤ D W) (N P : AddSubgroup W)
    (hrel : ∀ c : D →₀ ℤ, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • ρB g) = 0)
    (h : IsAInjective ρA ρ N P) : IsAInjective ρB ρ N P :=
  fun U _ σ hσ => h U σ fun c hc => hσ c (hrel c hc)

end GroupIso.F2ClMod

namespace GroupIso.Classical

open Matrix GroupIso.F2ClMod

/-- **The injective cogenerator in characteristic 2 has polynomial dimension in `d`** (`family:binary-images`). For a product of classical groups in characteristic 2 there is one injective model
(matrix summands of a `BinaryTargetModel` and a relation subspace) whose ambient space has
`2^{(2d+1)⁴}` elements, `d = Σ_i [K_i : F_2] n_i`, such that for every joint sum `B` of tensor
products of degree at most two (a `HomSum` of basic modules) it is injective over the joint
enveloping algebra of `B` and cogenerates the invariant subquotients of `B`.

The model is the dual `D(A_Z)` of the enveloping algebra of the universal joint sum
`Z = F2ClMod.uniHS` (see the module docstring for the deviation from the paper's assembly). -/
theorem binary_injective_cogenerator_poly {t : ℕ} (Fs : Fin t → ClFactor 2) :
    ∃ X : BinaryInjModel Fs, Nat.card (X.Mo.Amb × X.OAmb) = 2 ^ (2 * ClProd.d Fs + 1) ^ 4 ∧
      ∀ Hs : HomSum Fs, IsAInjective Hs.rep X.ρI X.NI X.PI ∧
        ∀ N P : AddSubgroup Hs.B, P ≤ N → IsInv Hs.rep N → IsInv Hs.rep P → ∀ x ∈ N, x ∉ P →
          ∃ f : Hs.B →+ X.Mo.Amb × X.OAmb, (∀ y ∈ N, f y ∈ X.NI) ∧ (∀ y ∈ P, f y ∈ X.PI) ∧
            (∀ g, ∀ y ∈ N, f (Hs.rep g y) - X.ρI g (f y) ∈ X.PI) ∧ f x ∉ X.PI := by
  classical
  set Z := uniHS Fs
  have h2 : ∀ x : Z.B, 2 • x = 0 := fun x => by
    funext j a b
    simp only [Pi.smul_apply, Matrix.smul_apply, Pi.zero_apply, Matrix.zero_apply, two_nsmul]
    exact CharTwo.add_self_eq_zero _
  let _inst : Module (ZMod 2) Z.B := AddCommGroup.zmodModule h2
  obtain ⟨m, Cr, hm, hinj, hcog⟩ := exists_dualReg_model_gen (p := 2) (ρ := Z.rep)
  let X₀ := P6bC2Img.baseX Z
  let T₀ : (Fin m → Z.B) ≃+ (Fin m → X₀.Mo.Amb × X₀.OAmb) :=
    AddEquiv.piCongrRight fun _ => P6bC2Img.baseE Z
  let R := Cr.comap T₀.symm.toAddMonoidHom
  let T := T₀.trans (P6bC2Img.powE X₀ m)
  have hR : ∀ y, (∀ i, y i ∈ P6bC2Img.baseDen X₀) → y ∈ R := by
    intro y hy
    have : y = 0 := funext fun i => P6bC2Img.eq_zero_of_mem_baseDen Z (hy i)
    rw [this]
    exact R.zero_mem
  have hT : ∀ g y, T (P6bC2Img.piRep (Fin m) Z.rep g y) =
      (P6bC2Img.powX X₀ m R).ρI g (T y) := by
    intro g y
    change P6bC2Img.powE X₀ m (T₀ _) = (P6bC2Img.powX X₀ m R).ρI g (P6bC2Img.powE X₀ m (T₀ y))
    rw [← P6bC2Img.powE_equivariant X₀ m R]
    congr 1
    funext i
    exact P6bC2Img.baseE_equivariant Z g (y i)
  have hTN : ∀ y, T y ∈ (P6bC2Img.powX X₀ m R).NI := fun y =>
    (P6bC2Img.powE_mem_NI X₀ m R _).2 fun i => P6bC2Img.mem_baseX_NI Z _
  have hTP : ∀ y, T y ∈ (P6bC2Img.powX X₀ m R).PI ↔ y ∈ Cr := by
    intro y
    rw [show T y = P6bC2Img.powE X₀ m (T₀ y) from rfl, P6bC2Img.powE_mem_PI X₀ m R hR]
    change T₀.symm (T₀ y) ∈ Cr ↔ _
    rw [AddEquiv.symm_apply_apply]
  have hinjZ : IsAInjective Z.rep (P6bC2Img.powX X₀ m R).ρI (P6bC2Img.powX X₀ m R).NI
      (P6bC2Img.powX X₀ m R).PI :=
    P6bC2Img.isAInjective_of_equiv Z.rep _ _ ⊤ Cr _ _ T hT
      (fun y => ⟨fun _ => AddSubgroup.mem_top _, fun _ => hTN y⟩) hTP hinj
  refine ⟨P6bC2Img.powX X₀ m R, ?_, fun Hs => ⟨isAInjective_of_rel Z.rep Hs.rep _ _ _
    (fun c hc => rel_uniHS Fs Hs c hc) hinjZ, ?_⟩⟩
  · -- the size: `|Z|^m` with `2^m = |Z| = 2^{(2d+1)²}`
    have hZ : Nat.card Z.B = 2 ^ (2 * ClProd.d Fs + 1) ^ 2 := card_uniHS Fs
    have hm2 : 2 ^ m = Nat.card Z.B := by
      rw [hm, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Z.B), Nat.card_zmod]
    have hmv : m = (2 * ClProd.d Fs + 1) ^ 2 := by
      rw [hZ] at hm2
      exact Nat.pow_right_injective le_rfl hm2
    rw [← Nat.card_congr T.toEquiv, Nat.card_fun, Nat.card_fin, hZ, hmv, ← pow_mul, ← pow_add]
  · intro N P _ _ hP x _ hxP
    obtain ⟨f, hfP, hfeq, hfx⟩ := hcog Hs.B Hs.rep (fun c hc => rel_uniHS Fs Hs c hc) P hP x hxP
    refine ⟨T.toAddMonoidHom.comp f, fun y _ => hTN _, fun y hy => (hTP _).2 (hfP y hy),
      fun g y _ => ?_, fun h => hfx ((hTP _).1 h)⟩
    have := (hTP _).2 (hfeq g y)
    rwa [map_sub, hT] at this

/-- **`family:binary-images` with a cogenerator of polynomial dimension in `d`** (`family:binary-images`). For a product of classical groups in characteristic 2 there is one
injective model `X` with `2^{(2d+1)⁴}` elements (`d = Σ_i [K_i : F_2] n_i`) such that every invariant
subquotient `N/P` of every joint sum `B` of tensor products of degree at most two embeds
equivariantly into an injective model `Y` (over the joint enveloping algebra of `B`) made of `k`
copies of `X`, with `2^k |P| ≤ |N|` (so `k ≤ dim_{F_2}(N/P)`): the target has `F_2`-dimension at
most `(2d+1)⁴ · dim(N/P)`, independently of the multiplicities in `B`.

Proved from `binary_injective_cogenerator_poly` and `binary_embed_of_cogenerator_card`. -/
theorem family_binary_images_poly {t : ℕ} (Fs : Fin t → ClFactor 2) :
    ∃ X : BinaryInjModel Fs, Nat.card (X.Mo.Amb × X.OAmb) = 2 ^ (2 * ClProd.d Fs + 1) ^ 4 ∧
      ∀ (Hs : HomSum Fs) (N P : AddSubgroup Hs.B), P ≤ N → IsInv Hs.rep N → IsInv Hs.rep P →
        ∃ Y : BinaryInjModel Fs, IsAInjective Hs.rep Y.ρI Y.NI Y.PI ∧
          EmbedsAdd Hs.rep N P Y.ρI Y.NI Y.PI ∧
          ∃ k : ℕ, 2 ^ k * Nat.card P ≤ Nat.card N ∧
            Nat.card (Y.Mo.Amb × Y.OAmb) = Nat.card (X.Mo.Amb × X.OAmb) ^ k := by
  obtain ⟨X, hX, h⟩ := binary_injective_cogenerator_poly Fs
  exact ⟨X, hX, fun Hs N P hPN hN hP =>
    binary_embed_of_cogenerator_card Fs Hs X (h Hs).1 (h Hs).2 N P hPN hN hP⟩

end GroupIso.Classical
