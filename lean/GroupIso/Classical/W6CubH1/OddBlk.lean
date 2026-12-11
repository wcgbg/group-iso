import GroupIso.Classical.W6CubH1.OddSchur

/-!
# Block computations for the radical of the odd unitary parabolic (wave 6, key `CubH1`)

Helpers for `GroupIso.Classical.su_cubic_h1_stab_trivChar_odd` (`tensor:su-cubic-cohomology`),
namespace `GroupIso.W6CubH1`:

* `BlkD`, `blkOf`: the blocks `A^{[a]}`, `K_θ`, `(A^{[b]})^*` of a three-block module, with their
  projections and inclusions (`bq3 e c = i ∘ p`);
* `lTensor_blk_zero`, `map_blk_zero`: a Levi-fixed tensor has no component in a product of blocks
  without invariants;
* `pairWt2_of_inv`: an invariant tensor of two factors has weight two (`tensor:su-cubic-cohomology`);
* the center (`tensor:su-cubic-cohomology`): `cen_h0`, `cen_h1` ("Each has zero `L`-invariants. Also
  `Ext^1_L(S, J_d) = 0`");
* the quotient (`tensor:su-cubic-cohomology`): `quo_h1` and `quo_h0_beta` (`Hom_L(W_a, T_β) = 0` for every
  product of blocks `β` except the three weight-four products with one upper block and two middle
  blocks).

All proved; no cited axiom (the inputs of `tensor:gl-cohomology` are hypotheses).
-/

namespace GroupIso.W6CubH1

open GroupIso.Classical Matrix
open scoped TensorProduct

/-- A block of a representation: a representation `σ` with an equivariant projection `p` and an
inclusion `i`. -/
structure BlkD {K L V : Type} [Field K] [Group L] [AddCommGroup V] [Module K V]
    (ρ : Representation K L V) : Type 1 where
  /-- The block space. -/
  B : Type
  [acg : AddCommGroup B]
  [mod : Module K B]
  /-- The action on the block. -/
  σ : Representation K L B
  /-- The projection. -/
  p : V →ₗ[K] B
  /-- The inclusion. -/
  i : B →ₗ[K] V
  hp : ∀ g v, p (ρ g v) = σ g (p v)

attribute [instance] BlkD.acg BlkD.mod

section Generic

variable {K L : Type} [Field K] [Group L] {V₁ V₂ V₃ D : Type} [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃] [AddCommGroup D] [Module K D]
  {ρ₁ : Representation K L V₁} {ρ₂ : Representation K L V₂} {ρ₃ : Representation K L V₃}

theorem map_equivariant {A B A' B' : Type} [AddCommGroup A] [Module K A] [AddCommGroup B]
    [Module K B] [AddCommGroup A'] [Module K A'] [AddCommGroup B'] [Module K B']
    (ρ : Representation K L A) (σ : Representation K L B) (ρ' : Representation K L A')
    (σ' : Representation K L B') (f : A →ₗ[K] A') (h : B →ₗ[K] B')
    (hf : ∀ g x, f (ρ g x) = ρ' g (f x)) (hh : ∀ g y, h (σ g y) = σ' g (h y)) (g : L)
    (z : A ⊗[K] B) :
    TensorProduct.map f h (tp ρ σ g z) = tp ρ' σ' g (TensorProduct.map f h z) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp [tp_apply, hf, hh]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **A fixed tensor has no component in a block product without invariants.** -/
theorem lTensor_blk_zero (τ : Representation K L D) (b₁ : BlkD ρ₁) (b₂ : BlkD ρ₂) (b₃ : BlkD ρ₃)
    (h0 : H0Zero (tp τ (tp b₁.σ (tp b₂.σ b₃.σ)))) (y : D ⊗[K] (V₁ ⊗[K] (V₂ ⊗[K] V₃)))
    (hy : ∀ g, tp τ (tp ρ₁ (tp ρ₂ ρ₃)) g y = y) :
    LinearMap.lTensor D (TensorProduct.map (b₁.i ∘ₗ b₁.p)
      (TensorProduct.map (b₂.i ∘ₗ b₂.p) (b₃.i ∘ₗ b₃.p))) y = 0 := by
  have hsplit : LinearMap.lTensor D (TensorProduct.map (b₁.i ∘ₗ b₁.p)
      (TensorProduct.map (b₂.i ∘ₗ b₂.p) (b₃.i ∘ₗ b₃.p))) =
      LinearMap.lTensor D (TensorProduct.map b₁.i (TensorProduct.map b₂.i b₃.i)) ∘ₗ
        LinearMap.lTensor D (TensorProduct.map b₁.p (TensorProduct.map b₂.p b₃.p)) := by
    rw [← LinearMap.lTensor_comp, ← TensorProduct.map_comp, ← TensorProduct.map_comp]
  have hz0 : LinearMap.lTensor D (TensorProduct.map b₁.p (TensorProduct.map b₂.p b₃.p)) y = 0 := by
    set z := LinearMap.lTensor D (TensorProduct.map b₁.p (TensorProduct.map b₂.p b₃.p)) y
    have hz : ∀ g, tp τ (tp b₁.σ (tp b₂.σ b₃.σ)) g z = z := by
      intro g
      have e : ∀ w, LinearMap.lTensor D (TensorProduct.map b₁.p (TensorProduct.map b₂.p b₃.p))
          (tp τ (tp ρ₁ (tp ρ₂ ρ₃)) g w) =
          tp τ (tp b₁.σ (tp b₂.σ b₃.σ)) g
            (LinearMap.lTensor D (TensorProduct.map b₁.p (TensorProduct.map b₂.p b₃.p)) w) := by
        intro w
        refine map_equivariant τ _ τ _ LinearMap.id _ (fun _ _ => rfl) (fun g' w' => ?_) g w
        refine map_equivariant ρ₁ _ b₁.σ _ b₁.p _ b₁.hp (fun g'' w'' => ?_) g' w'
        exact map_equivariant ρ₂ ρ₃ b₂.σ b₃.σ b₂.p b₃.p b₂.hp b₃.hp g'' w''
      rw [← e, hy]
    have := h0 z (AddSubgroup.mem_top _) fun g => by
      rw [hz, sub_self]; exact AddSubgroup.zero_mem _
    rwa [AddSubgroup.mem_bot] at this
  rw [hsplit, LinearMap.comp_apply, hz0, map_zero]

/-- **A fixed tensor of two factors has no component in a block product without invariants.** -/
theorem map_blk_zero (b₁ : BlkD ρ₁) (b₂ : BlkD ρ₂) (h0 : H0Zero (tp b₁.σ b₂.σ))
    (η : V₁ ⊗[K] V₂) (hη : ∀ g, tp ρ₁ ρ₂ g η = η) :
    TensorProduct.map (b₁.i ∘ₗ b₁.p) (b₂.i ∘ₗ b₂.p) η = 0 := by
  have hsplit : TensorProduct.map (b₁.i ∘ₗ b₁.p) (b₂.i ∘ₗ b₂.p) =
      TensorProduct.map b₁.i b₂.i ∘ₗ TensorProduct.map b₁.p b₂.p := TensorProduct.map_comp _ _ _ _
  have hz0 : TensorProduct.map b₁.p b₂.p η = 0 := by
    have hz : ∀ g, tp b₁.σ b₂.σ g (TensorProduct.map b₁.p b₂.p η) =
        TensorProduct.map b₁.p b₂.p η := fun g => by
      rw [← map_equivariant ρ₁ ρ₂ b₁.σ b₂.σ b₁.p b₂.p b₁.hp b₂.hp g η, hη]
    have := h0 _ (AddSubgroup.mem_top _) fun g => by
      rw [hz, sub_self]; exact AddSubgroup.zero_mem _
    rwa [AddSubgroup.mem_bot] at this
  rw [hsplit, LinearMap.comp_apply, hz0, map_zero]

end Generic

section Blocks

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

local notation "LG" => (⊤ : Subgroup (GL (Fin m) K))

variable {V : Type} [AddCommGroup V] [Module K V]
  {ρ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V}
  {e : V ≃ₗ[K] (Fin m → K) × (K × (Fin m → K))} {a b : ℕ} {N : ℤ}

/-- The upper block `A^{[a]}`. -/
noncomputable def blkU (h : IsBlock3 ρ e a N b) : BlkD ρ where
  B := Fin m → K
  σ := bas LG (a, false)
  p := LinearMap.fst K _ _ ∘ₗ e.toLinearMap
  i := e.symm.toLinearMap ∘ₗ LinearMap.inl K _ _
  hp g v := congrArg Prod.fst (h g v)

/-- The middle block `K_θ`. -/
noncomputable def blkM (h : IsBlock3 ρ e a N b) : BlkD ρ where
  B := K
  σ := chr (dch K m N)
  p := LinearMap.fst K _ _ ∘ₗ LinearMap.snd K _ _ ∘ₗ e.toLinearMap
  i := e.symm.toLinearMap ∘ₗ LinearMap.inr K _ _ ∘ₗ LinearMap.inl K _ _
  hp g v := congrArg (fun x => x.2.1) (h g v)

/-- The lower block `(A^{[b]})^*`. -/
noncomputable def blkL (h : IsBlock3 ρ e a N b) : BlkD ρ where
  B := Fin m → K
  σ := bas LG (b, true)
  p := LinearMap.snd K _ _ ∘ₗ LinearMap.snd K _ _ ∘ₗ e.toLinearMap
  i := e.symm.toLinearMap ∘ₗ LinearMap.inr K _ _ ∘ₗ LinearMap.inr K _ _
  hp g v := congrArg (fun x => x.2.2) (h g v)

/-- The block of weight `c`. -/
noncomputable def blkOf (h : IsBlock3 ρ e a N b) : Fin 3 → BlkD ρ := ![blkL h, blkM h, blkU h]

omit [Fintype K] in
theorem blkOf_bq (h : IsBlock3 ρ e a N b) (c : Fin 3) :
    (blkOf h c).i ∘ₗ (blkOf h c).p = bq3 e c := by
  ext v
  fin_cases c <;> rfl

end Blocks

section Facts

variable {K : Type} [Field K] [Fintype K] [CharP K 2] {m : ℕ}

local notation "LG" => (⊤ : Subgroup (GL (Fin m) K))

/-- **Invariant tensors of two factors have weight two** (`tensor:su-cubic-cohomology`): their components
in `A ⊗ A`, `A^* ⊗ A^*` (no `SL_m`-invariants, `family:finite-tensor-maps`) and in a product of
a natural block with a character block (odd length one) vanish. -/
theorem pairWt2_of_inv (hGL : GLInputs (K := K) LG) (hm : 4 ≤ m) {Vi Vj : Type}
    [AddCommGroup Vi] [Module K Vi] [AddCommGroup Vj] [Module K Vj]
    {ρi : Representation K (⊤ : Subgroup (GL (Fin m) K)) Vi}
    {ρj : Representation K (⊤ : Subgroup (GL (Fin m) K)) Vj} {ei ej} {ai bi aj bj : ℕ}
    {Ni Nj : ℤ} (hi : IsBlock3 ρi ei ai Ni bi) (hj : IsBlock3 ρj ej aj Nj bj) (η : Vi ⊗[K] Vj)
    (hη : ∀ g, tp ρi ρj g η = η) : PairWt2 ei ej η := by
  intro ci cj hc
  rw [← blkOf_bq hi ci, ← blkOf_bq hj cj]
  refine map_blk_zero _ _ ?_ η hη
  fin_cases ci <;> fin_cases cj <;> simp at hc
  · exact pair_h0 le_top hm bi bj true
  · exact (rpH0 K LG).of_iso (RepIso.chrRight _ _) (leaf_h0_1 hGL (by omega) _ _)
  · exact (rpH0 K LG).of_iso (RepIso.chrLeft _ _) (leaf_h0_1 hGL (by omega) _ _)
  · exact (rpH0 K LG).of_iso (RepIso.chrLeft _ _) (leaf_h0_1 hGL (by omega) _ _)
  · exact (rpH0 K LG).of_iso (RepIso.chrRight _ _) (leaf_h0_1 hGL (by omega) _ _)
  · exact pair_h0 le_top hm ai aj false

/-! ### The center -/

section Center

omit [Fintype K] in
theorem finC_bbb (hGL : GLInputs (K := K) LG) (a b : ℕ) (s₁ s₂ s₃ : ℕ × Bool) :
    H0Zero (tp (tp (bas LG (a, true)) (bas LG (b, true)))
      (tp (bas LG s₁) (tp (bas LG s₂) (bas LG s₃)))) :=
  (rpH0 K LG).assoc _ _ _ (bas_quint_h0 hGL _ _ _ _ _)

theorem finC_cbb (hm : 6 ≤ m) (a b : ℕ) (N : ℤ) (hN : dch K m N ≠ 1) (s₂ s₃ : ℕ × Bool) :
    H0Zero (tp (tp (bas LG (a, true)) (bas LG (b, true)))
      (tp (chr (dch K m N)) (tp (bas LG s₂) (bas LG s₃)))) :=
  (rpH0 K LG).of_iso ((pat_pre _ _ (pat_cbb _ _ _)).trans (RepIso.scl _ (RepIso.assoc _ _ _)))
    (leaf_h0_4 (by omega) N hN _ _ _ _)

theorem finC_bcb (hm : 6 ≤ m) (a b : ℕ) (N : ℤ) (hN : dch K m N ≠ 1) (s₁ s₃ : ℕ × Bool) :
    H0Zero (tp (tp (bas LG (a, true)) (bas LG (b, true)))
      (tp (bas LG s₁) (tp (chr (dch K m N)) (bas LG s₃)))) :=
  (rpH0 K LG).of_iso ((pat_pre _ _ (pat_bcb _ _ _)).trans (RepIso.scl _ (RepIso.assoc _ _ _)))
    (leaf_h0_4 (by omega) N hN _ _ _ _)

theorem finC_bbc (hm : 6 ≤ m) (a b : ℕ) (N : ℤ) (hN : dch K m N ≠ 1) (s₁ s₂ : ℕ × Bool) :
    H0Zero (tp (tp (bas LG (a, true)) (bas LG (b, true)))
      (tp (bas LG s₁) (tp (bas LG s₂) (chr (dch K m N))))) :=
  (rpH0 K LG).of_iso ((pat_pre _ _ (pat_bbc _ _ _)).trans (RepIso.scl _ (RepIso.assoc _ _ _)))
    (leaf_h0_4 (by omega) N hN _ _ _ _)

theorem finC_ccb (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (a b : ℕ)
    (N N' : ℤ) (s : ℕ × Bool) :
    H0Zero (tp (tp (bas LG (a, true)) (bas LG (b, true)))
      (tp (chr (dch K m N)) (tp (chr (dch K m N')) (bas LG s)))) :=
  (rpH0 K LG).of_iso ((pat_pre _ _ (pat_ccb _ _ _)).trans (RepIso.scl _ (RepIso.assoc _ _ _)))
    (by rw [← dch_add]; exact leaf_h0_3 hGL (by omega) _ _ _ _)

theorem finC_cbc (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (a b : ℕ)
    (N N' : ℤ) (s : ℕ × Bool) :
    H0Zero (tp (tp (bas LG (a, true)) (bas LG (b, true)))
      (tp (chr (dch K m N)) (tp (bas LG s) (chr (dch K m N'))))) :=
  (rpH0 K LG).of_iso ((pat_pre _ _ (pat_cbc _ _ _)).trans (RepIso.scl _ (RepIso.assoc _ _ _)))
    (by rw [← dch_add]; exact leaf_h0_3 hGL (by omega) _ _ _ _)

theorem finC_bcc (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (a b : ℕ)
    (N N' : ℤ) (s : ℕ × Bool) :
    H0Zero (tp (tp (bas LG (a, true)) (bas LG (b, true)))
      (tp (bas LG s) (tp (chr (dch K m N)) (chr (dch K m N'))))) :=
  (rpH0 K LG).of_iso ((pat_pre _ _ (pat_bcc _ _ _)).trans (RepIso.scl _ (RepIso.assoc _ _ _)))
    (by rw [← dch_add]; exact leaf_h0_3 hGL (by omega) _ _ _ _)

theorem finC_ccc (hm : 6 ≤ m) (a b : ℕ) (N N' N'' : ℤ) :
    H0Zero (tp (tp (bas LG (a, true)) (bas LG (b, true)))
      (tp (chr (dch K m N)) (tp (chr (dch K m N')) (chr (dch K m N''))))) :=
  (rpH0 K LG).of_iso ((pat_pre _ _ (pat_ccc _ _ _)).trans (RepIso.scl _ (RepIso.trivRight _)))
    (by rw [← dch_add, ← dch_add]; exact leaf_h0_2 (by omega) _ _ _ (Or.inr rfl))

/-- **No invariant maps from the Hermitian center to the cubic module** (`tensor:su-cubic-cohomology`):
"With three factors that are twists of `A` or its dual, the coefficient module ... is a tensor
product of five natural or dual factors ...; with two such factors it has a nontrivial
determinant character; with one it is either such a character or a tensor product of three ...;
with none it is a determinant twist of a tensor product of two dual natural modules ... Each has
zero `L`-invariants." -/
theorem cen_h0 (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (a b : ℕ) {V₁ V₂ V₃ : Type}
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    [AddCommGroup V₃] [Module K V₃] {ρ₁ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₁}
    {ρ₂ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₂}
    {ρ₃ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₃} {e₁ e₂ e₃}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} {N₁ N₂ N₃ : ℤ}
    (h₁ : IsBlock3 ρ₁ e₁ a₁ N₁ b₁) (h₂ : IsBlock3 ρ₂ e₂ a₂ N₂ b₂) (h₃ : IsBlock3 ρ₃ e₃ a₃ N₃ b₃)
    (hN₁ : dch K m N₁ ≠ 1) (hN₂ : dch K m N₂ ≠ 1) (hN₃ : dch K m N₃ ≠ 1) :
    H0Zero (tp (tp (bas LG (a, true)) (bas LG (b, true))) (tp ρ₁ (tp ρ₂ ρ₃))) := by
  refine splitP₁ (rpH0 K LG) h₁ _ _ ?_ ?_ ?_ <;> refine splitP₂ (rpH0 K LG) h₂ _ _ _ ?_ ?_ ?_ <;>
    refine splitP₃ (rpH0 K LG) h₃ _ _ _ ?_ ?_ ?_ <;>
    first
    | exact finC_bbb hGL a b _ _ _
    | exact finC_cbb hm a b _ (by assumption) _ _
    | exact finC_bcb hm a b _ (by assumption) _ _
    | exact finC_bbc hm a b _ (by assumption) _ _
    | exact finC_ccb hGL hm a b _ _ _
    | exact finC_cbc hGL hm a b _ _ _
    | exact finC_bcc hGL hm a b _ _ _
    | exact finC_ccc hm a b _ _ _

/-- **`H^1` of the dual center parameters with one factor** (`tensor:su-cubic-cohomology`: "a
constituent that is a twist of `A` or its dual gives cubic `H^1`, while a `K t` constituent gives a
nontrivial determinant twist of a tensor product of two natural or dual factors"). -/
theorem cen_h1 (hGL : GLInputs (K := K) LG) (hm : 8 ≤ m) (a b : ℕ) {V : Type} [AddCommGroup V]
    [Module K V]
    {ρ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V} {e} {a₀ b₀ : ℕ} {N : ℤ}
    (h : IsBlock3 ρ e a₀ N b₀) :
    H1Zero (tp (tp (bas LG (a, true)) (bas LG (b, true))) ρ) :=
  splitP (rpH1 K LG) h _ ((rpH1 K LG).assoc _ _ _ (bas_cube_h1 hGL _ _ _))
    ((rpH1 K LG).of_iso (RepIso.chrRight _ _) (leaf_h1_2 (by omega) _ _ _))
    ((rpH1 K LG).assoc _ _ _ (bas_cube_h1 hGL _ _ _))

end Center

/-! ### The quotient of the radical -/

section Quotient

omit [Fintype K] [CharP K 2] in
theorem chiA_inv_dch (N : ℤ) (a : ℕ) : (chiA (dch K m N) a)⁻¹ = dch K m (2 ^ a * N) := by
  refine MonoidHom.ext fun A => ?_
  simp only [chiA, MonoidHom.inv_apply, MonoidHom.comp_apply, powMonoidHom_apply, dch_apply,
    inv_pow, inv_inv]
  rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm]
  push_cast
  rfl

/-- **`H^1` of `W_a^*` with one factor** (`tensor:su-cubic-cohomology`: "`Ext^1_L(W_a, J_d) = 0`. A target
that is a twist of `A` or its dual has a nontrivial determinant twist, and a `K t` target reduces to
natural or dual coefficients with or without such a twist"). -/
theorem quo_h1 (hm : 8 ≤ m) (Nχ : ℤ) (a : ℕ) {V : Type} [AddCommGroup V] [Module K V]
    {ρ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V} {e} {a₀ b₀ : ℕ} {N : ℤ}
    (h : IsBlock3 ρ e a₀ N b₀) :
    H1Zero (tp (parD (chiA (dch K m Nχ) a) a) ρ) := by
  show H1Zero (tp (scl (chiA (dch K m Nχ) a)⁻¹ (bas LG (a, true))) ρ)
  rw [chiA_inv_dch]
  refine splitP (rpH1 K LG) h _ ?_ ?_ ?_
  · exact (rpH1 K LG).of_iso (RepIso.sclLeft _ _ _) (leaf_h1_2 hm _ _ _)
  · refine (rpH1 K LG).of_iso ((RepIso.sclLeft _ _ _).trans ((RepIso.scl _
      (RepIso.chrRight _ _)).trans (RepIso.sclScl _ _ _))) ?_
    rw [← dch_add]
    exact leaf_h1_1 hm _ _
  · exact (rpH1 K LG).of_iso (RepIso.sclLeft _ _ _) (leaf_h1_2 hm _ _ _)

/-- The products of blocks with one upper block and two middle blocks. -/
def SpecialB (β : Fin 3 × Fin 3 × Fin 3) : Prop := β = (2, 1, 1) ∨ β = (1, 2, 1) ∨ β = (1, 1, 2)

instance (β : Fin 3 × Fin 3 × Fin 3) : Decidable (SpecialB β) := by
  unfold SpecialB; infer_instance

section FinQ

variable (M : ℤ) (a : ℕ)

theorem finQ_bbb (hm : 6 ≤ m) (hM : dch K m M ≠ 1) (s₁ s₂ s₃ : ℕ × Bool) :
    H0Zero (tp (scl (dch K m M) (bas LG (a, true)))
      (tp (bas LG s₁) (tp (bas LG s₂) (bas LG s₃)))) :=
  (rpH0 K LG).of_iso (RepIso.sclLeft _ _ _) (leaf_h0_4 (by omega) M hM _ _ _ _)

theorem finQ_cbb (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (N : ℤ) (s₂ s₃ : ℕ × Bool) :
    H0Zero (tp (scl (dch K m M) (bas LG (a, true)))
      (tp (chr (dch K m N)) (tp (bas LG s₂) (bas LG s₃)))) :=
  (rpH0 K LG).of_iso ((RepIso.sclLeft _ _ _).trans ((RepIso.scl _ (pat_pre _ _
    (pat_cbb _ _ _))).trans (RepIso.sclScl _ _ _)))
    (by rw [← dch_add]; exact leaf_h0_3 hGL (by omega) _ _ _ _)

theorem finQ_bcb (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (N : ℤ) (s₁ s₃ : ℕ × Bool) :
    H0Zero (tp (scl (dch K m M) (bas LG (a, true)))
      (tp (bas LG s₁) (tp (chr (dch K m N)) (bas LG s₃)))) :=
  (rpH0 K LG).of_iso ((RepIso.sclLeft _ _ _).trans ((RepIso.scl _ (pat_pre _ _
    (pat_bcb _ _ _))).trans (RepIso.sclScl _ _ _)))
    (by rw [← dch_add]; exact leaf_h0_3 hGL (by omega) _ _ _ _)

theorem finQ_bbc (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (N : ℤ) (s₁ s₂ : ℕ × Bool) :
    H0Zero (tp (scl (dch K m M) (bas LG (a, true)))
      (tp (bas LG s₁) (tp (bas LG s₂) (chr (dch K m N))))) :=
  (rpH0 K LG).of_iso ((RepIso.sclLeft _ _ _).trans ((RepIso.scl _ (pat_pre _ _
    (pat_bbc _ _ _))).trans (RepIso.sclScl _ _ _)))
    (by rw [← dch_add]; exact leaf_h0_3 hGL (by omega) _ _ _ _)

theorem finQ_ccb (hm : 6 ≤ m) (N N' : ℤ) (b : ℕ) :
    H0Zero (tp (scl (dch K m M) (bas LG (a, true)))
      (tp (chr (dch K m N)) (tp (chr (dch K m N')) (bas LG (b, true))))) :=
  (rpH0 K LG).of_iso ((RepIso.sclLeft _ _ _).trans ((RepIso.scl _ (pat_pre _ _
    (pat_ccb _ _ _))).trans (RepIso.sclScl _ _ _)))
    (by rw [← dch_add, ← dch_add]; exact leaf_h0_2 (by omega) _ _ _ (Or.inr rfl))

theorem finQ_cbc (hm : 6 ≤ m) (N N' : ℤ) (b : ℕ) :
    H0Zero (tp (scl (dch K m M) (bas LG (a, true)))
      (tp (chr (dch K m N)) (tp (bas LG (b, true)) (chr (dch K m N'))))) :=
  (rpH0 K LG).of_iso ((RepIso.sclLeft _ _ _).trans ((RepIso.scl _ (pat_pre _ _
    (pat_cbc _ _ _))).trans (RepIso.sclScl _ _ _)))
    (by rw [← dch_add, ← dch_add]; exact leaf_h0_2 (by omega) _ _ _ (Or.inr rfl))

theorem finQ_bcc (hm : 6 ≤ m) (N N' : ℤ) (b : ℕ) :
    H0Zero (tp (scl (dch K m M) (bas LG (a, true)))
      (tp (bas LG (b, true)) (tp (chr (dch K m N)) (chr (dch K m N'))))) :=
  (rpH0 K LG).of_iso ((RepIso.sclLeft _ _ _).trans ((RepIso.scl _ (pat_pre _ _
    (pat_bcc _ _ _))).trans (RepIso.sclScl _ _ _)))
    (by rw [← dch_add, ← dch_add]; exact leaf_h0_2 (by omega) _ _ _ (Or.inr rfl))

theorem finQ_ccc (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (N N' N'' : ℤ) :
    H0Zero (tp (scl (dch K m M) (bas LG (a, true)))
      (tp (chr (dch K m N)) (tp (chr (dch K m N')) (chr (dch K m N''))))) :=
  (rpH0 K LG).of_iso ((RepIso.sclLeft _ _ _).trans ((RepIso.scl _ ((pat_pre _ _
    (pat_ccc _ _ _)).trans (RepIso.scl _ (RepIso.trivRight _)))).trans (RepIso.sclScl _ _ _)))
    (by rw [← dch_add, ← dch_add, ← dch_add]; exact leaf_h0_1 hGL (by omega) _ _)

end FinQ

/-- **No Levi maps from `W_a` to a product of blocks other than the special ones** (`tensor:su-cubic-cohomology`): `Hom_L(W_a, T_β) = 0` unless `β` has one upper block (a twist of `A`) and two middle
blocks (`K t`): with three natural blocks the coefficient has the nontrivial character
`χ^{2^a}` (length four), with two natural blocks it has length three, with one lower block it is a
determinant twist of two duals, and with none it has length one. -/
theorem quo_h0_beta (hGL : GLInputs (K := K) LG) (hm : 6 ≤ m) (Nχ : ℤ) (a : ℕ)
    (hχ : dch K m (2 ^ a * Nχ) ≠ 1) {V₁ V₂ V₃ : Type} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] [AddCommGroup V₃] [Module K V₃]
    {ρ₁ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₁}
    {ρ₂ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₂}
    {ρ₃ : Representation K (⊤ : Subgroup (GL (Fin m) K)) V₃} {e₁ e₂ e₃}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ} {N₁ N₂ N₃ : ℤ}
    (h₁ : IsBlock3 ρ₁ e₁ a₁ N₁ b₁) (h₂ : IsBlock3 ρ₂ e₂ a₂ N₂ b₂) (h₃ : IsBlock3 ρ₃ e₃ a₃ N₃ b₃)
    (β : Fin 3 × Fin 3 × Fin 3) (hβ : ¬ SpecialB β) :
    H0Zero (tp (parD (chiA (dch K m Nχ) a) a) (tp (blkOf h₁ β.1).σ
      (tp (blkOf h₂ β.2.1).σ (blkOf h₃ β.2.2).σ))) := by
  show H0Zero (tp (scl (chiA (dch K m Nχ) a)⁻¹ (bas LG (a, true))) _)
  rw [chiA_inv_dch]
  obtain ⟨c₁, c₂, c₃⟩ := β
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases c₃
  · exact finQ_bbb _ a hm hχ _ _ _
  · exact finQ_bbc _ a hGL hm _ _ _
  · exact finQ_bbb _ a hm hχ _ _ _
  · exact finQ_bcb _ a hGL hm _ _ _
  · exact finQ_bcc _ a hm _ _ _
  · exact finQ_bcb _ a hGL hm _ _ _
  · exact finQ_bbb _ a hm hχ _ _ _
  · exact finQ_bbc _ a hGL hm _ _ _
  · exact finQ_bbb _ a hm hχ _ _ _
  · exact finQ_cbb _ a hGL hm _ _ _
  · exact finQ_cbc _ a hm _ _ _
  · exact finQ_cbb _ a hGL hm _ _ _
  · exact finQ_ccb _ a hm _ _ _
  · exact finQ_ccc _ a hGL hm _ _ _
  · exact (hβ (by decide)).elim
  · exact finQ_cbb _ a hGL hm _ _ _
  · exact (hβ (by decide)).elim
  · exact finQ_cbb _ a hGL hm _ _ _
  · exact finQ_bbb _ a hm hχ _ _ _
  · exact finQ_bbc _ a hGL hm _ _ _
  · exact finQ_bbb _ a hm hχ _ _ _
  · exact finQ_bcb _ a hGL hm _ _ _
  · exact (hβ (by decide)).elim
  · exact finQ_bcb _ a hGL hm _ _ _
  · exact finQ_bbb _ a hm hχ _ _ _
  · exact finQ_bbc _ a hGL hm _ _ _
  · exact finQ_bbb _ a hm hχ _ _ _

end Quotient

end Facts

end GroupIso.W6CubH1
