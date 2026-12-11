import GroupIso.Classical.Alg.Cogen.PowBlock
import GroupIso.Classical.Alg.Cogen.PowList

/-!
# Powers of presented target models

The `s`-th power `powModel s M` of a presented target model (`ModelPres`, `family:odd-target-models`, `family:binary-target-models`) lists `s` copies of the summands and the block copies of the relations. Summand
`j` of the power is the summand `j % |M|` of `M`, propositionally (`mS`), so the copies are
identified through casts along equalities of summands (`ampCast`, `repCast₁`, `repCast₂`).

* `modelPow s M`: the power structure of `(powModel s M).Amb` over `M.Amb`.
* `get_unflat`: block `k` of the flattened coordinates of the power is read by `M.unflat`.
* `modelOK_pow`: the explicit coordinates of a target model (`ReprRedInst.ModelOK`) pass to powers
  (`powOut`).
-/

namespace GroupIso.Classical.W3Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg

/-! ### Casts along equalities of summands -/

section Cast

variable {S S' S'' : SumPres}

/-- The identification of the ambient spaces of equal summands. -/
noncomputable def ampCast (h : S = S') : S.Amb ≃+ S'.Amb := by subst h; exact AddEquiv.refl _

theorem ampCast_trans (h₁ : S = S') (h₂ : S' = S'') (z : S.Amb) :
    ampCast h₂ (ampCast h₁ z) = ampCast (h₁.trans h₂) z := by
  subst h₁; subst h₂; rfl

theorem ampCast_self (h : S = S) (z : S.Amb) : ampCast h z = z := rfl

/-- Casts within a family of summands along an equality of indices. -/
theorem ampCast_fam {ι : Type*} (F : ι → SumPres) (x : ∀ i, (F i).Amb) {i j : ι} (hij : i = j)
    (h : F i = F j) : ampCast h (x i) = x j := by
  subst hij; rfl

variable {G : Type*} [Group G]

/-- A matrix representation on the first basic module, carried to an equal summand. -/
def repCast₁ (h : S = S') (r : G →* GL (Fin S.a) S.L) : G →* GL (Fin S'.a) S'.L := by
  subst h; exact r

/-- A matrix representation on the second basic module, carried to an equal summand. -/
def repCast₂ (h : S = S') (r : G →* GL (Fin S.b) S.L) : G →* GL (Fin S'.b) S'.L := by
  subst h; exact r

/-- The action `A ↦ r₁(g) A r₂(g)ᵀ` on both copies of a summand. -/
noncomputable def sAct (S : SumPres) (r₁ : G →* GL (Fin S.a) S.L) (r₂ : G →* GL (Fin S.b) S.L)
    (g : G)
    (z : S.Amb) : S.Amb :=
  (((r₁ g : GL _ _) : Matrix (Fin S.a) (Fin S.a) S.L) * z.1 *
      ((r₂ g : GL _ _) : Matrix (Fin S.b) (Fin S.b) S.L)ᵀ,
    ((r₁ g : GL _ _) : Matrix (Fin S.a) (Fin S.a) S.L) * z.2 *
      ((r₂ g : GL _ _) : Matrix (Fin S.b) (Fin S.b) S.L)ᵀ)

theorem ampCast_sAct (h : S' = S) (r₁ : G →* GL (Fin S.a) S.L) (r₂ : G →* GL (Fin S.b) S.L)
    (g : G) (z : S'.Amb) :
    ampCast h (sAct S' (repCast₁ h.symm r₁) (repCast₂ h.symm r₂) g z) =
      sAct S r₁ r₂ g (ampCast h z) := by
  subst h; rfl

theorem ampCast_fam_sAct {ι : Type*} (F : ι → SumPres) (r₁ : ∀ i, G →* GL (Fin (F i).a) (F i).L)
    (r₂ : ∀ i, G →* GL (Fin (F i).b) (F i).L) {i j : ι} (hij : i = j) (h : F i = F j) (g : G)
    (z : (F i).Amb) :
    ampCast h (sAct (F i) (r₁ i) (r₂ i) g z) = sAct (F j) (r₁ j) (r₂ j) g (ampCast h z) := by
  subst hij; rfl

theorem ampCast_unflat {P N : ℕ} (h : S = S') (v : Fin N → ZMod P) (off : ℕ) :
    ampCast h (S.unflat v off) = S'.unflat v off := by
  subst h; rfl

section Inst

variable [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)] [Fact S'.field.p.Prime]
  [Fact (Irreducible S'.field.toPoly)]

theorem mem_num_cast (h : S = S') (z : S.Amb) : ampCast h z ∈ S'.num ↔ z ∈ S.num := by
  subst h; rfl

theorem mem_den_cast (h : S = S') (z : S.Amb) : ampCast h z ∈ S'.den ↔ z ∈ S.den := by
  subst h; rfl

theorem mem_scalar_cast (h : S = S') (z : S.Amb) :
    ampCast h z ∈ (scalarSub (L := S'.L) S'.a S'.b).prod ⊥ ↔
      z ∈ (scalarSub (L := S.L) S.a S.b).prod ⊥ := by
  subst h; rfl

theorem isBasicRep₁_cast {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) (h : S = S')
    (r : G →* GL (Fin S.a) S.L) (Φ : ClProd Fs →* G) :
    IsBasicRep Fs ((repCast₁ h r).comp Φ) ↔ IsBasicRep Fs (r.comp Φ) := by
  subst h; rfl

theorem isBasicRep₂_cast {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) (h : S = S')
    (r : G →* GL (Fin S.b) S.L) (Φ : ClProd Fs →* G) :
    IsBasicRep Fs ((repCast₂ h r).comp Φ) ↔ IsBasicRep Fs (r.comp Φ) := by
  subst h; rfl

end Inst

theorem basicOK₁_cast (I : ReprRedInst) (h : S = S') (r : I.grp →* GL (Fin S.a) S.L) :
    I.BasicOK S'.field S'.a S'.src₁ S'.coord₁ (repCast₁ h r) ↔
      I.BasicOK S.field S.a S.src₁ S.coord₁ r := by
  subst h; rfl

theorem basicOK₂_cast (I : ReprRedInst) (h : S = S') (r : I.grp →* GL (Fin S.b) S.L) :
    I.BasicOK S'.field S'.b S'.src₂ S'.coord₂ (repCast₂ h r) ↔
      I.BasicOK S.field S.b S.src₂ S.coord₂ r := by
  subst h; rfl

theorem kindOK_cast (h : S = S') (r₁ : G →* GL (Fin S.a) S.L) (r₂ : G →* GL (Fin S.b) S.L) :
    S'.KindOK (repCast₁ h r₁) (repCast₂ h r₂) ↔ S.KindOK r₁ r₂ := by
  subst h; rfl

theorem sqOK_cast {p t : ℕ} (Fs : Fin t → ClFactor p) (h : S = S') : S'.SqOK Fs ↔ S.SqOK Fs := by
  subst h; rfl

end Cast

/-! ### Reading a summand from block coordinates -/

section Unflat

theorem vget_blk {P : ℕ} (s n : ℕ) (k : Fin s) (v : Fin (s * n) → ZMod P) (i : ℕ) (hi : i < n) :
    vget v (k * n + i) = vget (blkGet s n k v) i := by
  have h1 : k * n + i < s * n := by
    calc k * n + i < k * n + n := Nat.add_lt_add_left hi _
      _ = (k + 1) * n := by ring
      _ ≤ s * n := Nat.mul_le_mul_right _ k.2
  simp only [vget, h1, hi, dite_true, blkGet_apply]
  congr 1
  ext
  simp only [finProdFinEquiv_apply_val]
  ring

theorem idx_lt {a b f x y t : ℕ} (hx : x < a) (hy : y < b) (ht : t < f) :
    (x * b + y) * f + t < a * b * f := by
  have h1 : x * b + y < a * b :=
    calc x * b + y < x * b + b := Nat.add_lt_add_left hy _
      _ = (x + 1) * b := by ring
      _ ≤ a * b := Nat.mul_le_mul_right _ hx
  calc (x * b + y) * f + t < (x * b + y) * f + f := Nat.add_lt_add_left ht _
    _ = (x * b + y + 1) * f := by ring
    _ ≤ a * b * f := Nat.mul_le_mul_right _ h1

/-- A summand read at offset `k n + off` of a vector of `F_p^{s n}` is the summand read at offset
`off` of block `k`. -/
theorem unflat_blk (S : SumPres) {P : ℕ} (s n : ℕ) (k : Fin s) (v : Fin (s * n) → ZMod P)
    (off : ℕ) (h : off + S.size ≤ n) :
    S.unflat v (k * n + off) = S.unflat (blkGet s n k v) off := by
  have hsz : S.size = 2 * (S.a * S.b * S.field.deg) := rfl
  simp only [SumPres.unflat, Nat.add_assoc]
  refine Prod.ext ?_ ?_ <;> funext x y <;> dsimp only <;> refine Finset.sum_congr rfl fun t _ => ?_
  · rw [vget_blk s n k v _ (by have := idx_lt x.2 y.2 t.2; omega)]
  · rw [vget_blk s n k v _ (by
      have := idx_lt (a := 2 * S.a) (show S.a + (x : ℕ) < 2 * S.a by omega) y.2 t.2
      have e : 2 * S.a * S.b * S.field.deg = 2 * (S.a * S.b * S.field.deg) := by ring
      omega)]

end Unflat

/-! ### The power of a presented model -/

section ModelPow

variable (s : ℕ) (M : ModelPres)

theorem powModel_s : (powModel s M).s = s * M.s := length_rep _ _

theorem powModel_dim : (powModel s M).dim = s * M.dim := by
  simp only [ModelPres.dim, powModel]
  rw [sum_map_rep, smul_eq_mul]

theorem pos_of_powModel {j : ℕ} (hj : j < (powModel s M).s) : 0 < M.s := by
  rw [powModel_s] at hj
  exact Nat.pos_of_ne_zero fun h0 => by rw [h0, Nat.mul_zero] at hj; exact Nat.not_lt_zero _ hj

/-- The summand of `M` copied at the index `j` of the power. -/
def mσ (j : Fin (powModel s M).s) : Fin M.s := ⟨j % M.s, Nat.mod_lt _ (pos_of_powModel s M j.2)⟩

/-- The copy containing the index `j` of the power. -/
def mκ (j : Fin (powModel s M).s) : Fin s :=
  ⟨j / M.s, Nat.div_lt_of_lt_mul (by
    have := lt_of_lt_of_eq j.2 (powModel_s s M); rwa [Nat.mul_comm] at this)⟩

/-- The index of the copy `k` of the summand `j₁`. -/
def mJ (k : Fin s) (j₁ : Fin M.s) : Fin (powModel s M).s :=
  ⟨j₁ + M.s * k, by rw [powModel_s]; exact (finProdFinEquiv (k, j₁)).2⟩

theorem mS (j : Fin (powModel s M).s) : (powModel s M).S j = M.S (mσ s M j) :=
  getElem_rep' s M.summands j _

theorem mσ_J (k : Fin s) (j₁ : Fin M.s) : mσ s M (mJ s M k j₁) = j₁ := by
  ext
  simp only [mσ, mJ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j₁.2]

theorem mκ_J (k : Fin s) (j₁ : Fin M.s) : mκ s M (mJ s M k j₁) = k := by
  ext
  simp only [mκ, mJ]
  rw [Nat.add_mul_div_left _ _ (Nat.pos_of_ne_zero fun h => by
    have := j₁.2; omega), Nat.div_eq_of_lt j₁.2, zero_add]

theorem mJ_κσ (j : Fin (powModel s M).s) : mJ s M (mκ s M j) (mσ s M j) = j := by
  ext
  exact Nat.mod_add_div _ _

theorem mS' (k : Fin s) (j₁ : Fin M.s) : (powModel s M).S (mJ s M k j₁) = M.S j₁ :=
  (mS s M _).trans (congrArg M.S (mσ_J s M k j₁))

theorem off_mJ (k : Fin s) (j₁ : Fin M.s) :
    (powModel s M).off (mJ s M k j₁) = k * M.dim + M.off j₁ := by
  simp only [ModelPres.off, mJ, powModel]
  rw [sum_take_rep _ s M.summands k j₁ k.2 j₁.2.le, smul_eq_mul]
  rfl

theorem off_add_size_le (j₁ : Fin M.s) : M.off j₁ + (M.S j₁).size ≤ M.dim := by
  have h1 : ((M.summands.take (j₁ + 1)).map SumPres.size).sum = M.off j₁ + (M.S j₁).size := by
    rw [List.map_take, List.sum_take_succ _ _ (by simp), ModelPres.off, List.map_take,
      List.getElem_map]
    rfl
  rw [← h1, ModelPres.dim, List.map_take]
  rw [← List.sum_take_add_sum_drop (M.summands.map SumPres.size) (j₁ + 1)]
  exact Nat.le_add_right _ _

/-- The power structure of the ambient space of `powModel s M` over that of `M`. -/
noncomputable def modelPow : PowData s M.Amb (powModel s M).Amb where
  get k :=
    { toFun := fun y j₁ => ampCast (mS' s M k j₁) (y (mJ s M k j₁))
      map_zero' := by funext j₁; simp
      map_add' := fun y y' => by funext j₁; simp }
  put k :=
    { toFun := fun x j => if mκ s M j = k then ampCast (mS s M j).symm (x (mσ s M j)) else 0
      map_zero' := by funext j; simp
      map_add' := fun x x' => by funext j; simp only [Pi.add_apply]; split_ifs <;> simp }
  get_put k l x := by
    funext j₁
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, mκ_J]
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true]
      rw [ampCast_trans]
      exact ampCast_fam M.S x (mσ_J s M k j₁) _
    · simp [hkl]
  sum_put_get y := by
    funext j
    simp only [Finset.sum_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single (mκ s M j) (fun k _ hk => ite_eq_right_iff.2 fun h => absurd h.symm hk)
      (by simp)]
    simp only [↓reduceIte]
    rw [ampCast_trans]
    exact ampCast_fam (powModel s M).S y (mJ_κσ s M j) _

theorem modelPow_get (k : Fin s) (y : (powModel s M).Amb) (j₁ : Fin M.s) :
    (modelPow s M).get k y j₁ = ampCast (mS' s M k j₁) (y (mJ s M k j₁)) := rfl

/-- The power of a product of subgroups of the summands. -/
theorem modelPow_sub_pi (N₁ : ∀ j, AddSubgroup (M.S j).Amb)
    (N' : ∀ j, AddSubgroup ((powModel s M).S j).Amb)
    (hN : ∀ k j₁ z, ampCast (mS' s M k j₁) z ∈ N₁ j₁ ↔ z ∈ N' (mJ s M k j₁)) :
    (modelPow s M).sub (AddSubgroup.pi Set.univ N₁) = AddSubgroup.pi Set.univ N' := by
  ext y
  simp only [PowData.mem_sub, AddSubgroup.mem_pi, Set.mem_univ, true_implies, modelPow_get, hN]
  constructor
  · intro h j
    rw [← mJ_κσ s M j]
    exact h _ _
  · intro h k j₁
    exact h _

/-- Block `k` of the flattened coordinates of the power is read by `M.unflat`. -/
theorem get_unflat {P : ℕ} (v : Fin (s * M.dim) → ZMod P) (k : Fin s) :
    (modelPow s M).get k ((powModel s M).unflat v) = M.unflat (blkGet s M.dim k v) := by
  funext j₁
  rw [modelPow_get]
  change ampCast (mS' s M k j₁) (((powModel s M).S (mJ s M k j₁)).unflat v
    ((powModel s M).off (mJ s M k j₁))) = (M.S j₁).unflat (blkGet s M.dim k v) (M.off j₁)
  rw [ampCast_unflat, off_mJ, unflat_blk _ s M.dim k v _ (off_add_size_le M j₁)]

theorem unflat_zero {P N : ℕ} : M.unflat (0 : Fin N → ZMod P) = 0 := by
  funext j
  simp [ModelPres.unflat, SumPres.unflat, vget]
  rfl

end ModelPow

end GroupIso.Classical.W3Cogen
