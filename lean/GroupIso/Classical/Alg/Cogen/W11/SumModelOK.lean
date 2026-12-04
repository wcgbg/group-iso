import GroupIso.Classical.Alg.Cogen.W11.SumList

/-!
# The explicit target model of a direct sum

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`: the target coordinates of the
assembled model), namespace `GroupIso.W11Cogen`. In characteristic two, `ReprRedInst.ModelOK`
(the target model in explicit coordinates, `family:representation-reduction`) passes from two answers
to their direct sum (`modelOK_sum`): the summands of both keep their basic modules, kinds, forms
and square models, the relations of the sum are the block copies of the relations, and the
block-diagonal matrix `toModel` is an isomorphism of `E₁ ⊕ E₂` onto the sum of the models.

Summand `j` of `sumModel M₁ M₂` is a summand of `M₁` or of `M₂`, propositionally (`sS₁`, `sS₂`), so
the summands are identified through casts along equalities of summands (`W3Cogen.ampCast`).
-/

namespace GroupIso.W11Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W3Cogen

/-! ### Reading summands from block coordinates -/

section Unflat

variable {P : ℕ}

theorem vget_get₁ (m n : ℕ) (v : Fin (m + n) → ZMod P) {k : ℕ} (hk : k < m) :
    vget v k = vget ((vecBi m n).get₁ v) k := by
  have hk' : k < m + n := by omega
  simp only [vget, hk, hk', dite_true, vecBi_get₁']
  rfl

theorem vget_get₂ (m n : ℕ) (v : Fin (m + n) → ZMod P) {k : ℕ} (hk : k < n) :
    vget v (m + k) = vget ((vecBi m n).get₂ v) k := by
  have hk' : m + k < m + n := by omega
  simp only [vget, hk, hk', dite_true, vecBi_get₂']
  rfl

/-- A summand read from two vectors that agree on its coordinates. -/
theorem unflat_congr (S : SumPres) {N N' : ℕ} (v : Fin N → ZMod P) (w : Fin N' → ZMod P)
    (off off' : ℕ) (h : ∀ k < S.size, vget v (off + k) = vget w (off' + k)) :
    S.unflat v off = S.unflat w off' := by
  have hsz : S.size = 2 * (S.a * S.b * S.field.deg) := rfl
  simp only [SumPres.unflat, Nat.add_assoc]
  refine Prod.ext ?_ ?_ <;> funext x y <;> dsimp only <;> refine Finset.sum_congr rfl fun t _ => ?_
  · rw [h _ (by have := idx_lt x.2 y.2 t.2; omega)]
  · rw [h _ (by
      have := idx_lt (a := 2 * S.a) (show S.a + (x : ℕ) < 2 * S.a by omega) y.2 t.2
      have e : 2 * S.a * S.b * S.field.deg = 2 * (S.a * S.b * S.field.deg) := by ring
      omega)]

end Unflat

/-! ### The direct sum of presented models -/

section ModelSum

variable (M₁ M₂ : ModelPres)

theorem sumModel_s : (sumModel M₁ M₂).s = M₁.s + M₂.s := List.length_append

theorem sumModel_dim : (sumModel M₁ M₂).dim = M₁.dim + M₂.dim := by
  simp [ModelPres.dim, sumModel]

/-- The index of the summand `i` of `M₁` in the sum. -/
def J₁ (i : Fin M₁.s) : Fin (sumModel M₁ M₂).s := ⟨i, by rw [sumModel_s]; omega⟩

/-- The index of the summand `i` of `M₂` in the sum. -/
def J₂ (i : Fin M₂.s) : Fin (sumModel M₁ M₂).s := ⟨M₁.s + i, by rw [sumModel_s]; omega⟩

theorem sS₁ (j : Fin (sumModel M₁ M₂).s) (h : (j : ℕ) < M₁.s) :
    (sumModel M₁ M₂).S j = M₁.S ⟨j, h⟩ :=
  List.getElem_append_left h

theorem lt_of_not_lt₁ (j : Fin (sumModel M₁ M₂).s) (h : ¬(j : ℕ) < M₁.s) :
    (j : ℕ) - M₁.s < M₂.s := by
  have := j.2
  have e := sumModel_s M₁ M₂
  omega

theorem sS₂ (j : Fin (sumModel M₁ M₂).s) (h : ¬(j : ℕ) < M₁.s) :
    (sumModel M₁ M₂).S j = M₂.S ⟨j - M₁.s, lt_of_not_lt₁ M₁ M₂ j h⟩ :=
  List.getElem_append_right (by simpa using h)

theorem sS₁' (i : Fin M₁.s) : (sumModel M₁ M₂).S (J₁ M₁ M₂ i) = M₁.S i := sS₁ M₁ M₂ _ i.2

theorem not_lt_J₂ (i : Fin M₂.s) : ¬((J₂ M₁ M₂ i : Fin (sumModel M₁ M₂).s) : ℕ) < M₁.s := by
  simp [J₂]

theorem sS₂' (i : Fin M₂.s) : (sumModel M₁ M₂).S (J₂ M₁ M₂ i) = M₂.S i :=
  (sS₂ M₁ M₂ _ (not_lt_J₂ M₁ M₂ i)).trans (congrArg M₂.S (Fin.ext (by simp [J₂])))

theorem off_J₁ (i : Fin M₁.s) : (sumModel M₁ M₂).off (J₁ M₁ M₂ i) = M₁.off i := by
  simp only [ModelPres.off, sumModel, J₁]
  rw [List.take_append_of_le_length (by exact i.2.le)]

theorem off_J₂ (i : Fin M₂.s) : (sumModel M₁ M₂).off (J₂ M₁ M₂ i) = M₁.dim + M₂.off i := by
  simp only [ModelPres.off, sumModel, J₂, ModelPres.dim]
  rw [List.take_append, List.take_of_length_le (by simp), List.map_append, List.sum_append]
  simp

/-- The direct-sum structure of the ambient space of `sumModel M₁ M₂`. -/
noncomputable def modelBi : BiData M₁.Amb M₂.Amb (sumModel M₁ M₂).Amb where
  get₁ :=
    { toFun := fun y i => ampCast (sS₁' M₁ M₂ i) (y (J₁ M₁ M₂ i))
      map_zero' := by funext i; simp
      map_add' := fun y y' => by funext i; simp }
  get₂ :=
    { toFun := fun y i => ampCast (sS₂' M₁ M₂ i) (y (J₂ M₁ M₂ i))
      map_zero' := by funext i; simp
      map_add' := fun y y' => by funext i; simp }
  put₁ :=
    { toFun := fun x j => if h : (j : ℕ) < M₁.s then ampCast (sS₁ M₁ M₂ j h).symm (x ⟨j, h⟩)
        else 0
      map_zero' := by funext j; simp
      map_add' := fun x x' => by funext j; simp only [Pi.add_apply]; split_ifs <;> simp }
  put₂ :=
    { toFun := fun x j => if h : (j : ℕ) < M₁.s then 0
        else ampCast (sS₂ M₁ M₂ j h).symm (x ⟨j - M₁.s, lt_of_not_lt₁ M₁ M₂ j h⟩)
      map_zero' := by funext j; simp
      map_add' := fun x x' => by funext j; simp only [Pi.add_apply]; split_ifs <;> simp }
  get₁_put₁ x := by
    funext i
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dite_eq_left (show ((J₁ M₁ M₂ i : Fin _) : ℕ) < M₁.s from i.2), ampCast_trans]
    rfl
  get₁_put₂ x := by
    funext i
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dite_eq_left (show ((J₁ M₁ M₂ i : Fin _) : ℕ) < M₁.s from i.2), map_zero]
    rfl
  get₂_put₁ x := by
    funext i
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dite_eq_right (not_lt_J₂ M₁ M₂ i), map_zero]
    rfl
  get₂_put₂ x := by
    funext i
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [dite_eq_right (not_lt_J₂ M₁ M₂ i), ampCast_trans]
    exact ampCast_fam M₂.S x (Fin.ext (by simp [J₂])) _
  put_get y := by
    funext j
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply]
    by_cases h : (j : ℕ) < M₁.s
    · rw [dite_eq_left h, dite_eq_left h, add_zero, ampCast_trans]
      exact ampCast_fam (sumModel M₁ M₂).S y (Fin.ext rfl) _
    · rw [dite_eq_right h, dite_eq_right h, zero_add, ampCast_trans]
      exact ampCast_fam (sumModel M₁ M₂).S y (Fin.ext (by simp [J₂]; omega)) _

theorem modelBi_get₁ (y : (sumModel M₁ M₂).Amb) (i : Fin M₁.s) :
    (modelBi M₁ M₂).get₁ y i = ampCast (sS₁' M₁ M₂ i) (y (J₁ M₁ M₂ i)) := rfl

theorem modelBi_get₂ (y : (sumModel M₁ M₂).Amb) (i : Fin M₂.s) :
    (modelBi M₁ M₂).get₂ y i = ampCast (sS₂' M₁ M₂ i) (y (J₂ M₁ M₂ i)) := rfl

/-- The blocks of the flattened coordinates of the sum are read by `M₁.unflat` and `M₂.unflat`. -/
theorem get_unflat {P : ℕ} (v : Fin (M₁.dim + M₂.dim) → ZMod P) :
    (modelBi M₁ M₂).get₁ ((sumModel M₁ M₂).unflat v) = M₁.unflat ((vecBi M₁.dim M₂.dim).get₁ v) ∧
      (modelBi M₁ M₂).get₂ ((sumModel M₁ M₂).unflat v) =
        M₂.unflat ((vecBi M₁.dim M₂.dim).get₂ v) := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · rw [modelBi_get₁]
    change ampCast (sS₁' M₁ M₂ i) (((sumModel M₁ M₂).S (J₁ M₁ M₂ i)).unflat v
      ((sumModel M₁ M₂).off (J₁ M₁ M₂ i))) = (M₁.S i).unflat _ (M₁.off i)
    rw [ampCast_unflat, off_J₁]
    refine unflat_congr _ _ _ _ _ fun k hk => vget_get₁ _ _ v ?_
    have := off_add_size_le M₁ i
    omega
  · rw [modelBi_get₂]
    change ampCast (sS₂' M₁ M₂ i) (((sumModel M₁ M₂).S (J₂ M₁ M₂ i)).unflat v
      ((sumModel M₁ M₂).off (J₂ M₁ M₂ i))) = (M₂.S i).unflat _ (M₂.off i)
    rw [ampCast_unflat, off_J₂]
    refine unflat_congr _ _ _ _ _ fun k hk => ?_
    rw [Nat.add_assoc]
    refine vget_get₂ _ _ v ?_
    have := off_add_size_le M₂ i
    omega

theorem unflat_put₁ {P : ℕ} (r : FVec) :
    (sumModel M₁ M₂).unflat (decVec (decFp P) (M₁.dim + M₂.dim) (inlL M₁.dim M₂.dim r)) =
      (modelBi M₁ M₂).put₁ (M₁.unflat (decVec (decFp P) M₁.dim r)) := by
  rw [decVec_inlL]
  obtain ⟨h1, h2⟩ := get_unflat M₁ M₂ ((vecBi M₁.dim M₂.dim).put₁ (decVec (decFp P) M₁.dim r))
  refine (modelBi M₁ M₂).ext_get ?_ ?_
  · rw [h1, (vecBi _ _).get₁_put₁, (modelBi M₁ M₂).get₁_put₁]
  · rw [h2, (vecBi _ _).get₂_put₁, (modelBi M₁ M₂).get₂_put₁]
    exact unflat_zero M₂

theorem unflat_put₂ {P : ℕ} (r : FVec) :
    (sumModel M₁ M₂).unflat (decVec (decFp P) (M₁.dim + M₂.dim) (inrL M₁.dim M₂.dim r)) =
      (modelBi M₁ M₂).put₂ (M₂.unflat (decVec (decFp P) M₂.dim r)) := by
  rw [decVec_inrL]
  obtain ⟨h1, h2⟩ := get_unflat M₁ M₂ ((vecBi M₁.dim M₂.dim).put₂ (decVec (decFp P) M₂.dim r))
  refine (modelBi M₁ M₂).ext_get ?_ ?_
  · rw [h1, (vecBi _ _).get₁_put₂, (modelBi M₁ M₂).get₁_put₂]
    exact unflat_zero M₁
  · rw [h2, (vecBi _ _).get₂_put₂, (modelBi M₁ M₂).get₂_put₂]

/-- The direct sum of two products of subgroups of the summands. -/
theorem modelBi_sub_pi (N₁ : ∀ i, AddSubgroup (M₁.S i).Amb) (N₂ : ∀ i, AddSubgroup (M₂.S i).Amb)
    (N' : ∀ j, AddSubgroup ((sumModel M₁ M₂).S j).Amb)
    (h₁ : ∀ i z, ampCast (sS₁' M₁ M₂ i) z ∈ N₁ i ↔ z ∈ N' (J₁ M₁ M₂ i))
    (h₂ : ∀ i z, ampCast (sS₂' M₁ M₂ i) z ∈ N₂ i ↔ z ∈ N' (J₂ M₁ M₂ i)) :
    (modelBi M₁ M₂).sub (AddSubgroup.pi Set.univ N₁) (AddSubgroup.pi Set.univ N₂) =
      AddSubgroup.pi Set.univ N' := by
  ext y
  simp only [BiData.mem_sub, AddSubgroup.mem_pi, Set.mem_univ, true_implies, modelBi_get₁,
    modelBi_get₂, h₁, h₂]
  constructor
  · rintro ⟨hl, hr⟩ j
    by_cases h : (j : ℕ) < M₁.s
    · have e : J₁ M₁ M₂ ⟨j, h⟩ = j := Fin.ext rfl
      rw [← e]
      exact hl _
    · have e : J₂ M₁ M₂ ⟨j - M₁.s, lt_of_not_lt₁ M₁ M₂ j h⟩ = j :=
        Fin.ext (by simp [J₂]; omega)
      rw [← e]
      exact hr _
  · intro h
    exact ⟨fun i => h _, fun i => h _⟩

theorem modelBi_relSub (P : ℕ) :
    (modelBi M₁ M₂).sub (M₁.relSub P) (M₂.relSub P) = (sumModel M₁ M₂).relSub P := by
  have hgen : ∀ A, (∃ r ∈ (sumModel M₁ M₂).rel,
      (sumModel M₁ M₂).unflat (decVec (decFp P) (sumModel M₁ M₂).dim r) = A) ↔
      (∃ r₀ ∈ M₁.rel, (modelBi M₁ M₂).put₁ (M₁.unflat (decVec (decFp P) M₁.dim r₀)) = A) ∨
        ∃ r₀ ∈ M₂.rel, (modelBi M₁ M₂).put₂ (M₂.unflat (decVec (decFp P) M₂.dim r₀)) = A := by
    intro A
    rw [sumModel_dim]
    constructor
    · rintro ⟨r, hr, rfl⟩
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
        exact Or.inl ⟨r₀, hr₀, (unflat_put₁ M₁ M₂ r₀).symm⟩
      · obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.1 hr
        exact Or.inr ⟨r₀, hr₀, (unflat_put₂ M₁ M₂ r₀).symm⟩
    · rintro (⟨r₀, hr₀, rfl⟩ | ⟨r₀, hr₀, rfl⟩)
      · exact ⟨inlL M₁.dim M₂.dim r₀, List.mem_append_left _ (List.mem_map.2 ⟨r₀, hr₀, rfl⟩),
          unflat_put₁ M₁ M₂ r₀⟩
      · exact ⟨inrL M₁.dim M₂.dim r₀, List.mem_append_right _ (List.mem_map.2 ⟨r₀, hr₀, rfl⟩),
          unflat_put₂ M₁ M₂ r₀⟩
  set S₁ : Set (sumModel M₁ M₂).Amb := {A | ∃ r₀ ∈ M₁.rel,
    (modelBi M₁ M₂).put₁ (M₁.unflat (decVec (decFp P) M₁.dim r₀)) = A} with hS₁
  set S₂ : Set (sumModel M₁ M₂).Amb := {A | ∃ r₀ ∈ M₂.rel,
    (modelBi M₁ M₂).put₂ (M₂.unflat (decVec (decFp P) M₂.dim r₀)) = A} with hS₂
  have hR : (sumModel M₁ M₂).relSub P = AddSubgroup.closure (S₁ ∪ S₂) := by
    rw [ModelPres.relSub]
    congr 1
    ext A
    exact hgen A
  rw [hR]
  refine le_antisymm (fun y hy => ?_) ((AddSubgroup.closure_le _).2 ?_)
  · rw [← (modelBi M₁ M₂).put_get y]
    refine add_mem ?_ ?_
    · have hmap : (M₁.relSub P).map (modelBi M₁ M₂).put₁ ≤ AddSubgroup.closure (S₁ ∪ S₂) := by
        rw [ModelPres.relSub, AddMonoidHom.map_closure]
        refine AddSubgroup.closure_mono ?_
        rintro _ ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩
        exact Or.inl ⟨r₀, hr₀, rfl⟩
      exact hmap ⟨_, (BiData.mem_sub.1 hy).1, rfl⟩
    · have hmap : (M₂.relSub P).map (modelBi M₁ M₂).put₂ ≤ AddSubgroup.closure (S₁ ∪ S₂) := by
        rw [ModelPres.relSub, AddMonoidHom.map_closure]
        refine AddSubgroup.closure_mono ?_
        rintro _ ⟨_, ⟨r₀, hr₀, rfl⟩, rfl⟩
        exact Or.inr ⟨r₀, hr₀, rfl⟩
      exact hmap ⟨_, (BiData.mem_sub.1 hy).2, rfl⟩
  · rintro _ (⟨r₀, hr₀, rfl⟩ | ⟨r₀, hr₀, rfl⟩)
    · exact BiData.put₁_mem_sub (AddSubgroup.subset_closure ⟨r₀, hr₀, rfl⟩)
    · exact BiData.put₂_mem_sub (AddSubgroup.subset_closure ⟨r₀, hr₀, rfl⟩)

end ModelSum

/-! ### Representations on the summands of the sum -/

section Rep

variable {G : Type*} [Group G] (M₁ M₂ : ModelPres)
  (ρ₁ : ∀ j, G →* GL (Fin (M₁.S j).a) (M₁.S j).L) (ρ₂ : ∀ j, G →* GL (Fin (M₁.S j).b) (M₁.S j).L)
  (ρ₁' : ∀ j, G →* GL (Fin (M₂.S j).a) (M₂.S j).L) (ρ₂' : ∀ j, G →* GL (Fin (M₂.S j).b) (M₂.S j).L)

/-- The first basic modules of the summands of the sum. -/
noncomputable def sρ₁ (j : Fin (sumModel M₁ M₂).s) :
    G →* GL (Fin ((sumModel M₁ M₂).S j).a) ((sumModel M₁ M₂).S j).L :=
  if h : (j : ℕ) < M₁.s then repCast₁ (sS₁ M₁ M₂ j h).symm (ρ₁ ⟨j, h⟩)
  else repCast₁ (sS₂ M₁ M₂ j h).symm (ρ₁' ⟨j - M₁.s, lt_of_not_lt₁ M₁ M₂ j h⟩)

/-- The second basic modules of the summands of the sum. -/
noncomputable def sρ₂ (j : Fin (sumModel M₁ M₂).s) :
    G →* GL (Fin ((sumModel M₁ M₂).S j).b) ((sumModel M₁ M₂).S j).L :=
  if h : (j : ℕ) < M₁.s then repCast₂ (sS₁ M₁ M₂ j h).symm (ρ₂ ⟨j, h⟩)
  else repCast₂ (sS₂ M₁ M₂ j h).symm (ρ₂' ⟨j - M₁.s, lt_of_not_lt₁ M₁ M₂ j h⟩)

theorem repCast₁_fam {ι : Type*} (F : ι → SumPres) (r : ∀ i, G →* GL (Fin (F i).a) (F i).L)
    {i j : ι} (hij : i = j) {S : SumPres} (h : S = F i) (h' : S = F j) :
    repCast₁ h.symm (r i) = repCast₁ h'.symm (r j) := by
  subst hij; rfl

theorem repCast₂_fam {ι : Type*} (F : ι → SumPres) (r : ∀ i, G →* GL (Fin (F i).b) (F i).L)
    {i j : ι} (hij : i = j) {S : SumPres} (h : S = F i) (h' : S = F j) :
    repCast₂ h.symm (r i) = repCast₂ h'.symm (r j) := by
  subst hij; rfl

theorem sρ₁_J₁ (i : Fin M₁.s) :
    sρ₁ M₁ M₂ ρ₁ ρ₁' (J₁ M₁ M₂ i) = repCast₁ (sS₁' M₁ M₂ i).symm (ρ₁ i) := by
  unfold sρ₁
  rw [dite_eq_left (show ((J₁ M₁ M₂ i : Fin _) : ℕ) < M₁.s from i.2)]
  rfl

theorem sρ₂_J₁ (i : Fin M₁.s) :
    sρ₂ M₁ M₂ ρ₂ ρ₂' (J₁ M₁ M₂ i) = repCast₂ (sS₁' M₁ M₂ i).symm (ρ₂ i) := by
  unfold sρ₂
  rw [dite_eq_left (show ((J₁ M₁ M₂ i : Fin _) : ℕ) < M₁.s from i.2)]
  rfl

theorem J₂_sub (i : Fin M₂.s) :
    (⟨(J₂ M₁ M₂ i : ℕ) - M₁.s, lt_of_not_lt₁ M₁ M₂ _ (not_lt_J₂ M₁ M₂ i)⟩ : Fin M₂.s) = i :=
  Fin.ext (by simp [J₂])

theorem sρ₁_J₂ (i : Fin M₂.s) :
    sρ₁ M₁ M₂ ρ₁ ρ₁' (J₂ M₁ M₂ i) = repCast₁ (sS₂' M₁ M₂ i).symm (ρ₁' i) := by
  unfold sρ₁
  rw [dite_eq_right (not_lt_J₂ M₁ M₂ i)]
  exact repCast₁_fam M₂.S ρ₁' (J₂_sub M₁ M₂ i) (sS₂ M₁ M₂ _ (not_lt_J₂ M₁ M₂ i)) (sS₂' M₁ M₂ i)

theorem sρ₂_J₂ (i : Fin M₂.s) :
    sρ₂ M₁ M₂ ρ₂ ρ₂' (J₂ M₁ M₂ i) = repCast₂ (sS₂' M₁ M₂ i).symm (ρ₂' i) := by
  unfold sρ₂
  rw [dite_eq_right (not_lt_J₂ M₁ M₂ i)]
  exact repCast₂_fam M₂.S ρ₂' (J₂_sub M₁ M₂ i) (sS₂ M₁ M₂ _ (not_lt_J₂ M₁ M₂ i)) (sS₂' M₁ M₂ i)

theorem modelRep_apply (M : ModelPres) (r₁ : ∀ j, G →* GL (Fin (M.S j).a) (M.S j).L)
    (r₂ : ∀ j, G →* GL (Fin (M.S j).b) (M.S j).L) (g : G) (y : M.Amb) (j : Fin M.s) :
    M.rep r₁ r₂ g y j = sAct (M.S j) (r₁ j) (r₂ j) g (y j) := rfl

theorem modelBi_isRep :
    (modelBi M₁ M₂).IsRep (M₁.rep ρ₁ ρ₂) (M₂.rep ρ₁' ρ₂')
      ((sumModel M₁ M₂).rep (sρ₁ M₁ M₂ ρ₁ ρ₁') (sρ₂ M₁ M₂ ρ₂ ρ₂')) := by
  intro g y
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · rw [modelBi_get₁, modelRep_apply, modelRep_apply, modelBi_get₁, sρ₁_J₁, sρ₂_J₁]
    exact ampCast_sAct (sS₁' M₁ M₂ i) (ρ₁ i) (ρ₂ i) g _
  · rw [modelBi_get₂, modelRep_apply, modelRep_apply, modelBi_get₂, sρ₁_J₂, sρ₂_J₂]
    exact ampCast_sAct (sS₂' M₁ M₂ i) (ρ₁' i) (ρ₂' i) g _

end Rep

end GroupIso.W11Cogen
