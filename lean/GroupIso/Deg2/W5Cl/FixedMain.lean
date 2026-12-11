import GroupIso.Deg2.W5Cl.FixedHom

/-!
# The fixed-shift branch of the classical solver: the target model and the instance

* `unflat_fst`: the first copy of a summand of the flattened model is `Coord` of a slice;
* `rep_iff`: for `g ∈ D`, `g·x = z` in the target model exactly when `Rhat g x_S = z_S` for every
  summand `S` (the second copies being zero);
* `solSet_iff`, `autSet_iff`: the solutions and the automorphisms of the matrix tuple congruence
  instance `mtcInst`, in terms of the listed forms and data.
-/

namespace GroupIso.W5Cl

open Matrix GroupIso.Classical Deg2.Alg2.FpA

noncomputable section

variable {R : ReprRedInst} [hR : Fact R.p.Prime]

local notation "M[" n ", " m "] " A => decMat (decFp R.p) n m A
local notation "V[" n "] " v => decVec (decFp R.p) n v

/-! ### The flattened target model -/

theorem offM_eq (M : ModelPres) (j : ℕ) : offM M.summands j = M.off j := by
  rw [offM, sumN_eq, ModelPres.off]
  rfl

theorem off_add_size_le (M : ModelPres) (j : Fin M.s) : M.off j + (M.S j).size ≤ M.dim := by
  have h1 : M.off (j + 1) = M.off j + (M.S j).size := by
    simp only [ModelPres.off]
    rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem j.2]
    simp
  have h2 : M.off (j + 1) ≤ M.dim := by
    simp only [ModelPres.off, ModelPres.dim]
    exact List.Sublist.sum_le_sum ((List.take_sublist _ _).map _) fun _ _ => Nat.zero_le _
  omega

theorem sliceL_getD (v : FVec) (off m k : ℕ) (hk : k < m) :
    (sliceL v off m).getD k [] = v.getD (off + k) [] := by
  rw [sliceL, getD_map_range _ _ hk]

omit hR in
/-- **The first copy of a summand of the flattened model.** -/
theorem unflat_fst (M : ModelPres) (v : FVec) (j : Fin M.s) :
    (M.unflat (V[M.dim] v) j).1 =
      Coord R.p (M.S j) (V[(M.S j).a * (M.S j).b * (M.S j).field.deg]
        (sliceL v (M.off j) ((M.S j).a * (M.S j).b * (M.S j).field.deg))) := by
  have hle := off_add_size_le M j
  ext x y
  simp only [ModelPres.unflat, SumPres.unflat, Coord, of_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hidx : ((x : ℕ) * (M.S j).b + y) * (M.S j).field.deg + t <
      (M.S j).a * (M.S j).b * (M.S j).field.deg := by
    have hx := x.2; have hy := y.2; have ht := t.2
    calc ((x : ℕ) * (M.S j).b + y) * (M.S j).field.deg + t
        < ((x : ℕ) * (M.S j).b + y) * (M.S j).field.deg + (M.S j).field.deg := by omega
      _ = ((x : ℕ) * (M.S j).b + y + 1) * (M.S j).field.deg := by ring
      _ ≤ ((x : ℕ) * (M.S j).b + (M.S j).b) * (M.S j).field.deg :=
          Nat.mul_le_mul_right _ (by omega)
      _ = ((x : ℕ) + 1) * (M.S j).b * (M.S j).field.deg := by ring
      _ ≤ (M.S j).a * (M.S j).b * (M.S j).field.deg :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hsz : (M.S j).size = 2 * ((M.S j).a * (M.S j).b * (M.S j).field.deg) := rfl
  congr 4
  simp only [vget, decVec]
  rw [dite_eq_left (by omega)]
  congr 1
  rw [sliceL_getD _ _ _ _ (by simpa using (finProdFinEquiv (finProdFinEquiv (x, y), t)).2)]
  congr 1
  simp only [finProdFinEquiv_apply_val]
  ring

/-- **The model action, summand by summand**: for `g ∈ D`, `g·x = z` exactly when
`Rhat g x_S = z_S` for every summand `S` (the second copies being zero). -/
theorem rep_iff {o : ReprRedOut} {ρ₁ : ∀ j, R.grp →* GL (Fin (o.model.S j).a) (o.model.S j).L}
    {ρ₂ : ∀ j, R.grp →* GL (Fin (o.model.S j).b) (o.model.S j).L}
    (hacts : ModelActs R o ρ₁ ρ₂)
    (hfield : ∀ j, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = R.p) {x z : FVec}
    (hx2 : ∀ j, (o.model.unflat (V[o.model.dim] x) j).2 = 0)
    (hz2 : ∀ j, (o.model.unflat (V[o.model.dim] z) j).2 = 0) (g : R.grp) :
    o.model.rep ρ₁ ρ₂ g (o.model.unflat (V[o.model.dim] x)) = o.model.unflat (V[o.model.dim] z) ↔
      ∀ j : Fin o.model.s, Rhat R (o.model.S j) g *ᵥ
          (V[(o.model.S j).a * (o.model.S j).b * (o.model.S j).field.deg]
            (sliceL x (o.model.off j) ((o.model.S j).a * (o.model.S j).b * (o.model.S j).field.deg))) =
        V[(o.model.S j).a * (o.model.S j).b * (o.model.S j).field.deg]
          (sliceL z (o.model.off j) ((o.model.S j).a * (o.model.S j).b * (o.model.S j).field.deg)) := by
  have hrep : ∀ (X : o.model.Amb) j, o.model.rep ρ₁ ρ₂ g X j =
      (((ρ₁ j g : GL _ _) : Matrix _ _ _) * (X j).1 * ((ρ₂ j g : GL _ _) : Matrix _ _ _)ᵀ,
        ((ρ₁ j g : GL _ _) : Matrix _ _ _) * (X j).2 * ((ρ₂ j g : GL _ _) : Matrix _ _ _)ᵀ) :=
    fun X j => rfl
  constructor
  · intro h j
    have h1 := congrArg Prod.fst (congrFun h j)
    rw [hrep, unflat_fst, unflat_fst] at h1
    apply Coord_injective (hfield j).1 (hfield j).2
    rw [Coord_Rhat (hfield j).1 (hfield j).2 (hacts j).1 (hacts j).2]
    exact h1
  · intro h
    funext j
    rw [hrep]
    refine Prod.ext ?_ ?_
    · show _ = (o.model.unflat (V[o.model.dim] z) j).1
      rw [unflat_fst, unflat_fst, ← h j,
        Coord_Rhat (hfield j).1 (hfield j).2 (hacts j).1 (hacts j).2]
    · show _ = (o.model.unflat (V[o.model.dim] z) j).2
      rw [hx2 j, hz2 j]
      simp

/-! ### The matrix tuple congruence instance -/

theorem append_iff {α : Type*} (P : α → α → Prop) (F l₁ l₂ : List α) (h : l₁.length = l₂.length)
    (d : α) :
    (∀ i < (F ++ l₁).length, P ((F ++ l₁).getD i d) ((F ++ l₂).getD i d)) ↔
      (∀ f ∈ F, P f f) ∧ ∀ i < l₁.length, P (l₁.getD i d) (l₂.getD i d) := by
  constructor
  · intro hP
    refine ⟨fun f hf => ?_, fun i hi => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
      have := hP i (by simp; omega)
      rwa [List.getD_append _ _ _ _ hi, List.getD_append _ _ _ _ hi,
        List.getD_eq_getElem _ _ hi] at this
    · have := hP (F.length + i) (by simp; omega)
      rwa [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
        Nat.add_sub_cancel_left] at this
  · rintro ⟨hF, hl⟩ i hi
    by_cases hiF : i < F.length
    · rw [List.getD_append _ _ _ _ hiF, List.getD_append _ _ _ _ hiF,
        List.getD_eq_getElem _ _ hiF]
      exact hF _ (List.getElem_mem _)
    · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      exact hl _ (by simp at hi; omega)

theorem pairs_iff {α : Type*} (P : α → α → Prop) (dat : List (α × α)) (d : α) :
    (∀ i < (dat.map Prod.fst).length, P ((dat.map Prod.fst).getD i d) ((dat.map Prod.snd).getD i d))
      ↔ ∀ q ∈ dat, P q.1 q.2 := by
  constructor
  · intro h q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have := h i (by simpa using hi)
    rwa [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_map, List.getElem_map] at this
  · intro h i hi
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_map, List.getElem_map]
    exact h _ (List.getElem_mem _)

section Instance

variable (J : QTMTInst) (o : ReprRedOut) (x z : FVec)

/-- The listed forms of the instance. -/
abbrev formsL : List FMat := invForms J.field.p (wN J.dims) (J.reps.map (gamL J.field.p J.dims))

/-- The listed data of the instance. -/
abbrev dataL : List (FMat × FMat) :=
  (List.range o.model.summands.length).flatMap (dataS J.field.p J.dims J.reps o.model.summands x z)

set_option hygiene false in
local notation "MWK" => Matrix (Fin (wN J.dims)) (Fin (wN J.dims)) K
set_option hygiene false in
local notation "DM" => decMat dec (wN J.dims) (wN J.dims)

theorem solSet_iff {K : Type*} [CommRing K] (dec : FElt → K)
    (L : GL (Fin (wN J.dims)) K) :
    L ∈ (mtcInst J o x z).toForm.SolSet dec ↔
      (∀ f ∈ formsL J, DM f = (L : MWK) * DM f * (L : MWK)ᵀ) ∧
      ∀ q ∈ dataL J o x z, DM q.1 =
        (L : MWK) * DM q.2 * (L : MWK)ᵀ := by
  constructor
  · rintro ⟨h, -⟩
    have := (append_iff (fun (a b : FMat) => DM a =
        (L : MWK) * DM b * (L : MWK)ᵀ)
        (formsL J) ((dataL J o x z).map Prod.fst) ((dataL J o x z).map Prod.snd) (by simp) []).1
      (fun i hi => h ⟨i, hi⟩)
    exact ⟨this.1, (pairs_iff (fun (a b : FMat) => DM a =
        (L : MWK) * DM b * (L : MWK)ᵀ)
        (dataL J o x z) []).1 this.2⟩
  · rintro ⟨hF, hD⟩
    refine ⟨fun i => ?_, fun j => j.elim0⟩
    exact (append_iff (fun (a b : FMat) => DM a =
        (L : MWK) * DM b * (L : MWK)ᵀ)
        (formsL J) ((dataL J o x z).map Prod.fst) ((dataL J o x z).map Prod.snd) (by simp) []).2
      ⟨hF, (pairs_iff (fun (a b : FMat) => DM a =
        (L : MWK) * DM b * (L : MWK)ᵀ)
        (dataL J o x z) []).2 hD⟩ i i.2

theorem autSet_iff {K : Type*} [CommRing K] (dec : FElt → K)
    (U : GL (Fin (wN J.dims)) K) :
    U ∈ (mtcInst J o x z).toForm.AutSet dec ↔
      (∀ f ∈ formsL J, (U : MWK) * DM f * (U : MWK)ᵀ = DM f) ∧
      ∀ q ∈ dataL J o x z, (U : MWK) * DM q.2 * (U : MWK)ᵀ =
        DM q.2 := by
  constructor
  · rintro ⟨h, -⟩
    have := (append_iff (fun (_ b : FMat) => (U : MWK) * DM b *
        (U : MWK)ᵀ = DM b)
        (formsL J) ((dataL J o x z).map Prod.fst) ((dataL J o x z).map Prod.snd) (by simp) []).1 (fun i hi => h ⟨i, hi⟩)
    exact ⟨this.1, (pairs_iff (fun (_ b : FMat) => (U : MWK) * DM b *
        (U : MWK)ᵀ = DM b)
        (dataL J o x z) []).1 this.2⟩
  · rintro ⟨hF, hD⟩
    refine ⟨fun i => ?_, fun j => j.elim0⟩
    exact (append_iff (fun (_ b : FMat) => (U : MWK) * DM b *
        (U : MWK)ᵀ = DM b)
        (formsL J) ((dataL J o x z).map Prod.fst) ((dataL J o x z).map Prod.snd) (by simp) []).2
      ⟨hF, (pairs_iff (fun (_ b : FMat) => (U : MWK) * DM b *
        (U : MWK)ᵀ = DM b)
        (dataL J o x z) []).2 hD⟩ i i.2

end Instance

end

end GroupIso.W5Cl
