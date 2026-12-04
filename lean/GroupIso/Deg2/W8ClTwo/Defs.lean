import GroupIso.Deg2.W7ClTwo.QInv
import GroupIso.Deg2.W4Cl.AmbDefs

/-!
# The local denominator of a characteristic-two target model

Definitions for the branch structure of Steps C3–C4 of the classical solver in characteristic `2`
(Subsubsection `family:projected-equation-construction`). The denominator
`⊕_j den_j + C` of a target model (Definition `family:binary-target-models`)
is split into the part fixed by a scalar-shift branch and the part solved inside the branch:

* `sqLoc k J`: inside `T ⊕ T`, the part of the denominator of the square model `k` that remains
  after the scalar shift is fixed (`family:projected-equation-construction`): `A ⊕ 0` for `T/A` (the
  quadratic-form coordinate, `family:projected-equation-construction`), `ker ℓ ⊕ 0` for `I_0` (both parities: the class
  in `T/A` is matched by the form procedure and `ℓ` by the additive residual equations of the Lean solver), and `0` for `T` and `T/Kω` (the scalar shift of `Kω` is fixed, `family:projected-equation-construction`);
* `locDenS S`, `locDen M`: the corresponding subgroup of a summand and of the model;
  `locDen_le_den`: it lies in the denominator `⊕_j den_j + C`;
* `sqLocA k`, `locDenAS S`, `locDenA M`: the same modulo the `ℓ`-lines of the `I_0` coordinates
  (`A ⊕ 0` for both `T/A` and `I_0`); the coordinates of `⊕_j den_j + C` modulo `locDenA` are the
  scalar-shift coordinates (`family:projected-equation-construction`);
* `brDen M P = (⊕_j den_j + C) ∩ locDenA`: the branch denominator, in which the `ℓ`-values of
  the `I_0` coordinates vary as the relations `C` allow;
* `unflat_add'`: the flattened coordinates are additive;
* `branches_union'`: the union of the cosets of the branches describes the union of the branch
  conditions (the analogue of `W5Cl.branches_union` for any ambient subgroup).
-/

namespace GroupIso.W8ClTwo

open Matrix GroupIso.Classical GroupIso.Deg2 GroupIso.Deg2.W3Cl

noncomputable section

/-! ### The local part of a square denominator -/

section Square

variable {K : Type*} [Field K] {n : ℕ}

/-- **The part of a square denominator solved inside a branch** (`family:projected-equation-construction`): `A ⊕ 0`
for `T/A`, `ker ℓ ⊕ 0` for `I_0` (both parities), `0` for `T` and `T/Kω`. -/
def sqLoc (k : SqKind) (J : Matrix (Fin n) (Fin n) K) :
    Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
  match k with
  | .TmodA => Submodule.prod altSub ⊥
  | .I0 => Submodule.prod (ellKer J) ⊥
  | _ => ⊥

theorem sqLoc_le_sqDen (k : SqKind) (m : ℕ) (J : Matrix (Fin n) (Fin n) K) :
    sqLoc k J ≤ sqDen k m J := by
  cases k with
  | T => exact bot_le
  | TmodA => exact le_rfl
  | TmodOmega => exact bot_le
  | I0 =>
    simp only [sqLoc, sqDen]
    split_ifs with hm
    · rintro ⟨a, b⟩ hab
      obtain ⟨ha, hb⟩ := Submodule.mem_prod.1 hab
      rw [Submodule.mem_bot] at hb
      obtain ⟨ha1, ha2⟩ := Submodule.mem_inf.1 ha
      refine ⟨a, ha1, ?_⟩
      have h0 : ellMat J a = 0 := LinearMap.mem_ker.1 ha2
      change (a, ellMat J a • omegaMat J) = (a, b)
      rw [h0, zero_smul]
      exact Prod.ext rfl hb.symm
    · exact le_rfl

/-- **The part of a square denominator left to a branch, modulo the `ℓ`-lines** (`family:projected-equation-construction`): `A ⊕ 0` for `T/A` and `I_0` (the class in `T/A` is a quadratic-form
coordinate; the `ℓ`-value of an `I_0` coordinate is imposed by the additive residual equations),
`0` for `T` and `T/Kω`. -/
def sqLocA (k : SqKind) :
    Submodule K (Matrix (Fin n) (Fin n) K × Matrix (Fin n) (Fin n) K) :=
  match k with
  | .TmodA => Submodule.prod altSub ⊥
  | .I0 => Submodule.prod altSub ⊥
  | _ => ⊥

theorem sqLoc_le_sqLocA (k : SqKind) (J : Matrix (Fin n) (Fin n) K) :
    sqLoc k J ≤ sqLocA (K := K) (n := n) k := by
  cases k with
  | T => exact le_rfl
  | TmodA => exact le_rfl
  | TmodOmega => exact le_rfl
  | I0 => exact Submodule.prod_mono inf_le_left le_rfl

end Square

/-! ### Summands and models -/

section Model

variable (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]

/-- **The local denominator of a summand**: `sqLoc` of its square model (kinds `2`–`5`), and `0`
for the full and Hermitian matrix summands (kinds `0`, `1`). -/
def locDenS : AddSubgroup S.Amb :=
  match S.kind with
  | k + 2 => if h : S.a = S.b then
      ((sqLoc (K := S.L) (n := S.a) (SumPres.sqKindOf k) S.formMat).toAddSubgroup).comap
        (S.sqView h)
    else ⊥
  | _ => ⊥

theorem locDenS_le_den : locDenS S ≤ S.den := by
  unfold locDenS SumPres.den
  rcases hk : S.kind with _ | _ | k
  · exact le_rfl
  · exact le_rfl
  · simp only
    split_ifs with h
    · intro v hv
      exact sqLoc_le_sqDen (SumPres.sqKindOf k) (S.a / 2) S.formMat hv
    · exact le_rfl

/-- **The local denominator of a summand modulo the `ℓ`-lines**: `sqLocA` of its square model
(kinds `2`–`5`), and `0` for the full and Hermitian matrix summands. -/
def locDenAS : AddSubgroup S.Amb :=
  match S.kind with
  | k + 2 => if h : S.a = S.b then
      ((sqLocA (K := S.L) (n := S.a) (SumPres.sqKindOf k)).toAddSubgroup).comap (S.sqView h)
    else ⊥
  | _ => ⊥

theorem locDenS_le_locDenAS : locDenS S ≤ locDenAS S := by
  unfold locDenS locDenAS
  rcases S.kind with _ | _ | k
  · exact le_rfl
  · exact le_rfl
  · simp only
    split_ifs with h
    · intro v hv
      exact sqLoc_le_sqLocA (SumPres.sqKindOf k) S.formMat hv
    · exact le_rfl

variable (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
  [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

/-- **The local denominator of a model**: `⊕_j locDenS_j`, the part of `⊕_j den_j + C` that
remains once the scalar shift of a branch is fixed (`family:projected-equation-construction`). -/
def locDen : AddSubgroup M.Amb := AddSubgroup.pi Set.univ fun j => locDenS (M.S j)

theorem locDen_le_den (P : ℕ) : locDen M ≤ M.den P := by
  refine le_trans ?_ le_sup_left
  intro v hv j _
  exact locDenS_le_den _ (hv j (Set.mem_univ _))

/-- **The local denominator modulo the `ℓ`-lines**: `⊕_j locDenAS_j`. The coordinates of
`⊕_j den_j + C` modulo this subgroup are the scalar-shift coordinates listed by `two_shifts`:
the pairing lines of the `T/Kω` coordinates, the scalar `b` of the second copy of an `I_0`
coordinate for even `m`, and the classes of the correlated relations `C`, all modulo the
`ℓ`-lines of the `I_0` coordinates (`family:projected-equation-construction`). -/
def locDenA : AddSubgroup M.Amb := AddSubgroup.pi Set.univ fun j => locDenAS (M.S j)

theorem locDen_le_locDenA : locDen M ≤ locDenA M :=
  fun _ hv j _ => locDenS_le_locDenAS _ (hv j (Set.mem_univ _))

/-- **The branch denominator** `(⊕_j den_j + C) ∩ locDenA`: inside a scalar-shift branch, the
scalar-shift coordinates (including the scalars `b` of the second copies of the even `I_0`
coordinates, on which `locDenA` vanishes) are fixed, and only the `ℓ`-values of the `I_0`
coordinates vary, as far as the correlated relations `C` allow; these are imposed jointly with the
trace conditions by `struct:additive-kernel`. -/
def brDen (P : ℕ) : AddSubgroup M.Amb := M.den P ⊓ locDenA M

theorem brDen_le_den (P : ℕ) : brDen M P ≤ M.den P := inf_le_left

theorem locDen_le_brDen (P : ℕ) : locDen M ≤ brDen M P :=
  le_inf (locDen_le_den M P) (locDen_le_locDenA M)

end Model

/-! ### Flattened coordinates -/

theorem vget_add' {P N : ℕ} (u v : Fin N → ZMod P) (k : ℕ) :
    vget (u + v) k = vget u k + vget v k := by
  unfold vget
  split_ifs <;> simp

/-- The flattened coordinates of a model are additive when all summand fields have
characteristic `P`. -/
theorem unflat_add' (M : ModelPres) {P N : ℕ} [NeZero P] (hP : ∀ j, (M.S j).field.p = P)
    (u v : Fin N → ZMod P) : M.unflat (u + v) = M.unflat u + M.unflat v := by
  funext j
  refine Prod.ext ?_ ?_ <;>
  · ext x y
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, Matrix.add_apply]
    simp only [ModelPres.unflat, SumPres.unflat]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [vget_add', W5Cl.cast_val_add (hP j), map_add, add_mul]

/-! ### The union of the branches -/

/-- **The union of the branches**: if each listed `c` has an answer `fx c` (cosets in `𝒢`)
describing the elements of `D` satisfying `Q c`, the concatenated answers describe the elements of
`D` satisfying `Q c` for some listed `c`. -/
theorem branches_union' {R : ReprRedInst} (𝒢 : Subgroup R.Amb) (fx : FVec → AmbOut)
    (Q : FVec → R.grp → Prop) (L : List FVec)
    (hfx : ∀ c ∈ L, ∃ cs : List (R.Amb × List R.Amb),
      List.Forall₂ (fun o c => TupRep R o.1 c.1 ∧ List.Forall₂ (TupRep R) o.2 c.2) (fx c) cs ∧
      (∀ c ∈ cs, c.1 ∈ 𝒢 ∧ ∀ g ∈ c.2, g ∈ 𝒢) ∧
      ∀ g : R.grp, Q c g ↔ ∃ c ∈ cs, c.1⁻¹ * (g : R.Amb) ∈ Subgroup.closure {h | h ∈ c.2}) :
    ∃ cs : List (R.Amb × List R.Amb),
      List.Forall₂ (fun o c => TupRep R o.1 c.1 ∧ List.Forall₂ (TupRep R) o.2 c.2)
        (L.flatMap fx) cs ∧
      (∀ c ∈ cs, c.1 ∈ 𝒢 ∧ ∀ g ∈ c.2, g ∈ 𝒢) ∧
      ∀ g : R.grp, (∃ c ∈ L, Q c g) ↔
        ∃ c ∈ cs, c.1⁻¹ * (g : R.Amb) ∈ Subgroup.closure {h | h ∈ c.2} := by
  induction L with
  | nil => exact ⟨[], List.Forall₂.nil, by simp, by simp⟩
  | cons c L ih =>
    obtain ⟨cs₁, h₁, m₁, e₁⟩ := hfx c List.mem_cons_self
    obtain ⟨cs₂, h₂, m₂, e₂⟩ := ih fun c hc => hfx c (List.mem_cons_of_mem _ hc)
    refine ⟨cs₁ ++ cs₂, ?_, ?_, fun g => ?_⟩
    · rw [List.flatMap_cons]
      exact List.rel_append h₁ h₂
    · intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact m₁ c hc
      · exact m₂ c hc
    · rw [List.exists_mem_cons_iff, e₁ g, e₂ g]
      simp only [List.mem_append, or_and_right, exists_or]

end

end GroupIso.W8ClTwo
