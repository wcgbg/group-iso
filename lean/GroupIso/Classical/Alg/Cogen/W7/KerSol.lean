import GroupIso.Classical.Alg.Cogen.W7.KerHom

/-!
# The kernel presentation: the solutions of the listed systems

For an answer `o` and a kernel type `τ`, the system of `kerItemsT` (`condsTy`) describes exactly
the maps `U_τ → ker π` (`solTy_iff_homK`, `family:representation-reduction`: "solve intertwining equations for
a basis of `Hom_D(U, ker π)`"); the candidates of `kerItemsT` are the listed solutions of the
systems of all types (`mem_kerItemsT`). A map `U_τ → ker π` is a kernel summand `(τ, 1, X)`
(`entryOK_of_homK`), and every copy in a summand of a kernel presentation is a map
`U_τ → ker π` (`homK_copy`). Not a numbered environment; all proved.
-/

namespace GroupIso.W7Cogen

open GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg Matrix

variable (I : ReprRedInst) (o : ReprRedOut)

/-- The annihilator rows of the numerator of `I`. -/
abbrev NAo : FMat := annL I.p o.modI.dim o.modI.A
/-- The annihilator rows of the denominator of `E`. -/
abbrev NEo : FMat := annL I.p o.modE.dim o.modE.B
/-- The annihilator rows of the denominator of `I`. -/
abbrev NIo : FMat := annL I.p o.modI.dim o.modI.B
/-- `N_E π`. -/
abbrev NEpio : FMat := rmulW I.p (NEo I o).length o.modE.dim o.modI.dim (NEo I o) o.pi
/-- The products `N_I A_j`. -/
abbrev NIAo : List FMat := (List.range I.gens.length).map fun j =>
  rmulW I.p (NIo I o).length o.modI.dim o.modI.dim (NIo I o) (o.modI.act.getD j [])

/-- The generator conditions of the type `τ`. -/
def restTy : Option (ℕ × Bool) → List (ℕ × FMat × FMat × FMat × FMat)
  | none => qsTriv I.gens.length (NIo I o) (NIAo I o)
  | some (i, false) =>
    qsNat (I.gens.map fun r => r.getD i []) (I.dims.getD i 0) (NIo I o) (NIAo I o)
  | some (i, true) =>
    qsDual (I.gens.map fun r => r.getD i []) (I.dims.getD i 0) (NIo I o) (NIAo I o)

/-- The system of the type `τ`. -/
def condsTy (τ : Option (ℕ × Bool)) : List (ℕ × FMat × FMat × FMat × FMat) :=
  condsOf (I.udim τ) (NAo I o).length (NAo I o) (NEo I o).length (NEpio I o) (restTy I o τ)

/-- **The candidates** are the listed solutions of the systems of the trivial type and of the
natural and dual types of the factors. -/
theorem mem_kerItemsT (it : Option (ℕ × Bool) × ℕ × FMat) :
    it ∈ kerItemsT I.p I.dims I.gens o.modI.dim o.modE.dim o.modI.act o.modI.A o.modI.B o.modE.B
      o.pi ↔ ∃ τ : Option (ℕ × Bool), (∀ u, τ = some u → u.1 < I.t) ∧
        ∃ Y ∈ solMats I.p o.modI.dim (I.udim τ) (condsTy I o τ), it = (τ, I.udim τ, Y) := by
  simp only [kerItemsT, itemsOf, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro (⟨Y, hY, rfl⟩ | ⟨i, hi, (⟨Y, hY, rfl⟩ | ⟨Y, hY, rfl⟩)⟩)
    · exact ⟨none, by simp, Y, hY, rfl⟩
    · exact ⟨some (i, false), fun u hu => by cases hu; exact hi, Y, hY, rfl⟩
    · exact ⟨some (i, true), fun u hu => by cases hu; exact hi, Y, hY, rfl⟩
  · rintro ⟨τ, hτ, Y, hY, rfl⟩
    rcases τ with _ | ⟨i, _ | _⟩
    · exact Or.inl ⟨Y, hY, rfl⟩
    · exact Or.inr ⟨i, hτ _ rfl, Or.inl ⟨Y, hY, rfl⟩⟩
    · exact Or.inr ⟨i, hτ _ rfl, Or.inr ⟨Y, hY, rfl⟩⟩

variable [Fact I.p.Prime]

local notation "M[" r ", " n "] " A => decMat (decFp I.p) r n A

/-- The generator conditions decoded. -/
theorem rest_iff {u : ℕ} (Qf Q'f : ℕ → FMat) (X : Matrix (Fin o.modI.dim) (Fin u) (ZMod I.p)) :
    (∀ c ∈ (List.range I.gens.length).map
        (fun j => ((NIo I o).length, NIo I o, Qf j, (NIAo I o).getD j [], Q'f j)),
        CondHolds o.modI.dim u c X) ↔
      ∀ j < I.gens.length, ∀ x, X *ᵥ ((M[u, u] (Qf j)) *ᵥ x) -
        (M[o.modI.dim, o.modI.dim] (o.modI.act.getD j [])) *ᵥ (X *ᵥ ((M[u, u] (Q'f j)) *ᵥ x)) ∈
          spanVecs (decFp I.p) o.modI.dim o.modI.B := by
  simp only [List.mem_map, List.mem_range, forall_exists_index, and_imp]
  constructor
  · intro h j hj
    have := h _ j hj rfl
    rw [NIAo, getD_map_range _ _ _ hj] at this
    exact (genCond_iff _ _ _ _ X).1 this
  · rintro h c j hj rfl
    rw [NIAo, getD_map_range _ _ _ hj]
    exact (genCond_iff _ _ _ _ X).2 (h j hj)

/-- The generator matrices of the type `τ` and the `j`-th generator, as pairs `(Q_j, Q'_j)`. -/
def qTy : (τ : Option (ℕ × Bool)) → ℕ → FMat × FMat
  | none, _ => (idMatL 1, idMatL 1)
  | some (i, false), j => ((I.gens.getD j []).getD i [], idMatL (I.dims.getD i 0))
  | some (i, true), j =>
    (idMatL (I.dims.getD i 0), trL (I.dims.getD i 0) ((I.gens.getD j []).getD i []))

omit [Fact I.p.Prime] in
theorem restTy_eq (τ : Option (ℕ × Bool)) :
    restTy I o τ = (List.range I.gens.length).map
      (fun j => ((NIo I o).length, NIo I o, (qTy I τ j).1, (NIAo I o).getD j [],
        (qTy I τ j).2)) := by
  rcases τ with _ | ⟨i, _ | _⟩
  · rfl
  · simp only [restTy, qsNat, qTy, List.length_map]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    have key : (I.gens.map fun r => r.getD i []).getD j [] = (I.gens.getD j []).getD i [] := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj]
    rw [key]
  · simp only [restTy, qsDual, qTy, List.length_map]
    refine List.map_congr_left fun j hj => ?_
    rw [List.mem_range] at hj
    have key : (I.gens.map fun r => r.getD i []).getD j [] = (I.gens.getD j []).getD i [] := by
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
        List.getD_eq_getElem _ _ hj]
    rw [key]

/-- The listed system of the type `τ`, decoded. -/
def SolTy (τ : Option (ℕ × Bool)) (X : Matrix (Fin o.modI.dim) (Fin (I.udim τ)) (ZMod I.p)) :
    Prop :=
  ∀ c ∈ condsTy I o τ, CondHolds o.modI.dim (I.udim τ) c X

theorem solTy_iff (τ : Option (ℕ × Bool))
    (X : Matrix (Fin o.modI.dim) (Fin (I.udim τ)) (ZMod I.p)) :
    SolTy I o τ X ↔ (∀ x, X *ᵥ x ∈ spanVecs (decFp I.p) o.modI.dim o.modI.A) ∧
      (∀ x, (M[o.modE.dim, o.modI.dim] o.pi) *ᵥ (X *ᵥ x) ∈
        spanVecs (decFp I.p) o.modE.dim o.modE.B) ∧
      ∀ j < I.gens.length, ∀ x, X *ᵥ ((M[I.udim τ, I.udim τ] (qTy I τ j).1) *ᵥ x) -
        (M[o.modI.dim, o.modI.dim] (o.modI.act.getD j [])) *ᵥ
          (X *ᵥ ((M[I.udim τ, I.udim τ] (qTy I τ j).2) *ᵥ x)) ∈
          spanVecs (decFp I.p) o.modI.dim o.modI.B := by
  rw [SolTy, condsTy, condsOf_iff, restTy_eq, rest_iff]

/-! ### Systems and maps into `ker π` -/

omit [Fact I.p.Prime] in
theorem natGL_of_gen {g : I.grp} {j : ℕ}
    (hg : ∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) : Matrix _ _ (ZMod I.p)) =
      decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) {i : ℕ} (hi : i < I.t) :
    ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) =
      decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i []) := by
  have := hg ⟨i, hi⟩
  simp only [ReprRedInst.natGL, hi, dite_true]
  exact this

/-- The generator condition of the type `τ` for the `j`-th generator `g` is equivariance at `g`. -/
theorem genCond_iff_equiv (τ : Option (ℕ × Bool)) (hτ : ∀ u, τ = some u → u.1 < I.t)
    (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p)) (hP : I.PresRep o.modI ρI)
    (X : Matrix (Fin o.modI.dim) (Fin (I.udim τ)) (ZMod I.p)) {g : I.grp} {j : ℕ}
    (hj : j < I.gens.length)
    (hg : ∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) : Matrix _ _ (ZMod I.p)) =
      decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) :
    (∀ x, X *ᵥ ((M[I.udim τ, I.udim τ] (qTy I τ j).1) *ᵥ x) -
        (M[o.modI.dim, o.modI.dim] (o.modI.act.getD j [])) *ᵥ
          (X *ᵥ ((M[I.udim τ, I.udim τ] (qTy I τ j).2) *ᵥ x)) ∈
          spanVecs (decFp I.p) o.modI.dim o.modI.B) ↔
      ∀ x, X *ᵥ (uM I τ g *ᵥ x) - rM I o ρI g *ᵥ (X *ᵥ x) ∈ I.denOf o.modI := by
  have hA : rM I o ρI g = M[o.modI.dim, o.modI.dim] (o.modI.act.getD j []) := hP j g hg hj
  rw [hA]
  show _ ↔ ∀ x, _ ∈ spanVecs (decFp I.p) o.modI.dim o.modI.B
  rcases τ with _ | ⟨i, _ | _⟩
  · have hU : uM I none g = 1 := by simp [uM, ReprRedInst.kerTypeRep]
    simp only [qTy, idMatL_dec, Matrix.one_mulVec, hU]
  · have hU : uM I (some (i, false)) g = M[I.d i, I.d i] ((I.gens.getD j []).getD i []) := by
      simp only [uM, ReprRedInst.kerTypeRep, Bool.false_eq_true, ite_false]
      exact natGL_of_gen I hg (hτ _ rfl)
    simp only [qTy, idMatL_dec, Matrix.one_mulVec, hU]
  · set G := ((I.natGL i g : GL (Fin (I.d i)) (ZMod I.p)) :
      Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    set H := (((I.natGL i g)⁻¹ : GL (Fin (I.d i)) (ZMod I.p)) :
      Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    have hG : G = M[I.d i, I.d i] ((I.gens.getD j []).getD i []) := natGL_of_gen I hg (hτ _ rfl)
    have hU : uM I (some (i, true)) g = Hᵀ := by
      simp only [uM, ReprRedInst.kerTypeRep, ite_true]
      rfl
    have h1 : Gᵀ * Hᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one]
    have h2 : Hᵀ * Gᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
    simp only [qTy, idMatL_dec, Matrix.one_mulVec, trL_dec, hU, ← hG]
    constructor
    · intro h y
      have := h (Hᵀ *ᵥ y)
      have e : ∀ y : Fin (I.d i) → ZMod I.p, Gᵀ *ᵥ (Hᵀ *ᵥ y) = y := fun y => by
        rw [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
      erw [e] at this
      exact this
    · intro h x
      have := h (Gᵀ *ᵥ x)
      have e : ∀ y : Fin (I.d i) → ZMod I.p, Hᵀ *ᵥ (Gᵀ *ᵥ y) = y := fun y => by
        rw [Matrix.mulVec_mulVec, h2, Matrix.one_mulVec]
      erw [e] at this
      exact this

/-- **The listed system of a type describes the maps into `ker π`.** -/
theorem solTy_iff_homK (hI : I.Valid) (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (hP : I.PresRep o.modI ρI) (hinv : IsInv (matRepZ ρI) (I.denOf o.modI))
    (τ : Option (ℕ × Bool)) (hτ : ∀ u, τ = some u → u.1 < I.t)
    (X : Matrix (Fin o.modI.dim) (Fin (I.udim τ)) (ZMod I.p)) :
    SolTy I o τ X ↔ HomK I o ρI τ X := by
  rw [solTy_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩)
  · refine equiv_of_gens I o ρI hinv τ X fun g hgen => ?_
    obtain ⟨j, hj, hg⟩ := hgen
    exact (genCond_iff_equiv I o τ hτ ρI hP X hj hg).1 (h j hj)
  · intro j hj
    obtain ⟨g, hg⟩ := exists_gen I hI hj
    exact (genCond_iff_equiv I o τ hτ ρI hP X hj hg).2 (h g)

/-! ### Kernel summands -/

omit [Fact I.p.Prime] in
theorem decMat_mul_one_mulVec (n u : ℕ) (Y : FMat) (x : Fin (u * 1) → ZMod I.p) :
    (M[n, u * 1] Y) *ᵥ x = (M[n, u] Y) *ᵥ (x ∘ (e1 u).symm) := by
  funext a
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
  exact (Fintype.sum_equiv (e1 u) _ _ fun t => by
    simp only [Equiv.symm_apply_apply]; rfl)

/-- The first clause of the kernel presentation for one summand. -/
def EntryOK (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p)) (e : Option (ℕ × Bool) × ℕ × FMat) :
    Prop :=
  (∀ u, e.1 = some u → u.1 < I.t) ∧
    MapsAdd (I.kerRep e) ⊤ ⊥ (matRepZ ρI) (I.numOf o.modI) (I.denOf o.modI)
      (I.kerEmb o.modI.dim e) ∧
    ∀ x, I.matMap o.modE.dim o.modI.dim o.pi (I.kerEmb o.modI.dim e x) ∈ I.denOf o.modE

/-- **A map into `ker π` is a kernel summand** `(τ, 1, X)`. -/
theorem entryOK_of_homK (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (τ : Option (ℕ × Bool)) (hτ : ∀ u, τ = some u → u.1 < I.t) (Y : FMat)
    (h : HomK I o ρI τ (M[o.modI.dim, I.udim τ] Y)) : EntryOK I o ρI (τ, 1, Y) := by
  obtain ⟨hN, hπ, heq⟩ := h
  have hemb : ∀ x, I.kerEmb o.modI.dim (τ, 1, Y) x =
      (M[o.modI.dim, I.udim τ] Y) *ᵥ (x ∘ (e1 (I.udim τ)).symm) :=
    fun x => decMat_mul_one_mulVec I _ _ Y x
  refine ⟨hτ, ⟨fun x _ => ?_, fun x hx => ?_, fun g x _ => ?_⟩, fun x => ?_⟩
  · rw [hemb]; exact hN _
  · rw [AddSubgroup.mem_bot] at hx
    rw [hx, map_zero]
    exact AddSubgroup.zero_mem _
  · rw [hemb, hemb]
    have hk : (I.kerRep (τ, 1, Y) g x) ∘ (e1 (I.udim τ)).symm =
        uM I τ g *ᵥ (x ∘ (e1 (I.udim τ)).symm) := by
      show (kron (uM I τ g) (1 : Matrix (Fin 1) (Fin 1) (ZMod I.p)) *ᵥ x) ∘ _ = _
      rw [kron_one_one_mulVec]
      funext t
      simp
    rw [hk]
    exact heq g _
  · rw [hemb]; exact hπ _

/-- **Every copy in a kernel summand is a map into `ker π`.** -/
theorem homK_copy (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (e : Option (ℕ × Bool) × ℕ × FMat) (he : EntryOK I o ρI e) (k : Fin e.2.1) :
    HomK I o ρI e.1 (copyMat (M[o.modI.dim, I.udim e.1 * e.2.1] e.2.2) k) := by
  obtain ⟨-, ⟨hN, -, heq⟩, hπ⟩ := he
  have hemb : ∀ x, copyMat (M[o.modI.dim, I.udim e.1 * e.2.1] e.2.2) k *ᵥ x =
      I.kerEmb o.modI.dim e (cpy k x) := fun x => (mulVec_cpy _ k x).symm
  refine ⟨fun x => ?_, fun x => ?_, fun g x => ?_⟩
  · rw [hemb]; exact hN _ trivial
  · rw [hemb]; exact hπ _
  · rw [hemb, hemb]
    have hk : cpy k (uM I e.1 g *ᵥ x) = I.kerRep e g (cpy k x) :=
      (kron_one_mulVec_cpy (uM I e.1 g) k x).symm
    rw [hk]
    exact heq g _ trivial

end GroupIso.W7Cogen
