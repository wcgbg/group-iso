import GroupIso.MTC.RepAlgDefs
import GroupIso.F2RepAlg.OddLift

/-!
# From a represented algebra with involution to a `*`-stable subalgebra of `M(m) × M(m)`

`linear:represented-algebra-outputs`: "The map `a ↦ (a, (a^*)ᵗ)` identifies `𝒜` with a `*`-stable subalgebra of
`M(m, p) × M(m, p)` under the exchange-transpose involution, with a faithful representation of
dimension `2m`."

* `iotaA σ`: the algebra embedding `ι : A → E = M(m) × M(m)`, `ι(a) = (a, σ(a)ᵗ)`; it is
  injective and `ι(σ a) = ι(a)^*` (`estar_iotaA`), so its image `FA σ` is `*`-stable.
* `toNorm x`: the norm-equation instance of `x` (the pairs `(b_i, (b_i^*)ᵗ)` as basis, `h` as
  `(h, hᵗ)`, the empty tuple `B`, which the algorithms never read).
* `gvalid_toNorm`: the instance is valid relative to `FA σ` (`GValid`).
* `specAt_of_gspecN`: an answer for `FA σ` (`GSpecN`) gives, by first components, an answer for
  `(A, σ)` (`RepAlgInst.SpecAt`), including the complete solution coset `U(A) x₀`.
-/

namespace GroupIso.F2RepAlg

open GroupIso.MTC GroupIso.MTC.Leaves GroupIso.W6MTC Matrix

/-! ### The embedding `a ↦ (a, (a^*)ᵗ)` -/

section Embed

variable {K : Type*} [CommRing K] {m : ℕ} {A : Subalgebra K (Matrix (Fin m) (Fin m) K)}
  (σ : KInvolution K A)

/-- The embedding `ι(a) = (a, σ(a)ᵗ)` of `A` into `E = M(m) × M(m)` (`linear:represented-algebra-outputs`). -/
def iotaA : A →ₐ[K] E m K where
  toFun a := ((a : Matrix (Fin m) (Fin m) K), ((σ a : A) : Matrix (Fin m) (Fin m) K)ᵀ)
  map_one' := by
    refine Prod.ext rfl ?_
    simp [KInvolution.map_one]
  map_mul' a b := by
    refine Prod.ext rfl ?_
    simp [KInvolution.map_mul, transpose_mul]
  map_zero' := by
    refine Prod.ext rfl ?_
    simp [KInvolution.map_zero]
  map_add' a b := by
    refine Prod.ext rfl ?_
    simp [KInvolution.map_add, transpose_add]
  commutes' r := by
    refine Prod.ext ?_ ?_
    · simp [Algebra.algebraMap_eq_smul_one]
    · have h : σ (algebraMap K A r) = algebraMap K A r := by
        rw [Algebra.algebraMap_eq_smul_one, LinearMap.map_smul_of_tower, KInvolution.map_one]
      change ((σ (algebraMap K A r) : A) : Matrix (Fin m) (Fin m) K)ᵀ = _
      rw [h]
      simp [Algebra.algebraMap_eq_smul_one]

theorem iotaA_apply (a : A) :
    iotaA σ a = ((a : Matrix (Fin m) (Fin m) K), ((σ a : A) : Matrix (Fin m) (Fin m) K)ᵀ) := rfl

theorem iotaA_injective : Function.Injective (iotaA σ) := fun _ _ h =>
  Subtype.ext (congrArg Prod.fst h)

theorem estar_iotaA (a : A) : estar m K (iotaA σ a) = iotaA σ (σ a) := by
  simp [iotaA_apply, KInvolution.invol]

/-- The image `ι(A) ≤ E`. -/
def FA : Subalgebra K (E m K) := (iotaA σ).range

theorem mem_FA {z : E m K} : z ∈ FA σ ↔ ∃ a : A, iotaA σ a = z := AlgHom.mem_range _

theorem starStable_FA : StarStable (FA σ) := by
  intro z hz
  obtain ⟨a, rfl⟩ := (mem_FA σ).1 hz
  rw [estar_iotaA]
  exact (mem_FA σ).2 ⟨_, rfl⟩

/-- The units of `A` embed into `E^×`. -/
def psiA : Aˣ →* (E m K)ˣ := Units.map (iotaA σ).toMonoidHom

theorem psiA_val (u : Aˣ) : ((psiA σ u : (E m K)ˣ) : E m K) = iotaA σ u := rfl

theorem psiA_injective : Function.Injective (psiA σ) := fun _ _ h =>
  Units.ext (iotaA_injective σ (congrArg Units.val h))

theorem iotaA_star_mul (a : A) :
    estar m K (iotaA σ a) * iotaA σ a = iotaA σ (σ a * a) := by
  rw [estar_iotaA, map_mul]

end Embed

section EmbedField

variable {K : Type*} [Field K] {m : ℕ} {A : Subalgebra K (Matrix (Fin m) (Fin m) K)}
  (σ : KInvolution K A)

/-- A unit of `E` lying in `ι(A)` is the image of a unit of `A` (`ι(A)` is finite-dimensional). -/
theorem exists_unit_of_mem {y : (E m K)ˣ} (hy : (y : E m K) ∈ FA σ) : ∃ u : Aˣ, psiA σ u = y := by
  obtain ⟨a, ha⟩ := (mem_FA σ).1 hy
  obtain ⟨b, hb⟩ := (mem_FA σ).1 (inv_mem_S hy)
  have hab : a * b = 1 := iotaA_injective σ (by rw [map_mul, ha, hb, Units.mul_inv, map_one])
  have hba : b * a = 1 := iotaA_injective σ (by rw [map_mul, ha, hb, Units.inv_mul, map_one])
  exact ⟨⟨a, b, hab, hba⟩, Units.ext ha⟩

/-- `ψ(U(A)) = U(ι(A))`. -/
theorem mem_unitary_iff (v : (E m K)ˣ) :
    ((v : E m K) ∈ FA σ ∧ estar m K v * v = 1) ↔ ∃ u ∈ unitaryGrp σ, psiA σ u = v := by
  constructor
  · rintro ⟨hvF, hvh⟩
    obtain ⟨u, rfl⟩ := exists_unit_of_mem σ hvF
    refine ⟨u, ?_, rfl⟩
    rw [mem_unitaryGrp]
    apply iotaA_injective σ
    rw [← iotaA_star_mul, map_one]
    exact hvh
  · rintro ⟨u, hu, rfl⟩
    refine ⟨(mem_FA σ).2 ⟨u, rfl⟩, ?_⟩
    rw [psiA_val, iotaA_star_mul, (mem_unitaryGrp σ).1 hu, map_one]

end EmbedField

/-! ### The norm-equation instance -/

/-- The basis pairs `(b_i, (b_i^*)ᵗ)`. -/
abbrev basisN (x : RepAlgInst) : List FPair := x.basis.map (fun b => (b.1, transF x.m b.2))

/-- The norm-equation instance of a represented-algebra instance: the basis pairs
`(b_i, (b_i^*)ᵗ)`, the element `(h, hᵗ)`, and the empty tuple `B`. -/
abbrev toNorm (x : RepAlgInst) : NormInst :=
  ⟨x.field, x.m, [], basisN x, (x.h, transF x.m x.h), x.budget⟩

theorem wf_transF {p f n : ℕ} {A : FMat} (hA : WellFormedMat p f n n A) :
    WellFormedMat p f n n (transF n A) := by
  refine ⟨by simp [transF], fun r hr => ?_⟩
  simp only [transF, List.mem_map, List.mem_range] at hr
  obtain ⟨i, hi, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  have hrow : A.getD j [] ∈ A := by
    rw [List.getD_eq_getElem _ _ (by rw [hA.1]; exact hj)]; exact List.getElem_mem _
  have hr := hA.2 _ hrow
  have : (A.getD j []).getD i [] ∈ A.getD j [] := by
    rw [List.getD_eq_getElem (A.getD j []) [] (by rw [hr.1]; exact hi)]; exact List.getElem_mem _
  exact hr.2 _ this

theorem forall₂_map_right_of {α β γ : Type*} {R : α → β → Prop} {S : α → γ → Prop}
    {l : List α} {l' : List β} (g : β → γ) (h : List.Forall₂ R l l')
    (hS : ∀ a b, R a b → b ∈ l' → S a (g b)) : List.Forall₂ S l (l'.map g) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (hS _ _ hab List.mem_cons_self)
      (ih fun a b h hb => hS a b h (List.mem_cons_of_mem _ hb))

section Transfer

variable {x : RepAlgInst} {A : Subalgebra x.field.K (Matrix (Fin x.m) (Fin x.m) x.field.K)}
  {σ : KInvolution x.field.K A}

theorem length_basisN (x : RepAlgInst) : (basisN x).length = x.basis.length := by
  simp [basisN]

/-- The basis element `b_j` as an element of `A`. -/
theorem basis_mem (hM : x.Matches A σ) (j : Fin x.basis.length) : x.dM x.basis[j].1 ∈ A := by
  have : x.dM x.basis[j].1 ∈ Subalgebra.toSubmodule A := by
    rw [← hM.2.1]; exact Submodule.subset_span ⟨j, rfl⟩
  exact this

/-- `decPair (b_j, (b_j^*)ᵗ) = ι(b_j)`. -/
theorem decPair_basisN (hM : x.Matches A σ) (j : Fin (basisN x).length) :
    decPair x.field.dec x.m (basisN x)[j] =
      iotaA σ ⟨_, basis_mem hM (Fin.cast (length_basisN x) j)⟩ := by
  rw [iotaA_apply, hM.2.2 _ ⟨_, basis_mem hM (Fin.cast (length_basisN x) j)⟩ rfl]
  simp only [basisN, Fin.getElem_fin, List.getElem_map, decPair, decMat_transF, Fin.val_cast]

/-- **The instance is valid relative to `ι(A)`.** -/
theorem gvalid_toNorm (hx : x.Valid) (hM : x.Matches A σ) (hH : x.HOK A σ) :
    GValid (toNorm x).toSSQ (FA σ) := by
  obtain ⟨hF, -, hwf, hwfh, -⟩ := hx
  obtain ⟨hA, hAh, hAu, hAs⟩ := hH
  have hdh : decPair x.field.dec x.m (x.h, transF x.m x.h) = iotaA σ hA := by
    rw [iotaA_apply, hAs, hAh]
    simp only [decPair, decMat_transF]
  refine ⟨?_, ?_, ?_, starStable_FA σ, ?_, ?_, ?_⟩
  · intro M hM'
    simp only [NormInst.toSSQ, basisN, List.nil_append, List.mem_append, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false] at hM'
    rcases hM' with ((⟨b, ⟨b', hb', rfl⟩, rfl⟩ | ⟨b, ⟨b', hb', rfl⟩, rfl⟩) | rfl | rfl)
    · exact (hwf b' hb').1
    · exact wf_transF (hwf b' hb').2
    · exact hwfh
    · exact wf_transF hwfh
  · show LinearIndependent x.field.K
      (fun j : Fin (basisN x).length => decPair x.field.dec x.m (basisN x)[j])
    have hli : LinearIndependent x.field.K
        (fun j : Fin (basisN x).length => (decPair x.field.dec x.m (basisN x)[j]).1) := by
      have e : (fun j : Fin (basisN x).length => (decPair x.field.dec x.m (basisN x)[j]).1) =
          (fun j : Fin x.basis.length => x.dM x.basis[j].1) ∘ Fin.cast (length_basisN x) := by
        funext j
        rw [decPair_basisN hM j]
        rfl
      rw [e]
      exact hM.1.comp _ (Fin.cast_injective _)
    exact LinearIndependent.of_comp (LinearMap.fst x.field.K _ _) hli
  · show Submodule.span x.field.K
      (Set.range fun j : Fin (basisN x).length => decPair x.field.dec x.m (basisN x)[j]) =
        Subalgebra.toSubmodule (FA σ)
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [decPair_basisN hM j]
      exact (mem_FA σ).2 ⟨_, rfl⟩
    · intro z hz
      obtain ⟨a, rfl⟩ := (mem_FA σ).1 hz
      have ha : (a : Matrix (Fin x.m) (Fin x.m) x.field.K) ∈ Submodule.span x.field.K
          (Set.range fun j : Fin x.basis.length => x.dM x.basis[j].1) := by
        rw [hM.2.1]; exact a.2
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ha
      have hasum : a = ∑ j, c j • (⟨_, basis_mem hM j⟩ : A) := by
        apply Subtype.ext
        rw [← hc]
        push_cast
        rfl
      rw [hasum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Fin.cast (length_basisN x).symm j, ?_⟩)
      dsimp only
      rw [decPair_basisN hM]
      rfl
  · show decPair x.field.dec x.m (x.h, transF x.m x.h) ∈ FA σ
    rw [hdh]; exact (mem_FA σ).2 ⟨_, rfl⟩
  · show IsUnit (decPair x.field.dec x.m (x.h, transF x.m x.h))
    rw [hdh]; exact hAu.map (iotaA σ)
  · show estar x.m x.field.K (decPair x.field.dec x.m (x.h, transF x.m x.h)) =
      decPair x.field.dec x.m (x.h, transF x.m x.h)
    rw [hdh, estar_iotaA, hAs]

/-- **First components of an answer for `ι(A)` answer `(A, σ)`** (`linear:represented-algebra-outputs`), with the
complete solution coset `U(A) x₀`. -/
theorem specAt_of_gspecN (hF : x.field.Valid) (hH : x.HOK A σ)
    {out : Option FPair × List FPair} (hout : GSpecN (toNorm x) (FA σ) out) :
    x.SpecAt A σ (out.1.map Prod.fst, out.2.map Prod.fst) := by
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  obtain ⟨hA, hAh, -, hAs⟩ := hH
  have hdh : decPair x.field.dec x.m (x.h, transF x.m x.h) = iotaA σ hA := by
    rw [iotaA_apply, hAs, hAh]
    simp only [decPair, decMat_transF]
  -- `σ(y) y = h` in `A` and in `E`
  have hsol : ∀ u : Aˣ, ((σ (u : A) * u : A) : Matrix (Fin x.m) (Fin x.m) x.field.K) =
      x.dM x.h ↔ estar x.m x.field.K (psiA σ u) * (psiA σ u) =
        decPair x.field.dec x.m (x.h, transF x.m x.h) := by
    intro u
    rw [hdh, psiA_val, iotaA_star_mul]
    constructor
    · intro h
      congr 1
      exact Subtype.ext (h.trans hAh.symm)
    · intro h
      rw [iotaA_injective σ h, hAh]
  change (match out.1 with
      | none => ¬∃ y : (E x.m x.field.K)ˣ, (y : E x.m x.field.K) ∈ FA σ ∧
          estar x.m x.field.K y * y = decPair x.field.dec x.m (x.h, transF x.m x.h)
      | some w => ∃ y : (E x.m x.field.K)ˣ, (y : E x.m x.field.K) = decPair x.field.dec x.m w ∧
          (y : E x.m x.field.K) ∈ FA σ ∧
          estar x.m x.field.K y * y = decPair x.field.dec x.m (x.h, transF x.m x.h)) ∧
    ∃ gs : List (E x.m x.field.K)ˣ,
      List.Forall₂ (fun (l : FPair) (u : (E x.m x.field.K)ˣ) => decPair x.field.dec x.m l = u)
        out.2 gs ∧
      ∀ u : (E x.m x.field.K)ˣ, u ∈ Subgroup.closure {v | v ∈ gs} ↔
        ((u : E x.m x.field.K) ∈ FA σ ∧ estar x.m x.field.K u * u = 1) at hout
  obtain ⟨h1, gs, hgs, hgen⟩ := hout
  refine ⟨?_, ?_⟩
  · rcases ho : out.1 with _ | w
    · rw [ho] at h1
      rintro ⟨y, hy⟩
      exact h1 ⟨psiA σ y, (mem_FA σ).2 ⟨_, rfl⟩, (hsol y).1 hy⟩
    · rw [ho] at h1
      obtain ⟨y, hyw, hyF, hyh⟩ := h1
      obtain ⟨u, rfl⟩ := exists_unit_of_mem σ hyF
      have hu : ((σ (u : A) * u : A) : Matrix (Fin x.m) (Fin x.m) x.field.K) = x.dM x.h :=
        (hsol u).2 hyh
      refine ⟨u, ?_, hu, fun z => ⟨fun hz => ?_, ?_⟩⟩
      · have := congrArg Prod.fst hyw
        rw [psiA_val, iotaA_apply] at this
        exact this
      · refine ⟨z * u⁻¹, ?_, by group⟩
        rw [mem_unitaryGrp]
        have hz' : σ (z : A) * z = σ (u : A) * u :=
          Subtype.ext (hz.trans hu.symm)
        have hinv : σ ((u⁻¹ : Aˣ) : A) * σ (u : A) = 1 := by
          rw [← σ.map_mul, Units.mul_inv, σ.map_one]
        calc σ ((z * u⁻¹ : Aˣ) : A) * ((z * u⁻¹ : Aˣ) : A)
            = σ ((u⁻¹ : Aˣ) : A) * (σ (z : A) * z) * ((u⁻¹ : Aˣ) : A) := by
              rw [Units.val_mul, σ.map_mul]; noncomm_ring
          _ = σ ((u⁻¹ : Aˣ) : A) * σ (u : A) * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by
              rw [hz']; noncomm_ring
          _ = 1 := by rw [hinv, Units.mul_inv, one_mul]
      · rintro ⟨v, hv, rfl⟩
        have hv' := (mem_unitaryGrp σ).1 hv
        calc ((σ ((v * u : Aˣ) : A) * ((v * u : Aˣ) : A) : A) : Matrix (Fin x.m) (Fin x.m) x.field.K)
            = ((σ (u : A) * (σ (v : A) * v) * u : A) : Matrix (Fin x.m) (Fin x.m) x.field.K) := by
              rw [Units.val_mul, σ.map_mul]; congr 1; noncomm_ring
          _ = _ := by rw [hv', mul_one]; exact hu
  · -- the generators
    have hmem : ∀ v ∈ gs, ∃ u ∈ unitaryGrp σ, psiA σ u = v := fun v hv =>
      (mem_unitary_iff σ v).1 ((hgen v).1 (Subgroup.subset_closure hv))
    choose! g hgU hgv using hmem
    refine ⟨gs.map g, ?_, ?_⟩
    · rw [List.forall₂_map_left_iff]
      refine forall₂_map_right_of g hgs fun l v hlv hv => ?_
      have := congrArg Prod.fst ((congrArg Units.val (hgv v hv)).trans hlv.symm)
      rw [psiA_val, iotaA_apply] at this
      exact this.symm
    · apply Subgroup.map_injective (psiA_injective σ)
      rw [MonoidHom.map_closure]
      have hset : psiA σ '' {u | u ∈ gs.map g} = {v | v ∈ gs} := by
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map]
        constructor
        · rintro ⟨_, ⟨v', hv', rfl⟩, rfl⟩
          rw [hgv v' hv']; exact hv'
        · intro hv
          exact ⟨g v, ⟨v, hv, rfl⟩, hgv v hv⟩
      rw [hset]
      ext v
      rw [hgen v, mem_unitary_iff, Subgroup.mem_map]

end Transfer

end GroupIso.F2RepAlg
