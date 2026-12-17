import GroupIso.ThreeTensor.TTI2.Deep.Img

/-!
# Steps T0–T4: a proper subgroup has at most half the order

`tensor:tensor-reduction`(ii) (`tensor:tensor-reduction`): a restriction to a proper subgroup `H' < H`
has `|H'| ≤ |H|/2`. In the Lean calls the orders are those of the images on the original spaces
(`W3Deep.imgCard`, `W3Deep.origCard`, `tensor:recursive-call-bounds-proof`). By Lagrange's theorem, if some
element of `H` acts on the original spaces by a matrix tuple which no element of `K` gives, then
the image of `K` has at most half the order of the image of `H` (`two_mul_imgCard_le`). For a
call listing only its arguments, the original spaces are the arguments (`proper_of_args`).
-/

namespace GroupIso.W11DeepT

open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf instM)
open GroupIso.ThreeTensor.TTI (TRoot CallOK)
open GroupIso.ThreeTensor.TTI2
open GroupIso.ThreeTensor.W3Deep (OrigT origRep imgCard origCard finite_origT origRep_apply)

variable {R : TRoot} {f : CallSt}

/-- The image of `K ∩ H` in the units of the matrix tuples on the original spaces. -/
noncomputable def imgU (R : TRoot) (f : CallSt) (K : Subgroup (Equiv.Perm (Fin R.m))) :
    Subgroup (OrigT f)ˣ :=
  (K.comap (grp f R.m).subtype).map (origRep R f).toHomUnits

theorem imgCard_eq (R : TRoot) (f : CallSt) (K : Subgroup (Equiv.Perm (Fin R.m))) :
    imgCard R f K = Nat.card (imgU R f K) := by
  have hS : {M : OrigT f | ∃ σ : grp f R.m, σ.1 ∈ K ∧ origRep R f σ = M} =
      Units.val '' (imgU R f K : Set (OrigT f)ˣ) := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, imgU, Subgroup.mem_map,
      Subgroup.mem_comap, Subgroup.coe_subtype]
    constructor
    · rintro ⟨σ, hσ, rfl⟩
      exact ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      exact ⟨σ, hσ, rfl⟩
  rw [imgCard, hS, Set.ncard_image_of_injective _ Units.val_injective]
  exact (Nat.card_coe_set_eq _).symm

/-- **A proper image has at most half the order** (`tensor:tensor-reduction`, `tensor:recursive-call-bounds-proof`): if some
element `σ` of the group `H` of `f` acts on the original spaces by a matrix tuple that no element
of `K ∩ H` gives, then `2 |im K| ≤ |im H|`. -/
theorem two_mul_imgCard_le (hf : CallOK R f) (K : Subgroup (Equiv.Perm (Fin R.m)))
    (h : ∃ σ : grp f R.m, ∀ τ : grp f R.m, τ.1 ∈ K → origRep R f τ ≠ origRep R f σ) :
    2 * imgCard R f K ≤ origCard R f := by
  have := finite_origT (f := f) hf.1.1
  have hle : imgU R f K ≤ imgU R f (grp f R.m) :=
    Subgroup.map_mono fun x _ => x.2
  have hne : imgU R f K ≠ imgU R f (grp f R.m) := by
    obtain ⟨σ, hσ⟩ := h
    intro he
    have hmem : (origRep R f).toHomUnits σ ∈ imgU R f (grp f R.m) :=
      ⟨σ, σ.2, rfl⟩
    rw [← he] at hmem
    obtain ⟨τ, hτ, e⟩ := hmem
    exact hσ τ hτ (congrArg Units.val e)
  rw [origCard, imgCard_eq, imgCard_eq]
  obtain ⟨c, hc⟩ := Subgroup.card_dvd_of_le hle
  have hpos : 0 < Nat.card (imgU R f (grp f R.m)) := Nat.card_pos
  rcases c with _ | _ | c
  · rw [hc] at hpos; simp at hpos
  · exact absurd (Subgroup.eq_of_le_of_card_ge hle (by rw [hc]; simp)) hne
  · rw [hc]; nlinarith

/-- **For a call listing only its arguments**, the original spaces are the arguments: if some
element `σ` of `H` acts on the arguments differently from every element of `K ∩ H` (for the
representations consistent with the listed matrices), then the hypothesis of
`two_mul_imgCard_le` holds. -/
theorem proper_of_args (hf : CallOK R f) (h3 : f.1.dims.length = 3)
    (K : Subgroup (Equiv.Perm (Fin R.m)))
    (h : ∃ σ : grp f R.m, ∀ τ : grp f R.m, τ.1 ∈ K →
      ∀ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ → ∃ i < 3, ρ i τ ≠ ρ i σ) :
    ∃ σ : grp f R.m, ∀ τ : grp f R.m, τ.1 ∈ K → origRep R f τ ≠ origRep R f σ := by
  have hρ : ∃ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ :=
    (GroupIso.ThreeTensor.TTI.callOK_valid hf).rep
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, fun τ hτ he => ?_⟩
  obtain ⟨i, hi, hne⟩ := hσ τ hτ _ (Classical.choose_spec hρ)
  have hidx : origIdx f i = i := by simp [origIdx, h3]
  have := congrFun he ⟨i, hi⟩
  rw [origRep_apply hρ, origRep_apply hρ] at this
  have key : ∀ j, j = i → (Classical.choose hρ j) τ = (Classical.choose hρ j) σ →
      (Classical.choose hρ i) τ = (Classical.choose hρ i) σ := by
    intro j hj e; subst hj; exact e
  exact hne (key _ hidx this)

end GroupIso.W11DeepT
