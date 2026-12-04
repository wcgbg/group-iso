import GroupIso.ThreeTensor.Alg3.CubicTgtForms

/-!
# The cubic targets of `cubic:detection`: representations and forms

For a valid `HeadInst` `y`, a triple `τ` of slots and representations `ρN` of `Ĥ` on the natural
modules with the listed matrices:

* `slotHom ρN s`: the representation of a slot (`ρN k`, or its contragredient for a dual slot);
* `tgtRep ρN`: the representations of `Ĥ` on the three argument spaces of `tgtInst y τ`, which
  have the listed matrices (`tgtRep_repOK`) and are the only ones (`tgt_rep_eq`);
* `tgt_Bsp_eq₀`, `₁`, `₂`: the computed spaces of forms are exactly the `Ĥ`-invariant bilinear
  forms (`tensor:defining-fields-prime-field-pairing-coordinates`, `B_i = (X_j^* ⊗ X_k^*)^D`).
-/

namespace GroupIso.W4Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.GroupIsoSec.CohomAlg2

/-! ### Slots of valid triples -/

/-- The slots of a triple index listed natural modules. -/
def TripOK (L : ℕ) (τ : Trip) : Prop := τ.1.1 < L ∧ τ.2.1.1 < L ∧ τ.2.2.1 < L

theorem mem_catalog {L : ℕ} {s : Slot} (h : s ∈ catalog L) : s.1 < L := by
  obtain ⟨k, hk, hs⟩ := List.mem_flatMap.1 h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact List.mem_range.1 hk

theorem tripOK_of_mem {L : ℕ} {τ : Trip} (h : τ ∈ triples L) : TripOK L τ := by
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.1 h
  obtain ⟨b, hb, h⟩ := List.mem_flatMap.1 h
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
  exact ⟨mem_catalog ha, mem_catalog hb, mem_catalog hc⟩

/-! ### Matrices of slots -/

section Mats

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem decMat_trP (n : ℕ) (A : FMat) :
    decMat (decFp p) n n (trP n A) = (decMat (decFp p) n n A)ᵀ := by
  ext i j
  simp only [decMat, trP, colL, Matrix.transpose_apply]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ j.2]
  rfl

theorem decMat_slotMat (n : ℕ) (b : Bool) (A : FMat) {B : Matrix (Fin n) (Fin n) (ZMod p)}
    (hB : decMat (decFp p) n n A * B = 1) :
    decMat (decFp p) n n (slotMat p n b A) =
      if b then ((decMat (decFp p) n n A)⁻¹)ᵀ else decMat (decFp p) n n A := by
  cases b
  · simp [slotMat, decMat_normMatP]
  · simp only [slotMat, ↓reduceIte, decMat_trP]
    rw [decMat_matInvP n _ (B := B) (by rwa [decMat_normMatP]), decMat_normMatP]

omit hp in
theorem wf_trP {n : ℕ} {A : FMat} (hA : WellFormedMat p 1 n n A) :
    WellFormedMat p 1 n n (trP n A) := by
  refine ⟨by simp [trP], fun r hr => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp [colL], fun e he => ?_⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 he
  have hl' : l < A.length := by rw [hA.1]; exact List.mem_range.1 hl
  have hrw := hA.2 _ (List.getElem_mem hl')
  have hi' : i < (A[l]'hl').length := by rw [hrw.1]; exact List.mem_range.1 hi
  simp only [ent]
  rw [List.getD_eq_getElem _ _ hl', List.getD_eq_getElem _ _ hi']
  exact hrw.2 _ (List.getElem_mem hi')

theorem wf_matInvP (n : ℕ) (A : FMat) : WellFormedMat p 1 n n (matInvP p n A) := by
  refine ⟨by simp [matInvP], fun r hr => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩

theorem wf_slotMat (n : ℕ) (b : Bool) (A : FMat) : WellFormedMat p 1 n n (slotMat p n b A) := by
  cases b
  · exact Alg2.wellFormed_normMatP n A
  · exact wf_trP (wf_matInvP n _)

end Mats

/-! ### The representations of a target -/

section Rep

variable (y : HeadInst) (τ : Trip)

/-- Representations of `Ĥ` on the natural modules. -/
abbrev NatRep : Type :=
  (k : ℕ) → y.base.H →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p)

/-- The representation of a slot: `ρN k`, or its contragredient `g ↦ ρN k (g⁻¹)ᵀ`. -/
def slotHom (ρN : NatRep y) (s : Slot) :
    y.base.H →* Matrix (Fin (y.nd s.1)) (Fin (y.nd s.1)) (ZMod y.p) :=
  if s.2 then contra (ρN s.1) else ρN s.1

theorem slotHom_apply (ρN : NatRep y) (s : Slot) (g : y.base.H) :
    slotHom y ρN s g = if s.2 then (ρN s.1 g⁻¹)ᵀ else ρN s.1 g := by
  unfold slotHom
  split <;> rfl

/-- **The representations of `Ĥ` on the argument spaces of a target.** -/
def tgtRep (ρN : NatRep y) : (i : ℕ) → (tgtInst y τ).base.H →*
    Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p)
  | 0 => slotHom y ρN τ.1
  | 1 => slotHom y ρN τ.2.1
  | 2 => slotHom y ρN τ.2.2
  | _ + 3 => 1

theorem tgt_dims_length : (tgtInst y τ).base.dims.length = 3 := rfl

variable {y}

/-- The listed matrices of a slot are those of `slotHom`. -/
theorem slotHom_homOnGens (hy : y.Valid) {ρN : NatRep y} (hρN : y.NatRepOK ρN) {s : Slot}
    (hs : s.1 < y.natDims.length) :
    HomOnGens y.base.gens (y.natReps.map fun r => decMat (decFp y.p) (y.nd s.1) (y.nd s.1)
      (slotMat y.p (y.nd s.1) s.2 (r.getD s.1 []))) (slotHom y ρN s) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  intro j hj σ hσ
  have hj' : j < y.natReps.length := hy.natReps_len ▸ hj
  have hN := hρN s.1 hs j hj σ hσ
  rw [List.getD_eq_getElem _ _ (by simpa using hj'), List.getElem_map] at hN ⊢
  set g : y.base.H := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩
  have hB : decMat (decFp y.p) (y.nd s.1) (y.nd s.1) (y.natReps[j].getD s.1 []) * ρN s.1 g⁻¹ = 1 := by
    rw [← hN]; exact rho_mul_inv (ρN s.1) g
  rw [decMat_slotMat _ _ _ hB]
  show slotHom y ρN s g = _
  rw [slotHom_apply, ← hN]
  show _ = if s.2 = true then ((ρN s.1 g)⁻¹)ᵀ else ρN s.1 g
  rw [rho_inv_eq]

/-- **The listed matrices of a target are those of `tgtRep`.** -/
theorem tgtRep_repOK (hy : y.Valid) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    (hτ : TripOK y.natDims.length τ) :
    (tgtInst y τ).base.RepOK (decFp (tgtInst y τ).p) (tgtRep y τ ρN) := by
  intro i hi
  rw [tgt_dims_length] at hi
  show HomOnGens y.base.gens ((y.natReps.map (trep y.p y.natDims τ)).map _) _
  rw [List.map_map]
  interval_cases i
  · exact slotHom_homOnGens hy hρN hτ.1
  · exact slotHom_homOnGens hy hρN hτ.2.1
  · exact slotHom_homOnGens hy hρN hτ.2.2

theorem tgt_d_ge (i : ℕ) (hi : 3 ≤ i) : (tgtInst y τ).base.d i = 0 := by
  simp only [QTMTInst.d, tgtInst, tdims]
  exact List.getD_eq_default _ _ (by simpa using hi)

/-- **The representations of a target are unique**: every representation with the listed matrices
is `tgtRep`. -/
theorem tgt_rep_eq (hy : y.Valid) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    (hτ : TripOK y.natDims.length τ)
    {ρ : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p)}
    (hρ : (tgtInst y τ).base.RepOK (decFp (tgtInst y τ).p) ρ) : ρ = tgtRep y τ ρN := by
  funext i
  by_cases hi : i < 3
  · exact Alg2.homOnGens_unique' (hρ i hi) (tgtRep_repOK τ hy hρN hτ i hi)
  · exact MonoidHom.ext fun g => Alg2.matrix_subsingleton' (tgt_d_ge τ i (by omega)) _ _

end Rep

/-! ### Invariant forms -/

section Inv

/-- Invariance of a form under a group generated by listed permutations is checked on the
generators. -/
theorem inv_iff_gens {m : ℕ} {gens : List (List ℕ)} {K : Type*} [CommRing K] {n n' : ℕ}
    (ρ₁ : genGroup m gens →* Matrix (Fin n) (Fin n) K)
    (ρ₂ : genGroup m gens →* Matrix (Fin n') (Fin n') K) (β : Matrix (Fin n) (Fin n') K) :
    (∀ h, (ρ₁ h)ᵀ * β * ρ₂ h = β) ↔
      ∀ (j : ℕ) (hj : j < gens.length) (σ : Equiv.Perm (Fin m)) (hσ : PermRep m gens[j] σ),
        (ρ₁ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩)ᵀ * β *
          ρ₂ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ = β := by
  refine ⟨fun h j hj σ hσ => h _, fun h => ?_⟩
  rintro ⟨x, hx⟩
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hrep⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    exact h j hj x hrep
  | one => show (ρ₁ 1)ᵀ * β * ρ₂ 1 = β; simp
  | mul a b ha hb iha ihb =>
    have e : (⟨a * b, Subgroup.mul_mem _ ha hb⟩ : genGroup m gens) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
    rw [e, map_mul, map_mul, Matrix.transpose_mul]
    calc (ρ₁ ⟨b, hb⟩)ᵀ * (ρ₁ ⟨a, ha⟩)ᵀ * β * (ρ₂ ⟨a, ha⟩ * ρ₂ ⟨b, hb⟩)
        = (ρ₁ ⟨b, hb⟩)ᵀ * ((ρ₁ ⟨a, ha⟩)ᵀ * β * ρ₂ ⟨a, ha⟩) * ρ₂ ⟨b, hb⟩ := by
          simp only [Matrix.mul_assoc]
      _ = β := by rw [iha, ihb]
  | inv a ha iha =>
    have e : (⟨a⁻¹, Subgroup.inv_mem _ ha⟩ : genGroup m gens) = (⟨a, ha⟩)⁻¹ := rfl
    rw [e]
    set g : genGroup m gens := ⟨a, ha⟩
    calc (ρ₁ g⁻¹)ᵀ * β * ρ₂ g⁻¹ = (ρ₁ g⁻¹)ᵀ * ((ρ₁ g)ᵀ * β * ρ₂ g) * ρ₂ g⁻¹ := by rw [iha]
      _ = (ρ₁ g * ρ₁ g⁻¹)ᵀ * β * (ρ₂ g * ρ₂ g⁻¹) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = β := by rw [rho_mul_inv, rho_mul_inv, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

variable {y : HeadInst} {τ : Trip}

theorem getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) (d : α) (d' : β) {j : ℕ}
    (hj : j < l.length) : (l.map f).getD j d' = f (l.getD j d) := by
  simp [hj]

theorem tgt_forms_getD (i : ℕ) (hi : i < 3) :
    (tgtInst y τ).forms.getD i [] =
      formsAt y.p (tdims y.natDims τ) (treps y.p y.natDims y.natReps τ) i := by
  interval_cases i <;> rfl

/-- **The computed forms are the invariant forms** (`tensor:defining-fields-prime-field-pairing-coordinates`): `β ∈ B_{i+1}` iff
`ρ_j(h)ᵀ β ρ_k(h) = β` for all `h ∈ Ĥ` (`j = fj i`, `k = fk i`). -/
theorem tgt_mem_Bsp (hy : y.Valid) {i : ℕ} (hi : i < 3)
    {ρ : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod (tgtInst y τ).p)}
    (hρ : (tgtInst y τ).base.RepOK (decFp (tgtInst y τ).p) ρ)
    (β : Matrix (Fin ((tgtInst y τ).base.d (fj i))) (Fin ((tgtInst y τ).base.d (fk i)))
      (ZMod (tgtInst y τ).p)) :
    β ∈ (tgtInst y τ).Bsp i ((tgtInst y τ).base.d (fj i)) ((tgtInst y τ).base.d (fk i)) ↔
      ∀ h, (ρ (fj i) h)ᵀ * β * ρ (fk i) h = β := by
  have : Fact (tgtInst y τ).p.Prime := ⟨hy.base.1⟩
  have hfj : fj i < 3 := by unfold fj; split <;> omega
  have hfk : fk i < 3 := by unfold fk; split <;> omega
  rw [PairingInst.Bsp, PairingInst.formMats, tgt_forms_getD i hi]
  erw [span_formsJK]
  refine Iff.trans ?_ (inv_iff_gens (m := (tgtInst y τ).base.m) (gens := (tgtInst y τ).base.gens)
    (ρ (fj i)) (ρ (fk i)) β).symm
  have hlen : (tgtInst y τ).base.reps.length = y.base.gens.length := by
    show (treps y.p y.natDims y.natReps τ).length = _
    rw [treps, List.length_map, hy.natReps_len]
  have hA : ∀ (k : ℕ), (List.map (fun r => r.getD k []) (treps y.p y.natDims y.natReps τ)).length =
      y.base.gens.length := fun k => by rw [List.length_map]; exact hlen
  have key : ∀ (j : ℕ) (hj : j < y.base.gens.length) (σ : Equiv.Perm (Fin y.base.m))
      (hσ : PermRep y.base.m y.base.gens[j] σ) (k : ℕ) (hk : k < 3),
      decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d k) ((tgtInst y τ).base.d k)
        ((List.map (fun r => r.getD k []) (treps y.p y.natDims y.natReps τ)).getD j []) =
      ρ k ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ := by
    intro j hj σ hσ k hk
    refine Eq.trans ?_ (hρ k hk j hj σ hσ).symm
    rw [getD_map_of_lt _ _ [] _ (hlen ▸ hj),
      getD_map_of_lt (fun r => decMat (decFp (tgtInst y τ).p) ((tgtInst y τ).base.d k)
        ((tgtInst y τ).base.d k) (r.getD k [])) (tgtInst y τ).base.reps [] 1 (hlen ▸ hj)]
    rfl
  constructor
  · intro hβ j hj σ hσ
    have := hβ j (by rw [hA]; exact hj)
    rw [key j hj σ hσ _ hfj, key j hj σ hσ _ hfk] at this
    exact this
  · intro hβ j hj
    have hj' : j < y.base.gens.length := by rw [hA] at hj; exact hj
    obtain ⟨σ, hσ⟩ := hy.base.2.2.perms _ (List.getElem_mem hj')
    rw [key j hj' σ hσ _ hfj, key j hj' σ hσ _ hfk]
    exact hβ j hj' σ hσ

end Inv

end GroupIso.W4Cubic
