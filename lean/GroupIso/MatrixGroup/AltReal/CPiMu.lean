import GroupIso.MatrixGroup.AltReal.CPairs
import GroupIso.MatrixGroup.AltReal.CPhi

/-!
# `app:matrix-alternating-realization`: the generators of `P` pass their tests

`app:matrix-alternating-realization`. Let `ε = tensLin p n a m E` present `S = ⟨gS⟩ ≅ Alt_a` (`a = b + 1 ≥ 8`), and
let `g` normalise `S` with `ι(g t g⁻¹) = π ι(t) π⁻¹` (from [Wil09, Thm 2.3] in the caller).

* `exists_mu`: `g ε = ε (perm(π) ⊗ μ)` on `P_aug ⊗ M` for some `μ` (`app:matrix-alternating-realization`: after
  removing `del(π) ⊗ I_M`, the rest centralises `S`; here by the Hom-space argument `hom_lemma`);
* `muOf_dec`: the linear equations of `muOf` recover `μ`;
* `piMu_flag`: the search `piMu` succeeds (the pair orbit of `(0, π 0)` gives `π`,
  `permRep_psiOf_pairOrb`).
-/

namespace GroupIso.W4AltDom

open GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg Matrix

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n ", " m "] " A => decMat (decFp p) n m A

theorem tp_sub_right {a m : ℕ} (y : Fin a → ZMod p) (z z' : Fin m → ZMod p) :
    tp y (z - z') = tp y z - tp y z' := by
  funext j r; simp [tp, mul_sub]

theorem inAug_tp {a m : ℕ} {y : Fin a → ZMod p} (hy : ∑ j, y j = 0) (z : Fin m → ZMod p) :
    InAug (tp y z) := by
  intro r; simp [tp, ← Finset.sum_mul, hy]

theorem headD_filter_fst {X : Type*} (L : List (Bool × X)) (d : Bool × X)
    (h : ∃ x ∈ L, x.1 = true) : ((L.filter (·.1)).headD d).1 = true := by
  obtain ⟨x, hx, hx1⟩ := h
  have hne : L.filter (·.1) ≠ [] := List.ne_nil_of_mem (List.mem_filter.2 ⟨hx, hx1⟩)
  obtain ⟨y, rest, hy⟩ := List.exists_cons_of_ne_nil hne
  rw [hy, List.headD_cons]
  have : y ∈ L.filter (·.1) := by rw [hy]; exact List.mem_cons_self
  exact (List.mem_filter.1 this).2

section Mu

variable {n b m : ℕ} {gS : List FMat} {ι : matGroup p n gS ≃* alternatingGroup (Fin (b + 1))}
  {ε : Tens p (b + 1) m →ₗ[ZMod p] Vec p n} {E : FMat}

/-- `y ↦ (y ∘ π) ⊗ z`. -/
def tpLeft (π : Equiv.Perm (Fin (b + 1))) (z : Fin m → ZMod p) :
    (Fin (b + 1) → ZMod p) →ₗ[ZMod p] Tens p (b + 1) m where
  toFun y := tp (fun i => y (π i)) z
  map_add' y y' := by funext j r; simp [tp, add_mul]
  map_smul' c y := by funext j r; simp [tp, mul_assoc]

/-- **The multiplicity matrix of a normalising element** (`app:matrix-alternating-realization`). -/
theorem exists_mu (h : GenPres (matGroup p n gS) ι ε) (ha : 8 ≤ b + 1)
    {g : GLin (ZMod p) (Vec p n)} {π : Equiv.Perm (Fin (b + 1))}
    (hconj : ∀ s : matGroup p n gS, ∃ t : matGroup p n gS,
      (s : GLin (ZMod p) (Vec p n)) * g = g * t ∧
        (ι s : Equiv.Perm (Fin (b + 1))) = π * ι t * π⁻¹) :
    ∃ μ : Matrix (Fin m) (Fin m) (ZMod p), ∀ y : Fin (b + 1) → ZMod p, ∑ j, y j = 0 →
      ∀ r : Fin m, (g : Vec p n →ₗ[ZMod p] Vec p n) (ε (tp y (Pi.single r 1))) =
        ε (tp (fun i => y (π.symm i)) (μ *ᵥ Pi.single r 1)) := by
  have hz : ∀ r : Fin m, ∃ z : Fin m → ZMod p, ∀ y : Fin (b + 1) → ZMod p, ∑ j, y j = 0 →
      ((g : Vec p n →ₗ[ZMod p] Vec p n) ∘ₗ ε ∘ₗ tpLeft π (Pi.single r 1)) y = ε (tp y z) := by
    intro r
    refine hom_lemma h ha _ fun s y hy => ?_
    obtain ⟨t, hst, hι⟩ := hconj s
    have hyπ : ∑ j, y (π j) = 0 := by rw [Equiv.sum_comp π y]; exact hy
    simp only [LinearMap.comp_apply, tpLeft, LinearMap.coe_mk, AddHom.coe_mk]
    change ((s * g : GLin (ZMod p) (Vec p n)) : Vec p n →ₗ[ZMod p] Vec p n) _ = _
    rw [hst, Units.val_mul, Module.End.mul_eq_comp, LinearMap.comp_apply,
      h.eqv t (inAug_tp hyπ _), permTens_tp, one_mulVec]
    congr 3
    funext i
    congr 1
    rw [hι]
    simp only [Equiv.Perm.inv_def, Equiv.Perm.mul_def, Equiv.symm_trans_apply, Equiv.symm_symm,
      Equiv.symm_apply_apply]
  choose zf hzf using hz
  refine ⟨Matrix.of fun i r => zf r i, fun y hy r => ?_⟩
  have hcol : (Matrix.of fun i r => zf r i) *ᵥ Pi.single r 1 = zf r := by
    funext i; simp [mulVec, dotProduct, Pi.single_apply]
  rw [hcol]
  have hy' : ∑ j, y (π.symm j) = 0 := by rw [Equiv.sum_comp π.symm y]; exact hy
  have := hzf r _ hy'
  simp only [LinearMap.comp_apply, tpLeft, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.symm_apply_apply] at this
  exact this

theorem rootMat_mulVec (E : FMat) (u v : Fin (b + 1)) (z : Fin m → ZMod p) :
    (M[n, m] (rootMat p n m E u v)) *ᵥ z = tensLin p n (b + 1) m E (tp (ed u v) z) := by
  funext i
  rw [tensLin_tp_ed]
  simp only [mulVec, dotProduct, rootMat, decMat, decFp]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [getD_map_range _ _ _ i.2, getD_map_range _ _ _ s.2, List.headD_cons, zsub_cast,
    entry_fpe, entry_fpe, mul_comm]
  rfl

omit [Fact p.Prime] in
theorem colsMatR_dec (xs : List FVec) (hlen : xs.length = m) (i r : Fin m) :
    (M[m, m] (colsMatR m xs)) i r = (V[m] xs[(r : ℕ)]'(by rw [hlen]; exact r.2)) i := by
  simp only [decMat, decFp, decVec, colsMatR]
  rw [getD_map_range _ _ _ i.2, List.getD_eq_getElem _ _ (by simp [hlen]), List.getElem_map,
    List.headD_cons]
  rfl

/-- **`muOf` recovers `μ`**: the coordinate differences determine their multiplicity
vectors. -/
theorem muOf_dec (hε : KerConst (tensLin p n (b + 1) m E)) (ha : 3 ≤ b + 1) {hl : FMat}
    {ψl : List ℕ} {π : Equiv.Perm (Fin (b + 1))} (hψ : PermRep (b + 1) ψl π)
    {μ : Matrix (Fin m) (Fin m) (ZMod p)}
    (hμ : ∀ r : Fin m, tensLin p n (b + 1) m E (tp (ed (π ⟨0, by omega⟩) (π (Fin.last b)))
        (μ *ᵥ Pi.single r 1)) =
      (M[n, n] hl) *ᵥ
        tensLin p n (b + 1) m E (tp (ed ⟨0, by omega⟩ (Fin.last b)) (Pi.single r 1))) :
    (M[m, m] (muOf p n (b + 1) m E hl ψl)) = μ := by
  have h0 : ψl.getD 0 0 = (π ⟨0, by omega⟩ : ℕ) := hψ.2 ⟨0, by omega⟩
  have hb : ψl.getD (b + 1 - 1) 0 = (π (Fin.last b) : ℕ) := by
    rw [Nat.add_sub_cancel]; exact hψ.2 (Fin.last b)
  -- each column
  have hcol : ∀ r : Fin m, ∃ x, FpLA.solve p n m
      (rootMat p n m E (ψl.getD 0 0) (ψl.getD (b + 1 - 1) 0))
      (mulVecF p n hl (kCol p n (b + 1) m E r)) = some x ∧ (V[m] x) = μ *ᵥ Pi.single r 1 := by
    intro r
    rw [h0, hb]
    have hrhs : (V[n] (mulVecF p n hl (kCol p n (b + 1) m E r))) =
        (M[n, n] hl) *ᵥ tensLin p n (b + 1) m E (tp (ed ⟨0, by omega⟩ (Fin.last b))
          (Pi.single r 1)) := by
      rw [mulVecF_dec]
      have := kCol_dec (p := p) (d := n) E (⟨0, by omega⟩ : Fin (b + 1)) r
      simp only [mul_zero, add_zero] at this
      rw [this]
    have hex : ∃ x : Fin m → ZMod p, (M[n, m] (rootMat p n m E (π ⟨0, by omega⟩)
        (π (Fin.last b)))) *ᵥ x = (V[n] (mulVecF p n hl (kCol p n (b + 1) m E r))) :=
      ⟨μ *ᵥ Pi.single r 1, by rw [rootMat_mulVec, hrhs, hμ]⟩
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1
      (fun hn => ((FpLA.solve_eq_none_iff n m _ _).1 hn) hex)
    refine ⟨x, hx, ?_⟩
    have h1 := (FpLA.solve_some hx).1
    rw [rootMat_mulVec, hrhs, ← hμ] at h1
    have hne : π ⟨0, by omega⟩ ≠ π (Fin.last b) :=
      π.injective.ne (Fin.ne_of_val_ne (by simp; omega))
    have := eq_zero_of_eps_tp hε ha hne (z := (V[m] x) - μ *ᵥ Pi.single r 1)
      (by rw [tp_sub_right, map_sub, h1, sub_self])
    exact sub_eq_zero.1 this
  choose xs hxs using hcol
  ext i r
  have hlen : ((List.range m).map fun r => (FpLA.solve p n m
      (rootMat p n m E (ψl.getD 0 0) (ψl.getD (b + 1 - 1) 0))
      (mulVecF p n hl (kCol p n (b + 1) m E r))).getD []).length = m := by simp
  rw [muOf, colsMatR_dec _ hlen]
  simp only [List.getElem_map, List.getElem_range]
  rw [(hxs r).1, Option.getD_some, (hxs r).2]
  simp [mulVec, dotProduct, Pi.single_apply]

/-- **The search for `π_h`, `μ_h` succeeds** for a normalising element (`app:matrix-alternating-realization`). -/
theorem piMu_flag (h : GenPres (matGroup p n gS) ι (tensLin p n (b + 1) m E)) (ha : 8 ≤ b + 1)
    {hl : FMat} {g : GLin (ZMod p) (Vec p n)}
    (hg : (g : Vec p n →ₗ[ZMod p] Vec p n) = matLin p n hl)
    {π : Equiv.Perm (Fin (b + 1))}
    (hconj : ∀ s : matGroup p n gS, ∃ t : matGroup p n gS,
      (s : GLin (ZMod p) (Vec p n)) * g = g * t ∧
        (ι s : Equiv.Perm (Fin (b + 1))) = π * ι t * π⁻¹)
    {σs τs : List (List ℕ)} {σf : ℕ → Equiv.Perm (Fin (b + 1))}
    (hστ : ∀ q < σs.length, PermRep (b + 1) (σs.getD q []) (σf q) ∧
      PermRep (b + 1) (τs.getD q []) (π * σf q * π⁻¹))
    (htr : ∀ R : Finset (Fin (b + 1)), (⟨0, by omega⟩ : Fin (b + 1)) ∈ R →
      (∀ q < σs.length, ∀ y ∈ R, σf q y ∈ R) → R = Finset.univ) :
    (piMu p n (b + 1) (m) E hl σs τs).1 = true := by
  have hψ := permRep_psiOf_pairOrb hστ (by omega) htr
  obtain ⟨μ, hμ⟩ := exists_mu h ha hconj
  have hpres : ∀ (k : Fin (b + 1)), (k : ℕ) < b → ∀ r : Fin m,
      (M[n, n] hl) *ᵥ tensLin p n (b + 1) m E (tp (ed k (Fin.last b)) (Pi.single r 1)) =
        tensLin p n (b + 1) m E (tp (ed (π k) (π (Fin.last b))) (μ *ᵥ Pi.single r 1)) := by
    intro k _ r
    have hsum : ∑ j, (ed k (Fin.last b) : Fin (b + 1) → ZMod p) j = 0 := by
      have := inAug_tp_ed (p := p) (m := 1) k (Fin.last b) (fun _ => 1) 0
      simpa [tp] using this
    have := hμ _ hsum r
    rw [hg, matLin_apply', ed_comp_symm] at this
    exact this
  have hmu := muOf_dec (hl := hl) h.kerConst (by omega) hψ (μ := μ) fun r => by
    rw [hpres _ (by simp; omega) r]
  unfold piMu
  refine headD_filter_fst _ _ ⟨tryPi p n (b + 1) m E hl σs τs (π ⟨0, by omega⟩),
    List.mem_map.2 ⟨_, List.mem_range.2 (π ⟨0, by omega⟩).2, rfl⟩, ?_⟩
  simp only [tryPi, Bool.and_eq_true]
  refine ⟨isPerm_of_permRep hψ, chkEq_of_pres hψ fun k hk r => ?_⟩
  rw [hmu]
  exact hpres k hk r

end Mu

end GroupIso.W4AltDom
