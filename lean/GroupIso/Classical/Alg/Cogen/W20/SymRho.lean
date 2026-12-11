import GroupIso.Classical.Alg.Cogen.W20.SymCoord
import GroupIso.Classical.Alg.Cogen.W4.FieldRep

/-!
# The action of a generator in power-basis coordinates

A helper for `W19CogenTy.twoTargetFacts_symOut` (`family:representation-reduction`), namespace
`GroupIso.W20CogenSpO`. For a presented field `L = F_p[X]/(poly)` with root `θ`, `f = [L : F_p]`,
and `d = n f`, a vector `w ∈ F_p^d` is read as the vector `rd w ∈ L^n` whose entry `x` is
`Σ_t w_{x f + t} θ^t`. If natural coordinates `E` carry a matrix `G` on `F_p^d` to a matrix `ρ`
over `L` (`presCoord E (G y) = ρ · presCoord E y`), then `R = E G E⁻¹` represents `ρ` in these
coordinates (`rd_rhoMat`), and its column `(u, r)` read in `L` is `ρ_{· u} θ^r`
(`sum_rhoMat_col`).
-/

namespace GroupIso.W20CogenSpO

open Matrix GroupIso.Classical

variable {F : FieldPres} [Fact F.p.Prime]

local notation "θ" => AdjoinRoot.root (FieldPres.toPoly F)

omit [Fact F.p.Prime] in
theorem vget_lt {N k : ℕ} {w : Fin N → ZMod F.p} (hk : k < N) : vget w k = w ⟨k, hk⟩ := by
  simp [vget, hk]

/-- The vector of `L^n` read from `F_p^d`: entry `x` is `Σ_{t < f} w_{x f + t} θ^t`. -/
noncomputable def rd (n f : ℕ) {d : ℕ} (w : Fin d → ZMod F.p) : Fin n → F.K :=
  fun x => ∑ t : Fin f, ((vget w ((x : ℕ) * f + t) : ZMod F.p) : F.K) * θ ^ (t : ℕ)

/-- The index `x f + t` is below `n f`. -/
theorem idx_lt {n f x t : ℕ} (hx : x < n) (ht : t < f) : x * f + t < n * f := by
  calc x * f + t < x * f + f := by omega
    _ = (x + 1) * f := by ring
    _ ≤ n * f := Nat.mul_le_mul_right _ hx

theorem idx_inj {f x t u r : ℕ} (ht : t < f) (hr : r < f) (h : x * f + t = u * f + r) :
    x = u ∧ t = r := by
  have h1 : (x * f + t) / f = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, zero_add]
  have h2 : (u * f + r) / f = u := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
  have hxu : x = u := by rw [← h1, ← h2, h]
  subst hxu
  exact ⟨rfl, by omega⟩

/-- The vector read from a unit vector `e_{u f + r}` is `θ^r e_u`. -/
theorem rd_single (n f : ℕ) {d : ℕ} (hd : d = n * f) {u r : ℕ} (hu : u < n) (hr : r < f) :
    rd (F := F) n f (Pi.single (⟨u * f + r, hd ▸ idx_lt hu hr⟩ : Fin d) (1 : ZMod F.p)) =
      Pi.single ⟨u, hu⟩ (θ ^ r) := by
  subst hd
  funext x
  simp only [rd]
  by_cases hx : (x : ℕ) = u
  · have hx' : x = ⟨u, hu⟩ := Fin.ext hx
    rw [hx', Pi.single_eq_same]
    rw [Finset.sum_eq_single ⟨r, hr⟩]
    · rw [vget_eq' (idx_lt hu hr)]; simp
    · intro t _ htr
      rw [vget_eq' (idx_lt hu t.2), Pi.single_apply, ite_eq_right]
      · simp
      · intro h
        exact htr (Fin.ext (idx_inj t.2 hr (congrArg Fin.val h)).2)
    · simp
  · rw [Pi.single_apply, ite_eq_right (fun h => hx (congrArg Fin.val h))]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [vget_eq' (idx_lt x.2 t.2), Pi.single_apply, ite_eq_right]
    · simp
    · intro h
      exact hx (idx_inj t.2 hr (congrArg Fin.val h)).1
where
  vget_eq' {N k : ℕ} {w : Fin N → ZMod F.p} (hk : k < N) : vget w k = w ⟨k, hk⟩ := by
    simp [vget, hk]

/-- **`presCoord E` is `rd ∘ E`** for `d = n f`. -/
theorem presCoord_eq_rd (n : ℕ) {d : ℕ} (hd : d = n * F.deg) (E : FMat) (v : Fin d → ZMod F.p) :
    presCoord F n E v = rd n F.deg (decMat (decFp F.p) d d E *ᵥ v) := by
  funext x
  simp only [presCoord, rd, ZMod.natCast_val, ZMod.cast_id', id]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  rw [vget_lt (hd ▸ idx_lt x.2 t.2)]
  simp only [Matrix.mulVec, dotProduct, decMat]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finProdFinEquiv_apply_val, show (t : ℕ) + F.deg * x = x * F.deg + t by ring]

/-- **The matrix `R = E G E⁻¹` represents `ρ` in power-basis coordinates.** If the bijective
natural coordinates `presCoord E` carry `G` to `ρ`, then `E` is invertible (as a `d × d` matrix,
`d = n f`) and `rd (R w) = ρ · rd w`. -/
theorem rd_conj (n : ℕ) {d : ℕ} (hd : d = n * F.deg) (E : FMat)
    (G : Matrix (Fin d) (Fin d) (ZMod F.p)) (ρ : Matrix (Fin n) (Fin n) F.K)
    (hbij : Function.Bijective (presCoord F n E : (Fin d → ZMod F.p) → Fin n → F.K))
    (hint : ∀ v, presCoord F n E (G *ᵥ v) = ρ *ᵥ presCoord F n E v) :
    IsUnit (decMat (decFp F.p) d d E) ∧ ∀ w, rd n F.deg
      ((decMat (decFp F.p) d d E * G * (decMat (decFp F.p) d d E)⁻¹) *ᵥ w) =
        ρ *ᵥ rd n F.deg w := by
  set Ed := decMat (decFp F.p) d d E
  have hP : ∀ v, presCoord F n E v = rd n F.deg (Ed *ᵥ v) := presCoord_eq_rd n hd E
  have hinj : Function.Injective (Ed *ᵥ ·) := by
    intro v w h
    apply hbij.1
    simp only at h
    rw [hP, hP, h]
  have hu : IsUnit Ed := (Matrix.mulVec_injective_iff_isUnit).1 hinj
  have hdet : IsUnit Ed.det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  refine ⟨hu, fun w => ?_⟩
  have h1 : (Ed * G * Ed⁻¹) *ᵥ w = Ed *ᵥ (G *ᵥ (Ed⁻¹ *ᵥ w)) := by
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : w = Ed *ᵥ (Ed⁻¹ *ᵥ w) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  rw [h1, ← hP, hint, hP, ← h2]

/-- **A column of `R` read in `L`**: if `rd (R w) = ρ · rd w` for all `w`, then
`Σ_t R_{(x,t),(u,r)} θ^t = ρ_{xu} θ^r`. -/
theorem sum_col (n : ℕ) {d : ℕ} (hd : d = n * F.deg) (R : Matrix (Fin d) (Fin d) (ZMod F.p))
    (ρ : Matrix (Fin n) (Fin n) F.K) (hR : ∀ w, rd n F.deg (R *ᵥ w) = ρ *ᵥ rd n F.deg w)
    (x u : Fin n) (r : Fin F.deg) :
    ∑ t : Fin F.deg, ((R (⟨x * F.deg + t, hd ▸ idx_lt x.2 t.2⟩ : Fin d)
      (⟨u * F.deg + r, hd ▸ idx_lt u.2 r.2⟩ : Fin d) : ZMod F.p) : F.K) * θ ^ (t : ℕ) =
      ρ x u * θ ^ (r : ℕ) := by
  have h := congrFun (hR (Pi.single ⟨u * F.deg + r, hd ▸ idx_lt u.2 r.2⟩ 1)) x
  rw [rd_single n F.deg hd u.2 r.2] at h
  rw [Matrix.mulVec_single, Matrix.mulVec_single] at h
  refine Eq.trans ?_ h
  unfold rd
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [vget_lt (hd ▸ idx_lt x.2 t.2)]
  simp

end GroupIso.W20CogenSpO
