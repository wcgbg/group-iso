import GroupIso.Deg2.W10Shifts.ShDecB
import GroupIso.Deg2.W10Shifts.ShSearch
import GroupIso.GroupIsoSec.ModuleTransport.SocleLists

/-!
# The scalar-shift tuples in characteristic two: spans and coordinates

* `spanVecs_relA`, `unflat_mem_den_of_span`, `exists_span_relA`: the vectors `relA` span, after
  `unflat`, exactly `⊕_j den_j + C`;
* `sliceL_mem_span`: the slice of a vector of the span of `relA` lies in the span of the slices,
  i.e. in the candidate span of the summand;
* `exists_coef`: an element of the candidate span is `candV co` for a listed coefficient vector
  `co`, when the span has at most `budget` elements.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W9Forms Deg2.Alg2.FpA GroupIso.W6Cl
  GroupIso.GroupIsoSec.ModAlg

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v

theorem spanVecs_append (n : ℕ) (l₁ l₂ : List FVec) :
    spanVecs (decFp p) n (l₁ ++ l₂) = spanVecs (decFp p) n l₁ ⊔ spanVecs (decFp p) n l₂ := by
  unfold spanVecs
  rw [← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_append, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

/-- The slice of a vector, read through `vget`. -/
theorem decVec_sliceL_vecL {N : ℕ} (w : Fin N → ZMod p) (o m : ℕ) (k : Fin m) :
    (V[m] (sliceL (vecL w) o m)) k = vget w (o + k) := by
  simp only [decVec]
  rw [sliceL_getD _ _ _ _ k.2]
  unfold vget vecL
  split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by simp; exact h), List.getElem_ofFn, decFp_singleton,
      ZMod.natCast_zmod_val]
  · rw [List.getD_eq_default _ _ (by simp; omega)]; simp [decFp]

theorem decVec_sliceL_decVec {N : ℕ} (r : FVec) {o m : ℕ} (h : o + m ≤ N) :
    (V[m] (sliceL (vecL (V[N] r)) o m)) = V[m] (sliceL r o m) := by
  funext k
  rw [decVec_sliceL_vecL]
  unfold vget
  rw [dite_eq_left (by omega)]
  simp only [decVec]
  rw [sliceL_getD _ _ _ _ k.2]

/-- **Slices of the span lie in the span of the slices.** -/
theorem sliceL_mem_span {N o m : ℕ} (h : o + m ≤ N) (L : List FVec) {w : Fin N → ZMod p}
    (hw : w ∈ spanVecs (decFp p) N L) :
    (V[m] (sliceL (vecL w) o m)) ∈ spanVecs (decFp p) m (L.map fun r => sliceL r o m) := by
  let f : (Fin N → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p) :=
    { toFun := fun w => V[m] (sliceL (vecL w) o m)
      map_add' := fun u v => by
        funext k; simp only [decVec_sliceL_vecL, Pi.add_apply, vget_add']
      map_smul' := fun c u => by
        funext k
        simp only [decVec_sliceL_vecL, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        unfold vget; split_ifs <;> simp }
  have : spanVecs (decFp p) N L ≤ (spanVecs (decFp p) m (L.map fun r => sliceL r o m)).comap f := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    refine Submodule.subset_span ⟨sliceL r o m, List.mem_map.2 ⟨r, hr, rfl⟩, ?_⟩
    exact (decVec_sliceL_decVec r h).symm
  exact this hw

/-- **Coefficients over a basis**: an element of the span of `B` is `combo co B` for a listed
coefficient vector `co`, when `p ^ |B| ≤ budget`. -/
theorem exists_coef (m budget : ℕ) (B : List FVec) (hb : p ^ B.length ≤ budget)
    {u : Fin m → ZMod p} (hu : u ∈ spanVecs (decFp p) m B) :
    ∃ co ∈ allVecs p B.length budget, (V[m] (combo p m co B)) = u := by
  have hu' : u ∈ Submodule.span (ZMod p) (Set.range fun t : Fin B.length => V[m] B[t]) := by
    have e : {w | ∃ v ∈ B, (V[m] v) = w} = Set.range fun t : Fin B.length => V[m] B[t] := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
        exact ⟨⟨t, ht⟩, rfl⟩
      · rintro ⟨t, rfl⟩
        exact ⟨B[t], List.getElem_mem _, rfl⟩
    rw [← e]; exact hu
  obtain ⟨α, hα⟩ := Submodule.mem_span_range_iff_exists_fun (ZMod p) |>.1 hu'
  refine ⟨vecL α, ?_, ?_⟩
  · have := ((allVecs_iter budget (Fact.out : p.Prime).one_lt.le B.length hb).2 (vecL α)).2
    exact this ⟨by simp [vecL], fun e he => by
      simp only [vecL, List.mem_ofFn] at he
      obtain ⟨t, rfl⟩ := he
      exact ⟨(α t).val, ZMod.val_lt _, rfl⟩⟩
  · have hlen : (vecL α).length = B.length := by simp [vecL]
    rw [combo_dec, ← hα]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [decVec_vecL]

end

end GroupIso.W10Shifts
