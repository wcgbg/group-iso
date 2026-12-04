import GroupIso.MatrixGroup.LC.CoordsLin

/-!
# `thm:large-component`, item 4: the greedy basis over the endomorphism field

`matrix:local-structural-input-its-construction`. With `θ` acting on `X = F_p^n` as the scalar `ℓ` of `K'` (a primitive
element: `ℓ^i`, `i < f`, are a basis of `K'`), the greedy fold `kBasis` lists `θ^i b_j` for vectors
`b_j` whose images `e b_j` are a `K'`-basis of `K'^{a'}` (`kBasis_spec`):

* the `F_p`-span of the listed vectors is the preimage of the `K'`-span of the `e b_j`
  (`span_eq_comap`), so a unit vector outside it extends the `K'`-independent family;
* at the end every unit vector lies in the span, so the `e b_j` span `K'^{a'}`, their number is
  `a'`, and the `n = a' f` listed vectors are an `F_p`-basis of `X`.
-/

namespace GroupIso.MatrixGroup.W3Coords

open Matrix Module GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg

variable {p : ℕ} [Fact p.Prime]

local notation "V[" n "] " v => decVec (decFp p) n v
local notation "M[" n "] " A => decMat (decFp p) n n A

variable {n : ℕ} {K' : Type} [Field K'] [Fintype K'] [Algebra (ZMod p) K'] {a' : ℕ}
  (e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin a' → K'))

/-- The invariant of the greedy fold after the unit vectors `e_{l'}`, `l' < l`: the list holds
`θ^i b_j` at `j f + i` for vectors `b_j` with `e b_j` independent over `K'`, and spans every
`e_{l'}`, `l' < l`. -/
structure KInv (θ : FMat) (f l : ℕ) (st : ℕ × List FVec) : Prop where
  len : st.2.length = st.1 * f
  basis : ∃ b : Fin st.1 → (Fin n → ZMod p),
    (∀ (j : Fin st.1) (i : ℕ), i < f → (V[n] (st.2.getD (j * f + i) [])) = (M[n] θ) ^ i *ᵥ b j) ∧
      LinearIndependent K' (fun j => e (b j))
  span : ∀ l' < l, ∀ hl : l' < n, (Pi.single ⟨l', hl⟩ 1 : Fin n → ZMod p) ∈ spanVecs (decFp p) n st.2

section Span

variable {e} {θ : FMat} {ℓ : K'} {f : ℕ}

omit [Fintype K'] in
/-- The `F_p`-span of the listed vectors `θ^i b_j` is the preimage of the `K'`-span of the
`e b_j`, when `θ` is the scalar `ℓ` and the powers `ℓ^i`, `i < f`, span `K'`. -/
theorem span_eq_comap (hθ : (M[n] θ) = scalM e ℓ)
    (hspan : Submodule.span (ZMod p) (Set.range fun i : Fin f => ℓ ^ (i : ℕ)) = ⊤)
    {cnt : ℕ} {Sv : List FVec} (hlen : Sv.length = cnt * f) {b : Fin cnt → (Fin n → ZMod p)}
    (hb : ∀ (j : Fin cnt) (i : ℕ), i < f → (V[n] (Sv.getD (j * f + i) [])) = (M[n] θ) ^ i *ᵥ b j)
    (y : Fin n → ZMod p) :
    y ∈ spanVecs (decFp p) n Sv ↔ e y ∈ Submodule.span K' (Set.range fun j => e (b j)) := by
  have hgen : ∀ (j : Fin cnt) (i : ℕ), i < f →
      (V[n] (Sv.getD (j * f + i) [])) = e.symm (ℓ ^ i • e (b j)) := by
    intro j i hi
    rw [hb j i hi, hθ, ← scalM_pow, scalM_mulVec]
  constructor
  · intro hy
    -- the preimage of the `K'`-span is an `F_p`-subspace containing the generators
    let W : Submodule (ZMod p) (Fin n → ZMod p) :=
      ((Submodule.span K' (Set.range fun j => e (b j))).restrictScalars (ZMod p)).comap
        e.toLinearMap
    have hle : spanVecs (decFp p) n Sv ≤ W := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      rw [hlen] at hk
      obtain ⟨j, i, hi, rfl⟩ : ∃ j : Fin cnt, ∃ i, i < f ∧ k = j * f + i := by
        have hf : 0 < f := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hk
        refine ⟨⟨k / f, (Nat.div_lt_iff_lt_mul hf).2 hk⟩, k % f, Nat.mod_lt _ hf, ?_⟩
        simp [Nat.div_add_mod']
      have hv' : (V[n] Sv[j * f + i]) = e.symm (ℓ ^ i • e (b j)) := by
        rw [← List.getD_eq_getElem _ []]; exact hgen j i hi
      rw [hv']
      show e (e.symm (ℓ ^ i • e (b j))) ∈ Submodule.span K' (Set.range fun j => e (b j))
      rw [LinearEquiv.apply_symm_apply]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact hle hy
  · intro hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K').1 hy
    have hy' : y = ∑ j, e.symm (c j • e (b j)) := by
      apply e.injective
      rw [map_sum]
      simp only [LinearEquiv.apply_symm_apply]
      exact hc.symm
    rw [hy']
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod p)).1
      (hspan ▸ Submodule.mem_top : c j ∈ Submodule.span (ZMod p) (Set.range fun i : Fin f => ℓ ^ (i : ℕ)))
    rw [← hr, Finset.sum_smul, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_assoc, map_smul]
    have hk : (j : ℕ) * f + i < Sv.length := by
      rw [hlen]
      calc (j : ℕ) * f + i < j * f + f := by omega
        _ = (j + 1) * f := by ring
        _ ≤ cnt * f := Nat.mul_le_mul_right _ j.2
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sv.getD (j * f + i) [], ?_, ?_⟩)
    · rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    · rw [hgen j i i.2]

omit [Fintype K'] in
theorem spanVecs_mono_append (Sv O : List FVec) :
    spanVecs (decFp p) n Sv ≤ spanVecs (decFp p) n (Sv ++ O) := by
  refine Submodule.span_mono ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨v, List.mem_append_left _ hv, rfl⟩

omit [Fintype K'] in
/-- **One step of the greedy fold** preserves the invariant. -/
theorem kStep_inv (hθ : (M[n] θ) = scalM e ℓ)
    (hspan : Submodule.span (ZMod p) (Set.range fun i : Fin f => ℓ ^ (i : ℕ)) = ⊤)
    (hf : 0 < f) {l : ℕ} (hl : l < n) {st : ℕ × List FVec} (hst : KInv e θ f l st) :
    KInv e θ f (l + 1) (kStep p n f θ st l) := by
  obtain ⟨hlen, ⟨b, hb, hind⟩, hsp⟩ := hst
  have hu : (V[n] (unitVec n l)) = Pi.single ⟨l, hl⟩ 1 := decVec_unitVec' n ⟨l, hl⟩
  unfold kStep
  by_cases hm : FpLA.memSpan p n st.2 (unitVec n l) = true
  · simp only [hm, ↓reduceIte]
    refine ⟨hlen, ⟨b, hb, hind⟩, fun l' hl' hl'n => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with hlt | rfl
    · exact hsp l' hlt hl'n
    · rw [← hu]; exact (FpLA.memSpan_iff _ _ _).1 hm
  · have hm' : FpLA.memSpan p n st.2 (unitVec n l) = false := by simpa using hm
    simp only [hm', Bool.false_eq_true, ↓reduceIte]
    have hnot : (Pi.single ⟨l, hl⟩ 1 : Fin n → ZMod p) ∉ spanVecs (decFp p) n st.2 := by
      rw [← hu]; exact fun h => hm ((FpLA.memSpan_iff _ _ _).2 h)
    have hlenO := length_orb (p := p) n θ (unitVec n l) f
    refine ⟨?_, ⟨Fin.snoc b (Pi.single ⟨l, hl⟩ 1), fun j i hi => ?_, ?_⟩, fun l' hl' hl'n => ?_⟩
    · simp only [List.length_append, hlen, hlenO]; ring
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · rw [Fin.snoc_last, Fin.val_last, List.getD_append_right _ _ _ _ (by rw [hlen]; omega),
          show st.1 * f + i - st.2.length = i by rw [hlen]; omega, getD_orb _ _ _ hi,
          decVec_powVec, hu]
      · rw [Fin.snoc_castSucc, Fin.val_castSucc, List.getD_append _ _ _ _ ?_]
        · exact hb j' i hi
        · rw [hlen]
          calc (j' : ℕ) * f + i < j' * f + f := by omega
            _ = (j' + 1) * f := by ring
            _ ≤ st.1 * f := Nat.mul_le_mul_right _ j'.2
    · have hcomp : (fun j => e ((Fin.snoc b (Pi.single ⟨l, hl⟩ 1) : Fin (st.1 + 1) → _) j)) =
          Fin.snoc (fun j => e (b j)) (e (Pi.single ⟨l, hl⟩ 1)) := by
        funext j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
      rw [hcomp]
      refine hind.finSnoc fun hmem => hnot ?_
      exact (span_eq_comap hθ hspan hlen hb _).2 hmem
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with hlt | rfl
      · exact spanVecs_mono_append st.2 _ (hsp l' hlt hl'n)
      · refine Submodule.subset_span ⟨(orb p n θ (unitVec n l') f).getD 0 [],
          List.mem_append_right _ ?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by rw [hlenO]; exact hf)]
          exact List.getElem_mem _
        · rw [getD_orb _ _ _ hf, decVec_powVec, pow_zero, one_mulVec]
          exact decVec_unitVec' n ⟨l', hl'n⟩

omit [Fintype K'] in
/-- The invariant holds after the whole fold. -/
theorem kBasis_inv (hθ : (M[n] θ) = scalM e ℓ)
    (hspan : Submodule.span (ZMod p) (Set.range fun i : Fin f => ℓ ^ (i : ℕ)) = ⊤)
    (hf : 0 < f) : KInv e θ f n (kBasis p n f θ) := by
  have key : ∀ l ≤ n, KInv e θ f l ((List.range l).foldl (kStep p n f θ) (0, [])) := by
    intro l
    induction l with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      exact ⟨by simp, ⟨Fin.elim0, fun j => Fin.elim0 j, linearIndependent_empty_type⟩,
        fun l' hl' => absurd hl' (Nat.not_lt_zero _)⟩
    | succ l ih =>
      intro hl
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact kStep_inv hθ hspan hf (by omega) (ih (by omega))
  exact key n le_rfl

end Span

end GroupIso.MatrixGroup.W3Coords
