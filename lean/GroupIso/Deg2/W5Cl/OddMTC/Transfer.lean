import GroupIso.MTC.Instances

/-!
# Transferring coset answers along a ring isomorphism

The odd-characteristic matrix tuple congruence algorithm (`W5Cl.matrix_tuple_coset_odd`) runs the
algorithm of §4.2 over the presented prime field `F_p[X]/(X)` (`FieldPres.prime p`), whose
decoding is `AdjoinRoot.of ∘ decFp` (`MTC.primePres_dec`). Its answer is then read over
`ZMod p`.

* `specOver_of_ringEquiv`: for decodings `dec' = e ∘ dec` along a ring isomorphism `e`, a correct
  coset answer for `dec'` is a correct coset answer for `dec` (instances without quadratic forms).
* `primeEquiv p : ZMod p ≃+* F_p[X]/(X)`, with `primeEquiv_dec`.
-/

namespace GroupIso.W7ClOdd

open GroupIso.MTC Matrix

section Transfer

variable {K K' : Type*} [CommRing K] [CommRing K'] (e : K ≃+* K')

/-- The isomorphism `GL(n, K) ≃ GL(n, K')` induced by `e`. -/
def glEquiv (n : ℕ) : GL (Fin n) K ≃* GL (Fin n) K' :=
  Units.mapEquiv (e.mapMatrix (m := Fin n)).toMulEquiv

variable {e}

theorem glEquiv_val {n : ℕ} (L : GL (Fin n) K) :
    ((glEquiv e n L : GL (Fin n) K') : Matrix (Fin n) (Fin n) K') =
      (L : Matrix (Fin n) (Fin n) K).map e := rfl

variable {dec : FElt → K} {dec' : FElt → K'}

theorem decMat_comp (hdec : ∀ a, dec' a = e (dec a)) (n m : ℕ) (A : FMat) :
    decMat dec' n m A = (decMat dec n m A).map e := by
  ext i j; simp [decMat, hdec]

theorem map_injective_e {n m : ℕ} :
    Function.Injective fun A : Matrix (Fin n) (Fin m) K => A.map e := by
  intro A B h
  ext i j
  exact e.injective (congrFun (congrFun h i) j)

variable {z : FormInst}

theorem mem_solSet_iff (hdec : ∀ a, dec' a = e (dec a)) (hf : z.f = []) (L : GL (Fin z.n) K) :
    glEquiv e z.n L ∈ z.SolSet dec' ↔ L ∈ z.SolSet dec := by
  have hq : ∀ (P : Fin z.f.length → Prop), (∀ j, P j) ↔ True := fun P =>
    ⟨fun _ => trivial, fun _ j => absurd j.2 (by simp [hf])⟩
  simp only [FormInst.SolSet, Set.mem_ofPred_eq, hq, and_true]
  refine forall_congr' fun i => ?_
  simp only [decTuple, decMat_comp hdec, glEquiv_val]
  rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
  exact ⟨fun h => map_injective_e (e := e) h, fun h => by rw [h]⟩

theorem mem_autSet_iff (hdec : ∀ a, dec' a = e (dec a)) (hf : z.f = []) (U : GL (Fin z.n) K) :
    glEquiv e z.n U ∈ z.AutSet dec' ↔ U ∈ z.AutSet dec := by
  have hq : ∀ (P : Fin z.f.length → Prop), (∀ j, P j) ↔ True := fun P =>
    ⟨fun _ => trivial, fun _ j => absurd j.2 (by simp [hf])⟩
  simp only [FormInst.AutSet, Set.mem_ofPred_eq, hq, and_true]
  refine forall_congr' fun i => ?_
  simp only [decTuple, decMat_comp hdec, glEquiv_val]
  rw [← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
  exact ⟨fun h => map_injective_e (e := e) h, fun h => by rw [h]⟩

/-- **Transfer of coset answers.** For decodings `dec' = e ∘ dec` along a ring isomorphism `e`,
a correct answer for `dec'` is a correct answer for `dec` (no quadratic forms). -/
theorem specOver_of_ringEquiv (hdec : ∀ a, dec' a = e (dec a)) (hf : z.f = [])
    {out : MatCosetOut} (h : z.SpecOver dec' out) : z.SpecOver dec out := by
  rcases out with _ | ⟨w, gs⟩
  · intro L hL
    exact h _ ((mem_solSet_iff hdec hf L).2 hL)
  · obtain ⟨L₀', hw, hL₀', gs', hgs, hgen⟩ := h
    set φ := glEquiv e z.n
    refine ⟨φ.symm L₀', ?_, ?_, gs'.map φ.symm, ?_, fun U => ?_⟩
    · apply map_injective_e (e := e)
      show (decMat dec z.n z.n w).map e = ((φ.symm L₀' : GL (Fin z.n) K) : Matrix _ _ K).map e
      rw [← decMat_comp hdec, hw, ← glEquiv_val, MulEquiv.apply_symm_apply]
    · rw [← mem_solSet_iff hdec hf, MulEquiv.apply_symm_apply]; exact hL₀'
    · rw [List.forall₂_map_right_iff]
      refine hgs.imp fun l U' hl => ?_
      apply map_injective_e (e := e)
      show (decMat dec z.n z.n l).map e = ((φ.symm U' : GL (Fin z.n) K) : Matrix _ _ K).map e
      rw [← decMat_comp hdec, hl, ← glEquiv_val, MulEquiv.apply_symm_apply]
    · rw [← mem_autSet_iff hdec hf, ← hgen]
      have hset : {U | U ∈ gs'.map φ.symm} = φ.symm.toMonoidHom '' {U | U ∈ gs'} := by
        ext U; simp
      rw [hset, ← MonoidHom.map_closure, Subgroup.mem_map]
      constructor
      · rintro ⟨V, hV, rfl⟩
        change φ (φ.symm V) ∈ _
        rw [MulEquiv.apply_symm_apply]; exact hV
      · intro hU
        exact ⟨φ U, hU, by simp⟩

end Transfer

/-! ### The presented prime field -/

/-- The isomorphism `ZMod p ≃ F_p[X]/(X)`. -/
noncomputable def primeEquiv (p : ℕ) : ZMod p ≃+* (⟨p, [0, 1]⟩ : FieldPres).K :=
  RingEquiv.ofRingHom (AdjoinRoot.of (⟨p, [0, 1]⟩ : FieldPres).toPoly) (toFp p)
    (by
      apply AdjoinRoot.ringHom_ext
      · refine RingHom.ext fun a => ?_
        simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [toFp, AdjoinRoot.lift_of, RingHom.id_apply]
      · simp only [RingHom.comp_apply, RingHom.id_apply]
        rw [toFp, AdjoinRoot.lift_root, map_zero]
        exact (primePres_root p).symm)
    (RingHom.ext fun a => by
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [toFp, AdjoinRoot.lift_of, RingHom.id_apply])

theorem primeEquiv_dec (p : ℕ) (a : FElt) :
    (FieldPres.prime p).dec a = primeEquiv p (decFp p a) :=
  primePres_dec p a

end GroupIso.W7ClOdd
