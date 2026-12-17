import GroupIso.Classical.Alg.Cogen.W5.MHom

/-!
# The input module as a `HomSum`: the summands and the coordinate isomorphism

Continuation of `MHom.lean` (namespace `GroupIso.Classical.W5Cogen`; `family:representation-reduction`, with
the basic modules of `family:representation-reduction`, `family:odd-target-models`).

* `isBasicRep_natGL`: the `i`-th input module over `F_p` is a basic module for every classical
  witness (restriction of scalars along `F_p → K_i`, in the basis `ψ_i⁻¹(e_k)`).
* `mHomSum`: the components of `M` as summands `Hom_{F_p}(X, Y)` of a `HomSum`.
* `mEquiv`, `mEquiv_repM`: the equivariant coordinate isomorphism `F_p^{dim M} ≅ B`.
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical

/-! ### Locating a coordinate in the blocks -/

theorem exists_blk {d : ℕ → ℕ} : ∀ (Z : TensorShape) (k : ℕ), k < shapeDim d Z →
    ∃ (j : ℕ) (hj : j < Z.length) (r : ℕ), r < compDim d Z[j] ∧ k = compOff d Z j + r
  | [], k, hk => absurd hk (by simp [shapeDim])
  | c :: Z, k, hk => by
    rw [shapeDim_cons] at hk
    by_cases hc : k < compDim d c
    · exact ⟨0, by simp, k, hc, by rw [compOff_zero, Nat.zero_add]⟩
    · obtain ⟨j, hj, r, hr, hk'⟩ := exists_blk (d := d) Z (k - compDim d c) (by omega)
      exact ⟨j + 1, by simpa using hj, r, hr, by rw [compOff_cons_succ]; omega⟩

theorem sum_fin_getElem {α : Type*} (f : α → ℕ) :
    ∀ Z : List α, ∑ j : Fin Z.length, f Z[j] = (Z.map f).sum
  | [] => by simp
  | c :: Z => by
    refine (Fin.sum_univ_succ (fun j : Fin (Z.length + 1) => f (c :: Z)[j])).trans ?_
    rw [List.map_cons, List.sum_cons, ← sum_fin_getElem f Z]
    rfl

variable (I : ReprRedInst) [Fact I.p.Prime]

/-! ### Basic modules over `F_p` -/

/-- **The input modules over `F_p` are basic modules** (`family:representation-reduction`, `family:odd-target-models`): for a
classical witness, the `i`-th input module is the natural module of the factor `i`, restricted
along `F_p → K_i` and written in the `F_p`-basis `ψ_i⁻¹(e_k)`. -/
theorem isBasicRep_natGL {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) {i : ℕ} (hi : i < I.t) :
    IsBasicRep Fs ((I.natGL i).comp Φ) := by
  obtain ⟨-, -, -, ψ, hψ⟩ := hw
  let e : ZMod I.p →+* (Fs ⟨i, hi⟩).K := ZMod.castHom (dvd_refl _) _
  let _ : Module (ZMod I.p) (Fin (Fs ⟨i, hi⟩).n → (Fs ⟨i, hi⟩).K) := Module.compHom _ e
  have hsm : ∀ (c : ZMod I.p) (w : Fin (Fs ⟨i, hi⟩).n → (Fs ⟨i, hi⟩).K), c • w = e c • w :=
    fun _ _ => rfl
  have hlin : ∀ (c : ZMod I.p) (v : Fin (I.d i) → ZMod I.p),
      (ψ ⟨i, hi⟩).symm (c • v) = c • (ψ ⟨i, hi⟩).symm v := by
    intro c v
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, (m : ZMod I.p) = c := ⟨c.val, ZMod.natCast_zmod_val c⟩
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, hsm, map_natCast]
    funext k
    simp [nsmul_eq_mul]
  let ζ : (Fin (I.d i) → ZMod I.p) ≃ₗ[ZMod I.p] (Fin (Fs ⟨i, hi⟩).n → (Fs ⟨i, hi⟩).K) :=
    { toFun := (ψ ⟨i, hi⟩).symm
      invFun := ψ ⟨i, hi⟩
      map_add' := map_add _
      map_smul' := hlin
      left_inv := (ψ ⟨i, hi⟩).apply_symm_apply
      right_inv := (ψ ⟨i, hi⟩).symm_apply_apply }
  refine Or.inr ⟨⟨i, hi⟩, e, 0, false, (Pi.basisFun (ZMod I.p) (Fin (I.d i))).map ζ,
    fun g c => ?_⟩
  have hsum : ∀ c : Fin (I.d i) → ZMod I.p,
      ∑ k, c k • ((Pi.basisFun (ZMod I.p) (Fin (I.d i))).map ζ) k = ζ c := by
    intro c
    simp only [Module.Basis.map_apply, Pi.basisFun_apply, ← map_smul, ← map_sum]
    congr 1
    conv_rhs => rw [pi_eq_sum_univ c]
    refine Finset.sum_congr rfl fun k _ => ?_
    funext j
    simp [Pi.single_apply, eq_comm]
  rw [hsum, hsum, W4OddR.twistDualHom_zero_false]
  have h := hψ g ⟨i, hi⟩ ((ψ ⟨i, hi⟩).symm c)
  rw [(ψ ⟨i, hi⟩).apply_symm_apply] at h
  change (ψ ⟨i, hi⟩).symm ((((I.natGL i (Φ g)) : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ c) = _
  rw [natGL_apply' I hi, h, (ψ ⟨i, hi⟩).symm_apply_apply]
  rfl

theorem isBasicRep_facRep {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) {f : Factor} (hf : f.idx < I.t) :
    IsBasicRep Fs ((facRep I f).comp Φ) := by
  unfold facRep
  split
  · rw [MonoidHom.comp_assoc]
    exact W3Cogen.isBasicRep_dual Fs _ (isBasicRep_natGL I hw hf)
  · exact isBasicRep_natGL I hw hf

theorem isBasicRep_compY {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (c : Component) (hc : ∀ f ∈ c, f.idx < I.t) :
    IsBasicRep Fs ((compY I c).comp Φ) := by
  match c with
  | [] => exact Or.inl fun g => rfl
  | f :: _ => exact isBasicRep_facRep I hw (hc f (List.mem_cons_self ..))

theorem isBasicRep_compX {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (c : Component) (hc : ∀ f ∈ c, f.idx < I.t) :
    IsBasicRep Fs ((compX I c).comp Φ) := by
  match c with
  | [] => exact Or.inl fun g => rfl
  | [_] => exact Or.inl fun g => rfl
  | _ :: f :: _ =>
    exact W3Cogen.isBasicRep_dual Fs _
      (isBasicRep_facRep I hw (hc f (List.mem_cons_of_mem _ (List.mem_cons_self ..))))

/-! ### The `HomSum` and the coordinate isomorphism -/

/-- **The input module as a `HomSum`** (`family:representation-reduction`): one summand
`Hom_{F_p}(X_j, Y_j) = Mat(a_j × b_j, F_p)` per component of the shape. -/
noncomputable def mHomSum (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) : HomSum Fs where
  s := I.shape.length
  L _ := ZMod I.p
  field _ := inferInstance
  fintype _ := inferInstance
  charP _ := inferInstance
  a j := cA I I.shape[j]
  b j := cB I I.shape[j]
  ρX j := (compX I I.shape[j]).comp Φ
  ρY j := (compY I I.shape[j]).comp Φ
  basicX j := isBasicRep_compX I hw _ (hI.factors _ (List.getElem_mem _))
  basicY j := isBasicRep_compY I hw _ (hI.factors _ (List.getElem_mem _))

/-- The coordinates of `M` in the summands of `mHomSum`. -/
noncomputable def mFun (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) : (Fin I.D → ZMod I.p) →+ (mHomSum I hI hw).B where
  toFun v j x y := vget v (compOff I.d I.shape j + ((x : ℕ) * cB I I.shape[j] + y))
  map_zero' := by
    funext j x y
    show vget (0 : Fin I.D → ZMod I.p) _ = 0
    simp only [vget]
    split <;> rfl
  map_add' v v' := by
    funext j x y
    show vget (v + v') _ = vget v _ + vget v' _
    simp only [vget]
    split <;> simp

omit [Fact I.p.Prime] in
theorem length_le_two (hI : I.Valid) {c : Component} (hc : c ∈ I.shape) : c.length ≤ 2 :=
  (TensorShape.length_le_degree hc).trans hI.degree

omit [Fact I.p.Prime] in
theorem idx_lt (hI : I.Valid) (j : Fin I.shape.length) (x : Fin (cA I I.shape[j]))
    (y : Fin (cB I I.shape[j])) : (x : ℕ) * cB I I.shape[j] + y < compDim I.d I.shape[j] := by
  have hc : compDim I.d I.shape[j] = cA I I.shape[j] * cB I I.shape[j] :=
    compDim_eq I _ (length_le_two I hI (by simp))
  rw [hc]
  have := x.2; have := y.2
  calc (x : ℕ) * cB I I.shape[j] + y < (x + 1) * cB I I.shape[j] := by rw [Nat.succ_mul]; omega
    _ ≤ cA I I.shape[j] * cB I I.shape[j] := Nat.mul_le_mul_right _ (by omega)

theorem mFun_injective (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) : Function.Injective (mFun I hI hw) := by
  intro v v' h
  funext k
  obtain ⟨j, hj, r, hr, hk⟩ := exists_blk I.shape k k.2
  have hc := compDim_eq I _ (length_le_two I hI (List.getElem_mem hj))
  have hb : 0 < cB I I.shape[j] := by
    rcases Nat.eq_zero_or_pos (cB I I.shape[j]) with h0 | h0
    · rw [h0, Nat.mul_zero] at hc; omega
    · exact h0
  have hx : r / cB I I.shape[j] < cA I I.shape[j] := by
    rw [Nat.div_lt_iff_lt_mul hb]; omega
  have e := congrFun (congrFun (congrFun h ⟨j, hj⟩) ⟨_, hx⟩) ⟨_, Nat.mod_lt r hb⟩
  change vget v (compOff I.d I.shape j + (r / cB I I.shape[j] * cB I I.shape[j] +
    r % cB I I.shape[j])) = vget v' (compOff I.d I.shape j + (r / cB I I.shape[j] *
      cB I I.shape[j] + r % cB I I.shape[j])) at e
  rw [Nat.div_add_mod', ← hk] at e
  simp only [vget, k.2, dite_true] at e
  exact e

theorem card_B (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) :
    Nat.card (mHomSum I hI hw).B = Nat.card (Fin I.D → ZMod I.p) := by
  rw [Nat.card_fun, Nat.card_pi]
  change ∏ j : Fin I.shape.length, Nat.card (Fin (cA I I.shape[j]) → Fin (cB I I.shape[j]) →
    ZMod I.p) = _
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  rw [ReprRedInst.D, shapeDim, ← sum_fin_getElem (compDim I.d) I.shape]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.mul_comm]
  exact (compDim_eq I _ (length_le_two I hI (by simp))).symm

/-- **The coordinate isomorphism** `F_p^{dim M} ≅ B` of the input module and `mHomSum`. -/
noncomputable def mEquiv (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) : (Fin I.D → ZMod I.p) ≃+ (mHomSum I hI hw).B :=
  AddEquiv.ofBijective (mFun I hI hw)
    ((mFun_injective I hI hw).bijective_of_nat_card_le (card_B I hI hw).le)

theorem mEquiv_apply (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (v : Fin I.D → ZMod I.p) : mEquiv I hI hw v = mFun I hI hw v :=
  rfl

/-- **The coordinate isomorphism is equivariant** (`family:representation-reduction`): the action of `D` on
`M` is the action `A ↦ ρ_Y(g) A ρ_X(g)^{-1}` of `mHomSum` on every component. -/
theorem mEquiv_repM (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (g : ClProd Fs) (v : Fin I.D → ZMod I.p) :
    mEquiv I hI hw (I.repM (Φ g) v) = (mHomSum I hI hw).rep g (mEquiv I hI hw v) := by
  funext j x y
  have hlen := length_le_two I hI (List.getElem_mem j.2)
  have hr := idx_lt I hI j x y
  rw [mEquiv_apply, mEquiv_apply]
  change vget (shapeMat I.p I.d (fun i => ((I.natGL i (Φ g) : GL _ _) :
    Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) I.shape *ᵥ v)
      (compOff I.d I.shape j + ((x : ℕ) * cB I I.shape[j] + y)) = _
  have key := shapeMat_mulVec_blk (d := I.d) I.p (fun i => ((I.natGL i (Φ g) : GL _ _) :
    Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) I.shape v j j.2
      ((x : ℕ) * cB I I.shape[j] + y) hr
  erw [key]
  have hw' : ∀ (x' : Fin (cA I I.shape[j])) (y' : Fin (cB I I.shape[j])),
      vget (fun r' : Fin (compDim I.d I.shape[j]) => vget v (compOff I.d I.shape j + r'))
        (x' * cB I I.shape[j] + y') = mFun I hI hw v j x' y' := by
    intro x' y'
    have h1 := idx_lt I hI j x' y'
    have h2 : compOff I.d I.shape j + ((x' : ℕ) * cB I I.shape[j] + y') < I.D :=
      compOff_add_lt I.shape j j.2 _ h1
    unfold vget
    split
    · rfl
    · next h => exact absurd h1 h
  have h := compMat_mulVec I (Φ g) I.shape[j] hlen (mFun I hI hw v j) _ hw' x y
  have h2 : vget (compMat I.p I.d (fun i => ((I.natGL i (Φ g) : GL _ _) :
      Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) I.shape[j] *ᵥ
        fun r' : Fin (compDim I.d I.shape[j]) => vget v (compOff I.d I.shape j + r'))
      ((x : ℕ) * cB I I.shape[j] + y) = (compMat I.p I.d (fun i => ((I.natGL i (Φ g) : GL _ _) :
      Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))) I.shape[j] *ᵥ
        fun r' : Fin (compDim I.d I.shape[j]) => vget v (compOff I.d I.shape j + r'))
      ⟨(x : ℕ) * cB I I.shape[j] + y, hr⟩ := by
    unfold vget
    split
    · rfl
    · next h => exact absurd hr h
  exact h2.symm.trans (h.trans rfl)

end GroupIso.Classical.W5Cogen
