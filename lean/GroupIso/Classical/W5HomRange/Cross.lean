import GroupIso.Classical.W5HomRange.RectSimple

/-!
# Products of basic modules of distinct factors: the proof

The proof of `GroupIso.Classical.W4OddR.crossFactor_semisimple` (`family:odd-image`),
namespace `GroupIso.W5HomRange`: `sumSimple_rectZ_cross`.

Let `X = L^a` and `Y = L^b` be basic modules (`IsBasicRep`) trivial off the factors `i` and `i'`,
`i ≠ i'`. A basic module of another factor that is trivial off `i` is trivial
(`trivial_of_basic_ne`); one trivial factor gives copies of an irreducible module
(`decomp_basic_triv`). Otherwise `X ⊗_L Y ≅ V ⊗_{K_i} (K_i ⊗_L Y)` (`V = V_d^{[r]}` over the field
`K_i` of the factor `i`, through the basis of `X`), which is semisimple by `sumSimple_rect`: `V` is
absolutely irreducible on `D_i`, which acts trivially on `Y`, and `K_i ⊗_L Y` is a sum of copies
of `Y`, which is semisimple over `F_p` (`sumSimple_natZ_basic`, `sumSimple_natZ_map`). This fills in
the step that `family:odd-image` leaves implicit ("the remaining simple types give separate
semisimple algebra factors"); the averaging over `K_iˣ` (`exists_complK`) replaces the
separability argument proposed in the earlier Lean classification text. No citation is used.
-/

namespace GroupIso.W5HomRange

open Matrix GroupIso.Classical GroupIso.Classical.W4OddR

section Decomp

variable {D W V : Type*} [Group D] [AddCommGroup W] [AddCommGroup V]

/-- A decomposition without copies of `M` is a sum of simples. -/
theorem sumSimple_of_hasDecomp_false {ρ : Representation ℤ D W} {ρM : Representation ℤ D V}
    {M : AddSubgroup V} (h : HasDecomp ρ ρM M False) : SumSimple ρ ⊤ := by
  obtain ⟨ι, _, S, R, -, -, -, -, hsup, hss, hdiv, -⟩ := h
  have : IsEmpty ι := ⟨fun j => hdiv ⟨j⟩⟩
  rw [iSup_of_empty, sup_bot_eq] at hsup
  rwa [hsup] at hss

end Decomp

section Nat

variable {L K : Type} [Field L] [Field K] {D : Type*} [Group D] {b : ℕ}

/-- Extension of scalars `K ⊗_L Y` of a semisimple module `Y = L^b` is semisimple over `F_p`: it is
the sum of the images `κ · e(Y)`, `κ ∈ Kˣ`, each isomorphic to `Y`. -/
theorem sumSimple_natZ_map (ρ : D →* GL (Fin b) L) (e : L →+* K) (h : SumSimple (natZ ρ) ⊤) :
    SumSimple (natZ ((Matrix.GeneralLinearGroup.map e).comp ρ)) ⊤ := by
  classical
  let f : Kˣ → ((Fin b → L) →+ (Fin b → K)) := fun u =>
    { toFun := fun y => (u : K) • (e ∘ y)
      map_zero' := by funext l; simp
      map_add' := fun y y' => by funext l; simp [mul_add] }
  have hf : ∀ u y, f u y = (u : K) • (e ∘ y) := fun _ _ => rfl
  have hinj : ∀ u, Function.Injective (f u) := fun u y y' hyy' => by
    funext l
    have := congrFun hyy' l
    simp only [hf, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this
    exact e.injective (mul_left_cancel₀ u.ne_zero this)
  have heq : ∀ u g y, f u (natZ ρ g y) =
      natZ ((Matrix.GeneralLinearGroup.map e).comp ρ) g (f u y) := by
    intro u g y
    rw [natZ_apply, natZ_apply, hf, hf, Matrix.mulVec_smul]
    congr 1
    funext l
    simp [RingHom.map_mulVec]
  have hall : ∀ u, SumSimple (natZ ((Matrix.GeneralLinearGroup.map e).comp ρ))
      ((⊤ : AddSubgroup (Fin b → L)).map (f u)) := fun u =>
    sumSimple_map (f u) (hinj u) (heq u) h
  have htop : (⨆ u, (⊤ : AddSubgroup (Fin b → L)).map (f u)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ l, x l • (e ∘ Pi.single l (1 : L)) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx]
    refine sum_mem fun l _ => ?_
    by_cases h0 : x l = 0
    · rw [h0, zero_smul]
      exact zero_mem _
    · refine AddSubgroup.mem_iSup_of_mem (Units.mk0 (x l) h0) ⟨Pi.single l 1, trivial, ?_⟩
      rw [hf, Units.val_mk0]
  rw [← htop]
  exact sumSimple_iSup hall

end Nat

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)

/-- **A basic module is semisimple over `F_p`**: its natural module `V_d^{[r]}` is irreducible over
the field of its factor (`clForm_twistDual_irr_cent`), hence a sum of simple `F_p`-modules
(`sumSimple_of_irred`), and the basis transports this to `L^b`. -/
theorem sumSimple_natZ_basic (hF : ClProd.Stable Fs) {i : Fin t} {L : Type} [Field L] [Fintype L]
    {b : ℕ} {ρ : ClProd Fs →* GL (Fin b) L} (h : IsBasicOf Fs i ρ) : SumSimple (natZ ρ) ⊤ := by
  obtain ⟨e, r, d, B, hinj, hcard, heq⟩ := basic_mat Fs h
  have hirr := (clForm_twistDual_irr_cent (p := p) (Fs i).form (hF i).1
    (by have := (hF i).2.1; omega) (le_refl 4 |>.trans (by norm_num : 4 ≤ 32)) (hF i).2.2 r d).1
  have hnat : SumSimple (natZ (Cited.clBasicHom p (Fs i).form r d)) ⊤ := by
    have := sumSimple_of_irred (K := (Fs i).K) (natZ (Cited.clBasicHom p (Fs i).form r d))
      (fun g c v => by simp [Matrix.mulVec_smul]) ⊤ (fun _ _ _ => Submodule.mem_top)
      (fun U' _ hU' => hirr U' fun g v hv => hU' g v hv)
    simpa using this
  let f : (Fin b → L) →+ (Fin (Fs i).n → (Fs i).K) :=
    { toFun := fun y => B *ᵥ (e ∘ y)
      map_zero' := by
        have : (e ∘ (0 : Fin b → L)) = 0 := by funext k; simp
        rw [this, Matrix.mulVec_zero]
      map_add' := fun y y' => by
        have : (e ∘ (y + y')) = (e ∘ y) + (e ∘ y') := by funext k; simp
        rw [this, Matrix.mulVec_add] }
  have hf : ∀ y, f y = B *ᵥ (e ∘ y) := fun _ => rfl
  refine sumSimple_comap (projI Fs i) (projI_surj Fs i) f (isInv_top _) (fun y _ hy => hinj y hy)
    ?_ ?_ hnat
  · rw [eq_top_iff]
    intro w _
    obtain ⟨c, hc⟩ := surj_of_inj_card e B hinj hcard w
    exact ⟨c, trivial, hc⟩
  · intro g y _
    rw [hf, hf, natZ_apply, natZ_apply]
    have e1 : (e ∘ ((ρ g : Matrix (Fin b) (Fin b) L) *ᵥ y)) =
        ((ρ g : Matrix (Fin b) (Fin b) L).map e) *ᵥ (e ∘ y) := by
      funext k
      rw [Function.comp_apply, RingHom.map_mulVec]
    rw [e1, Matrix.mulVec_mulVec, heq g, ← Matrix.mulVec_mulVec]
    rfl

/-- **Two basic modules of distinct factors** (`family:odd-image`): `X ⊗ Y` is a sum of simple
invariant subgroups. -/
theorem sumSimple_rectZ_cross (hF : ClProd.Stable Fs) {i i' : Fin t} (hii' : i ≠ i') {L : Type}
    [Field L] [Fintype L] {a b : ℕ} (ρX : ClProd Fs →* GL (Fin a) L)
    (ρY : ClProd Fs →* GL (Fin b) L) (hX : IsBasicOf Fs i ρX) (hY : IsBasicOf Fs i' ρY) :
    SumSimple (rectZ ρX ρY) ⊤ := by
  obtain ⟨e, r, d, B, hinj, hcard, heq⟩ := basic_mat Fs hX
  set G : ClProd Fs →* GL (Fin (Fs i).n) (Fs i).K :=
    (twistDualHom p (Fs i).n r d).comp (ClProd.nat Fs i) with hG
  set N : ClProd Fs →* GL (Fin b) (Fs i).K := (Matrix.GeneralLinearGroup.map e).comp ρY with hN
  have hNval : ∀ g, (N g : Matrix (Fin b) (Fin b) (Fs i).K) =
      (ρY g : Matrix (Fin b) (Fin b) L).map e := fun _ => rfl
  have hYloc : ∀ g : ClProd Fs, g i' = 1 → ρY g = 1 := fun g hg => by
    rw [basic_eq_of_eval Fs hY (g' := 1) (by rw [hg]; rfl), map_one]
  have hNs : ∀ x : (Fs i).form.derived, N (Pi.mulSingle i x) = 1 := fun x => by
    rw [hN, MonoidHom.comp_apply, hYloc _ (Pi.mulSingle_eq_of_ne hii'.symm x), map_one]
  have hGs : ∀ x : (Fs i).form.derived,
      (G (Pi.mulSingle i x) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) =
      ((twistDualHom p (Fs i).n r d (x : GL (Fin (Fs i).n) (Fs i).K) : GL (Fin (Fs i).n) (Fs i).K) :
        Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) := fun x => by
    rw [hG, MonoidHom.comp_apply]
    congr 3
    simp [ClProd.nat]
  obtain ⟨hI, hC⟩ := clForm_twistDual_irr_cent (p := p) (Fs i).form (hF i).1
    (by have := (hF i).2.1; omega) (le_refl 4 |>.trans (by norm_num : 4 ≤ 32)) (hF i).2.2 r d
  have hrect : SumSimple (rectZ G N) ⊤ := by
    refine sumSimple_rect G N (fun U hU => hI U fun x v hv => ?_) (fun C hCG => hC C fun x => ?_)
      (ss_of_sumSimple (sumSimple_natZ_map ρY e (sumSimple_natZ_basic Fs hF hY)))
    · change (twistDualHom p (Fs i).n r d (x : GL (Fin (Fs i).n) (Fs i).K) :
        Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) *ᵥ v ∈ U
      rw [← hGs]; exact hU _ (hNs x) v hv
    · change (twistDualHom p (Fs i).n r d (x : GL (Fin (Fs i).n) (Fs i).K) :
        Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) * C =
        C * (twistDualHom p (Fs i).n r d (x : GL (Fin (Fs i).n) (Fs i).K) :
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)
      rw [← hGs]; exact hCG _ (hNs x)
  -- the basis of `X` identifies `Mat(a × b, L)` with `Mat(n × b, K_i)`
  let Ψ : Matrix (Fin a) (Fin b) L →+ Matrix (Fin (Fs i).n) (Fin b) (Fs i).K :=
    { toFun := fun A => B * A.map e
      map_zero' := by simp
      map_add' := fun A A' => by rw [Matrix.map_add _ (map_add e), Matrix.mul_add] }
  have hΨ : ∀ A, Ψ A = B * A.map e := fun _ => rfl
  have hcolΨ : ∀ A l, (fun j => Ψ A j l) = B *ᵥ (e ∘ fun k => A k l) := fun A l => by
    funext j
    simp [hΨ, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine sumSimple_comap id Function.surjective_id Ψ (isInv_top _) (fun A _ hA => ?_) ?_ ?_ hrect
  · ext k l
    have := hinj (fun k => A k l) (by rw [← hcolΨ, hA]; rfl)
    exact congrFun this k
  · rw [eq_top_iff]
    intro C _
    choose c hc using fun l => surj_of_inj_card e B hinj hcard fun j => C j l
    refine ⟨Matrix.of fun k l => c l k, trivial, ?_⟩
    ext j l
    rw [hΨ, ← congrFun (hc l) j]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · intro g A _
    rw [hΨ, hΨ, rectZ_apply, rectZ_apply, id, hNval, Matrix.map_mul, Matrix.map_mul,
      Matrix.transpose_map]
    calc B * ((ρX g : Matrix (Fin a) (Fin a) L).map e * A.map e *
          ((ρY g : Matrix (Fin b) (Fin b) L)ᵀ).map e)
        = (B * (ρX g : Matrix (Fin a) (Fin a) L).map e) * A.map e *
            ((ρY g : Matrix (Fin b) (Fin b) L)ᵀ).map e := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [heq g, Matrix.transpose_map]; simp only [hG, Matrix.mul_assoc]; rfl

/-- **`crossFactor_semisimple`, as a sum of simples**: the four cases of trivial and basic
modules. -/
theorem sumSimple_rectZ_of_ne (hF : ClProd.Stable Fs) {i i' : Fin t} (hii' : i ≠ i') {L : Type}
    [Field L] [Fintype L] {a b : ℕ} (ρX : ClProd Fs →* GL (Fin a) L)
    (ρY : ClProd Fs →* GL (Fin b) L) (hX : IsBasicRep Fs ρX) (hY : IsBasicRep Fs ρY)
    (hXi : ∀ g : ClProd Fs, g i = 1 → ρX g = 1) (hYi : ∀ g : ClProd Fs, g i' = 1 → ρY g = 1) :
    SumSimple (rectZ ρX ρY) ⊤ := by
  have hX' : (∀ g, ρX g = 1) ∨ IsBasicOf Fs i ρX := by
    rcases hX with h | ⟨j, hj⟩
    · exact Or.inl h
    · by_cases hji : j = i
      · subst hji; exact Or.inr hj
      · exact Or.inl (trivial_of_basic_ne Fs hji hj hXi)
  have hY' : (∀ g, ρY g = 1) ∨ IsBasicOf Fs i' ρY := by
    rcases hY with h | ⟨j, hj⟩
    · exact Or.inl h
    · by_cases hji : j = i'
      · subst hji; exact Or.inr hj
      · exact Or.inl (trivial_of_basic_ne Fs hji hj hYi)
  rcases hX' with hX' | hX' <;> rcases hY' with hY' | hY'
  · obtain ⟨q, hq⟩ := CharP.exists L
    have := Fact.mk (CharP.char_is_prime L q)
    refine sumSimple_of_trivial (p := q) (fun x => ?_) _ fun g x => ?_
    · ext k l
      simp [nsmul_eq_mul, CharP.cast_eq_zero]
    · simp [hX', hY']
  · exact sumSimple_of_hasDecomp_false
      (decomp_basic_triv (ρM := natZ ρY) (M := ⊤) (div := False) Fs hF i' ρY ρX hY' hX').rect_transpose
  · exact sumSimple_of_hasDecomp_false
      (decomp_basic_triv (ρM := natZ ρX) (M := ⊤) (div := False) Fs hF i ρX ρY hX' hY')
  · exact sumSimple_rectZ_cross Fs hF hii' ρX ρY hX' hY'

end GroupIso.W5HomRange
