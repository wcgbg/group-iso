import GroupIso.Classical.Alg.Cogen.W5.CrossSep
import GroupIso.Classical.W4OddR.Assemble

/-!
# Products of basic modules of distinct factors: the proof

The proof of `W4OddR.crossFactor_semisimple` (`family:odd-image`), namespace
`GroupIso.Classical.W5Cogen`: `crossFactor_ss`. The tensor product `X ⊗ Y = Mat(a × b, L)` of
basic modules of two distinct factors `i ≠ i'` carries the commuting actions `α : A ↦ ρ_X(g) A`
and `β : A ↦ A ρ_Y(g)ᵀ`, and every invariant subgroup is invariant under each, because `ρ_X` only
sees the coordinate `g_i` and `ρ_Y` only `g_{i'}`. Each action is semisimple: `b` (or `a`) copies
of a basic module, which is trivial or the restriction of scalars of an irreducible natural,
dual or twisted module (`sumSimple_rect_basic`, as `W4OddR.decomp_basic_triv`). Commuting
semisimple actions are jointly semisimple over a finite field (`splits_of_commuting`).
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.Classical.W4OddR

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)

/-- **A basic module, tensored with a trivial module, is semisimple**: `A ↦ ρ_X(g) A` on
`Mat(a × b, L)` is `b` copies of `X`, a trivial module or the restriction of scalars of an
irreducible natural, dual or twisted module (`clForm_twistDual_irr_cent`). -/
theorem sumSimple_rect_basic (hF : ClProd.Stable Fs) {L : Type} [Field L] [Fintype L] {a b : ℕ}
    (ρX : ClProd Fs →* GL (Fin a) L) (hX : IsBasicRep Fs ρX) :
    SumSimple (rectZ ρX (1 : ClProd Fs →* GL (Fin b) L)) ⊤ := by
  rcases (isBasicRep_iff Fs ρX).1 hX with ht | ⟨i, hXi⟩
  · obtain ⟨q, hq⟩ := CharP.exists L
    have := Fact.mk (CharP.char_is_prime L q)
    refine sumSimple_of_trivial (p := q) (fun x => ?_) _ fun g x => ?_
    · ext k l
      simp [nsmul_eq_mul, CharP.cast_eq_zero]
    · simp [ht]
  obtain ⟨e, r, d, B, hinj, hcard, heq⟩ := basic_mat Fs hXi
  have hirr := (clForm_twistDual_irr_cent (p := p) (Fs i).form (hF i).1
    (by have := (hF i).2.1; omega) (le_refl 4 |>.trans (by norm_num : 4 ≤ 32)) (hF i).2.2 r d).1
  have hnat : SumSimple (natZ (Cited.clBasicHom p (Fs i).form r d)) ⊤ := by
    have := sumSimple_of_irred (K := (Fs i).K) (natZ (Cited.clBasicHom p (Fs i).form r d))
      (fun g c v => by simp [Matrix.mulVec_smul]) ⊤ (fun _ _ _ => Submodule.mem_top)
      (fun U' _ hU' => hirr U' fun g v hv => hU' g v hv)
    simpa using this
  let f : Fin b → (Matrix (Fin a) (Fin b) L →+ (Fin (Fs i).n → (Fs i).K)) := fun l =>
    { toFun := fun A => B *ᵥ (e ∘ fun k => A k l)
      map_zero' := by
        have : (e ∘ fun k => (0 : Matrix (Fin a) (Fin b) L) k l) = 0 := by funext k; simp
        rw [this, Matrix.mulVec_zero]
      map_add' := fun A A' => by
        have : (e ∘ fun k => (A + A') k l) = (e ∘ fun k => A k l) + (e ∘ fun k => A' k l) := by
          funext k; simp
        rw [this, Matrix.mulVec_add] }
  have hf_apply : ∀ l A, f l A = B *ᵥ (e ∘ fun k => A k l) := fun _ _ => rfl
  have hcol : ∀ l : Fin b, SumSimple (rectZ ρX (1 : ClProd Fs →* GL (Fin b) L))
      (colE (a := a) l).range := by
    intro l
    refine sumSimple_comap (projI Fs i) (projI_surj Fs i) (f l) ?_ ?_ ?_ ?_ hnat
    · rintro g _ ⟨v, rfl⟩
      refine ⟨(ρX g : Matrix (Fin a) (Fin a) L) *ᵥ v, ?_⟩
      simp [mul_colE]
    · rintro _ ⟨v, rfl⟩ h0
      have : (e ∘ fun k => colE l v k l) = e ∘ v := by funext k; simp [colE_apply]
      rw [hf_apply, this] at h0
      rw [hinj v h0, map_zero]
    · rw [eq_top_iff]
      intro w _
      obtain ⟨c, hc⟩ := surj_of_inj_card e B hinj hcard w
      refine ⟨colE l c, ⟨c, rfl⟩, ?_⟩
      have : (e ∘ fun k => colE l c k l) = e ∘ c := by funext k; simp [colE_apply]
      rw [hf_apply, this, hc]
    · intro g x _
      rw [hf_apply, hf_apply, rectZ_apply, MonoidHom.one_apply, Units.val_one,
        Matrix.transpose_one, Matrix.mul_one]
      have e1 : (e ∘ fun k => ((ρX g : Matrix (Fin a) (Fin a) L) * x) k l) =
          ((ρX g : Matrix (Fin a) (Fin a) L).map e) *ᵥ (e ∘ fun k => x k l) := by
        funext k
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, map_sum]
      rw [e1, Matrix.mulVec_mulVec, heq g, ← Matrix.mulVec_mulVec]
      rfl
  have htop : (⨆ l : Fin b, (colE (a := a) (L := L) l).range) = ⊤ := by
    rw [eq_top_iff]
    intro A _
    have : A = ∑ l, colE l (fun k => A k l) := by
      ext k l'
      simp [colE_apply]
    rw [this]
    exact sum_mem fun l _ => AddSubgroup.mem_iSup_of_mem l ⟨_, rfl⟩
  rw [← htop]
  exact sumSimple_iSup hcol

/-- **Products of basic modules of distinct factors are semisimple** (`family:odd-image`): the statement of `W4OddR.crossFactor_semisimple` (without the hypothesis `p ≠ 2`,
which is not needed). -/
theorem crossFactor_ss (hF : ClProd.Stable Fs) {i i' : Fin t} (hii' : i ≠ i') (L : Type)
    [Field L] [Fintype L] (a b : ℕ) (ρX : ClProd Fs →* GL (Fin a) L)
    (ρY : ClProd Fs →* GL (Fin b) L) (hX : IsBasicRep Fs ρX) (hY : IsBasicRep Fs ρY)
    (hXi : ∀ g : ClProd Fs, g i = 1 → ρX g = 1) (hYi : ∀ g : ClProd Fs, g i' = 1 → ρY g = 1) :
    IsSemisimpleAdd (twoSidedRep (s := 1) (L := fun _ => L) (a := fun _ => a) (b := fun _ => b)
      (fun _ => ρX) (fun _ => ρY)) ⊤ := by
  obtain ⟨q, hq⟩ := CharP.exists L
  have := Fact.mk (CharP.char_is_prime L q)
  let α := twoSidedRep (s := 1) (L := fun _ => L) (a := fun _ => a) (b := fun _ => b)
    (fun _ => ρX) (fun _ => (1 : ClProd Fs →* GL (Fin b) L))
  let β := twoSidedRep (s := 1) (L := fun _ => L) (a := fun _ => a) (b := fun _ => b)
    (fun _ => (1 : ClProd Fs →* GL (Fin a) L)) (fun _ => ρY)
  let e₀ : (Fin 1 → Matrix (Fin a) (Fin b) L) →+ Matrix (Fin a) (Fin b) L :=
    Pi.evalAddMonoidHom (fun _ : Fin 1 => Matrix (Fin a) (Fin b) L) 0
  have he₀ : ∀ x : Fin 1 → Matrix (Fin a) (Fin b) L, e₀ x = 0 → x = 0 := fun x hx => by
    funext j
    rw [Subsingleton.elim j 0]
    exact hx
  have hα : IsSemisimpleAdd α ⊤ := by
    refine ss_of_sumSimple (sumSimple_comap id Function.surjective_id e₀ (isInv_top _)
      (fun x _ => he₀ x) ?_ (fun g x _ => rfl) (sumSimple_rect_basic Fs hF ρX hX))
    rw [eq_top_iff]
    intro A _
    exact ⟨fun _ => A, AddSubgroup.mem_top _, rfl⟩
  have hβ : IsSemisimpleAdd β ⊤ := by
    let eT : (Fin 1 → Matrix (Fin a) (Fin b) L) →+ Matrix (Fin b) (Fin a) L :=
      (Matrix.transposeAddEquiv (Fin a) (Fin b) L).toAddMonoidHom.comp e₀
    refine ss_of_sumSimple (sumSimple_comap id Function.surjective_id eT (isInv_top _)
      (fun x _ hx => he₀ x (by simpa [eT] using hx)) ?_ (fun g x _ => ?_)
      (sumSimple_rect_basic Fs hF ρY hY (b := a)))
    · rw [eq_top_iff]
      intro A _
      exact ⟨fun _ => Aᵀ, AddSubgroup.mem_top _, by simp [eT, e₀]⟩
    · simp [eT, e₀, β, Matrix.transpose_mul]
  have hW : ∀ w : Fin 1 → Matrix (Fin a) (Fin b) L, q • w = 0 := fun w => by
    funext j
    ext k l
    simp [nsmul_eq_mul, CharP.cast_eq_zero]
  have hαβ : ∀ g h w, β h (α g w) = α g (β h w) := fun g h w => by
    funext j
    simp [α, β, Matrix.mul_assoc]
  -- the actions of `g` through its coordinates `i` and `i'`
  have hXs : ∀ g : ClProd Fs, ρX (Pi.mulSingle i (g i)) = ρX g := fun g => by
    have h1 : ρX ((Pi.mulSingle i (g i))⁻¹ * g) = 1 := hXi _ (by simp)
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1
  have hYs : ∀ g : ClProd Fs, ρY (Pi.mulSingle i' (g i')) = ρY g := fun g => by
    have h1 : ρY ((Pi.mulSingle i' (g i'))⁻¹ * g) = 1 := hYi _ (by simp)
    rw [map_mul, map_inv, inv_mul_eq_one] at h1
    exact h1
  have hYX : ∀ g : ClProd Fs, ρY (Pi.mulSingle i (g i)) = 1 := fun g =>
    hYi _ (Pi.mulSingle_eq_of_ne (Ne.symm hii') _)
  have hXY : ∀ g : ClProd Fs, ρX (Pi.mulSingle i' (g i')) = 1 := fun g =>
    hXi _ (Pi.mulSingle_eq_of_ne hii' _)
  intro X _ hXinv
  have hXα : IsInv α X := fun g x hx => by
    have := hXinv (Pi.mulSingle i (g i)) x hx
    convert this using 1
    funext j
    simp [α, hXs, hYX]
  have hXβ : IsInv β X := fun g x hx => by
    have := hXinv (Pi.mulSingle i' (g i')) x hx
    convert this using 1
    funext j
    simp [β, hYs, hXY]
  obtain ⟨C, hCα, hCβ, hC1, hC2⟩ := splits_of_commuting hW α β hαβ hα hβ X hXα hXβ
  refine ⟨C, fun g c hc => ?_, le_top, hC1, hC2⟩
  have := hCα g _ (hCβ g c hc)
  convert this using 1
  funext j
  simp [α, β, Matrix.mul_assoc]

end GroupIso.Classical.W5Cogen
