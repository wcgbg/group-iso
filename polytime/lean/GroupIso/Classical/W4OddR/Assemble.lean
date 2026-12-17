import GroupIso.Classical.W4OddR.PairComp
import GroupIso.Classical.W4OddR.NatIrred

/-!
# Same-factor products of two basic modules

The proof of `GroupIso.Classical.odd_image_sameFactor` (`family:odd-image`), namespace
`GroupIso.Classical.W4OddR`: `sameFactorDecomp_of`. A product `X ⊗ Y` (in its tensor basis
`Mat(a × b, L)`, `rectZ`) of two basic modules of the factor `i` is

* trivial when both are trivial (a basic module of another factor that is trivial on the kernel of
  the projection to `D_i` is trivial, `trivial_of_basic_ne`): semisimple;
* `a` (or `b`) copies of the absolutely irreducible natural module `V_d^{[r]}` when one factor is
  trivial (`decomp_basic_triv`, from `clForm_twistDual_irr_cent`);
* otherwise, after normalizing the two embeddings `L → K_i` (`exists_frob_eq`), the restriction of
  scalars `exists_restrict` identifies it with `⊕_{j < m} V_{d₁}^{[r₁]} ⊗ V_{d₂}^{[r₂ + k j]}`
  (`|L| = p^k`, `m = [K_i : L]`), and each summand decomposes by `comp_decomp`
  (`decomp_basic_basic`).
-/

namespace GroupIso.Classical.W4OddR

open Matrix

section Rect

variable {D : Type*} [Group D] {L : Type*} [Field L] {a b : ℕ}

/-- The tensor product `A ↦ ρ_X(g) A ρ_Y(g)ᵀ` on `Mat(a × b, L)`, over `ℤ`. -/
noncomputable def rectZ (ρX : D →* GL (Fin a) L) (ρY : D →* GL (Fin b) L) :
    Representation ℤ D (Matrix (Fin a) (Fin b) L) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun X => ((ρX g : GL (Fin a) L) : Matrix (Fin a) (Fin a) L) * X *
        ((ρY g : GL (Fin b) L) : Matrix (Fin b) (Fin b) L)ᵀ
      map_zero' := by simp
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  map_one' := by ext X : 1; simp
  map_mul' g h := by ext X : 1; simp [Matrix.mul_assoc, Matrix.transpose_mul]

@[simp] theorem rectZ_apply (ρX : D →* GL (Fin a) L) (ρY : D →* GL (Fin b) L) (g : D)
    (X : Matrix (Fin a) (Fin b) L) :
    rectZ ρX ρY g X = ((ρX g : GL (Fin a) L) : Matrix (Fin a) (Fin a) L) * X *
      ((ρY g : GL (Fin b) L) : Matrix (Fin b) (Fin b) L)ᵀ := rfl

/-- The natural action `v ↦ G(h) v` on `K^n`, over `ℤ`. -/
noncomputable def natZ {H : Type*} [Group H] {K : Type*} [Field K] {n : ℕ}
    (G : H →* GL (Fin n) K) : Representation ℤ H (Fin n → K) where
  toFun h := AddMonoidHom.toIntLinearMap
    { toFun := fun v => ((G h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v
      map_zero' := by simp
      map_add' := fun v w => by simp [Matrix.mulVec_add] }
  map_one' := LinearMap.ext fun v => by simp
  map_mul' g h := LinearMap.ext fun v => by simp [Matrix.mulVec_mulVec]

@[simp] theorem natZ_apply {H : Type*} [Group H] {K : Type*} [Field K] {n : ℕ}
    (G : H →* GL (Fin n) K) (h : H) (v : Fin n → K) :
    natZ G h v = ((G h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v := rfl

variable {V : Type*} [AddCommGroup V] {ρM : Representation ℤ D V} {M : AddSubgroup V}
  {div : Prop}

/-- Transport along the transpose: `X ⊗ Y ≅ Y ⊗ X`. -/
theorem HasDecomp.rect_transpose {ρX : D →* GL (Fin a) L} {ρY : D →* GL (Fin b) L}
    (h : HasDecomp (rectZ ρY ρX) ρM M div) : HasDecomp (rectZ ρX ρY) ρM M div := by
  refine h.comap (Matrix.transposeAddEquiv (Fin a) (Fin b) L) fun g X => ?_
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

end Rect

variable {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p)

/-- **The matrix of a basic module**: columns `B_k = b_k` of the `L`-basis, so that
`Σ_k c_k b_k = B (e ∘ c)`, `B` is injective on `e`-images, `|K|^n = |L|^a`, and
`B ρ(g)^e = G(g) B` with `G = V_d^{[r]}`. -/
theorem basic_mat {i : Fin t} {L : Type} [Field L] [Fintype L] {a : ℕ}
    {ρ : ClProd Fs →* GL (Fin a) L} (h : IsBasicOf Fs i ρ) :
    ∃ (e : L →+* (Fs i).K) (r : ℕ) (d : Bool) (B : Matrix (Fin (Fs i).n) (Fin a) (Fs i).K),
      (∀ c : Fin a → L, B *ᵥ (e ∘ c) = 0 → c = 0) ∧
      Fintype.card (Fs i).K ^ (Fs i).n = Fintype.card L ^ a ∧
      ∀ g, B * (ρ g : Matrix (Fin a) (Fin a) L).map e =
        ((twistDualHom p (Fs i).n r d (ClProd.nat Fs i g) : GL (Fin (Fs i).n) (Fs i).K) :
          Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) * B := by
  obtain ⟨e, r, d, hb⟩ := h
  let _ : Module L (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
  obtain ⟨b, hb⟩ := hb
  let B : Matrix (Fin (Fs i).n) (Fin a) (Fs i).K := Matrix.of fun u k => b k u
  have hsum : ∀ c : Fin a → L, (∑ k, c k • b k) = B *ᵥ (e ∘ c) := fun c => by
    funext u
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, B, Matrix.of_apply,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    change e (c k) * b k u = _
    ring
  refine ⟨e, r, d, B, fun c hc => ?_, ?_, fun g => ?_⟩
  · rw [← hsum] at hc
    funext k
    exact Fintype.linearIndependent_iff.1 b.linearIndependent c hc k
  · rw [← Fintype.card_fin a, ← Module.card_fintype b, Fintype.card_fun, Fintype.card_fin]
  · refine Matrix.ext_of_mulVec_single fun k => ?_
    have h1 := hb g (Pi.single k 1)
    rw [hsum, hsum] at h1
    have e1 : (e ∘ Pi.single k (1 : L)) = Pi.single k 1 := by
      funext k'
      by_cases hk : k' = k
      · subst hk; simp
      · simp [hk]
    have e2 : (e ∘ ((ρ g : Matrix (Fin a) (Fin a) L) *ᵥ Pi.single k 1)) =
        ((ρ g : Matrix (Fin a) (Fin a) L).map e) *ᵥ Pi.single k 1 := by
      funext k'
      rw [Function.comp_apply, RingHom.map_mulVec, e1]
    rw [e2, e1] at h1
    rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec]

/-- A basic module is determined by the coordinate of its factor. -/
theorem basic_eq_of_eval {j : Fin t} {L : Type} [Field L] [Fintype L] {a : ℕ}
    {ρ : ClProd Fs →* GL (Fin a) L} (h : IsBasicOf Fs j ρ) {g g' : ClProd Fs} (hg : g j = g' j) :
    ρ g = ρ g' := by
  obtain ⟨e, r, d, B, hinj, -, heq⟩ := basic_mat Fs h
  have hnat : ClProd.nat Fs j g = ClProd.nat Fs j g' := by
    simp [ClProd.nat, hg]
  have hm : (ρ g : Matrix (Fin a) (Fin a) L).map e = (ρ g' : Matrix (Fin a) (Fin a) L).map e := by
    ext k l
    have h1 := congrArg (fun X => X *ᵥ Pi.single l 1) ((heq g).trans (hnat ▸ (heq g').symm))
    simp only [Matrix.mulVec_single_one] at h1
    have h2 := hinj (fun k => (ρ g : Matrix (Fin a) (Fin a) L) k l -
      (ρ g' : Matrix (Fin a) (Fin a) L) k l) (by
        have : (e ∘ fun k => (ρ g : Matrix (Fin a) (Fin a) L) k l -
            (ρ g' : Matrix (Fin a) (Fin a) L) k l) =
            ((ρ g : Matrix (Fin a) (Fin a) L).map e).col l -
              ((ρ g' : Matrix (Fin a) (Fin a) L).map e).col l := by
          funext k; simp
        rw [this, Matrix.mulVec_sub, sub_eq_zero]
        exact h1)
    have := congrFun h2 k
    simp only [Pi.zero_apply, sub_eq_zero] at this
    simp [this]
  exact Units.ext (Matrix.map_injective e.injective hm)

/-- **A basic module of another factor, trivial on the kernel of the projection to `D_i`, is
trivial.** -/
theorem trivial_of_basic_ne {i j : Fin t} (hij : j ≠ i) {L : Type} [Field L] [Fintype L] {a : ℕ}
    {ρ : ClProd Fs →* GL (Fin a) L} (h : IsBasicOf Fs j ρ) (htr : ∀ g : ClProd Fs, g i = 1 → ρ g = 1)
    (g : ClProd Fs) : ρ g = 1 := by
  rw [basic_eq_of_eval Fs h (g' := Pi.mulSingle j (g j)) (by simp)]
  exact htr _ (Pi.mulSingle_eq_of_ne (Ne.symm hij) _)

/-- The projection `D → D_i`. -/
abbrev projI (i : Fin t) : ClProd Fs →* (Fs i).form.derived :=
  Pi.evalMonoidHom (fun j => (Fs j).form.derived) i

omit [Fact p.Prime] in
theorem projI_surj (i : Fin t) : Function.Surjective (projI Fs i) := fun h =>
  ⟨Pi.mulSingle i h, by simp⟩

section Cases

variable {V : Type*} [AddCommGroup V] {ρM : Representation ℤ (ClProd Fs) V} {M : AddSubgroup V}
  {div : Prop}

omit [Fact p.Prime] in
/-- **Both factors trivial**: a trivial module is semisimple. -/
theorem decomp_triv_triv {L : Type} [Field L] [Fintype L] {a b : ℕ}
    (ρX : ClProd Fs →* GL (Fin a) L) (ρY : ClProd Fs →* GL (Fin b) L) (hX : ∀ g, ρX g = 1)
    (hY : ∀ g, ρY g = 1) : HasDecomp (rectZ ρX ρY) ρM M div := by
  obtain ⟨q, hq⟩ := CharP.exists L
  have hqp : q.Prime := CharP.char_is_prime L q
  have := Fact.mk hqp
  refine hasDecomp_of_sumSimple _ _ _ (sumSimple_of_trivial (p := q) (fun x => ?_) _ fun g x => ?_)
  · ext k l
    simp [nsmul_eq_mul, CharP.cast_eq_zero]
  · simp [hX, hY]

/-- The column embedding `v ↦ (v in column l)`. -/
def colE {L : Type} [Field L] {a b : ℕ} (l : Fin b) : (Fin a → L) →+ Matrix (Fin a) (Fin b) L where
  toFun v := Matrix.of fun k l' => if l' = l then v k else 0
  map_zero' := by ext k l'; simp
  map_add' v w := by ext k l'; simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]; split_ifs <;> simp

theorem colE_apply {L : Type} [Field L] {a b : ℕ} (l : Fin b) (v : Fin a → L) (k : Fin a)
    (l' : Fin b) : colE l v k l' = if l' = l then v k else 0 := rfl

theorem mul_colE {L : Type} [Field L] {a b : ℕ} (l : Fin b) (X : Matrix (Fin a) (Fin a) L)
    (v : Fin a → L) : X * colE l v = colE l (X *ᵥ v) := by
  ext k l'
  simp only [Matrix.mul_apply, colE_apply, Matrix.mulVec, dotProduct]
  split_ifs <;> simp

/-- **One basic and one trivial factor**: `a`-dimensional copies of the irreducible natural
module `V_d^{[r]}` (`family:odd-image`; the natural modules are absolutely irreducible, as
`thm:large-component` says). -/
theorem decomp_basic_triv (hF : ClProd.Stable Fs) (i : Fin t) {L : Type} [Field L] [Fintype L]
    {a b : ℕ} (ρX : ClProd Fs →* GL (Fin a) L) (ρY : ClProd Fs →* GL (Fin b) L)
    (hX : IsBasicOf Fs i ρX) (hY : ∀ g, ρY g = 1) : HasDecomp (rectZ ρX ρY) ρM M div := by
  obtain ⟨e, r, d, B, hinj, hcard, heq⟩ := basic_mat Fs hX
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
  have hcol : ∀ l : Fin b, SumSimple (rectZ ρX ρY) (colE (a := a) l).range := by
    intro l
    refine sumSimple_comap (projI Fs i) (projI_surj Fs i) (f l) ?_ ?_ ?_ ?_ hnat
    · rintro g _ ⟨v, rfl⟩
      refine ⟨(ρX g : Matrix (Fin a) (Fin a) L) *ᵥ v, ?_⟩
      simp [hY, mul_colE]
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
      rw [hf_apply, hf_apply, rectZ_apply, hY, Units.val_one, Matrix.transpose_one, Matrix.mul_one]
      have e1 : (e ∘ fun k => ((ρX g : Matrix (Fin a) (Fin a) L) * x) k l) =
          ((ρX g : Matrix (Fin a) (Fin a) L).map e) *ᵥ (e ∘ fun k => x k l) := by
        funext k
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, map_sum]
      rw [e1, Matrix.mulVec_mulVec, heq g, ← Matrix.mulVec_mulVec]
      rfl
  refine hasDecomp_of_sumSimple _ _ _ ?_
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

end Cases

/-- **Two basic modules of the factor `i`** (`family:odd-image`): restriction of scalars
(`exists_restrict`, after normalizing the embeddings with `exists_frob_eq`) splits `X ⊗ Y` into
`⊕_{j < m} V_{d_X}^{[r_X]} ⊗ V_{d_Y}^{[r_Y + s + k j]}`, each decomposed by `comp_decomp`. -/
theorem decomp_basic_basic (hp : p ≠ 2) (hF : ClProd.Stable Fs) (i : Fin t)
    (hf : OddFactorFacts p (Fs i).form) (hc : ChainProps (Fs i).form (p ∣ (Fs i).n))
    {L : Type} [Field L] [Fintype L] {a b : ℕ} (ρX : ClProd Fs →* GL (Fin a) L)
    (ρY : ClProd Fs →* GL (Fin b) L) (hX : IsBasicOf Fs i ρX) (hY : IsBasicOf Fs i ρY) :
    HasDecomp (rectZ ρX ρY) ((conjRep (Fs i).form).comp (projI Fs i)) (adjM (Fs i).form)
      (p ∣ (Fs i).n) := by
  obtain ⟨eX, rX, dX, BX, hXinj, hXc, hXeq⟩ := basic_mat Fs hX
  obtain ⟨eY, rY, dY, BY, hYinj, hYc, hYeq⟩ := basic_mat Fs hY
  obtain ⟨N', -, hN⟩ := FiniteField.card (Fs i).K p
  set N : ℕ := (N' : ℕ)
  have hN1 : 1 ≤ N := N'.pos
  obtain ⟨j, hj⟩ := exists_frob_eq (p := p) eX eY
  set s := (N - 1) * j
  have hjs : j + s = N * j := by
    obtain ⟨N₀, hN₀⟩ : ∃ N₀, N = N₀ + 1 := ⟨N - 1, by omega⟩
    simp only [s, hN₀, Nat.add_sub_cancel]
    ring
  set φ := iterateFrobenius (Fs i).K p s
  have hφe : ∀ x, φ (eY x) = eX x := fun x => by
    rw [hj, iterateFrobenius_apply', ← pow_mul, ← pow_add, hjs, pow_mul, ← hN,
      FiniteField.pow_card_pow]
  set BY' := BY.map φ
  have hY'inj : ∀ c : Fin b → L, BY' *ᵥ (eX ∘ c) = 0 → c = 0 := by
    intro c hc
    refine hYinj c ?_
    have : BY' *ᵥ (eX ∘ c) = φ ∘ (BY *ᵥ (eY ∘ c)) := by
      funext u
      rw [Function.comp_apply, RingHom.map_mulVec]
      congr 1
      funext k
      simp [hφe]
    rw [this] at hc
    funext u
    exact φ.injective (by simpa using congrFun hc u)
  have hY'eq : ∀ g, BY' * (ρY g : Matrix (Fin b) (Fin b) L).map eX =
      ((twistDualHom p (Fs i).n (rY + s) dY (ClProd.nat Fs i g) : GL (Fin (Fs i).n) (Fs i).K) :
        Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) * BY' := by
    intro g
    have e1 : (ρY g : Matrix (Fin b) (Fin b) L).map eX =
        ((ρY g : Matrix (Fin b) (Fin b) L).map eY).map φ := by
      ext k l; simp [hφe]
    rw [e1, ← twistDual_map_frob, ← Matrix.map_mul, hYeq, Matrix.map_mul]
  obtain ⟨m, ψ, Ξ, hψ, hψe, hΞ⟩ := exists_restrict eX BX BY' hXinj hXc hY'inj hYc
  have : CharP L p := eX.charP eX.injective p
  obtain ⟨k', -, hk⟩ := FiniteField.card L p
  set k : ℕ := (k' : ℕ)
  have hψf : ∀ j' : Fin m, ψ j' = iterateFrobenius (Fs i).K p (k * j') := fun j' => by
    ext x
    rw [hψ, hk, iterateFrobenius_apply', ← pow_mul]
  refine HasDecomp.comap Ξ (ρ' := piRep fun j' : Fin m =>
      compRep p (Fs i).form (projI Fs i) rX dX (rY + s + k * j') dY) (fun g A => ?_)
    (hasDecomp_pi fun j' => comp_decomp hp (Fs i).form (hF i).1 hf hc _ (projI_surj Fs i) _ _ _ _)
  funext j'
  rw [piRep_apply, hΞ, hΞ]
  set GX := ((twistDualHom p (Fs i).n rX dX (ClProd.nat Fs i g) : GL (Fin (Fs i).n) (Fs i).K) :
    Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)
  set GY := ((twistDualHom p (Fs i).n (rY + s) dY (ClProd.nat Fs i g) :
    GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)
  have key2 : BY'.map (ψ j') * (ρY g : Matrix (Fin b) (Fin b) L).map eX =
      GY.map (ψ j') * BY'.map (ψ j') := by
    have : (ρY g : Matrix (Fin b) (Fin b) L).map eX =
        ((ρY g : Matrix (Fin b) (Fin b) L).map eX).map (ψ j') := by
      ext k l; simp [hψe]
    rw [this, ← Matrix.map_mul, hY'eq, Matrix.map_mul]
  have key3 : ((Cited.clBasicHom p (Fs i).form (rY + s + k * j') dY (projI Fs i g) :
      GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) =
      GY.map (ψ j') := by
    rw [hψf, twistDual_map_frob]
    rfl
  have key1 : ((Cited.clBasicHom p (Fs i).form rX dX (projI Fs i g) :
      GL (Fin (Fs i).n) (Fs i).K) : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) = GX := rfl
  rw [pairZ_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, key1, key3, rectZ_apply,
    Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map]
  calc BX * ((ρX g : Matrix (Fin a) (Fin a) L).map eX * A.map eX *
        ((ρY g : Matrix (Fin b) (Fin b) L).map eX)ᵀ) * (BY'.map (ψ j'))ᵀ
      = (BX * (ρX g : Matrix (Fin a) (Fin a) L).map eX) * A.map eX *
          (BY'.map (ψ j') * (ρY g : Matrix (Fin b) (Fin b) L).map eX)ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = GX * BX * A.map eX * (GY.map (ψ j') * BY'.map (ψ j'))ᵀ := by rw [hXeq, key2]
    _ = GX * (BX * A.map eX * (BY'.map (ψ j'))ᵀ) * (GY.map (ψ j'))ᵀ := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]

/-- **`family:odd-image`, same-factor products** (`family:odd-image`). -/
theorem sameFactorDecomp_of (hp : p ≠ 2) (hF : ClProd.Stable Fs) (i : Fin t)
    (hf : OddFactorFacts p (Fs i).form) (hc : ChainProps (Fs i).form (p ∣ (Fs i).n)) :
    SameFactorDecomp Fs i := by
  intro L _ _ a b ρX ρY hX hY htr
  have hX' : (∀ g, ρX g = 1) ∨ IsBasicOf Fs i ρX := by
    rcases hX with h | ⟨j, hj⟩
    · exact Or.inl h
    · by_cases hji : j = i
      · subst hji; exact Or.inr hj
      · exact Or.inl (trivial_of_basic_ne Fs hji hj fun g hg => (htr g hg).1)
  have hY' : (∀ g, ρY g = 1) ∨ IsBasicOf Fs i ρY := by
    rcases hY with h | ⟨j, hj⟩
    · exact Or.inl h
    · by_cases hji : j = i
      · subst hji; exact Or.inr hj
      · exact Or.inl (trivial_of_basic_ne Fs hji hj fun g hg => (htr g hg).2)
  have hD : HasDecomp (rectZ ρX ρY) ((conjRep (Fs i).form).comp (projI Fs i))
      (adjM (Fs i).form) (p ∣ (Fs i).n) := by
    rcases hX' with hX' | hX' <;> rcases hY' with hY' | hY'
    · exact decomp_triv_triv Fs ρX ρY hX' hY'
    · exact (decomp_basic_triv Fs hF i ρY ρX hY' hX').rect_transpose
    · exact decomp_basic_triv Fs hF i ρX ρY hX' hY'
    · exact decomp_basic_basic Fs hp hF i hf hc ρX ρY hX' hY'
  have hD' := hD.comap (AddEquiv.funUnique (Fin 1) (Matrix (Fin a) (Fin b) L))
    (ρ := twoSidedRep (s := 1) (L := fun _ => L) (a := fun _ => a) (b := fun _ => b)
      (fun _ => ρX) (fun _ => ρY)) fun g x => rfl
  exact hD'.toFin

end GroupIso.Classical.W4OddR
