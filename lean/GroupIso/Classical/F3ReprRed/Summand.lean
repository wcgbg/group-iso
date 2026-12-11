import GroupIso.Classical.F3ReprRed.Transport
import GroupIso.Classical.F3ReprRed.SqFull
import GroupIso.Classical.Alg.ModelPres
import GroupIso.MatrixGroup.LC.LinkMain

/-!
# The full groups on the summands of a target model

The action of `h ∈ ∏_j FullFp I j` on a summand `Mat(a × b, L)²` of a presented target model
(`SumPres`): `A ↦ X A Yᵀ` on both copies, where `X` and `Y` are the transported actions of `h` on the
two basic modules of the summand (`sideMat`: `1` on a trivial module, `transportMat` of `h_i` or
`h_i^{-T}` through the listed coordinates otherwise). This is "the action of the containing full
classical groups under the corresponding natural, dual, and twisted tensor actions"
(`family:binary-target-models`): over `F_p` a Frobenius twist is absorbed in the coordinates.

* `sideMat_nat`: on `D` it is the action of the model.
* `side_fixed`: it fixes every `D`-fixed vector of the summand (`family:representation-reduction`).
* `sum_num`, `sum_den`: it preserves the numerator and the denominator of the summand (full
  matrices, Hermitian matrices, and the square models `T`, `T/A`, `T/Kω`, `I_0`).
-/

namespace GroupIso.F3ReprRed

open GroupIso.Classical Matrix

noncomputable section

theorem cast_val_add' {P q : ℕ} [NeZero P] (h : q = P) (a b : ZMod P) :
    (((a + b).val : ℕ) : ZMod q) = ((a.val : ℕ) : ZMod q) + ((b.val : ℕ) : ZMod q) := by
  subst h
  rw [ZMod.val_add, ZMod.natCast_mod, Nat.cast_add]

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- `presCoord` as an additive map (for a field of characteristic `p`). -/
def presAdd (F : FieldPres) [Fact (Irreducible F.toPoly)] (hF : F.p = I.p) (a d : ℕ) (E : FMat) :
    (Fin d → ZMod I.p) →+ (Fin a → F.K) where
  toFun := presCoord F a E
  map_zero' := by
    funext x
    simp [presCoord]
  map_add' v w := by
    funext x
    simp only [presCoord, Matrix.mulVec_add, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [cast_val_add' hF, map_add, add_mul]

/-- The transported action of `h` on a basic module given by coordinates. -/
def sideMat (F : FieldPres) [Fact (Irreducible F.toPoly)] (a : ℕ) (src : Option (ℕ × Bool)) (E : FMat)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) : Matrix (Fin a) (Fin a) F.K :=
  match src with
  | none => 1
  | some (i, δ) =>
      transportMat (presCoord F a E : (Fin (I.d i) → ZMod I.p) → Fin a → F.K) (tdF δ (h i)).1

theorem sideMat_some {F : FieldPres} [Fact (Irreducible F.toPoly)] (hF : F.p = I.p) {a i : ℕ} {δ : Bool} {E : FMat}
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) :
    sideMat I F a (some (i, δ)) E h = transportMat (presAdd I F hF a (I.d i) E) (tdF δ (h i)).1 :=
  rfl

omit [Fact I.p.Prime] in
/-- Finiteness and characteristic of a valid presented field. -/
theorem field_facts (F : FieldPres) (hFv : F.Valid) (hF : F.p = I.p)
    [Fact (Irreducible F.toPoly)] : Finite F.K ∧ CharP F.K I.p := by
  have : Fact F.p.Prime := ⟨hFv.prime⟩
  refine ⟨GroupIso.MatrixGroup.LCLink.finite_K hFv, ?_⟩
  have := charP_of_injective_algebraMap (algebraMap (ZMod F.p) F.K).injective F.p
  exact ⟨fun x => by rw [← hF]; exact CharP.cast_eq_zero_iff F.K F.p x⟩

/-- A basic module `some (i, δ)` in coordinates: the coordinate map is a bijective additive map
carrying `tdF δ (natGL i g)` to `ρ g`. -/
theorem basic_some {F : FieldPres} (hF : F.p = I.p) [Fact (Irreducible F.toPoly)] {a i : ℕ}
    {δ : Bool} {E : FMat} {ρ : I.grp →* GL (Fin a) F.K}
    (hB : I.BasicOK F a (some (i, δ)) E ρ) :
    i < I.t ∧ Function.Bijective (presAdd I F hF a (I.d i) E) ∧
      ∀ g v, presAdd I F hF a (I.d i) E ((tdF δ (I.natGL i g)).1 *ᵥ v) =
        (ρ g).1 *ᵥ presAdd I F hF a (I.d i) E v := by
  obtain ⟨hi, hbij, heq⟩ := hB
  refine ⟨hi, hbij, fun g v => ?_⟩
  have := heq g v
  rw [tdF_eq_ite]
  exact this

/-- A basic module of a factor is not trivial. -/
theorem basic_nontrivial (hI : I.Valid) {F : FieldPres} (hF : F.p = I.p)
    [Fact (Irreducible F.toPoly)] {a i : ℕ} {δ : Bool} {E : FMat} {ρ : I.grp →* GL (Fin a) F.K}
    (hB : I.BasicOK F a (some (i, δ)) E ρ) (h1 : ∀ g, ρ g = 1) : False := by
  obtain ⟨hi, hbij, heq⟩ := basic_some I hF hB
  have h2 := two_le_d I hI hi
  let v : Fin (I.d i) → ZMod I.p := Pi.single ⟨0, by omega⟩ 1
  have hv := fixed_zero I hI hi δ v fun g => hbij.1 (by rw [heq, h1, Units.val_one, one_mulVec])
  have := congrFun hv ⟨0, by omega⟩
  simp [v] at this

/-- **On `D` the transported action is the action of the model.** -/
theorem sideMat_nat {F : FieldPres} (hF : F.p = I.p) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] {a : ℕ}
    {src : Option (ℕ × Bool)} {E : FMat} {ρ : I.grp →* GL (Fin a) F.K}
    (hB : I.BasicOK F a src E ρ) (g : I.grp) :
    sideMat I F a src E (fun j => I.natGL j g) = (ρ g).1 := by
  cases src with
  | none => simp [sideMat, show ρ g = 1 from hB g]
  | some s =>
    obtain ⟨i, δ⟩ := s
    obtain ⟨-, hbij, heq⟩ := basic_some I hF hB
    rw [sideMat_some I hF]
    exact transport_nat I (i := i) (a := a) δ (L := F.K) (presAdd I F hF a (I.d i) E) hbij ρ heq g

/-- The transported action is invertible. -/
theorem sideMat_inv (hI : I.Valid) {F : FieldPres} (hF : F.p = I.p)
    [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] {a : ℕ} {src : Option (ℕ × Bool)} {E : FMat}
    {ρ : I.grp →* GL (Fin a) F.K} (hB : I.BasicOK F a src E ρ)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j) :
    sideMat I F a src E h * sideMat I F a src E h⁻¹ = 1 := by
  cases src with
  | none => simp [sideMat]
  | some s =>
    obtain ⟨i, δ⟩ := s
    obtain ⟨hi, hbij, heq⟩ := basic_some I hF hB
    rw [sideMat_some I hF, sideMat_some I hF]
    exact transport_inv I hI (i := i) (a := a) hi δ (L := F.K) (presAdd I F hF a (I.d i) E) hbij ρ heq h hh

/-- **The transported actions fix the `D`-fixed vectors of a summand.** -/
theorem side_fixed (hI : I.Valid) {F : FieldPres} (hFv : F.Valid) (hF : F.p = I.p)
    [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] {a b : ℕ} {src₁ src₂ : Option (ℕ × Bool)} {E₁ E₂ : FMat}
    {ρ₁ : I.grp →* GL (Fin a) F.K} {ρ₂ : I.grp →* GL (Fin b) F.K}
    (hB₁ : I.BasicOK F a src₁ E₁ ρ₁) (hB₂ : I.BasicOK F b src₂ E₂ ρ₂)
    (A : Matrix (Fin a) (Fin b) F.K) (hA : ∀ g, (ρ₁ g).1 * A * (ρ₂ g).1ᵀ = A)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j) :
    sideMat I F a src₁ E₁ h * A * (sideMat I F b src₂ E₂ h)ᵀ = A := by
  obtain ⟨hfin, hchar⟩ := field_facts I F hFv hF
  cases src₁ with
  | none =>
    cases src₂ with
    | none => simp [sideMat]
    | some s₂ =>
      obtain ⟨k, ε⟩ := s₂
      obtain ⟨hk, hbij, heq⟩ := basic_some I hF hB₂
      have h1 : ∀ g, ρ₁ g = 1 := hB₁
      have hAt : Aᵀ = 0 := fixed_left_zero I hI (i := k) (a := b) (b := a) hk ε (L := F.K) (presAdd I F hF b (I.d k) E₂) hbij ρ₂ heq Aᵀ fun g => by
        have := congrArg Matrix.transpose (hA g)
        rwa [h1, Units.val_one, Matrix.one_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose] at this
      have : A = 0 := by rw [← Matrix.transpose_transpose A, hAt, Matrix.transpose_zero]
      simp [this]
  | some s₁ =>
    obtain ⟨i, δ⟩ := s₁
    obtain ⟨hi, hbij₁, heq₁⟩ := basic_some I hF hB₁
    cases src₂ with
    | none =>
      have h2 : ∀ g, ρ₂ g = 1 := hB₂
      have : A = 0 := fixed_left_zero I hI (i := i) (a := a) (b := b) hi δ (L := F.K) (presAdd I F hF a (I.d i) E₁) hbij₁ ρ₁ heq₁ A fun g => by
        have := hA g
        rwa [h2, Units.val_one, Matrix.transpose_one, Matrix.mul_one] at this
      simp [this]
    | some s₂ =>
      obtain ⟨k, ε⟩ := s₂
      obtain ⟨hk, hbij₂, heq₂⟩ := basic_some I hF hB₂
      rw [sideMat_some I hF, sideMat_some I hF]
      exact fixed_full I hI (i := i) (k := k) (a := a) (b := b) hi hk δ ε (L := F.K) (presAdd I F hF a (I.d i) E₁) hbij₁ ρ₁ heq₁
        (presAdd I F hF b (I.d k) E₂) hbij₂ ρ₂ heq₂ A hA h hh

/-- **Invariant forms of a basic module are invariant under the transported action.** -/
theorem side_form (hI : I.Valid) {F : FieldPres} (hFv : F.Valid) (hF : F.p = I.p)
    [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] {a : ℕ} {src : Option (ℕ × Bool)} {E : FMat}
    {ρ : I.grp →* GL (Fin a) F.K} (hB : I.BasicOK F a src E ρ)
    (J : Matrix (Fin a) (Fin a) F.K) (hJ : IsUnit J.det) (hJinv : ∀ g, (ρ g).1ᵀ * J * (ρ g).1 = J)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j) :
    (sideMat I F a src E h)ᵀ * J * sideMat I F a src E h = J := by
  obtain ⟨hfin, hchar⟩ := field_facts I F hFv hF
  cases src with
  | none => simp [sideMat]
  | some s =>
    obtain ⟨i, δ⟩ := s
    obtain ⟨hi, hbij, heq⟩ := basic_some I hF hB
    rw [sideMat_some I hF]
    exact form_full I hI (i := i) (a := a) hi δ (L := F.K) (presAdd I F hF a (I.d i) E) hbij ρ heq J hJ hJinv h hh

/-- The involution `σ(z) = z^{p^{f/2}}` of a presented field, as a ring endomorphism. -/
def sigmaHom (F : FieldPres) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] : F.K →+* F.K where
  toFun z := z ^ (F.p ^ (F.deg / 2))
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero _ (Fact.out : F.p.Prime).ne_zero)
  map_add' x y := by
    have : CharP F.K F.p := charP_of_injective_algebraMap (algebraMap (ZMod F.p) F.K).injective F.p
    exact add_pow_char_pow x y F.p (F.deg / 2)

omit [Fact I.p.Prime] in
theorem sigmaHom_apply (F : FieldPres) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] (z : F.K) :
    sigmaHom F z = z ^ (F.p ^ (F.deg / 2)) := rfl

omit [Fact I.p.Prime] in
/-- `σ` is bijective, and an involution when the degree is even. -/
theorem sigmaHom_facts (F : FieldPres) (hFv : F.Valid) [Fact F.p.Prime]
    [Fact (Irreducible F.toPoly)] :
    Function.Bijective (sigmaHom F) ∧ (Even F.deg → ∀ z, sigmaHom F (sigmaHom F z) = z) := by
  have hfin := GroupIso.MatrixGroup.LCLink.finite_K hFv
  have hinj := (sigmaHom F).injective
  refine ⟨⟨hinj, Finite.surjective_of_injective hinj⟩, fun he z => ?_⟩
  have : Fintype F.K := Fintype.ofFinite _
  have hcard : Fintype.card F.K = F.p ^ F.deg := by
    rw [← Nat.card_eq_fintype_card]; exact GroupIso.MatrixGroup.LCLink.natCard_K hFv
  rw [sigmaHom_apply, sigmaHom_apply, ← pow_mul, ← pow_add]
  obtain ⟨m, hm⟩ := he
  have : F.deg / 2 + F.deg / 2 = F.deg := by omega
  rw [this, ← hcard, FiniteField.pow_card]

/-- The action of `h` on a summand: `A ↦ X A Yᵀ` on both copies. -/
def sumAct (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (A : S.Amb) : S.Amb :=
  (sideMat I S.field S.a S.src₁ S.coord₁ h * A.1 * (sideMat I S.field S.b S.src₂ S.coord₂ h)ᵀ,
    sideMat I S.field S.a S.src₁ S.coord₁ h * A.2 * (sideMat I S.field S.b S.src₂ S.coord₂ h)ᵀ)

/-- `sumAct` as an additive map. -/
def sumActHom (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) : S.Amb →+ S.Amb where
  toFun := sumAct I S h
  map_zero' := by simp [sumAct]
  map_add' A B := by
    simp only [sumAct, Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.add_mul]
    rfl

/-- **The full groups preserve the numerator and the denominator of every summand**
(`family:binary-target-models`, `family:representation-reduction`): full and Hermitian matrix spaces, and the square models `T`,
`T/A`, `T/Kω`, `I_0` (for the last two through the invariance of the form `J`). -/
theorem sum_preserves (hI : I.Valid) (S : SumPres) [Fact S.field.p.Prime]
    [Fact (Irreducible S.field.toPoly)] (hFv : S.field.Valid) (hF : S.field.p = I.p)
    {ρ₁ : I.grp →* GL (Fin S.a) S.L} {ρ₂ : I.grp →* GL (Fin S.b) S.L}
    (hB₁ : I.BasicOK S.field S.a S.src₁ S.coord₁ ρ₁)
    (hB₂ : I.BasicOK S.field S.b S.src₂ S.coord₂ ρ₂) (hK : S.KindOK ρ₁ ρ₂)
    (h : ∀ j, GL (Fin (I.d j)) (ZMod I.p)) (hh : ∀ j, h j ∈ FullFp I j) :
    (∀ A ∈ S.num, sumAct I S h A ∈ S.num) ∧ (∀ A ∈ S.den, sumAct I S h A ∈ S.den) := by
  obtain ⟨F, a, b, src₁, c₁, src₂, c₂, kind, form⟩ := S
  obtain ⟨hk5, hk1, hk2, hk4⟩ := hK
  simp only at *
  rcases kind with _ | _ | k
  · -- full matrices
    refine ⟨fun A hA => ?_, fun A hA => ?_⟩
    · simp only [SumPres.num, AddSubgroup.mem_prod, AddSubgroup.mem_bot] at hA ⊢
      refine ⟨trivial, ?_⟩
      simp [sumAct, hA.2]
    · simp only [SumPres.den, AddSubgroup.mem_bot] at hA ⊢
      simp [sumAct, hA]
  · -- Hermitian matrices
    obtain ⟨heven, hab, hrel⟩ := hk1 rfl
    subst hab
    have hσ := sigmaHom_facts F hFv
    have hrel' : ∀ g, (ρ₂ g).1 = (ρ₁ g).1.map (sigmaHom F) := fun g => by
      ext x y; simpa [sigmaHom_apply, SumPres.sigma] using hrel g x y
    -- `Y = σ(X)`
    have hXY : sideMat I F a src₂ c₂ h = (sideMat I F a src₁ c₁ h).map (sigmaHom F) := by
      cases src₁ with
      | none =>
        cases src₂ with
        | none => simp [sideMat]
        | some s₂ =>
          obtain ⟨k, ε⟩ := s₂
          exact (basic_nontrivial I hI hF hB₂ fun g => by
            apply Units.ext; simp [hrel', show ρ₁ g = 1 from hB₁ g]).elim
      | some s₁ =>
        obtain ⟨i, δ⟩ := s₁
        cases src₂ with
        | none =>
          exact (basic_nontrivial I hI hF hB₁ fun g => by
            apply Units.ext
            have h2 := hrel' g
            rw [show ρ₂ g = 1 from hB₂ g, Units.val_one] at h2
            have : (ρ₁ g).1.map (sigmaHom F) = (1 : Matrix (Fin a) (Fin a) F.K).map
                (sigmaHom F) := by rw [← h2]; simp
            exact Matrix.map_injective hσ.1.1 this).elim
        | some s₂ =>
          obtain ⟨k, ε⟩ := s₂
          obtain ⟨hi, hbij₁, heq₁⟩ := basic_some I hF hB₁
          obtain ⟨hk, hbij₂, heq₂⟩ := basic_some I hF hB₂
          rw [sideMat_some I hF, sideMat_some I hF]
          exact sigma_full I hI (i := i) (k := k) (a := a) hi hk δ ε (L := F.K) (sigmaHom F) hσ.1
            (presAdd I F hF a (I.d i) c₁) hbij₁ ρ₁ heq₁ (presAdd I F hF a (I.d k) c₂) hbij₂ ρ₂
            heq₂ hrel' h hh
    refine ⟨fun A hA => ?_, fun A hA => ?_⟩
    · simp only [SumPres.num, AddSubgroup.mem_prod, AddSubgroup.mem_bot] at hA ⊢
      refine ⟨?_, by simp [sumAct, hA.2]⟩
      set X := sideMat I F a src₁ c₁ h
      let φ : Matrix (Fin a) (Fin a) F.K →+ Matrix (Fin a) (Fin a) F.K :=
        { toFun := fun B => X * B * (X.map (sigmaHom F))ᵀ
          map_zero' := by simp
          map_add' := fun B C => by simp [Matrix.mul_add, Matrix.add_mul] }
      have hgen : AddSubgroup.closure {B : Matrix (Fin a) (Fin a) F.K | ∀ (x y : Fin a)
          (hx : (x : ℕ) < a) (hy : (y : ℕ) < a), sigmaHom F (B x y) = B ⟨y, hy⟩ ⟨x, hx⟩} ≤
          (AddSubgroup.closure {B : Matrix (Fin a) (Fin a) F.K | ∀ (x y : Fin a)
          (hx : (x : ℕ) < a) (hy : (y : ℕ) < a), sigmaHom F (B x y) = B ⟨y, hy⟩ ⟨x, hx⟩}).comap φ := by
        rw [AddSubgroup.closure_le]
        intro B hB
        refine AddSubgroup.subset_closure fun x y hx hy => ?_
        have hBt : B.map (sigmaHom F) = Bᵀ := by
          ext u v; simpa using hB u v u.2 v.2
        have hXX : (X.map (sigmaHom F)).map (sigmaHom F) = X := by
          ext u v; simp [hσ.2 heven]
        have key : (φ B).map (sigmaHom F) = (φ B)ᵀ := by
          change (X * B * (X.map (sigmaHom F))ᵀ).map (sigmaHom F) = (X * B * (X.map (sigmaHom F))ᵀ)ᵀ
          rw [Matrix.map_mul, Matrix.map_mul, Matrix.transpose_map, hXX, hBt,
            Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.mul_assoc]
        have := congrFun (congrFun key x) y
        simpa only [Fin.eta, Matrix.map_apply, Matrix.transpose_apply] using this
      have := hgen hA.1
      rw [AddSubgroup.mem_comap] at this
      change X * A.1 * (sideMat I F a src₂ c₂ h)ᵀ ∈ _
      rw [hXY]
      exact this
    · simp only [SumPres.den, AddSubgroup.mem_bot] at hA ⊢
      simp [sumAct, hA]
  · -- square models
    obtain ⟨hab, hs, hc⟩ := hk2 (by omega)
    subst hab hs hc
    have hview : ∀ A : (⟨F, a, a, src₁, c₁, src₁, c₁, k + 2, form⟩ : SumPres).Amb,
        SumPres.sqView _ rfl A = A := fun A => by
      ext <;> simp [SumPres.sqView]
    set X := sideMat I F a src₁ c₁ h
    have hconj : ∀ A : (⟨F, a, a, src₁, c₁, src₁, c₁, k + 2, form⟩ : SumPres).Amb,
        sumAct I _ h A = F3ReprRed.conjPair X A := fun A => rfl
    refine ⟨fun A hA => ?_, fun A hA => ?_⟩
    · simp only [SumPres.num, dite_true, AddSubgroup.mem_comap,
        Submodule.mem_toAddSubgroup, hview] at hA ⊢
      rw [hconj]
      exact sqNum_conj X _ _ hA
    · simp only [SumPres.den, dite_true, AddSubgroup.mem_comap,
        Submodule.mem_toAddSubgroup, hview] at hA ⊢
      rw [hconj]
      rcases k with _ | _ | k
      · exact sqDen_conj_TA X _ _ (Or.inl rfl) _ hA
      · exact sqDen_conj_TA X _ _ (Or.inr rfl) _ hA
      · obtain ⟨hJs, hJd, hJu, hJinv⟩ := hk4 (by omega)
        have hXinv := sideMat_inv I hI hF hB₁ h hh
        have hXu : IsUnit X.det := Matrix.isUnit_det_of_right_inverse hXinv
        have hMJ := side_form I hI hFv hF hB₁ _ hJu (fun g => hJinv g) h hh
        exact sqDen_conj hXu hJu hJs hJd hMJ _ _ hA

end

end GroupIso.F3ReprRed
