import GroupIso.Deg2.R2b.StructJoint
import GroupIso.Deg2.R2b.StructBlock

/-!
# The structural part of `transport:joint-core`: assembly

`transport:structural-guarantees-recursive-data` (the paragraph before `transport:joint-core` and its first part) and
`transport:joint-core` (its proof). This file proves `selected_structure_main`, the statement of
`GroupIso.Deg2.R2b.selected_structure` (`Deg2/R2b/SelSplit.lean`) with the natural action written
through `natM`. For a call `f` with irreducible active factors and a call `f'` keeping exactly the
active factors of `f` moved by `D` (`Kept`):

* the classical groups are the groups `T_t` of the selected factors (`selT`, with `selT_spec`);
* every element `x ∈ ∏_t T_t` is the image of some `g ∈ D` (`Ξ_surjective`); on each kept factor
  `U_i` (an `H_J`-invariant irreducible block of the joint module, moved by `D`), `block_equiv`
  gives an additive isomorphism `e_i` with a sum of natural and dual modules, compatible with `g`;
* `π(x)` acts on `U_i` as `e_i⁻¹ ∘ x ∘ e_i` (`conjMat`), a homomorphism by construction;
* `π(x)` is the action of an element of `H` (`joint_to_call`), and conjugating `π(x)` by the action
  of `h ∈ H` gives `π` of the image of `g_h g g_h⁻¹ ∈ D` (`call_to_joint`, `D ⊴ H_J`).

Everything here is proved.
-/

namespace GroupIso.Deg2.R2bStruct

open GroupIso.Deg2.Alg GroupIso.Deg2.R2 GroupIso.MatrixGroup Matrix

noncomputable section

/-! ### Matrices of conjugated additive maps -/

section Conj

variable {p n : ℕ} {W : Type*} [AddCommGroup W]

/-- The matrix of `e⁻¹ ∘ N ∘ e` for an additive isomorphism `e : F_p^n ≅ W`. -/
def conjMat (e : (Fin n → ZMod p) ≃+ W) (N : W →+ W) : Matrix (Fin n) (Fin n) (ZMod p) :=
  LinearMap.toMatrix' ((e.symm.toAddMonoidHom.comp (N.comp e.toAddMonoidHom)).toZModLinearMap p)

theorem conjMat_mulVec (e : (Fin n → ZMod p) ≃+ W) (N : W →+ W) (v : Fin n → ZMod p) :
    conjMat e N *ᵥ v = e.symm (N (e v)) := by
  unfold conjMat
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem mat_ext_mulVec {A B : Matrix (Fin n) (Fin n) (ZMod p)} (h : ∀ v, A *ᵥ v = B *ᵥ v) :
    A = B :=
  Matrix.toLin'.injective (LinearMap.ext fun v => by simp only [Matrix.toLin'_apply, h])

/-- A matrix agreeing with `e⁻¹ ∘ N ∘ e` is `conjMat e N`. -/
theorem eq_conjMat {e : (Fin n → ZMod p) ≃+ W} {N : W →+ W} {M : Matrix (Fin n) (Fin n) (ZMod p)}
    (h : ∀ v, e (M *ᵥ v) = N (e v)) : M = conjMat e N :=
  mat_ext_mulVec fun v => by rw [conjMat_mulVec, ← h, AddEquiv.symm_apply_apply]

end Conj

/-! ### The natural action on a sum of natural and dual modules -/

section NatAct

variable {k : ℕ} {Fd : Fin k → FieldPres} {n : Fin k → ℕ}
  {T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K)} {m : ℕ}

/-- The action of `x ∈ ∏_t T_t` on `⊕_{s < m} K_{fac s}^{n_{fac s}}`, natural or dual. -/
def natSum (fac : Fin m → Fin k) (dual : Fin m → Bool) (x : (t : Fin k) → ↥(T t)) :
    ((s : Fin m) → Fin (n (fac s)) → (Fd (fac s)).K) →+
      ((s : Fin m) → Fin (n (fac s)) → (Fd (fac s)).K) where
  toFun w s := natM (dual s) ((x (fac s) : GL (Fin (n (fac s))) (Fd (fac s)).K)) *ᵥ w s
  map_zero' := by funext s; simp
  map_add' w w' := by funext s; simp [Matrix.mulVec_add]

theorem natSum_mul (fac : Fin m → Fin k) (dual : Fin m → Bool) (x y : (t : Fin k) → ↥(T t))
    (w : (s : Fin m) → Fin (n (fac s)) → (Fd (fac s)).K) :
    natSum fac dual (x * y) w = natSum fac dual x (natSum fac dual y w) := by
  funext s
  simp only [natSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.mul_apply, Subgroup.coe_mul,
    natM_mul, Matrix.mulVec_mulVec]

theorem natSum_one (fac : Fin m → Fin k) (dual : Fin m → Bool)
    (w : (s : Fin m) → Fin (n (fac s)) → (Fd (fac s)).K) :
    natSum (T := T) fac dual 1 w = w := by
  funext s
  simp only [natSum, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.one_apply, OneMemClass.coe_one,
    natM_one, Matrix.one_mulVec]

/-- The homomorphism `x ↦ e⁻¹ ∘ x ∘ e`. -/
def conjHom (fac : Fin m → Fin k) (dual : Fin m → Bool) {nU p : ℕ}
    (e : (Fin nU → ZMod p) ≃+ ((s : Fin m) → Fin (n (fac s)) → (Fd (fac s)).K)) :
    ((t : Fin k) → ↥(T t)) →* (Matrix (Fin nU) (Fin nU) (ZMod p))ˣ where
  toFun x := ⟨conjMat e (natSum fac dual x), conjMat e (natSum fac dual x⁻¹),
    mat_ext_mulVec fun v => by
      rw [← Matrix.mulVec_mulVec, conjMat_mulVec, conjMat_mulVec, AddEquiv.apply_symm_apply,
        ← natSum_mul, mul_inv_cancel, natSum_one, AddEquiv.symm_apply_apply, Matrix.one_mulVec],
    mat_ext_mulVec fun v => by
      rw [← Matrix.mulVec_mulVec, conjMat_mulVec, conjMat_mulVec, AddEquiv.apply_symm_apply,
        ← natSum_mul, inv_mul_cancel, natSum_one, AddEquiv.symm_apply_apply, Matrix.one_mulVec]⟩
  map_one' := Units.ext <| mat_ext_mulVec fun v => by
    simp only [Units.val_one, Matrix.one_mulVec]
    rw [conjMat_mulVec]
    show e.symm (natSum fac dual 1 (e v)) = v
    rw [natSum_one, AddEquiv.symm_apply_apply]
  map_mul' x y := Units.ext <| mat_ext_mulVec fun v => by
    simp only [Units.val_mul]
    rw [← Matrix.mulVec_mulVec, conjMat_mulVec, conjMat_mulVec, conjMat_mulVec,
      AddEquiv.apply_symm_apply, natSum_mul]

theorem conjHom_mulVec (fac : Fin m → Fin k) (dual : Fin m → Bool) {nU p : ℕ}
    (e : (Fin nU → ZMod p) ≃+ ((s : Fin m) → Fin (n (fac s)) → (Fd (fac s)).K))
    (x : (t : Fin k) → ↥(T t)) (v : Fin nU → ZMod p) :
    ((conjHom fac dual e x : (Matrix (Fin nU) (Fin nU) (ZMod p))ˣ) :
      Matrix (Fin nU) (Fin nU) (ZMod p)) *ᵥ v = e.symm (natSum fac dual x (e v)) :=
  conjMat_mulVec _ _ _

end NatAct

/-! ### The selected classical product on the kept factors -/

/-- **The selected classical product on the kept factors** (the structural part of
`transport:joint-core`, `transport:structural-guarantees-recursive-data`, proof of `transport:joint-core`): the statement of
`GroupIso.Deg2.R2b.selected_structure`, with the natural action written through `natM`. -/
theorem selected_structure_main (c₀ Cstar : ℕ) (R : RootPar) (hRC : R.Cstar = Cstar)
    (hB : R.Bounds) (f f' : CallSt) (hf : Pre f R) (hirr : IrredActive f R) (hf' : Pre f' R)
    (o : FlagOut) (comp : LargeCompOut)
    (ho : FlagOut.Spec (jointInst f).p (jointInst f).d o (jointInst f).H)
    (hcomp : LargeCompSpec (jointInst f).H o c₀ Cstar comp)
    (hk : Kept f f' (liftGroup (jointInst f).H comp.2.2.1))
    (ρ : (i : ℕ) → f'.1.H →* Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod R.p))
    (hρ : f'.1.RepOK (decFp R.p) ρ) :
    ∃ (k : ℕ) (Fd : Fin k → FieldPres) (n : Fin k → ℕ)
      (T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K))
      (π : ((t : Fin k) → ↥(T t)) →*
        ((i : Fin (nmod f')) → (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod R.p))ˣ)),
      (∀ t, (Fd t).Valid ∧ (Fd t).p = R.p ∧ IsClassicalMatrixGroup 64 32 (T t) ∧
        R.p ^ (R.Cstar * R.d) < Nat.card (↥(T t) ⧸ Subgroup.center ↥(T t))) ∧
      π.range ≤ (actImage f' R ρ).range ∧
      (∀ a ∈ (actImage f' R ρ).range, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range) ∧
      ∀ i : Fin (nmod f'), kindOf f' i = 0 →
        ∃ (m : ℕ) (fac : Fin m → Fin k) (dual : Fin m → Bool)
          (e : (Fin (f'.1.d i) → ZMod R.p) ≃+ ((s : Fin m) → Fin (n (fac s)) → (Fd (fac s)).K)),
          ∀ x v, e (((π x i : (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod R.p))ˣ) :
              Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod R.p)).mulVec v) =
            fun s => natM (dual s) ((x (fac s) : GL (Fin (n (fac s))) (Fd (fac s)).K)) *ᵥ
              (e v s) := by
  classical
  obtain ⟨r, p, mm, d, L, fb, kap, cstab, Cs, wk⟩ := R
  have hp : f.1.field.p = p := by rw [hf.field]; rfl
  subst hp
  have hd : origDim f = d := hf.d_eq
  subst hd
  have hCs : Cs = Cstar := hRC
  subst hCs
  have : Fact f.1.field.p.Prime := ⟨hf.prime⟩
  have ho' : FlagOut.Spec f.1.field.p (origDim f) o (HJ f) := ho
  have hcomp' : LargeCompSpec (HJ f) o c₀ Cs comp := hcomp
  clear ho hcomp
  have hvd : vOf f ≤ origDim f := by
    have h1 := hf.dimBudget
    have h2 : kap * vOf f ≤ kap * origDim f := le_trans (Nat.le_add_left _ _) h1
    exact Nat.le_of_mul_le_mul_left h2 (by have := hB.one_le_kap; simp at this; omega)
  obtain ⟨hgens, -, κ, hκ, -, hmovk⟩ := hk
  obtain ⟨ρf, hρf⟩ := hf.valid.rep
  have hperm := hf.valid.perms
  have hlen := hf.valid.reps_len
  have hperm' := hf'.valid.perms
  have hlen' := hf'.valid.reps_len
  -- the kept factors carry natural and dual modules
  have hkept : ∀ i : Fin (nmod f'), kindOf f' i = 0 →
      ∃ (m : ℕ) (fac : Fin m → Fin (selK (HJ f) o comp Cs)) (dual : Fin m → Bool)
        (e : (Fin (f'.1.d i) → ZMod f.1.field.p) ≃+ ((s : Fin m) →
          Fin (selN (HJ f) o comp Cs (fac s)) → (selFd (HJ f) o comp Cs (fac s)).K)),
        ∀ (g : selD (HJ f) comp) (M : Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p)),
          (∀ v, emb f (κ i) (f'.1.d i) (M *ᵥ v) =
            ((g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
              Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
              (emb f (κ i) (f'.1.d i) v)) →
          ∀ v, e (M *ᵥ v) = natSum (T := selT (HJ f) o comp Cs) fac dual
            (Ξ (HJ f) o comp Cs g) (e v) := by
    intro i hi
    obtain ⟨hκi, hkκ, hdi, -⟩ := hκ i i.2 hi
    have hrange : LinearMap.range (emb f (κ i) (f'.1.d i)) =
        LinearMap.range (emb f (κ i) (f.1.d (κ i))) := by rw [hdi]
    have hirrκ := hirr ρf hρf (κ i) hκi hkκ
    obtain ⟨m, fac, dual, e, he⟩ := block_equiv (H := HJ f) Cs ho' hcomp'
      (LinearMap.range (emb f (κ i) (f'.1.d i)))
      (hrange ▸ emb_invariant hvd hκi hkκ)
      (fun W hW hWinv => hrange ▸ emb_irreducible hvd hρf hperm hlen hκi hkκ hirrκ W
        (hrange ▸ hW) hWinv)
      (by
        have hm := (hmovk (κ i) hκi hkκ).2 ⟨i, i.2, hi, rfl⟩
        rw [← range_emb hvd hκi hkκ, ← hrange] at hm
        exact hm)
      (emb f (κ i) (f'.1.d i)) (emb_injective hvd hκi hkκ hdi.symm) rfl
    exact ⟨m, fac, dual, e, fun g M hM v => by
      rw [he g M hM v]; rfl⟩
  choose mi faci duali ei hei using hkept
  -- the homomorphism `π`
  let π : ((t : Fin (selK (HJ f) o comp Cs)) → ↥(selT (HJ f) o comp Cs t)) →*
      ((i : Fin (nmod f')) → (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p))ˣ) :=
    MonoidHom.pi fun i => if hi : kindOf f' i = 0 then conjHom (faci i hi) (duali i hi) (ei i hi)
      else 1
  have hπ : ∀ x (i : Fin (nmod f')) (hi : kindOf f' i = 0), π x i = conjHom (faci i hi) (duali i hi) (ei i hi) x :=
    fun x i hi => by simp only [π, MonoidHom.pi_apply, dite_eq_left hi]
  have hπ' : ∀ x (i : Fin (nmod f')), ¬ kindOf f' i = 0 → π x i = 1 :=
    fun x i hi => by simp only [π, MonoidHom.pi_apply, dite_eq_right hi, MonoidHom.one_apply]
  have hact : ∀ h (i : Fin (nmod f')) (hi : kindOf f' i = 0),
      ((actImage f' ⟨r, f.1.field.p, mm, origDim f, L, fb, kap, cstab, Cs, wk⟩ ρ h i :
        (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p))ˣ) :
          Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p)) = ρ i h := fun h i hi => by
    simp [actImage, hi]
  have hact' : ∀ h (i : Fin (nmod f')), ¬ kindOf f' i = 0 →
      actImage f' ⟨r, f.1.field.p, mm, origDim f, L, fb, kap, cstab, Cs, wk⟩ ρ h i = 1 :=
    fun h i hi => by simp [actImage, hi]
  -- the action of an element of `D` on a kept factor is `π` of its image
  have hD : ∀ (g : selD (HJ f) comp) (i : Fin (nmod f')) (hi : kindOf f' i = 0)
      (M : Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p)),
      (∀ v, emb f (κ i) (f'.1.d i) (M *ᵥ v) =
        ((g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
          Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
          (emb f (κ i) (f'.1.d i) v)) →
      M = ((π (Ξ (HJ f) o comp Cs g) i : (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i))
        (ZMod f.1.field.p))ˣ) : Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p)) := by
    intro g i hi M hM
    rw [hπ _ i hi]
    exact eq_conjMat (hei i hi g M hM)
  -- every element of `D` is realized in the group of `f'`
  have hreal : ∀ g : selD (HJ f) comp, ∃ h : f'.1.H,
      ∀ (i : Fin (nmod f')) (hi : kindOf f' i = 0), ρ i h = ((π (Ξ (HJ f) o comp Cs g) i :
        (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p))ˣ) :
          Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p)) := by
    intro g
    obtain ⟨h, hh⟩ := joint_to_call hvd hκ hgens hρ hperm' hlen' (g : GLin _ _)
      (selD_le Cs hcomp' g.2)
    exact ⟨h, fun i hi => hD g i hi _ (hh i i.2 hi)⟩
  have hsurj := Ξ_surjective Cs ho' hcomp'
  refine ⟨selK (HJ f) o comp Cs, selFd (HJ f) o comp Cs, selN (HJ f) o comp Cs,
    selT (HJ f) o comp Cs, π, fun t => selT_spec Cs ho' hcomp' t, ?_, ?_, fun i hi =>
      ⟨mi i hi, faci i hi, duali i hi, ei i hi, fun x v => ?_⟩⟩
  · -- `π(x)` is the action of an element of `H`
    rintro _ ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := hsurj x
    obtain ⟨h, hh⟩ := hreal g
    refine ⟨h, funext fun i => ?_⟩
    by_cases hi : kindOf f' i = 0
    · exact Units.ext ((hact h i hi).trans (hh i hi))
    · rw [hact' h i hi, hπ' _ i hi]
  · -- normality
    rintro _ ⟨h, rfl⟩ _ ⟨x, rfl⟩
    obtain ⟨g, rfl⟩ := hsurj x
    obtain ⟨gh, hgh, hhgh⟩ := call_to_joint hvd hκ hgens hρ hlen' hρf hperm hlen h
    obtain ⟨hxj, hjx⟩ := joint_to_call hvd hκ hgens hρ hperm' hlen' (g : GLin _ _)
      (selD_le Cs hcomp' g.2)
    have hg' : gh * (g : GLin _ _) * gh⁻¹ ∈ selD (HJ f) comp :=
      hcomp'.item3.normal gh hgh _ g.2
    refine ⟨Ξ (HJ f) o comp Cs ⟨_, hg'⟩, funext fun i => ?_⟩
    by_cases hi : kindOf f' i = 0
    · apply Units.ext
      symm
      refine hD ⟨_, hg'⟩ i hi _ fun v => ?_
      simp only [Pi.mul_apply, Pi.inv_apply, Units.val_mul]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have e1 : ∀ w, emb f (κ i) (f'.1.d i) (ρ i h *ᵥ w) =
          (gh : Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
            (emb f (κ i) (f'.1.d i) w) := hhgh i i.2 hi
      have e2 : ∀ w, emb f (κ i) (f'.1.d i) (((π (Ξ (HJ f) o comp Cs g) i :
          (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p))ˣ) :
            Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p)) *ᵥ w) =
          ((g : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
            Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
            (emb f (κ i) (f'.1.d i) w) := by
        intro w
        rw [← hD g i hi _ (hjx i i.2 hi)]
        exact hjx i i.2 hi w
      have e3 : ∀ w, emb f (κ i) (f'.1.d i)
          ((((actImage f' ⟨r, f.1.field.p, mm, origDim f, L, fb, kap, cstab, Cs, wk⟩ ρ h i)⁻¹ :
            (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p))ˣ) :
              Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p)) *ᵥ w) =
          ((gh⁻¹ : GLin (ZMod f.1.field.p) (Vec f.1.field.p (origDim f))) :
            Vec f.1.field.p (origDim f) →ₗ[ZMod f.1.field.p] Vec f.1.field.p (origDim f))
            (emb f (κ i) (f'.1.d i) w) := by
        intro w
        have := e1 ((((actImage f' ⟨r, f.1.field.p, mm, origDim f, L, fb, kap, cstab, Cs, wk⟩ ρ h i)⁻¹ :
            (Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p))ˣ) :
              Matrix (Fin (f'.1.d i)) (Fin (f'.1.d i)) (ZMod f.1.field.p)) *ᵥ w)
        rw [← hact h i hi, Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          Matrix.one_mulVec] at this
        rw [this, glin_inv_apply_apply]
      rw [hact h i hi, e1, e2, e3]
      rfl
    · rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, hact' h i hi, hπ' _ i hi, hπ' _ i hi]
      simp
  · -- the natural modules
    rw [hπ x i hi, conjHom_mulVec, AddEquiv.apply_symm_apply]
    rfl

end

end GroupIso.Deg2.R2bStruct
