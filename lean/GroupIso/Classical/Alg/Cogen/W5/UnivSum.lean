import GroupIso.Classical.Alg.Cogen.W5.UnivInst
import GroupIso.Classical.Alg.Cogen.Dual
import GroupIso.MTC.Instances

/-!
# The odd-characteristic cogenerator: the summands of the model

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`, models of
`family:odd-target-models`), namespace `GroupIso.Classical.W5Cogen`.

* `canonRep`: the representation determined by the coordinates of a basic module
  (`ReprRedInst.BasicOK` determines it, `basicOK_unique`); the model uses these.
* `SumBasic`, `SumFacts`: what the glue needs of one summand `S` of the model, with its block `T`
  of `toModel` (`n` columns), the numerator `N` of its component and the action `C g` of the
  component: the block map `Ψ u = unflat (T u)` lands in the first copy, is injective on `N` and
  onto the first copy, and is exactly equivariant on `N`.
* `shapeFacts`: these facts for the summand of a component of `M` (over the presented prime
  field, `Ψ u = (u_{x b + y})_{x, y}`).
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

variable (I : ReprRedInst)

/-! ### Representations determined by coordinates -/

/-- The representation with the given coordinates of a basic module, if any. -/
noncomputable def canonRep (F : FieldPres) (a : ℕ) (src : Option (ℕ × Bool)) (E : FMat) :
    I.grp →* GL (Fin a) F.K := by
  classical exact if h : ∃ ρ, I.BasicOK F a src E ρ then h.choose else 1

theorem basicOK_unique {F : FieldPres} {a : ℕ} {src : Option (ℕ × Bool)} {E : FMat}
    {ρ ρ' : I.grp →* GL (Fin a) F.K} (h : I.BasicOK F a src E ρ) (h' : I.BasicOK F a src E ρ') :
    ρ = ρ' := by
  match src, h, h' with
  | none, h, h' => ext1 g; rw [h g, h' g]
  | some (i, δ), ⟨_, hb, hρ⟩, ⟨_, _, hρ'⟩ =>
    ext1 g
    refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun c => ?_))
    obtain ⟨v, rfl⟩ := hb.2 c
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← hρ, ← hρ']

theorem canonRep_eq {F : FieldPres} {a : ℕ} {src : Option (ℕ × Bool)} {E : FMat}
    {ρ : I.grp →* GL (Fin a) F.K} (h : I.BasicOK F a src E ρ) : canonRep I F a src E = ρ := by
  have hex : ∃ ρ, I.BasicOK F a src E ρ := ⟨ρ, h⟩
  unfold canonRep
  simp only [dite_eq_left hex]
  exact basicOK_unique I hex.choose_spec h

theorem basicOK_canonRep {F : FieldPres} {a : ℕ} {src : Option (ℕ × Bool)} {E : FMat}
    (h : ∃ ρ, I.BasicOK F a src E ρ) : I.BasicOK F a src E (canonRep I F a src E) := by
  obtain ⟨ρ, h⟩ := h
  rw [canonRep_eq I h]; exact h

/-! ### What the glue needs of a summand -/

/-- The block map of a summand: `Ψ u = unflat (T u)`. -/
noncomputable def psiS (S : SumPres) (n : ℕ) (T : FMat) (u : Fin n → ZMod I.p) : S.Amb :=
  S.unflat (decMat (decFp I.p) S.size n T *ᵥ u) 0

/-- The facts of a summand that do not need the field instances. -/
structure SumBasic (S : SumPres) : Prop where
  valid : S.field.Valid
  char : S.field.p = I.p
  basic₁ : ∃ ρ, I.BasicOK S.field S.a S.src₁ S.coord₁ ρ
  basic₂ : ∃ ρ, I.BasicOK S.field S.b S.src₂ S.coord₂ ρ
  kind : S.kind = 0

/-- **What the glue needs of a summand** `S` with block `T` (`n` columns), numerator `N` of its
component and action `C g` of the component. -/
structure SumFacts [Fact I.p.Prime] (S : SumPres) [Fact S.field.p.Prime]
    [Fact (Irreducible S.field.toPoly)] (n : ℕ) (T : FMat) (N : AddSubgroup (Fin n → ZMod I.p))
    (C : I.grp → Matrix (Fin n) (Fin n) (ZMod I.p)) : Prop where
  copy2 : ∀ u, (psiS I S n T u).2 = 0
  inj : ∀ u ∈ N, (psiS I S n T u).1 = 0 → u = 0
  surj : ∀ A : S.Mat, ∃ u ∈ N, (psiS I S n T u).1 = A
  equiv : ∀ g, ∀ u ∈ N, C g *ᵥ u ∈ N ∧ psiS I S n T (C g *ᵥ u) =
    (((canonRep I S.field S.a S.src₁ S.coord₁ g : GL _ _) : Matrix _ _ _) * (psiS I S n T u).1 *
      ((canonRep I S.field S.b S.src₂ S.coord₂ g : GL _ _) : Matrix _ _ _)ᵀ,
     ((canonRep I S.field S.a S.src₁ S.coord₁ g : GL _ _) : Matrix _ _ _) * (psiS I S n T u).2 *
      ((canonRep I S.field S.b S.src₂ S.coord₂ g : GL _ _) : Matrix _ _ _)ᵀ)
  isBasic : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
    IsBasicRep Fs ((canonRep I S.field S.a S.src₁ S.coord₁).comp Φ) ∧
      IsBasicRep Fs ((canonRep I S.field S.b S.src₂ S.coord₂).comp Φ)

/-! ### The presented prime field -/

section Prime

variable {p : ℕ}

/-- The embedding `F_p → F_p[X]/(X)`. -/
noncomputable abbrev ιP (p : ℕ) : ZMod p →+* (FieldPres.prime p).K :=
  AdjoinRoot.of (FieldPres.prime p).toPoly

/-- The characteristic of the presented prime field. -/
instance factPrimeP [h : Fact p.Prime] : Fact (FieldPres.prime p).p.Prime := h

/-- `X` is irreducible over `F_p`. -/
instance factIrrPrime [Fact p.Prime] : Fact (Irreducible (FieldPres.prime p).toPoly) :=
  ⟨(MTC.primePres_valid Fact.out).irreducible⟩

theorem ιP_surjective : Function.Surjective (ιP p) := by
  intro z
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  refine ⟨q.coeff 0, ?_⟩
  have : AdjoinRoot.mk (FieldPres.prime p).toPoly (Polynomial.C (q.coeff 0)) =
      AdjoinRoot.mk _ q := by
    rw [AdjoinRoot.mk_eq_mk, show (FieldPres.prime p).toPoly = Polynomial.X from
      MTC.primePres_toPoly p, Polynomial.X_dvd_iff]
    simp
  exact (AdjoinRoot.mk_C (q.coeff 0)).symm.trans this

theorem ιP_injective [Fact p.Prime] : Function.Injective (ιP p) := by
  intro x y h
  have e : ∀ z, MTC.toFp p (ιP p z) = z := fun z => by
    rw [MTC.toFp]
    exact AdjoinRoot.lift_of _
  rw [← e x, ← e y, h]

theorem deg_prime (p : ℕ) : (FieldPres.prime p).deg = 1 := rfl

theorem root_prime (p : ℕ) : AdjoinRoot.root (FieldPres.prime p).toPoly = 0 :=
  MTC.primePres_root p

/-- Entries of the decoded identity. -/
theorem decMat_idMatL_apply [Fact p.Prime] (m n k : ℕ) (r : Fin m) (s : Fin n) (hr : (r : ℕ) < k)
    (hs : (s : ℕ) < k) : decMat (decFp p) m n (idMatL k) r s = if (r : ℕ) = s then 1 else 0 := by
  simp only [decMat, idMatL]
  rw [getD_map_range k _ _ hr, getD_map_range k _ _ hs]
  split_ifs <;> simp [decFp]

theorem presCoord_prime [Fact p.Prime] (n : ℕ) (v : Fin n → ZMod p) :
    presCoord (FieldPres.prime p) n (idMatL n) v = fun x => ιP p (v x) := by
  funext x
  simp only [presCoord]
  have h1 : ∀ t : Fin (FieldPres.prime p).deg, t = ⟨0, Nat.one_pos⟩ := fun t =>
    Fin.ext (by have := t.2; change (t : ℕ) < 1 at this; change (t : ℕ) = 0; omega)
  rw [Fintype.sum_eq_single (⟨0, Nat.one_pos⟩ : Fin (FieldPres.prime p).deg)
    (fun t ht => absurd (h1 t) ht)]
  have hidx : ((finProdFinEquiv (x, (⟨0, Nat.one_pos⟩ : Fin (FieldPres.prime p).deg)) :
      Fin (n * (FieldPres.prime p).deg)) : ℕ) = x := by
    rw [finProdFinEquiv_apply_val]; simp [deg_prime]
  have h2 : ((decMat (decFp p) (n * (FieldPres.prime p).deg) n (idMatL n) *ᵥ v)
      (finProdFinEquiv (x, (⟨0, Nat.one_pos⟩ : Fin (FieldPres.prime p).deg)))) = v x := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_eq_single x]
    · rw [decMat_idMatL_apply (k := n) _ _ _ _ (by rw [hidx]; exact x.2) x.2, hidx]; simp
    · intro y hy
      rw [decMat_idMatL_apply (k := n) _ _ _ _ (by rw [hidx]; exact x.2) y.2, hidx,
        ite_eq_right (fun h => hy (Fin.ext h).symm), zero_mul]
  rw [h2, pow_zero, mul_one]
  exact congrArg (ιP p) (ZMod.natCast_zmod_val (v x))

theorem presCoord_prime_bijective [Fact p.Prime] (n : ℕ) :
    Function.Bijective (presCoord (FieldPres.prime p) n (idMatL n) :
      (Fin n → ZMod p) → Fin n → (FieldPres.prime p).K) := by
  rw [show (presCoord (FieldPres.prime p) n (idMatL n) : (Fin n → ZMod p) → _) =
    fun v x => ιP p (v x) from funext (presCoord_prime n)]
  refine ⟨fun v w h => funext fun x => ιP_injective (congrFun h x), fun c => ?_⟩
  exact ⟨fun x => (ιP_surjective (c x)).choose, funext fun x => (ιP_surjective (c x)).choose_spec⟩

/-- Matrices over `F_p` mapped to the presented prime field. -/
noncomputable def mapGL (n : ℕ) : GL (Fin n) (ZMod p) →* GL (Fin n) (FieldPres.prime p).K :=
  Units.map (ιP p).mapMatrix.toMonoidHom

theorem mapGL_val (n : ℕ) (g : GL (Fin n) (ZMod p)) :
    ((mapGL n g : GL _ _) : Matrix _ _ _) = (g : Matrix (Fin n) (Fin n) (ZMod p)).map (ιP p) :=
  rfl

end Prime

end GroupIso.Classical.W5Cogen
