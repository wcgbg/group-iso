import GroupIso.Classical.Alg.Cogen.W20.SymWit
import GroupIso.Classical.Alg.Cogen.W12.SepBlock
import GroupIso.Classical.Alg.Cogen.W16.TypeCore

/-!
# The symmetric-square model of a symplectic factor is a target model

`symOut_twoTargetFacts` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:binary-acyclic`, `family:representation-reduction`), namespace
`GroupIso.W20CogenSpO`: for a symplectic factor `a` of the block, the answer
`symOut I (fieldData I)` satisfies `W8Cogen.TwoTargetFacts`. The ingredients:

* the flattened coordinates `S.unflat · 0` are bijective (`unflat_bijective`), the numerator and
  denominator are the first copy and its alternating matrices (`mem_symNum_iff`,
  `mem_symDen_iff`), and the listed action matrices act as `A ↦ ρ(g) A ρ(g)ᵀ` for the natural
  representation `ρ` of the field data (`unflat_symAct`, `rd_conj`);
* the representation `ρ_E` on the flattened coordinates is `conjGL`;
* for a classical witness, the field map `τ : L → K_a` and the matrix `P` of
  `natRep_witness` identify the module with `Mat(n, K_a)/A` (`isoAdd_presented`), a binary target
  model with one square summand of kind `T/A` (allowed for symplectic factors), whose first
  cohomology vanishes (`conjRepZ_nat_h1`, from `family:binary-acyclic`).
-/

namespace GroupIso.W20CogenSpO

open Matrix GroupIso.Classical GroupIso.W4Cogen GroupIso.MatrixGroup GroupIso.GroupIsoSec.ModAlg
  GroupIso.GroupIsoSec.CohomAlg2

/-- `ρ X ρᵀ` is alternating if `X` is. -/
theorem conj_mem_altSub {K : Type*} [Field K] {n : ℕ} (ρ : Matrix (Fin n) (Fin n) K)
    {X : Matrix (Fin n) (Fin n) K} (hX : X ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K))) :
    ρ * X * ρᵀ ∈ (altSub : Submodule K (Matrix (Fin n) (Fin n) K)) := by
  obtain ⟨Z, rfl⟩ := hX
  refine ⟨ρ * Z * ρᵀ, ?_⟩
  change ρ * Z * ρᵀ + (ρ * Z * ρᵀ)ᵀ = ρ * (Z + Zᵀ) * ρᵀ
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **`Mat(n_i, K_i)/A` is a binary target model** with one square summand of kind `T/A` for the
factor `i` (when `T/A` is allowed for its type, `family:binary-target-models`). -/
theorem isoAdd_conj_mo {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) (i : Fin t)
    (hal : SqKind.Allowed (Fs i).form .TmodA) :
    ∃ Mo : BinaryTargetModel Fs, Mo.Valid ∧ IsoAdd (conjRepZ (ClProd.nat Fs i)) ⊤
      (altSub : Submodule (Fs i).K (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)).toAddSubgroup
      Mo.rep Mo.num Mo.den := by
  let SqS : SqSummand Fs :=
    { i := i, r := 0, dual := false, k := .TmodA, J := 0, allowed := hal,
      formOK := fun h => by rcases h with h | h <;> cases h }
  let Mo : BinaryTargetModel Fs := ⟨1, fun _ => SqS, 0, fun j => j.elim0, ⊥⟩
  have hM : ∀ g, SqS.M g = ClProd.nat Fs i g := fun g => twistDualHom_zero_false _ _
  have hnumS : SqS.num = (⊤ : AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)).prod ⊥ := by
    ext A
    simp [SqSummand.num, sqNum, SqS, AddSubgroup.mem_prod]
  have hdenS : SqS.den = (altSub : Submodule (Fs i).K
      (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)).toAddSubgroup.prod ⊥ := by
    ext A
    simp [SqSummand.den, sqDen, SqS, AddSubgroup.mem_prod]
  refine ⟨Mo, bot_le, ?_⟩
  let f : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K →+ Mo.Amb :=
    { toFun := fun X => (fun _ => (X, 0), fun j => j.elim0)
      map_zero' := Prod.ext (funext fun j => by simp) (funext fun j => j.elim0)
      map_add' := fun X Y => by
        refine Prod.ext (funext fun j => Prod.ext rfl (by simp)) (funext fun j => j.elim0) }
  have hden : ∀ y : Mo.Amb, y ∈ Mo.den ↔ ∀ j, (y.1 j).1 ∈ (altSub : Submodule (Fs i).K
      (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)) ∧ (y.1 j).2 = 0 := by
    intro y
    simp only [BinaryTargetModel.den, Mo, sup_bot_eq, AddSubgroup.mem_prod, AddSubgroup.mem_pi,
      Set.mem_univ, true_implies, AddSubgroup.mem_bot]
    constructor
    · rintro ⟨h1, -⟩ j
      have := h1 j
      rw [hdenS] at this
      simpa [AddSubgroup.mem_prod] using this
    · intro h
      refine ⟨fun j => ?_, funext fun j => j.elim0⟩
      rw [hdenS]
      simpa [AddSubgroup.mem_prod] using h j
  have hnum : ∀ y : Mo.Amb, y ∈ Mo.num ↔ ∀ j, (y.1 j).2 = 0 := by
    intro y
    simp only [BinaryTargetModel.num, Mo, AddSubgroup.mem_prod, AddSubgroup.mem_pi,
      Set.mem_univ, true_implies]
    constructor
    · rintro ⟨h1, -⟩ j
      have := h1 j
      rw [hnumS] at this
      simpa [AddSubgroup.mem_prod] using this
    · intro h
      refine ⟨fun j => ?_, fun j => j.elim0⟩
      rw [hnumS]
      simpa [AddSubgroup.mem_prod] using h j
  refine ⟨f, ⟨fun X _ => (hnum _).2 fun j => rfl, fun X hX => (hden _).2 fun j => ⟨hX, rfl⟩,
    fun g X _ => ?_⟩, fun X _ h0 => ((hden _).1 h0 ⟨0, by norm_num⟩).1, fun y hy => ?_⟩
  · have e : f (conjRepZ (ClProd.nat Fs i) g X) = Mo.rep g (f X) := by
      refine Prod.ext (funext fun j => Prod.ext ?_ ?_) (funext fun j => j.elim0)
      · show _ = (SqS.M g : Matrix _ _ _) * X * (SqS.M g : Matrix _ _ _)ᵀ
        rw [hM]; rfl
      · show (0 : Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) =
          (SqS.M g : Matrix _ _ _) * 0 * (SqS.M g : Matrix _ _ _)ᵀ
        simp
    rw [e, sub_self]
    exact zero_mem _
  · refine ⟨(y.1 ⟨0, by norm_num⟩).1, AddSubgroup.mem_top _, ?_⟩
    have e : f (y.1 ⟨0, by norm_num⟩).1 - y = 0 := by
      refine Prod.ext (funext fun j => Prod.ext ?_ ?_) (funext fun j => j.elim0)
      · have : j = ⟨0, by norm_num⟩ := Subsingleton.elim _ _
        subst this
        simp [f]
      · simp [f, (hnum y).1 hy j]
    rw [e]
    exact zero_mem _


section ModelFacts

variable {p : ℕ} [Fact p.Prime] {a : ℕ} {poly : List ℕ} {n : ℕ} {E : FMat}
  [Fact (Irreducible (coordField p poly).toPoly)]

theorem symSum_num (A : (symSum p a poly n E).Amb) :
    A ∈ (symSum p a poly n E).num ↔ A.2 = 0 := by
  simp only [SumPres.num, symSum, dite_eq_left, SumPres.sqKindOf, sqNum, AddSubgroup.mem_comap,
    Submodule.mem_toAddSubgroup, SumPres.sqView]
  simp [Submodule.mem_prod]

theorem symSum_den (A : (symSum p a poly n E).Amb) :
    A ∈ (symSum p a poly n E).den ↔
      A.1 ∈ (altSub : Submodule (coordField p poly).K (Matrix (Fin n) (Fin n) (coordField p poly).K)) ∧
        A.2 = 0 := by
  simp only [SumPres.den, symSum, SumPres.sqKindOf, sqDen, SumPres.sqView]
  simp [Submodule.mem_prod]

end ModelFacts

/-- **The core of `symOut_twoTargetFacts`**, for abstract field data of the factor `a`: a valid
presented field `L = F_p[X]/(poly)`, natural coordinates `E` (`d_a = n f`) carrying the action of
`D` on `V_a` to a representation `ρ` over `L`, and for every classical witness a field isomorphism
`τ : L → K_a` with a matrix `P` intertwining `ρ^τ` and the natural representation of the factor
(of symplectic type). -/
theorem symOut_core (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (ha : a < I.t) (poly : List ℕ) (n : ℕ) (E : FMat)
    (hFv : (coordField I.p poly).Valid) [Fact (Irreducible (coordField I.p poly).toPoly)]
    (hd : I.d a = n * (coordField I.p poly).deg)
    (ρ : I.grp →* GL (Fin n) (coordField I.p poly).K)
    (hbijE : Function.Bijective (presCoord (coordField I.p poly) n E :
      (Fin (I.d a) → ZMod I.p) → Fin n → (coordField I.p poly).K))
    (hρ : ∀ (g : I.grp) (y : Fin (I.d a) → ZMod I.p),
      ((ρ g : GL _ _) : Matrix (Fin n) (Fin n) (coordField I.p poly).K) *ᵥ
        presCoord (coordField I.p poly) n E y =
      presCoord (coordField I.p poly) n E (((I.natGL a g : GL (Fin (I.d a)) (ZMod I.p)) :
        Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) *ᵥ y))
    (hwitR : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∃ (τ : (coordField I.p poly).K →+* (Fs ⟨a, ha⟩).K)
        (P : Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin n) (Fs ⟨a, ha⟩).K)
        (Q : Matrix (Fin n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K),
        Function.Bijective τ ∧ P * Q = 1 ∧ Q * P = 1 ∧
        ∀ g, P * ((ρ (Φ g) : GL _ _) : Matrix _ _ _).map τ =
          ((ClProd.nat Fs ⟨a, ha⟩ g : GL _ _) : Matrix _ _ _) * P)
    (hbasic : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      IsBasicRep Fs (ρ.comp Φ))
    (hnF : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      n = (Fs ⟨a, ha⟩).n)
    (hsp : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, W16Cogen.clKind (Fs ⟨a, ha⟩).form = .Sp) :
    W8Cogen.TwoTargetFacts I
      ⟨⟨2 * (n * n * (coordField I.p poly).deg), I.gens.map fun r =>
          symAct I.p n (coordField I.p poly).deg (rhoL I.p (I.d a) E (r.getD a [])),
          symNum n (coordField I.p poly).deg, symDen n (coordField I.p poly).deg⟩,
        ⟨2 * (n * n * (coordField I.p poly).deg), I.gens.map fun r =>
          symAct I.p n (coordField I.p poly).deg (rhoL I.p (I.d a) E (r.getD a [])),
          symNum n (coordField I.p poly).deg, symDen n (coordField I.p poly).deg⟩, [],
        idMatL (2 * (n * n * (coordField I.p poly).deg)), [],
        ⟨[symSum I.p a poly n E], []⟩, idMatL (2 * (n * n * (coordField I.p poly).deg))⟩ := by
  classical
  -- notation
  let F := coordField I.p poly
  let N := 2 * (n * n * F.deg)
  let S := symSum I.p a poly n E
  let Q : QuotPres := ⟨N, I.gens.map fun r => symAct I.p n F.deg (rhoL I.p (I.d a) E (r.getD a [])),
    symNum n F.deg, symDen n F.deg⟩
  obtain ⟨Fs0, Φ0, hw0⟩ := hI.classical
  -- the flattened coordinates and the representation
  have hbij := unflat_bijective S hFv n rfl rfl
  let U : (Fin N → ZMod I.p) ≃+ S.Amb := AddEquiv.ofBijective (unflatHom S N) hbij
  have hU : ∀ v, U v = S.unflat v 0 := fun v => rfl
  let ρE : I.grp →* GL (Fin N) (ZMod I.p) := conjGL U (sqActEnd ρ)
  have hρE := conjGL_apply U (sqActEnd ρ)
  have hnum : ∀ v, v ∈ I.numOf Q ↔ (S.unflat v 0).2 = 0 := fun v =>
    mem_symNum_iff S hFv n rfl rfl v
  have hden : ∀ v, v ∈ I.denOf Q ↔ (S.unflat v 0).1 ∈
      (altSub : Submodule F.K (Matrix (Fin n) (Fin n) F.K)) ∧ (S.unflat v 0).2 = 0 := fun v =>
    mem_symDen_iff (F := F) a E hFv n v
  have hEq : ∀ (g : I.grp) (v : Fin N → ZMod I.p),
      S.unflat (((ρE g : GL (Fin N) (ZMod I.p)) : Matrix (Fin N) (Fin N) (ZMod I.p)) *ᵥ v) 0 =
        sqActHom ((ρ g : GL (Fin n) F.K) : Matrix (Fin n) (Fin n) F.K) (S.unflat v 0) :=
    fun g v => by
      have := hρE g v
      exact this
  -- the listed action matrices
  have hpres : I.PresRep Q ρE := by
    intro j g hg hj
    have hGd : decMat (decFp I.p) (I.d a) (I.d a) ((I.gens.getD j []).getD a []) =
        ((I.natGL a g : GL (Fin (I.d a)) (ZMod I.p)) : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) := by
      rw [natGL_apply I ha]; exact (hg ⟨a, ha⟩).symm
    obtain ⟨hEu, hrel⟩ := rd_conj (F := F) n hd E
      ((I.natGL a g : GL (Fin (I.d a)) (ZMod I.p)) : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p))
      ((ρ g : GL (Fin n) F.K) : Matrix (Fin n) (Fin n) F.K) hbijE
      (fun v => (hρ g v).symm)
    have hR : ∀ w, rd (F := F) n F.deg (decMat (decFp F.p) (I.d a) (I.d a)
        (rhoL I.p (I.d a) E ((I.gens.getD j []).getD a [])) *ᵥ w) =
        ((ρ g : GL (Fin n) F.K) : Matrix (Fin n) (Fin n) F.K) *ᵥ rd n F.deg w := by
      intro w
      have e : decMat (decFp F.p) (I.d a) (I.d a) (rhoL I.p (I.d a) E ((I.gens.getD j []).getD a [])) =
          decMat (decFp F.p) (I.d a) (I.d a) E *
            ((I.natGL a g : GL (Fin (I.d a)) (ZMod I.p)) : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) *
            (decMat (decFp F.p) (I.d a) (I.d a) E)⁻¹ := by
        rw [rhoL, matMulF_dec, matMulF_dec, (invL_dec _ _ hEu).1, hGd]
      rw [e]
      exact hrel w
    have hact : Q.act.getD j [] =
        symAct I.p n F.deg (rhoL I.p (I.d a) E ((I.gens.getD j []).getD a [])) := by
      change (I.gens.map fun r => symAct I.p n F.deg (rhoL I.p (I.d a) E (r.getD a []))).getD j [] = _
      rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
        ← List.getD_eq_getElem _ [] hj]
    rw [hact]
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    apply hbij.1
    change S.unflat _ 0 = S.unflat _ 0
    rw [hEq g v]
    exact (unflat_symAct (F := F) a E n hd _ _ hR v).symm
  -- invariance of the numerator and the denominator
  have hinvN : IsInv (matRepZ ρE) (I.numOf Q) := by
    intro g v hv
    rw [hnum] at hv ⊢
    change (S.unflat (((ρE g : GL (Fin N) (ZMod I.p)) : Matrix (Fin N) (Fin N) (ZMod I.p)) *ᵥ v) 0).2 = 0
    rw [hEq g v]
    change _ * (S.unflat v 0).2 * _ = 0
    rw [hv]; simp
  have hinvP : IsInv (matRepZ ρE) (I.denOf Q) := by
    intro g v hv
    rw [hden] at hv ⊢
    change (S.unflat (((ρE g : GL (Fin N) (ZMod I.p)) : Matrix (Fin N) (Fin N) (ZMod I.p)) *ᵥ v) 0).1 ∈ _ ∧
      (S.unflat (((ρE g : GL (Fin N) (ZMod I.p)) : Matrix (Fin N) (Fin N) (ZMod I.p)) *ᵥ v) 0).2 = 0
    rw [hEq g v]
    refine ⟨conj_mem_altSub _ hv.1, ?_⟩
    change _ * (S.unflat v 0).2 * _ = 0
    rw [hv.2]; simp
  have hle : I.denOf Q ≤ I.numOf Q := fun v hv => (hnum v).2 ((hden v).1 hv).2
  have hid : ∀ v : Fin N → ZMod I.p, I.matMap N N (idMatL N) v = v := by
    intro v
    simp [ReprRedInst.matMap, idMatL_dec]
  -- the classical witnesses: `H^1` and the binary target model
  have hwit : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      H1QuotZero ((matRepZ ρE).comp Φ) (I.numOf Q) (I.denOf Q) ∧
      ∃ Mo : BinaryTargetModel Fs, Mo.Valid ∧
        IsoAdd ((matRepZ ρE).comp Φ) (I.numOf Q) (I.denOf Q) Mo.rep Mo.num Mo.den := by
    intro Fs Φ hw
    obtain ⟨τ, P, Pi, hτ, hPQ, hQP, hrel⟩ := hwitR Fs Φ hw
    have : CharP F.K 2 := W3Cogen.charP_K F hp
    have : CharP (Fs ⟨a, ha⟩).K 2 := hp ▸ (inferInstance : CharP (Fs ⟨a, ha⟩).K I.p)
    have hk := hsp Fs Φ hw ha
    obtain ⟨J, hJ⟩ : ∃ J, (Fs ⟨a, ha⟩).form = .symplectic J := by
      rcases hF : (Fs ⟨a, ha⟩).form with _ | J | ⟨σ, H⟩ | Q
      all_goals rw [hF] at hk
      all_goals simp [W16Cogen.clKind] at hk
      exact ⟨J, rfl⟩
    have hiso : IsoAdd ((matRepZ ρE).comp Φ) (I.numOf Q) (I.denOf Q)
        (conjRepZ (ClProd.nat Fs ⟨a, ha⟩)) ⊤
        (altSub : Submodule (Fs ⟨a, ha⟩).K
          (Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n) (Fs ⟨a, ha⟩).K)).toAddSubgroup :=
      isoAdd_presented τ P Pi U.toAddMonoidHom hbij ((matRepZ ρE).comp Φ) (ρ.comp Φ)
        (ClProd.nat Fs ⟨a, ha⟩) (fun g v => by
          show U (((ρE (Φ g) : GL (Fin N) (ZMod I.p)) : Matrix (Fin N) (Fin N) (ZMod I.p)) *ᵥ v) = _
          rw [hρE]
          rfl) (I.numOf Q) (I.denOf Q) hnum hden hτ hPQ hQP hrel
    refine ⟨W3Cogen.h1QuotZero_of_isoAdd hiso (fun g v hv => hinvN (Φ g) v hv) (fun g X hX => ?_)
      (conjRepZ_nat_h1 hp Fs hw.1 ⟨a, ha⟩ J hJ), ?_⟩
    · rw [conjRepZ_apply]
      exact conj_mem_altSub _ hX
    · obtain ⟨Mo, hMo, hiso'⟩ := isoAdd_conj_mo Fs ⟨a, ha⟩ (by rw [hJ]; exact Or.inr (Or.inl rfl))
      exact ⟨Mo, hMo, isoAdd_trans hiso hiso'⟩
  have hMOK : I.ModelOK ⟨Q, Q, [], idMatL N, [], ⟨[S], []⟩, idMatL N⟩ ρE := by
    refine ⟨fun S' hS' => ?_, fun {_ _} => ?_⟩
    · rw [List.mem_singleton] at hS'
      subst hS'
      exact ⟨hFv, rfl⟩
    let M : ModelPres := ⟨[S], []⟩
    let ρ₁ : ∀ j : Fin M.s, I.grp →* GL (Fin (M.S j).a) (M.S j).L := fun j =>
      match j with
      | ⟨0, _⟩ => ρ
      | ⟨k + 1, h⟩ => absurd h (by change ¬ (k + 1 < 1); omega)
    let ρ₂ : ∀ j : Fin M.s, I.grp →* GL (Fin (M.S j).b) (M.S j).L := fun j =>
      match j with
      | ⟨0, _⟩ => ρ
      | ⟨k + 1, h⟩ => absurd h (by change ¬ (k + 1 < 1); omega)
    have h0 : (0 : ℕ) < M.s := Nat.one_pos
    have hj0 : ∀ j : Fin M.s, j = ⟨0, h0⟩ := fun j =>
      Fin.ext (show (j : ℕ) = 0 by have := j.2; change (j : ℕ) < 1 at this; omega)
    have hf : ∀ v : Fin N → ZMod I.p,
        (⟨[S], []⟩ : ModelPres).unflat (I.matMap (⟨[S], []⟩ : ModelPres).dim Q.dim (idMatL N) v)
          ⟨0, h0⟩ = S.unflat v 0 := by
      intro v
      change S.unflat (I.matMap N N (idMatL N) v) 0 = _
      rw [hid]
    have hMnum : ∀ y : M.Amb, y ∈ (⟨[S], []⟩ : ModelPres).num ↔ (y ⟨0, h0⟩).2 = 0 := by
      intro y
      simp only [ModelPres.num, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h; exact (symSum_num (y ⟨0, h0⟩)).1 (h ⟨0, h0⟩)
      · intro h j; rw [hj0 j]; exact (symSum_num (y ⟨0, h0⟩)).2 h
    have hrel0 : (⟨[S], []⟩ : ModelPres).relSub I.p = ⊥ := by
      simp [ModelPres.relSub]
    have hMden : ∀ y : M.Amb, y ∈ (⟨[S], []⟩ : ModelPres).den I.p ↔ (y ⟨0, h0⟩).1 ∈
        (altSub : Submodule F.K (Matrix (Fin n) (Fin n) F.K)) ∧ (y ⟨0, h0⟩).2 = 0 := by
      intro y
      simp only [ModelPres.den, hrel0, sup_bot_eq, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h; exact (symSum_den (y ⟨0, h0⟩)).1 (h ⟨0, h0⟩)
      · intro h j; rw [hj0 j]; exact (symSum_den (y ⟨0, h0⟩)).2 h
    refine ⟨ρ₁, ρ₂, fun j => ?_, fun j => ?_, fun j => ?_, fun h => absurd hp h, fun _ => ?_,
      ⟨fun x y => ?_, fun x hx => ?_, fun x hx => ?_, fun g x hx => ?_, fun x hx h0' => ?_,
        fun y hy => ?_⟩, fun Fs Φ hw j => ?_⟩
    · rw [hj0 j]
      refine ⟨ha, hbijE, fun g v => ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      exact (hρ g v).symm
    · rw [hj0 j]
      refine ⟨ha, hbijE, fun g v => ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      exact (hρ g v).symm
    · rw [hj0 j]
      refine ⟨show (3 : ℕ) ≤ 5 by norm_num, fun h => absurd h (show (3 : ℕ) ≠ 1 by norm_num),
        fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd h (show ¬ (4 : ℕ) ≤ 3 by norm_num)⟩
    · rw [hrel0]; exact bot_le
    · simp only [map_add]
      exact funext fun j => by rw [hj0 j]; exact unflat_add S _ _
    · beta_reduce; rw [hMnum, hf]; exact (hnum x).1 hx
    · beta_reduce; rw [hMden, hf]; exact (hden x).1 hx
    · have e : M.unflat (I.matMap M.dim Q.dim (idMatL N) (matRepZ ρE g x)) -
          M.rep ρ₁ ρ₂ g (M.unflat (I.matMap M.dim Q.dim (idMatL N) x)) = 0 := by
        funext j
        rw [hj0 j]
        change S.unflat (I.matMap N N (idMatL N) _) 0 -
          sqActHom ((ρ g : GL (Fin n) F.K) : Matrix (Fin n) (Fin n) F.K)
            (S.unflat (I.matMap N N (idMatL N) x) 0) = 0
        rw [hid, hid]
        change S.unflat (((ρE g : GL (Fin N) (ZMod I.p)) : Matrix (Fin N) (Fin N) (ZMod I.p)) *ᵥ x) 0 - _ = 0
        rw [hEq g x, sub_self]
      rw [e]
      exact zero_mem _
    · beta_reduce at h0'; rw [hMden, hf] at h0'
      exact (hden x).2 h0'
    · rw [hMnum] at hy
      refine ⟨U.symm (y ⟨0, h0⟩), (hnum _).2 ?_, ?_⟩
      · rw [← hU, AddEquiv.apply_symm_apply]; exact hy
      · have e : (⟨[S], []⟩ : ModelPres).unflat (I.matMap (⟨[S], []⟩ : ModelPres).dim Q.dim
            (idMatL N) (U.symm (y ⟨0, h0⟩))) - y = 0 := by
          funext j
          rw [hj0 j, Pi.sub_apply, Pi.zero_apply, hf, ← hU, AddEquiv.apply_symm_apply, sub_self]
        beta_reduce
        rw [e]
        exact zero_mem _
    · rw [hj0 j]
      refine ⟨hbasic Fs Φ hw, hbasic Fs Φ hw, fun _ => ⟨⟨a, ha⟩, false, rfl, hnF Fs Φ hw, ?_⟩⟩
      have hk := hsp Fs Φ hw ha
      obtain ⟨J, hJ⟩ : ∃ J, (Fs ⟨a, ha⟩).form = .symplectic J := by
        rcases hF : (Fs ⟨a, ha⟩).form with _ | J | ⟨σ, H⟩ | Q
        all_goals rw [hF] at hk
        all_goals simp [W16Cogen.clKind] at hk
        exact ⟨J, rfl⟩
      rw [hJ]
      exact Or.inr (Or.inl rfl)
  refine ⟨rfl, ?_, rfl, ρE, ρE, hpres, hpres, hinvN, hinvP, hinvN, hinvP, hle, hle,
    ⟨fun x hx => ?_, fun x hx => ?_, fun g x hx => ?_⟩, ?_,
    ⟨fun Fs Φ hw => ⟨fun h2 => absurd hp h2, fun _ => (hwit Fs Φ hw).2⟩, hMOK⟩,
    fun e he => absurd he List.not_mem_nil, fun y _ hy => ⟨fun e => e.elim0, ?_⟩,
    fun _ _ e => e.elim0⟩
  · change decMat (decFp I.p) N N (idMatL N) = scalarRect 1
    rw [idMatL_dec, W3Cogen.scalarRect_one]
  · change I.matMap N N (idMatL N) x ∈ _
    rw [hid]; exact hx
  · change I.matMap N N (idMatL N) x ∈ _
    rw [hid]; exact hx
  · change I.matMap N N (idMatL N) (((ρE g : GL _ _) : Matrix _ _ _) *ᵥ x) -
      ((ρE g : GL _ _) : Matrix _ _ _) *ᵥ I.matMap N N (idMatL N) x ∈ _
    rw [hid, hid, sub_self]
    exact zero_mem _
  · exact W3Cogen.h1QuotZero_of_comp_surj Φ0 hw0.2.2.1 (hwit Fs0 Φ0 hw0).1
  · change I.matMap N N (idMatL N) y ∈ _ at hy
    rw [hid] at hy
    have : IsEmpty (Fin ([] : List (Option (ℕ × Bool) × ℕ × FMat)).length) := ⟨fun e => e.elim0⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    exact hy


theorem symOut_twoTargetFacts (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime] (hp : I.p = 2)
    (a : ℕ) (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true) (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsp : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, W16Cogen.clKind (Fs ⟨a, ha⟩).form = .Sp) :
    W8Cogen.TwoTargetFacts I (symOut I (fieldData I)) := by
  classical
  -- the factor of the block
  obtain ⟨c0, hc0, -⟩ := h2
  obtain ⟨hc0ne, hc0a⟩ := (W12Cogen.blockB_iff a c0).1 (hZ c0 hc0)
  have ha : a < I.t := by
    obtain ⟨f0, hf0⟩ := List.exists_mem_of_ne_nil c0 hc0ne
    rw [← hc0a f0 hf0]; exact hI.factors c0 hc0 f0 hf0
  have hfac : facOf (shapeT I.shape) = a := by
    obtain ⟨c1, rest, hsh⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hc0)
    obtain ⟨hc1ne, hc1a⟩ := (W12Cogen.blockB_iff a c1).1 (hZ c1 (hsh ▸ List.mem_cons_self))
    obtain ⟨f1, rest1, hc1⟩ := List.exists_cons_of_ne_nil hc1ne
    have := hc1a f1 (hc1 ▸ List.mem_cons_self)
    simp [facOf, shapeT, hsh, hc1, toT, this]
  have hfd : fdAt (fieldData I) a = fieldOf I.p (I.d a) I.budget (facMats I.gens a) := by
    rw [fdAt, fieldData, List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map,
      List.getElem_range]
  have hFv : (coordField I.p (iPoly I a)).Valid := field_valid I hI ha
  have : Fact (Irreducible (coordField I.p (iPoly I a)).toPoly) := ⟨hFv.irreducible⟩
  have hout : symOut I (fieldData I) =
      ⟨⟨2 * (iN I a * iN I a * (coordField I.p (iPoly I a)).deg), I.gens.map fun r =>
          symAct I.p (iN I a) (coordField I.p (iPoly I a)).deg
            (rhoL I.p (I.d a) (iE I a) (r.getD a [])),
          symNum (iN I a) (coordField I.p (iPoly I a)).deg,
          symDen (iN I a) (coordField I.p (iPoly I a)).deg⟩,
        ⟨2 * (iN I a * iN I a * (coordField I.p (iPoly I a)).deg), I.gens.map fun r =>
          symAct I.p (iN I a) (coordField I.p (iPoly I a)).deg
            (rhoL I.p (I.d a) (iE I a) (r.getD a [])),
          symNum (iN I a) (coordField I.p (iPoly I a)).deg,
          symDen (iN I a) (coordField I.p (iPoly I a)).deg⟩, [],
        idMatL (2 * (iN I a * iN I a * (coordField I.p (iPoly I a)).deg)), [],
        ⟨[symSum I.p a (iPoly I a) (iN I a) (iE I a)], []⟩,
        idMatL (2 * (iN I a * iN I a * (coordField I.p (iPoly I a)).deg))⟩ := by
    unfold symOut
    simp only [hfac, hfd]
    rfl
  rw [hout]
  have hFv' := hFv
  obtain ⟨Fs0, Φ0, hw0⟩ := hI.classical
  have hd : I.d a = iN I a * (coordField I.p (iPoly I a)).deg := by
    let _ : Algebra (ZMod I.p) (Fs0 ⟨a, ha⟩).K := ZMod.algebra (Fs0 ⟨a, ha⟩).K I.p
    obtain ⟨-, -, -, -, -, hd, -⟩ := witness_key I hI hw0 ha
    exact hd
  exact symOut_core I hI hp a ha (iPoly I a) (iN I a) (iE I a) hFv' hd (natRep I hI ha)
    (coordOK I hI ha).bij (fun g y => natRep_mulVec I hI ha g y)
    (fun Fs Φ hw => natRep_witness I hI ha Fs Φ hw)
    (fun Fs Φ hw => isBasicRep_nat I hI ha Fs Φ hw)
    (fun Fs Φ hw => by
      let _ : Algebra (ZMod I.p) (Fs ⟨a, ha⟩).K := ZMod.algebra (Fs ⟨a, ha⟩).K I.p
      obtain ⟨-, -, -, -, hn, -⟩ := witness_key I hI hw ha
      exact hn) hsp

end GroupIso.W20CogenSpO
