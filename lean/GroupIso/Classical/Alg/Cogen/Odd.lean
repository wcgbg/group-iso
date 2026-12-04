import GroupIso.Classical.Alg.ReprRed
import GroupIso.Classical.Alg.Cogen.Dual

/-!
# The odd-characteristic cogenerator: everything but the construction

The odd case of the proof of `family:representation-reduction`: once the
explicit injective cogenerator `I = B/C` is computed as an odd-characteristic target model in
explicit coordinates (Definition `family:odd-target-models`), the rest of the
proof is formal:

* "Writing this presentation as `I = B/C`, its denominator satisfies `C ≤ B^D`.
  Theorem `family:odd-whole-hom` therefore gives `H^1(D, I) = 0`" (`family:representation-reduction`):
  `h1QuotZero_of_isoAdd`, `h1QuotZero_of_comp_surj`;
* "set `E = I` and `π = id_I`. The kernel is zero and has the empty degree-one presentation"
  (`family:representation-reduction`);
* clause (ii) of the theorem, the abstract odd-characteristic target model for every classical
  witness, is read off the explicit coordinates (`oddTargetModel_of_modelOK`): a kind-`0` summand
  `A ↦ ρ₁(g) A ρ₂(g)ᵀ` of the presented model is `Hom(X, Y)` with `ρ_Y = ρ₁` and `ρ_X = ρ₂^{-t}`
  (`family:odd-target-models`), a basic module by `isBasicRep_dual`.

`OddModelFacts` lists what the construction must provide; `specCore_of_oddModelFacts` derives the
specification apart from `ι` (`ReprRedInst.SpecCore`).
-/

namespace GroupIso.Classical.W3Cogen

open Matrix GroupIso.Classical

/-! ### First cohomology along isomorphisms of subquotients and of groups -/

section Cohom

variable {D D' W W' : Type*} [Group D] [Group D'] [AddCommGroup W] [AddCommGroup W']

/-- `H^1` vanishing transfers along an equivariant isomorphism of subquotients `N/P ≅ N'/P'`
(with `N` and `P'` invariant). -/
theorem h1QuotZero_of_isoAdd {ρ : Representation ℤ D W} {N P : AddSubgroup W}
    {ρ' : Representation ℤ D W'} {N' P' : AddSubgroup W'} (hiso : IsoAdd ρ N P ρ' N' P')
    (hN : IsInv ρ N) (hP' : IsInv ρ' P') (h : H1QuotZero ρ' N' P') : H1QuotZero ρ N P := by
  obtain ⟨f, ⟨hfN, hfP, hfe⟩, hinj, hsurj⟩ := hiso
  intro c hcN hc
  obtain ⟨b', hb'N, hb'⟩ := h (fun g => f (c g)) (fun g => hfN _ (hcN g)) (fun g k => by
    have h1 := hfP _ (hc g k)
    have h2 := hfe g _ (hcN k)
    have e : f (c (g * k)) - (f (c g) + ρ' g (f (c k))) =
        f (c (g * k) - (c g + ρ g (c k))) + (f (ρ g (c k)) - ρ' g (f (c k))) := by
      simp only [map_sub, map_add]; abel
    rw [e]
    exact P'.add_mem h1 h2)
  obtain ⟨b, hbN, hbb'⟩ := hsurj b' hb'N
  refine ⟨b, hbN, fun g => hinj _ (N.sub_mem (hcN g) (N.sub_mem (hN g b hbN) hbN)) ?_⟩
  have e1 := hb' g
  have e2 := hfe g b hbN
  have e3 := hP' g _ hbb'
  have e : f (c g - (ρ g b - b)) = (f (c g) - (ρ' g b' - b')) - (f (ρ g b) - ρ' g (f b)) -
      ρ' g (f b - b') + (f b - b') := by
    simp only [map_sub]; abel
  rw [e]
  exact P'.add_mem (P'.sub_mem (P'.sub_mem e1 e2) e3) hbb'

/-- `H^1` vanishing for the pullback along a surjection of groups gives `H^1` vanishing. -/
theorem h1QuotZero_of_comp_surj {ρ : Representation ℤ D W} {N P : AddSubgroup W} (Φ : D' →* D)
    (hΦ : Function.Surjective Φ) (h : H1QuotZero (ρ.comp Φ) N P) : H1QuotZero ρ N P := by
  intro c hcN hc
  obtain ⟨b, hbN, hb⟩ := h (fun g => c (Φ g)) (fun g => hcN _)
    (fun g k => by simpa [map_mul] using hc (Φ g) (Φ k))
  refine ⟨b, hbN, fun g => ?_⟩
  obtain ⟨g', rfl⟩ := hΦ g
  simpa using hb g'

end Cohom

/-! ### Presented fields and kind-zero summands -/

theorem finite_K (F : FieldPres) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] : Finite F.K := by
  have hf : F.toPoly ≠ 0 := (Fact.out : Irreducible F.toPoly).ne_zero
  have : Module.Finite (ZMod F.p) F.K := (AdjoinRoot.powerBasis hf).finite
  exact Module.finite_of_finite (ZMod F.p)

theorem charP_K (F : FieldPres) [Fact F.p.Prime] [Fact (Irreducible F.toPoly)] {p : ℕ}
    (hp : F.p = p) : CharP F.K p := by
  have : CharP F.K F.p := charP_of_injective_algebraMap (algebraMap (ZMod F.p) F.K).injective _
  exact hp ▸ this

theorem sumPres_num_kind0 (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (h : S.kind = 0) : S.num = (⊤ : AddSubgroup S.Mat).prod ⊥ := by
  unfold SumPres.num
  rw [h]

theorem sumPres_den_kind0 (S : SumPres) [Fact S.field.p.Prime] [Fact (Irreducible S.field.toPoly)]
    (h : S.kind = 0) : S.den = ⊥ := by
  unfold SumPres.den
  rw [h]

theorem scalarRect_one {R : Type*} [Zero R] [One R] (n : ℕ) :
    (scalarRect 1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext x y
  simp [scalarRect, Matrix.one_apply, Fin.ext_iff]

/-! ### The abstract target model from the explicit coordinates -/

section Witness

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- **Clause (ii) from the explicit coordinates** (`family:odd-target-models`): for odd `p`,
an explicit target model (`ReprRedInst.ModelOK`: kind-`0` summands, relations `C ≤ Σ`, basic
modules for every classical witness) yields, for every classical witness `(Fs, Φ)`, an abstract
odd-characteristic target model `B/C` (`OddTargetModel`) isomorphic to `E`. The summand `j` is
`Hom(X_j, Y_j)` with `ρ_{Y_j} = ρ₁ j ∘ Φ` and `ρ_{X_j} = (ρ₂ j ∘ Φ)^{-t}`; `C` is the image of the
listed relations in the first copies. -/
theorem oddTargetModel_of_modelOK (hp : I.p ≠ 2) (o : ReprRedOut)
    (ρE : I.grp →* GL (Fin o.modE.dim) (ZMod I.p)) (hOK : I.ModelOK o ρE)
    (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp) (hw : I.ClassicalWitness Fs Φ) :
    ∃ Mo : OddTargetModel Fs,
      IsoAdd ((matRepZ ρE).comp Φ) (I.numOf o.modE) (I.denOf o.modE) Mo.rep ⊤ Mo.C := by
  obtain ⟨hfld, hM⟩ := hOK
  have hV : ∀ j : Fin o.model.s, (o.model.S j).field.Valid ∧ (o.model.S j).field.p = I.p :=
    fun j => hfld _ (List.getElem_mem _)
  have : ∀ j, Fact (o.model.S j).field.p.Prime := fun j => ⟨(hV j).1.prime⟩
  have : ∀ j, Fact (Irreducible (o.model.S j).field.toPoly) := fun j => ⟨(hV j).1.irreducible⟩
  obtain ⟨ρ₁, ρ₂, -, -, -, hodd, -, hiso, hbas⟩ := hM
  obtain ⟨hk0, hrel⟩ := hodd hp
  have hb := hbas Fs Φ hw
  set M := o.model with hMdef
  let Hs : HomSum Fs :=
    { s := M.s
      L := fun j => (M.S j).L
      field := fun _ => inferInstance
      fintype := fun j => @Fintype.ofFinite _ (finite_K (M.S j).field)
      charP := fun j => charP_K (M.S j).field (hV j).2
      a := fun j => (M.S j).a
      b := fun j => (M.S j).b
      ρX := fun j => (dualHom _).comp ((ρ₂ j).comp Φ)
      ρY := fun j => (ρ₁ j).comp Φ
      basicX := fun j => isBasicRep_dual Fs _ (hb j).2.1
      basicY := fun j => (hb j).1 }
  let P1 : M.Amb →+ Hs.B :=
    { toFun := fun A j => (A j).1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hP1 : ∀ (g : ClProd Fs) (A : M.Amb), Hs.rep g (P1 A) = P1 (M.rep ρ₁ ρ₂ (Φ g) A) := by
    intro g A
    funext j
    simp only [HomSum.rep, twoSidedRep_apply, MonoidHom.comp_apply]
    rfl
  -- the numerator and denominator of the presented model
  have hnum : ∀ A : M.Amb, A ∈ M.num ↔ ∀ j, (A j).2 = 0 := by
    intro A
    simp only [ModelPres.num, AddSubgroup.mem_pi, Set.mem_univ, true_implies,
      sumPres_num_kind0 _ (hk0 _), AddSubgroup.mem_prod, AddSubgroup.mem_top, true_and,
      AddSubgroup.mem_bot]
  have hden : M.den I.p = M.relSub I.p := by
    refine le_antisymm (sup_le (fun A hA => ?_) le_rfl) le_sup_right
    have : A = 0 := by
      funext j
      have : A j ∈ (M.S j).den := hA j (Set.mem_univ _)
      rwa [sumPres_den_kind0 _ (hk0 j), AddSubgroup.mem_bot] at this
    rw [this]
    exact zero_mem _
  have hrel2 : ∀ A ∈ M.relSub I.p, ∀ j, (A j).2 = 0 := by
    intro A hA j
    have := ((AddSubgroup.mem_inf.1 (hrel hA)).1 j (Set.mem_univ _))
    exact AddSubgroup.mem_bot.1 (AddSubgroup.mem_prod.1 this).2
  let Mo : OddTargetModel Fs :=
    { toHomSum := Hs
      C := (M.relSub I.p).map P1
      C_le := by
        rintro _ ⟨A, hA, rfl⟩
        obtain ⟨hsc, hfix⟩ := AddSubgroup.mem_inf.1 (hrel hA)
        refine AddSubgroup.mem_inf.2 ⟨fun j _ => (AddSubgroup.mem_prod.1 (hsc j trivial)).1, ?_⟩
        intro g
        change Hs.rep g (P1 A) = P1 A
        rw [hP1]
        exact congrArg P1 (hfix (Φ g)) }
  obtain ⟨hadd, hfN, hfP, hfe, hinj, hsurj⟩ := hiso
  set fM := fun v => M.unflat (I.matMap M.dim o.modE.dim o.toModel v) with hfM
  let F : (Fin o.modE.dim → ZMod I.p) →+ Hs.B := P1.comp (AddMonoidHom.mk' fM hadd)
  have hF : ∀ v, F v = P1 (fM v) := fun _ => rfl
  refine ⟨Mo, F, ⟨fun _ _ => AddSubgroup.mem_top _, fun x hx => ⟨fM x, hden ▸ hfP x hx, rfl⟩,
    fun g x hx => ?_⟩, fun x hx hFx => ?_, fun y _ => ?_⟩
  · refine ⟨fM ((matRepZ ρE) (Φ g) x) - M.rep ρ₁ ρ₂ (Φ g) (fM x), hden ▸ hfe (Φ g) x hx, ?_⟩
    change P1 _ = F ((matRepZ ρE) (Φ g) x) - Hs.rep g (F x)
    rw [hF, hF, hP1, map_sub]
  · obtain ⟨c, hc, hcx⟩ := hFx
    have hxc : fM x = c := by
      have h2 := (hnum _).1 (hfN x hx)
      funext j
      refine Prod.ext (congrFun hcx j).symm ?_
      rw [h2 j, hrel2 c hc j]
    exact hinj x hx (hden ▸ hxc ▸ hc)
  · let Y : M.Amb := fun j => (y j, 0)
    obtain ⟨x, hx, hxY⟩ := hsurj Y ((hnum Y).2 fun _ => rfl)
    exact ⟨x, hx, ⟨fM x - Y, hden ▸ hxY, by rw [map_sub]; rfl⟩⟩

end Witness

/-! ### The specification apart from `ι` -/

/-- **What the odd-characteristic construction provides** (`family:representation-reduction`): `E = I`, `π`
the identity matrix, an empty kernel presentation, a representation of `D` on `I` agreeing with
the listed generator matrices that preserves the numerator and the denominator, and the explicit
coordinates of an odd-characteristic target model (`ReprRedInst.ModelOK`, which for odd `p` asks
for kind-`0` summands `Hom(X_j, Y_j)` of basic modules and relations `C ≤ Σ`). -/
def OddModelFacts (I : ReprRedInst) [Fact I.p.Prime] (o : ReprRedOut) : Prop :=
  o.modE = o.modI ∧ decMat (decFp I.p) o.modE.dim o.modI.dim o.pi = scalarRect 1 ∧ o.ker = [] ∧
  ∃ ρ : I.grp →* GL (Fin o.modE.dim) (ZMod I.p), I.PresRep o.modE ρ ∧
    IsInv (matRepZ ρ) (I.numOf o.modE) ∧ IsInv (matRepZ ρ) (I.denOf o.modE) ∧
    I.denOf o.modE ≤ I.numOf o.modE ∧ I.ModelOK o ρ

/-- **The odd case from the explicit target model** (`family:representation-reduction`): for odd `p`, the
facts `OddModelFacts` give the specification of `family:representation-reduction` apart from `ι`.
`H^1(D, I) = 0` follows from `family:odd-whole-hom` (`family_odd_whole_hom`) through the abstract
target model of a classical witness (`oddTargetModel_of_modelOK`); `π = id` and the kernel
clauses hold trivially. -/
theorem specCore_of_oddModelFacts (I : ReprRedInst) (hI : I.Valid) [Fact I.p.Prime]
    (hp : I.p ≠ 2) (o : ReprRedOut) (h : OddModelFacts I o) : I.SpecCore o := by
  obtain ⟨modI, modE, iota, pi, ker, model, toModel⟩ := o
  obtain ⟨hEI, hpi, hker, ρ, hpres, hinvN, hinvP, hle, hOK⟩ := h
  dsimp only at hEI hpi hker
  subst hEI hker
  have hid : ∀ v, I.matMap modE.dim modE.dim pi v = v := by
    intro v
    simp [ReprRedInst.matMap, hpi, scalarRect_one]
  have hwit := fun Fs Φ hw => oddTargetModel_of_modelOK I hp _ ρ hOK Fs Φ hw
  refine ⟨ρ, ρ, hpres, hpres, hinvN, hinvP, hinvN, hinvP, hle, hle, ⟨fun x hx => ?_,
    fun x hx => ?_, fun g x hx => ?_⟩, ?_, ⟨fun Fs Φ hw => ⟨fun _ => ⟨rfl, hpi, hwit Fs Φ hw⟩,
    fun h2 => absurd h2 hp⟩, hOK⟩, fun e he => absurd he List.not_mem_nil,
    fun y _ hy => ⟨fun e => e.elim0, ?_⟩, fun _ _ e => e.elim0⟩
  · rw [hid]; exact hx
  · rw [hid]; exact hx
  · rw [hid, hid, sub_self]; exact zero_mem _
  · obtain ⟨Fs, Φ, hw⟩ := hI.classical
    obtain ⟨Mo, hMo⟩ := hwit Fs Φ hw
    have h1 := (family_odd_whole_hom hp Fs hw.1 Mo.toHomSum Mo.C
      (Mo.C_le.trans inf_le_right)).2
    refine h1QuotZero_of_comp_surj Φ hw.2.2.1 (h1QuotZero_of_isoAdd hMo
      (fun g x hx => hinvN (Φ g) x hx) (fun g x hx => ?_) h1)
    have hfix := (AddSubgroup.mem_inf.1 (Mo.C_le hx)).2 g
    change Mo.rep g x = x at hfix
    rw [hfix]
    exact hx
  · simpa [hid] using hy

end GroupIso.Classical.W3Cogen
