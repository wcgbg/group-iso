import GroupIso.Deg2.Cl2.Dual
import GroupIso.Deg2.Cl2.Kap
import GroupIso.Deg2.Cl2.Coords

/-!
# The classical witness of the setup step

Supporting mathematics for the setup step of `prop:deg2-classical` (`app:classical-transporter`): when
distinct argument spaces belong to distinct factors of the product cover, the group
`D = ⟨(ρ_i(g))_i⟩` of `family:representation-reduction` is the product of the classical groups
of the used factors, acting on the argument spaces as on natural modules
(`ReprRedInst.ClassicalWitness`).

* `witness_of_rel`: an abstract criterion. If a surjection `κπ : C → D` and a surjection
  `R : C → ∏_i G_i` satisfy `κπ(x)_i ∘ ψ_i = ψ_i ∘ R(x)_i` for additive bijections `ψ_i`, then
  `D ≅ ∏_i G_i` compatibly with the `ψ_i`.
* `jOf`, `fsOf`, `rOf`: the factor of each argument space, the factors as `ClFactor`s, and the map
  `R : ∏_j G_j → ∏_i G_{j(i)}`, `x ↦ (θ_i(x_{j(i)}))_i` (`θ_i` from `Cl2/Dual.lean`).
* `act_rel`: the relation `κπ(x)_i ∘ ψ_i = ψ_i ∘ R(x)_i` for `κπ = κ ∘ π_cov`, with
  `ψ_i = e_i^{-1} ∘ (·)^{[r_i]} ∘ L_i` (`e_i` the supplied coordinates, `r_i` the supplied twist),
  from `ClassicalQTMTInst.ActionOK`.
* `rOf_surj`: `R` is onto, since the `j(i)` are distinct.
* `classical_witness`: the classical promise of `toRR`.
-/

namespace GroupIso.Deg2.Cl2

open GroupIso.Classical Matrix GroupIso.Deg2.Cl

/-! ### An abstract criterion -/

section Abstract

variable {I : ReprRedInst} {Fs : Fin I.t → ClFactor I.p}

theorem matrix_eq_of_mulVec {R : Type*} [CommSemiring R] {n : ℕ}
    {M N : Matrix (Fin n) (Fin n) R} (h : ∀ w, M *ᵥ w = N *ᵥ w) : M = N :=
  Matrix.toLin'.injective (LinearMap.ext h)

/-- **The abstract criterion for the classical witness.** -/
theorem witness_of_rel (hFs : ClProd.Stable Fs)
    (ψ : ∀ i, (Fin (Fs i).n → (Fs i).K) ≃+ (Fin (I.d i) → ZMod I.p))
    {Cv : Type*} [Group Cv] (κπ : Cv →* I.grp) (hκπ : Function.Surjective κπ)
    (R : Cv →* ClProd Fs) (hR : Function.Surjective R)
    (hrel : ∀ x i v, ((((κπ x : I.grp) : I.Amb) i : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ ψ i v =
      ψ i (((ClProd.nat Fs i (R x) : GL _ _) : Matrix _ _ (Fs i).K) *ᵥ v)) :
    ∃ Φ : ClProd Fs →* I.grp, I.ClassicalWitness Fs Φ := by
  have hdet : ∀ x y, R x = R y → κπ x = κπ y := by
    intro x y hxy
    apply Subtype.ext
    funext i
    apply Units.ext
    refine matrix_eq_of_mulVec fun w => ?_
    obtain ⟨v, rfl⟩ := (ψ i).surjective w
    rw [hrel, hrel, hxy]
  set s := Function.surjInv hR with hs_def
  have hs : ∀ g, R (s g) = g := Function.surjInv_eq hR
  let Φ : ClProd Fs →* I.grp :=
    { toFun := fun g => κπ (s g)
      map_one' := by rw [hdet (s 1) 1 (by rw [hs, map_one]), map_one]
      map_mul' := fun g h => by
        rw [← map_mul, hdet (s (g * h)) (s g * s h) (by rw [map_mul, hs, hs, hs])] }
  refine ⟨Φ, hFs, ?_, ?_, ψ, ?_⟩
  · intro g h hgh
    funext i
    apply Subtype.ext
    apply Units.ext
    refine matrix_eq_of_mulVec fun v => (ψ i).injective ?_
    have e1 := hrel (s g) i v
    have e2 := hrel (s h) i v
    rw [hs] at e1 e2
    have hgh' : κπ (s g) = κπ (s h) := hgh
    rw [hgh'] at e1
    exact e1.symm.trans e2
  · intro d
    obtain ⟨x, rfl⟩ := hκπ d
    exact ⟨R x, hdet _ _ (hs _)⟩
  · intro g i v
    have := hrel (s g) i v
    rw [hs] at this
    exact this

end Abstract

/-! ### The factors of the argument spaces -/

section Inst

variable (I : ClassicalQTMTInst)

/-- The factor index of an argument space is in range. -/
theorem factorOf_lt (hI : I.Valid) {i : ℕ} (hi : i < I.qtmt.dims.length) :
    (I.factorOf.getD i (0, false)).1 < I.cp.factors.length := by
  obtain ⟨π, -, -, -, hact⟩ := hI.cover
  obtain ⟨ρ, hρ⟩ := hI.qtmt.2.2.rep
  obtain ⟨j, hj, -⟩ := hact ρ hρ i hi
  rw [hj]
  exact j.2

/-- The factor `j(i)` of the argument space `i`. -/
def jOf (hI : I.Valid) (i : Fin I.qtmt.dims.length) : I.cp.ι :=
  ⟨_, factorOf_lt I hI i.2⟩

/-- Whether the argument space `i` is a dual. -/
def δOf (i : ℕ) : Bool := (I.factorOf.getD i (0, false)).2

theorem factor_valid (hI : I.Valid) (j : I.cp.ι) :
    (I.cp.factors[j]).Valid ∧ (I.cp.factors[j]).field.p = I.qtmt.field.p :=
  hI.cp.factors _ (List.getElem_mem _)

theorem factor_stable (hI : I.Valid) (j : I.cp.ι) : (I.cp.factors[j]).Stable :=
  hI.stable _ (List.getElem_mem _)

/-- With distinct factors, `j` is injective. -/
theorem jOf_inj (hI : I.Valid) (hd : (I.factorOf.map Prod.fst).Nodup) :
    Function.Injective (jOf I hI) := by
  intro i i' h
  have hl := hI.factorOf_len
  have hi : (i : ℕ) < (I.factorOf.map Prod.fst).length := by simp [hl]
  have hi' : (i' : ℕ) < (I.factorOf.map Prod.fst).length := by simp [hl]
  have e : (I.factorOf.map Prod.fst)[(i : ℕ)] = (I.factorOf.map Prod.fst)[(i' : ℕ)] := by
    have := congrArg Fin.val h
    simp only [jOf] at this
    rw [List.getD_eq_getElem _ _ (by rw [hl]; exact i.2),
      List.getD_eq_getElem _ _ (by rw [hl]; exact i'.2)] at this
    simpa using this
  exact Fin.ext ((List.Nodup.getElem_inj_iff hd).1 e)

/-- The factors of the argument spaces, as classical factors. -/
noncomputable def fsOf (hI : I.Valid) : Fin (toRR I.qtmt).t → ClFactor (toRR I.qtmt).p :=
  fun i => toClFactor (I.cp.factors[jOf I hI i]) _ (factor_valid I hI _).1 (factor_valid I hI _).2

theorem fsOf_derived (hI : I.Valid) (i : Fin (toRR I.qtmt).t) :
    (fsOf I hI i).form.derived = (I.cp.factors[jOf I hI i]).group :=
  toClFactor_derived _ _

theorem fsOf_stable (hI : I.Valid) : ClProd.Stable (fsOf I hI) := fun _ =>
  toClFactor_valid (factor_valid I hI _).1 (factor_valid I hI _).2 (factor_stable I hI _)

/-- `R : ∏_j G_j → ∏_i G_{j(i)}`, `x ↦ (θ_i(x_{j(i)}))_i`. -/
noncomputable def rOf (hI : I.Valid) : I.cp.Cover →* ClProd (fsOf I hI) :=
  MonoidHom.pi fun i =>
    ((thetaOf (I.cp.factors[jOf I hI i]) (δOf I i)).comp
      ((I.cp.factors[jOf I hI i]).group.subtype.comp
        (Pi.evalMonoidHom (fun j : I.cp.ι => ↥(I.cp.factors[j]).group) (jOf I hI i)))).codRestrict
      _ fun x => (fsOf_derived I hI i).ge (thetaOf_mem _ (x _).2)

theorem rOf_apply (hI : I.Valid) (x : I.cp.Cover) (i : Fin (toRR I.qtmt).t) :
    (rOf I hI x i).1 = thetaOf (I.cp.factors[jOf I hI i]) (δOf I i) (x (jOf I hI i)).1 := rfl

/-- **`R` is onto** when the factors `j(i)` are distinct. -/
theorem rOf_surj (hI : I.Valid) (hd : (I.factorOf.map Prod.fst).Nodup) :
    Function.Surjective (rOf I hI) := by
  classical
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← Subgroup.pi_top Set.univ, Subgroup.pi_le_iff]
  rintro i - ⟨y, -, rfl⟩
  have hy : y.1 ∈ (I.cp.factors[jOf I hI i]).group := (fsOf_derived I hI i).le y.2
  obtain ⟨z, hz, hzy⟩ := thetaOf_surj (δOf I i) hy
  refine ⟨Pi.mulSingle (jOf I hI i) ⟨z, hz⟩, ?_⟩
  funext i'
  by_cases h : i' = i
  · subst h
    apply Subtype.ext
    rw [rOf_apply, Pi.mulSingle_eq_same]
    simp only [MonoidHom.coe_mulSingle, Pi.mulSingle_eq_same]
    exact hzy
  · apply Subtype.ext
    rw [rOf_apply, Pi.mulSingle_eq_of_ne (fun e => h (jOf_inj I hI hd e))]
    simp only [MonoidHom.coe_mulSingle, Pi.mulSingle_eq_of_ne h]
    exact map_one _

/-- The identification `L` of a factor as an additive equivalence. -/
noncomputable def lEquiv (F : ClassicalFactor) (hF : F.Valid) (δ : Bool) :
    (Fin F.n → F.K) ≃+ (Fin F.n → F.K) :=
  haveI : Fact F.field.p.Prime := ⟨hF.field.prime⟩
  haveI : Fact (Irreducible F.field.toPoly) := ⟨hF.field.irreducible⟩
  haveI : CharP F.K F.field.p := charP_K
  letI := fintypeK hF.field
  AddEquiv.ofBijective (Lmap F δ) (Lmap_bij hF δ)

theorem lEquiv_rel (F : ClassicalFactor) (hF : F.Valid) (δ : Bool) {g : GL (Fin F.n) F.K}
    (hg : g ∈ F.group) (v : Fin F.n → F.K) :
    (if δ then ((g⁻¹ : GL (Fin F.n) F.K).val)ᵀ else g.val) *ᵥ lEquiv F hF δ v =
      lEquiv F hF δ ((thetaOf F δ g).val *ᵥ v) := by
  have : Fact F.field.p.Prime := ⟨hF.field.prime⟩
  have : Fact (Irreducible F.field.toPoly) := ⟨hF.field.irreducible⟩
  have : CharP F.K F.field.p := charP_K
  let _ := fintypeK hF.field
  exact Lmap_rel hF δ hg v

/-- **The action relation** (from `ClassicalQTMTInst.ActionOK`): for every representation `ρ`
with the listed values, there are additive bijections `ψ_i` with
`ρ_i(π(x)) ∘ ψ_i = ψ_i ∘ R(x)_i`, namely `ψ_i = e_i^{-1} ∘ (·)^{[r_i]} ∘ L_i`. -/
theorem act_rel (hI : I.Valid) {π : I.cp.Cover →* I.qtmt.H} (hact : ∀ ρ,
      I.qtmt.RepOK (decFp I.qtmt.field.p) ρ → I.ActionOK π ρ)
    {ρ : Reps I.qtmt} (hρ : I.qtmt.RepOK (decFp I.qtmt.field.p) ρ) :
    ∃ ψ : ∀ i : Fin (toRR I.qtmt).t,
        (Fin (fsOf I hI i).n → (fsOf I hI i).K) ≃+ (Fin (I.qtmt.d i) → ZMod I.qtmt.field.p),
      ∀ x (i : Fin (toRR I.qtmt).t) v, ρ i (π x) *ᵥ ψ i v =
        ψ i (((ClProd.nat (fsOf I hI) i (rOf I hI x) : GL _ _) : Matrix _ _ (fsOf I hI i).K) *ᵥ v) := by
  have key : ∀ i : Fin (toRR I.qtmt).t, ∃ ψi :
      (Fin (fsOf I hI i).n → (fsOf I hI i).K) ≃+ (Fin (I.qtmt.d i) → ZMod I.qtmt.field.p),
      ∀ x v, ρ i (π x) *ᵥ ψi v =
        ψi (((ClProd.nat (fsOf I hI) i (rOf I hI x) : GL _ _) : Matrix _ _ (fsOf I hI i).K) *ᵥ v) := by
    intro i
    obtain ⟨j, hj, hbij, he⟩ := hact ρ hρ i i.2
    have hjj : j = jOf I hI i := Fin.ext hj.symm
    subst hjj
    have hF := (factor_valid I hI (jOf I hI i)).1
    have hP := (factor_valid I hI (jOf I hI i)).2
    have : Fact (I.cp.factors[jOf I hI i]).field.p.Prime := ⟨hF.field.prime⟩
    have : Fact (Irreducible (I.cp.factors[jOf I hI i]).field.toPoly) := ⟨hF.field.irreducible⟩
    have : CharP (I.cp.factors[jOf I hI i]).K (I.cp.factors[jOf I hI i]).field.p := charP_K
    have : NeZero I.qtmt.field.p := ⟨hP ▸ hF.field.prime.ne_zero⟩
    let _ := fintypeK hF.field
    let e := AddEquiv.ofBijective (coordHom hP (I.coordOf i)) hbij
    refine ⟨(lEquiv _ hF (δOf I i)).trans ((frobV (I.twistOf i)).trans e.symm), fun x v => ?_⟩
    apply e.injective
    change coordHom hP (I.coordOf i) _ = coordHom hP (I.coordOf i) _
    simp only [coordHom_apply]
    have hfun : (fun a : (I.cp.factors[jOf I hI i]).K => a ^ I.qtmt.field.p ^ I.twistOf i) =
        fun a => a ^ (I.cp.factors[jOf I hI i]).field.p ^ I.twistOf i := by
      have hpow : I.qtmt.field.p ^ I.twistOf i =
          (I.cp.factors[jOf I hI i]).field.p ^ I.twistOf i := by rw [hP]
      funext a
      rw [hpow]
    rw [he x, hfun]
    change _ *ᵥ e (e.symm _) = e (e.symm _)
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact (frobV_mulVec _ _ _).trans
      (congrArg (frobV (I.twistOf i)) (lEquiv_rel _ hF (δOf I i) (x (jOf I hI i)).2 v))
  choose ψ hψ using key
  exact ⟨ψ, fun x i v => hψ i x v⟩

/-- **The classical promise of `toRR`** (`app:classical-transporter`): with distinct factors, `D` is
the product of the classical groups of the used factors, acting on the argument spaces as on
natural modules. -/
theorem classical_witness (hI : I.Valid) (hd : (I.factorOf.map Prod.fst).Nodup) :
    ∃ (Fs : Fin (toRR I.qtmt).t → ClFactor (toRR I.qtmt).p) (Φ : ClProd Fs →* (toRR I.qtmt).grp),
      (toRR I.qtmt).ClassicalWitness Fs Φ := by
  obtain ⟨π, hπs, -, -, hact⟩ := hI.cover
  obtain ⟨ρ, hρ⟩ := hI.qtmt.2.2.rep
  obtain ⟨ψ, hψ⟩ := act_rel I hI hact hρ
  refine ⟨fsOf I hI, witness_of_rel (fsOf_stable I hI) ψ ((kap I.qtmt hρ).comp π)
    ((kap_surj hρ hI.qtmt.2.2).comp hπs) (rOf I hI) (rOf_surj I hI hd) fun x i v => ?_⟩
  rw [MonoidHom.comp_apply, kap_apply]
  exact hψ x i v

end Inst

end GroupIso.Deg2.Cl2
