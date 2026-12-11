import GroupIso.Classical.Alg.Cogen.W5.UnivSum

/-!
# The odd-characteristic cogenerator: the summands of the components of `M`

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`: "The semisimple types are
already summands of the input matrix spaces"), namespace `GroupIso.Classical.W5Cogen`.

A component `V_a ⊗ V_b` of `M` is the summand `Mat(a × b, F_p)` of the model over the presented
prime field, with `ρ₁ = ρ_Y` and `ρ₂ = ρ_X^{-t}` the input modules of its factors mapped to
`F_p[X]/(X)` (`mapGL`), and the identity block of `toModel` (`psiS_prime`).

* `isBasicRep_mapGL`: basic modules over `F_p` stay basic over `F_p[X]/(X)`.
* `shapeSum_basic`, `shapeSum_facts`: `SumBasic` and `SumFacts` for these summands.
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

/-! ### Basic modules over the presented prime field -/

theorem toFp_ιP {p : ℕ} (z : ZMod p) : MTC.toFp p (ιP p z) = z := by
  rw [MTC.toFp]; exact AdjoinRoot.lift_of _

/-- `ιP` as a ring isomorphism. -/
noncomputable def ιPEquiv (p : ℕ) :
    ZMod p ≃+* (FieldPres.prime p).K where
  toFun := ιP p
  invFun := MTC.toFp p
  left_inv := toFp_ιP
  right_inv z := by
    obtain ⟨w, rfl⟩ := ιP_surjective z
    exact congrArg (ιP p) (toFp_ιP w)
  map_mul' := map_mul _
  map_add' := map_add _

theorem fin_deg_prime {p : ℕ} (t : Fin (FieldPres.prime p).deg) : t = ⟨0, Nat.one_pos⟩ :=
  Fin.ext (by have := t.2; change (t : ℕ) < 1 at this; change (t : ℕ) = 0; omega)

theorem isBasicRep_mapGL {p t : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) {a : ℕ}
    (ρ : ClProd Fs →* GL (Fin a) (ZMod p)) (h : IsBasicRep Fs ρ) :
    IsBasicRep Fs ((mapGL a).comp ρ) := by
  rcases h with h | ⟨i, e, r, dual, b, hb⟩
  · left; intro g; simp [h g]
  · right
    let e' : (FieldPres.prime p).K →+* (Fs i).K := e.comp (MTC.toFp p)
    let m0 : Module (ZMod p) (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e
    let m1 : Module (FieldPres.prime p).K (Fin (Fs i).n → (Fs i).K) := Module.compHom _ e'
    have hsm : ∀ (c : ZMod p) (x : Fin (Fs i).n → (Fs i).K), ιPEquiv p c • x = c • x := by
      intro c x
      change e (MTC.toFp p (ιP p c)) • x = e c • x
      rw [toFp_ιP]
    refine ⟨i, e', r, dual, b.mapCoeffs (ιPEquiv p) hsm, fun g c => ?_⟩
    obtain ⟨c0, rfl⟩ : ∃ c0 : Fin a → ZMod p, (fun k => ιP p (c0 k)) = c :=
      ⟨fun k => (ιP_surjective (c k)).choose, funext fun k => (ιP_surjective (c k)).choose_spec⟩
    have hmv : ((mapGL a (ρ g) : GL _ _) : Matrix _ _ _) *ᵥ (fun k => ιP p (c0 k)) =
        fun k => ιP p ((((ρ g : GL _ _) : Matrix (Fin a) (Fin a) (ZMod p)) *ᵥ c0) k) := by
      rw [mapGL_val]
      funext k
      simp [Matrix.mulVec, dotProduct, map_sum]
    simp only [MonoidHom.comp_apply, Module.Basis.coe_mapCoeffs]
    rw [hmv]
    have h1 : ∀ z : ZMod p, ∀ x : Fin (Fs i).n → (Fs i).K, ιP p z • x = z • x := hsm
    simp only [h1]
    exact hb g c0

/-! ### The block of a summand over the prime field -/

section PrimeBlock

variable (I : ReprRedInst) [Fact I.p.Prime]

theorem decMat_shapeT_apply (a b n : ℕ) (hn : n = a * b) (m : ℕ) (r : Fin m) (k : Fin n) :
    decMat (decFp I.p) m n (idMatL (a * b) ++ List.replicate (a * b) []) r k =
      if (r : ℕ) = k then 1 else 0 := by
  subst hn
  by_cases hr : (r : ℕ) < a * b
  · simp only [decMat]
    rw [List.getD_append _ _ _ _ (by simpa [idMatL] using hr)]
    exact decMat_idMatL_apply (p := I.p) m (a * b) (a * b) r k hr k.2
  · simp only [decMat]
    rw [List.getD_append_right _ _ _ _ (by simp [idMatL]; omega)]
    have : (List.replicate (a * b) ([] : FVec)).getD (r - (idMatL (a * b)).length) [] = [] := by
      by_cases h : r - (idMatL (a * b)).length < a * b
      · rw [List.getD_eq_getElem _ _ (by simpa using h)]; simp
      · rw [List.getD_eq_default _ _ (by simp; omega)]
    rw [this, ite_eq_right (by have := k.2; omega)]
    simp [decFp]

/-- **The block map of a summand over the prime field**: the first copy holds the entries
`u_{x b + y}`, the second copy is zero. -/
theorem psiS_prime (a b n : ℕ) (hn : n = a * b) (s1 : Option (ℕ × Bool)) (E1 : FMat)
    (s2 : Option (ℕ × Bool)) (E2 : FMat) (k : ℕ) (fm : FMat) (u : Fin n → ZMod I.p) :
    psiS I ⟨FieldPres.prime I.p, a, b, s1, E1, s2, E2, k, fm⟩ n
        (idMatL (a * b) ++ List.replicate (a * b) []) u =
      (Matrix.of fun (x : Fin a) (y : Fin b) => ιP I.p (vget u ((x : ℕ) * b + y)), 0) := by
  set S : SumPres := ⟨FieldPres.prime I.p, a, b, s1, E1, s2, E2, k, fm⟩ with hS
  have hsize : S.size = 2 * (a * b) := by simp [hS, SumPres.size, deg_prime]
  have hval : ∀ r : ℕ, r < S.size → vget (decMat (decFp I.p) S.size n
      (idMatL (a * b) ++ List.replicate (a * b) []) *ᵥ u) r = vget u r := by
    intro r hr
    rw [vget_of_lt _ hr]
    simp only [Matrix.mulVec, dotProduct]
    by_cases hrn : r < n
    · rw [vget_of_lt _ hrn, Fintype.sum_eq_single ⟨r, hrn⟩]
      · rw [decMat_shapeT_apply I a b n hn]; simp
      · intro k hk
        rw [decMat_shapeT_apply I a b n hn, ite_eq_right (fun h => hk (Fin.ext h.symm)), zero_mul]
    · rw [vget_of_le _ (Nat.le_of_not_lt hrn)]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [decMat_shapeT_apply I a b n hn,
        ite_eq_right (fun h => hrn (by rw [show r = k from h]; exact k.2)), zero_mul]
  have hdeg : S.field.deg = 1 := rfl
  refine Prod.ext (funext fun x => funext fun y => ?_) (funext fun x => funext fun y => ?_)
  · simp only [psiS, SumPres.unflat]
    rw [Fintype.sum_eq_single (⟨0, Nat.one_pos⟩ : Fin (FieldPres.prime I.p).deg)
      (fun t ht => absurd (fin_deg_prime t) ht)]
    have hx : (x : ℕ) < a := x.2
    have hy : (y : ℕ) < b := y.2
    have hxy : (x : ℕ) * b + y < a * b := by
      calc (x : ℕ) * b + y < (x + 1) * b := by rw [Nat.succ_mul]; omega
        _ ≤ a * b := Nat.mul_le_mul_right _ (by omega)
    simp only [pow_zero, mul_one]
    have e1 : 0 + ((x : ℕ) * S.b + y) * S.field.deg + 0 = (x : ℕ) * b + y := by
      show 0 + ((x : ℕ) * b + y) * 1 + 0 = (x : ℕ) * b + y
      ring
    rw [e1, hval _ (by rw [hsize]; omega), Matrix.of_apply]
    exact congrArg (ιP I.p) (ZMod.natCast_zmod_val _)
  · simp only [psiS, SumPres.unflat]
    refine Finset.sum_eq_zero fun t _ => ?_
    have ht : (t : ℕ) = 0 := by have := t.2; change (t : ℕ) < 1 at this; omega
    have hidx : a * b ≤ 0 + ((S.a + (x : ℕ)) * S.b + y) * S.field.deg + t := by
      show a * b ≤ 0 + ((a + (x : ℕ)) * b + y) * 1 + t
      nlinarith
    have h0 : vget (decMat (decFp I.p) S.size n
        (idMatL (a * b) ++ List.replicate (a * b) []) *ᵥ u)
        (0 + ((S.a + (x : ℕ)) * S.b + y) * S.field.deg + t) = 0 := by
      by_cases hlt : 0 + ((S.a + (x : ℕ)) * S.b + y) * S.field.deg + t < S.size
      · rw [hval _ hlt]; exact vget_of_le u (hn ▸ hidx)
      · exact vget_of_le _ (Nat.le_of_not_lt hlt)
    rw [h0]
    simp

end PrimeBlock

/-! ### The summand of a component of `M` -/

section ShapeFacts

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- `ρ₁ = ρ_Y` over the presented prime field. -/
noncomputable def shapeRho1 (c : Component) :
    I.grp →* GL (Fin (cA I c)) (FieldPres.prime I.p).K :=
  (mapGL _).comp (compY I c)

/-- `ρ₂ = ρ_X^{-t}` over the presented prime field. -/
noncomputable def shapeRho2 (c : Component) :
    I.grp →* GL (Fin (cB I c)) (FieldPres.prime I.p).K :=
  (mapGL _).comp ((dualHom _).comp (compX I c))

theorem mapGL_mulVec {n : ℕ} (g : GL (Fin n) (ZMod I.p)) (v : Fin n → ZMod I.p) :
    ((mapGL n g : GL _ _) : Matrix _ _ _) *ᵥ (fun x => ιP I.p (v x)) =
      fun x => ιP I.p (((g : Matrix (Fin n) (Fin n) (ZMod I.p)) *ᵥ v) x) := by
  rw [mapGL_val]
  funext x
  simp [Matrix.mulVec, dotProduct, map_sum]

theorem facRep_val (f : Factor) (g : I.grp) :
    ((facRep I f g : GL _ _) : Matrix (Fin (I.d f.idx)) (Fin (I.d f.idx)) (ZMod I.p)) =
      (((if f.dual then dualHomR (I.d f.idx) (I.natGL f.idx g) else I.natGL f.idx g :
        GL (Fin (I.d f.idx)) (ZMod I.p))) : Matrix (Fin (I.d f.idx)) (Fin (I.d f.idx))
          (ZMod I.p)) := by
  unfold facRep
  cases f.dual <;> rfl

theorem basicOK_fac (f : Factor) (hf : f.idx < I.t) :
    I.BasicOK (FieldPres.prime I.p) (I.d f.idx) (some (f.idx, f.dual)) (idMatL (I.d f.idx))
      ((mapGL _).comp (facRep I f)) := by
  refine ⟨hf, presCoord_prime_bijective _, fun g v => ?_⟩
  rw [presCoord_prime, presCoord_prime, MonoidHom.comp_apply, mapGL_mulVec, facRep_val]

theorem basicOK_shape1 (c : Component) (hc : ∀ f ∈ c, f.idx < I.t) :
    I.BasicOK (FieldPres.prime I.p) (cA I c) (src1L (c.map toT)) (idMatL (cA I c))
      (shapeRho1 I c) := by
  match c with
  | [] => intro g; simp [shapeRho1, compY]
  | f :: c' => exact basicOK_fac I f (hc f (by simp))

theorem basicOK_shape2 (c : Component) (hc : ∀ f ∈ c, f.idx < I.t) :
    I.BasicOK (FieldPres.prime I.p) (cB I c) (src2L (c.map toT)) (idMatL (cB I c))
      (shapeRho2 I c) := by
  match c with
  | [] => intro g; simp [shapeRho2, compX]
  | [_] => intro g; simp [shapeRho2, compX]
  | f :: f' :: c' =>
    have h : shapeRho2 I (f :: f' :: c') = (mapGL _).comp (facRep I f') := by
      ext g : 1
      simp only [shapeRho2, compX, MonoidHom.comp_apply]
      rfl
    rw [h]
    exact basicOK_fac I f' (hc f' (by simp))

theorem shapeSum_basic (hI : I.Valid) {c : Component} (hc : c ∈ I.shape) :
    SumBasic I (shapeSumL I.p I.dims (c.map toT)) := by
  have hcf := hI.factors c hc
  have h1 : ∀ a, a = cA I c → ∃ ρ : I.grp →* GL (Fin a) (FieldPres.prime I.p).K,
      I.BasicOK (FieldPres.prime I.p) a (src1L (c.map toT)) (idMatL a) ρ := by
    rintro a rfl; exact ⟨_, basicOK_shape1 I c hcf⟩
  have h2 : ∀ b, b = cB I c → ∃ ρ : I.grp →* GL (Fin b) (FieldPres.prime I.p).K,
      I.BasicOK (FieldPres.prime I.p) b (src2L (c.map toT)) (idMatL b) ρ := by
    rintro b rfl; exact ⟨_, basicOK_shape2 I c hcf⟩
  exact ⟨MTC.primePres_valid hI.prime, rfl, h1 _ (cAL_toT I c), h2 _ (cBL_toT I c), rfl⟩

theorem shapeFacts_aux (hI : I.Valid) (c : Component) (hc : c ∈ I.shape) (a b : ℕ)
    (ha : a = cA I c) (hb : b = cB I c) (n : ℕ) (hn : n = compDim I.d c)
    (C : I.grp → Matrix (Fin n) (Fin n) (ZMod I.p))
    (hC : ∀ g w (A : Matrix (Fin (cA I c)) (Fin (cB I c)) (ZMod I.p)),
      (∀ (x : Fin (cA I c)) (y : Fin (cB I c)), vget w ((x : ℕ) * cB I c + y) = A x y) →
        ∀ (x : Fin (cA I c)) (y : Fin (cB I c)), vget (C g *ᵥ w) ((x : ℕ) * cB I c + y) =
          (((compY I c g : GL _ _) : Matrix (Fin (cA I c)) (Fin (cA I c)) (ZMod I.p)) * A *
            ((dualHom (cB I c) (compX I c g) : GL _ _) :
              Matrix (Fin (cB I c)) (Fin (cB I c)) (ZMod I.p))ᵀ) x y) :
    SumFacts I ⟨FieldPres.prime I.p, a, b, src1L (c.map toT), idMatL a, src2L (c.map toT),
      idMatL b, 0, []⟩ n (idMatL (a * b) ++ List.replicate (a * b) []) ⊤ C := by
  subst ha hb
  have hcf := hI.factors c hc
  have hn' : n = cA I c * cB I c := hn.trans (compDim_eq I c (length_le_two I hI hc))
  have hψ := psiS_prime I (cA I c) (cB I c) n hn' (src1L (c.map toT)) (idMatL (cA I c))
    (src2L (c.map toT)) (idMatL (cB I c)) 0 []
  have hr1 : canonRep I (FieldPres.prime I.p) (cA I c) (src1L (c.map toT)) (idMatL (cA I c)) =
      shapeRho1 I c := canonRep_eq I (basicOK_shape1 I c hcf)
  have hr2 : canonRep I (FieldPres.prime I.p) (cB I c) (src2L (c.map toT)) (idMatL (cB I c)) =
      shapeRho2 I c := canonRep_eq I (basicOK_shape2 I c hcf)
  -- decomposition of an index
  have hdec : ∀ r : Fin n, ∃ (x : Fin (cA I c)) (y : Fin (cB I c)), (r : ℕ) = x * cB I c + y := by
    intro r
    have hr : (r : ℕ) < cA I c * cB I c := hn' ▸ r.2
    have hb0 : 0 < cB I c := Nat.pos_of_ne_zero (by rintro h; rw [h, Nat.mul_zero] at hr; omega)
    exact ⟨⟨r / cB I c, (Nat.div_lt_iff_lt_mul hb0).2 hr⟩, ⟨r % cB I c, Nat.mod_lt _ hb0⟩,
      (Nat.div_add_mod' _ _).symm⟩
  refine ⟨fun u => by rw [hψ], fun u _ h => ?_, fun A => ?_, fun g u _ => ?_, ?_⟩
  · rw [hψ] at h
    funext r
    obtain ⟨x, y, hr⟩ := hdec r
    have := congrFun (congrFun h x) y
    simp only [Matrix.of_apply, Matrix.zero_apply] at this
    have h0 := ιP_injective (this.trans (map_zero _).symm)
    rw [← hr, vget_of_lt _ r.2] at h0
    exact h0
  · have hb0 : ∀ r : Fin n, 0 < cB I c := fun r => by
      obtain ⟨x, y, -⟩ := hdec r; exact Nat.pos_of_ne_zero (by rintro h; exact absurd y.2 (by omega))
    let u : Fin n → ZMod I.p := fun r =>
      (ιP_surjective (A ⟨r / cB I c, (Nat.div_lt_iff_lt_mul (hb0 r)).2 (hn' ▸ r.2)⟩
        ⟨r % cB I c, Nat.mod_lt _ (hb0 r)⟩)).choose
    refine ⟨u, AddSubgroup.mem_top _, ?_⟩
    rw [hψ]
    funext x y
    have hxy : (x : ℕ) * cB I c + y < n := by
      rw [hn']
      have : (x : ℕ) < cA I c := x.2
      have : (y : ℕ) < cB I c := y.2
      calc (x : ℕ) * cB I c + y < (x + 1) * cB I c := by rw [Nat.succ_mul]; omega
        _ ≤ cA I c * cB I c := Nat.mul_le_mul_right _ (by omega)
    simp only [Matrix.of_apply]
    rw [vget_of_lt _ hxy]
    have hy : (y : ℕ) < cB I c := y.2
    have e1 : ((x : ℕ) * cB I c + y) / cB I c = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hy, Nat.zero_add]
    have e2 : ((x : ℕ) * cB I c + y) % cB I c = y := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    have := (ιP_surjective (A ⟨((x : ℕ) * cB I c + y) / cB I c,
      (Nat.div_lt_iff_lt_mul (hb0 ⟨_, hxy⟩)).2 (hn' ▸ hxy)⟩
      ⟨((x : ℕ) * cB I c + y) % cB I c, Nat.mod_lt _ (hb0 ⟨_, hxy⟩)⟩)).choose_spec
    refine this.trans ?_
    congr 1 <;> exact Fin.ext (by simp [e1, e2])
  · refine ⟨AddSubgroup.mem_top _, ?_⟩
    simp only [hψ, hr1, hr2]
    refine Prod.ext (funext fun x => funext fun y => ?_) (by simp)
    simp only [Matrix.of_apply]
    rw [hC g u (Matrix.of fun x y => vget u ((x : ℕ) * cB I c + y)) (fun _ _ => rfl) x y]
    simp only [shapeRho1, shapeRho2, MonoidHom.comp_apply, mapGL_val]
    rw [show (Matrix.of fun (x : Fin (cA I c)) (y : Fin (cB I c)) =>
        ιP I.p (vget u ((x : ℕ) * cB I c + y))) =
        (Matrix.of fun (x : Fin (cA I c)) (y : Fin (cB I c)) =>
          vget u ((x : ℕ) * cB I c + y)).map (ιP I.p) from rfl,
      ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  · intro Fs Φ hw
    rw [hr1, hr2]
    refine ⟨isBasicRep_mapGL Fs _ (isBasicRep_compY I hw c hcf), ?_⟩
    have := isBasicRep_mapGL Fs _
      (W3Cogen.isBasicRep_dual Fs _ (isBasicRep_compX I hw c hcf))
    simpa only [shapeRho2, MonoidHom.comp_assoc] using this

/-- **The summand of a component of `M`** (`family:representation-reduction`). -/
theorem shapeSum_facts (hI : I.Valid) {c : Component} (hc : c ∈ I.shape) (S : SumPres)
    (hS : S = shapeSumL I.p I.dims (c.map toT)) [Fact S.field.p.Prime]
    [Fact (Irreducible S.field.toPoly)] (n : ℕ) (hn : n = compDim I.d c) (T : FMat)
    (hT : T = shapeTL I.dims (c.map toT)) (C : I.grp → Matrix (Fin n) (Fin n) (ZMod I.p))
    (hC : ∀ g w (A : Matrix (Fin (cA I c)) (Fin (cB I c)) (ZMod I.p)),
      (∀ (x : Fin (cA I c)) (y : Fin (cB I c)), vget w ((x : ℕ) * cB I c + y) = A x y) →
        ∀ (x : Fin (cA I c)) (y : Fin (cB I c)), vget (C g *ᵥ w) ((x : ℕ) * cB I c + y) =
          (((compY I c g : GL _ _) : Matrix (Fin (cA I c)) (Fin (cA I c)) (ZMod I.p)) * A *
            ((dualHom (cB I c) (compX I c g) : GL _ _) :
              Matrix (Fin (cB I c)) (Fin (cB I c)) (ZMod I.p))ᵀ) x y) :
    SumFacts I S n T ⊤ C := by
  subst hS hT
  exact shapeFacts_aux I hI c hc _ _ (cAL_toT I c) (cBL_toT I c) n hn C hC

end ShapeFacts

end GroupIso.Classical.W5Cogen
