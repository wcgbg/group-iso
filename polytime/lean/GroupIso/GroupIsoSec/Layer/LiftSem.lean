import GroupIso.GroupIsoSec.Layer.LiftDefs
import GroupIso.GroupIsoSec.Layer.ExtCoords
import GroupIso.GroupIsoSec.Layer.Pairs
import GroupIso.Algo.FpLinAlg.Spec

/-!
# The lifting step: the coordinates of one table

`group:extension` (equation `group:product`) and `group:main`. For a group table `T` with nontrivial
radical, the lists of `Layer/LiftDefs.lean` compute, in the coordinates `c : E(G) ≃ F_p^a` of
`Layer/Coords.lean` and the section `s = secL` with `s(1) = 1`:

* `thetaL` the matrices of the action `θ(q) v = s(q) v s(q)⁻¹` (`thetaL_spec`);
* `fV` the normalised cocycle `f(q, r) = s(q) s(r) s(qr)⁻¹` (`fV_spec`);
* the coordinates `(u, q)` of `x = u s(q)` (`crdV_spec`, `eqv_apply`).

The group `G` is identified with the extension group `ExtGroup (extQ …)` over the quotient table
`Q = desc T` (`eqvQ`), through `extEquivOf` and the relabelling `G / E(G) ≅ Q`.

## Main definitions

* `thMat φ`: the matrix of an additive endomorphism of `F_p^a`; `thHom θ` for a representation.
* `extComap E β`: the extension data pulled back along `β : Q → Q'`; `comapEquiv`.
* `CoordSpec c`: `c` is computed by `vecElt` and `coordL`.
* `QuotSpec qE`: `qE : Q ≃* G / E(G)` matches the labels `qIdx` and representatives `reps`.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec GroupIsoSec.ExtGroup Matrix

/-! ### Matrices of additive maps -/

section Mat

variable {p a : ℕ}

/-- The matrix of an additive endomorphism of `F_p^a`. -/
noncomputable def thMat (φ : AddMonoid.End (Fin a → ZMod p)) : Matrix (Fin a) (Fin a) (ZMod p) :=
  LinearMap.toMatrix' ((φ : (Fin a → ZMod p) →+ (Fin a → ZMod p)).toZModLinearMap p)

theorem thMat_apply (φ : AddMonoid.End (Fin a → ZMod p)) (i j : Fin a) :
    thMat φ i j = φ (Pi.single j 1) i := by
  rw [thMat, LinearMap.toMatrix'_apply]; rfl

theorem thMat_mulVec (φ : AddMonoid.End (Fin a → ZMod p)) (v : Fin a → ZMod p) :
    thMat φ *ᵥ v = φ v := by
  rw [thMat, LinearMap.toMatrix'_mulVec]; rfl

theorem thMat_mul (φ ψ : AddMonoid.End (Fin a → ZMod p)) : thMat (φ * ψ) = thMat φ * thMat ψ := by
  rw [thMat, thMat, thMat, ← LinearMap.toMatrix'_comp]; rfl

theorem thMat_one : thMat (1 : AddMonoid.End (Fin a → ZMod p)) = 1 := by
  rw [thMat, ← LinearMap.toMatrix'_id]; rfl

/-- The matrix representation of an action by additive maps. -/
noncomputable def thHom {Q : Type*} [Monoid Q] (θ : Q →* AddMonoid.End (Fin a → ZMod p)) :
    Q →* Matrix (Fin a) (Fin a) (ZMod p) where
  toFun q := thMat (θ q)
  map_one' := by rw [map_one, thMat_one]
  map_mul' q r := by rw [map_mul, thMat_mul]

theorem thHom_apply {Q : Type*} [Monoid Q] (θ : Q →* AddMonoid.End (Fin a → ZMod p)) (q : Q) :
    thHom θ q = thMat (θ q) := rfl

theorem matrix_eq_thMat {M : Matrix (Fin a) (Fin a) (ZMod p)} {φ : AddMonoid.End (Fin a → ZMod p)}
    (h : ∀ j, M *ᵥ Pi.single j 1 = φ (Pi.single j 1)) : M = thMat φ := by
  ext i j
  rw [thMat_apply, ← h j, Matrix.mulVec_single_one]
  rfl

end Mat

/-! ### Pulling back extension data -/

section Comap

variable {V Q Q' : Type*} [AddCommGroup V] [Group Q] [Group Q']

/-- The extension data `(θ ∘ β, f ∘ (β × β))` pulled back along `β`. -/
def extComap (E : ExtData V Q') (β : Q →* Q') : ExtData V Q where
  θ := E.θ.comp β
  f q r := E.f (β q) (β r)
  cocycle q r s := by
    have := E.cocycle (β q) (β r) (β s)
    simpa only [MonoidHom.comp_apply, map_mul] using this
  norm q := by
    have := E.norm (β q)
    simpa only [map_one] using this

/-- `(u, q) ↦ (u, β q)`, an isomorphism of the extension groups. -/
def comapEquiv (E : ExtData V Q') (β : Q ≃* Q') :
    ExtGroup (extComap E β.toMonoidHom) ≃* ExtGroup E where
  toFun x := ExtGroup.mk E x.fst (β x.snd)
  invFun y := ExtGroup.mk _ y.fst (β.symm y.snd)
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' x y := by
    ext
    · simp only [fst_mk, mul_fst]; rfl
    · simp only [snd_mk, mul_snd, map_mul]

theorem comapEquiv_apply (E : ExtData V Q') (β : Q ≃* Q') (x : ExtGroup (extComap E β.toMonoidHom)) :
    comapEquiv E β x = ExtGroup.mk E x.fst (β x.snd) := rfl

theorem comapEquiv_symm_apply (E : ExtData V Q') (β : Q ≃* Q') (y : ExtGroup E) :
    (comapEquiv E β).symm y = ExtGroup.mk _ y.fst (β.symm y.snd) := rfl

end Comap

/-! ### Coordinates on `E(G)` for given `p`, `a` -/

theorem srad_ne_bot_of_hasRad {T : CayleyTable} (hT : IsGroupTable T) (hr : hasRad T = true) :
    letI := hT.group; srad (TableGroup T) ≠ ⊥ := by
  let _ := hT.group
  intro h
  rw [← hasRad_eq_false_iff hT] at h
  rw [h] at hr; exact Bool.false_ne_true hr

/-- The coordinates on `E(G)` are computed by `vecElt` and `coordL`. -/
structure CoordSpec {T : CayleyTable} [Group (TableGroup T)] {p a : ℕ}
    (c : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p)) : Prop where
  prime : p.Prime
  hp : primeL T = p
  ha : (basisL T).length = a
  vec : ∀ w : Fin a → ZMod p, vecElt T (basisL T) (List.ofFn fun i => (w i).val) =
    ((c.symm (Multiplicative.ofAdd w) : eachar (TableGroup T)) : TableGroup T).1
  crd : ∀ u : eachar (TableGroup T), coordL T (basisL T) p (u : TableGroup T).1 =
    List.ofFn fun i => (Multiplicative.toAdd (c u) i).val

/-- **The coordinates on `E(G)`** (`coords_spec`), for any `p = primeL T` and `a = |basisL T|`. -/
theorem coords_exists {T : CayleyTable} [Group (TableGroup T)]
    (hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1) (hs : srad (TableGroup T) ≠ ⊥)
    {p a : ℕ} (hp : primeL T = p) (ha : (basisL T).length = a) :
    ∃ c : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p), CoordSpec c := by
  subst hp ha
  obtain ⟨hP, c, h1, h2⟩ := coords_spec hmul hs
  refine ⟨c, ?_, rfl, rfl, h1, h2⟩
  rw [hP]; exact (eachar_elementary hs).1

theorem card_eachar_of_coordSpec {T : CayleyTable} [Group (TableGroup T)] {p a : ℕ}
    {c : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p)} (hc : CoordSpec c) :
    Nat.card (eachar (TableGroup T)) = p ^ a := by
  have := Fact.mk hc.prime
  rw [Nat.card_congr c.toEquiv]
  show Nat.card (Fin a → ZMod p) = _
  rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_zmod]

theorem pow_le_length_of_coordSpec {T : CayleyTable} [Group (TableGroup T)] {p a : ℕ}
    {c : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p)} (hc : CoordSpec c) :
    p ^ a ≤ T.length := by
  rw [← card_eachar_of_coordSpec hc]
  have h2 := Subgroup.card_le_card_group (eachar (TableGroup T))
  rwa [Nat.card_eq_fintype_card (α := TableGroup T),
    show Fintype.card (TableGroup T) = T.length from Fintype.card_fin _] at h2

/-- **Isomorphic groups have the same prime and dimension of `E`.** -/
theorem dimsOK_of_iso' {T S : CayleyTable} (hT : IsGroupTable T) (hS : IsGroupTable S)
    (hrT : hasRad T = true) (h : Nonempty (TableIso hT hS)) : dimsOK T S = true := by
  let _ := hT.group
  let _ := hS.group
  obtain ⟨φ⟩ := h
  have hrS : hasRad S = true := (hasRad_iso hT hS ⟨φ⟩) ▸ hrT
  have hsT := srad_ne_bot_of_hasRad hT hrT
  have hsS := srad_ne_bot_of_hasRad hS hrS
  have hpT := primeL_eq (T := T) (fun _ _ => rfl)
  have hpS := primeL_eq (T := S) (fun _ _ => rfl)
  have hpe : primeL T = primeL S := by
    rw [hpT, hpS, eacharPrime, eacharPrime, ← map_lastDer φ,
      Subgroup.card_map_of_injective φ.injective]
  obtain ⟨cT, hcT⟩ := coords_exists (T := T) (fun _ _ => rfl) hsT rfl rfl
  obtain ⟨cS, hcS⟩ := coords_exists (T := S) (fun _ _ => rfl) hsS hpe.symm rfl
  have hcard : Nat.card (eachar (TableGroup T)) = Nat.card (eachar (TableGroup S)) := by
    rw [← map_eachar φ, Subgroup.card_map_of_injective φ.injective]
  rw [card_eachar_of_coordSpec hcT, card_eachar_of_coordSpec hcS] at hcard
  have ha := Nat.pow_right_injective hcT.prime.two_le hcard
  simp [dimsOK, hpe, ha]

/-! ### Vectors -/

section Vectors

variable {p : ℕ}

theorem decFp_singleton (x : ℕ) : decFp p [x] = (x : ZMod p) := rfl

theorem decVec_natV [NeZero p] (a : ℕ) (l : List ℕ) (i : Fin a) :
    decVec (decFp p) a (natV p a l) i = (l.getD i 0 : ZMod p) := by
  simp only [decVec, natV, FpLA.toFVec, List.map_map]
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp [decFp, ZMod.natCast_mod]

theorem decVec_ofFn_val [NeZero p] {a : ℕ} (w : Fin a → ZMod p) :
    decVec (decFp p) a (natV p a (List.ofFn fun i => (w i).val)) = w := by
  funext i
  rw [decVec_natV, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, ZMod.natCast_zmod_val]

theorem vecN_eq_ofFn [NeZero p] (a : ℕ) (v : FVec) :
    FpLA.vecN p a v = List.ofFn fun i : Fin a => (decVec (decFp p) a v i).val := by
  apply List.ext_getElem (by simp [FpLA.vecN])
  intro i h1 h2
  simp [FpLA.vecN, decVec, decFp, ZMod.val_natCast]

theorem unitL_eq_ofFn [Fact p.Prime] {a : ℕ} (j : Fin a) :
    unitL a j = List.ofFn fun i : Fin a => ((Pi.single j (1 : ZMod p) : Fin a → ZMod p) i).val := by
  apply List.ext_getElem (by simp [unitL])
  intro i h1 h2
  simp only [unitL, List.getElem_map, List.getElem_range, List.getElem_ofFn, Pi.single_apply]
  by_cases hij : i = (j : ℕ)
  · have : (⟨i, by simpa using h2⟩ : Fin a) = j := Fin.ext hij
    simp [hij, ZMod.val_one]
  · have : (⟨i, by simpa using h2⟩ : Fin a) ≠ j := fun h => hij (congrArg Fin.val h)
    simp [hij, this]

theorem decVec_eq_velt (n : ℕ) (v : FVec) (i : Fin n) :
    decVec (decFp p) n v i = (GroupIsoSec.ModAlg.velt v i : ZMod p) := rfl

end Vectors

/-! ### One table -/

section Table

variable {T : CayleyTable} [Group (TableGroup T)]
  (hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1)
  {p a : ℕ} {c : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p)} (hc : CoordSpec c)

include hc in
theorem crdV_spec (u : eachar (TableGroup T)) :
    decVec (decFp p) a (crdV T (u : TableGroup T).1) = Multiplicative.toAdd (c u) := by
  have := Fact.mk hc.prime
  rw [crdV, hc.hp, hc.ha, hc.crd]
  exact decVec_ofFn_val _

include hc in
theorem eltV_spec (v : FVec) :
    eltV T v = ((c.symm (Multiplicative.ofAdd (decVec (decFp p) a v)) : eachar (TableGroup T)) :
      TableGroup T).1 := by
  have := Fact.mk hc.prime
  rw [eltV, hc.hp, hc.ha, vecN_eq_ofFn, hc.vec]

include hc in
theorem bElt_spec (j : Fin a) :
    bElt T j = ((c.symm (Multiplicative.ofAdd (Pi.single j 1)) : eachar (TableGroup T)) :
      TableGroup T).1 := by
  have := Fact.mk hc.prime
  rw [bElt, hc.ha, unitL_eq_ofFn (p := p), hc.vec]

/-! #### The quotient -/

variable [Group (TableGroup (desc T))]

/-- The labelling `qE : Q ≃* G / E(G)` of the quotient table: the label of the coset of `x` is
`qIdx x`, and the coset of label `k` is that of the `k`-th representative. -/
structure QuotSpec (qE : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T)) : Prop where
  symm_mk : ∀ x : TableGroup T, (qE.symm (QuotientGroup.mk x)).1 = qIdx T (eacharL T) x.1
  len : (desc T).length = (reps T (eacharL T)).length
  rep : ∀ k : TableGroup (desc T), ∃ h : (reps T (eacharL T)).getD k.1 0 < T.length,
    qE k = QuotientGroup.mk (elt T _ h)

end Table

/-- **The quotient table is `G / E(G)`**, through the labels. -/
theorem descEquiv_exists {T : CayleyTable} (hT : IsGroupTable T) (hr : hasRad T = true)
    (hT' : IsGroupTable (desc T)) :
    letI := hT.group; letI := hT'.group
    ∃ qE : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T), QuotSpec qE := by
  let _ := hT.group
  let _ := hT'.group
  have e := desc_eq hT hr
  have hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1 := fun _ _ => rfl
  have hE := mem_eacharL hT
  have := eachar_characteristic (G := TableGroup T)
  suffices key : ∀ (D : CayleyTable) (hD : IsGroupTable D), D = quotTable T (eacharL T) →
      letI := hD.group
      ∃ qE : TableGroup D ≃* TableGroup T ⧸ eachar (TableGroup T),
        (∀ x : TableGroup T, (qE.symm (QuotientGroup.mk x)).1 = qIdx T (eacharL T) x.1) ∧
        D.length = (reps T (eacharL T)).length ∧
        ∀ k : TableGroup D, ∃ h : (reps T (eacharL T)).getD k.1 0 < T.length,
          qE k = QuotientGroup.mk (elt T _ h) by
    obtain ⟨qE, h1, h2, h3⟩ := key (desc T) hT' e
    exact ⟨qE, h1, h2, h3⟩
  intro D hD hDe
  subst hDe
  let _ := hD.group
  refine ⟨quotEquiv hmul (eachar (TableGroup T)) hE hD, fun x => rfl,
    length_quotTable _ _, fun k => ?_⟩
  have hk : k.1 < (reps T (eacharL T)).length := length_quotTable T (eacharL T) ▸ k.2
  refine ⟨by rw [List.getD_eq_getElem _ _ hk]; exact reps_lt ⟨k.1, hk⟩, ?_⟩
  show QuotientGroup.mk (repOf T (eacharL T) _) = _
  congr 1
  apply ext_val
  rw [elt_val, List.getD_eq_getElem _ _ hk]
  rfl

section Section

variable {T : CayleyTable} [Group (TableGroup T)] [Group (TableGroup (desc T))]
  {qE : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T)}

/-- The section `s : G / E(G) → G` of `secL`. -/
noncomputable def secF (qE : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T))
    (q : TableGroup T ⧸ eachar (TableGroup T)) : TableGroup T :=
  if h : secL T (qE.symm q).1 < T.length then elt T _ h else 1

variable (hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1) (hq : QuotSpec qE)
include hmul hq

theorem idLbl_eq : idLbl T = (qE.symm 1).1 := by
  rw [← QuotientGroup.mk_one, hq.symm_mk, idLbl, idElt_eq hmul]

theorem secL_spec (k : TableGroup (desc T)) :
    ∃ h : secL T k.1 < T.length, (QuotientGroup.mk (elt T _ h) :
      TableGroup T ⧸ eachar (TableGroup T)) = qE k := by
  unfold secL
  by_cases hk : k.1 = idLbl T
  · have hk' : k = qE.symm 1 := Fin.ext (hk.trans (idLbl_eq hmul hq))
    subst hk'
    simp only [hk, beq_self_eq_true, ite_true]
    refine ⟨by rw [idElt_eq hmul]; exact (1 : TableGroup T).2, ?_⟩
    rw [MulEquiv.apply_symm_apply]
    have : elt T (idElt T) (by rw [idElt_eq hmul]; exact (1 : TableGroup T).2) = 1 :=
      ext_val (by rw [elt_val, idElt_eq hmul])
    rw [this, QuotientGroup.mk_one]
  · have hne : (k.1 == idLbl T) = false := by simpa using hk
    simp only [hne]
    obtain ⟨h, he⟩ := hq.rep k
    exact ⟨h, he.symm⟩

theorem secF_apply (k : TableGroup (desc T)) :
    ∃ h : secL T k.1 < T.length, secF qE (qE k) = elt T _ h := by
  obtain ⟨h, -⟩ := secL_spec hmul hq k
  refine ⟨h, ?_⟩
  unfold secF
  rw [MulEquiv.symm_apply_apply]
  simp only [h, dite_true]

theorem secF_val (k : TableGroup (desc T)) : (secF qE (qE k)).1 = secL T k.1 := by
  obtain ⟨h, he⟩ := secF_apply hmul hq k
  rw [he, elt_val]

theorem secF_mk (q : TableGroup T ⧸ eachar (TableGroup T)) :
    (QuotientGroup.mk (secF qE q) : TableGroup T ⧸ eachar (TableGroup T)) = q := by
  obtain ⟨h, he⟩ := secF_apply hmul hq (qE.symm q)
  obtain ⟨h', he'⟩ := secL_spec hmul hq (qE.symm q)
  rw [MulEquiv.apply_symm_apply] at he he'
  rw [he, he']

theorem secF_one : secF qE 1 = 1 := by
  have h1 : secL T (qE.symm 1).1 = idElt T := by
    rw [← idLbl_eq hmul hq, secL]; simp
  have hlt : secL T (qE.symm 1).1 < T.length := by rw [h1, idElt_eq hmul]; exact (1 : TableGroup T).2
  unfold secF
  simp only [hlt, dite_true]
  exact ext_val (by rw [elt_val, h1, idElt_eq hmul])

end Section

/-! ### The extension data of a table -/

section ExtData

variable {T : CayleyTable} [Group (TableGroup T)] [Group (TableGroup (desc T))]
  {qE : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T)}
  (hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1) (hq : QuotSpec qE)
  {p a : ℕ} (c : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p))

/-- The extension data `(θ, f)` of `G` over `G / E(G)` for the section `secL`. -/
noncomputable def ext0 : ExtData (Fin a → ZMod p) (TableGroup T ⧸ eachar (TableGroup T)) :=
  extDataOf c (secF qE) (secF_mk hmul hq) (secF_one hmul hq)

/-- **The extension data of `G` over the quotient table `Q`** (equation `group:product`). -/
noncomputable def extQ : ExtData (Fin a → ZMod p) (TableGroup (desc T)) :=
  extComap (ext0 hmul hq c) qE.toMonoidHom

/-- **The coordinates `x = u s(q) ↦ (u, q)`**, with `q` a label of the quotient table. -/
noncomputable def eqvQ : TableGroup T ≃* ExtGroup (extQ hmul hq c) :=
  (extEquivOf c (secF qE) (secF_mk hmul hq) (secF_one hmul hq)).trans
    (comapEquiv (ext0 hmul hq c) qE).symm

omit [Group (TableGroup (desc T))] in
include hmul in
theorem conjL_val (x u : TableGroup T) : conjL T x.1 u.1 = (x * u * x⁻¹).1 := by
  rw [conjL, invElt_eq hmul, ← hmul, ← hmul]

variable {c} (hc : CoordSpec c)
include hc

/-- **The matrices of `θ`** (equation `group:product`): `thetaL T q` is the matrix of
`θ(q) v = s(q) v s(q)⁻¹`. -/
theorem thetaL_spec (k : TableGroup (desc T)) :
    decMat (decFp p) a a (thetaL T k.1) = thMat ((extQ hmul hq c).θ k) := by
  ext i j
  rw [thMat_apply]
  have hrow : (thetaL T k.1).getD i [] = (List.range (basisL T).length).map fun j => [thE T k.1 i j] := by
    rw [thetaL, List.getD_eq_getElem _ _ (by simp [hc.ha]), List.getElem_map, List.getElem_range]
  simp only [decMat, hrow]
  rw [List.getD_eq_getElem _ _ (by simp [hc.ha]), List.getElem_map, List.getElem_range,
    decFp_singleton, thE]
  -- the conjugate of `b_j` by `s(k)`
  set s := secF qE (qE k)
  set b := (c.symm (Multiplicative.ofAdd (Pi.single j 1)) : eachar (TableGroup T))
  have hconj : conjL T (secL T k.1) (bElt T j) = ((conjA s b : eachar (TableGroup T)) : TableGroup T).1 := by
    rw [← secF_val hmul hq k, bElt_spec hc, conjL_val hmul, conjA_apply]
  rw [hconj, ← decVec_eq_velt, crdV_spec hc]
  rfl

/-- **The normalised cocycle** (equation `group:product`): `fV T q r` lists the coordinates of
`f(q, r) = s(q) s(r) s(qr)⁻¹`. -/
theorem fV_spec (hmulQ : ∀ x y : TableGroup (desc T), (x * y).1 = (desc T).mulD x.1 y.1)
    (k l : TableGroup (desc T)) :
    decVec (decFp p) a (fV T k.1 l.1) = (extQ hmul hq c).f k l := by
  have e1 : (desc T).mulD k.1 l.1 = (k * l).1 := (hmulQ k l).symm
  have hval : T.mulD (T.mulD (secL T k.1) (secL T l.1)) (invElt T (secL T ((desc T).mulD k.1 l.1))) =
      ((cocA (secF qE) (secF_mk hmul hq) (qE k) (qE l) : eachar (TableGroup T)) : TableGroup T).1 := by
    rw [e1, ← secF_val hmul hq k, ← secF_val hmul hq l, ← secF_val hmul hq (k * l), map_mul,
      invElt_eq hmul, ← hmul, ← hmul]
    rfl
  rw [fV, hval, crdV_spec hc]
  rfl

/-- The coordinates of an element. -/
theorem eqvQ_apply (x : TableGroup T) :
    (eqvQ hmul hq c x).snd.1 = qIdx T (eacharL T) x.1 ∧
      decVec (decFp p) a (crdV T (T.mulD x.1 (invElt T (secL T (qIdx T (eacharL T) x.1))))) =
        (eqvQ hmul hq c x).fst := by
  have hsnd : (eqvQ hmul hq c x).snd = qE.symm (QuotientGroup.mk x) := rfl
  refine ⟨by rw [hsnd, hq.symm_mk], ?_⟩
  have hk : secL T (qIdx T (eacharL T) x.1) = (secF qE (QuotientGroup.mk x)).1 := by
    rw [← hq.symm_mk, ← secF_val hmul hq, MulEquiv.apply_symm_apply]
  have hval : T.mulD x.1 (invElt T (secL T (qIdx T (eacharL T) x.1))) =
      ((kpart (secF qE) (secF_mk hmul hq) x : eachar (TableGroup T)) : TableGroup T).1 := by
    rw [hk, invElt_eq hmul, ← hmul]
    rfl
  rw [hval, crdV_spec hc]
  rfl

/-- The element with coordinates `(v, k)`. -/
theorem eqvQ_symm_val (w : FVec) (k : TableGroup (desc T)) :
    ((eqvQ hmul hq c).symm (ExtGroup.mk _ (decVec (decFp p) a w) k)).1 =
      T.mulD (eltV T w) (secL T k.1) := by
  rw [eltV_spec hc, ← secF_val hmul hq k, ← hmul]
  rfl

end ExtData

end GroupIso.Layer
