import GroupIso.GroupIsoSec.Layer.LiftPair
import GroupIso.GroupIsoSec.ModuleTransport.SocleLists

/-!
# The lifting step: compatible pairs as permutations of `G ⊔ Q`

`group:main`: "compatible pairs act faithfully on the disjoint union `A ⊔ Q`". Here a pair
`(A, g) ∈ GL(a, p) × Sym(Q)` acts on `G ⊔ Q`, which has `|G| + |Q|` points: on the elements of
`E(G) = F_p^a` by `A` in coordinates, trivially on the other elements of `G`, and on `Q` by `g`.

## Main definitions

* `iotaHom c : GL(a, p) × Sym(n) →* Sym(|G| + n)`, an injective homomorphism (`iotaHom_injective`).

## Main results

* `iotaL_spec`: `iotaL T k` lists `iotaHom c x` when `k` represents `x`.
* `decA_spec`, `decG_spec`: `decA T w` and `decG T w` recover the pair of `w = iotaHom c x`.
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec GroupIsoSec.ModAlg Matrix

section Iota

open Classical

variable {T : CayleyTable} [Group (TableGroup T)] {p a n : ℕ}
  (c : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p))

/-- The action of a pair on `G ⊔ Q`. -/
noncomputable def iotaFun (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n))
    (i : Fin (T.length + n)) : Fin (T.length + n) :=
  if h : (i : ℕ) < T.length then
    if hz : (⟨i, h⟩ : TableGroup T) ∈ eachar (TableGroup T) then
      Fin.castAdd n ((c.symm (Multiplicative.ofAdd ((x.1 : Matrix (Fin a) (Fin a) (ZMod p)) *ᵥ
        Multiplicative.toAdd (c ⟨⟨i, h⟩, hz⟩))) : eachar (TableGroup T)) : TableGroup T)
    else i
  else Fin.natAdd T.length (x.2 ⟨i - T.length, by omega⟩)

theorem iotaFun_mem (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n)) {z : TableGroup T}
    (hz : z ∈ eachar (TableGroup T)) :
    iotaFun c x (Fin.castAdd n z) = Fin.castAdd n
      ((c.symm (Multiplicative.ofAdd ((x.1 : Matrix (Fin a) (Fin a) (ZMod p)) *ᵥ
          Multiplicative.toAdd (c ⟨z, hz⟩))) : eachar (TableGroup T)) : TableGroup T) := by
  have h : ((Fin.castAdd n z : Fin (T.length + n)) : ℕ) < T.length := z.2
  have hz2 : (⟨(Fin.castAdd n z : ℕ), h⟩ : TableGroup T) ∈ eachar (TableGroup T) := hz
  unfold iotaFun
  rw [dite_eq_left h, dite_eq_left hz2]
  rfl

theorem iotaFun_nmem (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n)) {z : TableGroup T}
    (hz : z ∉ eachar (TableGroup T)) : iotaFun c x (Fin.castAdd n z) = Fin.castAdd n z := by
  have h : ((Fin.castAdd n z : Fin (T.length + n)) : ℕ) < T.length := z.2
  have hz2 : (⟨(Fin.castAdd n z : ℕ), h⟩ : TableGroup T) ∉ eachar (TableGroup T) := hz
  unfold iotaFun
  rw [dite_eq_left h, dite_eq_right hz2]

theorem iotaFun_mem_val (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n)) {z : TableGroup T}
    (hz : z ∈ eachar (TableGroup T)) (h : z.1 < T.length + n) :
    (iotaFun c x ⟨z.1, h⟩ : ℕ) =
      ((c.symm (Multiplicative.ofAdd ((x.1 : Matrix (Fin a) (Fin a) (ZMod p)) *ᵥ
          Multiplicative.toAdd (c ⟨z, hz⟩))) : eachar (TableGroup T)) : TableGroup T).1 := by
  have h' : z.1 < T.length := z.2
  have hz2 : (⟨z.1, h'⟩ : TableGroup T) ∈ eachar (TableGroup T) := hz
  unfold iotaFun
  rw [dite_eq_left h', dite_eq_left hz2]
  rfl

theorem iotaFun_nmem_val (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n)) {z : TableGroup T}
    (hz : z ∉ eachar (TableGroup T)) (h : z.1 < T.length + n) :
    (iotaFun c x ⟨z.1, h⟩ : ℕ) = z.1 := by
  have h' : z.1 < T.length := z.2
  have hz2 : (⟨z.1, h'⟩ : TableGroup T) ∉ eachar (TableGroup T) := hz
  unfold iotaFun
  rw [dite_eq_left h', dite_eq_right hz2]

theorem iotaFun_ge_val (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n)) (q : Fin n)
    (h : T.length + q.1 < T.length + n) :
    (iotaFun (T := T) c x ⟨T.length + q.1, h⟩ : ℕ) = T.length + (x.2 q : ℕ) := by
  unfold iotaFun
  rw [dite_eq_right (show ¬ (T.length + q.1 < T.length) by omega)]
  simp

theorem iotaFun_ge (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n)) (q : Fin n) :
    iotaFun (T := T) c x (Fin.natAdd T.length q) = Fin.natAdd T.length (x.2 q) := by
  have h : ¬ ((Fin.natAdd T.length q : Fin (T.length + n)) : ℕ) < T.length := by simp
  unfold iotaFun
  rw [dite_eq_right h]
  congr 2
  ext; simp

omit [Group (TableGroup T)] in
theorem iotaFun_cases (P : Fin (T.length + n) → Prop) (hlt : ∀ z : TableGroup T, P (Fin.castAdd n z))
    (hge : ∀ q : Fin n, P (Fin.natAdd T.length q)) (i : Fin (T.length + n)) : P i := by
  exact Fin.addCases (motive := P) hlt hge i

theorem iotaFun_one (i : Fin (T.length + n)) :
    iotaFun c (1 : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n)) i = i := by
  refine iotaFun_cases (fun i => iotaFun c 1 i = i) (fun z => ?_) (fun q => ?_) i
  · by_cases hz : z ∈ eachar (TableGroup T)
    · rw [iotaFun_mem c 1 hz]
      simp
    · rw [iotaFun_nmem c 1 hz]
  · rw [iotaFun_ge]; rfl

theorem iotaFun_mul (x y : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n)) (i : Fin (T.length + n)) :
    iotaFun c (x * y) i = iotaFun c x (iotaFun c y i) := by
  refine iotaFun_cases (fun i => iotaFun c (x * y) i = iotaFun c x (iotaFun c y i))
    (fun z => ?_) (fun q => ?_) i
  · by_cases hz : z ∈ eachar (TableGroup T)
    · rw [iotaFun_mem c _ hz, iotaFun_mem c _ hz, iotaFun_mem c _ (c.symm _).2]
      simp [Matrix.mulVec_mulVec]
    · rw [iotaFun_nmem c _ hz, iotaFun_nmem c _ hz, iotaFun_nmem c _ hz]
  · rw [iotaFun_ge, iotaFun_ge, iotaFun_ge]; rfl

/-- The action of the pairs on `G ⊔ Q`. -/
@[instance_reducible]
noncomputable def iotaAct : MulAction (GL (Fin a) (ZMod p) × Equiv.Perm (Fin n))
    (Fin (T.length + n)) where
  smul := iotaFun c
  one_smul := iotaFun_one c
  mul_smul := iotaFun_mul c

/-- **Pairs as permutations of `G ⊔ Q`** (`group:main`). -/
noncomputable def iotaHom : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n) →*
    Equiv.Perm (Fin (T.length + n)) :=
  letI := iotaAct (T := T) (n := n) c
  MulAction.toPermHom (GL (Fin a) (ZMod p) × Equiv.Perm (Fin n)) (Fin (T.length + n))

theorem iotaHom_apply (x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin n)) (i : Fin (T.length + n)) :
    iotaHom c x i = iotaFun c x i := rfl

theorem iotaHom_injective : Function.Injective (iotaHom (T := T) (n := n) c) := by
  intro x y hxy
  have happ : ∀ i, iotaFun c x i = iotaFun c y i := fun i => by
    rw [← iotaHom_apply, ← iotaHom_apply, hxy]
  refine Prod.ext (Units.ext ?_) (Equiv.ext fun q => ?_)
  · ext i j
    have h := happ (Fin.castAdd n ((c.symm (Multiplicative.ofAdd (Pi.single j 1)) :
      eachar (TableGroup T)) : TableGroup T))
    rw [iotaFun_mem c _ (c.symm _).2, iotaFun_mem c _ (c.symm _).2] at h
    have h2 := Fin.castAdd_injective _ _ h
    have h3 := congrArg (fun z => Multiplicative.toAdd (c z) i) (Subtype.ext h2)
    simpa [Matrix.mulVec_single_one] using h3
  · have h := happ (Fin.natAdd T.length q)
    rw [iotaFun_ge, iotaFun_ge] at h
    exact (Fin.natAdd_inj _).1 h

end Iota

/-! ### The lists -/

section Lists

variable {T : CayleyTable} [Group (TableGroup T)]
  (hmul : ∀ x y : TableGroup T, (x * y).1 = T.mulD x.1 y.1)
  {p a : ℕ} {c : eachar (TableGroup T) ≃* Multiplicative (Fin a → ZMod p)} (hc : CoordSpec c)
include hmul hc

omit hc in
theorem any_eacharL_iff (z : TableGroup T) :
    (eacharL T).any (· == z.1) = true ↔ z ∈ eachar (TableGroup T) := by
  rw [eacharL_eq hmul, List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hyz⟩
    rw [beq_iff_eq] at hyz
    subst hyz
    exact val_mem_subList.1 hy
  · intro hz
    exact ⟨z.1, val_mem_subList.2 hz, beq_self_eq_true _⟩

omit hc in
include hc in
/-- **`iotaL` lists `ι(x)`.** -/
theorem iotaL_spec {k : FMat × List ℕ} {x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin (desc T).length)}
    (h1 : decMat (decFp p) a a k.1 = (x.1 : Matrix (Fin a) (Fin a) (ZMod p)))
    (h2 : PermRep (desc T).length k.2 x.2) :
    PermRep (T.length + (desc T).length) (iotaL T k) (iotaHom c x) := by
  have := Fact.mk hc.prime
  refine ⟨by simp [iotaL], fun i => ?_⟩
  rw [iotaHom_apply]
  obtain ⟨i, hi⟩ := i
  by_cases hiT : i < T.length
  · let z : TableGroup T := ⟨i, hiT⟩
    have e1 : (iotaL T k).getD i 0 = if (eacharL T).any (· == z.1) then
        eltV T (mulVecF (primeL T) (basisL T).length k.1 (crdV T z.1)) else z.1 := by
      rw [iotaL, List.getD_eq_getElem _ _ (by simp; omega),
        List.getElem_append_left (by simpa using hiT), List.getElem_map, List.getElem_range]
    show (iotaL T k).getD i 0 = (iotaFun c x ⟨z.1, hi⟩ : ℕ)
    rw [e1]
    by_cases hz : z ∈ eachar (TableGroup T)
    · rw [(any_eacharL_iff hmul z).2 hz, ite_eq_left rfl, iotaFun_mem_val c x hz, eltV_spec hc,
        hc.hp, hc.ha, mulVecF_dec, h1]
      congr 4
      exact congrArg _ (crdV_spec hc ⟨z, hz⟩)
    · have hf : (eacharL T).any (· == z.1) = false := by
        rw [← Bool.not_eq_true]; exact fun h => hz ((any_eacharL_iff hmul z).1 h)
      rw [hf, iotaFun_nmem_val c x hz]
      rfl
  · obtain ⟨q, rfl⟩ : ∃ q, i = T.length + q := ⟨i - T.length, by omega⟩
    have hq : q < (desc T).length := by omega
    rw [iotaFun_ge_val c x ⟨q, hq⟩, iotaL, List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_append_right (by simp), List.getElem_map]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem_range]
    rw [h2.2 ⟨q, hq⟩]

omit hmul in
/-- **`decA` recovers the matrix of a pair.** -/
theorem decA_spec {w : List ℕ} {x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin (desc T).length)}
    (hw : PermRep (T.length + (desc T).length) w (iotaHom c x)) :
    decMat (decFp p) a a (decA T w) = (x.1 : Matrix (Fin a) (Fin a) (ZMod p)) := by
  have := Fact.mk hc.prime
  ext i j
  set b := (c.symm (Multiplicative.ofAdd (Pi.single j 1)) : eachar (TableGroup T))
  have hb : bElt T j = (b : TableGroup T).1 := bElt_spec hc j
  have hblt : (b : TableGroup T).1 < T.length + (desc T).length := by
    have := (b : TableGroup T).2; omega
  have hw' : w.getD (bElt T j) 0 = ((c.symm (Multiplicative.ofAdd ((x.1 : Matrix (Fin a) (Fin a)
      (ZMod p)) *ᵥ Pi.single j 1)) : eachar (TableGroup T)) : TableGroup T).1 := by
    have h := hw.2 ⟨(b : TableGroup T).1, hblt⟩
    rw [iotaHom_apply, iotaFun_mem_val c x b.2] at h
    rw [hb, h]
    simp [b]
  have hent : ((decA T w).getD i []).getD j [] = [velt (crdV T (w.getD (bElt T j) 0)) i] := by
    have hi : (i : ℕ) < (basisL T).length := hc.ha ▸ i.2
    have hj : (j : ℕ) < (basisL T).length := hc.ha ▸ j.2
    have hrow : (decA T w).getD i [] = (List.range (basisL T).length).map fun j =>
        [velt (crdV T (w.getD (bElt T j) 0)) i] := by
      rw [decA, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
    rw [hrow, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  simp only [decMat]
  rw [hent, decFp_singleton, hw', ← decVec_eq_velt, crdV_spec hc]
  simp

omit hmul hc in
/-- **`decG` recovers the permutation of `Q` of a pair.** -/
theorem decG_spec {w : List ℕ} {x : GL (Fin a) (ZMod p) × Equiv.Perm (Fin (desc T).length)}
    (hw : PermRep (T.length + (desc T).length) w (iotaHom c x)) :
    PermRep (desc T).length (decG T w) x.2 := by
  refine ⟨by simp [decG], fun q => ?_⟩
  rw [decG, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  have h := hw.2 ⟨T.length + q.1, by omega⟩
  rw [iotaHom_apply, iotaFun_ge_val c x q] at h
  rw [h]; omega

end Lists

end GroupIso.Layer
