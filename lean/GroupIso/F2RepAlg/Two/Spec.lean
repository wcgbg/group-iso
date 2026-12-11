import GroupIso.F2RepAlg.Two.Valid
import GroupIso.MTC.Alg.W7.Spec

/-!
# One radical layer of the lifting: the transporter and the corrections, for an arbitrary `*`-stable subalgebra

The statements and proofs of `MTC/Alg/W7/Spec.lean`, for an instance `x : GInst` whose basis
spans an arbitrary unital subalgebra `F` stable under the exchange-transpose involution
(`linear:represented-algebra-outputs`, "The represented-algebra outputs"), instead of the algebra `FAlg B` of
eq. (4.2): `x.FF = F`, `x.JJ = rad F` (`radS F`). Declarations that depend on `F` carry the
suffix `G` (the context `LCtx` becomes `LCtxG`); the algorithms are those of `W7MTC`.

`thm:matrix-tuple-now`, in the context `LCtxG` of one layer.

* `LCtxG.mem_Trans` (`thm:matrix-tuple-now`): `π(v)` lies in the transporter of `atInst` from `0` to
  the coordinates of `δ(y)` exactly when `c(v) ≡ δ(y) (mod ImSG)`.
* `LCtxG.yOf_spec` (`thm:matrix-tuple-now`): for `e ∈ ImSG`, `yOfL e` decodes to `y ∈ J^i` with
  `e ≡ y + y^* (mod J^{i+1})`.
* `LCtxG.card_le`: a subgroup of `(M(n, q) × M(n, q))^×` has at most `2^{2n² f}` elements, so a
  succinct generating set has at most `genBound = 2 n² f` elements.
-/

namespace GroupIso.F2RepAlg

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix
  GroupIso.W7MTC

namespace LCtxG

variable {x : GInst} {i : ℕ} {fo : FlagOut} {w : FPair} {S : List FPair}
  (C : LCtxG x i fo w S)

/-- `δ(y) = (y⁻¹)^* h y⁻¹ - 1`. -/
noncomputable abbrev δ : E x.n x.field.K := C.Λ.δ x.hh C.y

theorem cR_mem_Ker {u : (E x.n x.field.K)ˣ} (hu : u ∈ C.Λ.H) : Layer'.cR C.Λ u ∈ KerSG x i :=
  Layer'.cR_mem_Ker hu

/-- **The transporter** (`thm:matrix-tuple-now`): `π(v) ∈ Trans(0, δ)` exactly when
`c(v) ≡ δ(y) (mod ImSG)`. -/
theorem mem_Trans {v : (E x.n x.field.K)ˣ} (hv : v ∈ C.Hm) :
    C.π v ∈ C.I.Trans x.field.dec C.linH C.chH ↔ Layer'.cR C.Λ v - C.δ ∈ ImSG x i := by
  have hu : decVec x.field.dec (DQ x.field x.n fo) (zeroV x.field (DQ x.field x.n fo)) = 0 :=
    decVec_zeroV C.hx.1 _
  have hvv : decVec x.field.dec (DQ x.field x.n fo)
      (lamQL x.field x.n fo (pairToVec x.n (deltaL x.field x.n x.h w))) =
      ℓ (ιE x) (bb1 x fo) (bb2 x fo) C.δ := by
    have h := (decVec_lamQLG C.hfo C.hx C.hi (by rw [C.decPair_delta]; exact C.δ_mem)).1
    rw [C.decPair_delta] at h
    exact h
  have hvH := C.Hm_le hv
  constructor
  · rintro ⟨h, hh, heq⟩
    have heq2 : C.linH h *ᵥ decVec x.field.dec (DQ x.field x.n fo)
        (zeroV x.field (DQ x.field x.n fo)) + C.chH h = decVec x.field.dec (DQ x.field x.n fo)
          (lamQL x.field x.n fo (pairToVec x.n (deltaL x.field x.n x.h w))) := heq
    rw [hu, mulVec_zero, zero_add, hvv] at heq2
    have e := C.ψ_eq_of hh
    simp only [chH, e] at heq2
    exact (ℓ_eq_iff C.co (C.cR_mem_Ker hvH) C.δ_mem).1 heq2
  · intro h
    refine ⟨C.πH hv, rfl, ?_⟩
    show C.linH (C.πH hv) *ᵥ decVec x.field.dec (DQ x.field x.n fo)
        (zeroV x.field (DQ x.field x.n fo)) + C.chH (C.πH hv) = decVec x.field.dec
          (DQ x.field x.n fo) (lamQL x.field x.n fo (pairToVec x.n (deltaL x.field x.n x.h w)))
    rw [hu, mulVec_zero, zero_add, hvv]
    simp only [chH, C.ψ_πH hv]
    exact (ℓ_eq_iff C.co (C.cR_mem_Ker hvH) C.δ_mem).2 h

/-- Elements of `⟨gs⟩` listed as permutations are images under `π`. -/
theorem exists_units {ls : List (List ℕ)} {gs' : List (Equiv.Perm (Fin C.M))}
    (h : List.Forall₂ (PermRep C.M) ls gs') (hH : ∀ g ∈ gs', g ∈ C.I.H) :
    ∃ us : List (E x.n x.field.K)ˣ,
      List.Forall₂ (fun l u => PermRep C.M l (C.π u)) ls us ∧ (∀ u ∈ us, u ∈ C.Hm) ∧
        gs' = us.map C.π := by
  induction h with
  | nil => exact ⟨[], List.Forall₂.nil, by simp, rfl⟩
  | @cons l g ls gs' hlg _ ih =>
    obtain ⟨us, h1, h2, h3⟩ := ih fun g' hg' => hH g' (List.mem_cons_of_mem _ hg')
    have hg := hH g List.mem_cons_self
    rw [C.H_eq] at hg
    obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1 hg
    refine ⟨u :: us, List.Forall₂.cons hlg h1, ?_, by rw [h3]; rfl⟩
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact hu
    · exact h2 v hv

/-! ### The corrections -/

theorem ofE_add (a b : E x.n x.field.K) : ofE (a + b) = ofE a + ofE b := map_add (ιE x) a b

theorem ofE_smul (t : x.field.K) (a : E x.n x.field.K) : ofE (t • a) = t • ofE a :=
  map_smul (ιE x) t a

theorem ofE_sum {ι' : Type*} (s : Finset ι') (f : ι' → E x.n x.field.K) :
    ofE (∑ k ∈ s, f k) = ∑ k ∈ s, ofE (f k) := map_sum (ιE x) f s

theorem ofE_injective : Function.Injective (ofE : E x.n x.field.K → _) := (ιE x).injective

theorem decMat_colsToMat_mulVec' {K : Type*} [CommRing K] (dec : FElt → K) {D m : ℕ}
    {bs : List FVec} (hlen : bs.length = m) (v : Fin m → K) :
    decMat dec D m (colsToMat D bs) *ᵥ v = ∑ l : Fin m, v l • decVec dec D (bs.getD l []) := by
  funext r
  simp only [Matrix.mulVec, dotProduct, decMat, colsToMat, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [getD_getD_map_range _ _ _ _ r.2 (hlen ▸ l.2), entry, mul_comm]
  rfl

include C in
/-- **The correction** (`thm:matrix-tuple-now`): for `e ∈ ImSG`, `yOfL e` decodes to `y ∈ J^i` with
`e = y + y^* + w'`, `w' ∈ J^{i+1}`. -/
theorem yOf_spec {e : FPair} (he : decPair x.field.dec x.n e ∈ ImSG x i) :
    decPair x.field.dec x.n (yOfL x.field x.n fo e) ∈ x.JJ ^ i ∧
      ∃ w' ∈ x.JJ ^ (i + 1), decPair x.field.dec x.n e =
        decPair x.field.dec x.n (yOfL x.field x.n fo e) +
          estar x.n x.field.K (decPair x.field.dec x.n (yOfL x.field x.n fo e)) + w' := by
  have hF := C.hx.1
  set σ := estar x.n x.field.K
  set Jb := fo.1
  set J1b := fo.2.1
  set L : List FVec := Jb.map fun b => pairToVec x.n (addP x.field x.n b (starPairL x.n b))
  set L' : List FVec := J1b.map (pairToVec x.n)
  have hL : L.length = Jb.length := by simp [L]
  have hlb : ∀ k : Fin L.length, lbOf x.field (NN x.n) L k =
      ofE (decPair x.field.dec x.n (Jb[(k : ℕ)]'(hL ▸ k.2)) +
        σ (decPair x.field.dec x.n (Jb[(k : ℕ)]'(hL ▸ k.2)))) := by
    intro k
    simp only [lbOf, L, Fin.getElem_fin, List.getElem_map, decVec_pairToVec, decPair_addP hF,
      decPair_starPairL]
    rfl
  have hlb' : ∀ k : Fin L'.length, lbOf x.field (NN x.n) L' k =
      ofE (decPair x.field.dec x.n (J1b[(k : ℕ)]'(by simpa [L'] using k.2))) := by
    intro k
    simp only [lbOf, L', Fin.getElem_fin, List.getElem_map, decVec_pairToVec]
  -- the decomposition of `e`
  obtain ⟨y0, hy0, w0, hw0, he0⟩ := (C.Λ.mem_Im).1 he
  replace hy0 : y0 ∈ spanP x Jb := by rw [C.hfo.rad]; exact hy0
  replace hw0 : w0 ∈ spanP x J1b := by rw [C.hfo.rad']; exact hw0
  obtain ⟨c0, hc0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy0
  obtain ⟨d0, hd0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hw0
  -- a solution exists
  have hex : ∃ z : Fin (L ++ L').length → x.field.K,
      decMat x.field.dec (NN x.n) (L ++ L').length (colsToMat (NN x.n) (L ++ L')) *ᵥ z =
        decVec x.field.dec (NN x.n) (pairToVec x.n e) := by
    refine ⟨fun l => if h : (l : ℕ) < L.length then c0 ⟨l, hL ▸ h⟩ else
      d0 ⟨l - L.length, by have := l.2; simp [L'] at this ⊢; omega⟩, ?_⟩
    rw [colsToMat_append_mulVec, decVec_pairToVec, ← he0, comb]
    simp only [Fin.is_lt, ↓reduceDIte, Nat.add_sub_cancel_left,
      show ∀ k : Fin L'.length, ¬ (L.length + (k : ℕ) < L.length) from fun k => by omega,
      hlb, hlb']
    rw [ofE_add, ofE_add, ← hc0, ← hd0, ofE_sum, ofE_sum, map_sum, ofE_sum]
    congr 1
    · rw [← Finset.sum_add_distrib]
      refine (Fintype.sum_equiv (finCongr hL) _ _ fun k => ?_)
      simp only [finCongr_apply, map_smul, ofE_smul, ofE_add, smul_add]
      rfl
    · refine (Fintype.sum_equiv (finCongr (by simp [L'])) _ _ fun k => ?_)
      simp only [finCongr_apply, ofE_smul]
      rfl
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1
    (mt (solve_eq_none_iff hF _ _ _ _).1 (not_not.2 hex))
  have hsol := (solve_some hF hz).1
  set zf : ℕ → x.field.K := fun l => x.field.dec (z.getD l [])
  -- the decoded `y`
  set y := ∑ k : Fin Jb.length, zf k • decPair x.field.dec x.n Jb[(k : ℕ)]
  set w' := ∑ k : Fin J1b.length, zf (Jb.length + k) • decPair x.field.dec x.n J1b[(k : ℕ)]
  have hy : decPair x.field.dec x.n (yOfL x.field x.n fo e) = y := by
    rw [yOfL, show corrMat x.field x.n fo = colsToMat (NN x.n) (L ++ L') from rfl,
      show (corrCols x.field x.n fo) = L ++ L' from rfl, hz, Option.getD_some, decPair_vecToPair,
      decVec_mulVecR hF, decMat_colsToMat_mulVec' _ (by simp)]
    apply ofE_injective
    rw [ofE_toE, ofE_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ofE_smul, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
      decVec_pairToVec]
    congr 1
    simp only [decVec, zf]
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt k.2, ← List.getD_eq_getElem?_getD]
  have hyI : y ∈ x.JJ ^ i := by
    rw [← C.hfo.rad]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hwI : w' ∈ x.JJ ^ (i + 1) := by
    rw [← C.hfo.rad']
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine ⟨hy ▸ hyI, w', hwI, ?_⟩
  rw [hy]
  apply ofE_injective
  rw [← decVec_pairToVec, ← hsol, colsToMat_append_mulVec, comb]
  simp only [hlb, hlb']
  rw [ofE_add, ofE_add, map_sum, ofE_sum, ofE_sum, ofE_sum, ← Finset.sum_add_distrib]
  congr 1
  · refine (Fintype.sum_equiv (finCongr hL) _ _ fun k => ?_)
    simp only [finCongr_apply, Fin.val_cast, map_smul, ofE_smul, ofE_add, smul_add]
    rfl
  · refine (Fintype.sum_equiv (finCongr (by simp [L'])) _ _ fun k => ?_)
    simp only [finCongr_apply, Fin.val_cast, ofE_smul]
    show zf (L.length + k) • _ = zf (Jb.length + k) • _
    rw [hL]

/-! ### The number of generators -/

include C in
theorem card_K : Nat.card x.field.K = 2 ^ x.field.deg := by
  have h := Nat.card_congr (theta C.hx.1 1)
  rw [Nat.card_fin, Nat.card_fun, Nat.card_fin, pow_one, one_mul, C.hx.2.1] at h
  exact h.symm

include C in
theorem card_le (G : Subgroup (E x.n x.field.K)ˣ) : Nat.card G ≤ 2 ^ (2 * x.n * x.n * x.field.deg) := by
  have hfin : Finite x.field.K := Nat.finite_of_card_ne_zero (by rw [C.card_K]; positivity)
  have hfinE : Finite (E x.n x.field.K) := inferInstance
  have hfinU : Finite (E x.n x.field.K)ˣ := Finite.of_injective _ Units.val_injective
  have h1 : Nat.card G ≤ Nat.card (E x.n x.field.K)ˣ :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have h2 : Nat.card (E x.n x.field.K)ˣ ≤ Nat.card (E x.n x.field.K) :=
    Nat.card_le_card_of_injective _ Units.val_injective
  have h3 : Nat.card (E x.n x.field.K) = 2 ^ (2 * x.n * x.n * x.field.deg) := by
    rw [Nat.card_prod]
    show Nat.card (Fin x.n → Fin x.n → x.field.K) * Nat.card (Fin x.n → Fin x.n → x.field.K) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, C.card_K, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; ring
  omega

end LCtxG

end GroupIso.F2RepAlg
