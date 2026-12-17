import GroupIso.Classical.Alg.Cogen.W7.KerDefs
import GroupIso.MatrixGroup.Alg.HomogPolyTime

/-!
# The kernel presentation of Step 1 of `family:representation-reduction`: polynomial time

Certificates for the algorithm of `KerDefs.lean` (`family:representation-reduction`). The only loop with a
growing state is the greedy choice (`kerStep`): each step adds one candidate and its columns,
whose sizes are bounded by the size of the list of candidates, so the fold rule
`ComputableInPolyTime.foldlWith_of_bounded_growth` applies, as for `selH`.
-/

namespace GroupIso.W7Cogen

open Turing.MultiTapeTM GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg
  ComputableInPolyTime

/-- The encoding of kernel types. -/
noncomputable abbrev encTy : Option (ℕ × Bool) ↪ List Bool := encOption (encPair encUnary encBool)

/-- The encoding of candidates and kernel summands `(τ, u, X)`. -/
noncomputable abbrev encIt : Option (ℕ × Bool) × ℕ × FMat ↪ List Bool :=
  encPair encTy (encPair encUnary encFMat)

theorem annL_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ) × List FVec => annL x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary encUnary) (encList encFVec)) encFMat := by
  unfold annL
  exact FpLA.kernel_polyTime.comp (g := fun x : (ℕ × ℕ) × List FVec =>
    (x.1.1, x.2.length, x.1.2, x.2)) (by polytime)

theorem trL_polyTime : ComputableInPolyTime (fun x : ℕ × FMat => trL x.1 x.2)
    (encPair encUnary encFMat) encFMat := by
  unfold trL
  polytime

theorem rmulW_polyTime : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × ℕ) × FMat × FMat =>
    rmulW x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair encFMat encFMat)) encFMat := by
  unfold rmulW
  polytime

theorem pqCoef_polyTime : ComputableInPolyTime
    (fun x : (ℕ × FMat × FMat × FMat × FMat) × ℕ × ℕ × ℕ × ℕ =>
      pqCoef x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair (encPair encUnary (encPair encFMat (encPair encFMat (encPair encFMat encFMat))))
      (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))) encUnary := by
  unfold pqCoef
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem annL_polyTime' {p n : γ → ℕ} {S : γ → List FVec}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hS : ComputableInPolyTime S enc (encList encFVec)) :
    ComputableInPolyTime (fun x => annL (p x) (n x) (S x)) enc encFMat :=
  annL_polyTime.comp (g := fun x => ((p x, n x), S x)) ((hp.prod hn).prod hS)

@[fun_prop]
theorem trL_polyTime' {u : γ → ℕ} {M : γ → FMat}
    (hu : ComputableInPolyTime u enc encUnary) (hM : ComputableInPolyTime M enc encFMat) :
    ComputableInPolyTime (fun x => trL (u x) (M x)) enc encFMat :=
  trL_polyTime.comp (g := fun x => (u x, M x)) (hu.prod hM)

@[fun_prop]
theorem rmulW_polyTime' {p n m k : γ → ℕ} {A B : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hA : ComputableInPolyTime A enc encFMat) (hB : ComputableInPolyTime B enc encFMat) :
    ComputableInPolyTime (fun x => rmulW (p x) (n x) (m x) (k x) (A x) (B x)) enc encFMat :=
  rmulW_polyTime.comp (g := fun x => ((p x, n x, m x, k x), A x, B x))
    ((hp.prod (hn.prod (hm.prod hk))).prod (hA.prod hB))

@[fun_prop]
theorem pqCoef_polyTime' {p k l s c : γ → ℕ} {P Q P' Q' : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hP : ComputableInPolyTime P enc encFMat)
    (hQ : ComputableInPolyTime Q enc encFMat) (hP' : ComputableInPolyTime P' enc encFMat)
    (hQ' : ComputableInPolyTime Q' enc encFMat) (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) (hs : ComputableInPolyTime s enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) :
    ComputableInPolyTime (fun x => pqCoef (p x) (P x) (Q x) (P' x) (Q' x) (k x) (l x) (s x) (c x))
      enc encUnary :=
  pqCoef_polyTime.comp (g := fun x => ((p x, P x, Q x, P' x, Q' x), k x, l x, s x, c x))
    ((hp.prod (hP.prod (hQ.prod (hP'.prod hQ')))).prod (hk.prod (hl.prod (hs.prod hc))))

end Compositional

theorem pqRow_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × FMat × FMat × FMat × FMat) × ℕ × ℕ =>
      pqRow x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2.1 x.1.2.2.2.2.2.1 x.1.2.2.2.2.2.2
        x.2.1 x.2.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      (encPair encFMat (encPair encFMat encFMat)))))) (encPair encUnary encUnary)) encFVec := by
  unfold pqRow
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem pqRow_polyTime' {p n u k l : γ → ℕ} {P Q P' Q' : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (hP : ComputableInPolyTime P enc encFMat)
    (hQ : ComputableInPolyTime Q enc encFMat) (hP' : ComputableInPolyTime P' enc encFMat)
    (hQ' : ComputableInPolyTime Q' enc encFMat) (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun x => pqRow (p x) (n x) (u x) (P x) (Q x) (P' x) (Q' x) (k x) (l x))
      enc encFVec :=
  pqRow_polyTime.comp (g := fun x => ((p x, n x, u x, P x, Q x, P' x, Q' x), k x, l x))
    ((hp.prod (hn.prod (hu.prod (hP.prod (hQ.prod (hP'.prod hQ')))))).prod (hk.prod hl))

end Compositional

/-- The encoding of condition lists. -/
noncomputable abbrev encConds : List (ℕ × FMat × FMat × FMat × FMat) ↪ List Bool :=
  encList (encPair encUnary (encPair encFMat (encPair encFMat (encPair encFMat encFMat))))

theorem pqRows_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List (ℕ × FMat × FMat × FMat × FMat) => pqRows x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) encConds) encFMat := by
  unfold pqRows
  polytime

theorem solMats_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List (ℕ × FMat × FMat × FMat × FMat) =>
      solMats x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) encConds) (encList encFMat) := by
  have hrows := pqRows_polyTime
  have hk := FpLA.kernel_polyTime
  unfold solMats
  have h1 : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List (ℕ × FMat × FMat × FMat × FMat) =>
      (x.1.1, (pqRows x.1.1 x.1.2.1 x.1.2.2 x.2).length, x.1.2.1 * x.1.2.2,
        pqRows x.1.1 x.1.2.1 x.1.2.2 x.2))
      (encPair (encPair encUnary (encPair encUnary encUnary)) encConds) FpLA.encMatIn := by
    polytime
  have h2 := hk.comp (g := fun x : (ℕ × ℕ × ℕ) × List (ℕ × FMat × FMat × FMat × FMat) =>
      (x.1.1, (pqRows x.1.1 x.1.2.1 x.1.2.2 x.2).length, x.1.2.1 * x.1.2.2,
        pqRows x.1.1 x.1.2.1 x.1.2.2 x.2)) h1
  exact ComputableInPolyTime.mapWith (encA := encFVec) (encB := encFMat)
    (encP := encPair encUnary encUnary)
    (par := fun x : (ℕ × ℕ × ℕ) × List (ℕ × FMat × FMat × FMat × FMat) => (x.1.2.1, x.1.2.2))
    (list := fun x => FpLA.kernel x.1.1 (pqRows x.1.1 x.1.2.1 x.1.2.2 x.2).length
      (x.1.2.1 * x.1.2.2) (pqRows x.1.1 x.1.2.1 x.1.2.2 x.2))
    (f := fun q => vecToMatR q.1.1 q.1.2 q.2) (by polytime) (by polytime) h2

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem solMats_polyTime' {p n u : γ → ℕ} {cs : γ → List (ℕ × FMat × FMat × FMat × FMat)}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (hcs : ComputableInPolyTime cs enc encConds) :
    ComputableInPolyTime (fun x => solMats (p x) (n x) (u x) (cs x)) enc (encList encFMat) :=
  solMats_polyTime.comp (g := fun x => ((p x, n x, u x), cs x)) ((hp.prod (hn.prod hu)).prod hcs)

end Compositional

theorem condsOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × FMat × ℕ × FMat) × List (ℕ × FMat × FMat × FMat × FMat) =>
      condsOf x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encFMat (encPair encUnary encFMat))))
      encConds) encConds := by
  unfold condsOf
  polytime

theorem qsTriv_polyTime : ComputableInPolyTime
    (fun x : ℕ × FMat × List FMat => qsTriv x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encFMat (encList encFMat))) encConds := by
  unfold qsTriv
  polytime

theorem qsNat_polyTime : ComputableInPolyTime
    (fun x : (List FMat × ℕ) × FMat × List FMat => qsNat x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair (encList encFMat) encUnary) (encPair encFMat (encList encFMat)))
    encConds := by
  unfold qsNat
  polytime

theorem qsDual_polyTime : ComputableInPolyTime
    (fun x : (List FMat × ℕ) × FMat × List FMat => qsDual x.1.1 x.1.2 x.2.1 x.2.2)
    (encPair (encPair (encList encFMat) encUnary) (encPair encFMat (encList encFMat)))
    encConds := by
  unfold qsDual
  polytime

theorem itemsOf_polyTime : ComputableInPolyTime
    (fun x : (Option (ℕ × Bool) × ℕ) × List FMat => itemsOf x.1.1 x.1.2 x.2)
    (encPair (encPair encTy encUnary) (encList encFMat)) (encList encIt) := by
  unfold itemsOf
  polytime

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem condsOf_polyTime' {u rA rE : γ → ℕ} {NA NEpi : γ → FMat}
    {rest : γ → List (ℕ × FMat × FMat × FMat × FMat)}
    (hu : ComputableInPolyTime u enc encUnary) (hrA : ComputableInPolyTime rA enc encUnary)
    (hNA : ComputableInPolyTime NA enc encFMat) (hrE : ComputableInPolyTime rE enc encUnary)
    (hNE : ComputableInPolyTime NEpi enc encFMat) (hr : ComputableInPolyTime rest enc encConds) :
    ComputableInPolyTime (fun x => condsOf (u x) (rA x) (NA x) (rE x) (NEpi x) (rest x)) enc
      encConds :=
  condsOf_polyTime.comp (g := fun x => ((u x, rA x, NA x, rE x, NEpi x), rest x))
    ((hu.prod (hrA.prod (hNA.prod (hrE.prod hNE)))).prod hr)

@[fun_prop]
theorem qsTriv_polyTime' {G : γ → ℕ} {NI : γ → FMat} {NIA : γ → List FMat}
    (hG : ComputableInPolyTime G enc encUnary) (hNI : ComputableInPolyTime NI enc encFMat)
    (hNIA : ComputableInPolyTime NIA enc (encList encFMat)) :
    ComputableInPolyTime (fun x => qsTriv (G x) (NI x) (NIA x)) enc encConds :=
  qsTriv_polyTime.comp (g := fun x => (G x, NI x, NIA x)) (hG.prod (hNI.prod hNIA))

@[fun_prop]
theorem qsNat_polyTime' {col : γ → List FMat} {d : γ → ℕ} {NI : γ → FMat}
    {NIA : γ → List FMat}
    (hg : ComputableInPolyTime col enc (encList encFMat)) (hd : ComputableInPolyTime d enc encUnary)
    (hNI : ComputableInPolyTime NI enc encFMat)
    (hNIA : ComputableInPolyTime NIA enc (encList encFMat)) :
    ComputableInPolyTime (fun x => qsNat (col x) (d x) (NI x) (NIA x)) enc encConds :=
  qsNat_polyTime.comp (g := fun x => ((col x, d x), NI x, NIA x))
    ((hg.prod hd).prod (hNI.prod hNIA))

@[fun_prop]
theorem qsDual_polyTime' {col : γ → List FMat} {d : γ → ℕ} {NI : γ → FMat}
    {NIA : γ → List FMat}
    (hg : ComputableInPolyTime col enc (encList encFMat)) (hd : ComputableInPolyTime d enc encUnary)
    (hNI : ComputableInPolyTime NI enc encFMat)
    (hNIA : ComputableInPolyTime NIA enc (encList encFMat)) :
    ComputableInPolyTime (fun x => qsDual (col x) (d x) (NI x) (NIA x)) enc encConds :=
  qsDual_polyTime.comp (g := fun x => ((col x, d x), NI x, NIA x))
    ((hg.prod hd).prod (hNI.prod hNIA))

@[fun_prop]
theorem itemsOf_polyTime' {τ : γ → Option (ℕ × Bool)} {u : γ → ℕ} {Xs : γ → List FMat}
    (hτ : ComputableInPolyTime τ enc encTy) (hu : ComputableInPolyTime u enc encUnary)
    (hX : ComputableInPolyTime Xs enc (encList encFMat)) :
    ComputableInPolyTime (fun x => itemsOf (τ x) (u x) (Xs x)) enc (encList encIt) :=
  itemsOf_polyTime.comp (g := fun x => ((τ x, u x), Xs x)) ((hτ.prod hu).prod hX)

end Compositional

/-- The encoding of the tuple of arguments of `kerItemsT` and `kerAlgT`. -/
noncomputable abbrev encKA : (ℕ × List ℕ × List (List FMat)) × (ℕ × ℕ × List FMat) ×
    (List FVec × List FVec × List FVec) × FMat ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encUnary) (encList (encList encFMat))))
    (encPair (encPair encUnary (encPair encUnary (encList encFMat)))
      (encPair (encPair (encList encFVec) (encPair (encList encFVec) (encList encFVec))) encFMat))

theorem kerItemsT_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List FMat)) × (ℕ × ℕ × List FMat) ×
        (List FVec × List FVec × List FVec) × FMat =>
      kerItemsT x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1.1 x.2.2.1.2.1
        x.2.2.1.2.2 x.2.2.2)
    encKA (encList encIt) := by
  unfold kerItemsT
  polytime

end GroupIso.W7Cogen

namespace GroupIso.W7Cogen

open Turing.MultiTapeTM GroupIso.Classical GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup.Alg
  ComputableInPolyTime

/-- The encoding of the state of the greedy choice. -/
noncomputable abbrev encSt : List (Option (ℕ × Bool) × ℕ × FMat) × List FVec ↪ List Bool :=
  encPair (encList encIt) (encList encFVec)

theorem kerStep_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ) × (List (Option (ℕ × Bool) × ℕ × FMat) × List FVec)) ×
        (Option (ℕ × Bool) × ℕ × FMat) => kerStep x.1.1.1 x.1.1.2 x.1.2 x.2)
    (encPair (encPair (encPair encUnary encUnary) encSt) encIt) encSt := by
  unfold kerStep
  have htest : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × (List (Option (ℕ × Bool) × ℕ × FMat) × List FVec)) ×
          (Option (ℕ × Bool) × ℕ × FMat) =>
        (List.range x.2.2.1).all fun c =>
          FpLA.memSpan x.1.1.1 x.1.1.2 x.1.2.2 (colOfR x.1.1.2 x.2.2.2 c))
      (encPair (encPair (encPair encUnary encUnary) encSt) encIt) encBool :=
    ComputableInPolyTime.allWith (encA := encUnary)
      (test := fun q : (((ℕ × ℕ) × (List (Option (ℕ × Bool) × ℕ × FMat) × List FVec)) ×
          (Option (ℕ × Bool) × ℕ × FMat)) × ℕ =>
        FpLA.memSpan q.1.1.1.1 q.1.1.1.2 q.1.1.2.2 (colOfR q.1.1.1.2 q.1.2.2.2 q.2))
      (by polytime) ComputableInPolyTime.id' (by polytime)
  exact ComputableInPolyTime.ite' htest (by polytime) (by polytime)

theorem length_enc_kerStep_le (p n : ℕ) (st : List (Option (ℕ × Bool) × ℕ × FMat) × List FVec)
    (it : Option (ℕ × Bool) × ℕ × FMat) (L : ℕ) (hL : (encIt it).length ≤ L) :
    (encSt (kerStep p n st it)).length ≤ (encSt st).length +
      (16 * L + 32 + L * (2 * (n * (2 * (2 * L + 1) + 1)) + 1)) := by
  unfold kerStep
  split_ifs
  · omega
  · have hu : it.2.1 ≤ L := by
      refine le_trans ?_ hL
      simp only [encIt, length_encPair, encUnary_apply, List.length_replicate]
      omega
    have hX : (encFMat it.2.2).length ≤ L := by
      refine le_trans ?_ hL
      simp only [encIt, length_encPair]
      omega
    have hcols : (encList encFVec ((List.range it.2.1).map (colOfR n it.2.2))).length ≤
        L * (2 * (n * (2 * (2 * L + 1) + 1)) + 1) := by
      refine (length_encList_le _ _ (b := n * (2 * (2 * L + 1) + 1)) fun c hc => ?_).trans ?_
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
        refine (length_enc_colOfR _ _ k).trans ?_
        gcongr
      · simp only [List.length_map, List.length_range]
        gcongr
    have hent : (encIt (it.1, 1, it.2.2)).length ≤ 2 * L + 4 := by
      refine le_trans ?_ (show 2 * (encIt it).length + 4 ≤ 2 * L + 4 by omega)
      simp only [encIt, length_encPair, encUnary_apply, List.length_replicate]
      omega
    have hτ : (encTy it.1).length ≤ L := by
      refine le_trans ?_ hL
      simp only [encIt, length_encPair]
      omega
    rw [← List.singleton_append]
    simp only [encSt, encIt, length_encPair, length_encList_append, length_encList_singleton,
      encUnary_apply, List.length_replicate]
    omega

theorem kerAlgT_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List ℕ × List (List FMat)) × (ℕ × ℕ × List FMat) ×
        (List FVec × List FVec × List FVec) × FMat =>
      kerAlgT x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1.1 x.2.2.1.2.1
        x.2.2.1.2.2 x.2.2.2)
    encKA (encList encIt) := by
  unfold kerAlgT
  have hitems := kerItemsT_polyTime
  have h := foldlWith_of_bounded_growth (encA := encIt) (encL := encList encIt) (encB := encSt)
    (encP := encPair encUnary encUnary)
    (par := fun x : (ℕ × List ℕ × List (List FMat)) × (ℕ × ℕ × List FMat) ×
        (List FVec × List FVec × List FVec) × FMat => (x.1.1, x.2.1.1))
    (list := fun x => kerItemsT x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2.1.1
      x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2)
    (init := fun x => (([] : List (Option (ℕ × Bool) × ℕ × FMat)), x.2.2.1.2.1))
    (step := fun q st it => kerStep q.1 q.2 st it)
    (by polytime) hitems (by polytime) kerStep_polyTime
    (growth := fun x => 16 * (encList encIt (kerItemsT x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.1
        x.2.1.2.2 x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2)).length + 32 +
      (encList encIt (kerItemsT x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.1
        x.2.1.2.2 x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2)).length *
      (2 * (x.2.1.1 * (2 * (2 * (encList encIt (kerItemsT x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.1
        x.2.1.2.2 x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2 x.2.2.2)).length + 1) + 1)) + 1)) ?_ ?_
  · exact (ComputableInPolyTime.fst _ _).comp h
  · have hE := hitems.polyBounded_length
    have hn : PolyBounded (fun x : (ℕ × List ℕ × List (List FMat)) × (ℕ × ℕ × List FMat) ×
        (List FVec × List FVec × List FVec) × FMat => (encKA x).length) (fun x => x.2.1.1) :=
      PolyBounded.mono PolyBounded.self fun x => by
        simp only [encKA, length_encPair, encUnary_apply, List.length_replicate]; omega
    exact (((PolyBounded.const 16).mul hE).add (PolyBounded.const 32)).add (hE.mul
      (((PolyBounded.const 2).mul (hn.mul (((PolyBounded.const 2).mul
        (((PolyBounded.const 2).mul hE).add (PolyBounded.const 1))).add
          (PolyBounded.const 1)))).add (PolyBounded.const 1)))
  · intro x st it hit
    exact length_enc_kerStep_le _ _ st it _ (length_enc_le_of_mem encIt hit)

/-- The encoding of instances as tuples. -/
noncomputable abbrev encTI : ReprRedInst.Tuple ↪ List Bool :=
  encPair encUnary (encPair (encList encUnary) (encPair (encList (encList encFMat))
    (encPair (encList (encList (encPair encUnary (encPair encBool encUnary))))
      (encPair (encList encFVec) (encPair (encList encFVec) encUnary)))))

/-- The encoding of a presented subquotient as a tuple. -/
noncomputable abbrev encTQ : ℕ × List FMat × List FVec × List FVec ↪ List Bool :=
  encPair encUnary (encPair (encList encFMat) (encPair (encList encFVec) (encList encFVec)))

/-- The encoding of answers as tuples. -/
noncomputable abbrev encTO : ReprRedOut.Tuple ↪ List Bool :=
  encPair (encPair encTQ encTQ) (encPair encFMat (encPair encFMat
    (encPair (encList (encPair (encOption (encPair encUnary encBool)) (encPair encUnary encFMat)))
      (encPair ModelPres.enc encFMat))))

/-- The arguments of `kerAlgT`, from the tuples of an instance and an answer. -/
def kerArgs (x : ReprRedInst.Tuple × ReprRedOut.Tuple) : (ℕ × List ℕ × List (List FMat)) ×
    (ℕ × ℕ × List FMat) × (List FVec × List FVec × List FVec) × FMat :=
  ((x.1.1, x.1.2.1, x.1.2.2.1), (x.2.1.1.1, x.2.1.2.1, x.2.1.1.2.1),
    (x.2.1.1.2.2.1, x.2.1.1.2.2.2, x.2.1.2.2.2.2), x.2.2.2.1)

theorem kerArgs_polyTime : ComputableInPolyTime kerArgs (encPair encTI encTO) encKA := by
  unfold kerArgs
  polytime

/-- **Polynomial time of the kernel presentation** (`family:representation-reduction`). -/
theorem kerAlg_polyTime : ComputableInPolyTime (fun x : ReprRedInst × ReprRedOut => kerAlg x.1 x.2)
    (encPair ReprRedInst.enc ReprRedOut.enc) (encList encIt) := by
  have hI : ComputableInPolyTime (fun x : ReprRedInst × ReprRedOut => ReprRedInst.equivTuple x.1)
      (encPair ReprRedInst.enc ReprRedOut.enc) encTI :=
    (ComputableInPolyTime.of_eq fun _ => by rw [ReprRedInst.enc, encOfEquiv_apply]).comp
      (ComputableInPolyTime.fst _ _)
  have hO : ComputableInPolyTime (fun x : ReprRedInst × ReprRedOut => ReprRedOut.equivTuple x.2)
      (encPair ReprRedInst.enc ReprRedOut.enc) encTO :=
    (ComputableInPolyTime.of_eq fun _ => by rw [ReprRedOut.enc, encOfEquiv_apply]).comp
      (ComputableInPolyTime.snd _ _)
  have h := kerAlgT_polyTime.comp (kerArgs_polyTime.comp (hI.prod hO))
  have heq : (fun x : ReprRedInst × ReprRedOut => kerAlg x.1 x.2) =
      (fun y : (ℕ × List ℕ × List (List FMat)) × (ℕ × ℕ × List FMat) ×
          (List FVec × List FVec × List FVec) × FMat =>
        kerAlgT y.1.1 y.1.2.1 y.1.2.2 y.2.1.1 y.2.1.2.1 y.2.1.2.2 y.2.2.1.1 y.2.2.1.2.1
          y.2.2.1.2.2 y.2.2.2) ∘ (kerArgs ∘ fun x : ReprRedInst × ReprRedOut =>
            (ReprRedInst.equivTuple x.1, ReprRedOut.equivTuple x.2)) := by
    funext x
    obtain ⟨⟨p, dims, gens, shape, P, N, budget⟩, ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _, _, _⟩⟩ := x
    rfl
  rw [heq]
  exact h

end GroupIso.W7Cogen
