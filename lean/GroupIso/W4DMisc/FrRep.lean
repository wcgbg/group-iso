import GroupIso.W4DMisc.FrGroup

/-!
# `transport:frames`: the representations of `H × GL(E)`

`transport:frames` ("The additional original representation on `E` increases the dimension
budget by `O(d)`, and `GL(E)` acts trivially on the catalogue"). The modules of `frBase` are those
of the input with `E` inserted at position `s`. For a representation `ρ` of `H` with the listed
values, `rhoN ρ` is the representation of `H × GL(E)`: `(a, h)` acts by `ρ_i(h)` on the module
`i` of the input (at position `shiftIdx s i`) and by `a` on `E` (`rhoN_repOK`). Every
representation with the listed values is of this form (`rho_eq_rhoN`).
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.ThreeTensor.TTI GroupIso.GroupIsoSec.ModAlg Matrix

/-! ### Inserting an entry -/

section Ins

variable {α : Type}

theorem insAt_length {s : ℕ} {x : α} {l : List α} (hs : s ≤ l.length) :
    (insAt s x l).length = l.length + 1 := by
  simp [insAt]; omega

theorem insAt_getD_s {s : ℕ} {x d : α} {l : List α} (hs : s ≤ l.length) :
    (insAt s x l).getD s d = x := by
  rw [insAt, List.getD_append_right _ _ _ _ (by simp)]
  simp [List.length_take, min_eq_left hs]

theorem insAt_getD_shift {s : ℕ} {x d : α} {l : List α} (hs : s ≤ l.length) (j : ℕ) :
    (insAt s x l).getD (shiftIdx s j) d = l.getD j d := by
  unfold shiftIdx insAt
  split_ifs with hj
  · rw [List.getD_append _ _ _ _ (by simp; omega)]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hj, ↓reduceIte]
  · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
    have : j + 1 - (l.take s).length = (j - s) + 1 := by simp; omega
    rw [this]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_drop]
    congr 2; omega

/-- The inverse of `shiftIdx s` away from `s`. -/
def unshift (s i : ℕ) : ℕ := if i < s then i else i - 1

theorem shiftIdx_unshift {s i : ℕ} (hi : i ≠ s) : shiftIdx s (unshift s i) = i := by
  unfold shiftIdx unshift; split_ifs <;> omega

theorem unshift_shiftIdx (s j : ℕ) : unshift s (shiftIdx s j) = j := by
  unfold shiftIdx unshift; split_ifs <;> omega

theorem shiftIdx_ne (s j : ℕ) : shiftIdx s j ≠ s := by
  unfold shiftIdx; split_ifs <;> omega

theorem shiftIdx_lt {s j n : ℕ} (hj : j < n) : shiftIdx s j < n + 1 := by
  unfold shiftIdx; split_ifs <;> omega

end Ins

/-- Decoding at two equal sizes. -/
theorem decMat_castM {K : Type*} [CommRing K] (dec : FElt → K) {a b : ℕ} (h : a = b) (A : FMat) :
    decMat dec b b A = castM h (decMat dec a a A) := by
  subst h; simp

/-- A family of matrices at two equal indices. -/
theorem castM_family {K : Type*} [CommRing K] {D : ℕ → ℕ} (F : (k : ℕ) → Matrix (Fin (D k))
    (Fin (D k)) K) {k k' n : ℕ} (h : k = k') (hA : D k = n) (hB : D k' = n) :
    castM hA (F k) = castM hB (F k') := by
  subst h; rfl

/-! ### The modules -/

section Rep

variable (r c : ℕ) (I : FramesInst)

theorem frD_shift (hs : I.s ≤ I.dims.length) (j : ℕ) : (frBase r c I).d (shiftIdx I.s j) = I.d j :=
  insAt_getD_shift hs j

theorem frD_s (hs : I.s ≤ I.dims.length) : (frBase r c I).d I.s = I.e :=
  insAt_getD_s hs

theorem frD_unshift (hs : I.s ≤ I.dims.length) {i : ℕ} (hi : i ≠ I.s) :
    I.d (unshift I.s i) = (frBase r c I).d i := by
  rw [← frD_shift r c I hs, shiftIdx_unshift hi]

theorem frDims_length (hs : I.s ≤ I.dims.length) : (frBase r c I).dims.length = I.dims.length + 1 :=
  insAt_length hs

variable [Fact I.p.Prime] (hb : I.p ^ I.e ≤ frNB c I) (hperms : PermsOK I.m I.gens)
  (hs : I.s ≤ I.dims.length)

/-- **The representations of `H × GL(E)`** from those of `H`. -/
noncomputable def rhoN (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))
    (i : ℕ) : (frBase r c I).H →* Matrix (Fin ((frBase r c I).d i)) (Fin ((frBase r c I).d i))
      (ZMod I.p) :=
  if hi : i = I.s then
    (castHom (by rw [hi, frD_s r c I hs])).comp ((Units.coeHom _).comp (hfst r c I hb hperms))
  else (castHom (frD_unshift r c I hs hi)).comp ((ρ (unshift I.s i)).comp (hsnd r c I hb hperms))

variable (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.p))

theorem rhoN_shift (j : ℕ) (h : (frBase r c I).H) :
    rhoN r c I hb hperms hs ρ (shiftIdx I.s j) h =
      castM (frD_shift r c I hs j).symm (ρ j (hsnd r c I hb hperms h)) := by
  unfold rhoN
  rw [dite_eq_right (shiftIdx_ne _ _)]
  exact castM_family (fun k => ρ k (hsnd r c I hb hperms h)) (unshift_shiftIdx _ _) _ _

theorem rhoN_s (h : (frBase r c I).H) :
    rhoN r c I hb hperms hs ρ I.s h = castM (frD_s r c I hs).symm (hfst r c I hb hperms h).val := by
  unfold rhoN
  rw [dite_eq_left rfl]
  rfl

/-! ### The listed generators -/

omit [Fact I.p.Prime] in
theorem frGens_length : (frGens c I).length = I.gens.length + (glGens I.p 1 (frNB c I) I.e).length := by
  simp [frGens]

omit [Fact I.p.Prime] in
theorem frGens_get_lt {j : ℕ} (hj : j < I.gens.length) (hj' : j < (frGens c I).length) :
    (frGens c I)[j] = pairPermK I.p I.e (frNB c I) I.m (idM 1 I.e, I.gens[j]) := by
  simp only [frGens]
  rw [List.getElem_append_left (by simpa using hj)]
  simp

omit [Fact I.p.Prime] in
theorem frGens_get_ge {j : ℕ} (hj : I.gens.length ≤ j) (hj' : j < (frGens c I).length) :
    (frGens c I)[j] = pairPermK I.p I.e (frNB c I) I.m
      ((glGens I.p 1 (frNB c I) I.e)[j - I.gens.length]'(by rw [frGens_length] at hj'; omega),
        List.range I.m) := by
  simp only [frGens]
  rw [List.getElem_append_right (by simpa using hj)]
  simp

omit [Fact I.p.Prime] in
theorem frReps_getD_lt (hrl : I.reps.length = I.gens.length) {j : ℕ} (hj : j < I.gens.length) :
    (frReps c I).getD j [] = insAt I.s (idM 1 I.e) (I.reps.getD j []) := by
  simp only [frReps]
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
    List.getD_eq_getElem _ _ (by omega), List.getElem_map]

omit [Fact I.p.Prime] in
theorem frReps_getD_ge (hrl : I.reps.length = I.gens.length) {j : ℕ} (hj : I.gens.length ≤ j)
    (hk : j - I.gens.length < (glGens I.p 1 (frNB c I) I.e).length) :
    (frReps c I).getD j [] =
      insAt I.s ((glGens I.p 1 (frNB c I) I.e).getD (j - I.gens.length) []) (idRow I) := by
  simp only [frReps]
  rw [List.getD_append_right _ _ _ _ (by simp; omega)]
  simp only [List.length_map, hrl]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ hk,
    List.getElem_map]

/-! ### Values on the generators -/

omit [Fact I.p.Prime] in
theorem idRow_length : (idRow I).length = I.dims.length := by simp [idRow]

omit [Fact I.p.Prime] in
theorem idRow_getD {j : ℕ} (hj : j < I.dims.length) : (idRow I).getD j [] = idM 1 (I.d j) := by
  rw [idRow, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  rfl

omit [Fact I.p.Prime] in
theorem getD_map_lt {α β : Type*} (f : α → β) (l : List α) (d : α) (d' : β) {j : ℕ}
    (hj : j < l.length) : (l.map f).getD j d' = f (l.getD j d) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]

/-- The generator `(1, τ)` of `H × GL(E)`. -/
theorem gen_lt_eq {j : ℕ} (hj : j < I.gens.length) (hj' : j < (frGens c I).length)
    {σ : Equiv.Perm (Fin (frBase r c I).m)} (hσ : PermRep (frBase r c I).m (frGens c I)[j] σ)
    {τ : Equiv.Perm (Fin I.m)} (hτ : PermRep I.m I.gens[j] τ) (hm : σ ∈ (frBase r c I).H) :
    (⟨σ, hm⟩ : (frBase r c I).H) =
      iotaH r c I hb hperms ⟨τ, mem_genGroup_of_permRep (List.getElem_mem hj) hτ⟩ := by
  apply Subtype.ext
  refine PermRep.unique hσ ?_
  rw [frGens_get_lt c I hj hj']
  exact pairPermK_rep hb (x := (1, τ)) (by rw [decMatFp_idM]; rfl) hτ

/-- The generator `(a, 1)` of `H × GL(E)`. -/
theorem gen_ge_eq {j : ℕ} (hj : I.gens.length ≤ j) (hj' : j < (frGens c I).length)
    {σ : Equiv.Perm (Fin (frBase r c I).m)} (hσ : PermRep (frBase r c I).m (frGens c I)[j] σ)
    (hm : σ ∈ (frBase r c I).H) :
    ∃ a : GL (Fin I.e) (ZMod I.p), (a : Matrix _ _ _) = decMat (decFp I.p) I.e I.e
      ((glGens I.p 1 (frNB c I) I.e).getD (j - I.gens.length) []) ∧
      (⟨σ, hm⟩ : (frBase r c I).H) = kappaE r c I hb hperms a := by
  have hk : j - I.gens.length < (glGens I.p 1 (frNB c I) I.e).length := by
    rw [frGens_length] at hj'; omega
  have hA := List.getElem_mem hk
  refine ⟨nonsingInvUnit _ (isUnit_of_mem_glGens hA), by
    rw [List.getD_eq_getElem _ _ hk]; rfl, Subtype.ext ?_⟩
  refine PermRep.unique hσ ?_
  rw [frGens_get_ge c I hj hj']
  exact pairPermK_rep hb (x := (nonsingInvUnit _ (isUnit_of_mem_glGens hA), 1)) rfl
    (permRep_range _)

/-- **`rhoN ρ` has the listed values** when `ρ` has. -/
theorem rhoN_repOK (hrl : I.reps.length = I.gens.length)
    (hrw : ∀ row ∈ I.reps, row.length = I.dims.length) (hρ : I.RepOK ρ) :
    (frBase r c I).RepOK (decFp (frBase r c I).field.p) (rhoN r c I hb hperms hs ρ) := by
  intro i hi j hj σ hσ
  have hi' : i < I.dims.length + 1 := by rwa [frDims_length r c I hs] at hi
  have hlen : (frReps c I).length = (frGens c I).length := by
    simp [frReps, frGens, hrl]
  show _ = ((frReps c I).map fun row => decMat (decFp I.p) ((frBase r c I).d i)
    ((frBase r c I).d i) (row.getD i [])).getD j 1
  rw [getD_map_lt _ _ [] _ (by rw [hlen]; exact hj)]
  by_cases hjn : j < I.gens.length
  · obtain ⟨τ, hτ⟩ := hperms _ (List.getElem_mem hjn)
    refine (congrArg (rhoN r c I hb hperms hs ρ i)
      (gen_lt_eq r c I hb hperms hjn hj hσ hτ (mem_genGroup_of_permRep (List.getElem_mem hj) hσ))).trans ?_
    rw [frReps_getD_lt c I hrl hjn]
    have hrow : I.s ≤ (I.reps.getD j []).length := by
      rw [List.getD_eq_getElem _ _ (by omega), hrw _ (List.getElem_mem _)]; exact hs
    by_cases his : i = I.s
    · subst his
      rw [rhoN_s, hfst_iotaH, Units.val_one, castM_one, insAt_getD_s hrow,
        decMat_castM _ (frD_s r c I hs).symm, decMatFp_idM, castM_one]
    · obtain ⟨j', rfl⟩ : ∃ j', i = shiftIdx I.s j' := ⟨unshift I.s i, (shiftIdx_unshift his).symm⟩
      have hj' : j' < I.dims.length := by
        unfold shiftIdx at hi' his; split_ifs at hi' his <;> omega
      rw [rhoN_shift, hsnd_iotaH, insAt_getD_shift hrow,
        decMat_castM _ (frD_shift r c I hs j').symm]
      congr 1
      have := hρ j' hj' j hjn τ hτ
      rw [this, getD_map_lt _ _ [] _ (by omega)]
  · have hjn' : I.gens.length ≤ j := by omega
    obtain ⟨a, ha, he⟩ := gen_ge_eq r c I hb hperms hjn' hj hσ
      (mem_genGroup_of_permRep (List.getElem_mem hj) hσ)
    have hk : j - I.gens.length < (glGens I.p 1 (frNB c I) I.e).length := by
      have := hj; rw [show (frBase r c I).gens = frGens c I from rfl, frGens_length] at this; omega
    refine (congrArg (rhoN r c I hb hperms hs ρ i) he).trans ?_
    rw [frReps_getD_ge c I hrl hjn' hk]
    by_cases his : i = I.s
    · subst his
      rw [rhoN_s, hfst_kappaE, insAt_getD_s (by rw [idRow_length]; exact hs),
        decMat_castM _ (frD_s r c I hs).symm, ha]
    · obtain ⟨j', rfl⟩ : ∃ j', i = shiftIdx I.s j' := ⟨unshift I.s i, (shiftIdx_unshift his).symm⟩
      have hj' : j' < I.dims.length := by
        unfold shiftIdx at hi' his; split_ifs at hi' his <;> omega
      rw [rhoN_shift, hsnd_kappaE, map_one, castM_one,
        insAt_getD_shift (by rw [idRow_length]; exact hs), idRow_getD I hj',
        decMat_castM _ (frD_shift r c I hs j').symm, decMatFp_idM, castM_one]

/-- The representations of `H` inside a representation of `H × GL(E)`. -/
noncomputable def restrictRho (ρ' : (i : ℕ) → (frBase r c I).H →*
    Matrix (Fin ((frBase r c I).d i)) (Fin ((frBase r c I).d i)) (ZMod I.p)) (j : ℕ) :
    I.H →* Matrix (Fin (I.d j)) (Fin (I.d j)) (ZMod I.p) :=
  (castHom (frD_shift r c I hs j)).comp ((ρ' (shiftIdx I.s j)).comp (iotaH r c I hb hperms))

theorem restrictRho_repOK (hrl : I.reps.length = I.gens.length)
    (hrw : ∀ row ∈ I.reps, row.length = I.dims.length) (ρ' : (i : ℕ) → (frBase r c I).H →*
      Matrix (Fin ((frBase r c I).d i)) (Fin ((frBase r c I).d i)) (ZMod I.p))
    (hρ' : (frBase r c I).RepOK (decFp (frBase r c I).field.p) ρ') :
    I.RepOK (restrictRho r c I hb hperms hs ρ') := by
  intro j' hj' j hj τ hτ
  have hjF : j < (frGens c I).length := by rw [frGens_length]; omega
  have hσ : PermRep (frBase r c I).m (frGens c I)[j] (pairHomK hb I.m (1, τ)) := by
    rw [frGens_get_lt c I hj hjF]
    exact pairPermK_rep hb (x := (1, τ)) (by rw [decMatFp_idM]; rfl) hτ
  have hi : shiftIdx I.s j' < (frBase r c I).dims.length := by
    rw [frDims_length r c I hs]; exact shiftIdx_lt hj'
  have key : ρ' (shiftIdx I.s j') ⟨pairHomK hb I.m (1, τ),
      mem_genGroup_of_permRep (List.getElem_mem hjF) hσ⟩ = ((frReps c I).map fun row =>
        decMat (decFp I.p) ((frBase r c I).d (shiftIdx I.s j')) ((frBase r c I).d (shiftIdx I.s j'))
          (row.getD (shiftIdx I.s j') [])).getD j 1 := hρ' _ hi j hjF _ hσ
  have hlen : (frReps c I).length = (frGens c I).length := by simp [frReps, frGens, hrl]
  have hrow : I.s ≤ (I.reps.getD j []).length := by
    rw [List.getD_eq_getElem _ _ (by omega), hrw _ (List.getElem_mem _)]; exact hs
  rw [getD_map_lt _ _ [] _ (by rw [hlen]; exact hjF), frReps_getD_lt c I hrl hj,
    insAt_getD_shift hrow, decMat_castM _ (frD_shift r c I hs j').symm] at key
  show castM _ (ρ' (shiftIdx I.s j') (iotaH r c I hb hperms _)) = _
  have he : iotaH r c I hb hperms ⟨τ, mem_genGroup_of_permRep (List.getElem_mem hj) hτ⟩ =
      ⟨pairHomK hb I.m (1, τ), mem_genGroup_of_permRep (List.getElem_mem hjF) hσ⟩ := rfl
  rw [he, key, castM_trans, castM_rfl, getD_map_lt _ _ [] _ (by omega)]

/-- **Every representation of `H × GL(E)` with the listed values is `rhoN` of its restriction.** -/
theorem rho_eq_rhoN (hrl : I.reps.length = I.gens.length)
    (hrw : ∀ row ∈ I.reps, row.length = I.dims.length) (ρ' : (i : ℕ) → (frBase r c I).H →*
      Matrix (Fin ((frBase r c I).d i)) (Fin ((frBase r c I).d i)) (ZMod I.p))
    (hρ' : (frBase r c I).RepOK (decFp (frBase r c I).field.p) ρ') {i : ℕ}
    (hi : i < (frBase r c I).dims.length) :
    ρ' i = rhoN r c I hb hperms hs (restrictRho r c I hb hperms hs ρ') i :=
  homOnGens_unique' (hρ' i hi) (rhoN_repOK r c I hb hperms hs _ hrl hrw
    (restrictRho_repOK r c I hb hperms hs hrl hrw ρ' hρ') i hi)

end Rep

end GroupIso.W4DMisc
