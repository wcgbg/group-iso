import GroupIso.ThreeTensor.TTI2.Deep.Defs

/-!
# The image of the current group on the original spaces

`tensor:recursive-call-bounds-proof` (the continuing comparisons of a segment "form one chain, of length at most
`1 + log₂ |Γ|`"). The group `H` of `tensor:state` is a subgroup of `Γ = ∏_i GL(U_i)`, a matrix group
on the original spaces. In the calls, the group is a permutation group, acting on the original
spaces through the listed matrices of its generators (the current arguments while no argument
has been replaced, the modules `3, 4, 5` afterwards, `origIdx`). Its image in `Γ` is measured by
`imgCard R f K`, the number of matrix tuples by which the elements of `K ∩ H` act on the original
spaces, and `origCard R f = imgCard R f H` (`|H|` in the paper).

* `origCard_pos`, `origCard_le`: `1 ≤ |H| ≤ p^{S²}`, where `S` is the sum of the dimensions of the
  original spaces;
* `origCard_le_of_carries`: a call carrying the original spaces of `f` (`CarriesOrig`) acts on
  them as its group does in `f`, so its image is that of its group in `f`.
-/

namespace GroupIso.ThreeTensor.W3Deep

open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf instM)
open GroupIso.ThreeTensor.TTI (TRoot PostT CallOK callOK_valid)
open GroupIso.ThreeTensor.TTI2

/-- The tuples of matrices on the three original spaces of a call. -/
abbrev OrigT (f : CallSt) : Type :=
  (i : Fin 3) → Matrix (Fin (f.1.d (origIdx f i))) (Fin (f.1.d (origIdx f i))) (ZMod (pOf f))

open Classical in
/-- The action of the group of a call on its original spaces, from a representation consistent
with the listed matrices (the trivial homomorphism if there is none). -/
noncomputable def origRep (R : TRoot) (f : CallSt) : grp f R.m →* OrigT f :=
  if h : ∃ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ then
    MonoidHom.pi fun i => (Classical.choose h) (origIdx f i)
  else 1

/-- **The image of `K ∩ H` on the original spaces**: the number of tuples of matrices by which the
elements of `K` in the group `H` of `f` act on the original spaces of `f`. -/
noncomputable def imgCard (R : TRoot) (f : CallSt) (K : Subgroup (Equiv.Perm (Fin R.m))) : ℕ :=
  Set.ncard {M : OrigT f | ∃ σ : grp f R.m, σ.1 ∈ K ∧ origRep R f σ = M}

/-- **The order of the image of the group of `f` in `Γ`** (`|H|` in `tensor:recursive-call-bounds-proof`). -/
noncomputable def origCard (R : TRoot) (f : CallSt) : ℕ := imgCard R f (grp f R.m)

variable {R : TRoot}

theorem origRep_apply {f : CallSt} (h : ∃ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ)
    (σ : grp f R.m) (i : Fin 3) : origRep R f σ i = (Classical.choose h) (origIdx f i) σ := by
  simp only [origRep, h, ↓reduceDIte]
  rfl

theorem finite_origT {f : CallSt} (hp : (pOf f).Prime) : Finite (OrigT f) := by
  have : NeZero (pOf f) := ⟨hp.ne_zero⟩
  infer_instance

theorem imgCard_mono {f : CallSt} (hp : (pOf f).Prime) {K K' : Subgroup (Equiv.Perm (Fin R.m))}
    (h : K ≤ K') : imgCard R f K ≤ imgCard R f K' := by
  have := finite_origT hp
  exact Set.ncard_le_ncard (fun M ⟨σ, hσ, hM⟩ => ⟨σ, h hσ, hM⟩) (Set.toFinite _)

theorem imgCard_le_origCard {f : CallSt} (hp : (pOf f).Prime)
    (K : Subgroup (Equiv.Perm (Fin R.m))) : imgCard R f K ≤ origCard R f := by
  have := finite_origT hp
  exact Set.ncard_le_ncard (fun M ⟨σ, _, hM⟩ => ⟨σ, σ.2, hM⟩) (Set.toFinite _)

/-- The group of a valid call acts on the original spaces by at least one tuple. -/
theorem origCard_pos {f : CallSt} (hf : CallOK R f) : 1 ≤ origCard R f := by
  have := finite_origT (f := f) hf.1.1
  refine Nat.one_le_iff_ne_zero.2 (Set.ncard_ne_zero_of_mem (a := 1) ⟨1, one_mem _, ?_⟩
    (Set.toFinite _))
  exact map_one _

theorem sum_origIdx_le (f : CallSt) (h : f.1.dims.length = 3 ∨ f.1.dims.length = 6) :
    f.1.d (origIdx f 0) + f.1.d (origIdx f 1) + f.1.d (origIdx f 2) ≤ f.1.dims.sum := by
  rcases h with h | h
  · have e : ∀ i, origIdx f i = i := fun i => by simp [origIdx, h]
    simp only [e]
    exact sum3_le_sum _
  · have e : ∀ i, origIdx f i = 3 + i := fun i => by simp [origIdx, h]
    simp only [e, QTMTInst.d]
    match hl : f.1.dims with
    | a :: b :: c :: rest =>
      have := sum3_le_sum rest
      simp only [List.sum_cons, List.getD_cons_succ] at this ⊢
      omega
    | [] => simp [hl] at h
    | [_] => simp [hl] at h
    | [_, _] => simp [hl] at h

/-- **The image is at most `p^{S²}`**, `S` the sum of the dimensions of the original spaces. -/
theorem origCard_le {f : CallSt} (hp : (pOf f).Prime) :
    origCard R f ≤ (pOf f ^ (f.1.d (origIdx f 0) + f.1.d (origIdx f 1) + f.1.d (origIdx f 2))) ^
      (f.1.d (origIdx f 0) + f.1.d (origIdx f 1) + f.1.d (origIdx f 2)) := by
  have : NeZero (pOf f) := ⟨hp.ne_zero⟩
  have := finite_origT (f := f) hp
  set S := f.1.d (origIdx f 0) + f.1.d (origIdx f 1) + f.1.d (origIdx f 2)
  have hcard : Nat.card (OrigT f) = ∏ i : Fin 3, (pOf f ^ f.1.d (origIdx f i)) ^
      f.1.d (origIdx f i) := by
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    change Nat.card (Fin _ → Fin _ → ZMod (pOf f)) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hS : ∀ i : Fin 3, f.1.d (origIdx f i) ≤ S := fun i => by fin_cases i <;> simp [S] <;> omega
  calc origCard R f ≤ Nat.card (OrigT f) := Set.ncard_le_card _
    _ = ∏ i : Fin 3, (pOf f ^ f.1.d (origIdx f i)) ^ f.1.d (origIdx f i) := hcard
    _ ≤ ∏ i : Fin 3, (pOf f ^ S) ^ f.1.d (origIdx f i) :=
        Finset.prod_le_prod fun i _ =>
          Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos (hS i)) _
    _ = (pOf f ^ S) ^ S := by
        rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_three]; rfl

/-! ### Calls carrying the original spaces -/

/-- Homomorphisms into matrix rings of equal sizes over equal prime fields that agree on a
generating set agree everywhere (up to the identification of the types). -/
theorem hom_heq {G : Type*} [Group G] {S : Set G} (hS : Subgroup.closure S = ⊤) {n n' p p' : ℕ}
    (hn : n = n') (hp : p = p') (ρ : G →* Matrix (Fin n) (Fin n) (ZMod p))
    (ρ' : G →* Matrix (Fin n') (Fin n') (ZMod p')) (h : ∀ s ∈ S, HEq (ρ s) (ρ' s)) (g : G) :
    HEq (ρ g) (ρ' g) := by
  subst hn hp
  have : ρ = ρ' := MonoidHom.eq_of_eqOn_dense hS fun s hs => eq_of_heq (h s hs)
  subst this
  rfl

theorem decMat_heq {n n' p p' : ℕ} (hn : n = n') (hp : p = p') (L : FMat) :
    HEq (decMat (decFp p) n n L) (decMat (decFp p') n' n' L) := by
  subst hn hp; rfl

theorem eq_iff_of_heq {n n' p p' : ℕ} (hn : n = n') (hp : p = p')
    {a b : Matrix (Fin n) (Fin n) (ZMod p)} {a' b' : Matrix (Fin n') (Fin n') (ZMod p')}
    (ha : HEq a a') (hb : HEq b b') : a = b ↔ a' = b' := by
  subst hn hp
  rw [eq_of_heq ha, eq_of_heq hb]

theorem getD_map_dec (L : List (List FMat)) (j i n p : ℕ) (hj : j < L.length) :
    (L.map fun r => decMat (decFp p) n n (r.getD i [])).getD j 1 =
      decMat (decFp p) n n ((L.getD j []).getD i []) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

/-- **A call carrying the original spaces of `f`** acts on them by the matrices of its group in
`f`: its image on the original spaces is at most the image of its group in `f`. -/
theorem origCard_le_of_carries {f q : CallSt} (hf : CallOK R f) (hq : CallOK R q)
    (hc : CarriesOrig R f q) : origCard R q ≤ imgCard R f (grp q R.m) := by
  classical
  have hpf : (pOf f).Prime := hf.1.1
  have := finite_origT (f := f) hpf
  have hρf : ∃ ρ, (instM f R.m).RepOK (decFp (pOf f)) ρ := (callOK_valid hf).rep
  have hρq : ∃ ρ, (instM q R.m).RepOK (decFp (pOf q)) ρ := (callOK_valid hq).rep
  have hle : grp q R.m ≤ grp f R.m := hc.le
  have hpe : pOf q = pOf f := by simp [pOf, hc.field]
  have hidx : ∀ i : Fin 3, origIdx q i = 3 + (i : ℕ) := fun i => by simp [origIdx, hc.len]
  have hdim : ∀ i : Fin 3, q.1.d (origIdx q i) = f.1.d (origIdx f i) := fun i => by
    rw [hidx i]; exact hc.dim i i.2
  -- the two actions of `grp q` on the original spaces agree
  have hagree : ∀ (σ : grp q R.m) (i : Fin 3),
      HEq (origRep R q σ i) (origRep R f (Subgroup.inclusion hle σ) i) := by
    intro σ i
    rw [origRep_apply hρq, origRep_apply hρf]
    refine hom_heq (G := grp q R.m) (S := ((↑) : grp q R.m → Equiv.Perm (Fin R.m)) ⁻¹'
        {σ | ∃ l ∈ q.1.gens, PermRep R.m l σ}) Subgroup.closure_closure_coe_preimage
      (hdim i) (hpe) ((Classical.choose hρq) (origIdx q i))
      (((Classical.choose hρf) (origIdx f i)).comp (Subgroup.inclusion hle))
      (fun s hs => ?_) σ
    obtain ⟨l, hl, hls⟩ := hs
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
    have hrl : j < q.1.reps.length := by
      have h' : q.1.reps.length = q.1.gens.length := (callOK_valid hq).reps_len
      omega
    have hlen : origIdx q i < (instM q R.m).dims.length := by
      show origIdx q i < q.1.dims.length
      rw [hidx i, hc.len]; omega
    have hRq : (Classical.choose hρq) (origIdx q i) s = decMat (decFp (pOf q))
        (q.1.d (origIdx q i)) (q.1.d (origIdx q i)) ((q.1.reps.getD j []).getD (origIdx q i) []) :=
      (Classical.choose_spec hρq (origIdx q i) hlen j hj s.1 hls).trans
        (getD_map_dec _ _ _ _ _ hrl)
    have hls' : PermRep R.m (q.1.gens.getD j []) s.1 := by
      rw [List.getD_eq_getElem _ _ hj]; exact hls
    have hRf : (Classical.choose hρf) (origIdx f i) (Subgroup.inclusion hle s) =
        decMat (decFp (pOf f)) (f.1.d (origIdx f i)) (f.1.d (origIdx f i))
          ((q.1.reps.getD j []).getD (3 + i) []) :=
      (hc.act (Classical.choose hρf) (Classical.choose_spec hρf) i i.2 j hj s.1 hls' (hle s.2)).symm
    refine (heq_of_eq hRq).trans ((decMat_heq (hdim i) hpe _).trans (heq_of_eq ?_))
    show _ = (Classical.choose hρf) (origIdx f i) (Subgroup.inclusion hle s)
    rw [hRf, hidx i]
  -- an injection of the images
  set A := {M : OrigT q | ∃ σ : grp q R.m, σ.1 ∈ grp q R.m ∧ origRep R q σ = M}
  set B := {M : OrigT f | ∃ σ : grp f R.m, σ.1 ∈ grp q R.m ∧ origRep R f σ = M}
  let φ : OrigT q → OrigT f := fun M =>
    if h : ∃ σ : grp q R.m, origRep R q σ = M then origRep R f (Subgroup.inclusion hle h.choose)
    else 1
  have hφ : ∀ σ : grp q R.m, ∃ τ : grp q R.m, origRep R q τ = origRep R q σ ∧
      φ (origRep R q σ) = origRep R f (Subgroup.inclusion hle τ) := fun σ => by
    have h : ∃ τ : grp q R.m, origRep R q τ = origRep R q σ := ⟨σ, rfl⟩
    exact ⟨h.choose, h.choose_spec, by simp only [φ, h, ↓reduceDIte]⟩
  have hkey : ∀ σ τ : grp q R.m, origRep R q σ = origRep R q τ ↔
      origRep R f (Subgroup.inclusion hle σ) = origRep R f (Subgroup.inclusion hle τ) := by
    intro σ τ
    rw [funext_iff, funext_iff]
    exact forall_congr' fun i => eq_iff_of_heq (hdim i) hpe (hagree σ i) (hagree τ i)
  refine Set.ncard_le_ncard_of_injOn φ (fun M ⟨σ, _, hM⟩ => ?_) (fun M₁ ⟨σ₁, _, h₁⟩ M₂
    ⟨σ₂, _, h₂⟩ he => ?_) (Set.toFinite _)
  · subst hM
    obtain ⟨τ, -, hτ⟩ := hφ σ
    exact ⟨Subgroup.inclusion hle τ, τ.2, hτ.symm⟩
  · subst h₁ h₂
    obtain ⟨τ₁, hτ₁, e₁⟩ := hφ σ₁
    obtain ⟨τ₂, hτ₂, e₂⟩ := hφ σ₂
    rw [e₁, e₂, ← hkey] at he
    rw [← hτ₁, ← hτ₂, he]

end GroupIso.ThreeTensor.W3Deep
