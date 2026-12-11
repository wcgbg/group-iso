import GroupIso.W4DMisc.FrAlg
import GroupIso.W4DMisc.FrShape
import GroupIso.W4DMisc.InterSpec

/-!
# `transport:frames`: the group `H × GL(E)`

`transport:frames` ("Let `H × GL(E)` act on the injections by `(h, a) f = h f a⁻¹`") and `prelim:matrix-to-permutation`
(matrix groups as permutation groups on their vectors). For a valid instance:

* `closure_glSet`: the listed transvections and diagonal matrices generate `GL(e, p)`
  (`gl_closure_eq_top`);
* `frH_eq`: the group of `frBase` is `Φ(GL(E) × H)`, `Φ = pairHomK` the faithful action on
  `F_p^e ⊔ Ω`;
* `piF`: the inverse of `Φ` on it, with the projections to `GL(E)` and to `H`.
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.ThreeTensor.TTI GroupIso.GroupIsoSec.ModAlg Matrix

/-! ### Generators of `GL(e, p)` over `ZMod p` -/

section GLGens

variable {p : ℕ}

theorem decMatFp_transvM {k i j : ℕ} (hi : i < k) (hj : j < k) (hij : i ≠ j) (c : FElt) :
    decMat (decFp p) k k (transvM 1 k i j c) =
      transvection (⟨i, hi⟩ : Fin k) ⟨j, hj⟩ (decFp p c) := by
  ext r s
  simp only [decMat, transvM, FqLA.getD_map_range _ _ _ r.2, FqLA.getD_map_range _ _ _ s.2,
    transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Fin.ext_iff]
  rcases r with ⟨r, hr⟩
  rcases s with ⟨s, hs⟩
  simp only
  by_cases h1 : r = s
  · subst h1
    have h3 : ¬ (i = r ∧ j = r) := fun h => hij (h.1.trans h.2.symm)
    simp [h3, oneE, decFp]
  · by_cases h2 : r = i ∧ s = j
    · obtain ⟨rfl, rfl⟩ := h2
      simp [h1]
    · have h3 : ¬ (i = r ∧ j = s) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
      simp [h1, h2, h3, zeroE, decFp]

theorem decMatFp_diagM {k i : ℕ} (hi : i < k) (c : FElt) :
    decMat (decFp p) k k (diagM 1 k i c) = diagonal (Pi.mulSingle (⟨i, hi⟩ : Fin k) (decFp p c)) := by
  ext r s
  simp only [decMat, diagM, FqLA.getD_map_range _ _ _ r.2, FqLA.getD_map_range _ _ _ s.2,
    diagonal_apply, Pi.mulSingle_apply, Fin.ext_iff]
  rcases r with ⟨r, hr⟩
  rcases s with ⟨s, hs⟩
  simp only
  by_cases h1 : r = s
  · subst h1
    by_cases h2 : r = i
    · simp [h2]
    · simp [h2, oneE, decFp]
  · simp [h1, zeroE, decFp]

theorem decMatFp_idM (k : ℕ) : decMat (decFp p) k k (idM 1 k) = 1 := by
  ext r s
  simp only [decMat, idM, FqLA.getD_map_range _ _ _ r.2, FqLA.getD_map_range _ _ _ s.2,
    Matrix.one_apply, Fin.ext_iff]
  by_cases hrs : (r : ℕ) = s
  · simp [hrs, oneE, decFp]
  · simp [hrs, zeroE, decFp]

theorem feltsOf_one {budget : ℕ} {c : FElt} (hc : c ∈ feltsOf p 1 budget) : ∃ x < p, c = [x] := by
  obtain ⟨hlen, hlt⟩ := wf_of_mem_feltsOf hc
  match c, hlen with
  | [x], _ => exact ⟨x, hlt x (by simp), rfl⟩

variable [Fact p.Prime]

theorem exists_feltsOf_one {budget : ℕ} (hb : p ≤ budget) (x : ZMod p) :
    ∃ c ∈ feltsOf p 1 budget, decFp p c = x := by
  obtain ⟨w, hw, hwx⟩ := allVecs_complete (a := 1) (by simpa using hb) (fun _ => x)
  refine ⟨w.map fun e => e.headD 0, List.mem_map.2 ⟨w, hw, rfl⟩, ?_⟩
  have h0 := congrFun hwx 0
  have hlen : w.length = 1 := by
    simpa using ((allVecs_state p budget (List.range 1)).2 w hw).1
  match w, hlen with
  | [e], _ => simpa [decVec, decFp] using h0

theorem isNZ_one {budget : ℕ} {c : FElt} (hc : c ∈ feltsOf p 1 budget) :
    isNZ c = true ↔ decFp p c ≠ 0 := by
  obtain ⟨x, hx, rfl⟩ := feltsOf_one hc
  simp only [isNZ, List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq, decFp,
    List.headD_cons, ne_eq]
  rw [ZMod.natCast_eq_zero_iff]
  constructor
  · intro h hd; exact absurd (Nat.eq_zero_of_dvd_of_lt hd hx) (by omega)
  · intro h; rcases Nat.eq_zero_or_pos x with rfl | h' <;> simp_all

/-- The listed generators of `GL(e, p)` are invertible. -/
theorem isUnit_of_mem_glGens {budget k : ℕ} {A : FMat} (hA : A ∈ glGens p 1 budget k) :
    IsUnit (decMat (decFp p) k k A).det := by
  rcases mem_glGens hA with ⟨i, hi, j, hj, hij, c, -, rfl⟩ | ⟨i, hi, c, hc, hnz, rfl⟩
  · rw [decMatFp_transvM hi hj hij, det_transvection_of_ne _ _ (fun h => hij (congrArg Fin.val h))]
    exact isUnit_one
  · rw [decMatFp_diagM hi, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro r _
    by_cases h : r = ⟨i, hi⟩
    · subst h; simpa using (isNZ_one hc).1 hnz
    · simp [Pi.mulSingle_eq_of_ne h]

/-- The listed generators as elements of `GL(k, p)`. -/
def glSet (p budget k : ℕ) : Set (GL (Fin k) (ZMod p)) :=
  {g | ∃ A ∈ glGens p 1 budget k, (g : Matrix (Fin k) (Fin k) (ZMod p)) = decMat (decFp p) k k A}

/-- **The listed generators generate `GL(k, p)`** (when `p ≤ budget` or `k = 0`). -/
theorem closure_glSet {budget k : ℕ} (hb : 0 < k → p ≤ budget) :
    Subgroup.closure (glSet p budget k) = ⊤ := by
  refine gl_closure_eq_top (K := ZMod p) _ (fun i j hij c g hg => ?_) (fun i c hc g hg => ?_)
  · obtain ⟨c', hc', rfl⟩ := exists_feltsOf_one (hb i.pos) c
    refine ⟨_, transvM_mem_glGens i.2 j.2 (fun h => hij (Fin.ext h)) hc', ?_⟩
    rw [hg, decMatFp_transvM i.2 j.2 (fun h => hij (Fin.ext h))]
  · obtain ⟨c', hc', rfl⟩ := exists_feltsOf_one (hb i.pos) c
    refine ⟨_, diagM_mem_glGens i.2 hc' ((isNZ_one hc').2 hc), ?_⟩
    rw [hg, decMatFp_diagM i.2]

end GLGens

/-! ### Homomorphisms on generated groups -/

theorem homOnGens_unique' {m : ℕ} {M : Type*} [Monoid M] {gens : List (List ℕ)} {vals : List M} {φ ψ : genGroup m gens →* M}
    (hφ : HomOnGens gens vals φ) (hψ : HomOnGens gens vals ψ) : φ = ψ := by
  ext1 ⟨σ, hσ⟩
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    exact (hφ j hj x hxl).trans (hψ j hj x hxl).symm
  | one => exact (map_one φ).trans (map_one ψ).symm
  | mul x y hx hy ihx ihy =>
    have e := map_mul φ ⟨x, hx⟩ ⟨y, hy⟩
    have e' := map_mul ψ ⟨x, hx⟩ ⟨y, hy⟩
    exact e.trans (ihx ▸ ihy ▸ e'.symm)
  | inv x hx ih =>
    have h1 : φ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ * φ ⟨x, hx⟩ = 1 := by
      rw [← map_mul, ← map_one φ]; congr 1; ext1; simp
    have h2 : ψ ⟨x, hx⟩ * ψ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ = 1 := by
      rw [← map_mul, ← map_one ψ]; congr 1; ext1; simp
    calc φ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩
        = φ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ *
            (ψ ⟨x, hx⟩ * ψ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩) := by rw [h2, mul_one]
      _ = (φ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ * φ ⟨x, hx⟩) *
            ψ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ := by rw [ih, mul_assoc]
      _ = ψ ⟨x⁻¹, (genGroup m gens).inv_mem hx⟩ := by rw [h1, one_mul]

/-! ### The group `H × GL(E)` -/

theorem closure_union_prod₂ {G G' : Type*} [Group G] [Group G'] (s : Set G) (t : Set G') :
    Subgroup.closure (s ×ˢ {1} ∪ {1} ×ˢ t) = (Subgroup.closure s).prod (Subgroup.closure t) := by
  refine le_antisymm ?_ ?_
  · rw [Subgroup.closure_le]
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨Subgroup.subset_closure h1, by simp at h2; simp [h2]⟩
    · exact ⟨by simp at h1; simp [h1], Subgroup.subset_closure h2⟩
  · rw [Subgroup.prod_le_iff]
    constructor
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      intro x hx
      exact Subgroup.subset_closure (Or.inl ⟨hx, rfl⟩)
    · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
      intro x hx
      exact Subgroup.subset_closure (Or.inr ⟨rfl, hx⟩)

theorem permRep_range (m : ℕ) : PermRep m (List.range m) 1 :=
  ⟨by simp, fun i => by simp⟩

section Group

variable (r c : ℕ) (I : FramesInst) [Fact I.p.Prime] (hb : I.p ^ I.e ≤ frNB c I)

/-- The listed generators of `H`. -/
def hSet : Set (Equiv.Perm (Fin I.m)) := {τ | ∃ l ∈ I.gens, PermRep I.m l τ}

include hb in
theorem p_le_NB (h : 0 < I.e) : I.p ≤ frNB c I :=
  le_trans (by simpa using Nat.pow_le_pow_right (Fact.out : I.p.Prime).pos h) hb

include hb in
theorem frGenSet (hperms : PermsOK I.m I.gens) :
    {σ | ∃ l ∈ frGens c I, PermRep (frNE c I + I.m) l σ} =
      pairHomK hb I.m '' (glSet I.p (frNB c I) I.e ×ˢ {1} ∪ {1} ×ˢ hSet I) := by
  ext σ
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    frGens, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨l, (⟨g, hg, rfl⟩ | ⟨A, hA, rfl⟩), hl⟩
    · obtain ⟨τ, hτ⟩ := hperms g hg
      refine ⟨(1, τ), Or.inr ⟨rfl, g, hg, hτ⟩, PermRep.unique ?_ hl⟩
      exact pairPermK_rep hb (x := (1, τ)) (by rw [decMatFp_idM]; rfl) hτ
    · refine ⟨(nonsingInvUnit _ (isUnit_of_mem_glGens hA), 1), Or.inl ⟨⟨A, hA, rfl⟩, rfl⟩,
        PermRep.unique ?_ hl⟩
      exact pairPermK_rep hb (x := (nonsingInvUnit _ (isUnit_of_mem_glGens hA), 1)) rfl
        (permRep_range _)
  · rintro ⟨x, (⟨⟨A, hA, hxA⟩, hx2⟩ | ⟨hx1, g, hg, hτ⟩), rfl⟩
    · refine ⟨_, Or.inr ⟨A, hA, rfl⟩, ?_⟩
      exact pairPermK_rep hb hxA.symm (by rw [hx2]; exact permRep_range _)
    · refine ⟨_, Or.inl ⟨g, hg, rfl⟩, ?_⟩
      exact pairPermK_rep hb (by rw [hx1, decMatFp_idM]; rfl) hτ

include hb in
/-- **The group of `frBase` is `Φ(GL(E) × H)`.** -/
theorem frH_eq (hperms : PermsOK I.m I.gens) :
    (frBase r c I).H = ((⊤ : Subgroup (GL (Fin I.e) (ZMod I.p))).prod I.H).map (pairHomK hb I.m) := by
  show Subgroup.closure {σ | ∃ l ∈ frGens c I, PermRep (frNE c I + I.m) l σ} = _
  rw [frGenSet c I hb hperms, ← MonoidHom.map_closure, closure_union_prod₂,
    closure_glSet (fun h => p_le_NB c I hb h)]
  rfl

include hb in
theorem mem_frH (hperms : PermsOK I.m I.gens) (x : GL (Fin I.e) (ZMod I.p) × Equiv.Perm (Fin I.m)) :
    pairHomK hb I.m x ∈ (frBase r c I).H ↔ x.2 ∈ I.H := by
  rw [frH_eq r c I hb hperms]
  constructor
  · rintro ⟨y, hy, hxy⟩
    rw [← pairHomK_injective hb I.m hxy]; exact hy.2
  · intro h; exact ⟨x, ⟨Subgroup.mem_top _, h⟩, rfl⟩

variable (hperms : PermsOK I.m I.gens)

include hperms in
theorem frH_le_range : (frBase r c I).H ≤ (pairHomK hb I.m).range := by
  rw [frH_eq r c I hb hperms]; exact Subgroup.map_le_range _ _

/-- The inverse of `Φ` on the group of `frBase`. -/
noncomputable def piF : (frBase r c I).H →* GL (Fin I.e) (ZMod I.p) × Equiv.Perm (Fin I.m) :=
  (MonoidHom.ofInjective (pairHomK_injective hb I.m)).symm.toMonoidHom.comp
    (Subgroup.inclusion (frH_le_range r c I hb hperms))

theorem pairHomK_piF (h : (frBase r c I).H) : pairHomK hb I.m (piF r c I hb hperms h) = h.1 := by
  have := (MonoidHom.ofInjective (pairHomK_injective hb I.m)).apply_symm_apply
    (Subgroup.inclusion (frH_le_range r c I hb hperms) h)
  exact congrArg Subtype.val this

theorem piF_eq {x : GL (Fin I.e) (ZMod I.p) × Equiv.Perm (Fin I.m)} {h : (frBase r c I).H}
    (hx : h.1 = pairHomK hb I.m x) : piF r c I hb hperms h = x :=
  pairHomK_injective hb I.m ((pairHomK_piF r c I hb hperms h).trans hx)

theorem piF_snd_mem (h : (frBase r c I).H) : (piF r c I hb hperms h).2 ∈ I.H := by
  refine (mem_frH r c I hb hperms _).1 ?_
  rw [pairHomK_piF]
  exact h.2

/-- The projection to `H`. -/
noncomputable def hsnd : (frBase r c I).H →* I.H :=
  ((MonoidHom.snd _ _).comp (piF r c I hb hperms)).codRestrict I.H (piF_snd_mem r c I hb hperms)

/-- The projection to `GL(E)`. -/
noncomputable def hfst : (frBase r c I).H →* GL (Fin I.e) (ZMod I.p) :=
  (MonoidHom.fst _ _).comp (piF r c I hb hperms)

theorem hsnd_val (h : (frBase r c I).H) : (hsnd r c I hb hperms h).1 = (piF r c I hb hperms h).2 :=
  rfl

theorem hfst_val (h : (frBase r c I).H) : hfst r c I hb hperms h = (piF r c I hb hperms h).1 :=
  rfl

/-- `H → H × GL(E)`, `h ↦ (1, h)`. -/
noncomputable def iotaH : I.H →* (frBase r c I).H :=
  ((pairHomK hb I.m).comp ((MonoidHom.inr _ _).comp I.H.subtype)).codRestrict _
    fun h => (mem_frH r c I hb hperms _).2 h.2

/-- `GL(E) → H × GL(E)`, `a ↦ (a, 1)`. -/
noncomputable def kappaE : GL (Fin I.e) (ZMod I.p) →* (frBase r c I).H :=
  ((pairHomK hb I.m).comp (MonoidHom.inl _ _)).codRestrict _
    fun _ => (mem_frH r c I hb hperms _).2 I.H.one_mem

theorem piF_iotaH (h : I.H) : piF r c I hb hperms (iotaH r c I hb hperms h) = (1, h.1) :=
  piF_eq r c I hb hperms rfl

theorem piF_kappaE (a : GL (Fin I.e) (ZMod I.p)) :
    piF r c I hb hperms (kappaE r c I hb hperms a) = (a, 1) :=
  piF_eq r c I hb hperms rfl

theorem hsnd_iotaH (h : I.H) : hsnd r c I hb hperms (iotaH r c I hb hperms h) = h :=
  Subtype.ext (by rw [hsnd_val, piF_iotaH])

theorem hfst_iotaH (h : I.H) : hfst r c I hb hperms (iotaH r c I hb hperms h) = 1 := by
  rw [hfst_val, piF_iotaH]

theorem hsnd_kappaE (a : GL (Fin I.e) (ZMod I.p)) :
    hsnd r c I hb hperms (kappaE r c I hb hperms a) = 1 :=
  Subtype.ext (by rw [hsnd_val, piF_kappaE]; rfl)

theorem hfst_kappaE (a : GL (Fin I.e) (ZMod I.p)) :
    hfst r c I hb hperms (kappaE r c I hb hperms a) = a := by
  rw [hfst_val, piF_kappaE]

end Group

end GroupIso.W4DMisc
