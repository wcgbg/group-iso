import GroupIso.Deg2.Alg.Steps

/-!
# Transporters of quotient tensor module instances

Facts about the semantics of `QTMTInst` used by the recursion of `rewrite:common-algorithm`
(`transport:state`, `prelim:group-encoding`):

* `affine_coset`: the transporter of an affine action modulo `P` is closed under
  `(a, b, c) ↦ a b⁻¹ c`, so it is empty or a left coset of the source stabilizer;
* `trans_unique`: the transporter does not depend on the choice of the representations and of
  the translation lift consistent with the listed data (they agree on generators);
* `tr_coset`, `tr_subset`, `tr_eq_grp`: the transporter `tr` of a call is a coset in its group,
  and it is the whole group when `Q = N/P = 0` (base case B1, `rewrite:common-algorithm`).
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

section Affine

variable {G V K : Type*} [Group G] [CommRing K] [AddCommGroup V] [Module K V]

/-- **Transporters are cosets.** For an affine action `α_g(v) = L_g v + c_g` modulo an invariant
`P` (`c` a cocycle modulo `P`), if `a, b, c` send `x` to `y` modulo `P`, so does `a b⁻¹ c`. -/
theorem affine_coset (P : Submodule K V) (L : G →* Module.End K V) (hP : ∀ g, ∀ v ∈ P, L g v ∈ P)
    (ch : G → V) (hc : ∀ g h, ch (g * h) - (ch g + L g (ch h)) ∈ P) (x y : V) {a b c : G}
    (ha : L a x + ch a - y ∈ P) (hb : L b x + ch b - y ∈ P) (hcc : L c x + ch c - y ∈ P) :
    L (a * b⁻¹ * c) x + ch (a * b⁻¹ * c) - y ∈ P := by
  have e1 := hc a (b⁻¹ * c)
  have e2 := hc b⁻¹ c
  have e3 := hc b⁻¹ b
  have e4 := hc 1 1
  simp only [one_mul, inv_mul_cancel, map_one, one_apply_eq_self] at e3 e4
  have h1 : ch 1 ∈ P := by
    have : ch 1 = -(ch 1 - (ch 1 + ch 1)) := by abel
    rw [this]; exact P.neg_mem e4
  have hmul : ∀ g h (v : V), L (g * h) v = L g (L h v) := fun g h v => by
    rw [map_mul, mul_apply_eq_comp]
  have hinv : ∀ v : V, L b⁻¹ (L b v) = v := fun v => by
    rw [← hmul, inv_mul_cancel, map_one, one_apply_eq_self]
  have key : L (a * b⁻¹ * c) x + ch (a * b⁻¹ * c) - y =
      (ch (a * (b⁻¹ * c)) - (ch a + L a (ch (b⁻¹ * c)))) +
        L a (ch (b⁻¹ * c) - (ch b⁻¹ + L b⁻¹ (ch c))) + L a (ch 1) -
        L a (ch 1 - (ch b⁻¹ + L b⁻¹ (ch b))) +
        L a (L b⁻¹ ((L c x + ch c - y) - (L b x + ch b - y))) + (L a x + ch a - y) := by
    rw [mul_assoc, hmul, hmul]
    simp only [map_add, map_sub, hinv]
    abel
  rw [key]
  refine P.add_mem (P.add_mem (P.sub_mem (P.add_mem (P.add_mem e1 (hP a _ e2)) (hP a _ h1))
    (hP a _ e3)) (hP a _ (hP b⁻¹ _ (P.sub_mem hcc hb)))) ha

end Affine

section Inst

variable (I : QTMTInst) {p : ℕ} [Fact p.Prime]

theorem L_one (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p))
    (hp : I.field.p = p) : I.L ρ 1 = 1 := by
  subst hp
  unfold QTMTInst.L
  simp only [map_one]
  exact shapeMat_one I.shape

theorem L_mul (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p))
    (hp : I.field.p = p) (g h : I.H) : I.L ρ (g * h) = I.L ρ g * I.L ρ h := by
  subst hp
  unfold QTMTInst.L
  simp only [map_mul]
  exact shapeMat_mul _ _ I.shape

/-- The linear action of the instance, as endomorphisms. -/
noncomputable def Lend (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p))
    (hp : I.field.p = p) : I.H →* Module.End (ZMod p) (Fin I.D → ZMod p) where
  toFun h := Matrix.toLin' (I.L ρ h)
  map_one' := LinearMap.ext fun v => by
    rw [L_one I ρ hp, Matrix.toLin'_apply, Matrix.one_mulVec]; rfl
  map_mul' g h := LinearMap.ext fun v => by
    rw [L_mul I ρ hp, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]; rfl

theorem Lend_apply (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p))
    (hp : I.field.p = p) (h : I.H) (v : Fin I.D → ZMod p) :
    Lend I ρ hp h v = (I.L ρ h).mulVec v := by
  simp [Lend, Matrix.toLin'_apply]

variable {I}

/-- The transporter of a valid instance is closed under `(a, b, c) ↦ a b⁻¹ c`. -/
theorem trans_coset {k : ℕ} (hv : I.ValidOver (decFp p) k) (hp : I.field.p = p)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (hρ : I.RepOK (decFp p) ρ)
    {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch) {a b c : Equiv.Perm (Fin I.m)}
    (ha : a ∈ I.Trans (decFp p) ρ ch) (hb : b ∈ I.Trans (decFp p) ρ ch)
    (hc : c ∈ I.Trans (decFp p) ρ ch) : a * b⁻¹ * c ∈ I.Trans (decFp p) ρ ch := by
  obtain ⟨a', rfl, ha⟩ := ha
  obtain ⟨b', rfl, hb⟩ := hb
  obtain ⟨c', rfl, hc⟩ := hc
  refine ⟨a' * b'⁻¹ * c', rfl, ?_⟩
  have hP : ∀ g, ∀ v ∈ I.Psp (decFp p), Lend I ρ hp g v ∈ I.Psp (decFp p) := fun g v hv' => by
    rw [Lend_apply]
    exact (hv.invariant ρ hρ g).2 ⟨v, hv', rfl⟩
  have := affine_coset (I.Psp (decFp p)) (Lend I ρ hp) hP ch
    (fun g h => by rw [Lend_apply]; exact hch.2.1 g h) (decVec (decFp p) I.D I.x)
    (decVec (decFp p) I.D I.y) (a := a') (b := b') (c := c')
    (by rw [Lend_apply]; exact ha) (by rw [Lend_apply]; exact hb) (by rw [Lend_apply]; exact hc)
  rwa [Lend_apply] at this

omit [Fact p.Prime] in
/-- When `N ≤ P` (`Q = 0`), every element of `H` is in the transporter. -/
theorem trans_of_le {k : ℕ} (hv : I.ValidOver (decFp p) k)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (hρ : I.RepOK (decFp p) ρ)
    {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch)
    (hle : I.Nsp (decFp p) ≤ I.Psp (decFp p)) {σ : Equiv.Perm (Fin I.m)} (hσ : σ ∈ I.H) :
    σ ∈ I.Trans (decFp p) ρ ch := by
  refine ⟨⟨σ, hσ⟩, rfl, hle ?_⟩
  have hx : (I.L ρ ⟨σ, hσ⟩).mulVec (decVec (decFp p) I.D I.x) ∈ I.Nsp (decFp p) :=
    (hv.invariant ρ hρ _).1 ⟨_, hv.x_mem, rfl⟩
  exact (I.Nsp (decFp p)).sub_mem ((I.Nsp (decFp p)).add_mem hx (hch.1 _)) hv.y_mem

omit [Fact p.Prime] in
/-- The representations of a valid instance are determined by their values on the generators. -/
theorem rep_unique {ρ ρ' : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) (hρ' : I.RepOK (decFp p) ρ') : ρ = ρ' := by
  funext i
  by_cases hi : i < I.dims.length
  · ext1 ⟨σ, hσ⟩
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨l, hl, hxl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
      exact (hρ i hi j hj x hxl).trans (hρ' i hi j hj x hxl).symm
    | one => exact (map_one (ρ i)).trans (map_one (ρ' i)).symm
    | mul x y hx hy ihx ihy =>
      have e := map_mul (ρ i) ⟨x, hx⟩ ⟨y, hy⟩
      have e' := map_mul (ρ' i) ⟨x, hx⟩ ⟨y, hy⟩
      exact e.trans (ihx ▸ ihy ▸ e'.symm)
    | inv x hx ih =>
      have h1 : ρ i ⟨x⁻¹, I.H.inv_mem hx⟩ * ρ i ⟨x, hx⟩ = 1 := by
        rw [← map_mul, ← map_one (ρ i)]; congr 1; ext1; simp
      have h2 : ρ' i ⟨x, hx⟩ * ρ' i ⟨x⁻¹, I.H.inv_mem hx⟩ = 1 := by
        rw [← map_mul, ← map_one (ρ' i)]; congr 1; ext1; simp
      calc ρ i ⟨x⁻¹, I.H.inv_mem hx⟩
          = ρ i ⟨x⁻¹, I.H.inv_mem hx⟩ * (ρ' i ⟨x, hx⟩ * ρ' i ⟨x⁻¹, I.H.inv_mem hx⟩) := by
            rw [h2, mul_one]
        _ = (ρ i ⟨x⁻¹, I.H.inv_mem hx⟩ * ρ i ⟨x, hx⟩) * ρ' i ⟨x⁻¹, I.H.inv_mem hx⟩ := by
            rw [ih, mul_assoc]
        _ = ρ' i ⟨x⁻¹, I.H.inv_mem hx⟩ := by rw [h1, one_mul]
  · have : I.d i = 0 := by simp [QTMTInst.d, List.getD_eq_getElem?_getD, hi]
    ext h a b
    exact absurd a.2 (by omega)

/-- The translation lifts of a valid instance agree modulo `P`. -/
theorem cocycle_unique {k : ℕ} (hv : I.ValidOver (decFp p) k) (hp : I.field.p = p)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)} (hρ : I.RepOK (decFp p) ρ)
    {ch ch' : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch)
    (hch' : I.CocycleOK (decFp p) ρ ch') (h : I.H) : ch h - ch' h ∈ I.Psp (decFp p) := by
  set P := I.Psp (decFp p)
  have hP : ∀ g, ∀ v ∈ P, (I.L ρ g).mulVec v ∈ P := fun g v hv' =>
    (hv.invariant ρ hρ g).2 ⟨v, hv', rfl⟩
  have hδ : ∀ g h, (ch (g * h) - ch' (g * h)) -
      ((ch g - ch' g) + (I.L ρ g).mulVec (ch h - ch' h)) ∈ P := fun g h => by
    have := P.sub_mem (hch.2.1 g h) (hch'.2.1 g h)
    convert this using 1
    rw [Matrix.mulVec_sub]; abel
  have h1 : ch 1 - ch' 1 ∈ P := by
    have := hδ 1 1
    rw [L_one I ρ hp, Matrix.one_mulVec, mul_one] at this
    have e : ch 1 - ch' 1 = -((ch 1 - ch' 1) - ((ch 1 - ch' 1) + (ch 1 - ch' 1))) := by abel
    rw [e]; exact P.neg_mem this
  obtain ⟨σ, hσ⟩ := h
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl
    have := P.sub_mem (hch.2.2 j hj x hxl) (hch'.2.2 j hj x hxl)
    simpa using this
  | one => exact h1
  | mul x y hx hy ihx ihy =>
    have := hδ ⟨x, hx⟩ ⟨y, hy⟩
    have e : ch (⟨x, hx⟩ * ⟨y, hy⟩) - ch' (⟨x, hx⟩ * ⟨y, hy⟩) =
        ((ch (⟨x, hx⟩ * ⟨y, hy⟩) - ch' (⟨x, hx⟩ * ⟨y, hy⟩)) -
          ((ch ⟨x, hx⟩ - ch' ⟨x, hx⟩) + (I.L ρ ⟨x, hx⟩).mulVec (ch ⟨y, hy⟩ - ch' ⟨y, hy⟩))) +
        ((ch ⟨x, hx⟩ - ch' ⟨x, hx⟩) + (I.L ρ ⟨x, hx⟩).mulVec (ch ⟨y, hy⟩ - ch' ⟨y, hy⟩)) := by
      abel
    rw [show (⟨x * y, I.H.mul_mem hx hy⟩ : I.H) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, e]
    exact P.add_mem this (P.add_mem ihx (hP _ _ ihy))
  | inv x hx ih =>
    have := hδ ⟨x, hx⟩ ⟨x⁻¹, I.H.inv_mem hx⟩
    rw [show (⟨x, hx⟩ * ⟨x⁻¹, I.H.inv_mem hx⟩ : I.H) = 1 from Subtype.ext (mul_inv_cancel x)]
      at this
    have h2 : (I.L ρ ⟨x, hx⟩).mulVec (ch ⟨x⁻¹, I.H.inv_mem hx⟩ - ch' ⟨x⁻¹, I.H.inv_mem hx⟩) ∈ P := by
      have e : (I.L ρ ⟨x, hx⟩).mulVec (ch ⟨x⁻¹, I.H.inv_mem hx⟩ - ch' ⟨x⁻¹, I.H.inv_mem hx⟩) =
          (ch 1 - ch' 1) - (ch ⟨x, hx⟩ - ch' ⟨x, hx⟩) -
            ((ch 1 - ch' 1) - ((ch ⟨x, hx⟩ - ch' ⟨x, hx⟩) +
              (I.L ρ ⟨x, hx⟩).mulVec (ch ⟨x⁻¹, I.H.inv_mem hx⟩ - ch' ⟨x⁻¹, I.H.inv_mem hx⟩))) := by
        abel
      rw [e]; exact P.sub_mem (P.sub_mem h1 ih) this
    have := hP ⟨x⁻¹, I.H.inv_mem hx⟩ _ h2
    rwa [Matrix.mulVec_mulVec, ← L_mul I ρ hp,
      show (⟨x⁻¹, I.H.inv_mem hx⟩ * ⟨x, hx⟩ : I.H) = 1 from Subtype.ext (inv_mul_cancel x),
      L_one I ρ hp, Matrix.one_mulVec] at this

/-- **The transporter of a valid instance is well defined**: it is the same for all
representations and translation lifts consistent with the listed data. -/
theorem trans_unique {k : ℕ} (hv : I.ValidOver (decFp p) k) (hp : I.field.p = p)
    {ρ ρ' : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    (hρ : I.RepOK (decFp p) ρ) (hρ' : I.RepOK (decFp p) ρ')
    {ch ch' : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch)
    (hch' : I.CocycleOK (decFp p) ρ' ch') :
    I.Trans (decFp p) ρ ch = I.Trans (decFp p) ρ' ch' := by
  obtain rfl := rep_unique hρ hρ'
  ext σ
  simp only [QTMTInst.Trans, Set.mem_ofPred_eq]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  have hd := cocycle_unique hv hp hρ hch hch' h
  constructor
  · intro hm
    have e : (I.L ρ h).mulVec (decVec (decFp p) I.D I.x) + ch' h - decVec (decFp p) I.D I.y =
        ((I.L ρ h).mulVec (decVec (decFp p) I.D I.x) + ch h - decVec (decFp p) I.D I.y) -
          (ch h - ch' h) := by abel
    rw [e]; exact (I.Psp (decFp p)).sub_mem hm hd
  · intro hm
    have e : (I.L ρ h).mulVec (decVec (decFp p) I.D I.x) + ch h - decVec (decFp p) I.D I.y =
        ((I.L ρ h).mulVec (decVec (decFp p) I.D I.x) + ch' h - decVec (decFp p) I.D I.y) +
          (ch h - ch' h) := by abel
    rw [e]; exact (I.Psp (decFp p)).add_mem hm hd

end Inst

end GroupIso.Deg2.Alg

namespace GroupIso.Deg2.Alg

section Frame

variable {R : RootPar} {f : CallSt}

theorem pOf_eq (hf : Pre f R) : pOf f = R.p := by
  unfold pOf; rw [hf.field]; rfl

/-- The invariants give a valid instance for the call read with the root's degree. -/
theorem pre_validM (hf : Pre f R) : (instM f R.m).ValidOver (decFp (pOf f)) R.r := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  have hm := hf.m_eq
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  dsimp only at hm
  subst hm
  exact hf.valid

theorem fact_prime (hf : Pre f R) : Fact (pOf f).Prime := ⟨(pOf_eq hf) ▸ hf.prime⟩

theorem exists_pair (hf : Pre f R) : ∃ ρ ch, (instM f R.m).RepOK (decFp (pOf f)) ρ ∧
    (instM f R.m).CocycleOK (decFp (pOf f)) ρ ch := by
  obtain ⟨ρ, hρ⟩ := (pre_validM hf).rep
  obtain ⟨ch, hch⟩ := (pre_validM hf).cocycle ρ hρ
  exact ⟨ρ, ch, hρ, hch⟩

/-- The transporter of a call lies in its group. -/
theorem tr_subset (hf : Pre f R) : tr f R.m ⊆ grp f R.m := fun σ hσ => by
  obtain ⟨ρ, ch, hρ, hch⟩ := exists_pair hf
  obtain ⟨h, rfl, -⟩ := hσ ρ ch hρ hch
  exact h.2

/-- The transporter of a call is closed under `(a, b, c) ↦ a b⁻¹ c`. -/
theorem tr_coset (hf : Pre f R) {a b c : Equiv.Perm (Fin R.m)} (ha : a ∈ tr f R.m)
    (hb : b ∈ tr f R.m) (hc : c ∈ tr f R.m) : a * b⁻¹ * c ∈ tr f R.m := fun ρ ch hρ hch => by
  have := fact_prime hf
  exact trans_coset (pre_validM hf) rfl hρ hch (ha ρ ch hρ hch) (hb ρ ch hρ hch) (hc ρ ch hρ hch)

/-- Base case B1: when `N ≤ P`, the transporter is the whole group. -/
theorem tr_eq_grp (hf : Pre f R) (hle : f.1.Nsp (decFp (pOf f)) ≤ f.1.Psp (decFp (pOf f))) :
    tr f R.m = grp f R.m :=
  Set.Subset.antisymm (tr_subset hf) fun _ hσ _ _ hρ hch =>
    trans_of_le (pre_validM hf) hρ hch hle hσ

/-- The transporter of a call is the transporter for any consistent choice of representations
and translation lift. -/
theorem tr_eq_trans (hf : Pre f R) {ρ ch} (hρ : (instM f R.m).RepOK (decFp (pOf f)) ρ)
    (hch : (instM f R.m).CocycleOK (decFp (pOf f)) ρ ch) :
    tr f R.m = (instM f R.m).Trans (decFp (pOf f)) ρ ch := by
  have := fact_prime hf
  ext σ
  refine ⟨fun hσ => hσ ρ ch hρ hch, fun hσ ρ' ch' hρ' hch' => ?_⟩
  rwa [trans_unique (pre_validM hf) rfl hρ' hρ hch' hch]

/-- Answers depend only on the group and the transporter. -/
theorem post_congr {f' : CallSt} (hg : grp f' R.m = grp f R.m) (ht : tr f' R.m = tr f R.m)
    (out : TransOut) : Post f' R out ↔ Post f R out := by
  unfold Post; rw [hg, ht]

theorem permsOK_of_forall₂ {m : ℕ} {gs : List (List ℕ)} {gs' : List (Equiv.Perm (Fin m))}
    (h : List.Forall₂ (PermRep m) gs gs') : PermsOK m gs := by
  induction h with
  | nil => simp [PermsOK]
  | cons hab _ ih =>
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨_, hab⟩
    · exact ih l hl

/-- Correct answers list permutations. -/
theorem smallAns_of_post {out : TransOut} (h : Post f R out) : SmallAns R out := by
  intro w gs hout
  subst hout
  obtain ⟨⟨w', hw, -, -, gs', hgs, -, -⟩, hlen⟩ := h
  refine ⟨fun l hl => ?_, hlen w gs rfl⟩
  rcases List.mem_cons.1 hl with rfl | hl
  · exact ⟨w', hw⟩
  · exact permsOK_of_forall₂ hgs l hl

end Frame

end GroupIso.Deg2.Alg
