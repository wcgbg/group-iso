import GroupIso.Deg2.Alg.BridgeLoc
import GroupIso.Deg2.Alg2.Fibre

/-!
# The answer of the local step on call states

`transport:tree-general` (the local step of `transport:tree-general` completes the comparison or
returns one strictly smaller fibre), `tensor:one-remaining-fibre` and `tensor:cost-and-data-size` (the remaining fibre of the local
step of `thm:deg3`, in the caller's presentation), `prelim:permutation-model` (succinct generating sets). The local
step on `LocInst` (`ThreeTensor.Alg.LocalStepOK`) returns either a complete answer for the base
instance of the call, or a witness `w` and a fibre `F` (`ThreeTensor.Alg.FibreOK`). This file
translates the two cases into the output of a local step on call states (`Alg.LocSpec`):

* a complete answer: its stabilizer generators are reduced to a succinct generating set
  (`cmpOut`, `Cited.sims71_succinctGens`), so that the answer has at most `m² ≤ L²` generators
  (`Alg.AnsOK`);
* a fibre: the witness is cut to its first `m` entries (`normL`) and tested to be a permutation
  in `H` (`okW`, `isPermL` and `Cited.sims71_membership`); if it is, the fibre call is `F` with
  the bookkeeping of the call (`pre_fib`); otherwise the transporter is empty
  (`post_none_of_okW`: a nonempty transporter would make the witness, times an element of the
  fibre's group, an element of `H`).

`exists_specFp`: every valid instance has a complete answer (used for the last point).
-/

namespace GroupIso.Deg2.W3Bridge

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 Turing.MultiTapeTM
open GroupIso.ThreeTensor.Alg (LocInst LocOut FibreOK)

/-! ### List operations -/

/-- The first `m` entries of a list, padded with `0`. -/
def normL (m : ℕ) (w : List ℕ) : List ℕ := (List.range m).map fun i => w.getD i 0

/-- `w` lists a permutation of `Fin m`: it has length `m`, entries below `m`, and every
`i < m` occurs. -/
def isPermL (m : ℕ) (w : List ℕ) : Bool :=
  (w.length == m) && ((List.range m).all fun i => decide (w.getD i 0 < m)) &&
    (List.range m).all fun i => (List.range m).any fun j => w.getD j 0 == i

/-- The answer with its stabilizer generators reduced to a succinct generating set. -/
def cmpOut (sg : ℕ × List (List ℕ) → List ℕ) (m : ℕ) (out : TransOut) : TransOut :=
  out.elim none fun x => some (x.1, compress sg m x.2)

/-- The witness, cut to its first `m` entries, is a permutation in `H`. -/
def okW (memb : PermGrp × List ℕ → Option SLP) (f : CallSt) (w : List ℕ) : Bool :=
  isPermL (cmOf f) (normL (cmOf f) w) && inSub memb (cmOf f) (cgensOf f) (normL (cmOf f) w)

/-- The output for a fibre `(w, F)`: the witness and the fibre call `(F, f.2)`, or the empty
answer when the witness is not a permutation in `H`. -/
def fibOut (memb : PermGrp × List ℕ → Option SLP) (f : CallSt) (wF : List ℕ × QTMTInst) :
    Option (List ℕ × CallSt) × TransOut :=
  if okW memb f wF.1 then (some (normL (cmOf f) wF.1, (wF.2, f.2)), none) else (none, none)

/-- The output for a complete answer. -/
def ansOut (sg : ℕ × List (List ℕ) → List ℕ) (f : CallSt) (out : TransOut) :
    Option (List ℕ × CallSt) × TransOut :=
  (none, cmpOut sg (cmOf f) out)

/-- **The output of the local step on call states**, from the output of the local step on the
local call. -/
def outOf (memb : PermGrp × List ℕ → Option SLP) (sg : ℕ × List (List ℕ) → List ℕ)
    (x : CallSt × LocOut) : Option (List ℕ × CallSt) × TransOut :=
  x.2.getLeft?.elim (x.2.getRight?.elim (none, none) (fibOut memb x.1)) (ansOut sg x.1)

/-- **The local step on call states** (`thm:deg3`, `transport:tree-general`): build the local call
`lc f`, run the local step `loc` on it, and translate its output. -/
def bridgeF (lc : CallSt → LocInst) (loc : LocInst → LocOut)
    (memb : PermGrp × List ℕ → Option SLP) (sg : ℕ × List (List ℕ) → List ℕ) (f : CallSt) :
    Option (List ℕ × CallSt) × TransOut :=
  outOf memb sg (f, loc (lc f))

/-! ### Permutation lists -/

section Lists

variable {m : ℕ}

theorem isPermL_iff {w : List ℕ} : isPermL m w = true ↔ ∃ σ, PermRep m w σ := by
  simp only [isPermL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨⟨hlen, hlt⟩, hsurj⟩
    let g : Fin m → Fin m := fun i => ⟨w.getD i 0, hlt i i.2⟩
    have hg : Function.Surjective g := fun i => by
      obtain ⟨j, hj, hji⟩ := hsurj i i.2
      exact ⟨⟨j, hj⟩, Fin.ext hji⟩
    exact ⟨Equiv.ofBijective g ⟨Finite.injective_iff_surjective.2 hg, hg⟩, hlen, fun i => rfl⟩
  · rintro ⟨σ, hlen, hσ⟩
    refine ⟨⟨hlen, fun i hi => ?_⟩, fun i hi => ⟨σ.symm ⟨i, hi⟩, (σ.symm _).2, ?_⟩⟩
    · rw [hσ ⟨i, hi⟩]; exact (σ _).2
    · rw [hσ (σ.symm ⟨i, hi⟩), Equiv.apply_symm_apply]

theorem getD_normL {w : List ℕ} {j : ℕ} (hj : j < m) : (normL m w).getD j 0 = w.getD j 0 := by
  rw [normL, List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]

theorem length_normL (w : List ℕ) : (normL m w).length = m := by simp [normL]

/-- Multiplying by `normL m w` or by `w` agree on permutation lists. -/
theorem permMulL_normL {w a : List ℕ} {α : Equiv.Perm (Fin m)} (ha : PermRep m a α) :
    permMulL m (normL m w) a = permMulL m w a := by
  unfold permMulL
  refine List.map_congr_left fun i hi => ?_
  have hi' : i < m := List.mem_range.1 hi
  rw [show a.getD i 0 = (α ⟨i, hi'⟩ : ℕ) from ha.2 ⟨i, hi'⟩]
  exact getD_normL (α ⟨i, hi'⟩).2

theorem mulOut_normL {w : List ℕ} {out : TransOut}
    (h : ∀ a gs, out = some (a, gs) → ∃ α, PermRep m a α) :
    mulOut m (normL m w) out = mulOut m w out := by
  rcases out with _ | ⟨a, gs⟩
  · rfl
  · obtain ⟨α, hα⟩ := h a gs rfl
    show some (permMulL m (normL m w) a, gs) = some (permMulL m w a, gs)
    rw [permMulL_normL hα]

theorem exists_permRep_congr {n : ℕ} {l : List ℕ} (h : m = n) (hl : ∃ σ, PermRep m l σ) :
    ∃ σ, PermRep n l σ := by
  subst h; exact hl

/-- The two copies of `mulOut` agree. -/
theorem mulOut_eq (w : List ℕ) (out : TransOut) :
    ThreeTensor.Alg.mulOut m w out = Alg.mulOut m w out := by
  rcases out with _ | ⟨a, gs⟩ <;> rfl

/-- If `w a` lists a permutation `v` and `a` lists `α`, then `normL m w` lists `v α⁻¹`. -/
theorem permRep_normL {w a : List ℕ} {α v : Equiv.Perm (Fin m)} (ha : PermRep m a α)
    (hv : PermRep m (permMulL m w a) v) : PermRep m (normL m w) (v * α⁻¹) := by
  refine ⟨length_normL w, fun j => ?_⟩
  rw [getD_normL j.2]
  have h1 := hv.2 (α⁻¹ j)
  rw [permMulL, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range,
    show a.getD (α⁻¹ j : ℕ) 0 = (α (α⁻¹ j) : ℕ) from ha.2 (α⁻¹ j)] at h1
  simpa using h1

end Lists

/-! ### Succinct answers -/

theorem transOutSpec_cmpOut {sg : ℕ × List (List ℕ) → List ℕ} (hsg : SgOK sg) {m : ℕ}
    {H : Subgroup (Equiv.Perm (Fin m))} {T : Set (Equiv.Perm (Fin m))} {out : TransOut}
    (h : TransOutSpec H T out) :
    TransOutSpec H T (cmpOut sg m out) ∧
      ∀ w gs, cmpOut sg m out = some (w, gs) → gs.length ≤ m * m := by
  rcases out with _ | ⟨w, gs⟩
  · exact ⟨h, fun w gs h' => by cases h'⟩
  · obtain ⟨w', hw, hwH, hwT, gs', hgs, hgsH, hcl⟩ := h
    have hP : PermsOK m gs := permsOK_of_forall₂ hgs
    obtain ⟨hmem, hgen, hlen⟩ := compress_spec hsg hP
    have hP' : PermsOK m (compress sg m gs) := fun l hl => hP l (hmem l hl)
    refine ⟨⟨w', hw, hwH, hwT, (compress sg m gs).map (decPerm m), forall₂_decPerm hP', ?_, ?_⟩,
      ?_⟩
    · intro g hg
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact hgsH _ (mem_of_forall₂ hgs (hmem l hl) (decPerm_permRep (hP' l hl)))
    · intro k
      rw [closure_eq_genGroup (forall₂_decPerm hP'), hgen, ← closure_eq_genGroup hgs]
      exact hcl k
    · intro w2 gs2 he
      cases he
      exact hlen

/-! ### Answers of calls and of instances -/

variable {R : RootPar}

/-- **Answers of a call are answers of its instance**: the transporter of a call does not depend
on the representations and translation lifts (`tr_eq_trans`). -/
theorem post_iff {f : CallSt} (hf : Pre f R) (out : TransOut) :
    Post f R out ↔ f.1.SpecFp out ∧ AnsOK R out := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun ρ hρ ch hch => ?_, h2⟩
    have htr := tr_eq_trans hf (ρ := ρ) (ch := ch) hρ hch
    rw [htr] at h1
    exact h1
  · rintro ⟨h1, h2⟩
    obtain ⟨ρ, ch, hρ, hch⟩ := exists_pair hf
    refine ⟨?_, h2⟩
    have htr := tr_eq_trans hf (ρ := ρ) (ch := ch) hρ hch
    rw [htr]
    exact h1 ρ hρ ch hch

/-- The listed permutation `σ`, as its image list. -/
def permL {m : ℕ} (σ : Equiv.Perm (Fin m)) : List ℕ := List.ofFn fun i => (σ i : ℕ)

theorem permRep_permL {m : ℕ} (σ : Equiv.Perm (Fin m)) : PermRep m (permL σ) σ :=
  ⟨by simp [permL], fun i => by simp [permL]⟩

theorem forall₂_permL {m : ℕ} (l : List (Equiv.Perm (Fin m))) :
    List.Forall₂ (PermRep m) (l.map permL) l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons (permRep_permL a) ih

open _root_.Classical in
/-- **Every valid instance has a complete answer**: emptiness, or a witness `k` with all the
elements of the source stabilizer `{h ∈ H : k h ∈ Trans}` (a subgroup, by `trans_coset`). -/
theorem exists_specFp {I : QTMTInst} {k : ℕ} (hI : I.ValidFp k) : ∃ out, I.SpecFp out := by
  obtain ⟨hp, -, hv⟩ := hI
  have : Fact I.field.p.Prime := ⟨hp⟩
  obtain ⟨ρ₀, hρ₀⟩ := hv.rep
  obtain ⟨ch₀, hch₀⟩ := hv.cocycle ρ₀ hρ₀
  set T := I.Trans (decFp I.field.p) ρ₀ ch₀ with hT
  have huniq : ∀ ρ, I.RepOK (decFp I.field.p) ρ → ∀ ch, I.CocycleOK (decFp I.field.p) ρ ch →
      I.Trans (decFp I.field.p) ρ ch = T :=
    fun ρ hρ ch hch => trans_unique hv rfl hρ hρ₀ hch hch₀
  by_cases hne : ∃ k ∈ I.H, k ∈ T
  · obtain ⟨k, hkH, hkT⟩ := hne
    let S : Set (Equiv.Perm (Fin I.m)) := {h | h ∈ I.H ∧ k * h ∈ T}
    let gs : List (Equiv.Perm (Fin I.m)) := (Finset.univ.filter (· ∈ S)).toList
    have hmem : ∀ g, g ∈ gs ↔ g ∈ S := fun g => by simp [gs]
    have hcl : ∀ h, h ∈ Subgroup.closure {g | g ∈ gs} ↔ h ∈ S := by
      intro h
      constructor
      · intro hh
        induction hh using Subgroup.closure_induction with
        | mem x hx => exact (hmem x).1 hx
        | one => exact ⟨I.H.one_mem, by rw [mul_one]; exact hkT⟩
        | mul x y _ _ hx hy =>
          refine ⟨I.H.mul_mem hx.1 hy.1, ?_⟩
          have := trans_coset hv rfl hρ₀ hch₀ hx.2 hkT hy.2
          rwa [show k * x * k⁻¹ * (k * y) = k * (x * y) by group] at this
        | inv x _ hx =>
          refine ⟨I.H.inv_mem hx.1, ?_⟩
          have := trans_coset hv rfl hρ₀ hch₀ hkT hx.2 hkT
          rwa [show k * (k * x)⁻¹ * k = k * x⁻¹ by group] at this
      · intro hh
        exact Subgroup.subset_closure ((hmem h).2 hh)
    refine ⟨some (permL k, gs.map permL), fun ρ hρ ch hch => ?_⟩
    rw [huniq ρ hρ ch hch]
    exact ⟨k, permRep_permL k, hkH, hkT, gs, forall₂_permL gs, fun g hg => ((hmem g).1 hg).1,
      hcl⟩
  · refine ⟨none, fun ρ hρ ch hch h hh hhT => hne ⟨h, hh, ?_⟩⟩
    rwa [huniq ρ hρ ch hch] at hhT

/-! ### The fibre call -/

/-- **The fibre call satisfies the invariants** (`tensor:cost-and-data-size`: the fibre "only replaces
the subspace `N`, subgroup, points, and generator translations", so the uniform conventions of the
recursion apply): the fibre `F` of a call with three positions, with the bookkeeping of the
call. -/
theorem pre_fib {f : CallSt} (hf : Pre f R) (hr : R.r = 3) (hB : R.Bounds) {F : QTMTInst}
    {w : List ℕ} (hF : FibreOK 3 f.1 F w) : Pre (F, f.2) R := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  obtain ⟨fF, mF, gensF, dimsF, repsF, shapeF, PF, NF, cF, xF, yF, budF⟩ := F
  have e1 := hF.field
  have e2 := hF.m
  have e3 := hF.dims
  have e4 := hF.shape
  have e5 := hF.P
  have e6 := hF.budget
  dsimp only at e1 e2 e3 e4 e5 e6
  subst fF mF dimsF shapeF PF budF
  have : Fact R.p.Prime := ⟨hf.prime⟩
  set I : QTMTInst := ⟨⟨R.p, [0, 1]⟩, R.m, gens, dims, reps, shape, P, N, c, x, y, bud⟩ with hIdef
  set J : QTMTInst := ⟨⟨R.p, [0, 1]⟩, R.m, gensF, dims, repsF, shape, P, NF, cF, xF, yF, bud⟩
    with hJdef
  have hv : I.ValidOver (decFp R.p) R.r := hf.valid
  have hvJ : J.ValidOver (decFp R.p) R.r := hr ▸ hF.valid.2.2
  have hle : J.H ≤ I.H := hF.sub
  obtain ⟨ρ, hρ⟩ := hv.rep
  -- the representations of the fibre are the restrictions
  have hρJ : J.RepOK (decFp R.p) (fun i => (ρ i).comp (Subgroup.inclusion hle)) :=
    fun i hi => hF.reps ρ hρ i hi
  have hrep : ∀ ρ', J.RepOK (decFp R.p) ρ' → ρ' = fun i => (ρ i).comp (Subgroup.inclusion hle) :=
    fun ρ' hρ' => rep_unique hρ' hρJ
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hf.book
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hf.size
  have hgl : J.gens.length ≤ R.L * R.L :=
    hF.gens_len.trans (Nat.mul_le_mul hB.m_le hB.m_le)
  refine ⟨hf.prime, hf.field, hf.m_eq, hf.budget, hvJ, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, ?_,
    hf.dimBudget, ?_, ⟨hgl, hF.c_len.trans hgl, s3, s4, s5,
      hF.N_len.trans (Nat.le_add_right _ _), s7, s8⟩, hf.bnum_eq, hf.d_eq⟩
  · intro i hi hk
    obtain ⟨h1, h2, h3⟩ := hf.aux i hi hk
    refine ⟨h1, h2, fun ρ' hρ' => ?_⟩
    rw [hrep ρ' hρ']
    obtain ⟨h4, h5⟩ := h3 ρ hρ
    refine ⟨fun h α hα => h4 (Subgroup.inclusion hle h) α hα, fun α hα => le_trans ?_ (h5 α hα)⟩
    refine Nat.card_mono (Set.toFinite _) ?_
    rintro M ⟨h, hh, rfl⟩
    exact ⟨Subgroup.inclusion hle h, hh, rfl⟩
  · intro ρ' hρ'
    rw [hrep ρ' hρ']
    refine GroupIso.Deg2.SecGood.of_le (hf.hered ρ hρ) ?_
    rintro _ ⟨h, rfl⟩
    refine ⟨Subgroup.inclusion hle h, ?_⟩
    funext i
    show (if kindOf (I, bk) i = 1 then (ρ i).toHomUnits else 1) (Subgroup.inclusion hle h) =
      (if kindOf (J, bk) i = 1 then ((ρ i).comp (Subgroup.inclusion hle)).toHomUnits else 1) h
    have hk : kindOf (J, bk) i = kindOf (I, bk) i := rfl
    by_cases hki : kindOf (I, bk) i = 1
    · rw [ite_eq_left hki, ite_eq_left (hk ▸ hki)]; rfl
    · rw [ite_eq_right hki, ite_eq_right (hk ▸ hki)]; rfl

/-- The fibre call has smaller dimension `m = dim N - dim P`. -/
theorem mOf_fib {f : CallSt} {F : QTMTInst} {w : List ℕ} (hF : FibreOK 3 f.1 F w)
    (hlt : Module.finrank (ZMod F.field.p) (F.Nsp (decFp F.field.p)) <
      Module.finrank (ZMod f.1.field.p) (f.1.Nsp (decFp f.1.field.p))) :
    mOf (F, f.2) < mOf f := by
  obtain ⟨I, bk⟩ := f
  obtain ⟨fF, mF, gensF, dimsF, repsF, shapeF, PF, NF, cF, xF, yF, budF⟩ := F
  have e1 := hF.field
  have e3 := hF.dims
  have e4 := hF.shape
  have e5 := hF.P
  dsimp only at e1 e3 e4 e5
  subst fF dimsF shapeF PF
  have hP := hF.valid.2.2.P_le_N
  have := hF.valid.1
  have : Fact I.field.p.Prime := ⟨this⟩
  have hPN := Submodule.finrank_mono hP
  have key : ∀ a b c : ℕ, a ≤ b → b < c → b - a < c - a := fun a b c h1 h2 => by omega
  exact key _ _ _ hPN hlt

/-- The fibre call has the active dimension `v` of the call. -/
theorem vOf_fib {f : CallSt} {F : QTMTInst} {w : List ℕ} (hF : FibreOK 3 f.1 F w) :
    vOf (F, f.2) = vOf f := by
  obtain ⟨I, bk⟩ := f
  obtain ⟨fF, mF, gensF, dimsF, repsF, shapeF, PF, NF, cF, xF, yF, budF⟩ := F
  have e3 := hF.dims
  dsimp only at e3
  subst dimsF
  rfl

/-- The answers of the fibre call, multiplied by the witness, are answers of the call. -/
theorem post_fib {f : CallSt} (hf : Pre f R) (hr : R.r = 3) (hB : R.Bounds) {F : QTMTInst}
    {w : List ℕ} (hF : FibreOK 3 f.1 F w) (out : TransOut) (h : Post (F, f.2) R out) :
    Post f R (mulOut R.m (normL R.m w) out) := by
  obtain ⟨hspec, hans⟩ := (post_iff (pre_fib hf hr hB hF) out).1 h
  have hspecI := hF.spec out hspec
  rw [mulOut_eq] at hspecI
  have hvF := hF.valid
  obtain ⟨hpF, -, hvF'⟩ := hvF
  have : Fact F.field.p.Prime := ⟨hpF⟩
  have hperm : ∀ a gs, out = some (a, gs) → ∃ α, PermRep f.1.m a α := by
    rintro a gs rfl
    obtain ⟨ρ, hρ⟩ := hvF'.rep
    obtain ⟨ch, hch⟩ := hvF'.cocycle ρ hρ
    obtain ⟨a', ha', -⟩ := hspec ρ hρ ch hch
    exact exists_permRep_congr hF.m ⟨a', ha'⟩
  rw [← hf.m_eq, mulOut_normL hperm]
  refine (post_iff hf _).2 ⟨hspecI, fun w2 gs2 he => ?_⟩
  rcases out with _ | ⟨a, gs⟩
  · cases he
  · simp only [mulOut, Option.elim, Option.some.injEq, Prod.mk.injEq] at he
    rw [← he.2]
    exact hans a gs rfl

/-! ### The witness test -/

section Witness

variable {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
include hmemb

/-- A witness that passes the test is a permutation in `H`. -/
theorem okW_mem {f : CallSt} (hf : Pre f R) {w : List ℕ} (h : okW memb f w = true) :
    ∃ w', PermRep R.m (normL R.m w) w' ∧ w' ∈ grp f R.m := by
  obtain ⟨⟨fl, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  have hgens : PermsOK R.m gens := (pre_validM hf).perms
  simp only [okW, Bool.and_eq_true] at h
  obtain ⟨σ, hσ⟩ := isPermL_iff.1 h.1
  exact ⟨σ, hσ, (inSub_iff hmemb hgens hσ).1 h.2⟩

/-- **A witness that fails the test certifies emptiness**: if the transporter of the call were
nonempty, the fibre would have a nonempty answer `a ⟨gs⟩`, and `w a` would be an element of the
transporter, so the first `m` entries of `w` would list a permutation of `H`. -/
theorem post_none_of_okW {f : CallSt} (hf : Pre f R) {F : QTMTInst} {w : List ℕ}
    (hF : FibreOK 3 f.1 F w) (h : okW memb f w = false) : Post f R none := by
  refine (post_iff hf none).2 ⟨?_, fun w gs he => by cases he⟩
  obtain ⟨out, hout⟩ := exists_specFp hF.valid
  have hI := hF.spec out hout
  rcases out with _ | ⟨a, gs⟩
  · exact hI
  · exfalso
    obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
    have hfield := hf.field
    simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
    obtain ⟨rfl, rfl⟩ := hfield
    obtain ⟨fF, mF, gensF, dimsF, repsF, shapeF, PF, NF, cF, xF, yF, budF⟩ := F
    have e2 := hF.m
    dsimp only at e2
    subst mF
    have : Fact R.p.Prime := ⟨hf.prime⟩
    -- the answer of the fibre
    obtain ⟨hpF, -, hvF⟩ := hF.valid
    have : Fact (Nat.Prime fF.p) := ⟨hpF⟩
    obtain ⟨ρF, hρF⟩ := hvF.rep
    obtain ⟨chF, hchF⟩ := hvF.cocycle ρF hρF
    obtain ⟨a', ha', haH, -⟩ := hout ρF hρF chF hchF
    -- the answer of the call
    have hv := hf.valid
    obtain ⟨ρ, hρ⟩ := hv.rep
    obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    obtain ⟨v, hv', hvH, -⟩ := hI ρ hρ ch hch
    have hrep := permRep_normL ha' hv'
    have hmem : v * a'⁻¹ ∈ genGroup m gens := mul_mem hvH (inv_mem (hF.sub haH))
    have hgens : PermsOK m gens := hv.perms
    simp only [okW, cmOf, cgensOf, Bool.and_eq_false_iff] at h
    rcases h with h | h
    · rw [isPermL_iff.2 ⟨_, hrep⟩] at h
      simp at h
    · rw [(inSub_iff hmemb hgens hrep).2 hmem] at h
      simp at h

end Witness

/-! ### Correctness of the local step on call states -/

/-- **The local step on call states is correct** (`thm:deg3`, `transport:tree-general`): at a call
with three positions whose local call `locOf … f` is assembled from correct parts, the output of
`bridgeF` is the complete answer of the call, or a witness in `H` and a fibre call of smaller
dimension, with the same `b` and `v`, whose answers times the witness are answers of the call. -/
theorem bridgeF_spec {ng : CallSt → List (List ℕ)}
    {cr : ℕ × List (List ℕ) × List (List ℕ) × ℕ → List (List ℕ)}
    {nm : CallSt × List (List ℕ) → List ℕ × List (List FMat)} {pws : PermGrp × List ℕ → ElemsOut}
    {memb : PermGrp × List ℕ → Option SLP} {sg : ℕ × List (List ℕ) → List ℕ}
    {loc : LocInst → LocOut} {b0 cst : ℕ} (hcr : CrOK cr) (hpws : R4b.PwsOK pws)
    (hmemb : MembOK' memb) (hsg : SgOK sg)
    (hloc : ∀ J : LocInst, J.Valid → ThreeTensor.Alg.LocSpec J (loc J)) (hr : R.r = 3)
    (hB : R.Bounds) {f : CallSt} (hf : Pre f R) (hng : NormalCore R b0 cst f (ng f))
    (hnm : NatOK f (ng f) (nm (f, ng f))) :
    LocSpec R f (bridgeF (locOf ng cr nm pws b0 cst R.cstab) loc memb sg f) := by
  have hspec := hloc _ (locOf_valid hcr hpws hr hB hf hng hnm)
  have hcm : cmOf f = R.m := hf.m_eq
  unfold bridgeF outOf
  rcases hlo : loc (locOf ng cr nm pws b0 cst R.cstab f) with out | ⟨w, F⟩
  · rw [hlo] at hspec
    have hspec' : f.1.SpecFp out := hspec
    simp only [Sum.getLeft?_inl, Option.elim, ansOut]
    refine ⟨fun _ => ?_, fun w φ h => by cases h⟩
    obtain ⟨ρ, ch, hρ, hch⟩ := exists_pair hf
    refine (post_iff hf _).2 ⟨fun ρ' hρ' ch' hch' =>
      (transOutSpec_cmpOut hsg (hspec' ρ' hρ' ch' hch')).1, fun w gs he => ?_⟩
    have hp : pOf f = f.1.field.p := rfl
    obtain ⟨hpI, -, hvI⟩ := validFp_of_pre hf hr
    have : Fact f.1.field.p.Prime := ⟨hpI⟩
    obtain ⟨ρ₀, hρ₀⟩ := hvI.rep
    obtain ⟨ch₀, hch₀⟩ := hvI.cocycle ρ₀ hρ₀
    have hlen := (transOutSpec_cmpOut hsg (hspec' ρ₀ hρ₀ ch₀ hch₀)).2 w gs he
    rw [show f.1.m = R.m from hf.m_eq] at hlen
    exact hlen.trans (Nat.mul_le_mul hB.m_le hB.m_le)
  · rw [hlo] at hspec
    obtain ⟨hF, hlt⟩ := hspec
    have hF' : FibreOK 3 f.1 F w := hF
    simp only [Sum.getLeft?_inr, Sum.getRight?_inr, Option.elim, fibOut]
    by_cases hok : okW memb f w = true
    · simp only [hok, ↓reduceIte]
      refine ⟨(fun h => by cases h), fun w' φ h => ?_⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hcm]
      exact ⟨pre_fib hf hr hB hF', mOf_fib hF' hlt, le_rfl, (vOf_fib hF').le,
        okW_mem hmemb hf hok, fun out h => post_fib hf hr hB hF' out h⟩
    · simp only [Bool.not_eq_true] at hok
      simp only [hok, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun _ => post_none_of_okW hmemb hf hF' hok, fun w φ h => by
        cases h⟩

end GroupIso.Deg2.W3Bridge
