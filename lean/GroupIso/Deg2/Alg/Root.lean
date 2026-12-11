import GroupIso.Deg2.Alg.Rules
import GroupIso.Deg2.Alg.PolyTime

/-!
# The root call of the recursion

`deg2:quotient-affine-data` (the root: `t = 1`, `H = Γ`, the input data, `B = ∅`) and `thm:deg2`. The
input instance becomes the root call `rootCall` with all factor modules active, no auxiliary
modules, positions `0, 1, …` in each tensor summand, the budget `budget^{rκ}` and the original
dimension `d = Σ dim V_i` that every call carries (`transport:auxiliary-module-presentations`). Its parameters are
`rootPar`; it satisfies the invariants (`pre_root`), its answers are answers for the input
(`spec_of_post_root`), and its weight is below the fuel `fuelOf` (`wt_root_le`).
-/

namespace GroupIso.Deg2.Alg

open Turing.MultiTapeTM

/-! ### Encoded lengths of the input -/

section Lengths

variable {α : Type*} {e : α ↪ List Bool}

theorem length_le_encList (l : List α) : l.length ≤ (encList e l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

theorem length_elem_le_encList {l : List α} {a : α} (h : a ∈ l) :
    (e a).length ≤ (encList e l).length := by
  have h1 := sum_length_le_length_encList e l
  have h2 : (e a).length ≤ (l.map fun a => (e a).length).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨a, h, rfl⟩)
  omega

/-- The listed parts of an instance are no longer than its encoding. -/
theorem le_encLen (I : QTMTInst) :
    I.field.p ≤ (QTMTInst.enc I).length ∧ I.m ≤ (QTMTInst.enc I).length ∧
    I.budget ≤ (QTMTInst.enc I).length ∧ I.gens.length ≤ (QTMTInst.enc I).length ∧
    I.dims.length ≤ (QTMTInst.enc I).length ∧ I.shape.length ≤ (QTMTInst.enc I).length ∧
    I.P.length ≤ (QTMTInst.enc I).length ∧ I.N.length ≤ (QTMTInst.enc I).length ∧
    I.c.length ≤ (QTMTInst.enc I).length ∧
    ∀ c ∈ I.shape, ∀ x ∈ c, x.twist ≤ (QTMTInst.enc I).length := by
  simp only [QTMTInst.enc, encOfEquiv_apply, QTMTInst.equivTuple, Equiv.coe_fn_mk,
    length_encPair, encUnary_apply, List.length_replicate]
  have h1 := length_le_encList (e := encList encUnary) I.gens
  have h2 := length_le_encList (e := encUnary) I.dims
  have h3 := length_le_encList (e := encList (encPair encUnary (encPair encBool encUnary)))
    (I.shape.map (List.map fun f => (f.idx, f.dual, f.twist)))
  have h4 := length_le_encList (e := QTMTInst.encFVec) I.P
  have h5 := length_le_encList (e := QTMTInst.encFVec) I.N
  have h6 := length_le_encList (e := QTMTInst.encFVec) I.c
  simp only [List.length_map] at h3
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, fun c hc x hx => ?_⟩
  have hc' : c.map (fun f => (f.idx, f.dual, f.twist)) ∈
      I.shape.map (List.map fun f => (f.idx, f.dual, f.twist)) := List.mem_map.2 ⟨c, hc, rfl⟩
  have hx' : (x.idx, x.dual, x.twist) ∈ c.map (fun f => (f.idx, f.dual, f.twist)) :=
    List.mem_map.2 ⟨x, hx, rfl⟩
  have k1 := length_elem_le_encList (e := encList (encPair encUnary (encPair encBool encUnary))) hc'
  have k2 := length_elem_le_encList (e := encPair encUnary (encPair encBool encUnary)) hx'
  simp only [length_encPair, encUnary_apply, List.length_replicate] at k2
  omega

end Lengths

/-! ### The root call -/

variable (r kap cstab Cstar : ℕ)

/-- The input instance with the budget `b` of the calls. -/
def withBudget (I : QTMTInst) (b : ℕ) : QTMTInst :=
  ⟨I.field, I.m, I.gens, I.dims, I.reps, I.shape, I.P, I.N, I.c, I.x, I.y, b⟩

/-- The bookkeeping of the root: all factors active, positions `0, 1, …` in each summand, and
the original dimension `d = Σ dim V_i`. -/
def rootBook (I : QTMTInst) : Book :=
  (List.replicate I.dims.length 0, List.replicate I.dims.length [],
    List.replicate I.dims.length 0, I.shape.map fun c => List.range c.length,
    if I.shape.isEmpty then 0 else r, I.dims.sum)

/-- **The root call** (`deg2:quotient-affine-data`). -/
def rootCall (I : QTMTInst) : CallSt := (withBudget I (I.budget ^ (r * kap)), rootBook r I)

/-- The root parameters of an input. -/
noncomputable def rootPar (I : QTMTInst) : RootPar :=
  ⟨r, I.field.p, I.m, I.dims.sum, (QTMTInst.enc I).length, I.budget ^ (r * kap), kap, cstab, Cstar,
    false⟩

variable {r kap cstab Cstar}

theorem nmod_root (I : QTMTInst) : nmod (rootCall r kap I) = I.dims.length := rfl

theorem kind_root (I : QTMTInst) (i : ℕ) : kindOf (rootCall r kap I) i = 0 := by
  simp [kindOf, rootCall, rootBook, List.getD_eq_getElem?_getD]

theorem sum_range_getD (l : List ℕ) : ∑ i ∈ Finset.range l.length, l.getD i 0 = l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ← ih]
    simp [add_comm]

theorem vOf_root (I : QTMTInst) : vOf (rootCall r kap I) = I.dims.sum := by
  classical
  simp only [vOf, kind_root, Finset.filter_true, nmod_root]
  exact sum_range_getD I.dims

theorem auxDim_root (I : QTMTInst) : auxDim (rootCall r kap I) = 0 := by
  classical
  simp [auxDim, kind_root]

theorem posOf_root (I : QTMTInst) {c t : ℕ} (hc : c < I.shape.length)
    (ht : t < compLen (rootCall r kap I) c) : posOf (rootCall r kap I) c t = t := by
  have : compLen (rootCall r kap I) c = (I.shape.getD c []).length := rfl
  simp only [posOf, rootCall, rootBook, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hc, Option.map_some, Option.getD_some]
  rw [List.getD_eq_getElem?_getD] at this
  rw [List.getElem?_eq_getElem hc, Option.getD_some] at this
  rw [List.getElem?_range (by omega), Option.getD_some]

theorem bDef_root (I : QTMTInst) :
    bDef (rootCall r kap I) r = if I.shape.isEmpty then 0 else r := by
  classical
  have hbot : ∀ j, botAt (rootCall r kap I) j ↔ I.shape ≠ [] := by
    intro j
    constructor
    · rintro ⟨c, hc, -⟩ h
      simp [rootCall, withBudget, h] at hc
    · intro h
      refine ⟨0, List.length_pos_of_ne_nil h, ?_⟩
      by_cases hj : ∃ t < compLen (rootCall r kap I) 0, posOf (rootCall r kap I) 0 t = j
      · obtain ⟨t, ht, htj⟩ := hj
        exact Or.inr ⟨t, ht, htj, kind_root I _⟩
      · push Not at hj
        exact Or.inl hj
  simp only [bDef, kind_root, zero_ne_one, false_and, Finset.filter_false, Finset.sum_empty,
    zero_add, hbot]
  by_cases h : I.shape = []
  · simp [h]
  · simp [h]

theorem bnum_root (I : QTMTInst) :
    bnum (rootCall r kap I) = if I.shape.isEmpty then 0 else r := rfl

/-- **The root call satisfies the invariants** (`deg2:quotient-affine-data`, `thm:deg2`). -/
theorem pre_root {I : QTMTInst} (hI : I.ValidFp r) (hkap : 1 ≤ kap) (hr : 1 ≤ r) :
    Pre (rootCall r kap I) (rootPar r kap cstab Cstar I) := by
  obtain ⟨hp, hfield, hv⟩ := hI
  obtain ⟨hlp, hlm, hlb, hlg, hld, hls, hlP, hlN, hlc, hltw⟩ := le_encLen I
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  have hbud : I.field.p ^ (I.field.deg * I.dims.sum) ≤ I.budget := hv.budget
  rw [hdeg, one_mul] at hbud
  have hb1 : 1 ≤ I.budget := le_trans (Nat.one_le_pow _ _ hp.pos) hbud
  refine ⟨hp, hfield, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact { hv with
      budget := by
        show I.field.p ^ (I.field.deg * I.dims.sum) ≤ I.budget ^ (r * kap)
        rw [hdeg, one_mul]
        exact hbud.trans (Nat.le_self_pow (by positivity) _) }
  · refine ⟨by simp [rootCall, rootBook, nmod, withBudget], fun i _ => by rw [kind_root]; omega,
      by simp [rootCall, rootBook, nmod, withBudget], fun i _ _ => by
        simp [blocksOf, rootCall, rootBook, List.getD_eq_getElem?_getD],
      by simp [rootCall, rootBook, nmod, withBudget], by simp [rootCall, rootBook, withBudget],
      fun c hc => ?_, fun i _ hi => absurd (kind_root I i ▸ hi) zero_ne_one,
      fun i _ _ _ hi => absurd (kind_root I i ▸ hi) zero_ne_one⟩
    have hc' : c < I.shape.length := hc
    have hlen : ((rootCall r kap I).2.2.2.2.1.getD c []) = List.range (compLen (rootCall r kap I) c) := by
      simp [rootCall, rootBook, compLen, withBudget, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hc']
    rw [hlen]
    refine ⟨List.length_range, List.nodup_range, fun t ht => ?_⟩
    rw [posOf_root I hc' ht]
    show t < r
    have hdeg2 : (I.shape.getD c []).length ≤ r := by
      rw [List.getD_eq_getElem _ _ hc']
      exact (TensorShape.length_le_degree (List.getElem_mem hc')).trans hv.degree
    have : compLen (rootCall r kap I) c = (I.shape.getD c []).length := rfl
    omega
  · intro i _ hi
    rw [kind_root] at hi
    exact absurd hi zero_ne_one
  · show auxDim (rootCall r kap I) + kap * vOf (rootCall r kap I) ≤ kap * I.dims.sum
    rw [auxDim_root, vOf_root, zero_add]
  · intro ρ _
    have : Subsingleton (auxImage (rootCall r kap I) (rootPar r kap cstab Cstar I) ρ).range :=
      ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        obtain ⟨h, rfl⟩ := hx
        obtain ⟨h', rfl⟩ := hy
        congr 1
        funext i
        simp [auxImage, kind_root]⟩
    exact GroupIso.Deg2.SecGood.of_subsingleton
  · refine ⟨?_, ?_, ?_, ?_, fun c hc x hx => hltw c hc x hx, ?_, ?_, ?_⟩
    · show I.gens.length ≤ (QTMTInst.enc I).length * (QTMTInst.enc I).length
      exact hlg.trans (Nat.le_mul_self _)
    · show I.c.length ≤ (QTMTInst.enc I).length * (QTMTInst.enc I).length
      exact hlc.trans (Nat.le_mul_self _)
    · exact hls
    · show I.dims.length ≤ (QTMTInst.enc I).length + r * kap * I.dims.sum
      omega
    · show I.N.length ≤ _ + (QTMTInst.enc I).length
      omega
    · show I.P.length ≤ _ + (QTMTInst.enc I).length
      omega
    · intro i hi
      simp only [rootCall, rootBook, List.mem_replicate] at hi
      omega
  · show bnum (rootCall r kap I) = bDef (rootCall r kap I) r
    rw [bnum_root, bDef_root]
  · rfl

/-- The root parameters satisfy the bounds of `frame_size`. -/
theorem bounds_root {I : QTMTInst} (hI : I.ValidFp r) (hkap : 1 ≤ kap) :
    (rootPar r kap cstab Cstar I).Bounds := by
  obtain ⟨hp, hfield, hv⟩ := hI
  obtain ⟨hlp, hlm, hlb, -⟩ := le_encLen I
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  have hbud : I.field.p ^ (I.field.deg * I.dims.sum) ≤ I.budget := hv.budget
  rw [hdeg, one_mul] at hbud
  refine ⟨hp.two_le, hlp, hlm, hbud.trans hlb,
    Nat.pow_le_pow_left (by show I.budget ≤ (QTMTInst.enc I).length + 1; omega) _, ?_, hkap⟩
  show I.field.p ^ (r * kap * I.dims.sum) ≤ I.budget ^ (r * kap)
  rw [mul_comm (r * kap), pow_mul]
  exact Nat.pow_le_pow_left hbud _

/-- **Answers for the root call are answers for the input** (the transporter of the input does
not depend on the choice of representations and translation lift, `trans_unique`). -/
theorem spec_of_post_root {I : QTMTInst} (hI : I.ValidFp r) (hkap : 1 ≤ kap) (hr : 1 ≤ r)
    {out : TransOut} (h : Post (rootCall r kap I) (rootPar r kap cstab Cstar I) out) : I.SpecFp out := by
  intro ρ hρ ch hch
  have hf := pre_root (cstab := cstab) (Cstar := Cstar) hI hkap hr
  have htr := tr_eq_trans hf (ρ := ρ) (ch := ch) hρ hch
  have h1 := h.1
  rw [htr] at h1
  exact h1

/-- The fuel: a bound on the weight of the root call. -/
def fuelOf (lam : ℕ) (I : QTMTInst) : ℕ :=
  4 * (I.field.p + 1) ^ (12 * r * r) * (I.budget + 1) ^ (12 * r * lam) * (2 * I.N.length + 1) + 1

theorem finrank_spanVecs_le {p n : ℕ} [Fact p.Prime] (vs : List FVec) :
    Module.finrank (ZMod p) (spanVecs (decFp p) n vs) ≤ vs.length := by
  classical
  have hs : {w | ∃ v ∈ vs, decVec (decFp p) n v = w} =
      ((vs.map (decVec (decFp p) n)).toFinset : Set (Fin n → ZMod p)) := by
    ext w; simp [eq_comm]
  rw [spanVecs, hs]
  exact (finrank_span_finset_le_card _).trans
    ((List.toFinset_card_le _).trans (by rw [List.length_map]))

/-- **The weight of the root call is below the fuel** (`transport:tree`: initially
`b + v = O(d)` and `m` is at most the input length). -/
theorem wt_root_le {I : QTMTInst} (hI : I.ValidFp r) (hkap : 1 ≤ kap) (hr : 1 ≤ r) (lam : ℕ) :
    wt (rootPar r kap cstab Cstar I) (eOf lam (rootCall r kap I)) (mOf (rootCall r kap I)) + 1 ≤
      fuelOf (r := r) lam I := by
  have hf := pre_root (cstab := cstab) (Cstar := Cstar) hI hkap hr
  obtain ⟨hp, hfield, hv⟩ := hI
  have := fact_prime hf
  have hdeg : I.field.deg = 1 := by rw [hfield]; rfl
  have hbud : I.field.p ^ (I.field.deg * I.dims.sum) ≤ I.budget := hv.budget
  rw [hdeg, one_mul] at hbud
  -- the exponent
  have hb : bnum (rootCall r kap I) ≤ r := by
    rw [bnum_root]; split_ifs <;> omega
  have he : eOf lam (rootCall r kap I) ≤ r + lam * I.dims.sum := by
    unfold eOf; rw [vOf_root]; omega
  have hk0 : k0 (rootPar r kap cstab Cstar I) = 12 * r := rfl
  have hpow : I.field.p ^ (12 * r * eOf lam (rootCall r kap I)) ≤
      (I.field.p + 1) ^ (12 * r * r) * (I.budget + 1) ^ (12 * r * lam) := by
    calc I.field.p ^ (12 * r * eOf lam (rootCall r kap I))
        ≤ I.field.p ^ (12 * r * r + 12 * r * lam * I.dims.sum) :=
          Nat.pow_le_pow_right hp.pos (by nlinarith)
      _ = I.field.p ^ (12 * r * r) * (I.field.p ^ I.dims.sum) ^ (12 * r * lam) := by
          rw [pow_add, ← pow_mul, mul_comm I.dims.sum]
      _ ≤ (I.field.p + 1) ^ (12 * r * r) * (I.budget + 1) ^ (12 * r * lam) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _)
            (Nat.pow_le_pow_left (by omega) _)
  -- the dimension
  have hm : mOf (rootCall r kap I) ≤ I.N.length := by
    unfold mOf
    have := finrank_spanVecs_le (p := pOf (rootCall r kap I)) (n := I.D) I.N
    exact (Nat.sub_le _ _).trans this
  unfold wt fuelOf
  rw [hk0]
  have : 2 * mOf (rootCall r kap I) - 1 ≤ 2 * I.N.length + 1 := by omega
  have h2 := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hpow) this
  rw [show (rootPar r kap cstab Cstar I).p = I.field.p from rfl]
  nlinarith

end GroupIso.Deg2.Alg
