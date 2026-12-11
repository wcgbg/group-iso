import GroupIso.Prelim.QTMT
import GroupIso.Prelim.AffineCocycle
import GroupIso.MTC.Alg.StepPolyTime
import GroupIso.Cited.Algorithmic.Sims71

/-!
# The point affine transporter problem along an invariant flag

`def:affine-transporter` and `prop:affine-transporter-flag`.

* **`def:affine-transporter`**: mathematically, the transporter `Trans_{H,α}(u, v)` of an affine
  action `α_g(u) = L_g(u) + c_g`, with `L` a representation and `c` a 1-cocycle, is
  `GroupIso.ATrans L c u v` (`Prelim/AffineCocycle.lean`; `affAct_mul_iff` shows that the maps
  `α_g` form an action exactly when `c` is a 1-cocycle). `ATInst` is its explicit input format:
  `H ≤ Sym(m)` by generators, `Q = F_q^D`, the action by the matrices `L_s` and vectors `c_s` on
  the generators, and the points `u, v`.
* `prop_affine_transporter_flag` (**`prop:affine-transporter-flag`**): when an `L(H)`-invariant
  flag `0 = Q_0 < Q_1 < ⋯ < Q_r = Q` with `dim Q_j/Q_{j-1} ≤ d` is given, the transporter is
  computable in time `q^{O(d)} poly(ℓ)`. Proved, from the cited permutation-group algorithms
  (`Cited/Algorithmic/Sims71.lean`). The algorithm and its proof are in `MTC/Alg/`
  (`Alg.algT`, `Alg.algT_spec`, `Alg.algT_polyTime`); its mathematical core is Luks's
  quotient–fibre reduction (`transport:fiber`), in the form `Alg.AffAct.fiber_iff`.

**Group model.** As everywhere in this formalization, `H` is a permutation group given by
generators (`prelim:matrix-to-permutation`: a matrix group acts faithfully on its vectors). The paper's
hypothesis that `H` has matrix coordinates in `GL(c, q)` with `c ≤ d` is the case where these
permutations are the action on `F_q^c`, of degree `q^c ≤ q^d`; with a general permutation
representation the degree enters the input length, so the stated bound is the same.
-/

namespace GroupIso.MTC

open Turing.MultiTapeTM

/-- An instance of the point affine transporter problem along an invariant flag. -/
structure ATInst where
  /-- The field `F_q`. -/
  field : FieldPres
  /-- The degree of the permutation group `H ≤ Sym(m)`. -/
  m : ℕ
  /-- Generators of `H`. -/
  gens : List (List ℕ)
  /-- The dimension of `Q = F_q^D`. -/
  D : ℕ
  /-- `Lmat[j] = L_{gens[j]}`. -/
  Lmat : List FMat
  /-- `c[j] = c_{gens[j]}`. -/
  c : List FVec
  /-- `flag[j]` spans `Q_{j+1}`. -/
  flag : List (List FVec)
  /-- The source point `u`. -/
  u : FVec
  /-- The target point `v`. -/
  v : FVec
  /-- The bound `d` on the dimensions of the flag quotients. -/
  d : ℕ
  /-- A unary budget of at least `q^d`. -/
  budget : ℕ

namespace ATInst

/-- Instances as tuples. -/
abbrev Tuple : Type :=
  (ℕ × List ℕ) × ℕ × List (List ℕ) × ℕ × List FMat × List FVec × List (List FVec) × FVec ×
    FVec × ℕ × ℕ

/-- Instances as tuples. -/
def equivTuple : ATInst ≃ Tuple where
  toFun I := ((I.field.p, I.field.poly), I.m, I.gens, I.D, I.Lmat, I.c, I.flag, I.u, I.v, I.d,
    I.budget)
  invFun t := ⟨⟨t.1.1, t.1.2⟩, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of instances. -/
noncomputable def enc : ATInst ↪ List Bool :=
  encOfEquiv equivTuple
    (encPair (encPair encUnary (encList encUnary))
      (encPair encUnary (encPair (encList (encList encUnary)) (encPair encUnary
        (encPair (encList QTMTInst.encFMat) (encPair (encList QTMTInst.encFVec)
          (encPair (encList (encList QTMTInst.encFVec)) (encPair QTMTInst.encFVec
            (encPair QTMTInst.encFVec (encPair encUnary encUnary))))))))))

variable (I : ATInst)

/-- The group `H`. -/
def H : Subgroup (Equiv.Perm (Fin I.m)) := genGroup I.m I.gens

section Semantics

variable {K : Type*} [CommRing K] (dec : FElt → K)

/-- The linear part `L : H → GL(Q)`, with the listed values on the generators. -/
def LinOK (L : I.H →* Matrix (Fin I.D) (Fin I.D) K) : Prop :=
  HomOnGens I.gens (I.Lmat.map (decMat dec I.D I.D)) L

/-- The translation part: a 1-cocycle `c : H → Q` for `L` with the listed values on the
generators, so that `α_h(z) = L_h z + c_h` is an affine action. -/
def CocOK (L : I.H →* Matrix (Fin I.D) (Fin I.D) K) (ch : I.H → Fin I.D → K) : Prop :=
  (∀ g h, ch (g * h) = ch g + (L g).mulVec (ch h)) ∧
  ∀ (j : ℕ) (hj : j < I.gens.length) (σ : Equiv.Perm (Fin I.m)) (hσ : PermRep I.m I.gens[j] σ),
    ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ = decVec dec I.D (I.c.getD j [])

/-- The flag: `Q_0 = 0` and `Q_{j+1}` spanned by `flag[j]`. -/
def Qj : ℕ → Submodule K (Fin I.D → K)
  | 0 => ⊥
  | j + 1 => spanVecs dec I.D (I.flag.getD j [])

/-- The transporter `Trans_{H,α}(u, v)`. -/
def Trans (L : I.H →* Matrix (Fin I.D) (Fin I.D) K) (ch : I.H → Fin I.D → K) :
    Set (Equiv.Perm (Fin I.m)) :=
  {σ | ∃ h : I.H, h.1 = σ ∧ (L h).mulVec (decVec dec I.D I.u) + ch h = decVec dec I.D I.v}

/-- Validity: well-formedness, the promise that the data define an affine action, and the
hypotheses of `prop:affine-transporter-flag` on the flag (strict, invariant, ending at `Q`, with
quotients of dimension at most `d`), plus `q^d ≤ budget`. -/
structure ValidOver : Prop where
  perms : PermsOK I.m I.gens
  Lmat_len : I.Lmat.length = I.gens.length
  c_len : I.c.length = I.gens.length
  Lmat_wf : ∀ M ∈ I.Lmat, WellFormedMat I.field.p I.field.deg I.D I.D M
  vecs_wf : ∀ w ∈ I.c ++ [I.u, I.v] ++ I.flag.flatten,
    WellFormedVec I.field.p I.field.deg I.D w
  lin : ∃ L, I.LinOK dec L
  coc : ∀ L, I.LinOK dec L → ∃ ch, I.CocOK dec L ch
  chain : ∀ j < I.flag.length, I.Qj dec j < I.Qj dec (j + 1)
  top : I.Qj dec I.flag.length = ⊤
  invariant : ∀ L, I.LinOK dec L → ∀ h, ∀ j ≤ I.flag.length,
    (I.Qj dec j).map (Matrix.toLin' (L h)) ≤ I.Qj dec j
  dims : ∀ j < I.flag.length,
    Module.finrank K ↥(I.Qj dec (j + 1)) ≤ Module.finrank K ↥(I.Qj dec j) + I.d
  budget : I.field.p ^ (I.field.deg * I.d) ≤ I.budget

/-- The output is the complete transporter. -/
def SpecOver (out : TransOut) : Prop :=
  ∀ L, I.LinOK dec L → ∀ ch, I.CocOK dec L ch → TransOutSpec I.H (I.Trans dec L ch) out

end Semantics

/-- Validity over `F_q`, `q` any prime power. -/
def ValidFq : Prop := I.field.Valid ∧ I.ValidOver I.field.dec

/-- The specification over `F_q`. -/
def SpecFq (out : TransOut) : Prop := I.SpecOver I.field.dec out

end ATInst

namespace ATInst

open Alg

variable (I : ATInst)

theorem Qj_eq_QL (j : ℕ) : I.Qj I.field.dec j = QL I.field I.D I.flag j := by
  cases j with
  | zero => rw [Qj, QL_zero]
  | succ j => rw [Qj, QL, wsOf_succ]

variable {I}

/-- The translation of a valid instance into the hypotheses of `Alg.algT_spec`, and the
correctness of the algorithm on it. -/
theorem algT_specFq {tr : TrPAlg} {sg : SgPAlg} (htr : TrPSpec tr)
    (hsg : GroupIso.GroupIsoSec.SmallSubsetAlg.SgSpec sg) (hI : I.ValidFq) :
    I.SpecFq (algT tr sg (equivTuple I)) := by
  obtain ⟨hF, V⟩ := hI
  intro L hL ch hch
  let A0 : AffAct I.H I.field.K I.D := ⟨L, ch, hch.1⟩
  have hQ : ∀ k ≤ I.flag.length, A0.Invariant (QL I.field I.D I.flag k) := by
    intro k hk g x hx
    rw [← Qj_eq_QL] at hx ⊢
    exact V.invariant L hL g k hk ⟨x, hx, by rw [Matrix.toLin'_apply]⟩
  have hle : ∀ k < I.flag.length, QL I.field I.D I.flag k ≤ QL I.field I.D I.flag (k + 1) := by
    intro k hk
    rw [← Qj_eq_QL, ← Qj_eq_QL]
    exact (V.chain k hk).le
  have htop : QL I.field I.D I.flag I.flag.length = ⊤ := by
    rw [← Qj_eq_QL]; exact V.top
  have hcap : ∀ k < I.flag.length, I.field.p ^ ((cplL I.field I.D (I.flag.getD k [])
      (wsOf I.flag k)).length * I.field.deg) ≤ I.budget := by
    intro k hk
    have h1 := length_cplL_add hF I.D (I.flag.getD k []) (wsOf I.flag k)
    have h2 := V.dims k hk
    rw [Qj_eq_QL, Qj_eq_QL] at h2
    have h3 : spanVecs I.field.dec I.D (I.flag.getD k []) ⊔ spanVecs I.field.dec I.D (wsOf I.flag k)
        = QL I.field I.D I.flag (k + 1) := by
      rw [sup_eq_left.2 (by rw [← wsOf_succ]; exact hle k hk), QL, wsOf_succ]
    rw [h3, show spanVecs I.field.dec I.D (wsOf I.flag k) = QL I.field I.D I.flag k from rfl] at h1
    have hlen : (cplL I.field I.D (I.flag.getD k []) (wsOf I.flag k)).length ≤ I.d := by omega
    refine le_trans (Nat.pow_le_pow_right hF.p_pos ?_) V.budget
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left _ hlen
  have hgen : ∀ (k : ℕ) (hk : k < I.gens.length),
      A0.mat ⟨decPerm I.m I.gens[k], decPerm_mem_genGroup V.perms hk⟩ =
        affMat (decMat I.field.dec I.D I.D (I.Lmat.getD k []))
          (decVec I.field.dec I.D (I.c.getD k [])) := by
    intro k hk
    have hσ := GroupIso.GroupIsoSec.SmallSubsetAlg.permRep_decPerm (V.perms _ (List.getElem_mem hk))
    have h1 := hL k hk _ hσ
    have h2 := hch.2 k hk _ hσ
    have e1 : (I.Lmat.map (decMat I.field.dec I.D I.D)).getD k 1 =
        decMat I.field.dec I.D I.D (I.Lmat.getD k []) := by
      rw [List.getD_eq_getElem _ _ (by simp [V.Lmat_len, hk]), List.getElem_map,
        List.getD_eq_getElem _ _ (by simp [V.Lmat_len, hk])]
    rw [AffAct.mat_apply]
    exact congrArg₂ affMat (h1.trans e1) h2
  exact algT_spec hF V.perms A0 hgen hQ hle htop hcap htr hsg

end ATInst

/-- **`prop:affine-transporter-flag`**. Let `q` be a prime power and consider a
point affine transporter instance over `F_q` (`def:affine-transporter`), together with a chain
`0 = Q_0 < Q_1 < ⋯ < Q_r = Q` with `L_g(Q_j) = Q_j` for every `g ∈ H` and
`dim(Q_j/Q_{j-1}) ≤ d`. Then `Trans_{H,α}(u, v)` can be computed deterministically in time
`q^{O(d)} poly(ℓ)`.

The algorithm is `Alg.algT` (`MTC/Alg/`), run with the cited permutation-group algorithms
`Cited.sims71_transporter` (the orbit search on each layer, with its straight-line program) and
`Cited.sims71_succinctGens`. -/
theorem prop_affine_transporter_flag : ∃ alg : ATInst → TransOut,
    ComputableInPolyTime alg ATInst.enc QTMTInst.encOut ∧
      ∀ x : ATInst, x.ValidFq → x.SpecFq (alg x) := by
  obtain ⟨trA, htrPT, htrS⟩ := Cited.sims71_transporter
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  let tr : Alg.TrPAlg := fun p => trA (⟨p.1.1, p.1.2⟩, p.2.1, p.2.2)
  let sg : Alg.SgPAlg := fun p => sgA ⟨p.1, p.2⟩
  have hmkTr : ComputableInPolyTime (fun p : (ℕ × List (List ℕ)) × ℕ × ℕ =>
      ((⟨p.1.1, p.1.2⟩ : PermGrp), p.2.1, p.2.2)) Alg.encTrPIn
      (encPair PermGrp.enc (encPair encUnary encUnary)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have htr : ComputableInPolyTime tr Alg.encTrPIn Alg.encTrPOut := htrPT.comp hmkTr
  have hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary) :=
    hsgPT.comp hmkSg
  have htrSpec : Alg.TrPSpec tr := fun n gs u v hu hv hgs => htrS ⟨n, gs⟩ u v hu hv hgs
  have hsgSpec : GroupIso.GroupIsoSec.SmallSubsetAlg.SgSpec sg := fun n gs hgs =>
    hsgS ⟨n, gs⟩ hgs
  have htup : ComputableInPolyTime ATInst.equivTuple ATInst.enc Alg.encATTup :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ⟨fun I => Alg.algT tr sg (ATInst.equivTuple I), (Alg.algT_polyTime htr hsg).comp htup,
    fun I hI => ATInst.algT_specFq htrSpec hsgSpec hI⟩

end GroupIso.MTC
