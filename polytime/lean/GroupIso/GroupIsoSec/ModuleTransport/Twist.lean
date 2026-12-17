import GroupIso.GroupIsoSec.ModuleTransport.SLPList
import GroupIso.GroupIsoSec.ModuleTransport.IsoAlg
import GroupIso.Cited.Algorithmic.Sims71

/-!
# The twisted module `q ↦ θ'(β_g q)` on the generators of `Q`

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`: an intertwiner over `g ∈ Γ` is an
isomorphism from `M` to the twist of `M'` by `β_g`. The twist is computed on the generators `q_r`:

* `β_g` as an image list on `Q`: a straight-line program for `g` in the generators of `Γ`
  (`Cited.sims71_membership`), evaluated on the listed images `β(Γgens)` (`betaOf`);
* `θ'(x)` for `x ∈ Q`: a straight-line program for the left multiplication by `x` in the left
  multiplications by the generators of `Q` (`Cited.sims71_membership` again), evaluated on the
  matrices `θ'(q_r)` (`thetaAt`).

Both evaluations use `LOps.evalL`, with permutations (`permOps`) and matrices (`matOps`).
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Turing.MultiTapeTM ComputableInPolyTime GroupIso.CayleyTable

/-! ### The two instances of list-level group operations -/

/-- Permutations of `Fin m` as image lists, with entries reduced below `m`. -/
def permOps : LOps ℕ (List ℕ) where
  one m := List.range m
  norm m σ := (List.range m).map fun i => σ.getD i 0 % max m 1
  mul := CohomAlg.permMul
  inv := CohomAlg.permInv

/-- Invertible `a × a` matrices over `F_p` (parameter `(p, a)`), in normal form. -/
def matOps : LOps (ℕ × ℕ) FMat where
  one pa := idMatL pa.2
  norm pa X := matAddF pa.1 pa.2 X (zeroMatL pa.2)
  mul pa := matMulF pa.1 pa.2
  inv pa := invL pa.1 pa.2

section Spec

variable {m : ℕ}

theorem permRep_norm {l : List ℕ} {σ : Equiv.Perm (Fin m)} (h : PermRep m l σ) :
    PermRep m (permOps.norm m l) σ := by
  refine ⟨by simp [permOps], fun i => ?_⟩
  simp only [permOps]
  rw [getD_map_range _ _ _ i.2, h.2 i, Nat.mod_eq_of_lt (by have := (σ i).2; omega)]

/-- **Permutation evaluation.** -/
theorem permOps_evalL_spec {gens : List (List ℕ)} {gs : List (Equiv.Perm (Fin m))}
    (hg : List.Forall₂ (PermRep m) gens gs) (P : SLP) :
    List.Forall₂ (PermRep m) (permOps.evalL m gens P) (P.eval gs) :=
  permOps.evalL_spec (par := m) (permRep_range m) (fun _ _ h => permRep_norm h)
    (fun _ _ _ _ h h' => CohomAlg.permRep_permMul h h') (fun _ _ h => CohomAlg.permRep_permInv h)
    hg P

variable {p : ℕ} [Fact p.Prime] {a : ℕ}

/-- **Matrix evaluation.** If the listed matrices decode to `ψ` of the generators, the outputs
decode to `ψ` of the outputs. -/
theorem matOps_evalL_spec {G : Type*} [Group G] (ψ : G →* Matrix (Fin a) (Fin a) (ZMod p))
    {gens : List FMat} {gs : List G}
    (hg : List.Forall₂ (fun X g => decMat (decFp p) a a X = ψ g) gens gs) (P : SLP) :
    List.Forall₂ (fun X g => decMat (decFp p) a a X = ψ g) (matOps.evalL (p, a) gens P)
      (P.eval gs) := by
  refine matOps.evalL_spec (par := (p, a)) ?_ ?_ ?_ ?_ hg P
  · show decMat (decFp p) a a (idMatL a) = ψ 1
    rw [idMatL_dec, map_one]
  · intro X g h
    show decMat (decFp p) a a (matAddF p a X (zeroMatL a)) = ψ g
    rw [matAddF_dec, zeroMatL_dec, add_zero, h]
  · intro X Y g g' h h'
    show decMat (decFp p) a a (matMulF p a X Y) = ψ (g * g')
    rw [matMulF_dec, h, h', map_mul]
  · intro X g h
    show decMat (decFp p) a a (invL p a X) = ψ g⁻¹
    have hu : IsUnit (decMat (decFp p) a a X) := by
      rw [h]
      exact ⟨⟨ψ g, ψ g⁻¹, by rw [← map_mul, mul_inv_cancel, map_one],
        by rw [← map_mul, inv_mul_cancel, map_one]⟩, rfl⟩
    rw [(invL_dec a X hu).1, h]
    exact Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])

end Spec

section PolyTime

theorem permOps_evalL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × List (List ℕ)) × SLP => permOps.evalL x.1.1 x.1.2 x.2)
    (encPair (encPair encUnary (encList encPermL)) SLP.enc) (encList encPermL) := by
  refine permOps.evalL_polyTime (encP := encUnary) (encA := encPermL)
    (bound := fun m => m * (2 * m + 1)) (by unfold permOps; polytime)
    (by unfold permOps; polytime) ?_ ?_ ?_ ?_
  · exact CohomAlg.permMul_polyTime
  · exact CohomAlg.permInv_polyTime
  · intro m σ
    refine (length_encList_le encUnary _ (b := m) fun x hx => ?_).trans (by simp [permOps])
    simp only [permOps, List.mem_map, List.mem_range] at hx
    obtain ⟨i, -, rfl⟩ := hx
    simp only [encUnary_apply, List.length_replicate]
    have := Nat.mod_lt (σ.getD i 0) (by omega : 0 < max m 1)
    omega
  · exact PolyBounded.mono (PolyBounded.self.mul (((PolyBounded.const 2).mul PolyBounded.self).add
      (PolyBounded.const 1))) fun m => by simp

theorem matOps_evalL_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ) × List FMat) × SLP => matOps.evalL x.1.1 x.1.2 x.2)
    (encPair (encPair (encPair encUnary encUnary) (encList encFMat)) SLP.enc)
    (encList encFMat) := by
  have hz : ComputableInPolyTime (fun q : (ℕ × ℕ) × FMat => matAddF q.1.1 q.1.2 q.2 (zeroMatL q.1.2))
      (encPair (encPair encUnary encUnary) encFMat) encFMat := by
    unfold zeroMatL
    polytime
  refine matOps.evalL_polyTime (encP := encPair encUnary encUnary) (encA := encFMat)
    (bound := fun pa => cleanMatSize pa.1 pa.2) (by unfold matOps; polytime)
    (by unfold matOps; exact hz) (by unfold matOps; polytime) ?_ ?_ ?_
  · have := invL_polyTime
    unfold matOps
    polytime
  · intro pa X
    exact length_matAddF_le _ _ _ _
  · have hp : PolyBounded (fun pa : ℕ × ℕ => (encPair encUnary encUnary pa).length) fun pa => pa.1 :=
      PolyBounded.mono PolyBounded.self fun pa => by simp; omega
    have ha : PolyBounded (fun pa : ℕ × ℕ => (encPair encUnary encUnary pa).length) fun pa => pa.2 :=
      PolyBounded.mono PolyBounded.self fun pa => by simp
    unfold cleanMatSize
    exact ha.mul (((PolyBounded.const 2).mul (ha.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1))).add (PolyBounded.const 1)))).add
      (PolyBounded.const 1))

end PolyTime

/-! ### The algorithm -/

section Alg

variable (memb : PermGrp × List ℕ → Option SLP)

/-- The program of a membership answer. -/
def slpOf (G : PermGrp) (σ : List ℕ) : SLP := (memb (G, σ)).getD ⟨[], []⟩

/-- The left multiplications by the generators of `Q`, as image lists (rows of the table). -/
def regGens (Q : CayleyTable) (qgens : List ℕ) : List (List ℕ) := qgens.map fun q => Q.getD q []

/-- `β_g` as an image list on `Q`, `n = |Q|`. -/
def betaOf (n m : ℕ) (Γgens βgens : List (List ℕ)) (g : List ℕ) : List ℕ :=
  (permOps.evalL n βgens (slpOf memb ⟨m, Γgens⟩ g)).headD []

/-- `θ'(x)` for an element `x` of `Q`. -/
def thetaAt (p a : ℕ) (Q : CayleyTable) (qgens : List ℕ) (θ' : List FMat) (x : ℕ) : FMat :=
  (matOps.evalL (p, a) θ' (slpOf memb ⟨Q.length, regGens Q qgens⟩ (Q.getD x []))).headD []

/-- **The twisted module** on the generators: `θ'(β_g q_r)` for each generator `q_r`. -/
def twistL (I : ModuleCompatInst) (g : List ℕ) : List FMat :=
  (List.range I.base.qgens.length).map fun r =>
    thetaAt memb I.base.p I.a I.base.Q I.base.qgens I.θ'
      ((betaOf memb I.base.Q.length I.base.m I.base.Γgens I.base.βgens g).getD
        (I.base.qgens.getD r 0) 0)

/-- The same, on the tuple form. -/
def twistT (t : ModuleCompatInst.Tuple) (g : List ℕ) : List FMat :=
  (List.range t.1.2.2.1.length).map fun r =>
    thetaAt memb t.1.1 t.2.1 t.1.2.1 t.1.2.2.1 t.2.2.2.1
      ((betaOf memb t.1.2.1.length t.1.2.2.2.1 t.1.2.2.2.2.1 t.1.2.2.2.2.2 g).getD
        (t.1.2.2.1.getD r 0) 0)

variable {memb} (hmemb : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
include hmemb

theorem slpOf_polyTime' {γ : Type} {enc : γ ↪ List Bool} {G : γ → PermGrp} {σ : γ → List ℕ}
    (hG : ComputableInPolyTime G enc PermGrp.enc) (hσ : ComputableInPolyTime σ enc encPermL) :
    ComputableInPolyTime (fun x => slpOf memb (G x) (σ x)) enc SLP.enc :=
  optionGetDWithInput (hmemb.comp (g := fun x => (G x, σ x)) (hG.prod hσ)) (const _)

/-- The parameters of `thetaAt`: `(p, a, Q, qgens, θ')`. -/
abbrev encTP' : ℕ × ℕ × CayleyTable × List ℕ × List FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encTable (encPair (encList encUnary)
    (encList encFMat))))

omit hmemb in
theorem permGrp_mk_polyTime' : ComputableInPolyTime
    (fun x : ℕ × List (List ℕ) => (⟨x.1, x.2⟩ : PermGrp)) (encPair encUnary encPermLs)
    PermGrp.enc :=
  ComputableInPolyTime.of_eq fun _ => rfl

omit hmemb in
theorem regGens_polyTime : ComputableInPolyTime (fun x : CayleyTable × List ℕ => regGens x.1 x.2)
    (encPair encTable (encList encUnary)) encPermLs := by
  unfold regGens
  exact mapWith (encA := encUnary) (encB := encPermL)
    (f := fun q : CayleyTable × ℕ => q.1.getD q.2 []) (par := fun x : CayleyTable × List ℕ => x.1)
    (list := fun x => x.2) (listGetDWithInput (by polytime) (by polytime) []) (by polytime)
    (by polytime)

theorem thetaAt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × CayleyTable × List ℕ × List FMat) × ℕ =>
      thetaAt memb x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encTP' encUnary) encFMat := by
  let E := encPair encTP' encUnary
  have hlen : ComputableInPolyTime (fun y : (ℕ × ℕ × CayleyTable × List ℕ × List FMat) × ℕ =>
      y.1.2.2.1.length) E encUnary := by
    polytime
  have hQq : ComputableInPolyTime (fun y : (ℕ × ℕ × CayleyTable × List ℕ × List FMat) × ℕ =>
      (y.1.2.2.1, y.1.2.2.2.1)) E (encPair encTable (encList encUnary)) := by
    polytime
  have hG : ComputableInPolyTime (fun y : (ℕ × ℕ × CayleyTable × List ℕ × List FMat) × ℕ =>
      (⟨y.1.2.2.1.length, regGens y.1.2.2.1 y.1.2.2.2.1⟩ : PermGrp)) E PermGrp.enc :=
    permGrp_mk_polyTime'.comp (g := fun y : (ℕ × ℕ × CayleyTable × List ℕ × List FMat) × ℕ =>
      (y.1.2.2.1.length, regGens y.1.2.2.1 y.1.2.2.2.1))
      (hlen.prod (regGens_polyTime.comp (g := fun y : (ℕ × ℕ × CayleyTable × List ℕ ×
        List FMat) × ℕ => (y.1.2.2.1, y.1.2.2.2.1)) hQq))
  have hσ : ComputableInPolyTime (fun y : (ℕ × ℕ × CayleyTable × List ℕ × List FMat) × ℕ =>
      y.1.2.2.1.getD y.2 []) E encPermL :=
    listGetDWithInput (by polytime) (by polytime) []
  have hS := slpOf_polyTime' hmemb hG hσ
  have hpa : ComputableInPolyTime (fun y : (ℕ × ℕ × CayleyTable × List ℕ × List FMat) × ℕ =>
      ((y.1.1, y.1.2.1), y.1.2.2.2.2)) E (encPair (encPair encUnary encUnary) (encList encFMat)) := by
    polytime
  have hEv := matOps_evalL_polyTime.comp (g := fun y : (ℕ × ℕ × CayleyTable × List ℕ × List FMat) ×
      ℕ => (((y.1.1, y.1.2.1), y.1.2.2.2.2), slpOf memb ⟨y.1.2.2.1.length,
        regGens y.1.2.2.1 y.1.2.2.2.1⟩ (y.1.2.2.1.getD y.2 []))) (hpa.prod hS)
  unfold thetaAt
  exact (ComputableInPolyTime.headD (encA := encFMat) (encL := encList encFMat) []).comp hEv

/-- The parameters of `betaOf`: `(n, m, Γgens, βgens, g)`. -/
abbrev encBP : ℕ × ℕ × List (List ℕ) × List (List ℕ) × List ℕ ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encPermLs (encPair encPermLs encPermL)))

theorem betaOf_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × List (List ℕ) × List (List ℕ) × List ℕ =>
      betaOf memb x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) encBP encPermL := by
  have hmg : ComputableInPolyTime (fun x : ℕ × ℕ × List (List ℕ) × List (List ℕ) × List ℕ =>
      (x.2.1, x.2.2.1)) encBP (encPair encUnary encPermLs) := by
    polytime
  have hG := permGrp_mk_polyTime'.comp (g := fun x : ℕ × ℕ × List (List ℕ) × List (List ℕ) ×
    List ℕ => (x.2.1, x.2.2.1)) hmg
  have hg : ComputableInPolyTime (fun x : ℕ × ℕ × List (List ℕ) × List (List ℕ) × List ℕ =>
      x.2.2.2.2) encBP encPermL := by
    polytime
  have hS := slpOf_polyTime' hmemb hG hg
  have hnb : ComputableInPolyTime (fun x : ℕ × ℕ × List (List ℕ) × List (List ℕ) × List ℕ =>
      (x.1, x.2.2.2.1)) encBP (encPair encUnary (encList encPermL)) := by
    polytime
  have hEv := permOps_evalL_polyTime.comp (g := fun x : ℕ × ℕ × List (List ℕ) × List (List ℕ) ×
    List ℕ => ((x.1, x.2.2.2.1), slpOf memb ⟨x.2.1, x.2.2.1⟩ x.2.2.2.2)) (hnb.prod hS)
  unfold betaOf
  exact (ComputableInPolyTime.headD (encA := encPermL) (encL := encList encPermL) []).comp hEv

theorem twistT_polyTime : ComputableInPolyTime
    (fun y : ModuleCompatInst.Tuple × List ℕ => twistT memb y.1 y.2)
    (encPair encMCT encPermL) (encList encFMat) := by
  let E := encPair encMCT encPermL
  have hb : ComputableInPolyTime (fun y : ModuleCompatInst.Tuple × List ℕ =>
      (y.1.1.2.1.length, y.1.1.2.2.2.1, y.1.1.2.2.2.2.1, y.1.1.2.2.2.2.2, y.2)) E encBP := by
    polytime
  have hβ := (betaOf_polyTime hmemb).comp (g := fun y : ModuleCompatInst.Tuple × List ℕ =>
    (y.1.1.2.1.length, y.1.1.2.2.2.1, y.1.1.2.2.2.2.1, y.1.1.2.2.2.2.2, y.2)) hb
  have htp : ComputableInPolyTime (fun y : ModuleCompatInst.Tuple × List ℕ =>
      (y.1.1.1, y.1.2.1, y.1.1.2.1, y.1.1.2.2.1, y.1.2.2.2.1)) E encTP' := by
    polytime
  have hpar := htp.prod hβ
  have hf : ComputableInPolyTime (fun q : ((ℕ × ℕ × CayleyTable × List ℕ × List FMat) × List ℕ) × ℕ =>
      thetaAt memb q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2
        (q.1.2.getD (q.1.1.2.2.2.1.getD q.2 0) 0))
      (encPair (encPair encTP' encPermL) encUnary) encFMat := by
    have hi : ComputableInPolyTime (fun q : ((ℕ × ℕ × CayleyTable × List ℕ × List FMat) ×
        List ℕ) × ℕ => q.1.2.getD (q.1.1.2.2.2.1.getD q.2 0) 0)
        (encPair (encPair encTP' encPermL) encUnary) encUnary :=
      listGetDWithInput (by polytime) (listGetDWithInput (by polytime) (by polytime) 0) 0
    exact (thetaAt_polyTime hmemb).comp (g := fun q : ((ℕ × ℕ × CayleyTable × List ℕ × List FMat) ×
      List ℕ) × ℕ => (q.1.1, q.1.2.getD (q.1.1.2.2.2.1.getD q.2 0) 0))
      ((by polytime : ComputableInPolyTime (fun q : ((ℕ × ℕ × CayleyTable × List ℕ × List FMat) ×
        List ℕ) × ℕ => q.1.1) (encPair (encPair encTP' encPermL) encUnary) encTP').prod hi)
  have hlist : ComputableInPolyTime (fun y : ModuleCompatInst.Tuple × List ℕ =>
      List.range y.1.1.2.2.1.length) E (encList encUnary) := by
    polytime
  have hm := mapWith (encA := encUnary) (encB := encFMat) (encP := encPair encTP' encPermL)
    (f := fun q : ((ℕ × ℕ × CayleyTable × List ℕ × List FMat) × List ℕ) × ℕ =>
      thetaAt memb q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2.1 q.1.1.2.2.2.2
        (q.1.2.getD (q.1.1.2.2.2.1.getD q.2 0) 0))
    (par := fun y : ModuleCompatInst.Tuple × List ℕ =>
      ((y.1.1.1, y.1.2.1, y.1.1.2.1, y.1.1.2.2.1, y.1.2.2.2.1),
        betaOf memb y.1.1.2.1.length y.1.1.2.2.2.1 y.1.1.2.2.2.2.1 y.1.1.2.2.2.2.2 y.2))
    (list := fun y : ModuleCompatInst.Tuple × List ℕ => List.range y.1.1.2.2.1.length) hf hpar hlist
  exact hm

end Alg

/-! ### Correctness -/

section Correct

theorem eval_eq_of_map {H K : Type*} [Group H] [Group K] (f : H →* K) (hf : Function.Injective f)
    {hs : List H} {P : SLP} {x : H} (h : P.eval (hs.map f) = [f x]) : P.eval hs = [x] := by
  rw [SLP.eval_map] at h
  rcases hl : P.eval hs with _ | ⟨y, _ | ⟨z, l⟩⟩ <;> rw [hl] at h <;> simp at h
  rw [hf h]

variable {memb : PermGrp × List ℕ → Option SLP}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
include hmemb

/-- For an element of the group, the program of the membership answer computes it. -/
theorem slpOf_eval {G : PermGrp} (hG : G.Valid) {σl : List ℕ} {σ : Equiv.Perm (Fin G.m)}
    (hσ : PermRep G.m σl σ) (hmem : σ ∈ G.G) :
    (slpOf memb G σl).eval (G.gens.map (decPerm G.m)) = [σ] := by
  have h := hmemb G σl hG ⟨σ, hσ⟩
  unfold slpOf
  cases hm : memb (G, σl) with
  | none =>
    rw [hm] at h
    exact absurd (by rw [decPerm_eq hσ]; exact hmem) h
  | some P =>
    rw [hm] at h
    obtain ⟨-, hs, hrep, heval⟩ := h
    simp only [Option.getD_some]
    rw [heval]
    cases hrep with
    | cons h1 h2 =>
      cases h2
      rw [PermRep.unique h1 hσ]

omit hmemb in
theorem forall₂_singleton_right {α β : Type*} {R : α → β → Prop} {l : List α} {b : β}
    (h : List.Forall₂ R l [b]) : ∃ x, l = [x] ∧ R x b := by
  rw [List.forall₂_cons_right_iff] at h
  obtain ⟨x, l', hx, hl', rfl⟩ := h
  rw [List.forall₂_nil_right_iff] at hl'
  exact ⟨x, by rw [hl'], hx⟩

/-- **`θ'` on any element of `Q`.** -/
theorem thetaAt_spec {A : ActedTable} (hQ : IsGroupTable A.Q) (hgens : A.QGensOK hQ)
    [Fact A.p.Prime] {a : ℕ} {θ'L : List FMat} (hlen : θ'L.length = A.qgens.length)
    {θ' : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hθ' : A.QHomOK hQ (θ'L.map (decMat (decFp A.p) a a)) θ') (x : TableGroup A.Q) :
    decMat (decFp A.p) a a (thetaAt memb A.p a A.Q A.qgens θ'L x.1) = θ' x := by
  let := hQ.group
  let lam := MulAction.toPermHom (TableGroup A.Q) (TableGroup A.Q)
  have hrow : ∀ y : TableGroup A.Q, PermRep A.Q.length (A.Q.getD y.1 []) (lam y) := by
    intro y
    have hy : A.Q.getD y.1 [] = A.Q[y.1]'y.2 := List.getD_eq_getElem _ _ y.2
    have hr := hQ.rows (A.Q[y.1]'y.2) (List.getElem_mem y.2)
    exact ⟨by rw [hy]; exact hr.1, fun i => rfl⟩
  let qs : List (TableGroup A.Q) :=
    A.qgens.map fun q => if h : q < A.Q.length then (⟨q, h⟩ : TableGroup A.Q) else 1
  have hqs : (regGens A.Q A.qgens).map (decPerm A.Q.length) = qs.map lam := by
    rw [regGens, List.map_map, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    have hqn := hgens.1 q hq
    simp only [Function.comp_apply, hqn, ↓reduceDIte]
    exact decPerm_eq (hrow ⟨q, hqn⟩)
  have hvalid : (⟨A.Q.length, regGens A.Q A.qgens⟩ : PermGrp).Valid := fun l hl => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
    exact ⟨_, hrow ⟨q, hgens.1 q hq⟩⟩
  have hmem : lam x ∈ (⟨A.Q.length, regGens A.Q A.qgens⟩ : PermGrp).G := by
    show lam x ∈ genGroup A.Q.length (regGens A.Q A.qgens)
    rw [genGroup_eq_closure_decPerm hvalid, hqs]
    have h1 : lam x ∈ (Subgroup.closure {y : TableGroup A.Q | y.1 ∈ A.qgens}).map lam := by
      rw [hgens.2]
      exact ⟨x, Subgroup.mem_top x, rfl⟩
    rw [MonoidHom.map_closure] at h1
    refine Subgroup.closure_mono ?_ h1
    rintro _ ⟨y, hy, rfl⟩
    have hy2 : y.1 < A.Q.length := y.2
    exact List.mem_map.2 ⟨y, List.mem_map.2 ⟨y.1, hy, by simp only [hy2, ↓reduceDIte]; rfl⟩, rfl⟩
  have hP := slpOf_eval hmemb hvalid (hrow x) hmem
  have hlam : Function.Injective lam := fun y z h => by
    have := congrArg (fun τ : Equiv.Perm (TableGroup A.Q) => τ 1) h
    simpa only [lam, MulAction.toPermHom_apply, MulAction.toPerm_apply, smul_eq_mul,
      mul_one] using this
  rw [show (⟨A.Q.length, regGens A.Q A.qgens⟩ : PermGrp).gens = regGens A.Q A.qgens from rfl,
    hqs] at hP
  have hPq := eval_eq_of_map lam hlam hP
  have hg : List.Forall₂ (fun X q => decMat (decFp A.p) a a X = θ' q) θ'L qs := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [qs, hlen], fun r h1 h2 => ?_⟩
    simp only [List.get_eq_getElem]
    have hr : r < A.qgens.length := hlen ▸ h1
    have hqn := hgens.1 _ (List.getElem_mem hr)
    have := hθ' r hr hqn
    rw [List.getD_eq_getElem _ _ (by simp [hlen, hr]), List.getElem_map] at this
    simp only [qs, List.getElem_map, hqn, ↓reduceDIte]
    exact this.symm
  have hE := matOps_evalL_spec θ' hg (slpOf memb ⟨A.Q.length, regGens A.Q A.qgens⟩ (A.Q.getD x.1 []))
  rw [hPq] at hE
  obtain ⟨X, hX, hXx⟩ := forall₂_singleton_right hE
  unfold thetaAt
  rw [hX, List.headD_cons]
  exact hXx

/-- **`β_g` as an image list.** -/
theorem betaOf_spec {A : ActedTable} (hA : A.Valid) (hQ : IsGroupTable A.Q)
    {β : A.Γ →* TableAut hQ} (hβ : A.BetaOK hQ β) {g : List ℕ} {σ : Equiv.Perm (Fin A.m)}
    (hσ : PermRep A.m g σ) (hg : σ ∈ A.Γ) :
    PermRep A.Q.length (betaOf memb A.Q.length A.m A.Γgens A.βgens g)
      (letI := hQ.group; MulAut.toPerm (TableGroup A.Q) (β ⟨σ, hg⟩)) := by
  let := hQ.group
  have hP := slpOf_eval hmemb (G := ⟨A.m, A.Γgens⟩) hA.perms hσ hg
  have hmemΓ : ∀ l ∈ A.Γgens, decPerm A.m l ∈ A.Γ := fun l hl => by
    obtain ⟨τ, hτ⟩ := hA.perms l hl
    rw [decPerm_eq hτ]
    exact mem_genGroup_of_permRep hl hτ
  let γs : List A.Γ := A.Γgens.attach.map fun l => ⟨decPerm A.m l.1, hmemΓ l.1 l.2⟩
  have hγ : γs.map A.Γ.subtype = A.Γgens.map (decPerm A.m) := by
    simp [γs]
  have hPΓ : (slpOf memb ⟨A.m, A.Γgens⟩ g).eval γs = [⟨σ, hg⟩] :=
    eval_eq_of_map A.Γ.subtype Subtype.val_injective (by rw [hγ]; exact hP)
  let φ : A.Γ →* Equiv.Perm (Fin A.Q.length) := (MulAut.toPerm (TableGroup A.Q)).comp β
  have hβg : List.Forall₂ (PermRep A.Q.length) A.βgens (γs.map φ) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [γs, hA.beta_len], fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem]
    have hi : i < A.Γgens.length := hA.beta_len ▸ h1
    obtain ⟨τ, hτ⟩ := hA.perms _ (List.getElem_mem hi)
    have hrep := hβ i hi τ hτ
    have hγi : γs[i]'(by simpa using h2) = ⟨τ, mem_genGroup_of_permRep (List.getElem_mem hi) hτ⟩ :=
      Subtype.ext (by simp [γs, decPerm_eq hτ])
    rw [List.getElem_map, hγi]
    rw [List.getD_eq_getElem _ _ h1] at hrep
    exact hrep
  have hE := permOps_evalL_spec hβg (slpOf memb ⟨A.m, A.Γgens⟩ g)
  rw [SLP.eval_map, hPΓ] at hE
  obtain ⟨X, hX, hXx⟩ := forall₂_singleton_right hE
  unfold betaOf
  rw [hX, List.headD_cons]
  exact hXx

/-- **Correctness of the twisted module.** -/
theorem twistL_spec (I : ModuleCompatInst) (g : List ℕ) (σ : Equiv.Perm (Fin I.base.m))
    (hI : I.Valid) (hσ : PermRep I.base.m g σ) (hg : σ ∈ I.base.Γ) (hQ : IsGroupTable I.base.Q)
    (θ' : letI := hQ.group; TableGroup I.base.Q →* Matrix (Fin I.a) (Fin I.a) (ZMod I.base.p))
    (β : I.base.Γ →* TableAut hQ)
    (hθ' : I.base.QHomOK hQ (I.θ'.map (decMat (decFp I.base.p) I.a I.a)) θ')
    (hβ : I.base.BetaOK hQ β) :
    (twistL memb I g).length = I.base.qgens.length ∧
      I.base.QHomOK hQ ((twistL memb I g).map (decMat (decFp I.base.p) I.a I.a))
        (letI := hQ.group; θ'.comp (β ⟨σ, hg⟩).toMonoidHom) := by
  let := hQ.group
  have := Fact.mk hI.base.prime
  have hB := betaOf_spec hmemb hI.base hQ hβ hσ hg
  refine ⟨by simp [twistL], fun r hr h => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp [twistL, hr]), List.getElem_map]
  simp only [twistL, List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hr]
  have e : (betaOf memb I.base.Q.length I.base.m I.base.Γgens I.base.βgens g).getD
      I.base.qgens[r] 0 = ((β ⟨σ, hg⟩) ⟨I.base.qgens[r], h⟩ : TableGroup I.base.Q).1 :=
    hB.2 ⟨_, h⟩
  rw [e, thetaAt_spec hmemb hQ hI.base.gens hI.theta_len.2 hθ']
  rfl

end Correct

end GroupIso.GroupIsoSec.ModAlg
