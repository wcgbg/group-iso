import GroupIso.Deg2.F4Transp.InterEncSpec
import GroupIso.Deg2.F4Transp.InterEncPT
import GroupIso.Deg2.Problem

/-!
# `transport:intersection` for images of originally encoded groups

`transport:intersection`, proof of `transport:intersection`. This file proves the clauses of
the theorem that `GroupIso.Deg2.transport_intersection` does not state: clause (ii) with original
comparison representations in the original-group encoding, and "When the displayed groups are
images of originally encoded groups, the algorithm also computes the full kernels and lifts of the
comparison actions" (`transport:intersection`), following `transport:intersection`.

* `coreE_spec`: the core computation (`thm:deg2` on `qInstE`, read back by `coreConv`) meets
  `CoreSpec`.
* `ker1I_valid`, `ker2I_valid`, `preim_ker1`, `preim_ker2`, `kerL1_spec`, `kerL2_spec`: the full
  kernels `ker φ₁` and `ker φ₂` are the projections of the full preimages for the instances with
  `H₂ = 1` and `H₁ = 1`.
* `GroupIso.Deg2.transport_intersection_enc`: the theorem.
-/

namespace GroupIso.F4Transp

open GroupIso.Deg2 GroupIso.W4DMisc

variable {I : IntersectEncInst}

theorem ker1I_valid (hv : I.Valid) : (ker1I I).Valid where
  field := hv.field
  perms1 := hv.perms1
  perms2 := fun l hl => by simp [ker1I] at hl
  len1 := hv.len1
  len2 := rfl
  wf := fun A hA => hv.wf A (by
    simp only [ker1I, List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hA
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto)
  hom1 := hv.hom1
  hom2 := ⟨1, fun j hj => by simp [ker1I] at hj⟩
  budget := hv.budget

theorem ker2I_valid (hv : I.Valid) : (ker2I I).Valid where
  field := hv.field
  perms1 := fun l hl => by simp [ker2I] at hl
  perms2 := hv.perms2
  len1 := rfl
  len2 := hv.len2
  wf := fun A hA => hv.wf A (by
    simp only [ker2I, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hA
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto)
  hom1 := ⟨1, fun j hj => by simp [ker2I] at hj⟩
  hom2 := hv.hom2
  budget := hv.budget

variable {deg2 : QTMTInst → TransOut}
  (hdeg2 : ∀ J : QTMTInst, def_QTMT_deg2 J → J.SpecFp (deg2 J))
include hdeg2

/-- **The core computation is correct** (`transport:intersection`). -/
theorem coreE_spec (hv : I.Valid) {φ₁ : I.H1 →* GL (Fin I.n) I.field.K}
    {φ₂ : I.H2 →* GL (Fin I.n) I.field.K} (h₁ : I.CompOK I.m1 I.gens1 I.comp1 φ₁)
    (h₂ : I.CompOK I.m2 I.gens2 I.comp2 φ₂) :
    have := Fact.mk hv.field.prime
    CoreSpec I φ₁ φ₂ (uGL (dispI_valid hv)) (vGL (dispI_valid hv)) (coreE deg2 I) := by
  have := Fact.mk hv.field.prime
  exact coreConv_spec hv h₁ h₂ _ (hdeg2 _ (qInstE_valid hv) (rhoE hv h₁ h₂)
    (rhoE_repOK hv h₁ h₂) _ (zeroE_cocycle _))

omit hdeg2 in
/-- With `H₂ = 1`, the full preimage projects onto `ker φ₁`. -/
theorem preim_ker1 (J : IntersectEncInst) (φ₁ : J.H1 →* GL (Fin J.n) J.field.K)
    (φ₂ : J.H2 →* GL (Fin J.n) J.field.K) (h1 : φ₂ = 1) :
    (J.preim φ₁ φ₂).map (MonoidHom.fst _ _) = φ₁.ker.map J.H1.subtype := by
  subst h1
  ext σ
  simp only [IntersectEncInst.preim, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, rfl⟩
    refine ⟨a, ?_, rfl⟩
    have : φ₁ a = 1 := by simpa [mem_eqLocus_iff] using hab
    exact this
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(a.1, 1), ⟨(a, 1), by simp [mem_eqLocus_iff, ha], rfl⟩, rfl⟩

omit hdeg2 in
/-- With `H₁ = 1`, the full preimage projects onto `ker φ₂`. -/
theorem preim_ker2 (J : IntersectEncInst) (φ₁ : J.H1 →* GL (Fin J.n) J.field.K)
    (φ₂ : J.H2 →* GL (Fin J.n) J.field.K) (h1 : φ₁ = 1) :
    (J.preim φ₁ φ₂).map (MonoidHom.snd _ _) = φ₂.ker.map J.H2.subtype := by
  subst h1
  ext σ
  simp only [IntersectEncInst.preim, Subgroup.mem_map, MonoidHom.mem_ker]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, rfl⟩
    refine ⟨b, ?_, rfl⟩
    have : (1 : GL (Fin J.n) J.field.K) = φ₂ b := by simpa [mem_eqLocus_iff] using hab
    exact this.symm
  · rintro ⟨b, hb, rfl⟩
    exact ⟨(1, b.1), ⟨(1, b), by simp [mem_eqLocus_iff, hb], rfl⟩, rfl⟩

/-- **The full kernel of `φ₁`**: the first projections of the generators of the full preimage for
the instance with `H₂ = 1`. -/
theorem kerL1_spec (hv : I.Valid) {φ₁ : I.H1 →* GL (Fin I.n) I.field.K}
    (h₁ : I.CompOK I.m1 I.gens1 I.comp1 φ₁) :
    ∃ k1' : List (Equiv.Perm (Fin I.m1)), List.Forall₂ (PermRep I.m1)
      (kerL1 (coreE deg2 (ker1I I))) k1' ∧
      Subgroup.closure {g | g ∈ k1'} = φ₁.ker.map I.H1.subtype := by
  have hJ := ker1I_valid hv
  have h₂ : (ker1I I).CompOK (ker1I I).m2 (ker1I I).gens2 (ker1I I).comp2 1 :=
    fun j hj => by simp [ker1I] at hj
  have hc := coreE_spec hdeg2 hJ (φ₁ := φ₁) h₁ h₂
  rcases hco : coreE deg2 (ker1I I) with _ | ⟨h0, sg, w, gs⟩
  · rw [hco] at hc
    refine absurd ?_ (hc 1 1)
    erw [map_one φ₁, MonoidHom.one_apply, mul_one]
  · rw [hco] at hc
    obtain ⟨-, -, -, -, ⟨sg', hsg, hcl⟩, -⟩ := hc
    refine ⟨sg'.map Prod.fst, ?_, ?_⟩
    · show List.Forall₂ _ (sg.map Prod.fst) _
      simp only [List.forall₂_map_left_iff]
      exact List.forall₂_map_right_iff.2 (hsg.imp fun _ _ h => h.1)
    · show Subgroup.closure {g | g ∈ sg'.map (MonoidHom.fst _ _)} = _
      rw [closure_image, hcl]
      exact preim_ker1 (ker1I I) φ₁ 1 rfl

/-- **The full kernel of `φ₂`**: the second projections of the generators of the full preimage for
the instance with `H₁ = 1`. -/
theorem kerL2_spec (hv : I.Valid) {φ₂ : I.H2 →* GL (Fin I.n) I.field.K}
    (h₂ : I.CompOK I.m2 I.gens2 I.comp2 φ₂) :
    ∃ k2' : List (Equiv.Perm (Fin I.m2)), List.Forall₂ (PermRep I.m2)
      (kerL2 (coreE deg2 (ker2I I))) k2' ∧
      Subgroup.closure {g | g ∈ k2'} = φ₂.ker.map I.H2.subtype := by
  have hJ := ker2I_valid hv
  have h₁ : (ker2I I).CompOK (ker2I I).m1 (ker2I I).gens1 (ker2I I).comp1 1 :=
    fun j hj => by simp [ker2I] at hj
  have hc := coreE_spec hdeg2 hJ (φ₂ := φ₂) h₁ h₂
  rcases hco : coreE deg2 (ker2I I) with _ | ⟨h0, sg, w, gs⟩
  · rw [hco] at hc
    refine absurd ?_ (hc 1 1)
    erw [map_one φ₂, MonoidHom.one_apply, mul_one]
  · rw [hco] at hc
    obtain ⟨-, -, -, -, ⟨sg', hsg, hcl⟩, -⟩ := hc
    refine ⟨sg'.map Prod.snd, ?_, ?_⟩
    · show List.Forall₂ _ (sg.map Prod.snd) _
      simp only [List.forall₂_map_left_iff]
      exact List.forall₂_map_right_iff.2 (hsg.imp fun _ _ h => h.2)
    · show Subgroup.closure {g | g ∈ sg'.map (MonoidHom.snd _ _)} = _
      rw [closure_image, hcl]
      exact preim_ker2 (ker2I I) 1 φ₂ rfl

/-- **The algorithm is correct.** -/
theorem algE_spec (hv : I.Valid) : I.Spec (algE deg2 I) := by
  have := Fact.mk hv.field.prime
  have hu : ∀ u' : GL (Fin I.n) I.field.K, decMat I.field.dec I.n I.n I.u = u'.val →
      u' = uGL (dispI_valid hv) := fun u' h =>
    Units.ext (h.symm.trans (toGL_val (unitU (dispI_valid hv))).symm)
  have hvv : ∀ v' : GL (Fin I.n) I.field.K, decMat I.field.dec I.n I.n I.v = v'.val →
      v' = vGL (dispI_valid hv) := fun v' h =>
    Units.ext (h.symm.trans (toGL_val (unitVv (dispI_valid hv))).symm)
  unfold algE
  rcases hco : coreE deg2 I with _ | ⟨h0, sg, w, gs⟩
  · intro φ₁ φ₂ h₁ h₂ u v hu' hv' a b heq
    have hc := coreE_spec hdeg2 hv h₁ h₂
    rw [hco] at hc
    rw [hu u hu', hvv v hv'] at heq
    exact hc a b heq
  · intro φ₁ φ₂ h₁ h₂ u v hu' hv'
    have hc := coreE_spec hdeg2 hv h₁ h₂
    rw [hco] at hc
    rw [hu u hu', hvv v hv']
    obtain ⟨a, b, hrep, heq, hsg, hw, hgs⟩ := hc
    refine ⟨a, b, hrep, heq, fun x y => ?_, hsg, hw, hgs, kerL1_spec hdeg2 hv h₁,
      kerL2_spec hdeg2 hv h₂⟩
    rw [(transport_intersection_lifts φ₁ φ₂ (uGL (dispI_valid hv)) (vGL (dispI_valid hv))).1
      (a, b) heq (x, y)]
    rw [IntersectEncInst.preim, ← Subgroup.mem_map_iff_mem (f := I.H1.subtype.prodMap I.H2.subtype)
      (fun p q h => Prod.ext (Subtype.ext (congrArg Prod.fst h))
        (Subtype.ext (congrArg Prod.snd h)))]
    rfl

end GroupIso.F4Transp

namespace GroupIso.Deg2

open Turing.MultiTapeTM

/-- **`transport:intersection` for images of originally encoded groups** (`transport:intersection`,
clause (ii) and `transport:intersection`; proof of `transport:intersection`, in the original product encoding as in `transport:intersection`).
The input consists of a presented field `F_q`, `W = F_q^n`, two original groups
`H_i = ⟨S_i⟩ ≤ Sym(Ω_i)` in the original encoding (permutation-group form; `|Ω_i|` counts in the
input length), their comparison representations `φ_i : H_i → GL(W)` given by matrices on the
generators (the displayed groups are `G_i = φ_i(H_i)`), `u, v ∈ GL(W)`, and a unary budget
`≥ q^{2n}` (`IntersectEncInst.Valid`). In time `q^{O(n)} poly(ℓ, log q)` (polynomial through the
budget), the algorithm decides whether `uG₁ ∩ vG₂` is empty and otherwise returns
(`IntersectEncInst.Spec`):

* `h⁰ = (a, b) ∈ H₁ × H₂` with `u φ₁(a) = v φ₂(b)`, such that the complete transporter
  `{(h₁, h₂) ∈ H₁ × H₂ : u φ₁(h₁) = v φ₂(h₂)}` is `h⁰ S`;
* generators, in the original encoding, of the full preimage
  `S = {(h₁, h₂) ∈ H₁ × H₂ : φ₁(h₁) = φ₂(h₂)}` of the diagonal of `G₁ ∩ G₂` (the lifts of
  `G₁ ∩ G₂`, including all elements invisible in the displayed actions; by
  `transport_intersection_lifts`, `S ⊇ ker φ₁ × ker φ₂` and `φ₁(pr₁ S) = G₁ ∩ G₂`);
* `w = u φ₁(a)` and generators of `G₁ ∩ G₂`, so that `uG₁ ∩ vG₂ = w (G₁ ∩ G₂)`;
* generators of the full kernels `ker φ₁ ≤ H₁` and `ker φ₂ ≤ H₂`, in the original encoding.

Proved from `thm:deg2` (`GroupIso/Deg2/F4Transp/InterEnc*.lean`): the construction of `transport:intersection` for `H₁ × H₂`, acting on the vectors of `W ⊕ W` through `diag(φ₁, φ₂)` and on `Ω₁ ⊔ Ω₂`,
the answer projected at the end; the kernels are the full preimages for `H₂ = 1` and `H₁ = 1`.
Matrix coordinates of the original encoding (`a = 0`) reduce to the permutation-group form within
the budget as in `F1Deg2.enc_of_perm_Fp` (`prelim:matrix-to-permutation`). -/
theorem transport_intersection_enc : ∃ alg : IntersectEncInst → IntersectEncInst.Out,
    ComputableInPolyTime alg IntersectEncInst.enc IntersectEncInst.encOut ∧
      ∀ I : IntersectEncInst, I.Valid → I.Spec (alg I) := by
  obtain ⟨deg2, hpt, hspec⟩ := thm_deg2
  exact ⟨F4Transp.algE deg2, F4Transp.algE_polyTime hpt,
    fun I hv => F4Transp.algE_spec hspec hv⟩

end GroupIso.Deg2
