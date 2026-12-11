import GroupIso.ThreeTensor.Alg.Interface
import GroupIso.MTC.Alg.SLPEval
import GroupIso.MTC.Alg.Deg1Red

/-!
# The local step of the degree-3 transporter

The local step of the proof of `thm:deg3`, on a local call `J : LocInst`
with current space `Q = N/P`. It has three paragraphs in the paper; each is a named step here.

* The head ("Removing the translations of the action kernel", `thm:deg3`): centre
  the source, compute `E = c(R₀)` (`transport:translation-kernel`); if `Q/E = 0` return the
  complete answer; otherwise compute the radical `𝔯` of the enveloping algebra of `D` on
  `Q̄ = Q/E` (`struct:algebra`) and return `N_U`, the preimage in `N` of the kernel `U` of
  `π_M : Q → M = Q̄/𝔯Q̄`. Its specification is `HeadSpec`, with `HeadOK`: `P ≤ N_U < N`, `N_U` is
  `H`-invariant, `R₀` has zero translations modulo `N_U`, and `M = N/N_U` is a semisimple
  `Ĥ`-module. The step `deg3_head` is stated in `ThreeTensor/Alg2/Steps.lean` and reduced in
  `ThreeTensor/Alg2/Head.lean`.
* `deg3_cover_solve` ("Completing the equation on `M`", `tensor:completing-equation-m`): for one coset
  representative `a`, the complete transporter `{g ∈ Ĥ : α_{aκ(g)}(x) = y in M}` in the cover
  `Ĥ` (its specification is `CosetInst.CoverSpec`). It is stated in `ThreeTensor/Alg2/Steps.lean`
  and reduced in `ThreeTensor/Alg3/`, through `Alg3.head_cubic` (the detected cubic part when
  `D ≠ 1`), to the algorithmic sub-step `W3Cubic.cubic_detection` (`cubic:detection`); it also
  uses `Alg3.cubic_low_presentation_alg`
  (`cubic:low-presentation`, proved in `ThreeTensor/Alg4/`).

The other steps are proved or reduced in `ThreeTensor/Alg2/` and stated in
`ThreeTensor/Alg2/Steps.lean`:
`cover_image` (images under `κ : Ĥ → H` of listed elements, by straight-line programs),
`qtmt_fibre` (`transport:fiber`, used at `thm:deg3`: the remaining affine fibre on
`U = N_U/P` under the full stabilizer, in the caller's presentation), `deg3_coset_solve` (the
cover answer projected to `H_D`, adjoining the generators of `R₀`: `coverProj`, `coverProj_spec`,
`coverProj_polyTime`; `tensor:completing-equation-m`) and `deg3_local_step`.

The rest of the glue is proved here: `locAlg` combines the coset answers by `transport:union`
(`transOutSpec_combine`, with `trans_cosetClosed`), returns emptiness when the quotient
transporter is empty (`specFp_none_of_quot`), and otherwise the fibre
(`locAlg_spec`, `locAlg_polyTime`). `deg3_local_step` assembles a local step satisfying
`LocalStepOK` from any solvers for `cubic:pairing-transport` and `thm:deg2`.
-/

namespace GroupIso.ThreeTensor.Alg

open Turing.MultiTapeTM GroupIso Matrix ComputableInPolyTime

/-! ## Coset-closedness of quotient transporters -/

section Affine

variable {K : Type*} [CommRing K] {n : ℕ} {G : Type*} [Group G]

/-- The transporter of an affine action modulo an invariant subspace is closed under
`(a, b, d) ↦ a b⁻¹ d`: with `ψ_g(z) = L_g z + c_g`, a homomorphism `L`, `P` invariant and `c` a
cocycle modulo `P`, the maps `ψ_g` form an action on `K^n/P`. -/
theorem affTrans_cosetClosed (L : G → Matrix (Fin n) (Fin n) K) (hL1 : L 1 = 1)
    (hLm : ∀ g h, L (g * h) = L g * L h) (P : Submodule K (Fin n → K))
    (hP : ∀ g, ∀ v ∈ P, (L g).mulVec v ∈ P) (c : G → Fin n → K)
    (hc : ∀ g h, c (g * h) - (c g + (L g).mulVec (c h)) ∈ P) (x y : Fin n → K) (a b d : G)
    (ha : (L a).mulVec x + c a - y ∈ P) (hb : (L b).mulVec x + c b - y ∈ P)
    (hd : (L d).mulVec x + c d - y ∈ P) :
    (L (a * b⁻¹ * d)).mulVec x + c (a * b⁻¹ * d) - y ∈ P := by
  set ψ : G → (Fin n → K) → Fin n → K := fun g z => (L g).mulVec z + c g with hψ
  have h1 : ∀ g h z, ψ (g * h) z - ψ g (ψ h z) ∈ P := by
    intro g h z
    have e : ψ (g * h) z - ψ g (ψ h z) = c (g * h) - (c g + (L g).mulVec (c h)) := by
      simp only [hψ, hLm, ← mulVec_mulVec, mulVec_add]; abel
    rw [e]; exact hc g h
  have h2 : ∀ g z z', z - z' ∈ P → ψ g z - ψ g z' ∈ P := by
    intro g z z' hz
    have e : ψ g z - ψ g z' = (L g).mulVec (z - z') := by simp only [hψ, mulVec_sub]; abel
    rw [e]; exact hP g _ hz
  have h3 : c 1 ∈ P := by
    have := hc 1 1
    simp only [mul_one, hL1, one_mulVec, sub_add_cancel_left] at this
    simpa using P.neg_mem this
  have h4 : ∀ z, ψ 1 z - z ∈ P := by
    intro z; simpa [hψ, hL1] using h3
  -- `x ≡ ψ_{b⁻¹} y`
  have hx : ψ b⁻¹ y - x ∈ P := by
    have e : ψ b⁻¹ y - x = -(ψ b⁻¹ (ψ b x) - ψ b⁻¹ y) - (ψ (b⁻¹ * b) x - ψ b⁻¹ (ψ b x)) +
        (ψ (b⁻¹ * b) x - x) := by abel
    rw [e]
    refine P.add_mem (P.sub_mem (P.neg_mem (h2 _ _ _ hb)) (h1 _ _ _)) ?_
    rw [inv_mul_cancel]; exact h4 x
  have e : ψ (a * b⁻¹ * d) x - y = (ψ (a * b⁻¹ * d) x - ψ (a * b⁻¹) (ψ d x)) +
      (ψ (a * b⁻¹) (ψ d x) - ψ (a * b⁻¹) y) + (ψ (a * b⁻¹) y - ψ a (ψ b⁻¹ y)) +
      (ψ a (ψ b⁻¹ y) - ψ a x) + (ψ a x - y) := by abel
  show ψ (a * b⁻¹ * d) x - y ∈ P
  rw [e]
  exact P.add_mem (P.add_mem (P.add_mem (P.add_mem (h1 _ _ _) (h2 _ _ _ hd)) (h1 _ _ _))
    (h2 _ _ _ hx)) ha

end Affine

/-- The instance with the denominator `P` replaced by the span of `NU` (the comparison on
`N/N_U`). -/
def quotInst (I : QTMTInst) (NU : List FVec) : QTMTInst := { I with P := NU }

/-- The span `N_U` of a list of vectors of `Z`. -/
noncomputable def NUsp (I : QTMTInst) (NU : List FVec) :
    Submodule (ZMod I.field.p) (Fin I.D → ZMod I.field.p) :=
  spanVecs (decFp I.field.p) I.D NU

/-- **The transporter of a quotient tensor module instance is a coset**: for a representation
`ρ` and a translation lift `ĉ` that is a cocycle modulo the invariant subspace `P`,
`Trans_H(x + P, y + P)` is closed under `(a, b, c) ↦ a b⁻¹ c`. -/
theorem trans_cosetClosed (I : QTMTInst) (hp : I.field.p.Prime)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p))
    (hinv : ∀ h, (I.Psp (decFp I.field.p)).map (Matrix.toLin' (I.L ρ h)) ≤
      I.Psp (decFp I.field.p))
    (ch : I.H → Fin I.D → ZMod I.field.p)
    (hch : ∀ g h, ch (g * h) - (ch g + (I.L ρ g).mulVec (ch h)) ∈ I.Psp (decFp I.field.p)) :
    CosetClosed I.H (I.Trans (decFp I.field.p) ρ ch) := by
  have : Fact I.field.p.Prime := ⟨hp⟩
  have hL1 : I.L ρ 1 = 1 := by
    simp only [QTMTInst.L, map_one]; exact shapeMat_one _
  have hLm : ∀ g h, I.L ρ (g * h) = I.L ρ g * I.L ρ h := by
    intro g h; simp only [QTMTInst.L, map_mul]; exact shapeMat_mul _ _ _
  have hP : ∀ g, ∀ v ∈ I.Psp (decFp I.field.p), (I.L ρ g).mulVec v ∈ I.Psp (decFp I.field.p) :=
    fun g v hv => hinv g ⟨v, hv, rfl⟩
  refine ⟨fun σ ⟨h, hσ, _⟩ => hσ ▸ h.2, ?_⟩
  rintro _ ⟨a, rfl, ha⟩ _ ⟨b, rfl, hb⟩ _ ⟨d, rfl, hd⟩
  exact ⟨a * b⁻¹ * d, rfl, affTrans_cosetClosed (I.L ρ) hL1 hLm _ hP ch hch _ _ a b d ha hb hd⟩

/-- A complete answer `none` for the comparison modulo a larger invariant subspace `N_U ⊇ P` is a
complete answer for the original comparison: `Trans_H(x + P, y + P) ⊆ Trans_H(x + N_U, y + N_U)`,
and every translation lift for `P` is one for `N_U`. -/
theorem specFp_none_of_quot (I : QTMTInst) (NU : List FVec)
    (hle : I.Psp (decFp I.field.p) ≤ NUsp I NU) (hq : (quotInst I NU).SpecFp none) :
    I.SpecFp none := by
  intro ρ hρ ch hch g hg hT
  have hch' : (quotInst I NU).CocycleOK (decFp I.field.p) ρ ch :=
    ⟨hch.1, fun g h => hle (hch.2.1 g h), fun j hj σ hσ => hle (hch.2.2 j hj σ hσ)⟩
  obtain ⟨h, rfl, hh⟩ := hT
  exact hq ρ hρ ch hch' h.1 hg ⟨h, rfl, hle hh⟩

/-! ## The three steps -/

/-- **The specification of the head** (`thm:deg3`): the listed vectors span
`N_U = {n ∈ N : n + P ∈ U}`, where `U = ker(π_M : Q → M)`. They are well formed, at most `dim Z`
of them; `P ≤ N_U < N` (so `M = N/N_U ≠ 0`); `N_U` is invariant under `H`; the translations of
`R₀` lie in `N_U` (`E = c(R₀) ≤ U`, stated for every translation lift modulo `N_U`; all such lifts
agree modulo `N_U` with the lifts modulo `P`); and `M` is a semisimple module for `Ĥ` acting through
`κ`: every `Ĥ`-invariant subspace between `N_U` and `N` has an invariant complement. -/
structure HeadOK (J : LocInst) (NU : List FVec) : Prop where
  wf : ∀ v ∈ NU, WellFormedVec J.p 1 J.base.D v
  len : NU.length ≤ J.base.D
  P_le : J.base.Psp (decFp J.p) ≤ NUsp J.base NU
  lt : NUsp J.base NU < J.base.Nsp (decFp J.p)
  invariant : ∀ ρ, J.base.RepOK (decFp J.p) ρ → ∀ h,
    (NUsp J.base NU).map (Matrix.toLin' (J.base.L ρ h)) ≤ NUsp J.base NU
  ker_transl : ∀ ρ, J.base.RepOK (decFp J.p) ρ → ∀ ch,
    (quotInst J.base NU).CocycleOK (decFp J.p) ρ ch →
    ∀ r : J.base.H, r.1 ∈ J.R0 → ch r ∈ NUsp J.base NU
  semisimple : ∀ ρ, J.base.RepOK (decFp J.p) ρ → ∀ κ, J.CoverOK κ →
    ∀ W : Submodule (ZMod J.p) (Fin J.base.D → ZMod J.p), NUsp J.base NU ≤ W →
      W ≤ J.base.Nsp (decFp J.p) →
      (∀ (g : J.Hc) (h : J.base.H), h.1 = κ g → W.map (Matrix.toLin' (J.base.L ρ h)) ≤ W) →
      ∃ W' : Submodule (ZMod J.p) (Fin J.base.D → ZMod J.p), NUsp J.base NU ≤ W' ∧
        W' ≤ J.base.Nsp (decFp J.p) ∧
        (∀ (g : J.Hc) (h : J.base.H), h.1 = κ g → W'.map (Matrix.toLin' (J.base.L ρ h)) ≤ W') ∧
        W ⊓ W' = NUsp J.base NU ∧ W ⊔ W' = J.base.Nsp (decFp J.p)

/-- The output of the head computation: the complete answer (`inl`, when `Q/c(R₀) = 0`), or the
spanning vectors of `N_U` (`inr`). -/
abbrev HeadOut : Type := TransOut ⊕ List FVec

/-- The encoding of head outputs. -/
noncomputable abbrev encHeadOut : HeadOut ↪ List Bool :=
  encSum QTMTInst.encOut (encList QTMTInst.encFVec)

/-- The specification of the head computation. -/
def HeadSpec (J : LocInst) : HeadOut → Prop
  | Sum.inl out => J.base.SpecFp out
  | Sum.inr NU => HeadOK J NU

/-- A coset comparison on `M`: a local call, the head `N_U`, and a coset representative `a`. -/
structure CosetInst where
  loc : LocInst
  NU : List FVec
  a : List ℕ

namespace CosetInst

/-- Coset comparisons as triples. -/
def equivTriple : CosetInst ≃ LocInst × List FVec × List ℕ where
  toFun x := (x.loc, x.NU, x.a)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The encoding of coset comparisons. -/
noncomputable def enc : CosetInst ↪ List Bool :=
  encOfEquiv equivTriple (encPair LocInst.enc (encPair (encList QTMTInst.encFVec) encPermL))

variable (x : CosetInst)

/-- Validity: a valid local call, a head satisfying `HeadOK`, and one of the listed
representatives. -/
def Valid : Prop := x.loc.Valid ∧ HeadOK x.loc x.NU ∧ x.a ∈ x.loc.reps

/-- The specification: `out` describes `{k ∈ H_D : a k ∈ Trans_H(x + N_U, y + N_U)}`, the
comparison on `M` in the coset `a H_D`, with its full stabilizer in `H_D`, in the original
encoding. -/
def Spec (out : TransOut) : Prop :=
  ∀ ρ, x.loc.base.RepOK (decFp x.loc.p) ρ → ∀ ch,
    (quotInst x.loc.base x.NU).CocycleOK (decFp x.loc.p) ρ ch →
      TransOutSpec x.loc.HD
        {k | decPerm x.loc.base.m x.a * k ∈ (quotInst x.loc.base x.NU).Trans (decFp x.loc.p) ρ ch}
        out

end CosetInst

/-- The tuple encoding of `LocInst`. -/
noncomputable abbrev encLocTup : LocInst.Tuple ↪ List Bool :=
  encPair QTMTInst.enc (encPair encPermLs (encPair encPermLs (encPair encPermLs
    (encPair encUnary (encPair encPermLs (encPair encPermLs (encPair (encList encUnary)
      (encList (encList QTMTInst.encFMat)))))))))

theorem locTuple_polyTime : ComputableInPolyTime LocInst.equivTuple LocInst.enc encLocTup :=
  of_eq fun _ => rfl

/-- The comparison on `M` in the cover: `out` describes `{g ∈ Ĥ : a κ(g) ∈ Trans_H(x + N_U,
y + N_U)}` with its full stabilizer in `Ĥ`, in the encoding of `Ĥ`. -/
def CosetInst.CoverSpec (x : CosetInst) (out : TransOut) : Prop :=
  ∀ ρ, x.loc.base.RepOK (decFp x.loc.p) ρ → ∀ ch,
    (quotInst x.loc.base x.NU).CocycleOK (decFp x.loc.p) ρ ch → ∀ κ, x.loc.CoverOK κ →
      TransOutSpec x.loc.Hc
        {g | ∃ hg : g ∈ x.loc.Hc, decPerm x.loc.base.m x.a * κ ⟨g, hg⟩ ∈
          (quotInst x.loc.base x.NU).Trans (decFp x.loc.p) ρ ch} out

/-- **Projecting the cover answer to `H`** (`tensor:completing-equation-m`, `tensor:one-remaining-fibre`): the witness and
the stabilizer generators are mapped through `κ`, and the generators of `R₀` are adjoined. -/
def coverProj (img : LocInst × List ℕ → List ℕ) (cover : CosetInst → TransOut) (x : CosetInst) :
    TransOut :=
  (cover x).map fun wg => (img (x.loc, wg.1), (wg.2.map fun l => img (x.loc, l)) ++ x.loc.kerGens)

theorem L_mul_of_prime (I : QTMTInst) (hp : I.field.p.Prime)
    (ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) (g h : I.H) :
    I.L ρ (g * h) = I.L ρ g * I.L ρ h := by
  have : Fact I.field.p.Prime := ⟨hp⟩
  simp only [QTMTInst.L, map_mul]; exact shapeMat_mul _ _ _

/-- The kernel `R₀` preserves the comparison modulo `N_U`: `σ ∈ Trans`, `r ∈ R₀` give
`σ r ∈ Trans`, since `R₀` acts trivially with translations in `N_U`. -/
theorem trans_mul_ker {J : LocInst} (hJ : J.Valid) {NU : List FVec} (hH : HeadOK J NU)
    {ρ : (i : ℕ) → J.base.H →* Matrix (Fin (J.base.d i)) (Fin (J.base.d i)) (ZMod J.p)}
    (hρ : J.base.RepOK (decFp J.p) ρ) {ch : J.base.H → Fin J.base.D → ZMod J.p}
    (hch : (quotInst J.base NU).CocycleOK (decFp J.p) ρ ch) {σ : Equiv.Perm (Fin J.base.m)}
    (hσ : σ ∈ (quotInst J.base NU).Trans (decFp J.p) ρ ch) {r : Equiv.Perm (Fin J.base.m)}
    (hr : r ∈ J.R0) : σ * r ∈ (quotInst J.base NU).Trans (decFp J.p) ρ ch := by
  change ∃ h : J.base.H, h.1 = σ ∧ (J.base.L ρ h).mulVec (decVec (decFp J.p) J.base.D J.base.x) +
    ch h - decVec (decFp J.p) J.base.D J.base.y ∈ NUsp J.base NU at hσ
  obtain ⟨h, rfl, hh⟩ := hσ
  let rr : J.base.H := ⟨r, hJ.hd_le (hJ.ker_le hr)⟩
  change ∃ h' : J.base.H, h'.1 = h.1 * r ∧ (J.base.L ρ h').mulVec
    (decVec (decFp J.p) J.base.D J.base.x) + ch h' - decVec (decFp J.p) J.base.D J.base.y ∈
      NUsp J.base NU
  refine ⟨h * rr, rfl, ?_⟩
  have hL : J.base.L ρ (h * rr) = J.base.L ρ h := by
    rw [L_mul_of_prime _ hJ.base.1, hJ.ker_trivial ρ hρ rr hr, mul_one]
  have hcr : ch rr ∈ NUsp J.base NU := hH.ker_transl ρ hρ ch hch rr hr
  have hLcr : (J.base.L ρ h).mulVec (ch rr) ∈ NUsp J.base NU := hH.invariant ρ hρ h ⟨_, hcr, rfl⟩
  have hco := hch.2.1 h rr
  have e : (J.base.L ρ (h * rr)).mulVec (decVec (decFp J.p) J.base.D J.base.x) + ch (h * rr) -
      decVec (decFp J.p) J.base.D J.base.y =
      ((J.base.L ρ h).mulVec (decVec (decFp J.p) J.base.D J.base.x) + ch h -
        decVec (decFp J.p) J.base.D J.base.y) + (J.base.L ρ h).mulVec (ch rr) +
      (ch (h * rr) - (ch h + (J.base.L ρ h).mulVec (ch rr))) := by
    rw [hL]; abel
  rw [e]
  exact Submodule.add_mem _ (Submodule.add_mem _ hh hLcr) hco

/-- **Correctness of the projection** (`tensor:completing-equation-m`, `tensor:one-remaining-fibre`): since
`H_D = κ(Ĥ) R₀` and `R₀` preserves the comparison on `M` (`trans_mul_ker`), the images under `κ`
of the cover answer, together with the generators of `R₀`, describe
`{k ∈ H_D : a k ∈ Trans_H(x + N_U, y + N_U)}`. -/
theorem coverProj_spec {img : LocInst × List ℕ → List ℕ} {cover : CosetInst → TransOut}
    (himg : ∀ (J : LocInst) (l : List ℕ) (g : Equiv.Perm (Fin J.cm)) (hg : g ∈ J.Hc), J.Valid →
        PermRep J.cm l g → ∀ κ, J.CoverOK κ → PermRep J.base.m (img (J, l)) (κ ⟨g, hg⟩))
    (x : CosetInst) (hx : x.Valid) (hc : x.CoverSpec (cover x)) :
    x.Spec (coverProj img cover x) := by
  obtain ⟨hJ, hH, ha⟩ := hx
  intro ρ hρ ch hch
  obtain ⟨κ, hκ, hκHD, hHDκ⟩ := hJ.cover
  have hcs := hc ρ hρ ch hch κ hκ
  obtain ⟨J, NU, al⟩ := x
  simp only at hJ hH ha hcs ρ hρ ch hch ⊢
  let T : Set (Equiv.Perm (Fin J.base.m)) := (quotInst J.base NU).Trans (decFp J.p) ρ ch
  let a := decPerm J.base.m al
  have hTR : ∀ σ ∈ T, ∀ r ∈ J.R0, σ * r ∈ T := fun σ hσ r hr => trans_mul_ker hJ hH hρ hch hσ hr
  have hTR' : ∀ σ r, r ∈ J.R0 → σ * r ∈ T → σ ∈ T := fun σ r hr h => by
    simpa using hTR _ h _ (J.R0.inv_mem hr)
  -- every element of `H_D` is `κ(g) r`
  unfold coverProj
  rcases hco : cover ⟨J, NU, al⟩ with _ | ⟨w, gs⟩
  · rw [hco] at hcs
    intro k hk hak
    obtain ⟨g, r, hr, rfl⟩ := hHDκ k hk
    refine hcs g.1 g.2 ⟨g.2, ?_⟩
    have hak' : a * (κ g * r) ∈ T := hak
    rw [← mul_assoc] at hak'
    exact hTR' _ r hr hak'
  · rw [hco] at hcs
    obtain ⟨w', hw', hw'H, ⟨hw'H', hw'T⟩, gs', hgs, hgsH, hcl⟩ := hcs
    have hw'img := himg J w w' hw'H hJ hw' κ hκ
    let κw : Equiv.Perm (Fin J.base.m) := κ ⟨w', hw'H⟩
    have hb : a * κw ∈ T := hw'T
    -- the generators
    have hrep : ∀ l ∈ gs.map (fun l => img (J, l)) ++ J.kerGens, ∃ σ, PermRep J.base.m l σ := by
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
        obtain ⟨g', hg', hR⟩ := forall₂_exists_left hgs hl'
        exact ⟨_, himg J l' g' (hgsH g' hg') hJ hR κ hκ⟩
      · exact hJ.perms.1 l hl
    set G := (gs.map (fun l => img (J, l)) ++ J.kerGens).map (decPerm J.base.m) with hGdef
    have hmemG : ∀ g ∈ G, (∃ g' ∈ gs', ∃ hg' : g' ∈ J.Hc, g = κ ⟨g', hg'⟩) ∨ g ∈ J.R0 := by
      intro g hg
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
        obtain ⟨g', hg', hR⟩ := forall₂_exists_left hgs hl'
        exact Or.inl ⟨g', hg', hgsH g' hg', decPerm_eq (himg J l' g' (hgsH g' hg') hJ hR κ hκ)⟩
      · obtain ⟨σ, hσ⟩ := hJ.perms.1 l hl
        rw [decPerm_eq hσ]
        exact Or.inr (Subgroup.subset_closure ⟨l, hl, hσ⟩)
    have hT : CosetClosed J.base.H T :=
      trans_cosetClosed (quotInst J.base NU) hJ.base.1 ρ (fun h => hH.invariant ρ hρ h) ch
        hch.2.1
    -- the source stabilizer as a subgroup
    let S : Subgroup (Equiv.Perm (Fin J.base.m)) := stabOf hT hb ⊓ J.HD
    have hκcl : ∀ g (hg : g ∈ Subgroup.closure {g | g ∈ gs'}), ∃ hgH : g ∈ J.Hc,
        κ ⟨g, hgH⟩ ∈ Subgroup.closure {g | g ∈ G} := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem g hg =>
        refine ⟨hgsH g hg, Subgroup.subset_closure ?_⟩
        obtain ⟨l', hl', hR⟩ := exists_mem_of_forall₂ hgs hg
        exact List.mem_map.2 ⟨img (J, l'), List.mem_append_left _ (List.mem_map_of_mem hl'),
          decPerm_eq (himg J l' g (hgsH g hg) hJ hR κ hκ)⟩
      | one =>
        refine ⟨J.Hc.one_mem, ?_⟩
        have e1 : (⟨1, J.Hc.one_mem⟩ : J.Hc) = 1 := rfl
        rw [e1, map_one]
        exact Subgroup.one_mem _
      | mul g₁ g₂ _ _ ih₁ ih₂ =>
        obtain ⟨h₁, k₁⟩ := ih₁
        obtain ⟨h₂, k₂⟩ := ih₂
        refine ⟨J.Hc.mul_mem h₁ h₂, ?_⟩
        rw [show (⟨g₁ * g₂, J.Hc.mul_mem h₁ h₂⟩ : J.Hc) = ⟨g₁, h₁⟩ * ⟨g₂, h₂⟩ from rfl, map_mul]
        exact Subgroup.mul_mem _ k₁ k₂
      | inv g _ ih =>
        obtain ⟨h₁, k₁⟩ := ih
        refine ⟨J.Hc.inv_mem h₁, ?_⟩
        rw [show (⟨g⁻¹, J.Hc.inv_mem h₁⟩ : J.Hc) = (⟨g, h₁⟩ : J.Hc)⁻¹ from rfl, map_inv]
        exact Subgroup.inv_mem _ k₁
    have hR0 : J.R0 ≤ Subgroup.closure {g | g ∈ G} := by
      rw [LocInst.R0, genGroup, Subgroup.closure_le]
      rintro σ ⟨l, hl, hσ⟩
      exact Subgroup.subset_closure (List.mem_map.2 ⟨l, List.mem_append_right _ hl,
        decPerm_eq hσ⟩)
    refine ⟨κw, hw'img, hκHD _, hb, G, ?_, ?_, fun h => ?_⟩
    · rw [hGdef]; exact forall₂_decPerm hrep
    · intro g hg
      rcases hmemG g hg with ⟨g', -, hg', rfl⟩ | hgR
      · exact hκHD _
      · exact hJ.ker_le hgR
    · have hcl' : Subgroup.closure {g | g ∈ G} = S := by
        apply le_antisymm
        · rw [Subgroup.closure_le]
          intro g hg
          rcases hmemG g hg with ⟨g', hg'g, hg', rfl⟩ | hgR
          · have hin := (hcl g').1 (Subgroup.subset_closure hg'g)
            obtain ⟨-, hgc, hT'⟩ := hin
            refine ⟨⟨hJ.hd_le (hκHD _), ?_⟩, hκHD _⟩
            have e : κ ⟨w' * g', J.Hc.mul_mem hw'H hg'⟩ = κw * κ ⟨g', hg'⟩ := by
              rw [← map_mul]; rfl
            show a * κw * κ ⟨g', hg'⟩ ∈ T
            rw [mul_assoc, ← e]; exact hT'
          · exact ⟨⟨hJ.hd_le (hJ.ker_le hgR), hTR _ hb _ hgR⟩, hJ.ker_le hgR⟩
        · rintro k ⟨⟨-, hk⟩, hkD⟩
          obtain ⟨g, r, hr, rfl⟩ := hHDκ k hkD
          have hg : a * κw * κ g ∈ T := hTR' _ r hr (by simpa [mul_assoc] using hk)
          have hgcl : g.1 ∈ Subgroup.closure {g | g ∈ gs'} := by
            refine (hcl g.1).2 ⟨g.2, J.Hc.mul_mem hw'H g.2, ?_⟩
            have e : κ ⟨w' * g.1, J.Hc.mul_mem hw'H g.2⟩ = κw * κ g := by
              rw [← map_mul]; rfl
            rw [e, ← mul_assoc]; exact hg
          obtain ⟨hgH, hgk⟩ := hκcl g.1 hgcl
          exact Subgroup.mul_mem _ hgk (hR0 hr)
      rw [hcl']
      constructor
      · rintro ⟨⟨-, hk⟩, hkD⟩
        refine ⟨hkD, ?_⟩
        have hk' : a * κw * h ∈ T := hk
        rw [mul_assoc] at hk'
        exact hk'
      · rintro ⟨hkD, hk⟩
        refine ⟨⟨hJ.hd_le hkD, ?_⟩, hkD⟩
        have hk' : a * (κw * h) ∈ T := hk
        rw [← mul_assoc] at hk'
        exact hk'

theorem cosetTriple_polyTime : ComputableInPolyTime CosetInst.equivTriple CosetInst.enc
    (encPair LocInst.enc (encPair (encList QTMTInst.encFVec) encPermL)) :=
  of_eq fun _ => rfl

theorem locKerGens_polyTime : ComputableInPolyTime (fun J : LocInst => J.kerGens) LocInst.enc
    encPermLs :=
  (fst _ _).comp ((snd _ _).comp locTuple_polyTime)

theorem coverProj_polyTime {img : LocInst × List ℕ → List ℕ} {cover : CosetInst → TransOut}
    (hcover : ComputableInPolyTime cover CosetInst.enc QTMTInst.encOut)
    (himg : ComputableInPolyTime img (encPair LocInst.enc encPermL) encPermL) :
    ComputableInPolyTime (coverProj img cover) CosetInst.enc QTMTInst.encOut := by
  have hloc : ComputableInPolyTime (fun x : CosetInst => x.loc) CosetInst.enc LocInst.enc :=
    (fst _ _).comp cosetTriple_polyTime
  have hloc' : ComputableInPolyTime (fun q : CosetInst × (List ℕ × List (List ℕ)) => q.1.loc)
      (encPair CosetInst.enc (encPair encPermL encPermLs)) LocInst.enc :=
    hloc.comp (fst _ _)
  have hw : ComputableInPolyTime (fun q : CosetInst × (List ℕ × List (List ℕ)) =>
      img (q.1.loc, q.2.1)) (encPair CosetInst.enc (encPair encPermL encPermLs)) encPermL :=
    himg.comp (g := fun q : CosetInst × (List ℕ × List (List ℕ)) => (q.1.loc, q.2.1))
      (hloc'.prod ((fst _ _).comp (snd _ _)))
  have hmap := mapWith himg (par := fun q : CosetInst × (List ℕ × List (List ℕ)) => q.1.loc)
    (list := fun q => q.2.2) hloc' ((snd _ _).comp (snd _ _))
  have hgens : ComputableInPolyTime (fun q : CosetInst × (List ℕ × List (List ℕ)) =>
      (q.2.2.map fun l => img (q.1.loc, l)) ++ q.1.loc.kerGens)
      (encPair CosetInst.enc (encPair encPermL encPermLs)) encPermLs :=
    (listAppend encPermL).comp (g := fun q : CosetInst × (List ℕ × List (List ℕ)) =>
      ((q.2.2.map fun l => img (q.1.loc, l)), q.1.loc.kerGens))
      (hmap.prod (locKerGens_polyTime.comp hloc'))
  exact optionMapWithInput hcover (hw.prod hgens)

/-- The hypotheses on the subspace `N_U` for the fibre: well formed, at most `dim Z` vectors,
`P ≤ N_U ≤ N`, and `H`-invariant. -/
structure FibPre (I : QTMTInst) (NU : List FVec) : Prop where
  wf : ∀ v ∈ NU, WellFormedVec I.field.p 1 I.D v
  len : NU.length ≤ I.D
  P_le : I.Psp (decFp I.field.p) ≤ NUsp I NU
  le_N : NUsp I NU ≤ I.Nsp (decFp I.field.p)
  invariant : ∀ ρ, I.RepOK (decFp I.field.p) ρ → ∀ h,
    (NUsp I NU).map (Matrix.toLin' (I.L ρ h)) ≤ NUsp I NU

/-! ## The local algorithm -/

/-- After the head `N_U`: combine the coset answers (`transport:union`); return emptiness, or the
witness and the remaining fibre. -/
def afterHead (coset : CosetInst → TransOut)
    (fib : QTMTInst × List FVec × (List ℕ × List (List ℕ)) → QTMTInst) (y : LocInst × List FVec) :
    LocOut :=
  (combine y.1.base.m (y.1.reps.map fun a => (a, coset ⟨y.1, y.2, a⟩))).elim (Sum.inl none)
    fun wg => Sum.inr (wg.1, fib (y.1.base, y.2, wg))

/-- **The local step** (`thm:deg3`), from the head computation, the coset comparisons
and the fibre construction. -/
def locAlg (head : LocInst → HeadOut) (coset : CosetInst → TransOut)
    (fib : QTMTInst × List FVec × (List ℕ × List (List ℕ)) → QTMTInst) (J : LocInst) : LocOut :=
  (head J).getLeft?.elim (((head J).getRight?).elim (Sum.inl none) fun NU => afterHead coset fib (J, NU))
    Sum.inl

/-! ### Polynomial time -/

/-- Tagging as the left summand. -/
theorem sumInl' {α β : Type} (left : α ↪ List Bool) (right : β ↪ List Bool) :
    ComputableInPolyTime (Sum.inl (α := α) (β := β)) left (encSum left right) :=
  (ComputableInO.inl left right).computableInPolyTime .self .self

/-- Tagging as the right summand. -/
theorem sumInr' {α β : Type} (left : α ↪ List Bool) (right : β ↪ List Bool) :
    ComputableInPolyTime (Sum.inr (α := α) (β := β)) right (encSum left right) :=
  (ComputableInO.inr left right).computableInPolyTime .self .self

theorem locBase_polyTime : ComputableInPolyTime (fun J : LocInst => J.base) LocInst.enc
    QTMTInst.enc :=
  (fst _ _).comp locTuple_polyTime

theorem locReps_polyTime : ComputableInPolyTime (fun J : LocInst => J.reps) LocInst.enc
    encPermLs :=
  (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp locTuple_polyTime)))

theorem qtmtM_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.m) QTMTInst.enc encUnary :=
  (fst _ _).comp ((snd _ _).comp (of_eq (encOut := MTC.Alg.encQTup)
    (f := QTMTInst.equivTuple) fun _ => rfl))

theorem cosetTriple_symm_polyTime : ComputableInPolyTime CosetInst.equivTriple.symm
    (encPair LocInst.enc (encPair (encList QTMTInst.encFVec) encPermL)) CosetInst.enc :=
  of_eq fun t => by
    show encOfEquiv CosetInst.equivTriple _ (CosetInst.equivTriple.symm t) = _
    simp [encOfEquiv]

theorem cosetMk_polyTime : ComputableInPolyTime
    (fun z : (LocInst × List FVec) × List ℕ => (⟨z.1.1, z.1.2, z.2⟩ : CosetInst))
    (encPair (encPair LocInst.enc (encList QTMTInst.encFVec)) encPermL) CosetInst.enc := by
  have ht : ComputableInPolyTime (fun z : (LocInst × List FVec) × List ℕ => (z.1.1, z.1.2, z.2))
      (encPair (encPair LocInst.enc (encList QTMTInst.encFVec)) encPermL)
      (encPair LocInst.enc (encPair (encList QTMTInst.encFVec) encPermL)) :=
    ((fst _ _).comp (fst _ _)).prod (((snd _ _).comp (fst _ _)).prod (snd _ _))
  exact cosetTriple_symm_polyTime.comp
    (g := fun z : (LocInst × List FVec) × List ℕ => (z.1.1, z.1.2, z.2)) ht

section PolyTime

variable {coset : CosetInst → TransOut}
  {fib : QTMTInst × List FVec × (List ℕ × List (List ℕ)) → QTMTInst}

theorem afterHead_polyTime (hcoset : ComputableInPolyTime coset CosetInst.enc QTMTInst.encOut)
    (hfib : ComputableInPolyTime fib
      (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs)))
      QTMTInst.enc) :
    ComputableInPolyTime (afterHead coset fib)
      (encPair LocInst.enc (encList QTMTInst.encFVec)) encLocOut := by
  have hf : ComputableInPolyTime
      (fun z : (LocInst × List FVec) × List ℕ => (z.2, coset ⟨z.1.1, z.1.2, z.2⟩))
      (encPair (encPair LocInst.enc (encList QTMTInst.encFVec)) encPermL)
      (encPair encPermL QTMTInst.encOut) :=
    (snd _ _).prod (hcoset.comp (g := fun z : (LocInst × List FVec) × List ℕ =>
      (⟨z.1.1, z.1.2, z.2⟩ : CosetInst)) cosetMk_polyTime)
  have hmap := mapWith hf (par := fun y : LocInst × List FVec => y)
    (list := fun y : LocInst × List FVec => y.1.reps) id'
    (locReps_polyTime.comp (fst _ _))
  have hm : ComputableInPolyTime (fun y : LocInst × List FVec => y.1.base.m)
      (encPair LocInst.enc (encList QTMTInst.encFVec)) encUnary :=
    qtmtM_polyTime.comp (locBase_polyTime.comp (fst _ _))
  have hcomb : ComputableInPolyTime (fun y : LocInst × List FVec =>
      combine y.1.base.m (y.1.reps.map fun a => (a, coset ⟨y.1, y.2, a⟩)))
      (encPair LocInst.enc (encList QTMTInst.encFVec)) QTMTInst.encOut :=
    combine_polyTime.comp (g := fun y : LocInst × List FVec =>
      (y.1.base.m, y.1.reps.map fun a => (a, coset ⟨y.1, y.2, a⟩))) (hm.prod hmap)
  have hbody : ComputableInPolyTime
      (fun q : (LocInst × List FVec) × (List ℕ × List (List ℕ)) =>
        (Sum.inr (q.2.1, fib (q.1.1.base, q.1.2, q.2)) : LocOut))
      (encPair (encPair LocInst.enc (encList QTMTInst.encFVec)) (encPair encPermL encPermLs))
      encLocOut := by
    have hin : ComputableInPolyTime
        (fun q : (LocInst × List FVec) × (List ℕ × List (List ℕ)) => (q.1.1.base, q.1.2, q.2))
        (encPair (encPair LocInst.enc (encList QTMTInst.encFVec)) (encPair encPermL encPermLs))
        (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs))) :=
      (locBase_polyTime.comp ((fst _ _).comp (fst _ _))).prod
        (((snd _ _).comp (fst _ _)).prod (snd _ _))
    exact (sumInr' _ _).comp (((fst _ _).comp (snd _ _)).prod (hfib.comp hin))
  exact optionElimWithInput hcomb (const _) hbody

theorem locAlg_polyTime {head : LocInst → HeadOut}
    (hhead : ComputableInPolyTime head LocInst.enc encHeadOut)
    (hcoset : ComputableInPolyTime coset CosetInst.enc QTMTInst.encOut)
    (hfib : ComputableInPolyTime fib
      (encPair QTMTInst.enc (encPair (encList QTMTInst.encFVec) (encPair encPermL encPermLs)))
      QTMTInst.enc) :
    ComputableInPolyTime (locAlg head coset fib) LocInst.enc encLocOut := by
  have hafter := afterHead_polyTime hcoset hfib
  have hfb : ComputableInPolyTime (fun J : LocInst =>
      ((head J).getRight?).elim (Sum.inl none) fun NU => afterHead coset fib (J, NU))
      LocInst.enc encLocOut :=
    optionElimWithInput (MTC.Alg.getRight?_polyTime' hhead) (const _) hafter
  exact optionElimWithInput (MTC.Alg.getLeft?_polyTime' hhead) hfb
    ((sumInl' _ _).comp (snd _ _))

end PolyTime

/-! ### Correctness -/

/-- The specification of `qtmt_fibre` in degree 3. -/
def FibSpec (fib : QTMTInst × List FVec × (List ℕ × List (List ℕ)) → QTMTInst) : Prop :=
  ∀ (I : QTMTInst) (NU : List FVec) (w : List ℕ) (gs : List (List ℕ)), I.ValidFp 3 →
    FibPre I NU → (quotInst I NU).SpecFp (some (w, gs)) →
      FibreOK 3 I (fib (I, NU, (w, gs))) w ∧
        Module.finrank (ZMod (fib (I, NU, (w, gs))).field.p)
            ((fib (I, NU, (w, gs))).Nsp (decFp (fib (I, NU, (w, gs))).field.p)) =
          Module.finrank (ZMod I.field.p) (NUsp I NU)

/-- **The coset answers combine to the comparison on `M`** (`tensor:one-remaining-fibre`,
`transport:union`): if each coset answer describes `{k ∈ H_D : a k ∈ Trans}`, then `combine`
describes the complete transporter of `H` modulo `N_U`, since the representatives cover `H`
modulo `H_D`. -/
theorem combine_specFp {coset : CosetInst → TransOut}
    (hcoset : ∀ x : CosetInst, x.Valid → x.Spec (coset x)) (J : LocInst) (hJ : J.Valid)
    (NU : List FVec) (hH : HeadOK J NU) :
    (quotInst J.base NU).SpecFp
      (combine J.base.m (J.reps.map fun a => (a, coset ⟨J, NU, a⟩))) := by
  intro ρ hρ ch hch
  have hp : J.base.field.p.Prime := hJ.base.1
  refine transOutSpec_combine (Γ := J.base.H) (K := J.HD) ?_ hJ.hd_le _ ?_ ?_
  · exact trans_cosetClosed (quotInst J.base NU) hp ρ (fun h => hH.invariant ρ hρ h) ch hch.2.1
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨σ, hσ⟩ := hJ.perms.2.2.1 a ha
    refine ⟨σ, hσ, ?_, ?_⟩
    · rw [← decPerm_eq hσ]; exact hJ.reps_mem a ha
    · have h := hcoset ⟨J, NU, a⟩ ⟨hJ, hH, ha⟩ ρ hρ ch hch
      rw [decPerm_eq hσ] at h
      exact h
  · intro g hg
    obtain ⟨a, ha, hag⟩ := hJ.reps_cover g hg
    obtain ⟨σ, hσ⟩ := hJ.perms.2.2.1 a ha
    exact ⟨(a, coset ⟨J, NU, a⟩), List.mem_map.2 ⟨a, ha, rfl⟩, σ, hσ,
      by rw [← decPerm_eq hσ]; exact hag⟩

/-- **Correctness of the local step** (`thm:deg3`): from the specifications of the
head, the coset comparisons and the fibre, `locAlg` satisfies `LocSpec`. -/
theorem locAlg_spec {head : LocInst → HeadOut} {coset : CosetInst → TransOut}
    {fib : QTMTInst × List FVec × (List ℕ × List (List ℕ)) → QTMTInst}
    (hhead : ∀ J : LocInst, J.Valid → HeadSpec J (head J))
    (hcoset : ∀ x : CosetInst, x.Valid → x.Spec (coset x)) (hfib : FibSpec fib) (J : LocInst)
    (hJ : J.Valid) : LocSpec J (locAlg head coset fib J) := by
  have hH := hhead J hJ
  unfold locAlg
  rcases hh : head J with out | NU
  · rw [hh] at hH
    exact hH
  · rw [hh] at hH
    have hq := combine_specFp hcoset J hJ NU hH
    simp only [Sum.getLeft?_inr, Sum.getRight?_inr, Option.elim]
    unfold afterHead
    rcases hc : combine J.base.m (J.reps.map fun a => (a, coset ⟨J, NU, a⟩)) with _ | ⟨w, gs⟩
    · rw [hc] at hq
      exact specFp_none_of_quot J.base NU hH.P_le hq
    · rw [hc] at hq
      obtain ⟨hF, hrank⟩ := hfib J.base NU w gs hJ.base
        ⟨hH.wf, hH.len, hH.P_le, hH.lt.le, hH.invariant⟩ hq
      refine ⟨hF, ?_⟩
      rw [hrank]
      have : Fact J.p.Prime := ⟨hJ.base.1⟩
      exact Submodule.finrank_lt_finrank_of_lt hH.lt

end GroupIso.ThreeTensor.Alg
