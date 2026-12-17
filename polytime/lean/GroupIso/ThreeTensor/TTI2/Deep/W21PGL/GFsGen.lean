import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GExist
import GroupIso.ThreeTensor.TTI2.Deep.W20PNoFail.PGreedy

/-!
# The mixed general-linear pattern: compatible field-value systems from the list algorithm

The construction of `tensor:compatible-field-quotients` (construction
`tensor:compatible-field-quotients`) for the projected operators of `tensor:projected-pairing-contractions`, computed by the list algorithm `W19FSys.fsGen` of the balanced pattern, run on the
projected operators `P_v X_v P_v` of chosen admissible marks `v = (eₜ, uₜ, ψₜ)` (the marks
`(x, φ)` of `tensor:mixed-general-linear-pattern`) of the unit vectors `eₜ`; this is
`TTI2/Deep/W20PNoFail/PFsGen.lean` for these marks:

* `opLin`: the `F_p`-linear extension `ξ ↦ Σ ξₜ P_{vₜ} X_{vₜ} P_{vₜ}` of these operators; its
  singleton and pair algebras lie in the projected tuple algebras of the chosen marks
  (`bAlg_s1_le`, `bAlg_s2_le`), so they inherit the large field quotients;
* `fsGen_pspec`: the output of `fsGen` is a field `K ≤ Mat_L(F_p)`, the images of the listed basis
  of `𝕂` under an embedding `ε : 𝕂 → K`, and, for each tensor without a failing triple of
  admissible marks, the values on the unit vectors of a compatible field-value system of the
  projected operators (`W21PGL.PSysG`): the system of `exists_psys_fieldT` in the presented
  field, of which the greedy values are a Frobenius twist (`ggreedy_spec12`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix Module
open GroupIso.W14T23 (annKer)
open GroupIso.W16Jz (commSub)
open GroupIso.W17Bal (Ten con Setting QPass)
open GroupIso.W17FMaps (bAlg fd_le_bAlg op_mem_bAlg s1 s2 frobK)
open GroupIso.W18FMaps (FP tauY eU Good annKer_comp_inj annKer_le_comp finite_K regM regL
  decMat_regL)
open GroupIso.W19FSys (FSIn FdHyp OpHyp fsGen gpolys gkData gkPres gkPres_eq grootL ggX gjX gqX
  ggreedy gS_data sing_h0 sing_h1 gkData_spec geps_spec glin_eq_sum gpolys_x1 gpolys_x2 gpolys_y1
  gpolys_y2 gpolys_length)
open GroupIso.FqLA (getD_map_range)

/-! ### The linear extension of the chosen projected operators -/

section Lin

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {m a b : ℕ}
  {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {B : G →* Matrix (Fin b) (Fin b) (ZMod p)}
  {Jl Jj : Set (Ten (ZMod p) m a b)} {N₀ : Matrix (Fin a) (Fin b) (ZMod p)}
  {T : Ten (ZMod p) m a b} {o : Bool}

/-- **The linear extension** `ξ ↦ Σ ξₜ P_{vₜ} X_{vₜ} P_{vₜ}` of the projected operators of
chosen marks `vₜ` of the unit vectors. -/
noncomputable def opLin (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) (ZMod p)) (Jl Jj : Set (Ten (ZMod p) m a b)) (N₀ : Matrix (Fin a) (Fin b) (ZMod p))
    (T : Ten (ZMod p) m a b) (μ : Fin m → MG (ZMod p) m a) (ξ : Fin m → ZMod p) :
    Matrix (Fin a) (Fin a) (ZMod p) :=
  ∑ t, ξ t • dv D A Jl Jj N₀ T (μ t)

theorem opLin_add (μ : Fin m → MG (ZMod p) m a) (u v : Fin m → ZMod p) :
    opLin D A Jl Jj N₀ T μ (u + v) = opLin D A Jl Jj N₀ T μ u + opLin D A Jl Jj N₀ T μ v := by
  simp only [opLin, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem opLin_smul (μ : Fin m → MG (ZMod p) m a) (c : ZMod p) (v : Fin m → ZMod p) :
    opLin D A Jl Jj N₀ T μ (c • v) = c • opLin D A Jl Jj N₀ T μ v := by
  simp only [opLin, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem opLin_zero (μ : Fin m → MG (ZMod p) m a) : opLin D A Jl Jj N₀ T μ 0 = 0 := by
  simp [opLin]

theorem opLin_single (μ : Fin m → MG (ZMod p) m a) (i : Fin m) :
    opLin D A Jl Jj N₀ T μ (Pi.single i 1) = dv D A Jl Jj N₀ T (μ i) := by
  rw [opLin, Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]

/-- The singleton algebra of `eᵢ` lies in the projected algebra of the chosen mark `vᵢ`. -/
theorem bAlg_s1_le (hS : Setting D A B N₀) (μ : Fin m → MG (ZMod p) m a) (i : Fin m) :
    bAlg (commSub D A) (opLin D A Jl Jj N₀ T μ) (s1 (eU i)) ≤ tAlgG D A Jl Jj N₀ T (s1 (μ i)) := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨j, rfl⟩)
  · exact comm_mem hx
  · fin_cases j
    · show opLin D A Jl Jj N₀ T μ (Pi.single i 1) ∈ _
      rw [opLin_single]
      exact d_mem (V := s1 (μ i)) 0 (opT_spec hS _)
    · show opLin D A Jl Jj N₀ T μ 0 ∈ _
      rw [opLin_zero]; exact Subalgebra.zero_mem _
    · show opLin D A Jl Jj N₀ T μ 0 ∈ _
      rw [opLin_zero]; exact Subalgebra.zero_mem _

/-- The pair algebra of `(eₖ, eᵢ)` lies in the projected algebra of the chosen marks. -/
theorem bAlg_s2_le (hS : Setting D A B N₀) (μ : Fin m → MG (ZMod p) m a) (k i : Fin m) :
    bAlg (commSub D A) (opLin D A Jl Jj N₀ T μ) (s2 (eU k) (eU i)) ≤
      tAlgG D A Jl Jj N₀ T (s2 (μ k) (μ i)) := by
  refine Algebra.adjoin_le ?_
  rintro x (hx | ⟨j, rfl⟩)
  · exact comm_mem hx
  · fin_cases j
    · show opLin D A Jl Jj N₀ T μ (Pi.single k 1) ∈ _
      rw [opLin_single]
      exact d_mem (V := s2 (μ k) (μ i)) 0 (opT_spec hS _)
    · show opLin D A Jl Jj N₀ T μ (Pi.single i 1) ∈ _
      rw [opLin_single]
      exact d_mem (V := s2 (μ k) (μ i)) 1 (opT_spec hS _)
    · show opLin D A Jl Jj N₀ T μ 0 ∈ _
      rw [opLin_zero]; exact Subalgebra.zero_mem _

end Lin

/-! ### Correctness of the list algorithm on the projected operators -/

section Final

variable {P : FSIn} [hp : Fact P.p.Prime] {G : Type*} [Group G] {b : ℕ}
  {D : Subgroup G} {A : G →* Matrix (Fin P.n) (Fin P.n) (ZMod P.p)}
  {B : G →* Matrix (Fin b) (Fin b) (ZMod P.p)}
  {Jl Jj : Set (Ten (ZMod P.p) P.d0 P.n b)} {N₀ : Matrix (Fin P.n) (Fin b) (ZMod P.p)} {o : Bool}

theorem opHyp_opLin {os : List FMat} {T : Ten (ZMod P.p) P.d0 P.n b}
    {μ : Fin P.d0 → MG (ZMod P.p) P.d0 P.n}
    (hd : ∀ t (ht : t < P.d0), decMat (decFp P.p) P.n P.n (os.getD t []) =
      dv D A Jl Jj N₀ T (μ ⟨t, ht⟩)) :
    OpHyp P os (opLin D A Jl Jj N₀ T μ) :=
  ⟨opLin_add μ, opLin_smul μ, fun i hi => by rw [hd i hi, opLin_single]⟩

/-- **Correctness of `fsGen` on the projected operators of chosen admissible marks**
(`tensor:putting-field-values-one-field` with `tensor:removing-pairing-terms-from-marked-contractions`): if the listed operators of the unit vectors decode to the
projected operators `P_{vₜ} X_{vₜ} P_{vₜ}` of admissible marks `vₜ = (eₜ, ηₜ)`, every mark has an
admissible mark, `6 dim U_v < need` for every admissible mark, and `𝕂` satisfies the hypotheses
`FdHyp`, then the output of `fsGen` is a field `K ≤ Mat_L(F_p)`, the images of the listed basis
of `𝕂` under an embedding `ε : 𝕂 → K`, and, for each tensor all of whose triples of admissible
marks have a field quotient with an annihilator of dimension at least `need`, the values on the
unit vectors of a compatible field-value system of its projected operators. -/
theorem fsGen_pspec (hH : FdHyp P (commSub D A)) (hS : Setting D A B N₀)
    (hmk : ∀ ξ : Fin P.d0 → ZMod P.p, ∃ η, AdmG o D A Jl Jj N₀ (ξ, η))
    (hu6 : ∀ v, AdmG o D A Jl Jj N₀ v → 6 * finrank (ZMod P.p) (UvG D A Jl v) < P.need)
    {Tx Ty : Ten (ZMod P.p) P.d0 P.n b} {μx μy : Fin P.d0 → MG (ZMod P.p) P.d0 P.n}
    (hμx : ∀ t, AdmG o D A Jl Jj N₀ (μx t) ∧ (μx t).1 = Pi.single t 1)
    (hμy : ∀ t, AdmG o D A Jl Jj N₀ (μy t) ∧ (μy t).1 = Pi.single t 1)
    (hdx : ∀ t (ht : t < P.d0), decMat (decFp P.p) P.n P.n (P.ox.getD t []) =
      dv D A Jl Jj N₀ Tx (μx ⟨t, ht⟩))
    (hdy : ∀ t (ht : t < P.d0), decMat (decFp P.p) P.n P.n (P.oy.getD t []) =
      dv D A Jl Jj N₀ Ty (μy ⟨t, ht⟩)) :
    ∃ (K : Subalgebra (ZMod P.p) (Matrix (Fin (fsGen P).1) (Fin (fsGen P).1) (ZMod P.p)))
      (_ : IsField K) (ε : commSub D A →+* K),
      (∀ (x : commSub D A) (i : ℕ), i < P.bF.length →
        (x : Matrix (Fin P.n) (Fin P.n) (ZMod P.p)) =
          decMat (decFp P.p) P.n P.n (P.bF.getD i []) →
        (ε x : Matrix (Fin (fsGen P).1) (Fin (fsGen P).1) (ZMod P.p)) =
          decMat (decFp P.p) (fsGen P).1 (fsGen P).1 ((fsGen P).2.1.getD i [])) ∧
      ((∀ V, AdmVG o D A Jl Jj N₀ V → QPass P.need (tAlgG D A Jl Jj N₀ Tx V)) →
        PSysG o D A Jl Jj N₀ P.need Tx K ε
          (GroupIso.W16T3b.lamM P.p (fsGen P).1 P.d0 (fsGen P).2.2.1)) ∧
      ((∀ V, AdmVG o D A Jl Jj N₀ V → QPass P.need (tAlgG D A Jl Jj N₀ Ty V)) →
        PSysG o D A Jl Jj N₀ P.need Ty K ε
          (GroupIso.W16T3b.lamM P.p (fsGen P).1 P.d0 (fsGen P).2.2.2)) := by
  have hOx := opHyp_opLin hdx
  have hOy := opHyp_opLin hdy
  obtain ⟨hKv, hroot⟩ := gkData_spec hH hOx hOy
  have : Fact (Irreducible (FP P.p (gkData P).1).toPoly) := ⟨hKv.irreducible⟩
  have := finite_K _ hKv
  obtain ⟨ε', hε'⟩ := geps_spec hH hOx hOy
  have hinj : Function.Injective (regM hKv) := Algebra.leftMulMatrix_injective _
  let e := AlgEquiv.ofInjective (regM hKv) hinj
  have he : ∀ z, ((e z : (regM hKv).range) : Matrix (Fin (FP P.p (gkData P).1).deg)
      (Fin (FP P.p (gkData P).1).deg) (ZMod P.p)) = regM hKv z :=
    fun z => AlgEquiv.ofInjective_apply _ hinj z
  have hfield : IsField (regM hKv).range :=
    MulEquiv.isField (Field.toIsField (FP P.p (gkData P).1).K) e.symm.toMulEquiv
  -- the systems of the two tensors
  have hsysX : ∀ (os : List FMat) (T : Ten (ZMod P.p) P.d0 P.n b)
      (μ : Fin P.d0 → MG (ZMod P.p) P.d0 P.n),
      (∀ t, AdmG o D A Jl Jj N₀ (μ t) ∧ (μ t).1 = Pi.single t 1) →
      OpHyp P os (opLin D A Jl Jj N₀ T μ) → ∀ (o1 o2 : ℕ) (lT : List FMat),
      (∀ i < P.d0, (gpolys P).getD (o1 + i) [] = ggX P (os.getD i [], []) ∧
        o1 + i < (gpolys P).length) →
      (∀ k i, k < P.d0 → i < P.d0 →
        (gpolys P).getD (o2 + k * P.d0 + i) [] = ggX P (os.getD k [], os.getD i []) ∧
          o2 + k * P.d0 + i < (gpolys P).length) →
      lT = (ggreedy P os o1 o2).map (regL (gkPres P)) →
      (∀ V, AdmVG o D A Jl Jj N₀ V → QPass P.need (tAlgG D A Jl Jj N₀ T V)) →
      PSysG o D A Jl Jj N₀ P.need T (regM hKv).range (e.toRingEquiv.toRingHom.comp ε')
        (GroupIso.W16T3b.lamM P.p (FP P.p (gkData P).1).deg P.d0 lT) := by
    intro os T μ hμ hO o1 o2 lT hx1 hx2 hlT hall
    have hO0 := hO.zero
    -- the singleton and pair algebras pass
    have hp1 : ∀ i : Fin P.d0, ∃ (L : Type) (_ : Field L)
        (φ : bAlg (commSub D A) (opLin D A Jl Jj N₀ T μ) (s1 (eU i)) →+* L),
        P.need ≤ finrank (ZMod P.p)
          (annKer (bAlg (commSub D A) (opLin D A Jl Jj N₀ T μ) (s1 (eU i))) φ) := by
      intro i
      obtain ⟨L, _, φ, hφ⟩ := hall _ (admVG_s1 hS (hμ i).1)
      exact ⟨L, inferInstance, φ.comp (Subalgebra.inclusion (bAlg_s1_le hS μ i)).toRingHom,
        le_trans hφ (Submodule.finrank_mono (annKer_le_comp _ _))⟩
    have hp2 : ∀ k i : Fin P.d0, ∃ (L : Type) (_ : Field L)
        (φ : bAlg (commSub D A) (opLin D A Jl Jj N₀ T μ) (s2 (eU k) (eU i)) →+* L),
        P.need ≤ finrank (ZMod P.p)
          (annKer (bAlg (commSub D A) (opLin D A Jl Jj N₀ T μ) (s2 (eU k) (eU i))) φ) := by
      intro k i
      obtain ⟨L, _, φ, hφ⟩ := hall _ (admVG_s2 hS (hμ k).1 (hμ i).1)
      exact ⟨L, inferInstance, φ.comp (Subalgebra.inclusion (bAlg_s2_le hS μ k i)).toRingHom,
        le_trans hφ (Submodule.finrank_mono (annKer_le_comp _ _))⟩
    have hfS : ∀ i (hi : i < P.d0),
        gjX P (os.getD i [], []) < (gqX P (os.getD i [], [])).1.length :=
      fun i hi => (gS_data hH hO0 _ _ (sing_h0 hO i hi) (sing_h1 hO i hi) rfl).2.1 (hp1 ⟨i, hi⟩)
    -- the system in the presented field
    have hsing : ∀ i : Fin P.d0, ∃ v, AdmG o D A Jl Jj N₀ v ∧ v.1 = Pi.single i 1 ∧
        ∃ (B' : Subalgebra (ZMod P.p) (Matrix (Fin P.n) (Fin P.n) (ZMod P.p)))
          (_ : B' ≤ tAlgG D A Jl Jj N₀ T (s1 v)) (_ : dv D A Jl Jj N₀ T v ∈ B')
          (χ : B' →+* (FP P.p (gkData P).1).K), P.need ≤ finrank (ZMod P.p) (annKer B' χ) := by
      intro i
      refine ⟨μ i, (hμ i).1, (hμ i).2, bAlg (commSub D A) (opLin D A Jl Jj N₀ T μ) (s1 (eU i)),
        bAlg_s1_le hS μ i, ?_, ?_⟩
      · have := op_mem_bAlg (Fd := commSub D A) (O := opLin D A Jl Jj N₀ T μ) (s1 (eU i)) 0
        rwa [show opLin D A Jl Jj N₀ T μ (s1 (eU i) 0) = dv D A Jl Jj N₀ T (μ i) from
          opLin_single μ i] at this
      · obtain ⟨hv, -, f, -, hc, -⟩ :=
          (gS_data hH hO0 _ _ (sing_h0 hO i.1 i.2) (sing_h1 hO i.1 i.2) rfl).1 (hfS i.1 i.2)
        have : Fact (Irreducible (FP P.p (ggX P (os.getD i.1 [], []))).toPoly) :=
          ⟨hv.irreducible⟩
        obtain ⟨h1, h2⟩ := hx1 i.1 i.2
        have hrt := hroot _ h2 (by rw [h1]; exact hv)
        rw [h1] at hrt
        refine ⟨(tauY (F := FP P.p (ggX P (os.getD i.1 [], [])))
          (algebraMap (ZMod P.p) (FP P.p (gkData P).1).K) _ hrt).comp f, ?_⟩
        rw [annKer_comp_inj f _ (RingHom.injective _)]
        exact hc
    obtain ⟨lam, hadd, hsm, hsys⟩ := exists_psys_fieldT (T := T) hS hH.two hH.le hH.field hall
      hmk hu6 ε' hsing
    choose Ψ hΨF hΨP hΨD hΨA using hsys
    have h1 : ∀ i : Fin P.d0,
        ∃ ψ : bAlg (commSub D A) (opLin D A Jl Jj N₀ T μ) (s1 (eU i)) →+* (FP P.p (gkData P).1).K,
        Good (commSub D A) (opLin D A Jl Jj N₀ T μ) P.need ε' _ ψ ∧
          ψ ⟨opLin D A Jl Jj N₀ T μ (eU i),
            op_mem_bAlg (O := opLin D A Jl Jj N₀ T μ) (s1 (eU i)) 0⟩ = lam (Pi.single i 1) := by
      intro i
      have hV := admVG_s1 hS (hμ i).1
      refine ⟨(Ψ _ hV).comp (Subalgebra.inclusion (bAlg_s1_le hS μ i)).toRingHom,
        ⟨fun x hx => hΨF _ hV _ hx,
          le_trans (hΨA _ hV) (Submodule.finrank_mono (annKer_le_comp _ _))⟩, ?_⟩
      rw [← (hμ i).2]
      exact hΨD _ hV _ 0 (opLin_single μ i)
    have h2 : ∀ k i : Fin P.d0,
        ∃ ψ : bAlg (commSub D A) (opLin D A Jl Jj N₀ T μ) (s2 (eU k) (eU i)) →+*
          (FP P.p (gkData P).1).K,
        Good (commSub D A) (opLin D A Jl Jj N₀ T μ) P.need ε' _ ψ ∧
          ψ ⟨opLin D A Jl Jj N₀ T μ (eU k),
            op_mem_bAlg (O := opLin D A Jl Jj N₀ T μ) (s2 (eU k) (eU i)) 0⟩ = lam (Pi.single k 1) ∧
          ψ ⟨opLin D A Jl Jj N₀ T μ (eU i),
            op_mem_bAlg (O := opLin D A Jl Jj N₀ T μ) (s2 (eU k) (eU i)) 1⟩ =
              lam (Pi.single i 1) := by
      intro k i
      have hV := admVG_s2 hS (hμ k).1 (hμ i).1
      refine ⟨(Ψ _ hV).comp (Subalgebra.inclusion (bAlg_s2_le hS μ k i)).toRingHom,
        ⟨fun x hx => hΨF _ hV _ hx,
          le_trans (hΨA _ hV) (Submodule.finrank_mono (annKer_le_comp _ _))⟩, ?_, ?_⟩
      · rw [← (hμ k).2]
        exact hΨD _ hV _ 0 (opLin_single μ k)
      · rw [← (hμ i).2]
        exact hΨD _ hV _ 1 (opLin_single μ i)
    obtain ⟨hlen, t, hfix, hval⟩ := GroupIso.W20PNoFail.ggreedy_spec12 hH hO o1 o2 hx1 hx2 hKv hroot ε' hε' hp1 hp2
      (fun i => lam (Pi.single i 1)) h1 h2
    set τt := frobK (p := P.p) (FP P.p (gkData P).1).K ^ t with hτt
    have hlam : ∀ v, GroupIso.W16T3b.lamM P.p (FP P.p (gkData P).1).deg P.d0 lT v =
        regM hKv (τt (lam v)) := by
      intro v
      rw [glin_eq_sum (fun v => τt (lam v)) (fun u v => by simp only [hadd, map_add])
        (fun c v => by simp only [hsm, map_smul]) v, map_sum, GroupIso.W16T3b.lamM]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← hval i, hlT,
        List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact i.2),
        List.getElem_map, gkPres_eq, decMat_regL hKv,
        ← List.getD_eq_getElem _ [] (by rw [hlen]; exact i.2)]
    intro V hV
    refine ⟨e.toRingEquiv.toRingHom.comp (τt.toRingEquiv.toRingHom.comp (Ψ V hV)),
      fun x hx => ?_, fun x k hx => ?_, fun x k X hX hx => ?_, ?_⟩
    · show e (τt (Ψ V hV x)) = e (ε' ⟨x, hx⟩)
      rw [hΨF V hV x hx, hfix]
    · show e (τt (Ψ V hV x)) = 1
      rw [hΨP V hV x k hx, map_one, map_one]
    · have hX' : X = opT N₀ (con T (V k).1) := (opT_eq hS hX).symm
      subst hX'
      show ((e (τt (Ψ V hV x)) : (regM hKv).range) : Matrix (Fin (FP P.p (gkData P).1).deg)
        (Fin (FP P.p (gkData P).1).deg) (ZMod P.p)) = _
      rw [he, hΨD V hV x k hx, hlam]
    · rw [annKer_comp_inj (τt.toRingEquiv.toRingHom.comp (Ψ V hV)) e.toRingEquiv.toRingHom
        e.toRingEquiv.injective, annKer_comp_inj (Ψ V hV) τt.toRingEquiv.toRingHom τt.injective]
      exact hΨA V hV
  refine ⟨(regM hKv).range, hfield, e.toRingEquiv.toRingHom.comp ε', fun x i hi hx => ?_,
    ?_, ?_⟩
  · show (e (ε' x)).1 = _
    rw [he, hε' i hi x hx]
    show _ = decMat (decFp P.p) (FP P.p (gkData P).1).deg (FP P.p (gkData P).1).deg
      (((List.range P.bF.length).map (fun i => regL (gkPres P) (GroupIso.W19FSys.gepsE P i))).getD
        i [])
    rw [getD_map_range _ _ _ hi, gkPres_eq, decMat_regL hKv]
  · intro hall
    exact hsysX P.ox Tx μx hμx hOx 1 (1 + 2 * P.d0) _
      (fun i hi => ⟨gpolys_x1 P i hi, by rw [gpolys_length]; omega⟩)
      (fun k i hk hi => ⟨gpolys_x2 P k i hk hi, by rw [gpolys_length]; nlinarith⟩) rfl hall
  · intro hall
    exact hsysX P.oy Ty μy hμy hOy (1 + P.d0) (1 + 2 * P.d0 + P.d0 * P.d0) _
      (fun i hi => ⟨gpolys_y1 P i hi, by rw [gpolys_length]; omega⟩)
      (fun k i hk hi => ⟨gpolys_y2 P k i hk hi, by rw [gpolys_length]; nlinarith⟩) rfl hall

end Final

end GroupIso.W21PGL
