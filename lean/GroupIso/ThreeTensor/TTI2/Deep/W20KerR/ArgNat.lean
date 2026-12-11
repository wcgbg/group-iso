import GroupIso.ThreeTensor.TTI2.Deep.G6.Exit
import GroupIso.ThreeTensor.TTI2.Deep.W20KerR.Nat
import GroupIso.ThreeTensor.TTI2.Deep.W20KerR.ArgCont
import GroupIso.ThreeTensor.TTI2.Deep.W20KerR.Act

/-!
# The selected classical product on an argument: a large classical group in natural coordinates

`thm:large-component`, items 3 and 4 (`thm:large-component`), for the joint action of `H` on the
three arguments, with the exit shape of Step G2 (`tensor:degree-two-exit`), as used at `tensor:pairing-map-its-parameters`: "On each `A_i`, its action is the specified natural, dual, or Frobenius-twisted
natural action".

* `arg_natural`: on a call reaching Step G6, the preimage `D̂` of the selected classical product
  acts on every argument `V_k` through a homomorphism `π` onto a classical group in natural
  coordinates of dimension at least `64` with central quotient of order `> p^{C d₀}`: an additive
  isomorphism `e : V_k ≅ K^n` conjugates `ρ_k(h)` to `π(h)` or to `(π(h)⁻¹)ᵀ`.
* Generic helpers: `isQuasisimple_of_mulEquiv`, `card_cq_congr` (isomorphic groups have central
  quotients of the same order), `rangeEquivOfKer` (images of homomorphisms with the same kernel
  are isomorphic), `natMat_mul`, `natMat_injective`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W20KerR

open GroupIso.MatrixGroup Matrix
open GroupIso.Deg2.Alg (CallSt pOf origDim)
open GroupIso.ThreeTensor.TTI (TRoot)
open GroupIso.ThreeTensor.TTI2


section Generic

variable {G H : Type*} [Group G] [Group H]

/-- Quasisimplicity is invariant under isomorphism. -/
theorem isQuasisimple_of_mulEquiv (e : G ≃* H) (h : IsQuasisimple H) : IsQuasisimple G := by
  refine ⟨?_, ?_⟩
  · have hs : Function.Surjective e.symm.toMonoidHom := e.symm.surjective
    have h1 := congrArg (Subgroup.map e.symm.toMonoidHom) h.1
    rw [commutator_def, Subgroup.map_commutator, Subgroup.map_top_of_surjective _ hs] at h1
    rw [commutator_def]
    exact h1
  · have := h.2
    exact (QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e
      (Subgroup.map_center_eq e)).isSimpleGroup

/-- Isomorphic groups have central quotients of the same order. -/
theorem card_cq_congr (e : G ≃* H) :
    Nat.card (G ⧸ Subgroup.center G) = Nat.card (H ⧸ Subgroup.center H) :=
  Nat.card_congr (QuotientGroup.congr (Subgroup.center G) (Subgroup.center H) e
    (Subgroup.map_center_eq e)).toEquiv

/-- The images of two homomorphisms with the same kernel are isomorphic. -/
noncomputable def rangeEquivOfKer {X Y : Type*} [Group X] [Group Y] (φ : G →* X) (ψ : G →* Y)
    (h : φ.ker = ψ.ker) : φ.range ≃* ψ.range :=
  (QuotientGroup.quotientKerEquivRange φ).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientKerEquivRange ψ))

end Generic

section NatMat2

variable {K : Type*} [Field K] {m : ℕ}

theorem natMat_mul (b : Bool) (u v : GL (Fin m) K) :
    natMat b (u * v) = natMat b u * natMat b v := by
  cases b
  · simp [natMat]
  · simp only [natMat, ↓reduceIte, Units.val_mul]
    rw [Matrix.mul_inv_rev, Matrix.transpose_mul]

theorem natMat_injective (b : Bool) {u v : GL (Fin m) K} (h : natMat b u = natMat b v) :
    u = v := by
  have h1 : natMat b (u * v⁻¹) = 1 := by
    rw [natMat_mul, h, ← natMat_mul, mul_inv_cancel, natMat_one]
  exact mul_inv_eq_one.1 (eq_one_of_natMat h1)

end NatMat2

/-- **The selected classical product acts on each argument by a large classical group in natural
coordinates** (`thm:large-component`, items 3 and 4, `thm:large-component`, for the joint action of
`H` on `V_0 ⊕ V_1 ⊕ V_2`, as stated at `tensor:pairing-map-its-parameters`; the exit shape of Step G2, `tensor:degree-two-exit`).

There is `C₁` such that for every `C ≥ C₁`, on every call `f` with the hypotheses of
`W11Deep.g6_cover` (the invariant, initialized, irreducible arguments without permuted
decomposition, three large classical components of multiplicity one), for every representation
`ρ` with the listed matrices and every `k < 3`, there are a finite field `K` of characteristic
`p`, an additive isomorphism `e : V_k ≅ K^n`, a homomorphism `π : D̂ → GL(n, K)` from the
preimage `D̂` of the selected classical product, and a bit `b`, such that the image of `π` is a
classical group in natural coordinates with `n ≥ 64`, its central quotient has order
`> p^{C d₀}`, and `e (ρ_k(h) v) = π(h) e(v)` (`b = false`) or `(π(h)⁻¹)ᵀ e(v)` (`b = true`).

Proof. `W11Deep.g6_cover` gives the explicit central product `cp` (valid, stable factors), the
factor `j_k`, the bit `b_k` and `e_k`, such that every `h ∈ D̂` acts on `V_k` as some element `x`
of the cover acts through the natural (or dual) module of `G_{j_k}`, and every element of the
cover arises. The matrix `natMat b_k (x_{j_k})` is determined by `h` (`e_k` is bijective), and
`natMat b_k` is injective and multiplicative, so `π(h) := x_{j_k}` is a homomorphism; its image is
`G_{j_k}` (realise `Pi.mulSingle`), a classical group in the stable range
(`W3R4.isClassical_stable`), quasisimple by `Cited.kleidmanLiebeck90_classical_quasisimple`.
For the size: `π` and the action `ψ : D̂ → H_k` on `V_k` have the same kernel, so
`ψ(D̂) ≅ π(D̂)` (`rangeEquivOfKer`) is quasisimple. The large local component `S` of `V_k`
(`W11Deep.LargeCl`) is normal and quasisimple in `H_k`, with `|S/Z(S)| > p^{C d₀}`, and
`S ≤ ψ(D̂)` (`arg_D_cont`, the containment inside `W13Cover.arg_D`); a normal subgroup of the
quasisimple `ψ(D̂)` that is not central is all of it, so `S = ψ(D̂)` and
`|π(D̂)/Z| = |S/Z(S)| > p^{C d₀}` (`card_cq_congr`). -/
theorem arg_natural : ∃ C₁ : ℕ, ∀ C ≥ C₁, ∀ (R : TRoot) (f : CallSt),
    TInv R f → Initialized f → (∀ k < 3, IrredArg f k) → (∀ k < 3, PrimArg f k) →
    (∀ k < 3, ¬ GroupIso.W7Deep.G5Paper C f k) → GroupIso.W11Deep.G2Exit C f →
    ∀ [Fact f.1.field.p.Prime]
      (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))),
      f.1.RepOK (decFp (pOf f)) ρ → ∀ k : Fin 3,
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K (pOf f)) (n : ℕ)
        (e : (Fin (f.1.d k) → ZMod (pOf f)) ≃+ (Fin n → K))
        (π : ↥(GroupIso.W12Cubic.Dh C f ρ) →* GL (Fin n) K) (b : Bool),
        IsClassicalMatrixGroup 64 0 π.range ∧
        pOf f ^ (C * origDim f) < Nat.card (↥π.range ⧸ Subgroup.center ↥π.range) ∧
        ∀ (h : ↥(GroupIso.W12Cubic.Dh C f ρ)) v,
          e (ρ k h *ᵥ v) = natMat b (π h) *ᵥ e v := by
  classical
  refine ⟨GroupIso.W9Deep.lcC1, fun C hC R f hf hini hirr hprim hnp hex _ ρ hρ k => ?_⟩
  obtain ⟨cp, hcp, hst, j, b, e, hDC, hCD⟩ :=
    GroupIso.W11Deep.g6_cover hf hC hini hirr hprim hex hnp ρ hρ
  -- the field of the factor `j k`
  have hF : cp.factors[j k] ∈ cp.factors := List.getElem_mem _
  obtain ⟨hFv, hFp⟩ := hcp.factors _ hF
  have : Fact (cp.factors[j k]).field.p.Prime := ⟨hFv.field.prime⟩
  have : Fact (Irreducible (cp.factors[j k]).field.toPoly) := ⟨hFv.field.irreducible⟩
  have : Module.Finite (ZMod (cp.factors[j k]).field.p) (cp.factors[j k]).K :=
    Module.Finite.of_basis (GroupIso.FqLA.powBasis hFv.field)
  have : Finite (cp.factors[j k]).K := Module.finite_of_finite (ZMod (cp.factors[j k]).field.p)
  let _ : Fintype (cp.factors[j k]).K := Fintype.ofFinite _
  have hchar : CharP (cp.factors[j k]).K (pOf f) := by
    have : CharP (cp.factors[j k]).K (cp.factors[j k]).field.p :=
      charP_of_injective_algebraMap (algebraMap (ZMod (cp.factors[j k]).field.p)
        (cp.factors[j k]).K).injective _
    refine ⟨fun x => ?_⟩
    show _ ↔ f.1.field.p ∣ x
    rw [← hFp]
    exact CharP.cast_eq_zero_iff _ _ x
  -- the action of the factor `j k` on `V_k`
  have hnat : ∀ x : cp.Cover,
      GroupIso.Deg2.Alg.natActD cp (j k) (b k) x = natMat (b k) ((x (j k)).1) := by
    intro x
    cases hb : b k <;> simp [GroupIso.Deg2.Alg.natActD, natMat, Matrix.coe_units_inv]
  have hx : ∀ h : ↥(GroupIso.W12Cubic.Dh C f ρ), ∃ x : cp.Cover,
      ∀ v, e k (ρ k h *ᵥ v) = natMat (b k) ((x (j k)).1) *ᵥ e k v := fun h => by
    obtain ⟨x, hx⟩ := hDC h h.2
    exact ⟨x, fun v => by rw [hx k v, hnat]⟩
  let π0 : ↥(GroupIso.W12Cubic.Dh C f ρ) → GL (Fin (cp.factors[j k]).n) (cp.factors[j k]).K :=
    fun h => ((Classical.choose (hx h)) (j k)).1
  have hπ0 : ∀ (h : ↥(GroupIso.W12Cubic.Dh C f ρ)) v,
      e k (ρ k h *ᵥ v) = natMat (b k) (π0 h) *ᵥ e k v :=
    fun h => Classical.choose_spec (hx h)
  have hπ0mem : ∀ h, π0 h ∈ (cp.factors[j k]).group := fun h => ((Classical.choose (hx h)) (j k)).2
  -- uniqueness of the matrix
  have huniq : ∀ (h : ↥(GroupIso.W12Cubic.Dh C f ρ)) (M : Matrix (Fin (cp.factors[j k]).n)
      (Fin (cp.factors[j k]).n) (cp.factors[j k]).K), (∀ v, e k (ρ k h *ᵥ v) = M *ᵥ e k v) →
      natMat (b k) (π0 h) = M := by
    intro h M hM
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    obtain ⟨v, rfl⟩ := (e k).surjective y
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← hπ0, hM]
  have hmul : ∀ g h : ↥(GroupIso.W12Cubic.Dh C f ρ), π0 (g * h) = π0 g * π0 h := by
    intro g h
    refine natMat_injective (b k) ?_
    rw [natMat_mul]
    refine huniq _ _ fun v => ?_
    rw [Subgroup.coe_mul, map_mul, ← mulVec_mulVec, hπ0, hπ0, mulVec_mulVec]
  let π : ↥(GroupIso.W12Cubic.Dh C f ρ) →* GL (Fin (cp.factors[j k]).n) (cp.factors[j k]).K :=
    MonoidHom.mk' π0 hmul
  have hπ : ∀ h : ↥(GroupIso.W12Cubic.Dh C f ρ), π h = π0 h := fun _ => rfl
  -- the image of `π` is the factor
  have hrange : π.range = (cp.factors[j k]).group := by
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      exact hπ0mem h
    · intro g hg
      obtain ⟨h, hD, hh⟩ := hCD (Pi.mulSingle (j k) ⟨g, hg⟩)
      refine ⟨⟨h, hD⟩, natMat_injective (b k) ?_⟩
      rw [hπ]
      refine huniq _ _ fun v => ?_
      rw [hh k v, hnat, Pi.mulSingle_eq_same]
  have hcl : IsClassicalMatrixGroup 64 0 π.range := by
    rw [hrange]
    exact GroupIso.MatrixGroup.LCLink.isClassicalMatrixGroup_mono (Nat.zero_le _)
      (GroupIso.Deg2.W3R4.isClassical_stable _ hFv (hst _ hF))
  -- the size: the image of `D̂` on `V_k` is the large local component
  have hv := hf.ok.1.2.2
  have hk3 : (k : ℕ) < 3 := k.2
  have hmult : ∀ sg w, GroupIso.W6Deep.locK f.1 k = some (sg, w) → w.length < 2 := by
    intro sg w hloc
    by_contra h2
    obtain ⟨-, -, -, hcls, hbig⟩ := hex k hk3
    exact hnp k hk3 ⟨sg, w, hloc, hcls, hbig, by omega⟩
  obtain ⟨hle, hSn, hSq, hSbig, hcont⟩ := arg_D_cont hf hk3 (hirr k hk3) (hprim k hk3) hC hini
    (hex k hk3) hmult hρ
  have hψmem : ∀ h : ↥(GroupIso.W12Cubic.Dh C f ρ),
      GroupIso.W5Deep.rhoU ρ k h ∈ (GroupIso.W5Deep.matK f.1 k).H :=
    fun h => (GroupIso.W5Deep.mem_matK_iff hρ hv.reps_len hv.perms
      (GroupIso.W5Deep.k_lt_dims hf hk3) _).2 ⟨_, rfl⟩
  let ψ : ↥(GroupIso.W12Cubic.Dh C f ρ) →* (GroupIso.W5Deep.matK f.1 k).H :=
    ((GroupIso.W5Deep.rhoU ρ k).comp (GroupIso.W12Cubic.Dh C f ρ).subtype).codRestrict _ hψmem
  have hker : ψ.ker = π.ker := by
    ext h
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    have e1 : ψ h = 1 ↔ ρ k h = 1 := by
      have e0 : ((GroupIso.W5Deep.rhoU ρ k h : GLin (ZMod f.1.field.p)
          (Fin (f.1.d k) → ZMod f.1.field.p)) : (Fin (f.1.d k) → ZMod f.1.field.p) →ₗ[ZMod
            f.1.field.p] (Fin (f.1.d k) → ZMod f.1.field.p)) = Matrix.toLin' (ρ k h) :=
        GroupIso.W5Deep.rhoU_apply ρ k h
      have eψ : ψ h = 1 ↔ GroupIso.W5Deep.rhoU ρ k h = 1 :=
        ⟨fun h1 => congrArg Subtype.val h1, fun h1 => Subtype.ext h1⟩
      rw [eψ]
      constructor
      · intro h1
        rw [h1, Units.val_one] at e0
        exact Matrix.toLin'.injective (e0.symm.trans Matrix.toLin'_one.symm)
      · intro h1
        rw [h1, Matrix.toLin'_one] at e0
        exact Units.ext e0
    rw [e1]
    constructor
    · intro hh
      refine eq_one_of_natMat (b := b k) ?_
      rw [hπ]
      refine huniq h 1 fun v => ?_
      rw [hh, one_mulVec, one_mulVec]
    · intro hh
      refine Matrix.toLin'.injective (LinearMap.ext fun v => (e k).injective ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_one, LinearMap.id_apply, hπ0, ← hπ, hh, natMat_one,
        one_mulVec]
  let E : ψ.range ≃* π.range := rangeEquivOfKer ψ π hker
  have hTq : IsQuasisimple ψ.range := isQuasisimple_of_mulEquiv E
    (Cited.kleidmanLiebeck90_classical_quasisimple _ _ _ hcl)
  -- the local component `S` lies in the image `T` of `D̂`, hence equals it
  have hST : (GroupIso.W13Cover.locIncl f k hle).range ≤ ψ.range := by
    rintro _ ⟨⟨q, hq⟩, rfl⟩
    obtain ⟨h, hD, hhq⟩ := hcont q hq
    exact ⟨⟨h, hD⟩, Subtype.ext hhq⟩
  have hSeq : (GroupIso.W13Cover.locIncl f k hle).range = ψ.range := by
    rcases hTq.eq_or_commute hST (fun t _ s hs => hSn.conj_mem s hs t) with h | h
    · exact h
    · exfalso
      obtain ⟨x, hx, y, hy, hxy⟩ := hSq.exists_ne_comm
      exact hxy (h x hx y (hST hy))
  rw [hSeq] at hSbig
  refine ⟨(cp.factors[j k]).K, inferInstance, inferInstance, hchar, (cp.factors[j k]).n, e k, π,
    b k, hcl, ?_, fun h v => hπ0 h v⟩
  rw [← card_cq_congr E]
  exact hSbig

end GroupIso.W20KerR
