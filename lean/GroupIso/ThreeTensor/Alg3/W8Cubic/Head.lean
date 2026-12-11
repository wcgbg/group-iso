import GroupIso.ThreeTensor.Alg3.W8Cubic.FpCover
import GroupIso.ThreeTensor.Alg3.W5Cubic.H1
import GroupIso.ThreeTensor.Alg3.W7Cubic.Target

/-!
# Detection inside one target of a head instance

The statement of `GroupIso.W4Cubic.target_simple_detect` (`cubic:detection`
for the simple types occurring in one target), proved as `tgt_detect` from the detection for the
cover of the central product (`fp_detect`), as `GroupIso.W5Cubic.tgt_h1` is proved from
`fp_cubic_h1`:

1. the coordinate target and its denominator are the Mathlib cubic module of the contragredient
   representations and its pairing submodule (`W5Cubic.tΨ_L`, `W5Cubic.tΨ_Psp`);
2. its three tensor factors are natural or dual modules of the cover `∏ G_i` of the central
   product of `HeadInst.Valid.classical` (`slot_cover'`, with the factor and the bit explicit);
3. `Ĥ` and `∏ G_i` induce the same transformations (`cubic:detection`: "pulling back through a
   specified central-product quotient changes neither invariant subspaces nor Hom spaces"), so
   simple subquotients, equivariant maps and the pairing submodule are the same for both, and an
   element `c` of the group algebra of `Ĥ` acts as its image `c'` under a section `Ĥ → ∏ G_i`;
4. `c` annihilates the components of degree at most two of `W₂`, so `c'` annihilates the trivial
   module and the natural and dual modules of the factors and their prime-field tensor products
   (`killsNat_cover`, `killsPair_cover`, through the Kronecker coordinates `kronEquiv`).
-/

namespace GroupIso.W8Cubic

open Matrix GroupIso GroupIso.ThreeTensor GroupIso.ThreeTensor.Alg3 GroupIso.W7Cubic GroupIso.W4Cubic
open GroupIso.Classical GroupIso.Deg2
open scoped TensorProduct

section Generic

variable {F G G' V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Two families inducing the same sets of transformations have the same simple subquotients. -/
theorem sq_of_rel {A : G → V →ₗ[F] V} {B : G' → V →ₗ[F] V} (h₁ : ∀ g, ∃ x, A g = B x)
    (h₂ : ∀ x, ∃ g, A g = B x) {N P : Submodule F V} (hs : SQ A N P) : SQ B N P := by
  have hinv : ∀ X : Submodule F V, Inv A X ↔ Inv B X := fun X =>
    ⟨fun hX x v hv => by obtain ⟨g, hg⟩ := h₂ x; rw [← hg]; exact hX g v hv,
      fun hX g v hv => by obtain ⟨x, hx⟩ := h₁ g; rw [hx]; exact hX x v hv⟩
  exact ⟨hs.le, (hinv N).1 hs.invN, (hinv P).1 hs.invP,
    fun X h1 h2 h3 => hs.simple X h1 h2 ((hinv X).2 h3)⟩

/-- The action of `c` pushed forward along a map of the index sets. -/
theorem gact_mapDomain {A : G → V →ₗ[F] V} {B : G' → V →ₗ[F] V} (σ : G → G')
    (h : ∀ g, A g = B (σ g)) (c : G →₀ F) (v : V) :
    gact B (c.mapDomain σ) v = gact A c v := by
  unfold gact
  rw [Finsupp.sum_mapDomain_index (h := fun g a => a • B g v) (fun _ => zero_smul F _)
    (fun _ _ _ => add_smul _ _ _)]
  simp only [h]

theorem sum_mapDomain_id (σ : G → G') (c : G →₀ F) :
    ((c.mapDomain σ).sum fun _ a => a) = c.sum fun _ a => a :=
  Finsupp.sum_mapDomain_index (h := fun _ a => a) (fun _ => rfl) (fun _ _ _ => rfl)

end Generic

section Kron

variable {F G : Type} [Field F]

/-- `Σ c_g kron(A_g, 1) = 0` forces `Σ c_g A_g = 0`. -/
theorem sum_kron_one {a : ℕ} (A : G → Matrix (Fin a) (Fin a) F) (c : G →₀ F)
    (h : (c.sum fun g x => x • kron (A g) (1 : Matrix (Fin 1) (Fin 1) F)) = 0) :
    (c.sum fun g x => x • A g) = 0 := by
  ext i j
  have := congrFun (congrFun h (finProdFinEquiv (i, 0))) (finProdFinEquiv (j, 0))
  simpa [kron, Finsupp.sum, Matrix.sum_apply] using this

/-- `Σ c_g · 1 = 0` forces `Σ c_g = 0`. -/
theorem sum_smul_one {n : ℕ} (c : G →₀ F) (hn : 0 < n)
    (h : (c.sum fun _ x => x • (1 : Matrix (Fin n) (Fin n) F)) = 0) : (c.sum fun _ a => a) = 0 := by
  have e : (c.sum fun _ x => x • (1 : Matrix (Fin n) (Fin n) F)) = (c.sum fun _ a => a) • 1 := by
    rw [Finsupp.sum, Finsupp.sum, Finset.sum_smul]
  rw [e] at h
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simpa using this

/-- The Kronecker coordinates of `F^a ⊗ F^b`, turning `M ⊗ M'` into `kron M (kron M' 1)`. -/
noncomputable def kronPair (F : Type) [Field F] (a b : ℕ) :
    (Fin a → F) ⊗[F] (Fin b → F) ≃ₗ[F] (Fin (a * (b * 1)) → F) :=
  (TensorProduct.congr (LinearEquiv.refl F _) (kronOneEquiv (LinearEquiv.refl F (Fin b → F)))).trans
    (kronEquiv F a (b * 1))

theorem kronPair_map {a b : ℕ} (M : Matrix (Fin a) (Fin a) F) (M' : Matrix (Fin b) (Fin b) F)
    (t : (Fin a → F) ⊗[F] (Fin b → F)) :
    kronPair F a b (TensorProduct.map (Matrix.toLin' M) (Matrix.toLin' M') t) =
      kron M (kron M' (1 : Matrix (Fin 1) (Fin 1) F)) *ᵥ kronPair F a b t :=
  kron_coords (LinearEquiv.refl F _) (kronOneEquiv (LinearEquiv.refl F (Fin b → F)))
    (Matrix.toLin' M) (Matrix.toLin' M') M (kron M' 1) (fun x => by simp)
    (fun y => kronOneEquiv_map _ _ M' (fun x => by simp) y) t

end Kron

section Zlin

variable {p : ℕ} [Fact p.Prime]

/-- An additive equivalence of `F_p`-modules, as an `F_p`-linear equivalence. -/
noncomputable def zle {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
    [Module (ZMod p) Y] (e : X ≃+ Y) : X ≃ₗ[ZMod p] Y :=
  e.toLinearEquiv fun r x => addHom_zmod_smul e.toAddMonoidHom r x

@[simp] theorem zle_apply {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
    [Module (ZMod p) Y] (e : X ≃+ Y) (x : X) : zle (p := p) e x = e x := rfl

end Zlin

section Head

variable {y : HeadInst}

/-- **`W5Cubic.slot_cover` with the factor and the bit explicit.** The argument `X_s^*` of the
target slot `s = (k, d)` is, through `e'`, the natural (bit `false`) or dual module of the factor
`fac k`, with bit `dual k` for `d = true` and `!dual k` for `d = false`. -/
theorem slot_cover' [Fact y.p.Prime] (cp : CentralProductPres) (hcp : cp.Valid y.p)
    {ρN : NatRep y} (fac : Fin y.natDims.length → cp.ι) (dual : Fin y.natDims.length → Bool)
    (e : ∀ k : Fin y.natDims.length,
      (Fin (y.nd k) → ZMod y.p) ≃+ (Fin (cp.factors[fac k]).n → (cp.factors[fac k]).K))
    (k : Fin y.natDims.length) (d : Bool) :
    ∃ (N : cp.Cover →* Matrix (Fin (y.nd k)) (Fin (y.nd k)) (ZMod y.p))
      (e' : (Fin (y.nd k) → ZMod y.p) ≃+ (Fin (cp.factors[fac k]).n → (cp.factors[fac k]).K)),
      (∀ x v, e' (N x *ᵥ v) =
        Alg.natActD cp (fac k) (if d then dual k else !dual k) x *ᵥ e' v) ∧
      ∀ g x, (∀ v, e k (ρN k g *ᵥ v) =
          ThreeTensor.Alg.LocInst.natAct cp (fac k) (dual k) x *ᵥ e k v) →
        contra (slotHom y ρN (k.1, d)) g = N x := by
  set Nk := W5Cubic.coverMat (y := y) cp (fac k) (dual k) (e k)
  have hrel : ∀ g x, (∀ v, e k (ρN k g *ᵥ v) =
      ThreeTensor.Alg.LocInst.natAct cp (fac k) (dual k) x *ᵥ e k v) → ρN k g = Nk x := by
    intro g x h
    apply W5Cubic.mat_ext
    intro v
    apply (e k).injective
    rw [h v]
    exact (W5Cubic.coverMat_mulVec cp (fac k) (dual k) (e k) x v).symm
  cases d with
  | true =>
    refine ⟨Nk, e k, W5Cubic.coverMat_mulVec cp (fac k) (dual k) (e k), fun g x h => ?_⟩
    rw [slotHom]
    simp only [↓reduceIte, contra_apply, inv_inv, Matrix.transpose_transpose]
    exact hrel g x h
  | false =>
    obtain ⟨hfin, hchar⟩ := W5Cubic.factor_field cp hcp (fac k)
    obtain ⟨hFv, -⟩ := hcp.factors _ (List.getElem_mem (fac k).2)
    have : Fact (cp.factors[fac k]).field.p.Prime := ⟨hFv.field.prime⟩
    have : Fact (Irreducible (cp.factors[fac k]).field.toPoly) := ⟨hFv.field.irreducible⟩
    let _ : Fintype (cp.factors[fac k]).K := Fintype.ofFinite _
    obtain ⟨e', he'⟩ := W5Cubic.exists_trace_dual (p := y.p) (K := (cp.factors[fac k]).K) (e k)
    refine ⟨contra Nk, e', fun x w => ?_, fun g x h => ?_⟩
    · show e' ((Nk x⁻¹)ᵀ *ᵥ w) = Alg.natActD cp (fac k) (!dual k) x *ᵥ e' w
      rw [W5Cubic.natActD_not]
      exact he' _ _ (W5Cubic.coverMat_mulVec cp (fac k) (dual k) (e k) x⁻¹) w
    · rw [slotHom]
      simp only [Bool.false_eq_true, ↓reduceIte, contra_apply]
      rw [← rho_inv_eq, ← rho_inv_eq Nk, hrel g x h]

/-- The contragredient of a slot is the factor matrix of the opposite bit. -/
theorem contra_slotHom (hp : y.p.Prime) (ρN : NatRep y) (k : ℕ) (d : Bool) (g : y.base.H) :
    contra (slotHom y ρN (k, d)) g = factorMat y.p y.nd (fun k => ρN k g) ⟨k, !d, 0⟩ := by
  rw [contra_apply, ← rho_inv_eq, ← slot_factor hp ρN g ⟨k, !d, 0⟩]
  cases d <;> rfl

end Head

section Kill

variable {y : HeadInst} [Fact y.p.Prime] {cp : CentralProductPres} {ρN : NatRep y}
  {fac : Fin y.natDims.length → cp.ι} {dual : Fin y.natDims.length → Bool}
  {e : ∀ k : Fin y.natDims.length,
    (Fin (y.nd k) → ZMod y.p) ≃+ (Fin (cp.factors[fac k]).n → (cp.factors[fac k]).K)}

theorem exists_bit (t b : Bool) : ∃ d : Bool, (if d then t else !t) = b :=
  ⟨b == t, by cases b <;> cases t <;> rfl⟩

/-- A module of the cover with the same transformations as the matrices `N`, through `e'`. -/
theorem transport_nat {j : cp.ι} {b : Bool} {m : ℕ} {X : Type} [AddCommGroup X]
    [Module (ZMod y.p) X] {ρX : Representation (ZMod y.p) cp.Cover X}
    {eX : X ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)}
    (heX : ∀ x v, eX (ρX x v) = Alg.natActD cp j b x *ᵥ eX v)
    {N : cp.Cover →* Matrix (Fin m) (Fin m) (ZMod y.p)}
    {e' : (Fin m → ZMod y.p) ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)}
    (he' : ∀ x v, e' (N x *ᵥ v) = Alg.natActD cp j b x *ᵥ e' v) (x : cp.Cover) (v : X) :
    (eX.trans e'.symm) (ρX x v) = N x *ᵥ (eX.trans e'.symm) v := by
  apply e'.injective
  simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  rw [heX, he', AddEquiv.apply_symm_apply]

/-- **`c'` annihilates the natural and dual modules of the factors** (from the components
`[(k, d)]` of `W₂`). -/
theorem killsNat_cover (hcp : cp.Valid y.p) (σ : y.base.H → cp.Cover)
    (hσ : ∀ g, ∀ k : Fin y.natDims.length, ∀ v, e k (ρN k g *ᵥ v) =
      ThreeTensor.Alg.LocInst.natAct cp (fac k) (dual k) (σ g) *ᵥ e k v)
    (c : y.base.H →₀ ZMod y.p)
    (hc1 : ∀ k < y.natDims.length, ∀ d : Bool,
      (c.sum fun g a => a • compMat y.p y.nd (fun k => ρN k g) [⟨k, d, 0⟩]) = 0)
    (k : Fin y.natDims.length) : KillsNat cp (c.mapDomain σ) (fac k) := by
  intro b X _ _ ρX eX heX v
  obtain ⟨d, hd⟩ := exists_bit (dual k) b
  obtain ⟨N, e', he', hr⟩ := slot_cover' cp hcp (ρN := ρN) fac dual e k d
  rw [hd] at he'
  set Ψ := eX.trans e'.symm
  have hΨ : ∀ x v, Ψ (ρX x v) = W5Cubic.mRep N x (Ψ v) := fun x v => transport_nat heX he' x v
  have h0 : (c.sum fun g a => a • contra (slotHom y ρN (k.1, d)) g) = 0 := by
    simp only [contra_slotHom (Fact.out : y.p.Prime)]
    exact sum_kron_one _ c (hc1 k k.2 (!d))
  have key := gact_addHom (fun x => ρX x) (fun x => W5Cubic.mRep N x) Ψ.toAddMonoidHom hΨ
    (c.mapDomain σ) v
  rw [gact_mapDomain (A := fun g => Matrix.toLin' (contra (slotHom y ρN (k.1, d)) g)) σ
      (fun g => LinearMap.ext fun w => by
        rw [Matrix.toLin'_apply, W5Cubic.mRep_apply, hr g (σ g) (hσ g k)]), gact_toLin', h0,
    Matrix.zero_mulVec] at key
  apply Ψ.injective
  rw [map_zero]
  exact key.symm

/-- **`c'` annihilates the products of two natural or dual modules of the factors** (from the
components `[(k, d), (k', d')]` of `W₂`, in the Kronecker coordinates `kronPair`). -/
theorem killsPair_cover (hcp : cp.Valid y.p) (σ : y.base.H → cp.Cover)
    (hσ : ∀ g, ∀ k : Fin y.natDims.length, ∀ v, e k (ρN k g *ᵥ v) =
      ThreeTensor.Alg.LocInst.natAct cp (fac k) (dual k) (σ g) *ᵥ e k v)
    (c : y.base.H →₀ ZMod y.p)
    (hc2 : ∀ k < y.natDims.length, ∀ k' < y.natDims.length, ∀ d d' : Bool,
      (c.sum fun g a => a • compMat y.p y.nd (fun k => ρN k g) [⟨k, d, 0⟩, ⟨k', d', 0⟩]) = 0)
    (k k' : Fin y.natDims.length) : KillsPair cp (c.mapDomain σ) (fac k) (fac k') := by
  intro b b' X Y _ _ _ _ ρX ρY eX eY heX heY η
  obtain ⟨d, hd⟩ := exists_bit (dual k) b
  obtain ⟨d', hd'⟩ := exists_bit (dual k') b'
  obtain ⟨N, e', he', hr⟩ := slot_cover' cp hcp (ρN := ρN) fac dual e k d
  obtain ⟨N', e'', he'', hr'⟩ := slot_cover' cp hcp (ρN := ρN) fac dual e k' d'
  rw [hd] at he'
  rw [hd'] at he''
  set ΨX := eX.trans e'.symm
  set ΨY := eY.trans e''.symm
  let Ξ : X ⊗[ZMod y.p] Y ≃ₗ[ZMod y.p] (Fin (y.nd k * (y.nd k' * 1)) → ZMod y.p) :=
    (TensorProduct.congr (zle ΨX) (zle ΨY)).trans (kronPair (ZMod y.p) _ _)
  have hΞ : ∀ x t, Ξ ((ρX.tprod ρY) x t) =
      Matrix.toLin' (kron (N x) (kron (N' x) (1 : Matrix (Fin 1) (Fin 1) (ZMod y.p)))) (Ξ t) := by
    intro x t
    rw [Matrix.toLin'_apply]
    show kronPair (ZMod y.p) _ _ (TensorProduct.congr (zle ΨX) (zle ΨY) ((ρX.tprod ρY) x t)) =
      _ *ᵥ kronPair (ZMod y.p) _ _ (TensorProduct.congr (zle ΨX) (zle ΨY) t)
    rw [← kronPair_map]
    congr 1
    induction t using TensorProduct.inductionOn with
    | tmul u w =>
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, TensorProduct.congr_tmul,
        zle_apply, Matrix.toLin'_apply]
      rw [transport_nat heX he', transport_nat heY he'']
    | add s t hs ht => simp only [map_add, hs, ht]
  have hz : ∀ w : Fin (y.nd k * (y.nd k' * 1)) → ZMod y.p,
      gact (fun x => Matrix.toLin' (kron (N x) (kron (N' x)
        (1 : Matrix (Fin 1) (Fin 1) (ZMod y.p))))) (c.mapDomain σ) w = 0 := by
    intro w
    rw [gact_mapDomain (B := fun x => Matrix.toLin' (kron (N x) (kron (N' x)
        (1 : Matrix (Fin 1) (Fin 1) (ZMod y.p)))))
      (A := fun g => Matrix.toLin' (kron (contra (slotHom y ρN (k.1, d)) g)
        (kron (contra (slotHom y ρN (k'.1, d')) g) (1 : Matrix (Fin 1) (Fin 1) (ZMod y.p))))) σ
      (fun g => by rw [hr g (σ g) (hσ g k), hr' g (σ g) (hσ g k')]), gact_toLin']
    have h0 : (c.sum fun g a => a • kron (contra (slotHom y ρN (k.1, d)) g)
        (kron (contra (slotHom y ρN (k'.1, d')) g) (1 : Matrix (Fin 1) (Fin 1) (ZMod y.p)))) =
        0 := by
      simp only [contra_slotHom (Fact.out : y.p.Prime)]
      exact hc2 k k.2 k' k'.2 (!d) (!d')
    rw [h0, Matrix.zero_mulVec]
  have key := gact_addHom (fun x => (ρX.tprod ρY) x)
    (fun x => Matrix.toLin' (kron (N x) (kron (N' x) (1 : Matrix (Fin 1) (Fin 1) (ZMod y.p)))))
    Ξ.toAddEquiv.toAddMonoidHom hΞ (c.mapDomain σ) η
  rw [hz] at key
  apply Ξ.injective
  rw [map_zero]
  exact key.symm

end Kill

section Target

variable {y : HeadInst} {τ : Trip}

set_option maxHeartbeats 400000 in
/-- **Detection inside one target** (the statement of `GroupIso.W4Cubic.target_simple_detect`,
`cubic:detection`, with the hypothesis on `c` restricted to the components of
`W₂` that are used: the trivial component and the components with one or two factors). Proved
from `fp_detect` through the identification of the target with a cubic module of the cover of
the central product (as `GroupIso.W5Cubic.tgt_h1`). -/
theorem tgt_detect (hy : y.Valid) {ρN : NatRep y} (hρN : y.NatRepOK ρN)
    (c : y.base.H →₀ ZMod y.p)
    (hc0 : (c.sum fun g a => a • compMat y.p y.nd (fun k => ρN k g) []) = 0)
    (hc1 : ∀ k < y.natDims.length, ∀ d : Bool,
      (c.sum fun g a => a • compMat y.p y.nd (fun k => ρN k g) [⟨k, d, 0⟩]) = 0)
    (hc2 : ∀ k < y.natDims.length, ∀ k' < y.natDims.length, ∀ d d' : Bool,
      (c.sum fun g a => a • compMat y.p y.nd (fun k => ρN k g) [⟨k, d, 0⟩, ⟨k', d', 0⟩]) = 0)
    (hτ : TripOK y.natDims.length τ)
    {ρT : (i : ℕ) → (tgtInst y τ).base.H →*
      Matrix (Fin ((tgtInst y τ).base.d i)) (Fin ((tgtInst y τ).base.d i)) (ZMod y.p)}
    (hρT : (tgtInst y τ).base.RepOK (decFp y.p) ρT)
    (U U' : Submodule (ZMod y.p) (Fin (tgtInst y τ).base.D → ZMod y.p)) (hU'U : U' ≤ U)
    (hU : ∀ g : y.base.H, ∀ u ∈ U, (tgtInst y τ).base.L (ρT) g *ᵥ u ∈ U)
    (hU' : ∀ g : y.base.H, ∀ u ∈ U', (tgtInst y τ).base.L (ρT) g *ᵥ u ∈ U')
    (hsimple : ∀ X : Submodule (ZMod y.p) (Fin (tgtInst y τ).base.D → ZMod y.p), U' ≤ X → X ≤ U →
      (∀ g : y.base.H, ∀ x ∈ X, (tgtInst y τ).base.L (ρT) g *ᵥ x ∈ X) →
        X = U' ∨ X = U)
    (hcU : ∃ u ∈ U, (c.sum fun g a => a • ((tgtInst y τ).base.L (ρT) g *ᵥ u)) ∉ U') :
    ∃ f : Matrix (Fin (tgtInst y τ).base.D) (Fin (tgtInst y τ).base.D) (ZMod y.p),
      (∀ u ∈ U', f *ᵥ u ∈ (tgtInst y τ).base.Psp (decFp y.p)) ∧
      (∀ (g : y.base.H), ∀ u ∈ U, f *ᵥ ((tgtInst y τ).base.L (ρT) g *ᵥ u) -
        (tgtInst y τ).base.L (ρT) g *ᵥ (f *ᵥ u) ∈
          (tgtInst y τ).base.Psp (decFp y.p)) ∧
      ∃ u ∈ U, f *ᵥ u ∉ (tgtInst y τ).base.Psp (decFp y.p) := by
  have : Fact y.p.Prime := ⟨hy.base.1⟩
  have : Fact (tgtInst y τ).p.Prime := ⟨hy.base.1⟩
  have hρe := tgt_rep_eq τ hy hρN hτ hρT
  subst hρe
  have hρ := tgtRep_repOK τ hy hρN hτ
  obtain ⟨cp, hcp, hst, hOK⟩ := hy.classical
  obtain ⟨fac, dual, e, hsurj, hcov⟩ := hOK ρN hρN
  set ρ := tgtRep y τ ρN
  set k₀ : Fin y.natDims.length := ⟨τ.1.1, hτ.1⟩
  set k₁ : Fin y.natDims.length := ⟨τ.2.1.1, hτ.2.1⟩
  set k₂ : Fin y.natDims.length := ⟨τ.2.2.1, hτ.2.2⟩
  obtain ⟨N₀, e₀, he₀, hr₀⟩ := slot_cover' cp hcp (ρN := ρN) fac dual e k₀ τ.1.2
  obtain ⟨N₁, e₁, he₁, hr₁⟩ := slot_cover' cp hcp (ρN := ρN) fac dual e k₁ τ.2.1.2
  obtain ⟨N₂, e₂, he₂, hr₂⟩ := slot_cover' cp hcp (ρN := ρN) fac dual e k₂ τ.2.2.2
  let N₀' : cp.Cover →* Matrix (Fin ((tgtInst y τ).base.d 0)) (Fin ((tgtInst y τ).base.d 0))
    (ZMod (tgtInst y τ).p) := N₀
  let N₁' : cp.Cover →* Matrix (Fin ((tgtInst y τ).base.d 1)) (Fin ((tgtInst y τ).base.d 1))
    (ZMod (tgtInst y τ).p) := N₁
  let N₂' : cp.Cover →* Matrix (Fin ((tgtInst y τ).base.d 2)) (Fin ((tgtInst y τ).base.d 2))
    (ZMod (tgtInst y τ).p) := N₂
  -- related elements of `Ĥ` and of the cover
  let R : y.base.H → cp.Cover → Prop := fun g x =>
    ∀ k : Fin y.natDims.length, ∀ v, e k (ρN k g *ᵥ v) =
      ThreeTensor.Alg.LocInst.natAct cp (fac k) (dual k) x *ᵥ e k v
  have hM : ∀ g x, R g x → W5Cubic.mRep (W5Cubic.tM ρ 0) g = W5Cubic.mRep N₀' x ∧
      W5Cubic.mRep (W5Cubic.tM ρ 1) g = W5Cubic.mRep N₁' x ∧
      W5Cubic.mRep (W5Cubic.tM ρ 2) g = W5Cubic.mRep N₂' x := by
    intro g x h
    refine ⟨?_, ?_, ?_⟩
    · show Matrix.toLinAlgEquiv' (contra (slotHom y ρN (k₀.1, τ.1.2)) g) =
        Matrix.toLinAlgEquiv' (N₀ x)
      rw [hr₀ g x (h k₀)]
    · show Matrix.toLinAlgEquiv' (contra (slotHom y ρN (k₁.1, τ.2.1.2)) g) =
        Matrix.toLinAlgEquiv' (N₁ x)
      rw [hr₁ g x (h k₁)]
    · show Matrix.toLinAlgEquiv' (contra (slotHom y ρN (k₂.1, τ.2.2.2)) g) =
        Matrix.toLinAlgEquiv' (N₂ x)
      rw [hr₂ g x (h k₂)]
  set T := cubeRep (W5Cubic.mRep (W5Cubic.tM ρ 0)) (W5Cubic.mRep (W5Cubic.tM ρ 1))
    (W5Cubic.mRep (W5Cubic.tM ρ 2))
  set T' := cubeRep (W5Cubic.mRep N₀') (W5Cubic.mRep N₁') (W5Cubic.mRep N₂')
  have hJeq : pairingSub (W5Cubic.mRep (W5Cubic.tM ρ 0)) (W5Cubic.mRep (W5Cubic.tM ρ 1))
      (W5Cubic.mRep (W5Cubic.tM ρ 2)) =
      pairingSub (W5Cubic.mRep N₀') (W5Cubic.mRep N₁') (W5Cubic.mRep N₂') :=
    W5Cubic.pairingSub_eq_of_rel _ _ _ _ _ _
      (fun g => (hcov g).imp fun x hx => hM g x hx)
      (fun x => (hsurj x).imp fun g hg => hM g x hg)
  set J := pairingSub (W5Cubic.mRep (W5Cubic.tM ρ 0)) (W5Cubic.mRep (W5Cubic.tM ρ 1))
    (W5Cubic.mRep (W5Cubic.tM ρ 2))
  have hPsp := fun w => W5Cubic.tΨ_Psp (y := y) (τ := τ) hy hρ w
  have hact : ∀ g x, R g x → T g = T' x := by
    intro g x h
    obtain ⟨h0, h1, h2⟩ := hM g x h
    show TensorProduct.map (W5Cubic.mRep (W5Cubic.tM ρ 0) g)
        (TensorProduct.map (W5Cubic.mRep (W5Cubic.tM ρ 1) g) (W5Cubic.mRep (W5Cubic.tM ρ 2) g)) =
      TensorProduct.map (W5Cubic.mRep N₀' x)
        (TensorProduct.map (W5Cubic.mRep N₁' x) (W5Cubic.mRep N₂' x))
    rw [h0, h1, h2]
  -- a section of `Ĥ → ∏ G_i` on transformations
  let σ : y.base.H → cp.Cover := fun g => (hcov g).choose
  have hσ : ∀ g, R g (σ g) := fun g => (hcov g).choose_spec
  -- the subquotient on the target and on the Mathlib cubic module
  let A : y.base.H → (Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p) →ₗ[ZMod (tgtInst y τ).p]
      (Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p) :=
    fun g => Matrix.toLin' ((tgtInst y τ).base.L ρ g)
  let U₁ : Submodule (ZMod (tgtInst y τ).p) (Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p) := U
  let U'₁ : Submodule (ZMod (tgtInst y τ).p) (Fin (tgtInst y τ).base.D → ZMod (tgtInst y τ).p) :=
    U'
  let c₁ : (tgtInst y τ).base.H →₀ ZMod (tgtInst y τ).p := c
  have hsU : SQ A U₁ U'₁ :=
    ⟨hU'U, fun g u hu => hU g u hu, fun g u hu => hU' g u hu,
      fun X h1 h2 h3 => hsimple X h1 h2 fun g x hx => h3 g x hx⟩
  have hΨ : ∀ g w, W5Cubic.tΨ (A g w) = T g (W5Cubic.tΨ w) := fun g w => by
    rw [Matrix.toLin'_apply]
    exact W5Cubic.tΨ_L g w
  have hiso₁ := sqIso_of_equiv W5Cubic.tΨ hΨ U₁ U'₁
  have hs₁ := hsU.of_sqIso hiso₁ (Submodule.map_mono hU'U) (inv_map_equiv W5Cubic.tΨ hΨ hsU.invN)
    (inv_map_equiv W5Cubic.tΨ hΨ hsU.invP)
  have hs₂ : SQ (fun x => T' x) _ _ := sq_of_rel (fun g => ⟨σ g, hact g (σ g) (hσ g)⟩)
    (fun x => (hsurj x).imp fun g hg => hact g x hg) hs₁
  have hcA : ∃ u ∈ U₁, gact A c₁ u ∉ U'₁ := by
    obtain ⟨u, hu, h⟩ := hcU
    exact ⟨u, hu, fun h' => h h'⟩
  have hne : U₁ ≠ U'₁ := by
    intro he
    obtain ⟨u, hu, h⟩ := hcA
    exact h (he ▸ gact_mem hsU.invN c₁ hu)
  have hc₁ := gact_sqIso hsU.invN hiso₁ c₁ hcA
  obtain ⟨t, ht, hct⟩ := hc₁
  have hct' : gact (fun x => T' x) (c₁.mapDomain σ) t ∉
      Submodule.map W5Cubic.tΨ.toLinearMap U'₁ := by
    have e1 := gact_mapDomain (A := fun g => T g) (B := fun x => T' x) σ
      (fun g => hact g (σ g) (hσ g)) c₁ t
    intro h
    exact hct (e1 ▸ h)
  -- `c'` annihilates the degree-two modules of the cover
  have hc0' : ((c₁.mapDomain σ).sum fun _ a => a) = 0 := by
    refine (sum_mapDomain_id σ c₁).trans ?_
    exact sum_smul_one c (n := 1) Nat.one_pos hc0
  have hmem : ∀ j ∈ [fac k₀, fac k₁, fac k₂], ∃ k : Fin y.natDims.length, j = fac k := by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl
    exacts [⟨k₀, rfl⟩, ⟨k₁, rfl⟩, ⟨k₂, rfl⟩]
  have hc1' : ∀ j ∈ [fac k₀, fac k₁, fac k₂], KillsNat cp (c₁.mapDomain σ) j := by
    intro j hj
    obtain ⟨k, rfl⟩ := hmem j hj
    exact killsNat_cover hcp σ hσ c hc1 k
  have hc2' : ∀ j ∈ [fac k₀, fac k₁, fac k₂], ∀ j' ∈ [fac k₀, fac k₁, fac k₂],
      KillsPair cp (c₁.mapDomain σ) j j' := by
    intro j hj j' hj'
    obtain ⟨k, rfl⟩ := hmem j hj
    obtain ⟨k', rfl⟩ := hmem j' hj'
    exact killsPair_cover hcp σ hσ c hc2 k k'
  obtain ⟨φ, h1, h2, h3⟩ := fp_detect (p := (tgtInst y τ).p) hcp hst (W5Cubic.mRep N₀')
    (W5Cubic.mRep N₁') (W5Cubic.mRep N₂') (fac k₀) (fac k₁) (fac k₂) _ _ _ e₀ e₁ e₂
    he₀ he₁ he₂ (c₁.mapDomain σ) hc0' hc1' hc2' hs₂ (ne_of_sqIso hsU hne hiso₁) ⟨t, ht, hct'⟩
  -- back to `Ĥ`
  have hE : Emb (fun g => T g) (fun g => T g) (Submodule.map W5Cubic.tΨ.toLinearMap U₁)
      (Submodule.map W5Cubic.tΨ.toLinearMap U'₁) J φ := by
    refine ⟨fun x hx => hJeq ▸ h1 x hx, fun g x hx => ?_, ?_⟩
    · show φ (T g x) - T g (φ x) ∈ J
      rw [hact g (σ g) (hσ g), hJeq]
      exact h2 (σ g) x hx
    · obtain ⟨x, hx, hxJ⟩ := h3
      exact ⟨x, hx, fun h => hxJ (hJeq ▸ h)⟩
  obtain ⟨φ₁, hφ₁⟩ := emb_of_sqIso hsU.le hiso₁ hE
  have hE₂ := emb_post (B' := A) (J' := (tgtInst y τ).base.Psp (decFp (tgtInst y τ).p))
    W5Cubic.tΨ.symm.toLinearMap (fun g w => by
      apply W5Cubic.tΨ.injective
      simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      rw [hΨ, LinearEquiv.apply_symm_apply]) (fun w => by
      rw [LinearEquiv.coe_coe, hPsp, LinearEquiv.apply_symm_apply]) hφ₁
  obtain ⟨g1, g2, u, hu, hu'⟩ := hE₂
  refine ⟨LinearMap.toMatrix' (W5Cubic.tΨ.symm.toLinearMap ∘ₗ φ₁), fun v hv => ?_,
    fun g v hv => ?_, u, hu, ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact g1 v hv
  · rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact g2 g v hv
  · let u' : Fin (tgtInst y τ).base.D → ZMod y.p := u
    show LinearMap.toMatrix' (W5Cubic.tΨ.symm.toLinearMap ∘ₗ φ₁) *ᵥ u' ∉ _
    rw [LinearMap.toMatrix'_mulVec]
    exact hu'

end Target

end GroupIso.W8Cubic
