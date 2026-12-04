import GroupIso.MatrixGroup.LC.LocalPre

/-!
# `thm:large-component`, item 1: the standard constituent in coordinates

`thm:large-component`, `app:matrix-components`: the local component acts on its constituent `X` (a simple
submodule of the block found by `app:matrix-homogeneous`) in the coordinates `W ≅ X^{⊕ m}`, with
the same matrices on every copy, and `X` is a standard module.

* `StdConstituentAt`: `ConstituentIs … IsStandardModule` with the dimension of `X` as a
  parameter (`constituentIs_iff`).
* `stdConstituent_of_homog` (proved): the matrices of the local component on `X`, in the basis
  listed by `app:matrix-homogeneous`, give the constituent; standardness transfers from any
  representation of the local component on `X` that is standard.
-/

namespace GroupIso.MatrixGroup.LC

open Matrix

variable {p d ds : ℕ}

/-- `ConstituentIs … IsStandardModule` with the dimension `N` of the constituent explicit. -/
def StdConstituentAt (L : Submodule (ZMod p) (Vec p d)) (A Ker : Subgroup (GLin (ZMod p) (Vec p d)))
    (w : List (List FVec)) (N : ℕ) : Prop :=
  ∃ x : A →* Matrix (Fin N) (Fin N) (ZMod p),
    (∀ s : A, ∀ a < coordM w, ∀ k : Fin N,
      ((s : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (coordVec (p := p) w a k) -
        ∑ l : Fin N, x s l k • coordVec (p := p) w a l ∈ L) ∧
    ∃ _ : (Ker.subgroupOf A).Normal,
      ∃ ρ : (A ⧸ Ker.subgroupOf A) →* (Vec p N →ₗ[ZMod p] Vec p N),
        (∀ s : A, ρ (QuotientGroup.mk s) = Matrix.toLin' (x s)) ∧ IsStandardModule ρ

theorem constituentIs_iff (L : Submodule (ZMod p) (Vec p d))
    (A Ker : Subgroup (GLin (ZMod p) (Vec p d))) (w : List (List FVec)) :
    ConstituentIs L A Ker w (fun ρ => IsStandardModule ρ) ↔
      StdConstituentAt L A Ker w (coordN w) := Iff.rfl

variable [Fact p.Prime]

set_option maxHeartbeats 400000 in
/-- **The standard constituent in multiplicity coordinates** (`app:matrix-components`). Let `A` act
on `U/L` through `ψA : A → GL(d_s, p)` in the coordinates `bas` (so `q (lift y) ≡ lift (ψA q y)`
modulo `L`), with image in `S` and `A/Ker ≅ S` through `σ`. Let `X = span(xb)` (a basis `xb`)
carry a standard representation `ρJ` of `S` by restriction, and let the listed maps `F_a`
(`d_s × n` matrices) be `S`-equivariant from `X` (in the basis `xb`) to `F_p^{d_s}`, with
`w a k = lift (F_a e_k)`. Then `A` acts on every copy by the matrices of `ψA` on `X`, and this
representation is standard. -/
theorem stdConstituent_of_homog {L : Submodule (ZMod p) (Vec p d)}
    {bas : Fin ds → Vec p d} {A Ker : Subgroup (GLin (ZMod p) (Vec p d))}
    {S : Subgroup (GLin (ZMod p) (Vec p ds))} (ψA : A →* GLin (ZMod p) (Vec p ds))
    (hrel : ∀ (q : A) (y : Vec p ds),
      ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d) (liftL bas y) -
        liftL bas (((ψA q : GLin (ZMod p) (Vec p ds)) : Vec p ds →ₗ[ZMod p] Vec p ds) y) ∈ L)
    (hS : ∀ q, ψA q ∈ S) (hKer : (Ker.subgroupOf A).Normal)
    (σ : A ⧸ Ker.subgroupOf A ≃* S)
    (hσ : ∀ q, (σ (QuotientGroup.mk q) : GLin (ZMod p) (Vec p ds)) = ψA q)
    (xb : List FVec)
    (hind : LinearIndependent (ZMod p) fun k : Fin xb.length => decVec (decFp p) ds xb[k])
    (ρJ : S →* (Submodule.span (ZMod p) (Set.range fun k : Fin xb.length =>
        decVec (decFp p) ds xb[k]) →ₗ[ZMod p]
        Submodule.span (ZMod p) (Set.range fun k : Fin xb.length =>
        decVec (decFp p) ds xb[k])))
    (hρJ : ∀ (s : S) (x : Submodule.span (ZMod p) (Set.range fun k : Fin xb.length =>
        decVec (decFp p) ds xb[k])),
      ((ρJ s x : _) : Vec p ds) = ((s : GLin (ZMod p) (Vec p ds)) : Vec p ds →ₗ[ZMod p] Vec p ds) x)
    (hstd : IsStandardModule ρJ) (Fs : List FMat)
    (hF : ∀ F ∈ Fs, ∀ s ∈ S, ∀ y y', basisMap (d := ds) xb y' =
      (s : Vec p ds →ₗ[ZMod p] Vec p ds) (basisMap (d := ds) xb y) →
      (s : Vec p ds →ₗ[ZMod p] Vec p ds) (decMat (decFp p) ds xb.length F *ᵥ y) =
        decMat (decFp p) ds xb.length F *ᵥ y')
    (w : List (List FVec)) (hM : coordM w = Fs.length)
    (hw : ∀ a (ha : a < Fs.length) (k : Fin xb.length),
      coordVec (p := p) w a k = liftL bas (decMat (decFp p) ds xb.length Fs[a] *ᵥ Pi.single k 1)) :
    StdConstituentAt L A Ker w xb.length := by
  obtain ⟨bX, hbX⟩ : ∃ bX : Module.Basis (Fin xb.length) (ZMod p) (Submodule.span (ZMod p)
      (Set.range fun k : Fin xb.length => decVec (decFp p) ds xb[k])),
      ∀ k, (bX k : Vec p ds) = decVec (decFp p) ds xb[k] :=
    ⟨Module.Basis.span hind, fun k => Module.Basis.coe_span_apply hind k⟩
  -- the induced map to `S`
  obtain ⟨χ, hχ⟩ : ∃ χ : A →* S, ∀ q, (χ q : GLin (ZMod p) (Vec p ds)) = ψA q :=
    ⟨{ toFun := fun q => ⟨ψA q, hS q⟩
       map_one' := Subtype.ext (map_one ψA)
       map_mul' := fun a b => Subtype.ext (map_mul ψA a b) }, fun q => rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : A →* Matrix (Fin xb.length) (Fin xb.length) (ZMod p),
      ∀ q, x q = LinearMap.toMatrix bX bX (ρJ (χ q)) :=
    ⟨(LinearMap.toMatrixAlgEquiv bX).toRingEquiv.toMonoidHom.comp (ρJ.comp χ), fun q => rfl⟩
  -- the basis expansion of the image of a basis vector
  have hcol : ∀ (q : A) (k : Fin xb.length),
      ((ψA q : GLin (ZMod p) (Vec p ds)) : Vec p ds →ₗ[ZMod p] Vec p ds)
        (decVec (decFp p) ds xb[k]) = ∑ l, x q l k • decVec (decFp p) ds xb[l] := by
    intro q k
    have h1 := bX.sum_repr (ρJ (χ q) (bX k))
    have h2 := congrArg (fun z : Submodule.span (ZMod p)
      (Set.range fun k : Fin xb.length => decVec (decFp p) ds xb[k]) => (z : Vec p ds)) h1
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    have h3 : ((ψA q : GLin (ZMod p) (Vec p ds)) : Vec p ds →ₗ[ZMod p] Vec p ds)
        (decVec (decFp p) ds xb[k]) = ((ρJ (χ q) (bX k) : _) : Vec p ds) := by
      rw [hρJ, hbX, hχ]
    rw [h3, ← h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hx, LinearMap.toMatrix_apply, hbX]
  -- the equivariance on the copies
  have hcopy : ∀ (q : A) (a : ℕ) (ha : a < Fs.length) (k : Fin xb.length),
      ((ψA q : GLin (ZMod p) (Vec p ds)) : Vec p ds →ₗ[ZMod p] Vec p ds)
          (decMat (decFp p) ds xb.length Fs[a] *ᵥ Pi.single k 1) =
        ∑ l, x q l k • (decMat (decFp p) ds xb.length Fs[a] *ᵥ Pi.single l 1) := by
    intro q a ha k
    have hb1 : basisMap (p := p) (d := ds) xb (Pi.single k 1) = decVec (decFp p) ds xb[k] := by
      unfold basisMap
      rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
      simp
    have hb2 : basisMap (p := p) (d := ds) xb (fun l => x q l k) =
        ∑ l, x q l k • decVec (decFp p) ds xb[l] := rfl
    have heq := hF Fs[a] (List.getElem_mem ha) (ψA q) (hS q) (Pi.single k 1)
      (fun l => x q l k) (by rw [hb1, hb2, hcol])
    rw [heq]
    have : (fun l => x q l k) = ∑ l, x q l k • (Pi.single l 1 : Fin xb.length → ZMod p) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    rw [this, Matrix.mulVec_sum]
    simp [Matrix.mulVec_smul]
  refine ⟨x, fun q a ha k => ?_, hKer, ?_⟩
  · rw [hM] at ha
    have h1 := hrel q (decMat (decFp p) ds xb.length Fs[a] *ᵥ Pi.single k 1)
    rw [hcopy q a ha k, map_sum] at h1
    rw [hw a ha k]
    convert h1 using 2
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hw a ha l, map_smul]
  · -- the representation on `F_p^n` through the quotient
    have hK1 : ∀ q : A, q ∈ Ker.subgroupOf A → (Matrix.toLinAlgEquiv' (R := ZMod p)
        (n := Fin xb.length)).toRingEquiv.toMonoidHom.comp x q = 1 := by
      intro q hq
      have h1 : σ (QuotientGroup.mk q) = 1 := by
        rw [(QuotientGroup.eq_one_iff q).2 hq, map_one]
      have h2 : ψA q = 1 := by rw [← hσ q, h1]; rfl
      have h3 : χ q = 1 := Subtype.ext (by rw [hχ, h2]; rfl)
      simp [hx, h3]
    let ρ : (A ⧸ Ker.subgroupOf A) →* (Vec p xb.length →ₗ[ZMod p] Vec p xb.length) :=
      QuotientGroup.lift (Ker.subgroupOf A)
        ((Matrix.toLinAlgEquiv' (R := ZMod p) (n := Fin xb.length)).toRingEquiv.toMonoidHom.comp x)
        (fun q hq => hK1 q hq)
    refine ⟨ρ, fun q => rfl, ?_⟩
    refine isStandardModule_transport σ bX.equivFun (fun g y => ?_) hstd
    induction g using QuotientGroup.induction_on with
    | H q =>
      have hσq : σ (QuotientGroup.mk q) = χ q := Subtype.ext ((hσ q).trans (hχ q).symm)
      show Matrix.toLin' (x q) y = _
      rw [Matrix.toLin'_apply, hσq, hx]
      have := LinearMap.toMatrix_mulVec_repr bX bX (ρJ (χ q)) (bX.equivFun.symm y)
      rw [show (bX.repr (bX.equivFun.symm y) : Fin xb.length → ZMod p) = y by
        rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]] at this
      rw [this, Module.Basis.equivFun_apply]

end GroupIso.MatrixGroup.LC
