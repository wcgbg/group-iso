import GroupIso.Classical.NormRes.Dict
import GroupIso.Classical.GroupCohom
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index

/-!
# Restriction to a normal subgroup of invertible index

`family:normal-restriction` (`family:general-linear-cohomology-intertwining-maps`) in every degree, on Mathlib's `groupCohomology`:
`normal_restriction`, which proves `Classical.family_normal_restriction` (`Comparison.lean`).

The proof follows the paper, with homogeneous cochains (`Homog.lean`, `Dict.lean`). Let `L ⊴ K`
with `m = [K : L]` invertible in the coefficient field.

* `retr L : K → L`, `x ↦ x t_x⁻¹` with `t_x` the chosen representative of `xL = Lx`, is the map
  `r` of `family:normal-restriction` and satisfies `r(ℓx) = ℓ r(x)`. The paper also takes `t = 1` for the
  coset `L`, so that `r` fixes `L`; the argument below does not need this.
* `tr ρ L`: `(tr Ψ)(x) = Σ_{q ∈ K/L} t_q Ψ(t_q⁻¹ x)`. For an `L`-equivariant `Ψ` on `K`-tuples it
  is `K`-equivariant (`isEquiv_tr`), it commutes with `δ` (`hd_tr`), and it is multiplication by
  `m` on `K`-equivariant functions (`tr_of_isEquiv`). This is the averaging over `K/L` of
  `family:normal-restriction`, without the factor `m⁻¹`.
* Injectivity (`restriction_injective`): if the restriction of a `K`-cocycle `F` is `δE`, then
  the prism homotopy for `u = r` and `v = id` (`family:normal-restriction`) gives `F = δ(PF + r^*E)` with
  `PF + r^*E` equivariant for `L`; averaging gives `F = δ(m⁻¹ tr(PF + r^*E))`.
* Restricted classes are fixed (`conj_restriction`): for `g ∈ K`, `g` acts on the restriction of
  `F` by `ℓ ↦ F(ℓ g)`, and the prism homotopy for `ℓ ↦ ℓg` and `ℓ ↦ ℓ` (both `L`-equivariant)
  makes this cohomologous to `F|_L` (`family:normal-restriction`: for a `K`-equivariant `F`, the paper's
  maps `ℓ ↦ g⁻¹ℓ` and `ℓ ↦ g⁻¹ℓg` followed by multiplication by `g` give these two).
* Fixed classes are restrictions (`mem_range_of_fixed`): for a fixed `L`-cocycle `Φ`, the
  restriction of `tr(r^*Φ)` is `Σ_q t_q Φ(r(t_q⁻¹ ·))`; the prism homotopy for
  `ℓ ↦ r(t⁻¹ℓ)` and `ℓ ↦ t⁻¹ℓt` (which have the same twisted equivariance) shows that each term
  is cohomologous to `t_q · Φ`, which is cohomologous to `Φ` by hypothesis. So the restriction of
  `m⁻¹ tr(r^*Φ)` is cohomologous to `Φ` (`family:normal-restriction`).

The auxiliary declarations are in the namespace `GroupIso.Classical.P6NormRes`.
-/

namespace GroupIso.Classical.P6NormRes

open CategoryTheory groupCohomology

/-! ## The retraction `K → L` -/

section Retraction

variable {K : Type} [Group K] (L : Subgroup K) [hL : L.Normal]

/-- `r(x) = x t_x⁻¹ ∈ L`, where `t_x` is the chosen representative of the coset `xL = Lx`. -/
noncomputable def retr (x : K) : L :=
  ⟨x * (Quotient.out (x : K ⧸ L))⁻¹, by
    have h : (Quotient.out (x : K ⧸ L))⁻¹ * x ∈ L := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact hL.mem_comm h⟩

/-- `r(ℓx) = ℓ r(x)` for `ℓ ∈ L` (`family:normal-restriction`). -/
theorem retr_mul (ℓ : L) (x : K) : retr L ((ℓ : K) * x) = ℓ * retr L x := by
  have : (((ℓ : K) * x : K) : K ⧸ L) = (x : K ⧸ L) := by
    rw [QuotientGroup.eq]
    simpa [mul_assoc] using hL.conj_mem _ (inv_mem ℓ.2) x⁻¹
  apply Subtype.ext
  simp only [retr, Subgroup.coe_mul, this, mul_assoc]

end Retraction

/-! ## Averaging over `K/L` -/

section Transfer

variable {k K V : Type} [CommRing k] [Group K] [AddCommGroup V] [Module k V]
  (ρ : Representation k K V) (L : Subgroup K) [Fintype (K ⧸ L)]

/-- `(tr Ψ)(x) = Σ_{q ∈ K/L} t_q Ψ(t_q⁻¹ x)`, with `t_q` the chosen representative of `q`. -/
noncomputable def tr {n : ℕ} (Ψ : (Fin n → K) → V) : (Fin n → K) → V :=
  fun x => ∑ q : K ⧸ L, ρ (Quotient.out q) (Ψ fun i => (Quotient.out q)⁻¹ * x i)

/-- The average of an `L`-equivariant function is `K`-equivariant. -/
theorem isEquiv_tr {n : ℕ} {Ψ : (Fin n → K) → V}
    (hΨ : ∀ ℓ ∈ L, ∀ x, Ψ (fun i => ℓ * x i) = ρ ℓ (Ψ x)) : IsEquiv ρ (tr ρ L Ψ) := by
  intro g x
  simp only [tr, map_sum]
  rw [← Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (K ⧸ L))]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [MulAction.toPerm_apply]
  set t := Quotient.out q
  set t' := Quotient.out (g • q)
  have hmem : (g * t)⁻¹ * t' ∈ L := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rfl
  set ℓ := (g * t)⁻¹ * t'
  have ht' : t' = g * t * ℓ := (mul_inv_cancel_left (g * t) t').symm
  have h1 : (fun i => t'⁻¹ * (g * x i)) = fun i => ℓ⁻¹ * (t⁻¹ * x i) := by
    funext i; rw [ht']; group
  rw [h1, hΨ _ (inv_mem hmem)]
  rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
  congr 2
  rw [ht']
  group

/-- The average commutes with the homogeneous differential. -/
theorem hd_tr {n : ℕ} (Ψ : (Fin n → K) → V) : hd (tr ρ L Ψ) = tr ρ L (hd Ψ) := by
  funext x
  simp only [hd_apply, tr, map_sum, map_zsmul, Finset.smul_sum]
  exact Finset.sum_comm

/-- On `K`-equivariant functions the average is multiplication by `[K : L]`. -/
theorem tr_of_isEquiv {n : ℕ} {Ψ : (Fin n → K) → V} (hΨ : IsEquiv ρ Ψ) :
    tr ρ L Ψ = ((Fintype.card (K ⧸ L) : ℕ) : k) • Ψ := by
  funext x
  have : ∀ q : K ⧸ L, ρ (Quotient.out q) (Ψ fun i => (Quotient.out q)⁻¹ * x i) = Ψ x := by
    intro q
    rw [hΨ, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  simp only [tr, this, Finset.sum_const, Finset.card_univ, Pi.smul_apply, Nat.cast_smul_eq_nsmul]

theorem tr_zero {n : ℕ} : tr ρ L (0 : (Fin n → K) → V) = 0 := by
  funext x; simp [tr]

end Transfer

/-! ## The three steps -/

section Steps

variable {k K V : Type} [CommRing k] [Group K] [AddCommGroup V] [Module k V]
  (ρ : Representation k K V) (L : Subgroup K) [L.Normal]

theorem hd_smul {G : Type*} {n : ℕ} (c : k) (F : (Fin n → G) → V) : hd (c • F) = c • hd F := by
  funext x
  simp [hd_apply, Finset.smul_sum, smul_comm c]

theorem prism_zero_fun {X Y : Type*} (u v : X → Y) (n : ℕ) :
    prism u v n (0 : (Fin (n + 1) → Y) → V) = 0 := by
  have := prism_sub u v n (0 : (Fin (n + 1) → Y) → V) 0
  rwa [sub_self, sub_self] at this

/-- The prism homotopy applied to a cocycle: `F(u x) - F(v x) = δ(-P F)(x)`. -/
theorem prism_cocycle {X Y : Type*} (u v : X → Y) (n : ℕ) {F : (Fin (n + 1) → Y) → V}
    (hF : hd F = 0) (x : Fin (n + 1) → X) :
    F (u ∘ x) - F (v ∘ x) = hd (-prism u v n F) x := by
  have h := prism_homotopy u v n F x
  rw [hF, prism_zero_fun, Pi.zero_apply, add_zero] at h
  rw [hd_neg, Pi.neg_apply, h, neg_sub]

/-- The restriction of a homogeneous `K`-cochain to `L`-tuples. -/
def resH {n : ℕ} (F : (Fin n → K) → V) : (Fin n → L) → V := fun y => F fun i => (y i : K)

/-- **Restriction is injective on homogeneous cocycles** (`family:normal-restriction`): if the
restriction to `L` of a homogeneous `K`-cocycle `F` is a homogeneous `L`-coboundary and `[K : L]`
is invertible, then `F` is a homogeneous `K`-coboundary. -/
theorem restriction_injective [Fintype (K ⧸ L)] (hm : IsUnit ((Fintype.card (K ⧸ L) : ℕ) : k))
    {n : ℕ} {F : (Fin (n + 1) → K) → V} (hF : IsEquiv ρ F) (hdF : hd F = 0)
    (hres : IsCob (ρ.comp L.subtype) (resH L F)) : IsCob ρ F := by
  obtain ⟨E, hE, hE0, hFE⟩ := hres
  set u : K → K := fun x => (retr L x : K)
  set P := prism u id n F
  set Ψ : (Fin n → K) → V := P + fun x => E (retr L ∘ x)
  -- `F = δΨ`
  have hFΨ : F = hd Ψ := by
    funext x
    have h1 := prism_cocycle u id n hdF x
    rw [hd_neg, Pi.neg_apply, Function.id_comp] at h1
    have h2 : F (u ∘ x) = hd E (retr L ∘ x) := by rw [← hFE]; rfl
    simp only [Ψ, hd_add, Pi.add_apply, hd_comp (retr L) E]
    rw [← h2, ← neg_neg (hd P x), ← h1]
    abel
  -- `Ψ` is `L`-equivariant
  have hΨ : ∀ ℓ ∈ L, ∀ x, Ψ (fun i => ℓ * x i) = ρ ℓ (Ψ x) := by
    intro ℓ hℓ x
    have hP : P (fun i => ℓ * x i) = ρ ℓ (P x) := by
      refine prism_equivariant u id (ℓ * ·) (ℓ * ·) (fun y => ?_) (fun _ => rfl)
        (ρ ℓ).toAddMonoidHom n F F (fun y => hF ℓ y) x
      simp only [u]
      rw [show ℓ * y = ((⟨ℓ, hℓ⟩ : L) : K) * y from rfl, retr_mul]
      rfl
    have hr : (retr L ∘ fun i => ℓ * x i) = fun i => (⟨ℓ, hℓ⟩ : L) * (retr L ∘ x) i := by
      funext i
      exact retr_mul L ⟨ℓ, hℓ⟩ (x i)
    simp only [Ψ, Pi.add_apply, hP, hr, hE ⟨ℓ, hℓ⟩, map_add]
    rfl
  -- average
  obtain ⟨c, hc⟩ := hm.exists_left_inv
  refine ⟨c • tr ρ L Ψ, isEquiv_smul ρ c (isEquiv_tr ρ L hΨ), fun h0 => ?_, ?_⟩
  · subst h0
    have : Ψ = 0 := by
      simp only [Ψ, P, hE0 rfl]
      funext x
      simp [prism_zero]
    rw [this, tr_zero, smul_zero]
  · rw [hd_smul, hd_tr, ← hFΨ, tr_of_isEquiv ρ L hF, smul_smul, hc, one_smul]

/-- **Conjugation fixes restricted classes** (`family:normal-restriction`): for `g ∈ K`, the action of
`g` on the restriction of a homogeneous `K`-cocycle `F` differs from it by a homogeneous
`L`-coboundary. -/
theorem conj_restriction {n : ℕ} {F : (Fin (n + 1) → K) → V} (hF : IsEquiv ρ F) (hdF : hd F = 0)
    (g : K) :
    IsCob (ρ.comp L.subtype)
      ((fun y => ρ g (resH L F fun i => conjNormal L g (y i))) - resH L F) := by
  set u : L → K := fun ℓ => (ℓ : K) * g
  set v : L → K := fun ℓ => (ℓ : K)
  refine ⟨-prism u v n F, ?_, fun h0 => ?_, ?_⟩
  · intro ℓ y
    have := prism_equivariant u v (ℓ * ·) ((ℓ : K) * ·) (fun y => by simp [u, mul_assoc])
      (fun y => by simp [v]) (ρ ℓ).toAddMonoidHom n F F (fun y => hF ℓ y) y
    simp only [Pi.neg_apply, map_neg]
    congr 1
  · subst h0; simp [prism_zero]
  · funext y
    rw [← prism_cocycle u v n hdF y]
    simp only [Pi.sub_apply, resH]
    congr 1
    rw [← hF g]
    congr 1
    funext i
    simp [conjNormal, u, mul_assoc]

/-- **Fixed classes are restrictions** (`family:normal-restriction`): if a homogeneous `L`-cocycle `Φ`
is cohomologous to each of its conjugates and `[K : L]` is invertible, then it is cohomologous to
the restriction of the homogeneous `K`-cocycle `m⁻¹ tr(r^*Φ)`. -/
theorem mem_range_of_fixed [Fintype (K ⧸ L)] (c : k)
    (hc : c * ((Fintype.card (K ⧸ L) : ℕ) : k) = 1) {n : ℕ}
    {Φ : (Fin (n + 1) → L) → V} (hΦ : IsEquiv (ρ.comp L.subtype) Φ) (hdΦ : hd Φ = 0)
    (hfix : ∀ g : K, IsCob (ρ.comp L.subtype)
      ((fun y => ρ g (Φ fun i => conjNormal L g (y i))) - Φ)) :
    IsEquiv ρ (c • tr ρ L fun x => Φ (retr L ∘ x)) ∧
      hd (c • tr ρ L fun x => Φ (retr L ∘ x)) = 0 ∧
      IsCob (ρ.comp L.subtype) (resH L (c • tr ρ L fun x => Φ (retr L ∘ x)) - Φ) := by
  set Φ' : (Fin (n + 1) → K) → V := fun x => Φ (retr L ∘ x)
  have hΦ' : ∀ ℓ ∈ L, ∀ x, Φ' (fun i => ℓ * x i) = ρ ℓ (Φ' x) := by
    intro ℓ hℓ x
    have hr : (retr L ∘ fun i => ℓ * x i) = fun i => (⟨ℓ, hℓ⟩ : L) * (retr L ∘ x) i := by
      funext i
      exact retr_mul L ⟨ℓ, hℓ⟩ (x i)
    simp only [Φ', hr, hΦ ⟨ℓ, hℓ⟩]
    rfl
  have hdΦ' : hd Φ' = 0 := by
    simp only [Φ']
    rw [hd_comp (retr L) Φ, hdΦ]
    rfl
  refine ⟨isEquiv_smul ρ c (isEquiv_tr ρ L hΦ'), ?_, ?_⟩
  · rw [hd_smul, hd_tr, hdΦ', tr_zero, smul_zero]
  -- the restriction of `tr Φ'` is `Σ_q T_q`
  set T : K ⧸ L → (Fin (n + 1) → L) → V :=
    fun q y => ρ (Quotient.out q) (Φ (retr L ∘ fun i => (Quotient.out q)⁻¹ * (y i : K)))
  have hres : resH L (tr ρ L Φ') = ∑ q, T q := by
    funext y
    simp only [resH, tr, Finset.sum_apply, T, Φ']
  have hsum : resH L (c • tr ρ L Φ') - Φ = c • ∑ q, (T q - Φ) := by
    have : resH L (c • tr ρ L Φ') = c • resH L (tr ρ L Φ') := rfl
    rw [this, hres, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, hc, one_smul]
  rw [hsum]
  refine isCob_smul _ c (isCob_sum _ _ fun q _ => ?_)
  -- `T q - Φ = (T q - t·Φ) + (t·Φ - Φ)`
  set t := Quotient.out q
  have hsplit : T q - Φ = (T q - fun y => ρ t (Φ fun i => conjNormal L t (y i))) +
      ((fun y => ρ t (Φ fun i => conjNormal L t (y i))) - Φ) := by abel
  rw [hsplit]
  refine isCob_add _ ?_ (hfix t)
  -- the prism homotopy for `ℓ ↦ r(t⁻¹ℓ)` and `ℓ ↦ t⁻¹ℓt`
  set u : L → L := fun ℓ => retr L (t⁻¹ * ℓ)
  set v : L → L := fun ℓ => conjNormal L t ℓ
  refine ⟨fun y => ρ t ((-prism u v n Φ) y), ?_, fun h0 => ?_, ?_⟩
  · intro ℓ y
    have hu : ∀ ℓ' : L, u (ℓ * ℓ') = conjNormal L t ℓ * u ℓ' := by
      intro ℓ'
      simp only [u]
      rw [← retr_mul]
      congr 1
      simp [conjNormal, mul_assoc]
    have hv : ∀ ℓ' : L, v (ℓ * ℓ') = conjNormal L t ℓ * v ℓ' := fun ℓ' => map_mul _ _ _
    have := prism_equivariant u v (ℓ * ·) (conjNormal L t ℓ * ·) hu hv
      ((ρ.comp L.subtype) (conjNormal L t ℓ)).toAddMonoidHom n Φ Φ
      (fun y => hΦ (conjNormal L t ℓ) y) y
    simp only [Pi.neg_apply, map_neg]
    congr 1
    rw [show (fun i => ℓ * y i) = (ℓ * ·) ∘ y from rfl, this]
    show ρ t (ρ ((conjNormal L t ℓ : L) : K) (prism u v n Φ y)) =
      ρ (ℓ : K) (ρ t (prism u v n Φ y))
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    simp [conjNormal, mul_assoc]
  · subst h0; funext y; simp [prism_zero]
  · funext y
    have h := prism_cocycle u v n hdΦ y
    have hm : hd (fun y => ρ t ((-prism u v n Φ) y)) y = ρ t (hd (-prism u v n Φ) y) :=
      congrFun (hd_map (ρ t).toAddMonoidHom (-prism u v n Φ)) y
    rw [hm, ← h, map_sub]
    rfl

end Steps

/-! ## The lemma -/

/-- **`family:normal-restriction`**, in the form of
`Classical.family_normal_restriction`: for `L ⊴ K` finite with `[K : L]` invertible in `F`,
restriction `H^j(K, V) → H^j(L, V)` is injective and its image is the set of classes fixed by
every `conjCoh ρ L g j`. -/
theorem normal_restriction {F K V : Type} [Field F] [Group K] [Finite K] [AddCommGroup V]
    [Module F V] (ρ : Representation F K V) (L : Subgroup K) [L.Normal] (hL : (L.index : F) ≠ 0)
    (j : ℕ) :
    Function.Injective ((groupCohomology.resNatTrans F L.subtype j).app (Rep.of ρ)).hom ∧
      ∀ x : groupCohomology (Rep.of (ρ.comp L.subtype)) j,
        x ∈ Set.range ((groupCohomology.resNatTrans F L.subtype j).app (Rep.of ρ)).hom ↔
          ∀ g : K, (conjCoh ρ L g j).hom x = x := by
  classical
  have : Fintype (K ⧸ L) := Fintype.ofFinite _
  have hcard : ((Fintype.card (K ⧸ L) : ℕ) : F) = (L.index : F) := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  have hm : IsUnit ((Fintype.card (K ⧸ L) : ℕ) : F) := by
    rw [hcard]; exact hL.isUnit
  set ρL := ρ.comp L.subtype
  -- restriction on representatives
  have hres : ∀ {F₀ : (Fin (j + 1) → K) → V} (h : IsEquiv ρ F₀ ∧ hd F₀ = 0),
      (IsEquiv ρL (resH L F₀) ∧ hd (resH L F₀) = 0) ∧
        ((groupCohomology.resNatTrans F L.subtype j).app (Rep.of ρ)).hom (cls ρ F₀) =
          cls ρL (resH L F₀) := by
    intro F₀ h
    have := cls_map ρ ρL L.subtype (𝟙 _) h
    exact this
  -- conjugation on representatives
  have hconj : ∀ (g : K) {Φ : (Fin (j + 1) → L) → V} (h : IsEquiv ρL Φ ∧ hd Φ = 0),
      (IsEquiv ρL (fun y => ρ g (Φ fun i => conjNormal L g (y i))) ∧
        hd (fun y => ρ g (Φ fun i => conjNormal L g (y i))) = 0) ∧
      (conjCoh ρ L g j).hom (cls ρL Φ) = cls ρL (fun y => ρ g (Φ fun i => conjNormal L g (y i))) := by
    intro g Φ h
    let φ : Rep.res (conjNormal L g) (Rep.of ρL) ⟶ Rep.of ρL :=
      Rep.ofHom (ρ := ρL.comp (conjNormal L g)) (σ := ρL)
        ⟨ρ g, fun s => by
          ext v
          simp [ρL, conjNormal, ← mul_apply_eq_comp, ← map_mul, mul_assoc]⟩
    obtain ⟨h1, h2⟩ := cls_map ρL ρL (conjNormal L g) φ h
    exact ⟨h1, h2⟩
  refine ⟨?_, fun x => ⟨?_, fun hx => ?_⟩⟩
  · -- injectivity
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    obtain ⟨F₀, hF, hdF, rfl⟩ := cls_surjective ρ x
    obtain ⟨h1, h2⟩ := hres ⟨hF, hdF⟩
    rw [h2, cls_eq_zero_iff ρL h1] at hx
    exact (cls_eq_zero_iff ρ ⟨hF, hdF⟩).2 (restriction_injective ρ L hm hF hdF hx)
  · -- restricted classes are fixed
    rintro ⟨y, rfl⟩ g
    obtain ⟨F₀, hF, hdF, rfl⟩ := cls_surjective ρ y
    obtain ⟨h1, h2⟩ := hres ⟨hF, hdF⟩
    rw [h2]
    obtain ⟨h3, h4⟩ := hconj g h1
    rw [h4, cls_eq_iff ρL h3 h1]
    exact conj_restriction ρ L hF hdF g
  · -- fixed classes are restrictions
    obtain ⟨Φ, hΦ, hdΦ, rfl⟩ := cls_surjective ρL x
    have hfix : ∀ g : K, IsCob ρL ((fun y => ρ g (Φ fun i => conjNormal L g (y i))) - Φ) := by
      intro g
      obtain ⟨h3, h4⟩ := hconj g ⟨hΦ, hdΦ⟩
      rw [← cls_eq_iff ρL h3 ⟨hΦ, hdΦ⟩, ← h4]
      exact hx g
    obtain ⟨c, hc⟩ := hm.exists_left_inv
    obtain ⟨hΨ, hdΨ, hcob⟩ := mem_range_of_fixed ρ L c hc hΦ hdΦ hfix
    refine ⟨cls ρ (c • tr ρ L fun x => Φ (retr L ∘ x)), ?_⟩
    obtain ⟨h1, h2⟩ := hres ⟨hΨ, hdΨ⟩
    rw [h2, cls_eq_iff ρL h1 ⟨hΦ, hdΦ⟩]
    exact hcob

end GroupIso.Classical.P6NormRes
