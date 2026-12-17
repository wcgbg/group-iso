import GroupIso.Deg2.W4Bridge.NatIrred
import GroupIso.Deg2.W6R4.Dual

/-!
# Step L2: the natural modules of a classical core as a system of blocks

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`: on the active factors, the
classical product acts by natural and dual modules), `transport:structural-guarantees-recursive-data` (`Prepared`, `NatAct`), with
`def:explicit-classical-central-product`. Not a numbered environment; all proved.

A group `G` acts on spaces `X_k = F_p^{n_k}` (`k < nb`) by matrices `N_k(g)`, and each `X_k` is,
through an additive isomorphism `e_k`, the natural or dual module of a factor `fac k` of an
explicit central product `cp` in the stable range, compatibly: every element of the cover acts as
some `g ∈ G` on all the `X_k` at once, and every `g` as some element of the cover (`BlkSys`). Then:

* `BlkSys.irred`: every `X_k` is irreducible (`W4Bridge.natActD_addIrreducible`);
* `BlkSys.ker_iff`: `ker N_k ≤ ker N_{k'}` exactly when `fac k = fac k'` (the factors are
  nontrivial, `factor_nontrivial`);
* `BlkSys.iso_of_eq`: two blocks of the same factor and the same natural/dual type are isomorphic;
* `schur`: a nonzero intertwiner between irreducible modules is bijective.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.R2bIndex GroupIso.MatrixGroup Matrix

/-! ### The natural and dual actions of the cover -/

section NatActD

variable (cp : CentralProductPres)

theorem natActD_mul' (j : cp.ι) (d : Bool) (x y : cp.Cover) :
    natActD cp j d (x * y) = natActD cp j d x * natActD cp j d y := by
  cases d <;> simp [natActD, Matrix.transpose_mul, _root_.mul_inv_rev]

theorem natActD_one' (j : cp.ι) (d : Bool) : natActD cp j d 1 = 1 := by
  cases d <;> simp [natActD]

/-- The action of the cover on the natural (or dual) module of the factor `j`, as a hom. -/
noncomputable def natActDHom (j : cp.ι) (d : Bool) :
    cp.Cover →* Matrix (Fin (cp.factors[j]).n) (Fin (cp.factors[j]).n) (cp.factors[j]).K where
  toFun := natActD cp j d
  map_one' := natActD_one' cp j d
  map_mul' := natActD_mul' cp j d

theorem natActD_eq_one_iff (j : cp.ι) (d : Bool) (x : cp.Cover) :
    natActD cp j d x = 1 ↔ x j = 1 := by
  constructor
  · intro h
    apply Subtype.ext
    have h' : natRep d (x j).1 = 1 := by
      cases d <;> simpa [natActD, natRep_apply] using h
    exact natRep_eq_one h'
  · intro h
    simp [natActD, h]

theorem natActD_mulSingle_ne {j j' : cp.ι} (h : j' ≠ j) (d : Bool) (y : ↥(cp.factors[j]).group) :
    natActD cp j' d (Pi.mulSingle j y) = 1 :=
  (natActD_eq_one_iff cp j' d _).2 (by simp [Pi.mulSingle_eq_of_ne h])

theorem natActD_mulSingle_same (j : cp.ι) (d : Bool) (y : ↥(cp.factors[j]).group) (x : cp.Cover) :
    natActD cp j d (Pi.mulSingle j y) = natActD cp j d (Function.update x j y) := by
  simp [natActD]

/-- **The factors of a valid explicit central product in the stable range are nontrivial**: the
natural module would otherwise have the invariant line `F_p e₀`. -/
theorem factor_nontrivial {p : ℕ} (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    (j : cp.ι) : ∃ y : ↥(cp.factors[j]).group, y ≠ 1 := by
  by_contra hall
  push Not at hall
  have hn : 64 ≤ (cp.factors[j]).n := (hst _ (List.getElem_mem _)).1
  have hFv := (hcp.factors _ (List.getElem_mem (l := cp.factors) j.2)).1
  have : Fact (cp.factors[j]).field.p.Prime := ⟨hFv.field.prime⟩
  have : Fact (Irreducible (cp.factors[j]).field.toPoly) := ⟨hFv.field.irreducible⟩
  let W : AddSubgroup (Fin (cp.factors[j]).n → (cp.factors[j]).K) :=
    AddSubgroup.zmultiples (Pi.single ⟨0, by omega⟩ 1)
  have hW : ∀ x : cp.Cover, ∀ w ∈ W, natActD cp j false x *ᵥ w ∈ W := by
    intro x w hw
    rw [(natActD_eq_one_iff cp j false x).2 (hall _), one_mulVec]
    exact hw
  rcases W4Bridge.natActD_addIrreducible cp hcp hst j false W hW with h | h
  · have : (Pi.single ⟨0, by omega⟩ 1 : Fin (cp.factors[j]).n → (cp.factors[j]).K) ∈ W :=
      AddSubgroup.mem_zmultiples _
    rw [h, AddSubgroup.mem_bot] at this
    have := congrFun this ⟨0, by omega⟩
    rw [Pi.single_eq_same, Pi.zero_apply] at this
    exact one_ne_zero this
  · have : (Pi.single ⟨1, by omega⟩ 1 : Fin (cp.factors[j]).n → (cp.factors[j]).K) ∈ W := by
      rw [h]; exact AddSubgroup.mem_top _
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 this
    have := congrFun hm ⟨1, by omega⟩
    rw [Pi.smul_apply, Pi.single_eq_of_ne (by simp [Fin.ext_iff]), smul_zero,
      Pi.single_eq_same] at this
    exact zero_ne_one this

end NatActD

/-! ### Schur's lemma -/

section Schur

variable {G : Type*} {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Irreducibility of an additive action. -/
def IrredA (act : G → V → V) : Prop :=
  ∀ U : AddSubgroup V, (∀ g, ∀ v ∈ U, act g v ∈ U) → U = ⊥ ∨ U = ⊤

/-- **Schur's lemma**: a nonzero additive intertwiner between irreducible additive actions (by
additive maps) is bijective. -/
theorem schur {actV : G → V →+ V} {actW : G → W →+ W} (hV : IrredA fun g => actV g)
    (hW : IrredA fun g => actW g) (Y : V →+ W) (hY : ∀ g v, Y (actV g v) = actW g (Y v))
    (hne : ∃ v, Y v ≠ 0) : Function.Bijective Y := by
  constructor
  · rw [← AddMonoidHom.ker_eq_bot_iff]
    rcases hV Y.ker fun g v hv => by
      rw [AddMonoidHom.mem_ker] at hv ⊢; rw [hY, hv, map_zero] with h | h
    · exact h
    · obtain ⟨v, hv⟩ := hne
      exact absurd (h ▸ AddSubgroup.mem_top v : v ∈ Y.ker) hv
  · rw [← AddMonoidHom.range_eq_top]
    rcases hW Y.range fun g w hw => by
      obtain ⟨v, rfl⟩ := hw; exact ⟨actV g v, hY g v⟩ with h | h
    · obtain ⟨v, hv⟩ := hne
      exact absurd ((AddSubgroup.mem_bot).1 (h ▸ ⟨v, rfl⟩ : Y v ∈ (⊥ : AddSubgroup W))) hv
    · exact h

end Schur

/-! ### Systems of blocks -/

/-- **A system of blocks**: `G` acts on `X_k = F_p^{n k}` by `N k`, and `X_k` is, through `e k`,
the natural or dual module of the factor `fac k` of `cp`, compatibly in both directions. -/
structure BlkSys (p : ℕ) (G : Type*) [Group G] (cp : CentralProductPres) (nb : ℕ) (n : ℕ → ℕ) where
  N : (k : ℕ) → G →* Matrix (Fin (n k)) (Fin (n k)) (ZMod p)
  fac : ℕ → cp.ι
  dual : ℕ → Bool
  e : (k : ℕ) → (Fin (n k) → ZMod p) →+ (Fin (cp.factors[fac k]).n → (cp.factors[fac k]).K)
  ebij : ∀ k < nb, Function.Bijective (e k)
  rel1 : ∀ x : cp.Cover, ∃ g : G, ∀ k < nb, ∀ v,
    e k (N k g *ᵥ v) = natActD cp (fac k) (dual k) x *ᵥ e k v
  rel2 : ∀ g : G, ∃ x : cp.Cover, ∀ k < nb, ∀ v,
    e k (N k g *ᵥ v) = natActD cp (fac k) (dual k) x *ᵥ e k v

namespace BlkSys

variable {p : ℕ} {G : Type*} [Group G] {cp : CentralProductPres} {nb : ℕ} {n : ℕ → ℕ}
  (S : BlkSys p G cp nb n) (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
include hcp hst

/-- The action of `g` on `X_k`, as an additive map. -/
def actA (k : ℕ) (g : G) : (Fin (n k) → ZMod p) →+ (Fin (n k) → ZMod p) :=
  (Matrix.mulVecLin (S.N k g)).toAddMonoidHom

omit hcp hst in
theorem actA_apply (k : ℕ) (g : G) (v : Fin (n k) → ZMod p) : S.actA k g v = S.N k g *ᵥ v := rfl

/-- **Every block is irreducible.** -/
theorem irred {k : ℕ} (hk : k < nb) : IrredA fun g => S.actA k g := by
  intro U hU
  let U' := U.map (S.e k)
  have hU' : ∀ x : cp.Cover, ∀ w ∈ U', natActD cp (S.fac k) (S.dual k) x *ᵥ w ∈ U' := by
    intro x w hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨g, hg⟩ := S.rel1 x
    refine ⟨S.N k g *ᵥ v, hU g v hv, ?_⟩
    exact hg k hk v
  rcases W4Bridge.natActD_addIrreducible cp hcp hst (S.fac k) (S.dual k) U' hU' with h | h
  · left
    rw [eq_bot_iff]
    intro v hv
    have : S.e k v ∈ U' := ⟨v, hv, rfl⟩
    rw [h, AddSubgroup.mem_bot] at this
    rw [AddSubgroup.mem_bot]
    exact (S.ebij k hk).1 (by rw [this, map_zero])
  · right
    rw [eq_top_iff]
    intro v _
    have : S.e k v ∈ U' := by rw [h]; exact AddSubgroup.mem_top _
    obtain ⟨w, hw, hwv⟩ := this
    have : w = v := (S.ebij k hk).1 hwv
    exact this ▸ hw

omit hcp hst in
/-- An element acting trivially on `X_k` corresponds to cover elements trivial at `fac k`. -/
theorem trivial_iff {k : ℕ} (hk : k < nb) {g : G} {x : cp.Cover}
    (hgx : ∀ v, S.e k (S.N k g *ᵥ v) = natActD cp (S.fac k) (S.dual k) x *ᵥ S.e k v) :
    S.N k g = 1 ↔ x (S.fac k) = 1 := by
  rw [← natActD_eq_one_iff cp (S.fac k) (S.dual k) x]
  constructor
  · intro h
    ext i j
    obtain ⟨w, hw⟩ := (S.ebij k hk).2 (Pi.single j 1)
    have := hgx w
    rw [h, one_mulVec, hw] at this
    have := congrFun this i
    rw [mulVec_single_one] at this
    simp only [Matrix.col_apply] at this
    rw [← this]
    simp [Matrix.one_apply, Pi.single_apply]
  · intro h
    ext i j
    have := hgx (Pi.single j 1)
    rw [h, one_mulVec] at this
    have h2 := (S.ebij k hk).1 this
    have := congrFun h2 i
    rw [mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this

/-- **The kernel criterion**: `ker N_k ≤ ker N_{k'}` exactly when `X_k` and `X_{k'}` belong to the
same factor. -/
theorem ker_iff {k k' : ℕ} (hk : k < nb) (hk' : k' < nb) :
    (∀ g, S.N k g = 1 → S.N k' g = 1) ↔ S.fac k = S.fac k' := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨y, hy⟩ := factor_nontrivial cp hcp hst (S.fac k')
    obtain ⟨g, hg⟩ := S.rel1 (Pi.mulSingle (S.fac k') y)
    have h1 : S.N k g = 1 :=
      (S.trivial_iff hk (hg k hk)).2 (by simp [Pi.mulSingle_eq_of_ne hne])
    have h2 := (S.trivial_iff hk' (hg k' hk')).1 (h g h1)
    rw [Pi.mulSingle_eq_same] at h2
    exact hy h2
  · intro h g hg
    obtain ⟨x, hx⟩ := S.rel2 g
    have h1 := (S.trivial_iff hk (hx k hk)).1 hg
    rw [h] at h1
    exact (S.trivial_iff hk' (hx k' hk')).2 h1

omit hcp hst in
/-- **Two blocks of the same factor and type are isomorphic.** -/
theorem iso_of_eq {k k' : ℕ} (hk : k < nb) (hk' : k' < nb) (hf : S.fac k = S.fac k')
    (hd : S.dual k = S.dual k') :
    ∃ Y : (Fin (n k) → ZMod p) ≃+ (Fin (n k') → ZMod p),
      ∀ g v, Y (S.N k g *ᵥ v) = S.N k' g *ᵥ Y v := by
  have key : ∀ (j j' : cp.ι) (hj : j = j') (d : Bool)
      (e1 : (Fin (n k) → ZMod p) ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K))
      (e2 : (Fin (n k') → ZMod p) ≃+ (Fin (cp.factors[j']).n → (cp.factors[j']).K)),
      (∀ g, ∃ x : cp.Cover, (∀ v, e1 (S.N k g *ᵥ v) = natActD cp j d x *ᵥ e1 v) ∧
        ∀ v, e2 (S.N k' g *ᵥ v) = natActD cp j' d x *ᵥ e2 v) →
      ∃ Y : (Fin (n k) → ZMod p) ≃+ (Fin (n k') → ZMod p),
        ∀ g v, Y (S.N k g *ᵥ v) = S.N k' g *ᵥ Y v := by
    intro j j' hj d e1 e2 hrel
    subst hj
    refine ⟨e1.trans e2.symm, fun g v => ?_⟩
    obtain ⟨x, h1, h2⟩ := hrel g
    apply e2.injective
    simp only [AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
    rw [h1, h2, AddEquiv.apply_symm_apply]
  refine key (S.fac k) (S.fac k') hf (S.dual k) (AddEquiv.ofBijective (S.e k) (S.ebij k hk))
    (AddEquiv.ofBijective (S.e k') (S.ebij k' hk')) fun g => ?_
  obtain ⟨x, hx⟩ := S.rel2 g
  exact ⟨x, hx k hk, hd ▸ hx k' hk'⟩

end BlkSys

end GroupIso.W6R4
