import GroupIso.Classical.Alg.Cogen.W5.UnivChain

/-!
# The odd-characteristic cogenerator: assembling the explicit isomorphism

Helpers for `W5Cogen.oddModel_univ_alg` (`family:representation-reduction`), namespace
`GroupIso.Classical.W5Cogen`. For a tensor module with components `Z` and a model `M` with one
summand per component, where `toModel` is block diagonal (the summand `j` of `unflat (toModel v)` is
the block map `Ψ_j` of the coordinates of the component `j` of `v`), the facts of the summands
(`SumFacts`) give the explicit isomorphism of `num/den` onto the model (`glue_isoVia`) and the
invariance of the numerator (`glue_inv`).
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.GroupIsoSec.ModAlg

/-! ### Additivity of `unflat` -/

theorem castval_add {P q : ℕ} [NeZero P] (hq : q = P) (a b : ZMod P) :
    (((a + b).val : ℕ) : ZMod q) = ((a.val : ℕ) : ZMod q) + ((b.val : ℕ) : ZMod q) := by
  subst hq
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem SumPres.unflat_add' (S : SumPres) {P N : ℕ} [NeZero P] (hP : S.field.p = P)
    (v w : Fin N → ZMod P) (off : ℕ) : S.unflat (v + w) off = S.unflat v off + S.unflat w off := by
  refine Prod.ext (funext fun x => funext fun y => ?_) (funext fun x => funext fun y => ?_) <;>
  simp only [SumPres.unflat, Prod.fst_add, Prod.snd_add, vget_add,
    castval_add hP, map_add, add_mul, Finset.sum_add_distrib] <;> rfl

theorem SumPres.unflat_zero' (S : SumPres) {P N : ℕ} (off : ℕ) :
    S.unflat (0 : Fin N → ZMod P) off = 0 := by
  refine Prod.ext (funext fun x => funext fun y => ?_) (funext fun x => funext fun y => ?_) <;>
  simp [SumPres.unflat, vget_zero]

theorem ModelPres.unflat_add' (M : ModelPres) {P N : ℕ} [NeZero P] (h : ∀ j, (M.S j).field.p = P)
    (v w : Fin N → ZMod P) : M.unflat (v + w) = M.unflat v + M.unflat w :=
  funext fun j => SumPres.unflat_add' _ (h j) _ _ _

theorem ModelPres.unflat_zero' (M : ModelPres) {P N : ℕ} :
    M.unflat (0 : Fin N → ZMod P) = 0 :=
  funext fun _ => SumPres.unflat_zero' _ _

/-! ### Numerators and denominators of kind-`0` summands -/

theorem SumPres.mem_num_of_kind (S : SumPres) [Fact S.field.p.Prime]
    [Fact (Irreducible S.field.toPoly)] (hk : S.kind = 0) (z : S.Amb) : z ∈ S.num ↔ z.2 = 0 := by
  obtain ⟨F, a, b, s1, E1, s2, E2, k, fm⟩ := S
  simp only at hk
  subst hk
  simp [SumPres.num, AddSubgroup.mem_prod]

theorem SumPres.den_of_kind (S : SumPres) [Fact S.field.p.Prime]
    [Fact (Irreducible S.field.toPoly)] (hk : S.kind = 0) : S.den = ⊥ := by
  obtain ⟨F, a, b, s1, E1, s2, E2, k, fm⟩ := S
  simp only at hk
  subst hk
  rfl

theorem ModelPres.den_of_kind (M : ModelPres) [∀ j, Fact (M.S j).field.p.Prime]
    [∀ j, Fact (Irreducible (M.S j).field.toPoly)] (hk : ∀ j, (M.S j).kind = 0) (P : ℕ) :
    M.den P = M.relSub P := by
  rw [ModelPres.den]
  have : AddSubgroup.pi Set.univ (fun j => (M.S j).den) = ⊥ := by
    ext z
    simp only [AddSubgroup.mem_pi, Set.mem_univ, true_implies, AddSubgroup.mem_bot]
    simp only [SumPres.den_of_kind _ (hk _), AddSubgroup.mem_bot]
    exact ⟨fun h => funext h, fun h j => congrFun h j⟩
  rw [this, bot_sup_eq]

/-! ### Decomposition into blocks -/

theorem blkV_sum {P : ℕ} {d : ℕ → ℕ} (Z : TensorShape) (j : ℕ) (hj : j < Z.length) {ι : Type*}
    (s : Finset ι) (v : ι → Fin (shapeDim d Z) → ZMod P) :
    blkV Z j hj (∑ k ∈ s, v k) = ∑ k ∈ s, blkV Z j hj (v k) :=
  map_sum (blkHom Z j hj) v s

theorem eq_sum_placeV {P : ℕ} {d : ℕ → ℕ} (Z : TensorShape) (v : Fin (shapeDim d Z) → ZMod P) :
    v = ∑ j : Fin Z.length, placeV Z j j.2 (blkV Z j j.2 v) := by
  refine ext_blkV Z fun j hj r => ?_
  rw [blkV_sum, Finset.sum_apply, Fintype.sum_eq_single ⟨j, hj⟩]
  · rw [blkV_placeV Z hj hj, ite_eq_left rfl, vget_of_lt _ r.2]
  · intro k hk
    rw [blkV_placeV Z k.2 hj, ite_eq_right (fun h => hk (Fin.ext h.symm))]

theorem blkV_sum_placeV {P : ℕ} {d : ℕ → ℕ} (Z : TensorShape)
    (u : ∀ j : Fin Z.length, Fin (compDim d Z[j]) → ZMod P) (j : ℕ) (hj : j < Z.length) :
    blkV Z j hj (∑ k : Fin Z.length, placeV Z k k.2 (u k)) = u ⟨j, hj⟩ := by
  rw [blkV_sum]
  funext r
  rw [Finset.sum_apply, Fintype.sum_eq_single ⟨j, hj⟩]
  · rw [blkV_placeV Z hj hj, ite_eq_left rfl, vget_of_lt _ r.2]
  · intro k hk
    rw [blkV_placeV Z k.2 hj, ite_eq_right (fun h => hk (Fin.ext h.symm))]

/-! ### The glue -/

section Glue

variable (I : ReprRedInst) [Fact I.p.Prime] (Z : TensorShape) (M : ModelPres)
  [∀ j, Fact (M.S j).field.p.Prime] [∀ j, Fact (Irreducible (M.S j).field.toPoly)]

/-- The coordinate map `v ↦ unflat (toModel v)`. -/
noncomputable def fModel (Tm : FMat) (hchar : ∀ j, (M.S j).field.p = I.p) :
    (Fin (shapeDim I.d Z) → ZMod I.p) →+ M.Amb where
  toFun v := M.unflat (decMat (decFp I.p) M.dim (shapeDim I.d Z) Tm *ᵥ v)
  map_zero' := by rw [Matrix.mulVec_zero, ModelPres.unflat_zero']
  map_add' v w := by rw [Matrix.mulVec_add, ModelPres.unflat_add' M hchar]

/-- The model representation with the coordinate representations of the summands. -/
noncomputable abbrev repC : Representation ℤ I.grp M.Amb :=
  M.rep (fun j => canonRep I (M.S j).field (M.S j).a (M.S j).src₁ (M.S j).coord₁)
    (fun j => canonRep I (M.S j).field (M.S j).b (M.S j).src₂ (M.S j).coord₂)

variable (hs : M.s = Z.length) (Tm : FMat) (tb : Fin M.s → FMat)
  (hchar : ∀ j, (M.S j).field.p = I.p) (hkind : ∀ j, (M.S j).kind = 0)
  (N : ∀ j : Fin M.s, AddSubgroup (Fin (compDim I.d (Z[(j : ℕ)]'(hs ▸ j.2))) → ZMod I.p))
  (C : ∀ j : Fin M.s, I.grp → Matrix (Fin (compDim I.d (Z[(j : ℕ)]'(hs ▸ j.2))))
    (Fin (compDim I.d (Z[(j : ℕ)]'(hs ▸ j.2)))) (ZMod I.p))
  (hT : ∀ v (j : Fin M.s), M.unflat (decMat (decFp I.p) M.dim (shapeDim I.d Z) Tm *ᵥ v) j =
    psiS I (M.S j) _ (tb j) (blkV Z j (hs ▸ j.2) v))
  (hF : ∀ j, SumFacts I (M.S j) _ (tb j) (N j) (C j))
  (ρ : I.grp →* GL (Fin (shapeDim I.d Z)) (ZMod I.p))
  (hρ : ∀ g v (j : Fin M.s), blkV Z j (hs ▸ j.2) (((ρ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v) =
    C j g *ᵥ blkV Z j (hs ▸ j.2) v)
  (NI : AddSubgroup (Fin (shapeDim I.d Z) → ZMod I.p))
  (hNI1 : ∀ x ∈ NI, ∀ j, blkV Z j (hs ▸ j.2) x ∈ N j)
  (hNI2 : ∀ j, ∀ u ∈ N j, placeV Z j (hs ▸ j.2) u ∈ NI)

include hT hF hρ hNI1 in
theorem glue_equiv (g : I.grp) (x : Fin (shapeDim I.d Z) → ZMod I.p) (hx : x ∈ NI) :
    fModel I Z M Tm hchar (matRepZ ρ g x) = repC I M g (fModel I Z M Tm hchar x) := by
  funext j
  have e0 : matRepZ ρ g x = ((ρ g : GL _ _) : Matrix (Fin (shapeDim I.d Z))
      (Fin (shapeDim I.d Z)) (ZMod I.p)) *ᵥ x := rfl
  have e1 : fModel I Z M Tm hchar (matRepZ ρ g x) j = psiS I (M.S j) _ (tb j)
      (blkV Z j (hs ▸ j.2) (matRepZ ρ g x)) := hT _ j
  have e2 : fModel I Z M Tm hchar x j = psiS I (M.S j) _ (tb j) (blkV Z j (hs ▸ j.2) x) := hT x j
  rw [e1, e0, hρ, ((hF j).equiv g _ (hNI1 x hx j)).2, ← e2]
  rfl

include hF hρ hNI1 hNI2 in
theorem glue_inv : IsInv (matRepZ ρ) NI := by
  intro g x hx
  change ((ρ g : GL _ _) : Matrix (Fin (shapeDim I.d Z)) (Fin (shapeDim I.d Z)) (ZMod I.p)) *ᵥ x
    ∈ NI
  generalize hv : ((ρ g : GL _ _) : Matrix (Fin (shapeDim I.d Z)) (Fin (shapeDim I.d Z))
    (ZMod I.p)) *ᵥ x = v
  rw [eq_sum_placeV Z v]
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  have hj' : (j : ℕ) < M.s := by rw [hs]; exact j.2
  have h1 := hρ g x ⟨j, hj'⟩
  rw [hv] at h1
  have := hNI2 ⟨j, hj'⟩ _ ((hF ⟨j, hj'⟩).equiv g _ (hNI1 x hx ⟨j, hj'⟩)).1
  rw [← h1] at this
  exact this

include hkind hT hF hρ hNI1 hNI2 in
/-- **The explicit isomorphism onto the model.** -/
theorem glue_isoVia (PI : AddSubgroup (Fin (shapeDim I.d Z) → ZMod I.p)) (hPN : PI ≤ NI)
    (hPR : PI.map (fModel I Z M Tm hchar) = M.relSub I.p) :
    IsoVia (matRepZ ρ) NI PI (repC I M) M.num (M.den I.p)
      (fun v => M.unflat (I.matMap M.dim (shapeDim I.d Z) Tm v)) := by
  rw [ModelPres.den_of_kind M hkind]
  have hf : (fun v => M.unflat (I.matMap M.dim (shapeDim I.d Z) Tm v)) =
      fModel I Z M Tm hchar := rfl
  rw [hf]
  refine isoVia_of_exact _ _ _ _ _ _ _ (fun x _ => ?_) hPR hPN
    (fun g x hx => glue_equiv I Z M hs Tm tb hchar N C hT hF ρ hρ NI hNI1 g x hx)
    (fun x hx h0 => ?_) (fun y hy => ?_)
  · -- the image is in the numerator
    rw [ModelPres.num, AddSubgroup.mem_pi]
    intro j _
    rw [SumPres.mem_num_of_kind _ (hkind j)]
    change (M.unflat _ j).2 = 0
    rw [hT]; exact (hF j).copy2 _
  · -- injectivity
    refine ext_blkV Z fun j hj r => ?_
    have h1 := congrFun h0 ⟨j, hs ▸ hj⟩
    change M.unflat _ ⟨j, hs ▸ hj⟩ = 0 at h1
    rw [hT] at h1
    have := (hF ⟨j, hs ▸ hj⟩).inj _ (hNI1 x hx _) (by rw [h1]; rfl)
    rw [blkV_zero]
    exact congrFun this r
  · -- surjectivity
    have hy' : ∀ j, (y j).2 = 0 := fun j =>
      (SumPres.mem_num_of_kind _ (hkind j) _).1 ((AddSubgroup.mem_pi _).1 hy j (Set.mem_univ _))
    choose u hu hpu using fun j => (hF j).surj (y j).1
    refine ⟨∑ j : Fin Z.length, placeV Z j j.2 (u ⟨j, by rw [hs]; exact j.2⟩), AddSubgroup.sum_mem _
      fun j _ => hNI2 ⟨j, by rw [hs]; exact j.2⟩ _ (hu _), funext fun j => ?_⟩
    change M.unflat _ j = y j
    rw [hT, blkV_sum_placeV Z (fun k => u ⟨k, by rw [hs]; exact k.2⟩) j (hs ▸ j.2)]
    exact Prod.ext (hpu j) (((hF j).copy2 _).trans (hy' j).symm)

end Glue

end GroupIso.Classical.W5Cogen
