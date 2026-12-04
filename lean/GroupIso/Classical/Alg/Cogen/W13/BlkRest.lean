import GroupIso.Classical.Alg.Cogen.W13.BlkSep
import GroupIso.Classical.Alg.Cogen.W7.KerHom

/-!
# The single-factor components glued with the rest of the shape

A helper for `W11Cogen.twoEnvCover_alg_same` (`family:representation-reduction`), namespace
`GroupIso.W13Cogen`. Split the shape of `M` into the single-factor components (`blkB`) and the
rest, the trivial line and the products `V_a^{(∗)} ⊗ V_b^{(∗)}` of two distinct factors.

* The rest is semisimple, and its part of the answer is the part `M₂` of `M` formed by the products
  of distinct factors, with its identity map (`family:representation-reduction`, `W11Cogen.envCover_semisimple`).
  `M₂` has no nonzero fixed vector (`cross_fixed_zero`: the product of the killers of
  `W12Cogen.exists_killer` acts as `0` on `M₂` and has augmentation `1`), so the maps from the dual
  of the enveloping algebra of the rest send fixed vectors to zero (`envCover0_rest`), as the
  paper's maps kill the common scalar socle (`family:representation-reduction`).
* The single-factor components are separated from the rest by the augmentation ideal
  (`matSep_blocks`), so maps from the dual of the enveloping algebra of the single-factor
  components that kill the fixed vectors glue with those of the rest (`W12Cogen.envCover0_glue`):
  `twoEnvCover_of_block`.

* `actM_mulVec_fixed`: an element of `F_p[D]` acts on a fixed vector by its augmentation.
* `cross_fixed_zero`, `envCover0_cross`, `envCover0_rest`, `twoEnvCover_of_block`.
-/

namespace GroupIso.W13Cogen

open GroupIso.Classical GroupIso.W9Cogen GroupIso.W11Cogen GroupIso.W12Cogen Matrix
  GroupIso.Classical.W5Cogen GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

variable {I : ReprRedInst} [Fact I.p.Prime]

/-- An element of `F_p[D]` acts on a fixed vector by its augmentation. -/
theorem actM_mulVec_fixed {n : ℕ} (ρ : I.grp →* Matrix (Fin n) (Fin n) (ZMod I.p))
    (v : Fin n → ZMod I.p) (hv : ∀ g, ρ g *ᵥ v = v) (x : kD I) :
    actM I ρ x *ᵥ v = augmentation (ZMod I.p) I.grp x • v := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [actM_of, hv, augmentation, MonoidAlgebra.lift_of, MonoidHom.one_apply, one_smul]
  | add x y hx hy => rw [map_add, Matrix.add_mulVec, hx, hy, map_add, add_smul]
  | smul r x hx => rw [map_smul, Matrix.smul_mulVec, hx, map_smul, smul_eq_mul, mul_smul]

/-- **The products of two distinct factors have no nonzero fixed vector** (`family:representation-reduction`:
"their fixed spaces vanish"): if every component is `V_a^{(∗)} ⊗ V_b^{(∗)}` with `a ≠ b`, the
product of the killers `x_b` of all factors has augmentation `1` and acts as `0` on `M`. -/
theorem cross_fixed_zero (hI : I.Valid) (hZ : ∀ c ∈ I.shape, crossB c = true)
    (v : Fin I.D → ZMod I.p) (hv : ∀ g, I.repM g v = v) : v = 0 := by
  choose X hXs hXa hXk using fun b : Fin I.t => exists_killer hI b.2
  set x := ((List.finRange I.t).map X).prod with hx
  have h0 : actM I (W10Cogen.shRep I I.shape) x = 0 := by
    refine act_shape_zero I x I.shape fun c hc => ?_
    obtain ⟨f₁, f₂, rfl, hne⟩ := (crossB_iff c).1 (hZ c hc)
    have hb : f₂.idx < I.t := hI.factors _ hc f₂ (by simp)
    rw [hx, map_list_prod]
    refine List.prod_eq_zero (List.mem_map.2 ⟨X ⟨f₂.idx, hb⟩,
      List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩, ?_⟩)
    exact actM_cross_zero _ (hXs _) (hXk _) f₁ f₂ (Or.inl ⟨hne, rfl⟩)
  have ha : augmentation (ZMod I.p) I.grp x = 1 := by
    rw [hx, map_list_prod, List.map_map]
    have : (List.finRange I.t).map (augmentation (ZMod I.p) I.grp ∘ X) =
        (List.finRange I.t).map fun _ => 1 :=
      List.map_congr_left fun b _ => hXa b
    rw [this, List.map_const', List.prod_replicate, one_pow]
  have := actM_mulVec_fixed (W10Cogen.shRep I I.shape) v (fun g => hv g) x
  rw [h0, Matrix.zero_mulVec, ha, one_smul] at this
  exact this.symm

/-- **The maps to the products of distinct factors kill the fixed vectors**: an `EnvCover` with
the answer `shapeOut (crossInst I)` (zero denominator) is an `EnvCover0`, since a fixed vector of
`D(A_ρ)` is sent to a vector of `M₂` fixed by the generators, hence by `D`, hence zero
(`cross_fixed_zero`). -/
theorem envCover0_cross (hI : I.Valid) (h : EnvCover I (shapeOut (crossInst I))) :
    EnvCover0 I (shapeOut (crossInst I)) := by
  obtain ⟨s, π, h1, h2, h3⟩ := h
  refine ⟨s, π, h1, h2, h3, fun k w hw => ?_⟩
  have hI₂ := crossInst_valid I hI
  suffices key : ∀ o : ReprRedOut, o.modI = ⟨(crossInst I).D, Alg.genMatsL I.p (crossInst I).D
      I.dims I.gens (shapeT (crossInst I).shape), idMatL (crossInst I).D, []⟩ →
      ∀ u : Fin o.modI.dim → ZMod I.p, (∀ j < I.gens.length, ∀ g : I.grp,
        (∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) : Matrix _ _ (ZMod I.p)) =
          decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) →
        u - decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ u ∈
          I.denOf o.modI) → u ∈ I.denOf o.modI by
    refine key _ ?_ (π k w) fun j hj g hg => ?_
    · change (⟨shDimL (crossInst I).dims (shapeT (crossInst I).shape),
        Alg.genMatsL (crossInst I).p (shDimL (crossInst I).dims (shapeT (crossInst I).shape))
          (crossInst I).dims (crossInst I).gens (shapeT (crossInst I).shape),
        idMatL (shDimL (crossInst I).dims (shapeT (crossInst I).shape)), []⟩ : QuotPres) = _
      rw [shDimL_eq (crossInst I) hI₂]
      rfl
    · have := h2 k j hj g hg w
      rwa [hw g] at this
  rintro ⟨modI, modE, iota, pi, ker, model, toModel⟩ hmod u hu
  dsimp only at hmod hu ⊢
  subst hmod
  have hden : I.denOf (⟨(crossInst I).D, Alg.genMatsL I.p (crossInst I).D I.dims I.gens
      (shapeT (crossInst I).shape), idMatL (crossInst I).D, []⟩ : QuotPres) = ⊥ := by
    rw [ReprRedInst.denOf]
    change (spanVecs (decFp I.p) _ []).toAddSubgroup = ⊥
    rw [W5Cogen.spanVecs_nil]
    rfl
  rw [hden] at hu ⊢
  have hfix : ∀ g : (crossInst I).grp, (g : (crossInst I).Amb) ∈ (crossInst I).genSet →
      (crossInst I).repM g u = u := by
    rintro g ⟨j, hj, hg⟩
    have := hu j hj g hg
    rw [AddSubgroup.mem_bot, sub_eq_zero] at this
    rw [Alg.repM_gen (crossInst I) hg u, ← Alg.decMat_genMatsL (crossInst I) hI₂ hj]
    exact this.symm
  have hall : ∀ g : (crossInst I).grp, (crossInst I).repM g u = u := by
    refine W7Cogen.grp_induction (crossInst I) (by rw [map_one]; rfl) (fun g h hg hh => ?_)
      (fun g hg => ?_) hfix
    · rw [map_mul]
      change (crossInst I).repM g ((crossInst I).repM h u) = u
      rw [hh, hg]
    · have e : (crossInst I).repM (g⁻¹ * g) u = u := by
        rw [inv_mul_cancel, map_one]
        rfl
      rw [map_mul] at e
      change (crossInst I).repM g⁻¹ ((crossInst I).repM g u) = u at e
      rw [hg] at e
      exact e
  rw [cross_fixed_zero hI₂ (fun c hc => List.of_mem_filter hc) u hall]
  exact zero_mem _

/-- **The rest of the shape** (`family:representation-reduction`): the dual of the enveloping
algebra of the trivial line and the products of distinct factors maps to the products of distinct
factors (`shapeOut (crossInst I)`), compatibly with `D`, killing the fixed vectors, with a common
kernel spanned by images of the trivial line, the natural modules and their duals. -/
theorem envCover0_rest (hI : I.Valid) :
    EnvCover0 (subInst I (I.shape.filter fun c => !blkB c)) (shapeOut (crossInst I)) := by
  set Zr := I.shape.filter fun c => !blkB c with hZr
  have hIr : (subInst I Zr).Valid := subInst_valid hI Zr fun c hc => List.mem_of_mem_filter hc
  have hrest : ∀ c ∈ Zr, c = [] ∨ crossB c = true := fun c hc =>
    (blkB_eq_false_iff c).1 (by simpa using (List.mem_filter.1 hc).2)
  by_cases hx : ∃ c ∈ Zr, crossB c = true
  · obtain ⟨c, hc, hcc⟩ := hx
    obtain ⟨f₁, f₂, rfl, hne⟩ := (crossB_iff c).1 hcc
    have hc' := List.mem_of_mem_filter hc
    have h₁ := hI.factors _ hc' f₁ (by simp)
    have h₂ := hI.factors _ hc' f₂ (by simp)
    have ht : 2 ≤ (subInst I Zr).t := by
      change 2 ≤ I.t
      omega
    have hsemi : SemiShape Zr := fun c hc => by
      rcases hrest c hc with rfl | h
      · exact Or.inl (by simp)
      · exact Or.inr h
    have hfilt : Zr.filter crossB = I.shape.filter crossB := by
      rw [hZr, List.filter_filter]
      congr 1
      funext c
      cases h : crossB c
      · simp
      · have : blkB c = false := by
          rw [← Bool.not_eq_true, blkB_iff]
          rintro ⟨-, h'⟩
          rw [h] at h'
          exact absurd h' (by simp)
        simp [this]
    have hcr : crossInst (subInst I Zr) = crossInst I := by
      change ({ I with shape := Zr.filter crossB, P := [], N := [] } : ReprRedInst) = _
      rw [hfilt]
      rfl
    have := envCover0_cross hIr (envCover_semisimple (subInst I Zr) hIr hsemi ht)
    rwa [hcr] at this
  · push Not at hx
    have hlin : ∀ c ∈ (subInst I Zr).shape, c.length ≤ 1 ∧ ∀ f ∈ c, f.idx < (subInst I Zr).t :=
      fun c hc => by
        refine ⟨?_, hIr.factors c hc⟩
        rcases hrest c hc with rfl | h
        · simp
        · exact absurd h (hx c hc)
    exact ⟨0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
      fun w _ => W10Cogen.dualA_mem_closure_of_lin _ hlin w, fun k => k.elim0⟩

/-- **Gluing the single-factor components with the rest** (`family:binary-images`, `family:representation-reduction`):
if `o₁` is a characteristic-two target model in explicit coordinates with vanishing first
cohomology (`W8Cogen.TwoTargetFacts`) to which the dual of the enveloping algebra of the
single-factor components maps, compatibly with `D`, killing the fixed vectors, with a common kernel
spanned by images of the trivial line, the natural modules and their duals (`EnvCover0`), then the
direct sum of `o₁` and the products of distinct factors (`sumOut o₁ (shapeOut (crossInst I))`) is
an answer for `M` (`TwoTargetFacts` and `EnvCover`). -/
theorem twoEnvCover_of_block (hI : I.Valid) (hp : I.p = 2) (o₁ : ReprRedOut)
    (h₁ : W8Cogen.TwoTargetFacts I o₁) (h₁' : EnvCover0 (subInst I (I.shape.filter blkB)) o₁) :
    W8Cogen.TwoTargetFacts I (sumOut o₁ (shapeOut (crossInst I))) ∧
      EnvCover I (sumOut o₁ (shapeOut (crossInst I))) := by
  have h₂ := twoTargetFacts_semisimple I hI hp
  refine ⟨twoTargetFacts_sumOut I hp o₁ _ h₁ h₂, envCover_of_envCover0 I ?_⟩
  obtain ⟨b₁, b₂, hsum⟩ := exists_blks (I := I) blkB
  have hsep : SepE I b₁ b₂ := sepE_of_matSep I b₁ b₂ (matSep_blocks hI I.shape fun c hc =>
    ⟨(TensorShape.length_le_degree hc).trans hI.degree, hI.factors c hc⟩)
  exact envCover0_glue I hI b₁ b₂ hsum hsep o₁ _ h₁.1 h₂.1 h₁' (envCover0_rest hI)

end GroupIso.W13Cogen
