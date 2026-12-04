import GroupIso.Classical.Alg.Cogen.W11.CrossMain
import GroupIso.Classical.Alg.Cogen.W11.Split
import GroupIso.Classical.Alg.Cogen.W10.LinDual
import GroupIso.Classical.W5HomRange.Cross

/-!
# The semisimple shapes: maps from the dual of the enveloping algebra

A helper for `W9Cogen.twoEnvCover_alg_sq` (`family:representation-reduction`), namespace `GroupIso.W11Cogen`.
Suppose that every component of the shape has at most one factor or is a product of modules of two
distinct factors (no component is a product of modules of one factor). Then `M` is semisimple
(`family:odd-image`: "the only nonsemisimple components of a joint sum of tensor products of degree
at most two are same-factor components"), so the dual `D(A_ρ)` of the enveloping algebra, a
quotient of `M^{dim M}` (`W10Cogen.dualA_eq_sum_liftB`), is a direct summand of `M^{dim M}`. The
projections of `M^{dim M}` onto the copies of the two-factor part `M₂` of `M`, composed with a
section, are maps `D(A_ρ) → M₂` compatible with `D` whose common kernel lies in the image of the
degree-one part, which is spanned by the images of the trivial line, the natural modules and their
duals (`envCover_semisimple`): the degree-one factors are separated and mapped to zero, as
`I_lin` and `π_lin = 0` in `family:representation-reduction`, and on the products of distinct factors the
identity is used.

* `sumSimple_piRep`, `homSum_sumSimple`: sums of simples pass to powers and to `HomSum`s.
* `repM_sumSimple`: `M` is a sum of simples (from `W5HomRange.sumSimple_rectZ_of_ne`, through the
  coordinate isomorphism `W5Cogen.mEquiv` of a classical witness).
* `exists_section`: a section of `M^{dim M} → D(A_ρ)` compatible with `D`.
* `crossInst_valid`, `envCover_semisimple`.
-/

namespace GroupIso.W11Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W5Cogen
  GroupIso.Classical.W3Cogen GroupIso.Classical.W4OddR GroupIso.W9Cogen GroupIso.W10Cogen
  GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2

/-! ### Sums of simples -/

theorem sumSimple_piRep {G W : Type*} [Group G] [AddCommGroup W] (ρ : Representation ℤ G W)
    (h : SumSimple ρ ⊤) (n : ℕ) : SumSimple (W9Cogen.piRep ρ n) ⊤ := by
  classical
  have hsup : (⊤ : AddSubgroup (Fin n → W)) =
      ⨆ b, (⊤ : AddSubgroup W).map (AddMonoidHom.single (fun _ : Fin n => W) b) := by
    refine (eq_top_iff.2 fun y _ => ?_).symm
    rw [← Finset.univ_sum_single y]
    exact sum_mem fun b _ => AddSubgroup.mem_iSup_of_mem b ⟨y b, trivial, rfl⟩
  have hrep : ∀ g b x, W9Cogen.piRep ρ n g (Pi.single b x) = Pi.single b (ρ g x) := by
    intro g b x
    funext b'
    by_cases hb : b' = b
    · subst hb; simp [W9Cogen.piRep]
    · simp [W9Cogen.piRep, hb]
  rw [hsup]
  refine sumSimple_iSup fun b => ?_
  refine sumSimple_comap id Function.surjective_id (Pi.evalAddMonoidHom (fun _ : Fin n => W) b)
    (N' := ⊤) ?_ ?_ ?_ (fun g x _ => rfl) h
  · rintro g _ ⟨x, -, rfl⟩
    exact ⟨ρ g x, trivial, (hrep g b x).symm⟩
  · rintro _ ⟨x, -, rfl⟩ h0
    simp only [Pi.evalAddMonoidHom_apply, AddMonoidHom.single_apply, Pi.single_eq_same] at h0
    rw [AddMonoidHom.single_apply, h0, Pi.single_zero]
  · rw [AddSubgroup.map_map]
    refine eq_top_iff.2 fun x _ => ⟨x, trivial, ?_⟩
    simp

theorem homSum_sumSimple {p t : ℕ} [Fact p.Prime] {Fs : Fin t → ClFactor p} (Hs : HomSum Fs)
    (h : ∀ j, SumSimple (sumRep Hs j) ⊤) : SumSimple Hs.rep ⊤ := by
  have hsup : (⊤ : AddSubgroup Hs.B) = ⨆ j, (⊤ : AddSubgroup _).map (sumInc Hs j) := by
    refine (eq_top_iff.2 fun x _ => ?_).symm
    rw [eq_sum_sumInc Hs x]
    exact sum_mem fun j _ => AddSubgroup.mem_iSup_of_mem j ⟨_, trivial, rfl⟩
  rw [hsup]
  refine sumSimple_iSup fun j => ?_
  refine sumSimple_comap id Function.surjective_id (sumProj Hs j) (N' := ⊤) ?_ ?_ ?_
    (fun g x _ => sumProj_rep Hs j g x) (h j)
  · rintro g _ ⟨A, -, rfl⟩
    exact ⟨_, trivial, (rep_sumInc Hs j g A).symm⟩
  · rintro _ ⟨A, -, rfl⟩ h0
    rw [sumProj_sumInc] at h0
    rw [h0, map_zero]
  · rw [AddSubgroup.map_map]
    refine eq_top_iff.2 fun A _ => ⟨A, trivial, ?_⟩
    simp [sumProj_sumInc]

/-! ### `M` is a sum of simples -/

section Semi

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The components of a semisimple shape: at most one factor, or two factors of distinct indices. -/
def SemiShape (Z : TensorShape) : Prop := ∀ c ∈ Z, c.length ≤ 1 ∨ crossB c = true

/-- The summand of a component of a semisimple shape is a sum of simples. -/
theorem summand_sumSimple (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) (hZ : SemiShape I.shape) (ht : 2 ≤ I.t)
    (j : Fin (mHomSum I hI hw).s) : SumSimple (sumRep (mHomSum I hI hw) j) ⊤ := by
  have hj : (j : ℕ) < I.shape.length := j.2
  set c := I.shape[(j : ℕ)] with hcdef
  have hcmem : c ∈ I.shape := List.getElem_mem hj
  have hcf := hI.factors c hcmem
  -- `X ⊗ Y` with `X = ρ_Y`, `Y = ρ_X^{-t}` as a rectangular module
  have key : ∀ {i i' : Fin I.t}, i ≠ i' →
      (∀ g : ClProd Fs, g i = 1 → (mHomSum I hI hw).ρY j g = 1) →
      (∀ g : ClProd Fs, g i' = 1 → (dualHom _).comp ((mHomSum I hI hw).ρX j) g = 1) →
      SumSimple (sumRep (mHomSum I hI hw) j) ⊤ := by
    intro i i' hii' hXi hYi
    refine sumSimple_comap id Function.surjective_id
      (AddEquiv.funUnique (Fin 1) (Matrix (Fin ((mHomSum I hI hw).a j))
        (Fin ((mHomSum I hI hw).b j)) (ZMod I.p))).toAddMonoidHom (isInv_top _)
      (fun x _ hx => (AddEquiv.funUnique (Fin 1) _).injective (by rw [map_zero]; exact hx)) ?_
      (fun g x _ => rfl) (W5HomRange.sumSimple_rectZ_of_ne Fs hw.1 hii' _ _
        ((mHomSum I hI hw).basicY j)
        (W3Cogen.isBasicRep_dual Fs _ ((mHomSum I hI hw).basicX j)) hXi hYi)
    rw [eq_top_iff]
    intro y _
    exact ⟨(AddEquiv.funUnique (Fin 1) _).symm y, trivial, by simp⟩
  have hother : ∀ a : Fin I.t, ∃ a' : Fin I.t, a' ≠ a := fun a =>
    if h : (a : ℕ) = 0 then ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    else ⟨⟨0, by omega⟩, fun e => h (congrArg Fin.val e).symm⟩
  rcases hZ c hcmem with hlen | hcross
  · match hc : c, hlen with
    | [], _ =>
      refine key (i := ⟨0, by omega⟩) (i' := ⟨1, by omega⟩)
        (fun e => by have := congrArg Fin.val e; simp at this) (fun g _ => ?_) (fun g _ => ?_)
      · change (compY I I.shape[(j : ℕ)]).comp Φ g = 1
        rw [← hcdef]; rfl
      · change dualHom _ ((compX I I.shape[(j : ℕ)]).comp Φ g) = 1
        rw [← hcdef]
        exact map_one _
    | [f], _ =>
      have hf : f.idx < I.t := hcf f (by simp)
      obtain ⟨a', ha'⟩ := hother ⟨f.idx, hf⟩
      refine key (i := ⟨f.idx, hf⟩) (i' := a') (Ne.symm ha') (fun g hg => ?_) (fun g _ => ?_)
      · change (compY I I.shape[(j : ℕ)]).comp Φ g = 1
        rw [← hcdef]
        exact loc_of_basicOf (isBasicOf_facRep I hw hf) g hg
      · change dualHom _ ((compX I I.shape[(j : ℕ)]).comp Φ g) = 1
        rw [← hcdef]
        exact map_one _
  · obtain ⟨f₁, f₂, hc, hne⟩ := (crossB_iff c).1 hcross
    have hf₁ : f₁.idx < I.t := hcf f₁ (by rw [hc]; simp)
    have hf₂ : f₂.idx < I.t := hcf f₂ (by rw [hc]; simp)
    have hc' : I.shape[(j : ℕ)] = [f₁, f₂] := hcdef ▸ hc
    refine key (i := ⟨f₁.idx, hf₁⟩) (i' := ⟨f₂.idx, hf₂⟩)
      (fun e => hne (congrArg Fin.val e)) (fun g hg => ?_) (fun g hg => ?_)
    · change (compY I I.shape[(j : ℕ)]).comp Φ g = 1
      rw [hc']
      exact loc_of_basicOf (isBasicOf_facRep I hw hf₁) g hg
    · change dualHom _ ((compX I I.shape[(j : ℕ)]).comp Φ g) = 1
      rw [hc']
      change dualHom _ (dualHom _ ((facRep I f₂).comp Φ g)) = 1
      rw [W3Cogen.dualHom_dualHom]
      exact loc_of_basicOf (isBasicOf_facRep I hw hf₂) g hg

/-- **`M` is a sum of simples** for a semisimple shape (`family:odd-image`). -/
theorem repM_sumSimple (hI : I.Valid) (hZ : SemiShape I.shape) (ht : 2 ≤ I.t) :
    SumSimple I.repM ⊤ := by
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  let e := MulEquiv.ofBijective Φ ⟨hw.2.1, hw.2.2.1⟩
  refine sumSimple_comap e.symm e.symm.surjective (mEquiv I hI hw).toAddMonoidHom (isInv_top _)
    (fun x _ h0 => (mEquiv I hI hw).injective (h0.trans (map_zero _).symm)) ?_
    (fun g x _ => ?_) (homSum_sumSimple _ (summand_sumSimple I hI hw hZ ht))
  · refine eq_top_iff.2 fun y _ => ⟨(mEquiv I hI hw).symm y, trivial, ?_⟩
    simp
  · have h := mEquiv_repM I hI hw (e.symm g) x
    have he : Φ (e.symm g) = g := e.apply_symm_apply g
    rw [he] at h
    exact h

/-! ### A section of `M^{dim M} → D(A_ρ)` -/

/-- The map `M^{dim M} → D(A_ρ)`, `y ↦ Σ_b ι_b(y_b)`. -/
noncomputable def lam : (Fin I.D → Fin I.D → ZMod I.p) →+ DualA I :=
  ∑ b, (liftB I b).comp (Pi.evalAddMonoidHom (fun _ : Fin I.D => Fin I.D → ZMod I.p) b)

theorem lam_apply (y : Fin I.D → Fin I.D → ZMod I.p) : lam I y = ∑ b, liftB I b (y b) := by
  simp [lam]

theorem lam_equivariant (g : I.grp) (y : Fin I.D → Fin I.D → ZMod I.p) :
    lam I (W9Cogen.piRep I.repM I.D g y) = σA I g (lam I y) := by
  rw [lam_apply, lam_apply, map_sum]
  exact Finset.sum_congr rfl fun b _ => liftB_equivariant I b g (y b)

/-- **A section of `M^{dim M} → D(A_ρ)` compatible with `D`**, when `M^{dim M}` is semisimple. -/
theorem exists_section (hss : IsSemisimpleAdd (W9Cogen.piRep I.repM I.D) ⊤) :
    ∃ s : DualA I →+ (Fin I.D → Fin I.D → ZMod I.p), (∀ f, lam I (s f) = f) ∧
      ∀ g f, s (σA I g f) = W9Cogen.piRep I.repM I.D g (s f) := by
  classical
  let X := (lam I).ker
  have hX : IsInv (W9Cogen.piRep I.repM I.D) X := fun g y hy => by
    change lam I _ = 0
    rw [lam_equivariant, (lam I).mem_ker.1 hy, map_zero]
  obtain ⟨Y, hYinv, -, hYX, hYsup⟩ := hss X le_top hX
  have hex : ∀ f : DualA I, ∃ y ∈ Y, lam I y = f := by
    intro f
    obtain ⟨z, hz⟩ := dualA_eq_sum_liftB I f
    have hzm : z ∈ Y ⊔ X := hYsup ▸ AddSubgroup.mem_top z
    obtain ⟨y, hy, x, hx, rfl⟩ := AddSubgroup.mem_sup.1 hzm
    refine ⟨y, hy, ?_⟩
    rw [hz, ← lam_apply, map_add, (lam I).mem_ker.1 hx, add_zero]
  have huniq : ∀ y ∈ Y, ∀ y' ∈ Y, lam I y = lam I y' → y = y' := by
    intro y hy y' hy' h
    have : y - y' ∈ Y ⊓ X := ⟨Y.sub_mem hy hy', by
      change lam I (y - y') = 0
      rw [map_sub, h, sub_self]⟩
    rw [hYX, AddSubgroup.mem_bot, sub_eq_zero] at this
    exact this
  choose sf hsfY hsf using hex
  let s : DualA I →+ (Fin I.D → Fin I.D → ZMod I.p) :=
    { toFun := sf
      map_zero' := huniq _ (hsfY 0) 0 Y.zero_mem (by rw [hsf, map_zero])
      map_add' := fun f f' => huniq _ (hsfY _) _ (Y.add_mem (hsfY f) (hsfY f'))
        (by rw [hsf, map_add, hsf, hsf]) }
  refine ⟨s, hsf, fun g f => huniq _ (hsfY _) _ (hYinv g _ (hsfY f)) ?_⟩
  change lam I (sf _) = lam I (W9Cogen.piRep I.repM I.D g (sf f))
  rw [hsf, lam_equivariant, hsf]

end Semi

end GroupIso.W11Cogen
