import GroupIso.W4DMisc.FrValid

/-!
# `transport:frames`: the catalogue

`transport:frames`: "The additional original representation on `E` increases the dimension
budget by `O(d)`, and `GL(E)` acts trivially on the catalogue. The hypotheses of
Theorem `transport:degree-two-evaluation` therefore hold." The catalogue of `frInst` is that of the
input (the generators `(a, 1)` acting trivially), and its conditions follow from those of the
input with the original dimension `d` replaced by `d + e ≥ d` (`frCat_ok`).
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.ThreeTensor.TTI GroupIso.GroupIsoSec.ModAlg Matrix

/-! ### Transport along equal sizes -/

theorem spanVecs_cast_internal {p : ℕ} {n n' : ℕ} (h : n = n') {ι : Type} [DecidableEq ι]
    (vs : ι → List FVec)
    (H : DirectSum.IsInternal (fun α => spanVecs (decFp p) n (vs α)) ∧
      ∀ α, spanVecs (decFp p) n (vs α) ≠ ⊥) :
    DirectSum.IsInternal (fun α => spanVecs (decFp p) n' (vs α)) ∧
      ∀ α, spanVecs (decFp p) n' (vs α) ≠ ⊥ := by
  subst h; exact H

theorem spanVecs_cast_map {p : ℕ} {n n' : ℕ} (h : n = n') (A : Matrix (Fin n) (Fin n) (ZMod p))
    (vs vs' : List FVec)
    (H : (spanVecs (decFp p) n vs).map (Matrix.toLin' A) = spanVecs (decFp p) n vs') :
    (spanVecs (decFp p) n' vs).map (Matrix.toLin' (castM h A)) = spanVecs (decFp p) n' vs' := by
  subst h; simpa using H

theorem simpleSectionBound_of_surj {B B' : Type} [Group B] [Group B'] {T T' : ℕ}
    (hB : SimpleSectionBound B T) (hT : T ≤ T') (f : B →* B') (hf : Function.Surjective f) :
    SimpleSectionBound B' T' := by
  intro S _ hS hsimp hnc hna
  have hBB' : IsSection B' B :=
    ⟨⊤, f.comp (Subgroup.topEquiv (G := B)).toMonoidHom, hf.comp (Subgroup.topEquiv).surjective⟩
  exact (hB S (hS.trans hBB') hsimp hnc hna).trans hT

theorem padL_getD_lt {α : Type} (d x : α) (n : ℕ) (l : List α) (k : List FMat) {g : ℕ}
    (hg : g < n) : (padL d x n l k).getD g d = l.getD g d := by
  rw [padL, List.getD_append _ _ _ _ (by simpa using hg), List.getD_eq_getElem _ _ (by simpa using hg),
    List.getElem_map, List.getElem_range]

theorem padL_getD_ge {α : Type} (d x : α) (n : ℕ) (l : List α) (k : List FMat) {g : ℕ}
    (hg : n ≤ g) (hk : g - n < k.length) : (padL d x n l k).getD g d = x := by
  rw [padL, List.getD_append_right _ _ _ _ (by simpa using hg)]
  simp only [List.length_map, List.length_range]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

theorem ncard_cast_le {p : ℕ} [Fact p.Prime] {n n' : ℕ} (h : n = n') {G G' : Type*}
    (P : G → Prop) (P' : G' → Prop) (f : G' → G) (hf : ∀ g', P' g' → P (f g'))
    (A : G → Matrix (Fin n) (Fin n) (ZMod p)) (vs : List FVec) :
    (Set.range fun g' : {g' // P' g'} => fun v : spanVecs (decFp p) n' vs =>
        (castM h (A (f g'.1))).mulVec (v : Fin n' → ZMod p)).ncard ≤
      (Set.range fun g : {g // P g} => fun v : spanVecs (decFp p) n vs =>
        (A g.1).mulVec (v : Fin n → ZMod p)).ncard := by
  subst h
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨⟨g', hg'⟩, rfl⟩
  exact ⟨⟨f g', hf g' hg'⟩, by simp⟩

section Cat

variable (r c : ℕ) (I : FramesInst) [Fact I.p.Prime] (hH : FrHyp r c I)

omit [Fact I.p.Prime] in
include hH in
theorem frD_cat (k : ℕ) : I.d (I.s + k) = (frBase r c I).d (I.s + 1 + k) := by
  have := frD_shift r c I hH.s_le (I.s + k)
  rw [show shiftIdx I.s (I.s + k) = I.s + 1 + k by simp [shiftIdx]; omega] at this
  exact this.symm

include hH in
/-- On the catalogue, `(a, h)` acts by `ρ(h)` (`transport:frames`). -/
theorem rho_cat0 (ρ' : (i : ℕ) → (frBase r c I).H →*
      Matrix (Fin ((frBase r c I).d i)) (Fin ((frBase r c I).d i)) (ZMod I.p))
    (hρ' : (frBase r c I).RepOK (decFp (frBase r c I).field.p) ρ') {k : ℕ}
    (hk : I.s + k < I.dims.length) (x : (frBase r c I).H) :
    ρ' (I.s + 1 + k) x = castM (frD_cat r c I hH k)
      (restrictRho r c I hH.nb hH.perms hH.s_le ρ' (I.s + k) (hsnd r c I hH.nb hH.perms x)) := by
  have hi : I.s + 1 + k < (frBase r c I).dims.length := by
    rw [frDims_length r c I hH.s_le]; omega
  rw [rho_eq_rhoN r c I hH.nb hH.perms hH.s_le hH.reps_len hH.reps_row ρ' hρ' hi]
  rw [family_eq_castM (fun i => rhoN r c I hH.nb hH.perms hH.s_le
    (restrictRho r c I hH.nb hH.perms hH.s_le ρ') i x)
    (show shiftIdx I.s (I.s + k) = I.s + 1 + k by simp [shiftIdx]; omega)]
  rw [rhoN_shift, castM_trans]

/-- A representation in the form of `CatalogueOK`, in the form of `FramesInst`. -/
def asMy (ρ' : (i : ℕ) → genGroup (frBase r c I).m (frBase r c I).gens →*
      Matrix (Fin (dimFn (frBase r c I).dims i)) (Fin (dimFn (frBase r c I).dims i))
        (ZMod (frBase r c I).field.p)) (i : ℕ) :
    (frBase r c I).H →* Matrix (Fin ((frBase r c I).d i)) (Fin ((frBase r c I).d i)) (ZMod I.p) :=
  ρ' i

omit [Fact I.p.Prime] in
theorem frBase_p : (frBase r c I).field.p = I.p := rfl

include hH in
theorem rho_cat (ρ' : (i : ℕ) → genGroup (frBase r c I).m (frBase r c I).gens →*
      Matrix (Fin (dimFn (frBase r c I).dims i)) (Fin (dimFn (frBase r c I).dims i))
        (ZMod (frBase r c I).field.p))
    (hρ' : (frBase r c I).RepOK (decFp (frBase r c I).field.p) ρ') {k : ℕ}
    (hk : I.s + k < I.dims.length) (x : genGroup (frBase r c I).m (frBase r c I).gens) :
    ρ' (I.s + 1 + k) x = castM (frD_cat r c I hH k)
      (restrictRho r c I hH.nb hH.perms hH.s_le (asMy r c I ρ') (I.s + k) (hsnd r c I hH.nb hH.perms x)) :=
  rho_cat0 r c I hH (asMy r c I ρ') hρ' hk x

include hH in
/-- **The joint auxiliary image is unchanged** (`transport:frames`: `GL(E)` acts trivially on
the catalogue). -/
theorem frSS (ρ' : (i : ℕ) → genGroup (frBase r c I).m (frBase r c I).gens →*
      Matrix (Fin (dimFn (frBase r c I).dims i)) (Fin (dimFn (frBase r c I).dims i))
        (ZMod (frBase r c I).field.p))
    (hρ' : (frBase r c I).RepOK (decFp (frBase r c I).field.p) ρ')
    (hlay : I.s + I.cat.nR + I.cat.nL = I.dims.length) {T T' : ℕ} (hT : T ≤ T')
    (hss : SimpleSectionBound (MonoidHom.pi fun i : Fin (I.cat.nR + I.cat.nL) =>
      restrictRho r c I hH.nb hH.perms hH.s_le (asMy r c I ρ') (I.s + i)).toHomUnits.range T) :
    SimpleSectionBound (MonoidHom.pi fun i : Fin ((frCat c I).nR + (frCat c I).nL) =>
      ρ' (I.s + 1 + i)).toHomUnits.range T' := by
  have hN : (frCat c I).nR + (frCat c I).nL = I.cat.nR + I.cat.nL := by
    simp [frCat, CataloguePres.nL]
  let Ψ : ((i : Fin (I.cat.nR + I.cat.nL)) → Matrix (Fin (I.d (I.s + i))) (Fin (I.d (I.s + i)))
      (ZMod I.p)) →* ((i : Fin ((frCat c I).nR + (frCat c I).nL)) →
        Matrix (Fin (dimFn (frBase r c I).dims (I.s + 1 + i)))
          (Fin (dimFn (frBase r c I).dims (I.s + 1 + i))) (ZMod I.p)) :=
    MonoidHom.pi fun i' => (castHom (frD_cat r c I hH i')).comp
      (Pi.evalMonoidHom (fun i : Fin (I.cat.nR + I.cat.nL) =>
        Matrix (Fin (I.d (I.s + i))) (Fin (I.d (I.s + i))) (ZMod I.p)) (Fin.cast hN i'))
  let old := (MonoidHom.pi fun i : Fin (I.cat.nR + I.cat.nL) =>
      restrictRho r c I hH.nb hH.perms hH.s_le (asMy r c I ρ') (I.s + i)).toHomUnits
  let new := (MonoidHom.pi fun i : Fin ((frCat c I).nR + (frCat c I).nL) =>
      ρ' (I.s + 1 + i)).toHomUnits
  have key : ∀ x, new x = Units.map Ψ (old (hsnd r c I hH.nb hH.perms x)) := by
    intro x
    apply Units.ext
    funext i'
    have hk : I.s + (i' : ℕ) < I.dims.length := by have := i'.2; omega
    exact rho_cat r c I hH ρ' hρ' hk x
  let f : old.range →* new.range :=
    ((Units.map Ψ).comp old.range.subtype).codRestrict new.range fun u => by
      obtain ⟨h₀, hh₀⟩ := u.2
      refine ⟨iotaH r c I hH.nb hH.perms h₀, (key _).trans ?_⟩
      show Units.map Ψ (old (hsnd r c I hH.nb hH.perms (iotaH r c I hH.nb hH.perms h₀))) =
        Units.map Ψ u.1
      rw [hsnd_iotaH, hh₀]
  refine simpleSectionBound_of_surj hss hT f ?_
  rintro ⟨v, x, rfl⟩
  exact ⟨⟨old (hsnd r c I hH.nb hH.perms x), ⟨_, rfl⟩⟩, Subtype.ext (key x).symm⟩

end Cat

end GroupIso.W4DMisc

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.R4b GroupIso.ThreeTensor.TTI Matrix

section Main

variable (r c : ℕ) {κ β C : ℕ} (I : FramesInst)

theorem frDims_take (hs : I.s ≤ I.dims.length) :
    ((frBase r c I).dims.take (I.s + 1)).sum = (I.dims.take I.s).sum + I.e := by
  show ((insAt I.s I.e I.dims).take (I.s + 1)).sum = _
  have hl : (I.dims.take I.s).length = I.s := by simp; omega
  rw [insAt, List.take_append, hl, show I.s + 1 - I.s = 1 by omega,
    List.take_of_length_le (by omega : (I.dims.take I.s).length ≤ I.s + 1)]
  simp

theorem frDims_drop (hs : I.s ≤ I.dims.length) :
    (frBase r c I).dims.drop (I.s + 1) = I.dims.drop I.s := by
  show (insAt I.s I.e I.dims).drop (I.s + 1) = _
  have hl : (I.dims.take I.s).length = I.s := by simp; omega
  rw [insAt, List.drop_append, hl]
  simp [List.drop_eq_nil_of_le (by omega : (I.dims.take I.s).length ≤ I.s + 1)]

/-- **The catalogue conditions for `frInst`** (`transport:frames`). -/
theorem frCat_ok (hv : I.Valid r κ β c C) (ρ' : (i : ℕ) → genGroup (frBase r c I).m (frBase r c I).gens →*
      Matrix (Fin (dimFn (frBase r c I).dims i)) (Fin (dimFn (frBase r c I).dims i))
        (ZMod (frBase r c I).field.p))
    (hρ' : (frBase r c I).RepOK (decFp (frBase r c I).field.p) ρ') :
    CatalogueOK (frBase r c I).field.p (frBase r c I).m (frBase r c I).gens (frBase r c I).dims
      (I.s + 1) (frCat c I) ρ' κ β C := by
  have hH := frHyp_of_valid hv
  have := Fact.mk hH.prime
  have hρ := restrictRho_repOK r c I hH.nb hH.perms hH.s_le hH.reps_len hH.reps_row (asMy r c I ρ') hρ'
  obtain ⟨hlay, hsl, hint, ⟨σ, hσperm, hσmap, hσstab⟩, hlines, hdim, hss⟩ := hv.catalogue _ hρ
  have hd : (I.dims.take I.s).sum ≤ ((frBase r c I).dims.take (I.s + 1)).sum := by
    rw [frDims_take r c I hH.s_le]; omega
  have hnL : (frCat c I).nL = I.cat.nL := by simp [frCat, CataloguePres.nL]
  refine ⟨?_, hsl, ?_, ⟨fun t => (σ t).comp (hsnd r c I hH.nb hH.perms), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [frDims_length r c I hH.s_le, hnL]
    show I.s + 1 + I.cat.nR + I.cat.nL = _
    omega
  · intro t ht
    exact spanVecs_cast_internal (frD_cat r c I hH t) _ (hint t ht)
  · intro t ht g hg π hπ
    have ht' : t < I.cat.nR := ht
    have hgF : g < (frGens c I).length := hg
    have hmem : π ∈ (frBase r c I).H := mem_genGroup_of_permRep (List.getElem_mem hg) hπ
    by_cases hgn : g < I.gens.length
    · obtain ⟨τ, hτ⟩ := hH.perms _ (List.getElem_mem hgn)
      have e : hsnd r c I hH.nb hH.perms (⟨π, hmem⟩ : (frBase r c I).H) =
          ⟨τ, mem_genGroup_of_permRep (List.getElem_mem hgn) hτ⟩ := by
        rw [gen_lt_eq r c I hH.nb hH.perms hgn hgF hπ hτ hmem, hsnd_iotaH]
      show PermRep _ (((padL [] (idPerms I) I.gens.length I.cat.perms
        (glGens I.p 1 (frNB c I) I.e)).getD g []).getD t [])
        (σ t (hsnd r c I hH.nb hH.perms ⟨π, hmem⟩))
      rw [e, padL_getD_lt _ _ _ _ _ hgn]
      exact hσperm t ht' g hgn τ hτ
    · have hgn' : I.gens.length ≤ g := by omega
      have hk : g - I.gens.length < (glGens I.p 1 (frNB c I) I.e).length := by
        rw [frGens_length] at hgF; omega
      obtain ⟨a, -, ha⟩ := gen_ge_eq r c I hH.nb hH.perms hgn' hgF hπ hmem
      show PermRep _ (((padL [] (idPerms I) I.gens.length I.cat.perms
        (glGens I.p 1 (frNB c I) I.e)).getD g []).getD t [])
        (σ t (hsnd r c I hH.nb hH.perms ⟨π, hmem⟩))
      rw [ha, hsnd_kappaE, map_one, padL_getD_ge _ _ _ _ _ hgn' hk, idPerms,
        List.getD_eq_getElem _ _ (by simpa using ht'), List.getElem_map, List.getElem_range]
      exact permRep_range _
  · intro t ht h α
    have ht' : t < I.cat.nR := ht
    have hk : I.s + t < I.dims.length := by omega
    rw [rho_cat r c I hH ρ' hρ' hk]
    exact spanVecs_cast_map _ _ _ _ (hσmap t ht _ α)
  · intro t ht α
    have ht' : t < I.cat.nR := ht
    have hk : I.s + t < I.dims.length := by omega
    simp only [rho_cat r c I hH ρ' hρ' hk]
    refine le_trans (ncard_cast_le (frD_cat r c I hH t) (fun g => σ t g α = α)
      (fun g' => σ t (hsnd r c I hH.nb hH.perms g') α = α) (hsnd r c I hH.nb hH.perms)
      (fun g' hg' => hg') (fun g => restrictRho r c I hH.nb hH.perms hH.s_le (asMy r c I ρ') (I.s + t) g)
      ((I.cat.summands.getD t []).getD α [])) ?_
    exact (hσstab t ht α).trans (Nat.pow_le_pow_right hH.prime.pos (Nat.mul_le_mul_left _ hd))
  · intro ℓ hℓ
    have hℓ' : ℓ < I.cat.nL := by rw [hnL] at hℓ; exact hℓ
    have hℓl : ℓ < I.cat.lines.length := hℓ'
    obtain ⟨hval, hdeg, b, hb, hgen⟩ := hlines ℓ hℓ'
    have hmapl : ((frCat c I).lines.getD ℓ ([], [])) = ((I.cat.lines.getD ℓ ([], [])).1,
        padL ([], 0) ([1], 0) I.gens.length (I.cat.lines.getD ℓ ([], [])).2
          (glGens I.p 1 (frNB c I) I.e)) := by
      show (I.cat.lines.map _).getD ℓ ([], []) = _
      rw [List.getD_eq_getElem _ _ (by simpa using hℓl), List.getElem_map,
        List.getD_eq_getElem _ _ hℓl]
    have hF : (frCat c I).lineField (frBase r c I).field.p ℓ = I.cat.lineField I.p ℓ := by
      show (⟨I.p, ((frCat c I).lines.getD ℓ ([], [])).1⟩ : FieldPres) =
        ⟨I.p, (I.cat.lines.getD ℓ ([], [])).1⟩
      rw [hmapl]
    have hlj : ((frCat c I).lines.getD ℓ ([], [])).2 = padL ([], 0) ([1], 0) I.gens.length
        (I.cat.lines.getD ℓ ([], [])).2 (glGens I.p 1 (frNB c I) I.e) := by
      rw [hmapl]
    have hX0 : dimFn I.dims (I.s + I.cat.nR + ℓ) =
        dimFn (frBase r c I).dims (I.s + 1 + (frCat c I).nR + ℓ) := by
      have := frD_cat r c I hH (I.cat.nR + ℓ)
      rw [← Nat.add_assoc, ← Nat.add_assoc] at this
      exact this
    have hk : I.s + (I.cat.nR + ℓ) < I.dims.length := by omega
    have hrho : ∀ x : genGroup (frBase r c I).m (frBase r c I).gens,
        ρ' (I.s + 1 + (frCat c I).nR + ℓ) x = castM hX0
          (restrictRho r c I hH.nb hH.perms hH.s_le (asMy r c I ρ') (I.s + I.cat.nR + ℓ)
            (hsnd r c I hH.nb hH.perms x)) := by
      intro x
      rw [family_eq_castM (fun i => ρ' i x) (show I.s + 1 + (I.cat.nR + ℓ) =
        I.s + 1 + (frCat c I).nR + ℓ by show _ = I.s + 1 + I.cat.nR + ℓ; omega),
        rho_cat r c I hH ρ' hρ' hk x,
        family_eq_castM (fun i => restrictRho r c I hH.nb hH.perms hH.s_le (asMy r c I ρ') i
          (hsnd r c I hH.nb hH.perms x)) (show I.s + I.cat.nR + ℓ = I.s + (I.cat.nR + ℓ) by omega),
        castM_trans]
      exact castM_trans _ _ _
    have hpoly : ((frCat c I).lines.getD ℓ ([], [])).1 = (I.cat.lines.getD ℓ ([], [])).1 := by
      rw [hmapl]
    unfold CataloguePres.lineField
    rw [hpoly]
    simp only [hrho]
    dsimp only [frBase_p]
    let b' := b.reindex (finCongr hX0)
    have hb' : ∀ i, b' i = AdjoinRoot.root (I.cat.lineField I.p ℓ).toPoly ^ (i : ℕ) := fun i =>
      (Module.Basis.reindex_apply _ _ _).trans (hb _)
    have hequiv : ∀ a, b'.equivFun a = b.equivFun a ∘ finCongr hX0.symm := by
      intro a; funext i
      simp only [b', Module.Basis.equivFun_apply, Module.Basis.repr_reindex_apply,
        Function.comp_apply]
      rfl
    refine ⟨hval, hX0.symm.trans hdeg, b', hb', ?_⟩
    intro g hg π hπ
    have hgF : g < (frGens c I).length := hg
    have hmem : π ∈ (frBase r c I).H := mem_genGroup_of_permRep (List.getElem_mem hg) hπ
    simp only [hlj]
    by_cases hgn : g < I.gens.length
    · rw [padL_getD_lt _ _ _ _ _ hgn]
      obtain ⟨τ, hτ⟩ := hH.perms _ (List.getElem_mem hgn)
      obtain ⟨hne, hact⟩ := hgen g hgn τ hτ
      refine ⟨hne, fun a => ?_⟩
      have e : hsnd r c I hH.nb hH.perms (⟨π, hmem⟩ : (frBase r c I).H) =
          ⟨τ, mem_genGroup_of_permRep (List.getElem_mem hgn) hτ⟩ := by
        rw [gen_lt_eq r c I hH.nb hH.perms hgn hgF hπ hτ hmem, hsnd_iotaH]
      have key : castM hX0 (restrictRho r c I hH.nb hH.perms hH.s_le (asMy r c I ρ')
          (I.s + I.cat.nR + ℓ) (hsnd r c I hH.nb hH.perms ⟨π, hmem⟩)) *ᵥ
            (b.equivFun a ∘ finCongr hX0.symm) =
          b.equivFun ((I.cat.lineField I.p ℓ).dec ((I.cat.lines.getD ℓ ([], [])).2.getD g ([], 0)).1 *
            a ^ I.p ^ ((I.cat.lines.getD ℓ ([], [])).2.getD g ([], 0)).2) ∘ finCongr hX0.symm := by
        rw [castM_mulVec, e, hact]
      exact ((congrArg (fun v => _ *ᵥ v) (hequiv a)).trans key).trans (hequiv _).symm
    · have hgn' : I.gens.length ≤ g := by omega
      have hkg : g - I.gens.length < (glGens I.p 1 (frNB c I) I.e).length := by
        rw [frGens_length] at hgF; omega
      rw [padL_getD_ge _ _ _ _ _ hgn' hkg]
      obtain ⟨a₀, -, ha₀⟩ := gen_ge_eq r c I hH.nb hH.perms hgn' hgF hπ hmem
      have : Fact (Irreducible (I.cat.lineField I.p ℓ).toPoly) := ⟨hval.irreducible⟩
      have hdec : (I.cat.lineField I.p ℓ).dec [1] = 1 := by
        simp [FieldPres.dec]
      have h10 : (1 : (I.cat.lineField I.p ℓ).K) ≠ 0 := one_ne_zero
      refine ⟨by rw [show (([1], 0) : FElt × ℕ).1 = [1] from rfl]; exact hdec ▸ h10, fun a => ?_⟩
      have key : castM hX0 (restrictRho r c I hH.nb hH.perms hH.s_le (asMy r c I ρ')
          (I.s + I.cat.nR + ℓ) (hsnd r c I hH.nb hH.perms ⟨π, hmem⟩)) *ᵥ
            (b.equivFun a ∘ finCongr hX0.symm) =
          b.equivFun ((I.cat.lineField I.p ℓ).dec [1] * a ^ I.p ^ 0) ∘ finCongr hX0.symm := by
        rw [castM_mulVec, ha₀, hsnd_kappaE, map_one, Matrix.one_mulVec, hdec, one_mul, pow_zero,
          pow_one]
      exact ((congrArg (fun v => _ *ᵥ v) (hequiv a)).trans key).trans (hequiv _).symm
  · rw [frDims_drop r c I hH.s_le]
    exact hdim.trans (Nat.mul_le_mul_left _ hd)
  · exact frSS r c I hH ρ' hρ' hlay (Nat.pow_le_pow_right hH.prime.pos (Nat.mul_le_mul_left _ hd))
      hss

end Main

end GroupIso.W4DMisc
