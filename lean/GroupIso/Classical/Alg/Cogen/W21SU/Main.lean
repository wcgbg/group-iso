import GroupIso.Classical.Alg.Cogen.W21SU.Coord
import GroupIso.Classical.Alg.Cogen.W21SU.Transfer
import GroupIso.Classical.Alg.Cogen.W21SU.StdModels
import GroupIso.Classical.Alg.Cogen.W20SU.Crit
import GroupIso.Classical.Alg.Cogen.W20.Bridge
import GroupIso.Classical.Alg.Cogen.W16.TypeCore

/-!
# The degree-two module of a special unitary factor from the standard model

A helper for `W20CogenSU.su_fqOut_injective_models` (`family:combined-characteristic-two-action`, `family:binary-images`, `family:representation-reduction`), namespace `GroupIso.W21CogenSU`.

For `p = 2` and an ambient module `M` all of whose components are same-factor products of degree
two of a factor `a` of special unitary type, `M` is a power of the standard model of the factor
(`Coord.lean`, through the classical witness), so `su_std_models` and `injective_models_of_pow`
give the injectivity of `M/M^D` and the embeddings of the simple subquotients without type images
(`repM_models`); the type modules of the instance pull back to the trivial line and the natural
module of the standard model along the subquotient isomorphisms (`stdNoType_of_noTypeSub`). The
answer `W17Cogen.fqOut` is `M` itself with the denominator `M^D` (`models_of_repM`).

* `smul_mem_of_zmod`, `map_zmod_smul`, `natGL_val`: small helpers.
* `stdNoType_of_noTypeSub`, `repM_models`, `models_of_repM`.

All proved, from `su_std_models` (`StdModels.lean`).
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen
  GroupIso.W17Cogen GroupIso.W11Cogen GroupIso.Classical.W5Cogen GroupIso.GroupIsoSec.ModAlg
  GroupIso.GroupIsoSec.CohomAlg2 Matrix P6bC2Img

section Helpers

variable {p : ℕ} [Fact p.Prime] {V V' : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [AddCommGroup V'] [Module (ZMod p) V']

theorem smul_mem_of_zmod (X : AddSubgroup V) (c : ZMod p) {v : V} (hv : v ∈ X) : c • v ∈ X := by
  rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
  exact X.nsmul_mem hv _

theorem map_zmod_smul (f : V →+ V') (c : ZMod p) (v : V) : f (c • v) = c • f v :=
  (f.toZModLinearMap p).map_smul c v

end Helpers

variable (I : ReprRedInst) [Fact I.p.Prime]

omit [Fact I.p.Prime] in
theorem natGL_val {a : ℕ} (ha : a < I.t) (g : I.grp) :
    ((I.natGL a g : GL _ _) : Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) =
      (((g : I.Amb) ⟨a, ha⟩ : GL _ _) : Matrix _ _ (ZMod I.p)) := by
  unfold ReprRedInst.natGL
  rw [dite_eq_left ha]
  rfl

/-- **The type modules of the instance pull back to those of the standard model.** If a simple
subquotient `X₁/X₀` of `M` contains no type image and is isomorphic (for the witness group) to a
subquotient `N'/P'` of the standard model, then `N'/P'` contains no image of the trivial line and
none of the natural module: compose with the inverse isomorphism and with the natural coordinates
`ψ` of the classical witness. -/
theorem stdNoType_of_noTypeSub {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) {a : ℕ} (ha : a < I.t) {e : ℕ}
    [Module (ZMod I.p) (Fs ⟨a, ha⟩).K]
    {X₁ X₀ : AddSubgroup (Fin I.D → ZMod I.p)}
    {N' P' : AddSubgroup (Fin e → Matrix (Fin (Fs ⟨a, ha⟩).n) (Fin (Fs ⟨a, ha⟩).n)
      (Fs ⟨a, ha⟩).K)}
    (hs : IsSimpleAdd I.repM X₁ X₀) (hnt : W20CogenSU.NoTypeSub I I.repM X₁ X₀)
    (hsN' : IsSimpleAdd (stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e) N' P')
    (hiso : IsoAdd (I.repM.comp Φ) X₁ X₀ (stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e) N' P') :
    StdNoType (ClProd.nat Fs ⟨a, ha⟩) (stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e) N' P' := by
  have hΦ := hw.2.2.1
  obtain ⟨k, ⟨hkN, hkP, hkeq⟩, hkinj, -⟩ := isoAdd_symm I.p
    (fun h x hx => hs.invN (Φ h) x hx) hsN'.invN hsN'.invP hiso
  refine ⟨fun v hv hfix => ?_, fun T hT hTeq x => ?_⟩
  · -- the trivial line
    set w := k v with hwdef
    have hw1 : w ∈ X₁ := hkN v hv
    have hw2 : ∀ g, I.repM g w - w ∈ X₀ := by
      intro g
      obtain ⟨h, rfl⟩ := hΦ g
      have a1 := hkeq h v hv
      have a2 := hkP _ (hfix h)
      rw [map_sub] at a2
      have := X₀.sub_mem a2 a1
      change k (stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e h v) - k v -
        (k (stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e h v) - I.repM (Φ h) (k v)) ∈ X₀ at this
      convert this using 1
      abel
    let T₀ : (Fin (I.udim none) → ZMod I.p) →+ (Fin I.D → ZMod I.p) :=
      { toFun := fun x => x 0 • w
        map_zero' := by simp
        map_add' := fun x y => by simp [add_smul] }
    have hT₀ := hnt none (fun u hu => by cases hu) T₀ (fun x => smul_mem_of_zmod X₁ _ hw1)
      (fun g x => by
        have e1 : ((I.kerTypeRep none g : GL (Fin (I.udim none)) (ZMod I.p)) :
            Matrix (Fin (I.udim none)) (Fin (I.udim none)) (ZMod I.p)) = 1 := by
          simp [ReprRedInst.kerTypeRep]
        change (((I.kerTypeRep none g : GL (Fin (I.udim none)) (ZMod I.p)) :
            Matrix (Fin (I.udim none)) (Fin (I.udim none)) (ZMod I.p)) *ᵥ x) 0 • w -
          I.repM g (x 0 • w) ∈ X₀
        have e2 : I.repM g (x 0 • w) = x 0 • I.repM g w :=
          map_zmod_smul (I.repM g).toAddMonoidHom (x 0) w
        rw [e1, Matrix.one_mulVec, e2]
        have := smul_mem_of_zmod X₀ (-(x 0)) (hw2 g)
        convert this using 1
        simp only [smul_sub, neg_smul]
        abel)
    have hw0 : w ∈ X₀ := by
      have := hT₀ fun _ => 1
      simpa [T₀] using this
    exact hkinj v hv hw0
  · -- the natural module
    obtain ⟨ψ, hψ⟩ := hw.2.2.2
    let T' : (Fin (I.udim (some (a, false))) → ZMod I.p) →+ (Fin I.D → ZMod I.p) :=
      k.comp (T.comp (ψ ⟨a, ha⟩).symm.toAddMonoidHom)
    have hT' := hnt (some (a, false)) (fun u hu => by cases hu; exact ha) T'
      (fun y => hkN _ (hT _)) (fun g y => by
        obtain ⟨h, rfl⟩ := hΦ g
        obtain ⟨v, rfl⟩ := (ψ ⟨a, ha⟩).surjective y
        have e1 : ((I.kerTypeRep (some (a, false)) (Φ h) : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ
            ψ ⟨a, ha⟩ v = ψ ⟨a, ha⟩ (((ClProd.nat Fs ⟨a, ha⟩ h : GL _ _) : Matrix _ _ _) *ᵥ v) := by
          rw [← hψ h ⟨a, ha⟩ v]
          change ((I.natGL a (Φ h) : GL (Fin (I.d a)) (ZMod I.p)) :
            Matrix (Fin (I.d a)) (Fin (I.d a)) (ZMod I.p)) *ᵥ ψ ⟨a, ha⟩ v = _
          rw [natGL_val I ha]
        change k (T ((ψ ⟨a, ha⟩).symm (((I.kerTypeRep (some (a, false)) (Φ h) : GL _ _) :
          Matrix _ _ (ZMod I.p)) *ᵥ ψ ⟨a, ha⟩ v))) -
            I.repM (Φ h) (k (T ((ψ ⟨a, ha⟩).symm (ψ ⟨a, ha⟩ v)))) ∈ X₀
        rw [e1, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]
        have a1 := hkP _ (hTeq h v)
        have a2 := hkeq h _ (hT v)
        rw [map_sub] at a1
        have := X₀.add_mem a1 a2
        change k (T (((ClProd.nat Fs ⟨a, ha⟩ h : GL _ _) : Matrix _ _ _) *ᵥ v)) -
          k (stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e h (T v)) +
            (k (stdRep I.p (ClProd.nat Fs ⟨a, ha⟩) e h (T v)) - I.repM (Φ h) (k (T v))) ∈ X₀
          at this
        convert this using 1
        abel)
    have := hT' (ψ ⟨a, ha⟩ x)
    change k (T ((ψ ⟨a, ha⟩).symm (ψ ⟨a, ha⟩ x))) ∈ X₀ at this
    rw [AddEquiv.symm_apply_apply] at this
    exact hkinj _ (hT x) this

/-- **Injectivity of `M/M^D` and the embeddings, in the coordinates of `M`**, for one special
unitary factor in characteristic two, from `su_std_models`. -/
theorem repM_models (hI : I.Valid) (hp : I.p = 2) (a : ℕ)
    (hZ : ∀ c ∈ I.shape, W12Cogen.blockB a c = true ∧ c.length = 2)
    (h2 : ∃ c ∈ I.shape, c.length = 2)
    (hsu : ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
      ∀ ha : a < I.t, GroupIso.W16Cogen.clKind (Fs ⟨a, ha⟩).form = .SU) :
    IsAInjective I.repM I.repM ⊤ (fixedSub I.repM) ∧
      ∀ X₁ X₀ : AddSubgroup (Fin I.D → ZMod I.p), IsSimpleAdd I.repM X₁ X₀ →
        W20CogenSU.NoTypeSub I I.repM X₁ X₀ →
          EmbedsAdd I.repM X₁ X₀ I.repM ⊤ (fixedSub I.repM) := by
  classical
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  have hZa : ∀ c ∈ I.shape, ∀ f ∈ c, f.idx = a := fun c hc =>
    ((W12Cogen.blockB_iff a c).1 (hZ c hc).1).2
  obtain ⟨c₂, hc₂, hc₂l⟩ := h2
  have ha : a < I.t := by
    obtain ⟨f, hf⟩ : ∃ f, f ∈ c₂ := List.exists_mem_of_length_pos (by omega)
    rw [← hZa c₂ hc₂ f hf]
    exact hI.factors c₂ hc₂ f hf
  -- the unitary form of the factor
  have hk := hsu Fs Φ hw ha
  obtain ⟨σ, H, hFa⟩ : ∃ σ H, (Fs ⟨a, ha⟩).form = .unitary σ H := by
    rcases hF : (Fs ⟨a, ha⟩).form with _ | J | ⟨σ, H⟩ | Q
    all_goals rw [hF] at hk
    all_goals simp [GroupIso.W16Cogen.clKind] at hk
    exact ⟨σ, H, rfl⟩
  have hV := (hw.1 ⟨a, ha⟩).1
  have hS := (hw.1 ⟨a, ha⟩).2
  have hV' : (ClForm.unitary σ H).Valid := by rw [← hFa]; exact hV
  have hS' : (ClForm.unitary σ H).Stable := by rw [← hFa]; exact hS
  obtain ⟨e, -, he⟩ := FiniteField.card (Fs ⟨a, ha⟩).K I.p
  -- the components
  have hcomp : ∀ c ∈ I.shape, ∃ δ₁ t₁ δ₂ t₂, c = [⟨a, δ₁, t₁⟩, ⟨a, δ₂, t₂⟩] := by
    intro c hc
    obtain ⟨f₁, f₂, rfl⟩ := List.length_eq_two.1 (hZ c hc).2
    have h₁ := hZa _ hc f₁ (by simp)
    have h₂ := hZa _ hc f₂ (by simp)
    obtain ⟨i₁, d₁, t₁⟩ := f₁
    obtain ⟨i₂, d₂, t₂⟩ := f₂
    simp only at h₁ h₂
    subst h₁ h₂
    exact ⟨d₁, t₁, d₂, t₂, rfl⟩
  obtain ⟨Θ, hΘ⟩ := exists_shapeIso I hp hw ha hFa hV he I.shape hcomp
  set ν := ClProd.nat Fs ⟨a, ha⟩ with hν
  set R := stdRep I.p ν e with hR
  have hsurj : ∀ x ∈ suG σ H, ∃ h, ν h = x := by
    intro x hx
    have key : ∀ F : ClForm (Fs ⟨a, ha⟩).K (Fs ⟨a, ha⟩).n, F = .unitary σ H → x ∈ F.derived :=
      by rintro F rfl; exact hx
    refine ⟨Function.update (1 : ClProd Fs) ⟨a, ha⟩ ⟨x, key _ hFa⟩, ?_⟩
    simp [hν, ClProd.nat]
  obtain ⟨hinjS, hembS⟩ := su_std_models hp σ H hV' hS' e he ν (nat_mem_uG hFa) hsurj
  let _ : Module (ZMod I.p) (Fs ⟨a, ha⟩).K := (ZMod.algebra (Fs ⟨a, ha⟩).K I.p).toModule
  have hm : 0 < I.shape.length := List.length_pos_of_mem hc₂
  exact injective_models_of_pow I.p Φ hw.2.2.1 I.repM R I.shape.length hm Θ
    (fun h v => hΘ h v) hinjS (W20CogenSU.NoTypeSub I I.repM) (StdNoType ν R)
    (fun X₁ X₀ N' P' hs hnt hsN' hiso => stdNoType_of_noTypeSub I hw ha hs hnt hsN' hiso) hembS

/-- **From the coordinates of `M` to the answer `fqOut`**: when every component has length two,
`fqOut I` is `M` with numerator everything and denominator the fixed vectors, and a representation
presenting it is `repM`. -/
theorem models_of_repM (hI : I.Valid) (hsh : I.shape.filter deg2B = I.shape)
    (ρ : I.grp →* GL (Fin (fqOut I).modI.dim) (ZMod I.p)) (hρ : I.PresRep (fqOut I).modI ρ)
    (h : IsAInjective I.repM I.repM ⊤ (fixedSub I.repM) ∧
      ∀ X₁ X₀ : AddSubgroup (Fin I.D → ZMod I.p), IsSimpleAdd I.repM X₁ X₀ →
        W20CogenSU.NoTypeSub I I.repM X₁ X₀ → EmbedsAdd I.repM X₁ X₀ I.repM ⊤ (fixedSub I.repM)) :
    IsAInjective I.repM (matRepZ ρ) (I.numOf (fqOut I).modI) (I.denOf (fqOut I).modI) ∧
      ∀ X₁ X₀ : AddSubgroup (Fin I.D → ZMod I.p), IsSimpleAdd I.repM X₁ X₀ →
        W20CogenSU.NoTypeSub I I.repM X₁ X₀ →
          EmbedsAdd I.repM X₁ X₀ (matRepZ ρ) (I.numOf (fqOut I).modI)
            (I.denOf (fqOut I).modI) := by
  revert ρ
  rw [W20CogenSL.fqOut_modI I hsh]
  suffices key : ∀ N (_ : N = I.D) (ρ : I.grp →* GL (Fin N) (ZMod I.p)),
      I.PresRep ⟨N, genMatsL I.p N I.dims I.gens (shapeT I.shape), idMatL N,
        fixL I.p N (genMatsL I.p N I.dims I.gens (shapeT I.shape))⟩ ρ →
      IsAInjective I.repM (matRepZ ρ) (I.numOf ⟨N, genMatsL I.p N I.dims I.gens (shapeT I.shape),
          idMatL N, fixL I.p N (genMatsL I.p N I.dims I.gens (shapeT I.shape))⟩)
          (I.denOf ⟨N, genMatsL I.p N I.dims I.gens (shapeT I.shape), idMatL N,
            fixL I.p N (genMatsL I.p N I.dims I.gens (shapeT I.shape))⟩) ∧
        ∀ X₁ X₀ : AddSubgroup (Fin I.D → ZMod I.p), IsSimpleAdd I.repM X₁ X₀ →
          W20CogenSU.NoTypeSub I I.repM X₁ X₀ →
            EmbedsAdd I.repM X₁ X₀ (matRepZ ρ)
              (I.numOf ⟨N, genMatsL I.p N I.dims I.gens (shapeT I.shape), idMatL N,
                fixL I.p N (genMatsL I.p N I.dims I.gens (shapeT I.shape))⟩)
              (I.denOf ⟨N, genMatsL I.p N I.dims I.gens (shapeT I.shape), idMatL N,
                fixL I.p N (genMatsL I.p N I.dims I.gens (shapeT I.shape))⟩) from
    key _ (shDimL_eq I hI)
  rintro N rfl ρ hρ
  set Q : QuotPres := ⟨I.D, genMatsL I.p I.D I.dims I.gens (shapeT I.shape), idMatL I.D,
    fixL I.p I.D (genMatsL I.p I.D I.dims I.gens (shapeT I.shape))⟩ with hQ
  have hlen : Q.act.length = I.gens.length := by simp [hQ, genMatsL]
  have hgen : ∀ j < I.gens.length, ∀ g : I.grp, (∀ i : Fin I.t, (((g : I.Amb) i : GL _ _) :
      Matrix _ _ (ZMod I.p)) = decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])) →
      ∀ v, decMat (decFp I.p) Q.dim Q.dim (Q.act.getD j []) *ᵥ v = I.repM g v := by
    intro j hj g hg v
    change decMat (decFp I.p) I.D I.D ((genMatsL I.p I.D I.dims I.gens (shapeT I.shape)).getD j [])
      *ᵥ v = _
    rw [decMat_genMatsL I hI hj, repM_gen I hg]
  -- the representation is `repM`
  have hmat : ∀ g v, matRepZ ρ g v = I.repM g v := by
    refine GroupIso.W7Cogen.grp_induction I (P := fun g => ∀ v, matRepZ ρ g v = I.repM g v)
      ?_ ?_ ?_ ?_
    · intro v
      rw [map_one, map_one]
    · intro g h hg hh v
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, hh, hg]
    · intro g hg v
      have a1 : I.repM g (I.repM g⁻¹ v) = v := by
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      have a2 : ∀ w, matRepZ ρ g⁻¹ (matRepZ ρ g w) = w := fun w => by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      calc matRepZ ρ g⁻¹ v = matRepZ ρ g⁻¹ (matRepZ ρ g (I.repM g⁻¹ v)) := by rw [hg, a1]
        _ = I.repM g⁻¹ v := a2 _
    · rintro g ⟨j, hj, hgj⟩ v
      change ((ρ g : GL (Fin I.D) (ZMod I.p)) : Matrix (Fin I.D) (Fin I.D) (ZMod I.p)) *ᵥ v = _
      rw [hρ j g hgj hj, hgen j hj g hgj]
  have hρeq : matRepZ ρ = I.repM := MonoidHom.ext fun g => LinearMap.ext fun v => hmat g v
  have hnum : I.numOf Q = ⊤ := by
    rw [ReprRedInst.numOf]
    change (spanVecs (decFp I.p) I.D (idMatL I.D)).toAddSubgroup = ⊤
    rw [spanVecs_idMatL I]
    rfl
  have hden : I.denOf Q = fixedSub I.repM := by
    ext v
    change v ∈ spanVecs (decFp I.p) Q.dim (fixL I.p Q.dim Q.act) ↔ _
    rw [W17Cogen.mem_fixL_iff, hlen]
    constructor
    · intro h
      refine GroupIso.W7Cogen.grp_induction I (P := fun g => I.repM g v = v) ?_ ?_ ?_ ?_
      · rw [map_one]; rfl
      · intro g h hg hh
        rw [map_mul, mul_apply_eq_comp, hh, hg]
      · intro g hg
        have e : I.repM g⁻¹ (I.repM g v) = v := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        rwa [hg] at e
      · rintro g ⟨j, hj, hgj⟩
        rw [← hgen j hj g hgj]
        exact h j hj
    · intro h j hj
      obtain ⟨g, hg⟩ := GroupIso.W7Cogen.exists_gen I hI hj
      rw [hgen j hj g hg]
      exact h g
  rw [hρeq, hnum, hden]
  exact h

end GroupIso.W21CogenSU
