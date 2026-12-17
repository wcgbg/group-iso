import GroupIso.Classical.Alg.Cogen.W5.MSum
import GroupIso.Classical.Alg.Cogen.Odd
import GroupIso.Classical.Alg.Embed

/-!
# The odd-characteristic cogenerator: cogeneration from the universal model

A helper for `W3Cogen.oddModel_of_fieldData` (`family:representation-reduction`), namespace
`GroupIso.Classical.W5Cogen`.

"Proposition `family:odd-image` and Lemma `family:chain-injectives` give the injective types and
their embeddings in full matrix spaces modulo fixed scalar subspaces. The semisimple types are
already summands of the input matrix spaces. Applying Lemma `family:cogenerator` and these
embeddings yields `ι : Q ↪ I`" (`family:representation-reduction`). The answer `o` of the construction lists
`I`; it cogenerates `Q = N/P` as soon as it contains, compatibly with the generators, the input
module `M` (as a `HomSum` of the factors) and the chain injectives of the factors with `p ∣ n_i`
(`UnivEmb`), because these targets detect every vector of `N \ P` (`W4OddR.univ_detect`).

* `IsGen`: an element of the product `ClProd Fs` maps to the `j`-th listed generator.
* `UnivEmb`: `M` and, for every classical witness, every chain injective `chainN e / chainP e` of
  `W4OddR.univ_detect` embed in `I`, equivariantly for the listed generators and injectively
  modulo the denominators.
* `cogenerates_of_univEmb`: `UnivEmb` implies `ReprRedInst.Cogenerates` (`family:representation-reduction`).
  Proved, through `W4OddR.univ_detect`.
-/

namespace GroupIso.Classical.W5Cogen

open Matrix GroupIso.Classical GroupIso.Classical.W4OddR

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The element `g` of the product maps to the `j`-th listed generator. -/
def IsGen {Fs : Fin I.t → ClFactor I.p} (Φ : ClProd Fs →* I.grp) (j : ℕ) (g : ClProd Fs) : Prop :=
  ∀ i : Fin I.t, (((Φ g : I.Amb) i : GL _ _) : Matrix _ _ (ZMod I.p)) =
    decMat (decFp I.p) (I.d i) (I.d i) ((I.gens.getD j []).getD i [])

/-- **The universal model embeds in `I`** (`family:representation-reduction`):

* the input module `M` embeds in the numerator of `I`, compatibly with the listed generator
  matrices of `M` and of `I` modulo the denominator of `I`, and injectively modulo that
  denominator ("the semisimple types are already summands of the input matrix spaces");
* for every classical witness `(Fs, Φ)`, every chain injective `chainN e / chainP e` of the factors
  with `p ∣ n_i` (`family:chain-injectives`) maps to the numerator of `I`, sends `chainP e` into the
  denominator, is compatible with the listed generators modulo the denominator, and is injective
  modulo the denominators on `chainN e`. -/
def UnivEmb (o : ReprRedOut) : Prop :=
  (∃ hM : (Fin I.D → ZMod I.p) →+ (Fin o.modI.dim → ZMod I.p), (∀ v, hM v ∈ I.numOf o.modI) ∧
    (∀ j < I.gens.length, ∀ v, hM (I.genMat j *ᵥ v) -
      decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ hM v ∈
        I.denOf o.modI) ∧
    ∀ v, hM v ∈ I.denOf o.modI → v = 0) ∧
  ∀ (Fs : Fin I.t → ClFactor I.p) (Φ : ClProd Fs →* I.grp), I.ClassicalWitness Fs Φ →
    ∀ e : Option (Fin (divSet Fs).card),
      ∃ h : P6bC2Adj.JW (subFam Fs (divIdx Fs)) →+ (Fin o.modI.dim → ZMod I.p),
        (∀ y, h y ∈ I.numOf o.modI) ∧ (∀ y ∈ chainP Fs (divIdx Fs) e, h y ∈ I.denOf o.modI) ∧
        (∀ j < I.gens.length, ∀ g, IsGen I Φ j g → ∀ y, h (chainRep Fs (divIdx Fs) g y) -
          decMat (decFp I.p) o.modI.dim o.modI.dim (o.modI.act.getD j []) *ᵥ h y ∈
            I.denOf o.modI) ∧
        ∀ y ∈ chainN Fs (divIdx Fs) e, h y ∈ I.denOf o.modI → y ∈ chainP Fs (divIdx Fs) e

/-- An additive map between coordinate spaces over `F_p` is given by a matrix. -/
theorem exists_mat_of_addHom {m n : ℕ} (φ : (Fin n → ZMod I.p) →+ (Fin m → ZMod I.p)) :
    ∃ F : Matrix (Fin m) (Fin n) (ZMod I.p), ∀ v, F *ᵥ v = φ v :=
  ⟨LinearMap.toMatrix' (φ.toZModLinearMap I.p), fun v => by
    rw [LinearMap.toMatrix'_mulVec]
    rfl⟩

/-- Every listed generator is the image of an element of the product. -/
theorem exists_isGen (hI : I.Valid) {Fs : Fin I.t → ClFactor I.p} {Φ : ClProd Fs →* I.grp}
    (hw : I.ClassicalWitness Fs Φ) {j : ℕ} (hj : j < I.gens.length) : ∃ g, IsGen I Φ j g := by
  have hwf := hI.gens_wf _ (List.getElem_mem hj)
  let x : I.Amb := fun k => ((Matrix.isUnit_iff_isUnit_det _).2 ((hwf.2 k k.2).2)).unit
  have hx : x ∈ I.genSet := by
    refine ⟨j, hj, fun k => ?_⟩
    rw [List.getD_eq_getElem _ _ hj]
    rfl
  obtain ⟨g, hg⟩ := hw.2.2.1 ⟨x, Subgroup.subset_closure hx⟩
  refine ⟨g, fun k => ?_⟩
  rw [hg, List.getD_eq_getElem _ _ hj]
  rfl

/-- **Cogeneration from the universal model** (`family:representation-reduction`): if `I` contains the
universal model (`UnivEmb`), it cogenerates `Q = N/P`. For `x ∈ N \ P`, transport `N`, `P` and `x`
to the `HomSum` `B` of `M` (`mHomSum`, `mEquiv`); `W4OddR.univ_detect` detects `x` by a map into `B` or into a chain
injective, and composing with the embeddings of `UnivEmb` gives the required matrix. -/
theorem cogenerates_of_univEmb (hI : I.Valid) (hp : I.p ≠ 2) (o : ReprRedOut)
    (h : UnivEmb I o) : I.Cogenerates o := by
  intro x hxN hxP
  obtain ⟨Fs, Φ, hw⟩ := hI.classical
  obtain ⟨⟨hM, hMn, hMe, hMi⟩, hch'⟩ := h
  have hch := hch' Fs Φ hw
  set Hs := mHomSum I hI hw
  set τ := mEquiv I hI hw
  have hτe : ∀ g v, τ (I.repM (Φ g) v) = Hs.rep g (τ v) := mEquiv_repM I hI hw
  have hτi : Function.Injective τ := τ.injective
  obtain ⟨hNinv, hPinv⟩ := hI.inv
  have hN' : IsInv Hs.rep (I.Nsp.map τ.toAddMonoidHom) := by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨_, hNinv (Φ g) v hv, hτe g v⟩
  have hP' : IsInv Hs.rep (I.Psp.map τ.toAddMonoidHom) := by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨_, hPinv (Φ g) v hv, hτe g v⟩
  have hxP' : τ x ∉ I.Psp.map τ.toAddMonoidHom := by
    rintro ⟨v, hv, hvx⟩
    exact hxP (hτi hvx ▸ hv)
  have hgen : ∀ j g, IsGen I Φ j g → ∀ v, I.genMat j *ᵥ v = I.repM (Φ g) v :=
    fun j g hg v => (Alg.repM_gen I hg v).symm
  rcases univ_detect hp hw.1 Hs _ _ (AddSubgroup.map_mono hI.P_le_N) hN' hP' (τ x)
      ⟨x, hxN, rfl⟩ hxP' with ⟨f, hfP, hfe, hfx⟩ | ⟨e, f, hfN, hfP, hfe, hfx⟩
  · obtain ⟨F, hF⟩ := exists_mat_of_addHom I
      (hM.comp (τ.symm.toAddMonoidHom.comp (f.comp τ.toAddMonoidHom)))
    refine ⟨F, fun y _ => by rw [hF]; exact hMn _, fun y hy => ?_, fun j hj y hy => ?_, ?_⟩
    · rw [hF]
      change hM (τ.symm (f (τ y))) ∈ _
      rw [hfP (τ y) ⟨y, hy, rfl⟩, map_zero, map_zero]
      exact zero_mem _
    · obtain ⟨g, hg⟩ := exists_isGen I hI hw hj
      rw [hF, hF, hgen j g hg]
      change hM (τ.symm (f (τ (I.repM (Φ g) y)))) - _ *ᵥ hM (τ.symm (f (τ y))) ∈ _
      rw [hτe, hfe g (τ y) ⟨y, hy, rfl⟩]
      have e1 : τ.symm (Hs.rep g (f (τ y))) = I.genMat j *ᵥ τ.symm (f (τ y)) := by
        rw [hgen j g hg]
        apply τ.injective
        rw [hτe, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      rw [e1]
      exact hMe j hj _
    · rw [hF]
      intro h0
      exact hfx (by simpa using congrArg τ (hMi _ h0))
  · obtain ⟨hh, hhn, hhP, hhe, hhi⟩ := hch e
    obtain ⟨F, hF⟩ := exists_mat_of_addHom I (hh.comp (f.comp τ.toAddMonoidHom))
    refine ⟨F, fun y _ => by rw [hF]; exact hhn _, fun y hy => ?_, fun j hj y hy => ?_, ?_⟩
    · rw [hF]
      exact hhP _ (hfP (τ y) ⟨y, hy, rfl⟩)
    · obtain ⟨g, hg⟩ := exists_isGen I hI hw hj
      rw [hF, hF, hgen j g hg]
      change hh (f (τ (I.repM (Φ g) y))) - _ *ᵥ hh (f (τ y)) ∈ _
      rw [hτe]
      have e1 := hhP _ (hfe g (τ y) ⟨y, hy, rfl⟩)
      have e2 := hhe j hj g hg (f (τ y))
      rw [map_sub] at e1
      have : hh (f (Hs.rep g (τ y))) - decMat (decFp I.p) o.modI.dim o.modI.dim
          (o.modI.act.getD j []) *ᵥ hh (f (τ y)) =
          (hh (f (Hs.rep g (τ y))) - hh (chainRep Fs (divIdx Fs) g (f (τ y)))) +
          (hh (chainRep Fs (divIdx Fs) g (f (τ y))) - decMat (decFp I.p) o.modI.dim o.modI.dim
            (o.modI.act.getD j []) *ᵥ hh (f (τ y))) := by abel
      rw [this]
      exact add_mem e1 e2
    · rw [hF]
      exact fun h0 => hfx (hhi _ (hfN _) h0)

end GroupIso.Classical.W5Cogen
