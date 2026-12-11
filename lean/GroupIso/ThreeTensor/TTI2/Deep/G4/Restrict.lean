import GroupIso.ThreeTensor.TTI2.Deep.G4.Split
import GroupIso.ThreeTensor.TTI2.Deep.G4.Orbit

/-!
# Step G4: the restricted comparisons

`(tensor:restricted-call)` (`tensor:the-tensor-reductions`): for a coset `uK ⊆ H`, the comparison with group
`K`, the restricted actions, source `x` and target `α_{u⁻¹}(y)`. It is presented as the fibre
instance of `transport:fiber` with `N` unchanged (`rCall f u gs`,
`Deg2.Alg2.fibInst`): group `K = ⟨gs⟩`, source `0`, target `α_{u⁻¹}(y) - x` and translations
`α_k(x) - x`; its transporter is `{h ∈ K : u h ∈ Trans(f)}`.

* `fibIn_rCall`, `tinv_rCall`, `tr_rCall`: the hypotheses of the fibre instance, the invariant,
  and the transporter.
* `carries_rCall`: a comparison carrying the original spaces of `rCall f u gs` carries those of
  `f` (the representations of the restricted call are the restrictions of those of `f`).
-/

namespace GroupIso.W5Deep

open Matrix Module
open GroupIso.Deg2.Alg (CallSt grp tr origDim pOf idL instM rep_unique trans_unique
  permsOK_of_forall₂ closure_eq_genGroup genGroup_le)
open GroupIso.Deg2.Alg2 (fibInst MembOK' FibIn resRep resCh resRep_ok resCh_ok fibInst_valid
  fibInst_trans fibInst_H_le inclHom)
open GroupIso.ThreeTensor.TTI (TRoot CallOK PostT TLoc TPlan rootShape rootBook)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep (membA membA_spec parOK_of_tinv Psp_eq_bot)

/-- **The restricted comparison** `(tensor:restricted-call)` on the coset `u ⟨gs⟩`. -/
noncomputable def rCall (f : CallSt) (u : List ℕ) (gs : List (List ℕ)) : CallSt :=
  (fibInst membA f.1 f.1.N u gs, f.2)

variable {R : TRoot} {f : CallSt} (hf : TInv R f) {u : List ℕ} {u' : Equiv.Perm (Fin f.1.m)}
  (hu : PermRep f.1.m u u') (huH : u' ∈ f.1.H) {gs : List (List ℕ)} (hgs : PermsOK f.1.m gs)
  (hgsH : ∀ l ∈ gs, ∀ σ, PermRep f.1.m l σ → σ ∈ f.1.H)
include hf hu huH hgs hgsH

/-- The hypotheses of the fibre instance with `N` unchanged. -/
theorem fibIn_rCall : FibIn f.1 (pOf f) f.1.N u gs := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  have hP := Psp_eq_bot hf.P_nil (pOf f)
  have hdeg : f.1.field.deg = 1 := by rw [hf.ok.1.2.1]; rfl
  refine ⟨fun v hv' => hdeg ▸ hv.vecs_wf v (by simp [hv']), by rw [hP]; exact bot_le, le_rfl,
    fun ρ hρ h => (hv.invariant ρ hρ h).1, ⟨u', hu, huH⟩, hgs, hgsH,
    fun ρ ch hρ hch h _ => ?_, fun ρ ch hρ hch h _ => ?_⟩
  · show _ ∈ f.1.Nsp (decFp (pOf f))
    exact (f.1.Nsp (decFp (pOf f))).sub_mem ((f.1.Nsp (decFp (pOf f))).add_mem ((hv.invariant ρ hρ h).1 ⟨_, hv.x_mem, rfl⟩)
      (hch.1 h)) hv.y_mem
  · show _ ∈ f.1.Nsp (decFp (pOf f))
    exact (f.1.Nsp (decFp (pOf f))).sub_mem ((f.1.Nsp (decFp (pOf f))).add_mem ((hv.invariant ρ hρ h).1 ⟨_, hv.x_mem, rfl⟩)
      (hch.1 h)) hv.x_mem

/-- **The restricted comparison satisfies the invariant**, when `gs` has at most `L²` members. -/
theorem tinv_rCall (hlen : gs.length ≤ R.L * R.L) : TInv R (rCall f u gs) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  have hF := fibIn_rCall hf hu huH hgs hgsH
  have hvJ := fibInst_valid hv hf.ok.1.2.1 membA_spec hF
  refine ⟨⟨⟨hf.ok.1.1, hf.ok.1.2.1, hvJ⟩, hf.ok.2⟩, hf.mods, hf.shape, hf.P_nil, hf.m_le, hf.p_le,
    hlen, by simpa [rCall, fibInst] using hlen, hf.N_le, ?_⟩
  rcases hf.book with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.len, h.rest, h.dim_le, h.ref_le, h.pd_le⟩

/-- **The transporter of the restricted comparison** is `{h ∈ K : u h ∈ Trans(f)}`. -/
theorem tr_rCall (u'' : Equiv.Perm (Fin R.m)) (hu'' : PermRep R.m u u'') :
    grp (rCall f u gs) R.m = genGroup R.m gs ∧
    tr (rCall f u gs) R.m = {x | x ∈ genGroup R.m gs ∧ u'' * x ∈ tr f R.m} := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hm : f.1.m = R.m := hf.ok.2
  have hv := hf.ok.1.2.2
  have hF := fibIn_rCall hf hu huH hgs hgsH
  have hfield : f.1.field = FieldPres.prime (pOf f) := hf.ok.1.2.1
  have hvJ : (fibInst membA f.1 f.1.N u gs).ValidOver (decFp (pOf f)) 3 :=
    fibInst_valid hv hfield membA_spec hF
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm hu'' ⊢
  subst hm
  obtain rfl := hu''.unique hu
  refine ⟨rfl, ?_⟩
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have hρJ := resRep_ok hv hfield membA_spec hF hρ
  have hchJ := resCh_ok hv hfield membA_spec hF hρ hch
  ext σ
  constructor
  · intro hσ
    have h3 := (fibInst_trans hv hfield membA_spec hF hρJ hchJ hρ hch hu σ).1
      (hσ _ _ hρJ hchJ)
    refine ⟨h3.1, fun ρ' ch' hρ' hch' => ?_⟩
    have e := trans_unique hv rfl hρ hρ' hch hch'
    exact e ▸ h3.2
  · rintro ⟨hσK, hσT⟩ ρ' ch' hρ' hch'
    have h3 := (fibInst_trans hv hfield membA_spec hF hρJ hchJ hρ hch hu σ).2
      ⟨hσK, hσT ρ ch hρ hch⟩
    have e := trans_unique hvJ rfl hρJ hρ' hchJ hch'
    exact e ▸ h3

/-- **Carrying the original spaces of a restricted comparison** is carrying those of `f`. -/
theorem carries_rCall {q : CallSt} (hq : CarriesOrig R (rCall f u gs) q) : CarriesOrig R f q := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hm : f.1.m = R.m := hf.ok.2
  have hv := hf.ok.1.2.2
  have hF := fibIn_rCall hf hu huH hgs hgsH
  have hfield : f.1.field = FieldPres.prime (pOf f) := hf.ok.1.2.1
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  refine ⟨hq.len, hq.field, hq.dim, le_trans hq.le (genGroup_le hgsH), fun ρ hρ i hi j hj σ hσ hσf => ?_⟩
  have hρJ := resRep_ok hv hfield membA_spec hF hρ
  have hσr : σ ∈ grp (rCall f u gs) f.1.m :=
    hq.le (mem_genGroup_of_permRep (GroupIso.Deg2.Alg.getD_mem_of_lt hj []) hσ)
  exact hq.act _ hρJ i hi j hj σ hσ hσr

end GroupIso.W5Deep
