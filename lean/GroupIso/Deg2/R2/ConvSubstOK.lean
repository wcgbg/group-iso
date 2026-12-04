import GroupIso.Deg2.R2.ConvSubstPull

/-!
# The substitution: the pulled back equation is a pullback

`transport:transport-quotient-its-affine-equation`, `transport:preimage-quotient`. `substPullHyp`: the substituted instance `instN f pres r` is
the pullback (`PullHyp`, `Deg2/R2/ConvPull.lean`) of the instance of `f` along `η = etaT`,
`σ = sigT`, `ι = iotT`. With `substRep` (the representations of the new modules exist), this
gives the same transporter and `m`, and the promises of the new instance.
-/

namespace GroupIso.Deg2.W3Convert

open Matrix GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.Alg

variable {R : RootPar} {f : CallSt} {pres : List (Option AuxPres)}

section Pull

variable [Fact R.p.Prime]

theorem spanVecs_NN (hs : SubstHyp R f pres) :
    spanVecs (decFp R.p) (DN f pres) (NN f pres R.r) =
      pullSub (etaT f pres R.p) (sigT f pres R.p) (iotT f pres R.p) (f.1.Nsp (decFp R.p)) := by
  unfold NN
  rw [pF_eq hs.pre, newD_eq_DN hs, FpLA.spanBasis_span, spanVecs_append',
    spanVecs_map' _ _ (sigT f pres R.p) (decVec_sigV hs), spanVecs_kerVs hs]
  rfl

theorem spanVecs_PN (hs : SubstHyp R f pres) :
    spanVecs (decFp R.p) (DN f pres) (PN f pres R.r) =
      pullSub (etaT f pres R.p) (sigT f pres R.p) (iotT f pres R.p) (f.1.Psp (decFp R.p)) := by
  unfold PN
  rw [pF_eq hs.pre, newD_eq_DN hs, FpLA.spanBasis_span, spanVecs_append',
    spanVecs_map' _ _ (sigT f pres R.p) (decVec_sigV hs), spanVecs_kerVs hs]
  rfl

/-- **The substituted instance is the pullback** of the instance of the call along `η`, `σ`,
`ι`. -/
theorem substPullHyp (hs : SubstHyp R f pres) :
    PullHyp f.1 (dimsN f pres) (repsN f pres) (PN f pres R.r) (NN f pres R.r)
      (f.1.c.map (sigV f pres R.r)) (sigV f pres R.r f.1.x) (sigV f pres R.r f.1.y)
      (etaT f pres R.p) (sigT f pres R.p) (iotT f pres R.p) where
  ησ := etaT_sigT hs
  σι := sigT_mem hs
  equiv := fun ρ ρ' hρ hρ' h => by
    have e1 : (updI f.1 (dimsN f pres) (repsN f pres) (PN f pres R.r) (NN f pres R.r)
        (f.1.c.map (sigV f pres R.r)) (sigV f pres R.r f.1.x) (sigV f pres R.r f.1.y)).L ρ' h =
        LT f pres R.p ρ' h := LN_eq_shapeMatR (r := R.r) hs.pre h
    rw [e1]
    exact (substEquiv hs hρ hρ' h).trans (congrArg (fun M => M * etaT f pres R.p * iotT f pres R.p)
      (L_eq_shapeMatR hs.pre h).symm)
  inv := fun ρ ρ' hρ hρ' h z hz => by
    have e1 : (updI f.1 (dimsN f pres) (repsN f pres) (PN f pres R.r) (NN f pres R.r)
        (f.1.c.map (sigV f pres R.r)) (sigV f pres R.r f.1.x) (sigV f pres R.r f.1.y)).L ρ' h =
        LT f pres R.p ρ' h := LN_eq_shapeMatR (r := R.r) hs.pre h
    rw [e1]
    exact substInv hs hρ hρ' h z hz
  N_eq := spanVecs_NN hs
  P_eq := spanVecs_PN hs
  x_eq := decVec_sigV hs _
  y_eq := decVec_sigV hs _
  c_eq := fun j => by
    by_cases hj : j < f.1.c.length
    · rw [getD_map_of_lt _ hj _ []]
      exact decVec_sigV hs _
    · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega),
        decVec_nil, decVec_nil]
      exact (Matrix.mulVec_zero _).symm

end Pull

/-! ### The representations of the new modules -/

section Rep

theorem exists_hom_cast {p a b : ℕ} (h : a = b) {gens : List (List ℕ)}
    {m : ℕ} {vals : List FMat}
    (hex : ∃ φ : genGroup m gens →* Matrix (Fin a) (Fin a) (ZMod p),
      HomOnGens gens (vals.map (decMat (decFp p) a a)) φ) :
    ∃ φ : genGroup m gens →* Matrix (Fin b) (Fin b) (ZMod p),
      HomOnGens gens (vals.map (decMat (decFp p) b b)) φ := by
  subst h; exact hex

/-- **The representations of the new modules exist**: a converted module has the representation
of its auxiliary module, the other modules keep theirs. -/
theorem substRep (hs : SubstHyp R f pres) :
    ∃ ρ', (instN f pres R.r).RepOK (decFp R.p) ρ' := by
  have : Fact R.p.Prime := ⟨hs.pre.prime⟩
  obtain ⟨ρ, hρ⟩ := hs.pre.valid.rep
  have hex : ∀ i < f.1.dims.length, ∃ φ : f.1.H →* Matrix (Fin (dN f pres i)) (Fin (dN f pres i))
      (ZMod R.p), HomOnGens f.1.gens ((repsN f pres).map fun rr =>
        decMat (decFp R.p) (dN f pres i) (dN f pres i) (rr.getD i [])) φ := by
    intro i hi
    have hvals : ∀ (vals : List FMat) (hv : ∀ j < f.1.gens.length,
        ((repsN f pres).getD j []).getD i [] = vals.getD j [])
        (hlen : vals.length = f.1.gens.length)
        (φ : f.1.H →* Matrix (Fin (dN f pres i)) (Fin (dN f pres i)) (ZMod R.p)),
        HomOnGens f.1.gens (vals.map (decMat (decFp R.p) (dN f pres i) (dN f pres i))) φ →
        HomOnGens f.1.gens ((repsN f pres).map fun rr =>
          decMat (decFp R.p) (dN f pres i) (dN f pres i) (rr.getD i [])) φ := by
      intro vals hv hlen φ hφ
      refine homOnGens_congr (fun j hj => ?_) hφ
      have hjr : j < (repsN f pres).length := by
        simp only [repsN, List.length_map, List.length_range]; rw [hs.pre.valid.reps_len]; exact hj
      rw [getD_map_of_lt _ (by rw [hlen]; exact hj) _ [], getD_map_of_lt _ hjr _ [], hv j hj]
    rcases hpk : pres.getD i none with _ | pr
    · obtain ⟨φ, hφ⟩ := exists_hom_cast (dN_none hpk).symm ⟨ρ i, homF hs.pre hρ hi⟩
      refine ⟨φ, hvals (colOf f i) (fun j hj => ?_) (by simp [colOf, hs.pre.valid.reps_len]) φ hφ⟩
      rw [repsN_getD hs.pre hj hi, hpk]
      simp only [Option.elim, colOf]
      rw [getD_map_of_lt _ (by rw [hs.pre.valid.reps_len]; exact hj) _ []]
    · have hP := (hs.conv i pr hpk).2.2.2
      obtain ⟨ρR, hR, -⟩ := hP.rep (ρ i) (homF hs.pre hρ hi)
      obtain ⟨φ, hφ⟩ := exists_hom_cast (dN_some hi hpk).symm ⟨ρR, hR⟩
      refine ⟨φ, hvals pr.mats (fun j hj => ?_) hP.mats_len φ hφ⟩
      rw [repsN_getD hs.pre hj hi, hpk]
      rfl
  have hex' : ∀ i, ∃ φ : f.1.H →* Matrix (Fin (dN f pres i)) (Fin (dN f pres i)) (ZMod R.p),
      i < f.1.dims.length → HomOnGens f.1.gens ((repsN f pres).map fun rr =>
        decMat (decFp R.p) (dN f pres i) (dN f pres i) (rr.getD i [])) φ := by
    intro i
    by_cases hi : i < f.1.dims.length
    · obtain ⟨φ, hφ⟩ := hex i hi
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨1, fun h => absurd h hi⟩
  refine ⟨fun i => (hex' i).choose, fun i hi => ?_⟩
  have hi' : i < f.1.dims.length := by
    simpa [instN, updI, dimsN_length] using hi
  exact (hex' i).choose_spec hi'

end Rep

end GroupIso.Deg2.W3Convert
