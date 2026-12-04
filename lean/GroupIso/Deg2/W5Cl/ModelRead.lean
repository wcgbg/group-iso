import GroupIso.Deg2.W5Cl.FixedPolyTime

/-!
# Reading the target model of the classical solver

Helpers for Steps C3–C4 of the classical solver (Subsubsection
`family:projected-equation-construction`), moved unchanged from
`W5Cl/Glue.lean` so that both characteristic branches can use them:

* `mdimL`, `modelVec`: the dimension of the flattened target model of
  `family:representation-reduction`, read in polynomial time, and the point `toModel · X` of the
  model (`family:projected-equation-construction`);
* `isoVia_iff`: the transporter condition is transported along an explicit isomorphism of
  subquotients.
-/

namespace GroupIso.W5Cl

open Matrix Turing.MultiTapeTM ComputableInPolyTime GroupIso.Classical GroupIso.Deg2
  GroupIso.Deg2.Cl GroupIso.Deg2.W3Cl

/-! ### Reading the target model -/

/-- The number `2 a b f` of coordinates of a summand, read from its fields. -/
def sizeL (S : SumPres) : ℕ := 2 * (S.a * S.b * (S.field.poly.length - 1))

theorem sizeL_polyTime : ComputableInPolyTime sizeL SumPres.enc encUnary := by
  have h : ComputableInPolyTime (fun t : SumPres.Tuple => 2 * (t.2.1 * t.2.2.1 * (t.1.2.length - 1)))
      SumPres.encTup encUnary := by polytime
  exact h.comp (of_eq (f := SumPres.equivTuple) fun _ => rfl)

/-- The dimension of the flattened target model, as a fold. -/
def mdimL (o : ReprRedOut) : ℕ := MTC.Alg.sumL (o.model.summands.map sizeL)

theorem mdimL_eq (o : ReprRedOut) : mdimL o = o.model.dim := by
  rw [mdimL, MTC.Alg.sumL_eq]
  rfl

theorem mdimL_polyTime : ComputableInPolyTime mdimL ReprRedOut.enc encUnary := by
  unfold mdimL
  have hl : ComputableInPolyTime (fun o : ReprRedOut => o.model.summands.map sizeL)
      ReprRedOut.enc (encList encUnary) :=
    ComputableInPolyTime.mapWith (f := fun q : ReprRedOut × SumPres => sizeL q.2)
      (sizeL_polyTime.comp (ComputableInPolyTime.snd _ _)) ComputableInPolyTime.id'
      (m_summands.comp o_model)
  exact MTC.Alg.sumL_polyTime' hl

/-- The point `X` of `E` in the flattened coordinates of the target model: `toModel · X`. -/
def modelVec (p : ℕ) (o : ReprRedOut) (X : FVec) : FVec :=
  GroupIsoSec.CohomAlg3.matVecR p (mdimL o) o.modE.dim o.toModel X

/-- Transport of the transporter condition along an explicit isomorphism of subquotients. -/
theorem isoVia_iff {D W W' : Type*} [Group D] [AddCommGroup W] [AddCommGroup W']
    {ρ : Representation ℤ D W} {N P : AddSubgroup W} {ρ' : Representation ℤ D W'}
    {N' P' : AddSubgroup W'} {f : W → W'} (hf : IsoVia ρ N P ρ' N' P' f) (hN : IsInv ρ N)
    (g : D) {X Y : W} (hX : X ∈ N) (hY : Y ∈ N) :
    ρ g X - Y ∈ P ↔ ρ' g (f X) - f Y ∈ P' := by
  obtain ⟨hadd, -, hPP, heq, hinj, -⟩ := hf
  have hsub : ∀ x y, f (x - y) = f x - f y := fun x y => by
    have := hadd (x - y) y
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  constructor
  · intro h
    have h1 := hPP _ h
    rw [hsub] at h1
    have h2 := heq g X hX
    have := P'.sub_mem h1 h2
    rwa [sub_sub_sub_cancel_left] at this
  · intro h
    refine hinj _ (N.sub_mem (hN g X hX) hY) ?_
    rw [hsub]
    have h2 := heq g X hX
    have := P'.add_mem h2 h
    rwa [sub_add_sub_cancel] at this

end GroupIso.W5Cl
