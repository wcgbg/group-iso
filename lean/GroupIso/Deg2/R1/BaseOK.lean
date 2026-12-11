import GroupIso.Deg2.R1.Base

/-!
# The call in adapted coordinates: invariants and parameters

`transport:the-induced-flag`, `rewrite:step-flag`. The call `bcCall f ad` in the adapted bases of `AdOK`
satisfies the invariants, has the same group, transporter and parameters (`bcCall_ok'`), its
representations are adapted (`bc_adapted`), and invariant intermediate subspaces map back by `T`
(`bcCall_mid'`).
-/

namespace GroupIso.Deg2.R1

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg3 GroupIso.GroupIsoSec.CohomAlg

theorem finrank_map_inj {K M N : Type*} [Ring K] [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] {F : M →ₗ[K] N} (hF : Function.Injective F) (S : Submodule K M) :
    Module.finrank K (S.map F) = Module.finrank K S :=
  (Submodule.equivMapOfInjective F hF S).finrank_eq.symm

variable {R : RootPar} {f : CallSt} {ad : List (FMat × FMat × List ℕ)}

theorem bc_aux (hf : Pre f R) (had : AdOK R f ad) : AuxOK (bcCall f ad) R := by
  intro i hi hk
  obtain ⟨h1, h2, h3⟩ := hf.aux i hi hk
  refine ⟨h1, h2, fun ρ' hρ' => ?_⟩
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  have hk' : kindOf f i = 1 := hk
  rw [rep_unique hρ' (bc_rep hf had hρ), conjRep_aux had ρ (hi : i < f.1.dims.length) (by omega)]
  exact h3 ρ hρ

theorem bc_hered (hf : Pre f R) (had : AdOK R f ad) :
    ∀ ρ', (bcCall f ad).1.RepOK (decFp R.p) ρ' →
      GroupIso.Deg2.SecGood (GroupIso.Deg2.HeredGood R.weak R.p (R.p ^ (R.Cstar * R.d)))
        (auxImage (bcCall f ad) R ρ').range := by
  intro ρ' hρ'
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  rw [rep_unique hρ' (bc_rep hf had hρ)]
  have e : auxImage (bcCall f ad) R (conjRep (f := f) had ρ) = auxImage f R ρ := by
    refine MonoidHom.ext fun h => funext fun j => ?_
    show (if kindOf f j = 1 then (conjRep (f := f) had ρ j).toHomUnits else 1) h =
      (if kindOf f j = 1 then (ρ j).toHomUnits else 1) h
    split_ifs with hk
    · rw [conjRep_aux had ρ (j.2 : (j : ℕ) < f.1.dims.length) (by omega)]
    · rfl
  rw [e]
  exact hf.hered ρ hρ

theorem bc_pre (hf : Pre f R) (had : AdOK R f ad) : Pre (bcCall f ad) R := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hf.size
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hf.book
  refine ⟨hf.prime, hf.field, hf.m_eq, hf.budget, bc_valid hf had,
    ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, bc_aux hf had,
    hf.dimBudget, bc_hered hf had, ⟨s1, ?_, s3, s4, s5, ?_, ?_, s8⟩, hf.bnum_eq, hf.d_eq⟩
  · show (f.1.c.map _).length ≤ _
    rw [List.length_map]; exact s2
  · show (f.1.N.map _).length ≤ _
    rw [List.length_map]; exact s6
  · show (f.1.P.map _).length ≤ _
    rw [List.length_map]; exact s7

theorem bc_tr (hf : Pre f R) (had : AdOK R f ad) : tr (bcCall f ad) R.m = tr f R.m := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hpre := bc_pre hf had
  obtain ⟨⟨⟨p0, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  obtain ⟨ρ, ch, hρ, hch⟩ := exists_pair hf
  rw [tr_eq_trans hf hρ hch, tr_eq_trans hpre (bc_rep hf had hρ) (bc_cocycle hf had hch)]
  exact bc_trans hf had

theorem bc_finrank_N (hf : Pre f R) (had : AdOK R f ad) :
    Module.finrank (ZMod R.p) ↥((bcCall f ad).1.Nsp (decFp R.p)) =
      Module.finrank (ZMod R.p) ↥(f.1.Nsp (decFp R.p)) :=
  have : Fact R.p.Prime := ⟨hf.prime⟩
  (congrArg (fun S : Submodule (ZMod R.p) (Fin f.1.D → ZMod R.p) => Module.finrank (ZMod R.p) ↥S)
    (bc_N hf had)).trans (finrank_map_inj (tInvM_injective had) _)

theorem bc_finrank_P (hf : Pre f R) (had : AdOK R f ad) :
    Module.finrank (ZMod R.p) ↥((bcCall f ad).1.Psp (decFp R.p)) =
      Module.finrank (ZMod R.p) ↥(f.1.Psp (decFp R.p)) :=
  have : Fact R.p.Prime := ⟨hf.prime⟩
  (congrArg (fun S : Submodule (ZMod R.p) (Fin f.1.D → ZMod R.p) => Module.finrank (ZMod R.p) ↥S)
    (bc_P hf had)).trans (finrank_map_inj (tInvM_injective had) _)

theorem bc_mOf (hf : Pre f R) (had : AdOK R f ad) : mOf (bcCall f ad) = mOf f := by
  rw [mOf_eq (bc_pre hf had), mOf_eq hf, bc_finrank_N hf had, bc_finrank_P hf had]

/-- **The representations of the call in adapted coordinates are adapted.** -/
theorem bc_adapted (hf : Pre f R) (had : AdOK R f ad) : Adapted R (bcCall f ad) (levsOf ad) := by
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  have hrep : ∀ ρ', (bcCall f ad).1.RepOK (decFp R.p) ρ' → ρ' = conjRep had ρ :=
    fun ρ' hρ' => rep_unique hρ' (bc_rep hf had hρ)
  refine ⟨had.lt, fun i hi hk => (had.aux i hi hk).2, fun ρ' hρ' i h a b hab => ?_,
    fun ρ' hρ' i hk ℓ => ?_⟩
  · rw [hrep ρ' hρ']
    exact had.tri ρ hρ i h a b hab
  · rw [hrep ρ' hρ']
    exact had.irr ρ hρ i hk ℓ

theorem bcCall_ok' (hf : Pre f R) (had : AdOK R f ad) :
    BcOK R f (bcCall f ad) ∧ Adapted R (bcCall f ad) (levsOf ad) :=
  ⟨⟨bc_pre hf had, rfl, bc_tr hf had, bc_mOf hf had, rfl, rfl⟩, bc_adapted hf had⟩

/-! ### Mapping back -/

theorem back_span (hf : Pre f R) (had : AdOK R f ad) (vs : List FVec) :
    spanVecs (decFp R.p) f.1.D (backVecs f ad vs) =
      (spanVecs (decFp R.p) f.1.D vs).map (Matrix.toLin' (tM R f ad)) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  have hv : ∀ v, decVec (decFp R.p) f.1.D (FpA.matVecP f.1.field.p f.1.x.length (tOf f ad) v) =
      (tM R f ad).mulVec (decVec (decFp R.p) f.1.D v) := fun v => by
    rw [hp, x_length hf, FpA.decVec_matVecP, dec_tOf hf had]
  unfold backVecs spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv', rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv', rfl⟩, by rw [Matrix.toLin'_apply, hv]⟩
  · rintro ⟨_, ⟨v, hv', rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv', rfl⟩, by rw [Matrix.toLin'_apply, hv]⟩

theorem map_tM_tInvM [Fact R.p.Prime] (had : AdOK R f ad)
    (S : Submodule (ZMod R.p) (Fin f.1.D → ZMod R.p)) :
    (S.map (Matrix.toLin' (tInvM R f ad))).map (Matrix.toLin' (tM R f ad)) = S := by
  rw [← Submodule.map_comp, ← Matrix.toLin'_mul, tM_mul_tInvM had, Matrix.toLin'_one,
    Submodule.map_id]

/-- **Invariant intermediate subspaces map back** to the original coordinates. -/
theorem bcCall_mid' (hf : Pre f R) (had : AdOK R f ad) {F : List FVec}
    (hF : MidOK R (bcCall f ad) F) : MidOK R f (backVecs f ad F) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hp : f.1.field.p = R.p := by rw [hf.field]; rfl
  have hspan := back_span hf had F
  set S : Submodule (ZMod R.p) (Fin f.1.D → ZMod R.p) := spanVecs (decFp R.p) f.1.D F with hS
  have hPS : (f.1.Psp (decFp R.p)).map (Matrix.toLin' (tInvM R f ad)) ≤ S := by
    have := hF.P_le
    rw [bc_P hf had] at this
    exact this
  have hSN : S ≤ (f.1.Nsp (decFp R.p)).map (Matrix.toLin' (tInvM R f ad)) := by
    have := hF.le_N
    rw [bc_N hf had] at this
    exact this
  have hTinj := tM_injective had
  refine ⟨⟨fun v hv => ?_, ?_, ?_, ?_, fun ρ hρ h => ?_⟩, ?_, ?_⟩
  · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv
    rw [hp]
    exact x_length hf ▸ wellFormed_matVecP _ _ _
  · show (F.map _).length ≤ _
    rw [List.length_map]
    exact hF.len
  · show _ ≤ spanVecs _ _ _
    rw [hspan]
    have := Submodule.map_mono (f := Matrix.toLin' (tM R f ad)) hPS
    rwa [map_tM_tInvM had] at this
  · show spanVecs _ _ _ ≤ _
    rw [hspan]
    have := Submodule.map_mono (f := Matrix.toLin' (tM R f ad)) hSN
    rwa [map_tM_tInvM had] at this
  · show (spanVecs _ _ _).map _ ≤ spanVecs _ _ _
    rw [hspan]
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hinv := hF.inv (conjRep (f := f) had ρ) (bc_rep hf had hρ) h ⟨w, hw, rfl⟩
    refine ⟨_, hinv, ?_⟩
    have key : (tM R f ad).mulVec ((tInvM R f ad * f.1.L ρ h * tM R f ad).mulVec w) =
        (f.1.L ρ h).mulVec ((tM R f ad).mulVec w) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, tM_mul_tInvM had,
        Matrix.one_mul, Matrix.mulVec_mulVec]
    have e := bc_L hf had ρ h
    rw [e]
    exact key
  · have hf1 : Module.finrank (ZMod R.p) ↥(spanZ R f (backVecs f ad F)) =
        Module.finrank (ZMod R.p) ↥S := by
      rw [show spanZ R f (backVecs f ad F) = S.map (Matrix.toLin' (tM R f ad)) from hspan,
        finrank_map_inj hTinj]
    rw [hf1]
    have h1 := hF.lt_P
    have hSJ : Module.finrank (ZMod R.p) ↥(spanZ R (bcCall f ad) F) =
        Module.finrank (ZMod R.p) ↥S := rfl
    rw [bc_finrank_P hf had, hSJ] at h1
    exact h1
  · have hf1 : Module.finrank (ZMod R.p) ↥(spanZ R f (backVecs f ad F)) =
        Module.finrank (ZMod R.p) ↥S := by
      rw [show spanZ R f (backVecs f ad F) = S.map (Matrix.toLin' (tM R f ad)) from hspan,
        finrank_map_inj hTinj]
    rw [hf1]
    have h1 := hF.lt_N
    have hSJ : Module.finrank (ZMod R.p) ↥(spanZ R (bcCall f ad) F) =
        Module.finrank (ZMod R.p) ↥S := rfl
    rw [bc_finrank_N hf had, hSJ] at h1
    exact h1

end GroupIso.Deg2.R1
