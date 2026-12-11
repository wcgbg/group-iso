import GroupIso.Deg2.W6R4.Lists
import GroupIso.Deg2.W6R4.Blocks
import GroupIso.Deg2.W4Bridge.NatSpec3

/-!
# Step L2: the natural modules of a classical core call

For a classical core call `φ` (`R4.CoreGrp`) and a representation `ρ` of the call, the natural
modules `X_k` computed by the recognition algorithm (the simple summands of the active factors,
`W4Bridge.natBlocks`) carry matrices `N_k(g)` of the group `H` of the call, with column matrices
`C_k` embedding them into the factor modules (`blk_reps`), and form a system of blocks for an
explicit central product of classical groups in the stable range (`blk_system`, from
`R4.CoreGrp` as in `W4Bridge.natClassical`). Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.W4Bridge
  Matrix

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt}

/-- The data of the call. -/
abbrev xOf (memb : PermGrp × List ℕ → Option SLP) (φ : CallSt) : NmIn := nmData memb (φ, φ.1.gens)

theorem le_H (φ : CallSt) : genGroup φ.1.m φ.1.gens ≤ φ.1.H := le_refl _

/-- A classical core call is a classical core for all of its generators. -/
theorem coreSub_gens (hcg : CoreGrp R φ) : CoreSub R φ φ.1.gens := by
  intro ρ hρ
  obtain ⟨haux, cp, π, hcp, hst, hrange, hnat⟩ := hcg ρ hρ
  refine ⟨fun h _ => haux h, cp, π, hcp, hst, ?_, hnat⟩
  rw [hrange]
  ext a
  simp only [MonoidHom.mem_range, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h, h.2, rfl⟩
  · rintro ⟨h, -, rfl⟩; exact ⟨h, rfl⟩

theorem dmod_eq (i : ℕ) : dmod (xOf memb φ) i = φ.1.d i := rfl

theorem ngen_eq : ngen (xOf memb φ) = φ.1.gens.length := by
  simp [ngen, xOf, nmData]

theorem blk_mem {k : ℕ} (hk : k < nbk (xOf memb φ)) : blk (xOf memb φ) k ∈ natBlocks (xOf memb φ) := by
  unfold blk; rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _

theorem gmk_getD (x : NmIn) (k : ℕ) {j : ℕ} (hj : j < x.2.2.2.2.length) :
    (gmk x k).getD j [] =
      matOn x.1 (dmod x (blk x k).1) (blk x k).2 ((x.2.2.2.2.getD j []).getD (blk x k).1 []) := by
  unfold gmk
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map,
    List.getD_eq_getElem _ _ hj]

theorem x1_eq (hf : Pre φ R) : (xOf memb φ).1 = R.p := field_p hf

/-- The generator `j` of `H`. -/
def genH (φ : CallSt) {j : ℕ} (hj : j < φ.1.gens.length) {σ : Equiv.Perm (Fin φ.1.m)}
    (hσ : PermRep φ.1.m φ.1.gens[j] σ) : φ.1.H :=
  ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩

/-- **The matrices of `H` on the natural modules.** -/
theorem blk_reps [Fact R.p.Prime] (hmemb : MembOK' memb) (hf : Pre φ R) (hcg : CoreGrp R φ)
    {ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)}
    (hρ : φ.1.RepOK (decFp R.p) ρ) :
    ∃ (N : (k : ℕ) → φ.1.H →* Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k))
        (ZMod R.p))
      (C : (k : ℕ) → Matrix (Fin (φ.1.d (blk (xOf memb φ) k).1)) (Fin (ndk (xOf memb φ) k))
        (ZMod R.p)),
      ∀ k < nbk (xOf memb φ),
        (blk (xOf memb φ) k).1 ∈ actIdx (xOf memb φ) ∧
        Function.Injective (Matrix.mulVecLin (C k)) ∧
        LinearMap.range (Matrix.mulVecLin (C k)) =
          spanVecs (decFp R.p) (φ.1.d (blk (xOf memb φ) k).1) (blk (xOf memb φ) k).2 ∧
        IsSimpleSub (θD (le_H φ) ρ (blk (xOf memb φ) k).1)
          (spanVecs (decFp R.p) (φ.1.d (blk (xOf memb φ) k).1) (blk (xOf memb φ) k).2) ∧
        (∀ g, C k * N k g = ρ (blk (xOf memb φ) k).1 g * C k) ∧
        ∀ (j : ℕ) (hj : j < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
          (hσ : PermRep φ.1.m φ.1.gens[j] σ),
          decMat (decFp R.p) (ndk (xOf memb φ) k) (ndk (xOf memb φ) k)
            ((gmk (xOf memb φ) k).getD j []) = N k (genH φ hj hσ) := by
  have hcore := coreSub_gens hcg
  have hgp : PermsOK φ.1.m φ.1.gens := hf.valid.perms
  have key : ∀ k, ∃ (N : φ.1.H →* Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k))
        (ZMod R.p))
      (C : Matrix (Fin (φ.1.d (blk (xOf memb φ) k).1)) (Fin (ndk (xOf memb φ) k)) (ZMod R.p)),
      k < nbk (xOf memb φ) →
        (blk (xOf memb φ) k).1 ∈ actIdx (xOf memb φ) ∧
        Function.Injective (Matrix.mulVecLin C) ∧
        LinearMap.range (Matrix.mulVecLin C) =
          spanVecs (decFp R.p) (φ.1.d (blk (xOf memb φ) k).1) (blk (xOf memb φ) k).2 ∧
        IsSimpleSub (θD (le_H φ) ρ (blk (xOf memb φ) k).1)
          (spanVecs (decFp R.p) (φ.1.d (blk (xOf memb φ) k).1) (blk (xOf memb φ) k).2) ∧
        (∀ g, C * N g = ρ (blk (xOf memb φ) k).1 g * C) ∧
        ∀ (j : ℕ) (hj : j < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
          (hσ : PermRep φ.1.m φ.1.gens[j] σ),
          decMat (decFp R.p) (ndk (xOf memb φ) k) (ndk (xOf memb φ) k)
            ((gmk (xOf memb φ) k).getD j []) = N (genH φ hj hσ) := by
    intro k
    by_cases hk : k < nbk (xOf memb φ)
    · obtain ⟨hia, hli, hX⟩ := natBlock_facts hmemb hf hgp (le_H φ) hcore hρ (blk_mem hk)
      obtain ⟨C, N, hCi, hCr, hCN, hdec⟩ := blockRep (θD (le_H φ) ρ (blk (xOf memb φ) k).1) hli
        (fun g v hv => hX.1 g v hv) (n := ndk (xOf memb φ) k) rfl
      refine ⟨N, C, fun _ => ⟨hia, hCi, hCr, hX, fun g => hCN g, fun j hj σ hσ => ?_⟩⟩
      have hj' : j < (xOf memb φ).2.2.2.2.length := by simp [xOf, nmData, hj]
      rw [gmk_getD _ _ hj', x1_eq hf]
      refine hdec _ _ ?_
      have := decMat_mats hmemb hf (le_H φ) hρ (blk (xOf memb φ) k).1 j hj σ hσ
      rw [List.getD_eq_getElem _ _ (by rw [length_mats]; exact hj), List.getElem_map] at this
      rw [List.getD_eq_getElem _ _ hj']
      exact this
    · exact ⟨1, 0, fun h => absurd h hk⟩
  choose N C hNC using key
  exact ⟨N, C, fun k hk => hNC k hk⟩

/-- **The natural modules form a system of blocks** for an explicit central product of classical
groups in the stable range (as in `W4Bridge.natClassical`). -/
theorem blk_system [Fact R.p.Prime] (hcg : CoreGrp R φ)
    {ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)}
    (hρ : φ.1.RepOK (decFp R.p) ρ)
    {N : (k : ℕ) → φ.1.H →* Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k))
        (ZMod R.p)}
    {C : (k : ℕ) → Matrix (Fin (φ.1.d (blk (xOf memb φ) k).1)) (Fin (ndk (xOf memb φ) k))
        (ZMod R.p)}
    (hNC : ∀ k < nbk (xOf memb φ),
        (blk (xOf memb φ) k).1 ∈ actIdx (xOf memb φ) ∧
        Function.Injective (Matrix.mulVecLin (C k)) ∧
        LinearMap.range (Matrix.mulVecLin (C k)) =
          spanVecs (decFp R.p) (φ.1.d (blk (xOf memb φ) k).1) (blk (xOf memb φ) k).2 ∧
        IsSimpleSub (θD (le_H φ) ρ (blk (xOf memb φ) k).1)
          (spanVecs (decFp R.p) (φ.1.d (blk (xOf memb φ) k).1) (blk (xOf memb φ) k).2) ∧
        (∀ g, C k * N k g = ρ (blk (xOf memb φ) k).1 g * C k))
    (hnb : 0 < nbk (xOf memb φ)) :
    ∃ cp : CentralProductPres, cp.Valid R.p ∧ (∀ F ∈ cp.factors, F.Stable) ∧
      ∃ S : BlkSys R.p φ.1.H cp (nbk (xOf memb φ)) (ndk (xOf memb φ)), S.N = N := by
  obtain ⟨-, cp, π, hcp, hst, hrange, hnat⟩ := coreSub_gens hcg ρ hρ
  refine ⟨cp, hcp, hst, ?_⟩
  have key : ∀ k < nbk (xOf memb φ), ∃ (j : cp.ι) (b : Bool)
      (E : (Fin (ndk (xOf memb φ) k) → ZMod R.p) ≃+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)),
      ∀ g x, π x = actImage φ R ρ (Subgroup.inclusion (le_H φ) g) →
        ∀ v, E (N k g *ᵥ v) = natActD cp j b x *ᵥ E v := by
    intro k hk
    obtain ⟨hia, hCi, hCr, hX, hCN⟩ := hNC k hk
    have hia' := hia
    rw [mem_actIdx] at hia'
    obtain ⟨hi, hk0⟩ := hia'
    obtain ⟨k', fac', dual', e', he'⟩ := hnat ⟨(blk (xOf memb φ) k).1, hi⟩ hk0
    have hc := coverRel_core (le_H φ) hrange (i := ⟨(blk (xOf memb φ) k).1, hi⟩) hk0 he'
    have hirr : IrredN (fun t x =>
        (Matrix.mulVecLin (natActD cp (fac' t) (dual' t) x)).toAddMonoidHom) :=
      fun t W hW => natActD_addIrreducible cp hcp hst (fac' t) (dual' t) W hW
    obtain ⟨t, E, hE⟩ := blockIso hc hirr hX hCi hCr (M := N k) fun g => hCN g
    exact ⟨fac' t, dual' t, E, fun g x hx v => hE g x hx v⟩
  obtain ⟨j0, -, -, -⟩ := key 0 hnb
  have key' : ∀ k, ∃ (j : cp.ι) (b : Bool)
      (E : (Fin (ndk (xOf memb φ) k) → ZMod R.p) →+ (Fin (cp.factors[j]).n → (cp.factors[j]).K)),
      k < nbk (xOf memb φ) → Function.Bijective E ∧
        ∀ g x, π x = actImage φ R ρ (Subgroup.inclusion (le_H φ) g) →
          ∀ v, E (N k g *ᵥ v) = natActD cp j b x *ᵥ E v := by
    intro k
    by_cases hk : k < nbk (xOf memb φ)
    · obtain ⟨j, b, E, hE⟩ := key k hk
      exact ⟨j, b, E.toAddMonoidHom, fun _ => ⟨E.bijective, hE⟩⟩
    · exact ⟨j0, false, 0, fun h => absurd h hk⟩
  choose fac dual e he using key'
  refine ⟨⟨N, fac, dual, e, fun k hk => (he k hk).1, fun x => ?_, fun g => ?_⟩, rfl⟩
  · have hm : π x ∈ π.range := ⟨x, rfl⟩
    rw [hrange] at hm
    obtain ⟨h, hh, hhx⟩ := hm
    exact ⟨⟨h.1, hh⟩, fun k hk v => (he k hk).2 ⟨h.1, hh⟩ x hhx.symm v⟩
  · have hm : actImage φ R ρ (Subgroup.inclusion (le_H φ) g) ∈ π.range := by
      rw [hrange]; exact ⟨Subgroup.inclusion (le_H φ) g, g.2, rfl⟩
    obtain ⟨x, hx⟩ := hm
    exact ⟨x, fun k hk v => (he k hk).2 g x hx v⟩

end GroupIso.W6R4
