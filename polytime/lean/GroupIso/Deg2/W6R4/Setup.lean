import GroupIso.Deg2.W6R4.Factor2
import GroupIso.Deg2.W6R4.Semilinear

/-!
# Step L2: the setting of the correctness proof of the recognition algorithm

For a classical core call `φ` and a representation `ρ` of the call: the matrices `N_k` of `H` on
the natural modules `X_k`, with the column matrices of the listed bases of the `X_k` as
intertwiners into the factor modules (`blk_reps_colM`), and the system of blocks of `blk_system`
(when there are natural modules). `Setup` bundles these data; `exists_setup` provides them.
Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.W4Bridge
  Matrix

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt}

/-- **The action on an invariant span with independent columns**, with the column matrix of the
basis as intertwiner. -/
theorem blockRep_colM {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {a : ℕ}
    (θ : G →* Matrix (Fin a) (Fin a) (ZMod p)) {b : List FVec}
    (hb : LinearIndependent (ZMod p) fun t : Fin b.length => decVec (decFp p) a b[t])
    (hinv : ∀ g, ∀ x ∈ spanVecs (decFp p) a b, θ g *ᵥ x ∈ spanVecs (decFp p) a b) :
    ∃ N : G →* Matrix (Fin b.length) (Fin b.length) (ZMod p),
      (∀ g, colM p a b * N g = θ g * colM p a b) ∧
      ∀ g s, decMat (decFp p) a a s = θ g → decMat (decFp p) b.length b.length (matOn p a b s) = N g := by
  obtain ⟨L, hL⟩ := exists_leftInv hb
  have hi : ∀ g, ∃ N, θ g * colM p a b = colM p a b * N := fun g => exists_intertwine (hinv g)
  exact ⟨restrictHom θ _ L hL hi, colM_mul_restrictHom θ _ L hL hi,
    fun g s hs => matOn_eq_restrictHom hs (hinv g)⟩

/-- The column matrix of the listed basis of the natural module `k`. -/
noncomputable abbrev colK (memb : PermGrp × List ℕ → Option SLP) (R : RootPar) (φ : CallSt) (k : ℕ) :
    Matrix (Fin (φ.1.d (blk (xOf memb φ) k).1)) (Fin (ndk (xOf memb φ) k)) (ZMod R.p) :=
  colM R.p (φ.1.d (blk (xOf memb φ) k).1) (blk (xOf memb φ) k).2

/-- The facts on the natural module `k` (`blk_reps`, with the column matrix of its basis). -/
def BlkFacts (memb : PermGrp × List ℕ → Option SLP) (R : RootPar) (φ : CallSt)
    (ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p))
    (k : ℕ) (Nk : φ.1.H →* Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k))
        (ZMod R.p)) : Prop :=
  (blk (xOf memb φ) k).1 ∈ actIdx (xOf memb φ) ∧
  LinearIndependent (ZMod R.p) (fun t : Fin (blk (xOf memb φ) k).2.length =>
    decVec (decFp R.p) (φ.1.d (blk (xOf memb φ) k).1) (blk (xOf memb φ) k).2[t]) ∧
  IsSimpleSub (θD (le_H φ) ρ (blk (xOf memb φ) k).1)
    (spanVecs (decFp R.p) (φ.1.d (blk (xOf memb φ) k).1) (blk (xOf memb φ) k).2) ∧
  (∀ g, colK memb R φ k * Nk g = ρ (blk (xOf memb φ) k).1 g * colK memb R φ k) ∧
  ∀ (j : ℕ) (hj : j < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
    (hσ : PermRep φ.1.m φ.1.gens[j] σ),
    decMat (decFp R.p) (ndk (xOf memb φ) k) (ndk (xOf memb φ) k)
      ((gmk (xOf memb φ) k).getD j []) = Nk (genH φ hj hσ)

/-- **The matrices of `H` on the natural modules**, with the column matrices of the bases. -/
theorem blk_reps_colM [Fact R.p.Prime] (hmemb : MembOK' memb) (hf : Pre φ R) (hcg : CoreGrp R φ)
    {ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)}
    (hρ : φ.1.RepOK (decFp R.p) ρ) :
    ∃ N : (k : ℕ) → φ.1.H →* Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k))
        (ZMod R.p), ∀ k < nbk (xOf memb φ), BlkFacts memb R φ ρ k (N k) := by
  have hcore := coreSub_gens hcg
  have hgp : PermsOK φ.1.m φ.1.gens := hf.valid.perms
  have key : ∀ k, ∃ N : φ.1.H →* Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k))
      (ZMod R.p), k < nbk (xOf memb φ) → BlkFacts memb R φ ρ k N := by
    intro k
    by_cases hk : k < nbk (xOf memb φ)
    · obtain ⟨hia, hli, hX⟩ := natBlock_facts hmemb hf hgp (le_H φ) hcore hρ (blk_mem hk)
      obtain ⟨N, hCN, hdec⟩ := blockRep_colM (θD (le_H φ) ρ (blk (xOf memb φ) k).1) hli
        (fun g v hv => hX.1 g v hv)
      refine ⟨N, fun _ => ⟨hia, hli, hX, fun g => hCN g, fun j hj σ hσ => ?_⟩⟩
      have hj' : j < (xOf memb φ).2.2.2.2.length := by simp [xOf, nmData, hj]
      rw [gmk_getD _ _ hj', x1_eq hf]
      refine hdec _ _ ?_
      have := decMat_mats hmemb hf (le_H φ) hρ (blk (xOf memb φ) k).1 j hj σ hσ
      rw [List.getD_eq_getElem _ _ (by rw [length_mats]; exact hj), List.getElem_map] at this
      rw [List.getD_eq_getElem _ _ hj']
      exact this
    · exact ⟨1, fun h => absurd h hk⟩
  choose N hN using key
  exact ⟨N, fun k hk => hN k hk⟩

/-- The system of blocks, when there are natural modules. -/
structure BlkData (memb : PermGrp × List ℕ → Option SLP) (R : RootPar) (φ : CallSt)
    (N : (k : ℕ) → φ.1.H →* Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k))
        (ZMod R.p)) where
  cp : CentralProductPres
  hcp : cp.Valid R.p
  hst : ∀ F ∈ cp.factors, F.Stable
  S : BlkSys R.p φ.1.H cp (nbk (xOf memb φ)) (ndk (xOf memb φ))
  hSN : S.N = N

/-- **The setting of the correctness proof** for a classical core call and a representation
`ρ`. -/
structure Setup (memb : PermGrp × List ℕ → Option SLP) (ordA : PermGrp → ℕ) (R : RootPar)
    (φ : CallSt) where
  prime : Fact R.p.Prime
  hmemb : MembOK' memb
  hord : ∀ I : PermGrp, I.Valid → ordA I = Nat.card I.G
  hf : Pre φ R
  hcg : CoreGrp R φ
  ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)
  hρ : φ.1.RepOK (decFp R.p) ρ
  N : (k : ℕ) → φ.1.H →* Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k)) (ZMod R.p)
  hN : ∀ k < nbk (xOf memb φ), BlkFacts memb R φ ρ k (N k)
  bd : 0 < nbk (xOf memb φ) → BlkData memb R φ N

/-- **The setting exists** for every representation of the call. -/
theorem exists_setup {ordA : PermGrp → ℕ} (hmemb : MembOK' memb)
    (hord : ∀ I : PermGrp, I.Valid → ordA I = Nat.card I.G) (hf : Pre φ R) (hcg : CoreGrp R φ)
    (ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p))
    (hρ : φ.1.RepOK (decFp R.p) ρ) : ∃ s : Setup memb ordA R φ, s.ρ = ρ := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  obtain ⟨N, hN⟩ := blk_reps_colM hmemb hf hcg hρ
  have hbd : ∀ _ : 0 < nbk (xOf memb φ), Nonempty (BlkData memb R φ N) := by
    intro hnb
    obtain ⟨cp, hcp, hst, S, hSN⟩ := blk_system (memb := memb) hcg hρ (C := fun k =>
      colM R.p (φ.1.d (blk (xOf memb φ) k).1) (blk (xOf memb φ) k).2)
      (N := N) (fun k hk => by
        obtain ⟨hia, hli, hX, hCN, -⟩ := hN k hk
        exact ⟨hia, colM_injective hli, range_colM _ _, hX, hCN⟩) hnb
    exact ⟨⟨cp, hcp, hst, S, hSN⟩⟩
  exact ⟨⟨this, hmemb, hord, hf, hcg, ρ, hρ, N, hN, fun h => (hbd h).some⟩, rfl⟩

/-- **`factor_spec` at the prime `R.p`.** -/
theorem factor_spec_at {P : ℕ} [Fact P.Prime] {ordA : PermGrp → ℕ} (hx : (xOf memb φ).1 = P)
    {N : (k : ℕ) → φ.1.H →* Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k))
        (ZMod P)}
    (hdec : ∀ k < nbk (xOf memb φ), ∀ (j : ℕ) (hj : j < φ.1.gens.length)
      (σ : Equiv.Perm (Fin φ.1.m)) (hσ : PermRep φ.1.m φ.1.gens[j] σ),
        decMat (decFp P) (ndk (xOf memb φ) k) (ndk (xOf memb φ) k)
          ((gmk (xOf memb φ) k).getD j []) = N k (genH φ hj hσ))
    (hgens : ∀ l ∈ φ.1.gens, ∃ σ, PermRep φ.1.m l σ)
    (hwf : ∀ k < nbk (xOf memb φ), ∀ X ∈ gmk (xOf memb φ) k, ∀ i j,
      ((X.getD i []).getD j []).length ≤ 1)
    (hbud : ∀ k < nbk (xOf memb φ), P ^ ndk (xOf memb φ) k ≤ (xOf memb φ).2.2.1)
    {cp : CentralProductPres} (hcp : cp.Valid P) (hst : ∀ F ∈ cp.factors, F.Stable)
    (S : BlkSys P φ.1.H cp (nbk (xOf memb φ)) (ndk (xOf memb φ))) (hSN : S.N = N)
    {j : ℕ} (hj : j < nfac ordA (xOf memb φ)) :
    let x := xOf memb φ
    let r := repJ ordA x j
    let F := facOf ordA x j
    F.Valid ∧ F.Stable ∧ F.field.p = P ∧ F.gens.length = φ.1.gens.length ∧
    Function.Bijective (F.coordMap (natE x r) : (Fin (ndk x r) → ZMod P) → Fin F.n → F.K) ∧
    ∃ ψ : φ.1.H →* GL (Fin F.n) F.K,
      (∀ h, ψ h ∈ F.group) ∧ (∀ g ∈ F.group, ∃ h, ψ h = g) ∧
      (∀ h v, F.coordMap (natE x r) (N r h *ᵥ v) = (ψ h : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ
        F.coordMap (natE x r) v) ∧
      ∀ (k : ℕ) (hk : k < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
        (hσ : PermRep φ.1.m φ.1.gens[k] σ),
        decMat F.field.dec F.n F.n (F.gens.getD k []) = (ψ (genH φ hk hσ) : Matrix _ _ _) := by
  subst hx
  exact factor_spec hdec hgens hwf hbud hcp hst S hSN hj

namespace Setup

variable {ordA : PermGrp → ℕ} (s : Setup memb ordA R φ)

/-- The data of the call. -/
abbrev x (_s : Setup memb ordA R φ) : NmIn := xOf memb φ

include s

theorem x1 : s.x.1 = R.p := x1_eq s.hf

theorem gens_rep : ∀ l ∈ φ.1.gens, ∃ σ, PermRep φ.1.m l σ := s.hf.valid.perms

theorem gmk_wf {k : ℕ} (_hk : k < nbk s.x) : ∀ X ∈ gmk s.x k,
    WellFormedMat R.p 1 (ndk s.x k) (ndk s.x k) X := by
  have := s.prime
  intro X hX
  simp only [gmk, List.mem_map] at hX
  obtain ⟨r, -, rfl⟩ := hX
  rw [s.x1]
  exact wf_matOn (Fact.out : R.p.Prime).pos _ _ _

theorem gmk_entry {k : ℕ} (hk : k < nbk s.x) : ∀ X ∈ gmk s.x k, ∀ i j,
    ((X.getD i []).getD j []).length ≤ 1 := by
  intro X hX i j
  obtain ⟨hl, hr⟩ := s.gmk_wf hk X hX
  by_cases hi : i < X.length
  · rw [List.getD_eq_getElem _ _ hi]
    obtain ⟨hl2, he⟩ := hr _ (List.getElem_mem hi)
    by_cases hj : j < (X[i]).length
    · rw [List.getD_eq_getElem _ _ hj]
      exact (he _ (List.getElem_mem hj)).1.le
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; simp
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; simp

theorem ndk_budget {k : ℕ} (hk : k < nbk s.x) : R.p ^ ndk s.x k ≤ s.x.2.2.1 := by
  have := s.prime
  have hb := natBudget s.hmemb s.hf s.hf.valid.perms (le_H φ) (coreSub_gens s.hcg)
  rw [field_p s.hf] at hb
  refine le_trans (Nat.pow_le_pow_right (Fact.out : R.p.Prime).pos ?_) hb
  have e : (nmAlg memb (φ, φ.1.gens)).1 = (natBlocks (xOf memb φ)).map fun ib => ib.2.length := rfl
  rw [e, ndk_eq_getD _ _ hk]
  exact List.le_sum_of_mem (List.getElem_mem _)

/-- The decoded matrices of the generators. -/
theorem hdec : ∀ k < nbk s.x, ∀ (j : ℕ) (hj : j < φ.1.gens.length)
    (σ : Equiv.Perm (Fin φ.1.m)) (hσ : PermRep φ.1.m φ.1.gens[j] σ),
    decMat (decFp R.p) (ndk s.x k) (ndk s.x k) ((gmk s.x k).getD j []) = s.N k (genH φ hj hσ) :=
  fun k hk => (s.hN k hk).2.2.2.2

/-- The same-factor test groups the natural modules by the factors of the block system. -/
theorem hS (B : BlkData memb R φ s.N) :
    ∀ k < nbk s.x, ∀ k' < k, same ordA s.x k' k = true ↔ (B.S.fac k').val = (B.S.fac k).val := by
  have := s.prime
  exact same_iff_fac s.hord s.hmemb s.hf s.hcg (N := s.N) s.hdec B.hcp B.hst B.S B.hSN

/-- **The classical factor `j`** (`factor_spec` in the setting). -/
theorem fac [Fact R.p.Prime] (B : BlkData memb R φ s.N) {j : ℕ} (hj : j < nfac ordA (xOf memb φ)) :
    let x := xOf memb φ
    let r := repJ ordA x j
    let F := facOf ordA x j
    F.Valid ∧ F.Stable ∧ F.field.p = R.p ∧ F.gens.length = φ.1.gens.length ∧
    Function.Bijective (F.coordMap (natE x r) : (Fin (ndk x r) → ZMod R.p) → Fin F.n → F.K) ∧
    ∃ ψ : φ.1.H →* GL (Fin F.n) F.K,
      (∀ h, ψ h ∈ F.group) ∧ (∀ g ∈ F.group, ∃ h, ψ h = g) ∧
      (∀ h v, F.coordMap (natE x r) (s.N r h *ᵥ v) = (ψ h : Matrix (Fin F.n) (Fin F.n) F.K) *ᵥ
        F.coordMap (natE x r) v) ∧
      ∀ (k : ℕ) (hk : k < φ.1.gens.length) (σ : Equiv.Perm (Fin φ.1.m))
        (hσ : PermRep φ.1.m φ.1.gens[k] σ),
        decMat F.field.dec F.n F.n (F.gens.getD k []) = (ψ (genH φ hk hσ) : Matrix _ _ _) :=
  factor_spec_at (memb := memb) (ordA := ordA) s.x1 s.hdec s.gens_rep (fun _ hk => s.gmk_entry hk)
    (fun _ hk => s.ndk_budget hk) B.hcp B.hst B.S B.hSN hj

end Setup

end GroupIso.W6R4
