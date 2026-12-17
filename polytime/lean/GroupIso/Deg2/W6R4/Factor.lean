import GroupIso.Deg2.W6R4.Order
import GroupIso.Deg2.W6R4.NatCoords64
import GroupIso.Classical.Alg.Cogen.W4.FieldCoord
import GroupIso.Deg2.W6R4.NatMatWF
import GroupIso.Deg2.R4.StableClassical
import GroupIso.MatrixGroup.LC.LinkCoords
import GroupIso.MatrixGroup.W5MG.FormMain

/-!
# Step L2: the classical factors recognized

For a classical core call: the same-factor test groups the natural modules by the factors of the
block system (`same_iff_fac`); on a natural module of a factor, `W3Coords.natCoords` computes
natural coordinates in the stable range (`natCoords_block`, from `NatHyp64.natCoords_spec`, with
the dual case through `classical_dual`). Not a numbered environment; all proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.R4
  GroupIso.Deg2.R4b GroupIso.Deg2.R2bIndex GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup
  GroupIso.MatrixGroup.Alg GroupIso.MatrixGroup.W3Coords GroupIso.W4Bridge Matrix

/-! ### Sums -/

theorem two_le_sum (l : List ℕ) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) :
    l[i] + l[j] ≤ l.sum := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.sum_cons]
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.getElem_mem (l := l) (by simpa using hj))
      omega
    · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
      have := List.le_sum_of_mem (List.getElem_mem (l := l) (by simpa using hi))
      omega
    · simp only [List.getElem_cons_succ]
      have := ih (by simpa using hi) (by simpa using hj) (by omega)
      omega

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt}

theorem ndk_eq_getD (x : NmIn) (k : ℕ) (hk : k < nbk x) :
    ndk x k = ((natBlocks x).map fun ib => ib.2.length)[k]'(by simpa [nbk] using hk) := by
  unfold ndk blk
  rw [List.getD_eq_getElem _ _ hk, List.getElem_map]
  rfl

/-- Two distinct natural modules fit in the budget. -/
theorem pair_budget [Fact R.p.Prime] (hmemb : MembOK' memb) (hf : Pre φ R) (hcg : CoreGrp R φ)
    {k k' : ℕ} (hk : k < nbk (xOf memb φ)) (hk' : k' < nbk (xOf memb φ)) (hne : k ≠ k') :
    R.p ^ (ndk (xOf memb φ) k + ndk (xOf memb φ) k') ≤ φ.1.budget := by
  have hb := natBudget hmemb hf hf.valid.perms (le_H φ) (coreSub_gens hcg)
  rw [field_p hf] at hb
  refine le_trans (Nat.pow_le_pow_right (Fact.out : R.p.Prime).pos ?_) hb
  have e : (nmAlg memb (φ, φ.1.gens)).1 = (natBlocks (xOf memb φ)).map fun ib => ib.2.length := rfl
  rw [e, ndk_eq_getD _ _ hk, ndk_eq_getD _ _ hk']
  exact two_le_sum _ _ _ hne

/-- **The same-factor test groups the natural modules by their factors.** -/
theorem same_iff_fac [Fact R.p.Prime] {ordA : PermGrp → ℕ}
    (hord : ∀ I : PermGrp, I.Valid → ordA I = Nat.card I.G) (hmemb : MembOK' memb)
    (hf : Pre φ R) (hcg : CoreGrp R φ)
    {N : (k : ℕ) → φ.1.H →* Matrix (Fin (ndk (xOf memb φ) k)) (Fin (ndk (xOf memb φ) k))
        (ZMod R.p)}
    (hdec : ∀ k < nbk (xOf memb φ), ∀ (j : ℕ) (hj : j < φ.1.gens.length)
      (σ : Equiv.Perm (Fin φ.1.m)) (hσ : PermRep φ.1.m φ.1.gens[j] σ),
        decMat (decFp R.p) (ndk (xOf memb φ) k) (ndk (xOf memb φ) k)
          ((gmk (xOf memb φ) k).getD j []) = N k (genH φ hj hσ))
    {cp : CentralProductPres} (hcp : cp.Valid R.p) (hst : ∀ F ∈ cp.factors, F.Stable)
    (S : BlkSys R.p φ.1.H cp (nbk (xOf memb φ)) (ndk (xOf memb φ))) (hSN : S.N = N) :
    ∀ k < nbk (xOf memb φ), ∀ k' < k,
      same ordA (xOf memb φ) k' k = true ↔ (S.fac k').val = (S.fac k).val := by
  intro k hk k' hk'
  have hk'' : k' < nbk (xOf memb φ) := by omega
  rw [same_iff_ker hord hf hdec hk'' hk (pair_budget hmemb hf hcg hk'' hk (by omega)), ← hSN,
    S.ker_iff hcp hst hk'' hk, Fin.val_eq_val]

/-! ### Natural coordinates of a block -/

theorem natActD_eq_natRep (cp : CentralProductPres) (j : cp.ι) (d : Bool) (x : cp.Cover) :
    natActD cp j d x = natRep d (x j).1 := by
  cases d <;> rfl

/-- **Natural coordinates of a natural module** of a stable classical factor `F` (natural action
for `δ = false`, dual for `δ = true`): the output of `W3Coords.natCoords` meets the conclusion of
`NatHyp64.natCoords_spec`. -/
theorem natCoords_block {P : ℕ} [Fact P.Prime] {m n budget : ℕ} {gens : List (List ℕ)}
    (F : ClassicalFactor) (hFv : F.Valid) (hFs : F.Stable) (hFp : F.field.p = P) (δ : Bool)
    (Nr : genGroup m gens →* Matrix (Fin n) (Fin n) (ZMod P)) {xs : List FMat}
    (hlen : xs.length = gens.length)
    (hdec : ∀ (j : ℕ) (hj : j < gens.length) (σ : Equiv.Perm (Fin m)) (hσ : PermRep m gens[j] σ),
      decMat (decFp P) n n (xs.getD j []) = Nr ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩)
    (hgens : ∀ l ∈ gens, ∃ σ, PermRep m l σ)
    (hwf : ∀ X ∈ xs, ∀ i j, ((X.getD i []).getD j []).length ≤ 1)
    (E : (Fin n → ZMod P) →+ (Fin F.n → F.K)) (hE : Function.Bijective E)
    (hrel1 : ∀ y : ↥F.group, ∃ h, ∀ v, E (Nr h *ᵥ v) = natRep δ y.1 *ᵥ E v)
    (hrel2 : ∀ h, ∃ y : ↥F.group, ∀ v, E (Nr h *ᵥ v) = natRep δ y.1 *ᵥ E v)
    (hbud : P ^ n ≤ budget) :
    let nc := natCoords P n budget xs
    (coordField P nc.1).Valid ∧ Function.Bijective (coordMap (p := P) nc.1 nc.2.1 n nc.2.2.1) ∧
    (∃ T : Subgroup (GL (Fin nc.2.1) (coordField P nc.1).K), IsClassicalMatrixGroup 64 32 T ∧
      (∀ g ∈ Set.range Nr, ∃ t ∈ T, ∀ y, coordMap (p := P) nc.1 nc.2.1 n nc.2.2.1 (g *ᵥ y) =
        (t : Matrix _ _ _) *ᵥ coordMap (p := P) nc.1 nc.2.1 n nc.2.2.1 y) ∧
      (∀ t ∈ T, ∃ g ∈ Set.range Nr, ∀ y, coordMap (p := P) nc.1 nc.2.1 n nc.2.2.1 (g *ᵥ y) =
        (t : Matrix _ _ _) *ᵥ coordMap (p := P) nc.1 nc.2.1 n nc.2.2.1 y)) ∧
    nc.2.2.2.length = xs.length ∧ n = nc.2.1 * (coordField P nc.1).deg ∧
    ∀ j (hj : j < xs.length), (decMat (decFp P) n n xs[j]) ∈ Set.range Nr → ∀ y,
      coordMap (p := P) nc.1 nc.2.1 n nc.2.2.1 ((decMat (decFp P) n n xs[j]) *ᵥ y) =
        decMat (coordField P nc.1).dec nc.2.1 nc.2.1 (nc.2.2.2.getD j []) *ᵥ
          coordMap (p := P) nc.1 nc.2.1 n nc.2.2.1 y := by
  intro nc
  obtain ⟨⟨p0, poly⟩, nF, ty, form, gs⟩ := F
  simp only at hFp
  subst hFp
  have : Fact (Irreducible (FieldPres.toPoly ⟨p0, poly⟩)) := ⟨hFv.field.irreducible⟩
  have : Module.Finite (ZMod p0) (FieldPres.K ⟨p0, poly⟩) :=
    Module.Finite.of_basis (FqLA.powBasis hFv.field)
  have : Finite (FieldPres.K ⟨p0, poly⟩) := Module.finite_of_finite (ZMod p0)
  let _ : Fintype (FieldPres.K ⟨p0, poly⟩) := Fintype.ofFinite _
  let F : ClassicalFactor := ⟨⟨p0, poly⟩, nF, ty, form, gs⟩
  have hT0 : IsClassicalMatrixGroup 64 32 F.group := W3R4.isClassical_stable F hFv hFs
  -- the image of the group on the natural module
  let T' : Subgroup (GL (Fin nF) F.K) := if δ then F.group.map invT else F.group
  have hT' : IsClassicalMatrixGroup 64 32 T' := by
    by_cases hδ : δ
    · simp only [T', hδ, ite_true]; exact classical_dual hT0
    · simp only [T', hδ]; exact hT0
  have hmemT' : ∀ y : ↥F.group, (if δ then invT y.1 else y.1) ∈ T' := by
    intro y
    by_cases hδ : δ
    · simp only [T', hδ, ite_true]; exact ⟨y.1, y.2, rfl⟩
    · simp only [T', hδ]; exact y.2
  have hnatR : ∀ y : GL (Fin nF) F.K, natRep δ y = ((if δ then invT y else y : GL (Fin nF) F.K) :
      Matrix (Fin nF) (Fin nF) F.K) := by
    intro y; cases δ <;> rfl
  have hofT' : ∀ t ∈ T', ∃ y : ↥F.group, t = if δ then invT y.1 else y.1 := by
    intro t ht
    by_cases hδ : δ
    · simp only [T', hδ, ite_true] at ht ⊢
      obtain ⟨y, hy, rfl⟩ := ht
      exact ⟨⟨y, hy⟩, rfl⟩
    · simp only [T', hδ] at ht ⊢
      exact ⟨⟨t, ht⟩, rfl⟩
  -- the linear coordinates
  let e : (Fin n → ZMod p0) ≃ₗ[ZMod p0] (Fin nF → F.K) :=
    LinearEquiv.ofBijective (E.toZModLinearMap p0) (by exact hE)
  have he : ∀ v, e v = E v := fun v => rfl
  have hNat : NatHyp64 xs e T' (Set.range Nr) := by
    refine ⟨fun M => ?_, hT', ?_, ?_⟩
    · constructor
      · intro hM g hg
        obtain ⟨h, rfl⟩ := hg
        -- the commutant of the generators is the commutant of the group
        let C : Subgroup (genGroup m gens) :=
          { carrier := {h | Nr h * M = M * Nr h}
            one_mem' := by simp
            mul_mem' := fun {a b} ha hb => by
              simp only [Set.mem_ofPred_eq, map_mul] at ha hb ⊢
              rw [Matrix.mul_assoc, hb, ← Matrix.mul_assoc, ha, Matrix.mul_assoc]
            inv_mem' := fun {a} ha => by
              simp only [Set.mem_ofPred_eq] at ha ⊢
              have h1 : Nr a⁻¹ * Nr a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
              have h2 : Nr a * Nr a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
              calc Nr a⁻¹ * M = Nr a⁻¹ * M * (Nr a * Nr a⁻¹) := by rw [h2, Matrix.mul_one]
                _ = Nr a⁻¹ * (Nr a * M) * Nr a⁻¹ := by
                    rw [ha]; simp only [Matrix.mul_assoc]
                _ = M * Nr a⁻¹ := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul] }
        have htop : C = ⊤ := by
          rw [eq_top_iff, show (⊤ : Subgroup (genGroup m gens)) = Subgroup.closure
            (((↑) : genGroup m gens → Equiv.Perm (Fin m)) ⁻¹' {σ | ∃ l ∈ gens, PermRep m l σ})
            from Subgroup.closure_closure_coe_preimage.symm, Subgroup.closure_le]
          rintro ⟨σ, hσmem⟩ ⟨l, hl, hσ⟩
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
          show Nr _ * M = M * Nr _
          have hX := hM xs[j] (List.getElem_mem (hlen ▸ hj))
          rw [← List.getD_eq_getElem _ [] (hlen ▸ hj), hdec j hj σ hσ] at hX
          exact hX
        have : h ∈ C := htop ▸ Subgroup.mem_top h
        exact this
      · intro hM X hX
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hX
        have hj' : j < gens.length := hlen ▸ hj
        obtain ⟨σ, hσ⟩ := hgens _ (List.getElem_mem hj')
        rw [← List.getD_eq_getElem _ [] hj, hdec j hj' σ hσ]
        exact hM _ ⟨_, rfl⟩
    · rintro _ ⟨h, rfl⟩
      obtain ⟨y, hy⟩ := hrel2 h
      exact ⟨_, hmemT' y, fun v => by rw [he, he, hy v, hnatR]⟩
    · intro t ht
      obtain ⟨y, rfl⟩ := hofT' t ht
      obtain ⟨h, hh⟩ := hrel1 y
      exact ⟨Nr h, ⟨h, rfl⟩, fun v => by rw [he, he, hh v, hnatR]⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hNat.natCoords_spec hbud hwf
  exact ⟨h1, h2, h3, h4, (hNat.chyp.key hbud).2.2.1, h5⟩

end GroupIso.W6R4
