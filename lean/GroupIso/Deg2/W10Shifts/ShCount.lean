import GroupIso.Deg2.W10Shifts.ShSearch
import GroupIso.Deg2.W10Shifts.ShBasic
import GroupIso.Deg2.W6Cl.ShiftCount
import GroupIso.Deg2.W6Cl.ShiftMain

/-!
# The scalar-shift tuples in characteristic two: the count

The count of `family:scalar-shifts` ("Every solution … belongs to one of at
most `n²` nonzero common scalar eigenspaces") for the factor search `factorSearch2`
(`CountOK2`). On a valid instance, the shift matrices `M_c` of the candidates of a job commute with
`D` on `V_i`, so through the classical witness `ψ_i : K_i^{n_i} ≅ V_i` they are scalars `κ(c)` of
`K_i` (`comm_scalar`, from `natural_scalar_span`); the `K_i`-linear part of the equation
`N U = (W + M_c) N` of a solution `N` in the double commutant is `Z A = (B + κ(c)) Z` for
`Z = ψ_i⁻¹ N ψ_i` (`kcoreK`), and distinct paths give distinct tuples of scalars, so
`eigen_card_le` bounds their number by `n_i² ≤ d_i²`.
-/

namespace GroupIso.W10Shifts

open Matrix GroupIso.Classical GroupIso.W5Cl GroupIso.W6Cl Deg2.Alg2.FpA

noncomputable section

/-! ### The `K`-linear part of an equation with a scalar shift -/

section Core

variable {K : Type} [Field K] [Fintype K] {n : ℕ}

/-- **The `K`-linear part of a scalar-shift equation**: for additive maps `X`, `Y` of `K^n` there
are matrices `A`, `B` such that every matrix `Z` with `Z X(v) = Y(Z v) + κ Z v` for all `v`
satisfies `Z A = (B + κ) Z`. -/
theorem kcoreK (p : ℕ) [Fact p.Prime] [CharP K p] (X Y : (Fin n → K) →+ (Fin n → K)) :
    ∃ A B : Matrix (Fin n) (Fin n) K, ∀ (Z : Matrix (Fin n) (Fin n) K) (κ : K),
      (∀ v, Z *ᵥ X v = Y (Z *ᵥ v) + κ • (Z *ᵥ v)) → Z * A = (B + κ • 1) * Z := by
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  set b := Module.finBasis (ZMod p) K
  have hlinX := klin_zmod (p := p) (K := K) X
  have hlinY := klin_zmod (p := p) (K := K) Y
  have hKX : ∀ (κ : K) v, semiHom b (RingHom.id K) X (κ • v) = κ • semiHom b (RingHom.id K) X v :=
    fun κ v => semiPart_smul b (σ := RingHom.id K) (fun _ => rfl) hlinX κ v
  have hKY : ∀ (κ : K) v, semiHom b (RingHom.id K) Y (κ • v) = κ • semiHom b (RingHom.id K) Y v :=
    fun κ v => semiPart_smul b (σ := RingHom.id K) (fun _ => rfl) hlinY κ v
  refine ⟨addMatK (semiHom b (RingHom.id K) X), addMatK (semiHom b (RingHom.id K) Y),
    fun Z κ H => ?_⟩
  set ZL : (Fin n → K) →+ (Fin n → K) := (Matrix.mulVecLin Z).toAddMonoidHom
  have hZL : ∀ (c : K) v, ZL (c • v) = c • ZL v := fun c v => mulVec_smul Z c v
  have hsc : ∀ v, semiPart b (RingHom.id K) (κ • ZL) v = κ • ZL v := fun v =>
    semiPart_id_of_linear b (fun c w => by
      simp only [AddMonoidHom.smul_apply]; rw [hZL, smul_comm]) v
  have h3 : ZL.comp X = Y.comp ZL + κ • ZL := AddMonoidHom.ext fun u => H u
  refine W5Cl.matrix_eq_of_mulVec fun u => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, addMatK_mulVec hKX, add_mulVec, addMatK_mulVec hKY,
    smul_mulVec, one_mulVec]
  have h4 := congrArg (fun F => semiPart b (RingHom.id K) F u) h3
  rw [semiPart_add_map, semiPart_comp_left b _ X (Y := ZL) hZL,
    semiPart_comp_right b _ Y (Y' := ZL) hZL, hsc] at h4
  exact h4

end Core

/-! ### The count -/

section Count

variable {J : QTMTInst} [hp : Fact J.field.p.Prime] {summ : List SumPres} {rel : List FVec}
  {x y : FVec}

local notation "MD[" i "|" A "]" => decMat (decFp J.field.p) (dN J.dims i) (dN J.dims i) A

/-- **The count of the scalar-shift tuples** (`family:scalar-shifts`), from the commutation of the
shift matrices with `D` and their injectivity: distinct paths through common jobs of a factor, each
with a nonzero solution in the double commutant, number at most `d_i²`. -/
theorem countOK2_of (hRV : (Deg2.Cl.toRR J).Valid) (i : ℕ)
    (hi : ∀ j, isJob2 J.field.p summ rel i j = true → i < (Deg2.Cl.toRR J).t)
    (hcomm : ∀ j, isJob2 J.field.p summ rel i j = true → ∀ co ∈ coL J summ rel j,
      ∀ g : (Deg2.Cl.toRR J).grp,
        gMat J i g * MD[i | (qJ J summ rel i j co).2] = MD[i | (qJ J summ rel i j co).2] * gMat J i g)
    (hinj : ∀ j, isJob2 J.field.p summ rel i j = true → ∀ co ∈ coL J summ rel j,
      ∀ co' ∈ coL J summ rel j, MD[i | (qJ J summ rel i j co).2] = MD[i | (qJ J summ rel i j co').2] →
        co = co') :
    CountOK2 J summ rel x y i := by
  intro paths jobs hnd hjobs hjob hcand hsol
  -- dimension zero
  by_cases hD : dN J.dims i = 0
  · rcases paths with _ | ⟨π, paths⟩
    · simp
    · obtain ⟨N, hN, -⟩ := hsol π List.mem_cons_self
      exact absurd (Matrix.ext fun a _ => absurd a.2 (by omega)) hN
  have hD1 : 1 ≤ dN J.dims i * dN J.dims i := Nat.one_le_iff_ne_zero.2 (by positivity)
  -- no job
  rcases jobs with _ | ⟨j₀, jobs'⟩
  · have hsub : paths ⊆ [[]] := fun π hπ => by
      have := hjobs π hπ
      simp only [List.map_eq_nil_iff] at this
      simp [this]
    exact ((List.subperm_of_subset hnd hsub).length_le.trans (by simp)).trans hD1
  set jobs := j₀ :: jobs' with hjobsdef
  set R := Deg2.Cl.toRR J
  have hi' : i < R.t := hi j₀ (hjob j₀ (by simp [hjobsdef]))
  obtain ⟨Fs, Φ, hW⟩ := hRV.classical
  obtain ⟨hstab, -, hsurj, ψ, hψ⟩ := hW
  set i₀ : Fin R.t := ⟨i, hi'⟩
  set jj : Fin jobs.length → ℕ := fun k => jobs.get k with hjj
  have hjm : ∀ k, jj k ∈ jobs := fun k => List.get_mem _ _
  -- the witness in the coordinates of the algorithm
  let ψ' : (Fin (Fs i₀).n → (Fs i₀).K) ≃+ (Fin (dN J.dims i) → ZMod J.field.p) := ψ i₀
  have hψ' : ∀ (g : ClProd Fs) v, gMat J i (Φ g) *ᵥ ψ' v =
      ψ' (((ClProd.nat Fs i₀ g : GL _ _) : Matrix _ _ (Fs i₀).K) *ᵥ v) :=
    fun g v => natGL_psi ψ hψ i₀ g v
  -- the transport of a matrix on `V_i` to `K_i^{n_i}`
  let tr : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p) →
      ((Fin (Fs i₀).n → (Fs i₀).K) →+ (Fin (Fs i₀).n → (Fs i₀).K)) := fun M =>
    { toFun := fun v => ψ'.symm (M *ᵥ ψ' v)
      map_zero' := by simp
      map_add' := fun v w => by simp [mulVec_add] }
  have e3 : ∀ M u, ψ' (tr M u) = M *ᵥ ψ' u := fun M u => AddEquiv.apply_symm_apply _ _
  -- the data of a job
  have hdata : ∀ k : Fin jobs.length, ∃ (A B : Matrix (Fin (Fs i₀).n) (Fin (Fs i₀).n) (Fs i₀).K)
      (κ : FVec → (Fs i₀).K),
      (∀ co ∈ coL J summ rel (jj k), ∀ co' ∈ coL J summ rel (jj k), κ co = κ co' → co = co') ∧
      ∀ (N : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p)) (co : FVec),
        co ∈ coL J summ rel (jj k) → DComm R i N → EqOK2 J summ rel x y i (jj k, co) N →
          zmat (ψ i₀) N * A = (B + κ co • 1) * zmat (ψ i₀) N := by
    intro k
    have hJk := hjob _ (hjm k)
    obtain ⟨A, B, hAB⟩ := kcoreK (K := (Fs i₀).K) J.field.p
      (tr (MD[i | eqM J.field.p (dN J.dims i) summ rel x (jj k)]))
      (tr (MD[i | eqM J.field.p (dN J.dims i) summ rel y (jj k)]))
    -- the scalars of the shift matrices
    have hsc : ∀ co, ∃ κ : (Fs i₀).K, co ∈ coL J summ rel (jj k) → ∀ v,
        tr (MD[i | (qJ J summ rel i (jj k) co).2]) v = κ • v := by
      intro co
      by_cases hco : co ∈ coL J summ rel (jj k)
      · obtain ⟨κ, hκ⟩ := comm_scalar (Fs i₀).form (hstab i₀).1 (hstab i₀).2
          (tr (MD[i | (qJ J summ rel i (jj k) co).2])) fun xg v => by
            set M := MD[i | (qJ J summ rel i (jj k) co).2]
            have e1 := hψ' (Pi.mulSingle i₀ xg) v
            rw [nat_mulSingle] at e1
            have e2 := hψ' (Pi.mulSingle i₀ xg) (tr M v)
            rw [nat_mulSingle] at e2
            have hc := hcomm _ hJk co hco (Φ (Pi.mulSingle i₀ xg))
            apply ψ'.injective
            rw [e3, ← e1, ← e2, e3, mulVec_mulVec, mulVec_mulVec, hc]
        exact ⟨κ, fun _ v => hκ v⟩
      · exact ⟨0, fun h => absurd h hco⟩
    choose κ hκ using hsc
    refine ⟨A, B, κ, fun co hco co' hco' he => ?_, fun N co hco hN hEq => ?_⟩
    · refine hinj _ hJk co hco co' hco' (W5Cl.matrix_eq_of_mulVec fun w => ?_)
      obtain ⟨v, rfl⟩ := ψ'.surjective w
      rw [← e3, ← e3, hκ co hco v, hκ co' hco' v, he]
    · have hKN := dcomm_klin hsurj ψ hψ i₀ hN
      have hz : ∀ u, zmat (ψ i₀) N *ᵥ u = ψ'.symm (N *ᵥ ψ' u) := zmat_mulVec (ψ i₀) hKN
      refine hAB _ _ fun v => ?_
      rw [hz, hz]
      apply ψ'.injective
      rw [map_add, AddEquiv.apply_symm_apply, e3, e3, AddEquiv.apply_symm_apply]
      have h2 := hκ co hco (ψ'.symm (N *ᵥ ψ' v))
      rw [← h2, e3, AddEquiv.apply_symm_apply]
      have hE := congrArg (· *ᵥ ψ' v) hEq
      simp only [← mulVec_mulVec, add_mulVec] at hE
      exact hE
  choose A B κ hκ H using hdata
  -- the solutions of the paths
  have hN : ∀ t : Fin paths.length, ∃ N : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i))
      (ZMod J.field.p), N ≠ 0 ∧ N ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧
        ∀ q ∈ paths.get t, EqOK2 J summ rel x y i q N := fun t => hsol _ (List.get_mem _ _)
  choose N hN0 hNi hNeq using hN
  have hlen : ∀ t : Fin paths.length, (paths.get t).length = jobs.length := fun t => by
    rw [← hjobs _ (List.get_mem _ _), List.length_map]
  set ℓ : Fin paths.length → Fin jobs.length → FVec := fun t k =>
    ((paths.get t).get ⟨k, (hlen t).symm ▸ k.2⟩).2 with hℓ
  have hfst : ∀ (t : Fin paths.length) (k : Fin jobs.length),
      ((paths.get t).get ⟨k, (hlen t).symm ▸ k.2⟩).1 = jj k := by
    intro t k
    have h := List.getElem_of_eq (hjobs _ (List.get_mem paths t))
      (show (k : ℕ) < ((paths.get t).map Prod.fst).length by rw [List.length_map, hlen t]; exact k.2)
    rw [List.getElem_map] at h
    simpa [jj] using h
  have hmemq : ∀ (t : Fin paths.length) (k : Fin jobs.length), (jj k, ℓ t k) ∈ paths.get t := by
    intro t k
    rw [← hfst t k]
    exact List.get_mem _ _
  have hcandq : ∀ (t : Fin paths.length) (k : Fin jobs.length), ℓ t k ∈ coL J summ rel (jj k) := by
    intro t k
    exact hcand (paths.get t) (List.get_mem _ _) (jj k, ℓ t k) (hmemq t k)
  have hD' : ∀ t, DComm R i (N t) := fun t => dcomm_of_initB hRV hi' (hNi t)
  have heq : ∀ (t : Fin paths.length) (k : Fin jobs.length), zmat (ψ i₀) (N t) * A k =
      (B k + κ k (ℓ t k) • 1) * zmat (ψ i₀) (N t) := fun t k =>
    H k (N t) _ (hcandq t k) (hD' t) (hNeq t _ (hmemq t k))
  -- the count
  set τ : Fin paths.length → Fin jobs.length → (Fs i₀).K := fun t k => κ k (ℓ t k) with hτ
  have hτinj : Function.Injective τ := by
    intro t t' htt
    have hℓeq : ∀ k, ℓ t k = ℓ t' k := fun k =>
      hκ k _ (hcandq t k) _ (hcandq t' k) (congrFun htt k)
    have hpe : paths.get t = paths.get t' := by
      refine List.ext_get (by rw [hlen, hlen]) fun k hk hk' => ?_
      have e1 := hfst t ⟨k, (hlen t) ▸ hk⟩
      have e2 := hfst t' ⟨k, (hlen t) ▸ hk⟩
      have e3 := hℓeq ⟨k, (hlen t) ▸ hk⟩
      simp only [hℓ] at e3
      exact Prod.ext (e1.trans e2.symm) e3
    exact (List.Nodup.get_inj_iff hnd).1 hpe
  have hv0 : ∀ t, zmat (ψ i₀) (N t) ≠ 0 := fun t h =>
    hN0 t (zmat_eq_zero (dcomm_klin hsurj ψ hψ i₀ (hD' t)) h)
  have hcard := eigen_card_le (K := (Fs i₀).K)
    (fun k => LinearMap.mulRight (Fs i₀).K (A k) - LinearMap.mulLeft (Fs i₀).K (B k)) τ hτinj
    (fun t => zmat (ψ i₀) (N t)) hv0 (fun t k => by
      simp only [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, hτ]
      rw [heq t k, add_mul, smul_mul_assoc, one_mul, add_sub_cancel_left])
  rw [Fintype.card_fin, Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at hcard
  have hnd' := n_le_d (ψ i₀)
  exact hcard.trans (Nat.mul_le_mul hnd' hnd')

end Count

end

end GroupIso.W10Shifts
