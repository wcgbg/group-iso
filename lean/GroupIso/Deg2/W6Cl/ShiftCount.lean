import GroupIso.Deg2.W6Cl.ShiftSearch
import GroupIso.Deg2.W5Cl.FixedSpec

/-!
# The scalar-shift tuples in odd characteristic: the count

The count of `family:scalar-shifts` ("Every solution … belongs to one of at
most `n²` nonzero common scalar eigenspaces"), for the factor search of `W6Cl/ShiftAlg.lean`: on a
valid instance, distinct paths through common summands of a factor `i`, each with a nonzero solution
in the double commutant of `D` on `V_i`, number at most `n_i² ≤ d_i²` (`countOK`). Each summand
equation becomes an equation `Z A_j = (B_j + κ_j(l)) Z` over the defining field `K_i`
(`bridge_summand`, through `semEq_iff`), with `Z = ψ_i⁻¹ N ψ_i` independent of the summand, and the
tuples `(κ_j(l_j))_j` are distinct, so `eigen_card_le` bounds their number by `dim_{K_i} M_{n_i}(K_i)`.
-/

namespace GroupIso.W6Cl

open Matrix GroupIso.Classical GroupIso.W5Cl Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg

noncomputable section

/-! ### Elementary facts -/

theorem isJob_spec {p : ℕ} {rel : List FVec} {summ : List SumPres} {i j : ℕ}
    (h : isJob p rel summ i j = true) :
    j < summ.length ∧ activeS p rel summ j = true ∧
      (summ.getD j defS).src₁ = some (i, dlt summ j) := by
  simp only [isJob, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hact, hsome⟩, hi⟩ := h
  refine ⟨?_, hact, ?_⟩
  · by_contra hj
    push Not at hj
    have : summ.getD j defS = defS := List.getD_eq_default _ _ hj
    unfold activeS relHit at hact
    rw [this] at hact
    simp [defS, degL] at hact
  · obtain ⟨⟨i', δ⟩, hs⟩ := Option.isSome_iff_exists.1 hsome
    rw [hs] at hi ⊢
    simp only [Option.getD_some] at hi
    subst hi
    unfold dlt
    rw [hs]
    rfl

theorem decMat_scalMat (F : FieldPres) (a : ℕ) (l : FElt) :
    decMat F.dec a a (scalMat a l) = F.dec l • 1 := by
  ext r c
  simp only [decMat, scalMat, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ c.2]
  by_cases h : r = c
  · subst h; simp
  · rw [ite_eq_right (fun h' => h (Fin.ext h')), ite_eq_right h, mul_zero]
    unfold FieldPres.dec
    simp

theorem dec_injective_coef {F : FieldPres} (hF : F.Valid) {l l' : FElt} (hl : l.length = F.deg)
    (hl' : l'.length = F.deg) (hlt : ∀ c ∈ l, c < F.p) (hlt' : ∀ c ∈ l', c < F.p)
    (h : F.dec l = F.dec l') : l = l' := by
  have h1 := congrArg (FqLA.coord hF) h
  rw [FqLA.coord_dec_of_length_le hF hl.le, FqLA.coord_dec_of_length_le hF hl'.le] at h1
  refine List.ext_getElem (by rw [hl, hl']) fun k hk hk' => ?_
  have h2 := congrFun h1 ⟨k, hl ▸ hk⟩
  simp only at h2
  rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk'] at h2
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2
  rwa [Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hk)), Nat.mod_eq_of_lt (hlt' _ (List.getElem_mem hk'))]
    at this

/-! ### The double commutant and the defining field -/

section Witness

variable {J : QTMTInst} [hp : Fact J.field.p.Prime]

/-- An element of the initial span is in the double commutant of `D` on `V_i`. -/
theorem dcomm_of_initB (hRV : (Deg2.Cl.toRR J).Valid) {i : ℕ} (hi : i < (Deg2.Cl.toRR J).t)
    {N : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p)}
    (hN : N ∈ spanM J.field.p (dN J.dims i) (initB J i)) : DComm (Deg2.Cl.toRR J) i N := by
  intro C hC
  refine (dcomm_span _ _ N).1 hN C fun G hG => ?_
  obtain ⟨gk, hgk, rfl⟩ := List.mem_map.1 hG
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hgk
  have hmem := genElt_mem (Deg2.Cl.toRR J) hRV hk
  have h := hC ⟨_, hmem⟩
  rw [natGL_of_lt hi] at h
  have he := genElt_apply (Deg2.Cl.toRR J) hRV hk ⟨i, hi⟩
  simp only at h he
  rw [he, List.getD_eq_getElem _ _ hk] at h
  exact h

end Witness

theorem zmat_eq_zero {K : Type} [Field K] {p n d : ℕ} {ψ : (Fin n → K) ≃+ (Fin d → ZMod p)}
    {N : Matrix (Fin d) (Fin d) (ZMod p)}
    (hN : ∀ (κ : K) v, ψ.symm (N *ᵥ ψ (κ • v)) = κ • ψ.symm (N *ᵥ ψ v))
    (h : addMatK (ψ.symm.toAddMonoidHom.comp ((Matrix.mulVecLin N).toAddMonoidHom.comp
      ψ.toAddMonoidHom)) = 0) : N = 0 := by
  have h1 : ∀ v, N *ᵥ ψ v = 0 := by
    intro v
    have := congrArg (· *ᵥ v) h
    simp only [zero_mulVec] at this
    rw [addMatK_mulVec (X := ψ.symm.toAddMonoidHom.comp ((Matrix.mulVecLin N).toAddMonoidHom.comp
      ψ.toAddMonoidHom)) (fun κ w => hN κ w)] at this
    simpa using this
  refine GroupIso.W5Cl.matrix_eq_of_mulVec fun w => ?_
  obtain ⟨v, rfl⟩ := ψ.surjective w
  rw [h1, zero_mulVec]

theorem n_le_d {K : Type} [Field K] [Fintype K] {p n d : ℕ} [Fact p.Prime] [CharP K p]
    (ψ : (Fin n → K) ≃+ (Fin d → ZMod p)) : n ≤ d := by
  obtain ⟨f, hf⟩ := FiniteField.card K p
  have h := Fintype.card_congr ψ.toEquiv
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card, hf.2,
    ← pow_mul] at h
  have := Nat.pow_right_injective (Fact.out : p.Prime).two_le h
  have hf1 : 1 ≤ (f : ℕ) := f.2
  nlinarith

/-- The equation `EqOK` of a step of a path is the prime-field scalar-shift equation `SemEq` of the
summand (`semEq_iff`). -/
theorem semEq_of_eqOK {J : QTMTInst} [Fact J.field.p.Prime] {summ : List SumPres} {x y : FVec}
    {i j : ℕ} (hj : j < summ.length) (hV : summ[j].field.Valid)
    (hpS : summ[j].field.p = (Deg2.Cl.toRR J).p)
    {ρ : (Deg2.Cl.toRR J).grp →* GL (Fin summ[j].a) summ[j].L}
    (hB : (Deg2.Cl.toRR J).BasicOK summ[j].field summ[j].a (some (i, dlt summ j)) summ[j].coord₁ ρ)
    {l : FElt} {N : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i)) (ZMod J.field.p)}
    (h : EqOK J summ x y i (j, l) N) :
    SemEq (Deg2.Cl.toRR J) summ[j].field summ[j].a summ[j].coord₁ i (dlt summ j)
      (decMat summ[j].field.dec summ[j].a summ[j].a
        (xMat x (offM summ j) summ[j].a summ[j].b (degL summ[j])))
      (decMat summ[j].field.dec summ[j].a summ[j].a
        (xMat y (offM summ j) summ[j].a summ[j].b (degL summ[j])))
      N (summ[j].field.dec l) := by
  have hgd : summ.getD j defS = summ[j] := List.getD_eq_getElem _ _ hj
  unfold EqOK Umat Mmat at h
  rw [hgd] at h
  exact (semEq_iff hV hpS hB _ _ _ (decMat_scalMat _ _ _) N).2 h

/-- **The count of the scalar-shift tuples** (`family:scalar-shifts`; the count in the docstring of
`W5Cl.odd_shifts`): on a valid instance with a correct target model, distinct paths through common
summands of a factor, each with a nonzero solution, number at most `d_i²`. -/
theorem countOK {J : QTMTInst} [hp : Fact J.field.p.Prime] (hRV : (Deg2.Cl.toRR J).Valid)
    {o : ReprRedOut}
    {ρE : (Deg2.Cl.toRR J).grp →* GL (Fin o.modE.dim) (ZMod (Deg2.Cl.toRR J).p)}
    (hMod : (Deg2.Cl.toRR J).ModelOK o ρE) (x y : FVec) (i : ℕ) :
    CountOK J o.model.summands o.model.rel x y i := by
  intro paths jobs hnd hjobs hjob hcand hsol
  -- dimension zero
  by_cases hD : dN J.dims i = 0
  · rcases paths with _ | ⟨π, paths⟩
    · simp
    · obtain ⟨N, hN, -⟩ := hsol π List.mem_cons_self
      exact absurd (Matrix.ext fun a _ => absurd a.2 (by omega)) hN
  have hD1 : 1 ≤ dN J.dims i * dN J.dims i := Nat.one_le_iff_ne_zero.2 (by positivity)
  -- no summand
  rcases jobs with _ | ⟨j₀, jobs'⟩
  · have hsub : paths ⊆ [[]] := fun π hπ => by
      have := hjobs π hπ
      simp only [List.map_eq_nil_iff] at this
      simp [this]
    exact ((List.subperm_of_subset hnd hsub).length_le.trans (by simp)).trans hD1
  set jobs := j₀ :: jobs' with hjobsdef
  set summ := o.model.summands
  set R := Deg2.Cl.toRR J
  -- the target model
  obtain ⟨hfield, hM⟩ := hMod
  have inst1 : ∀ j : Fin o.model.s, Fact (o.model.S j).field.p.Prime :=
    fun j => ⟨(hfield _ (List.getElem_mem _)).1.prime⟩
  have inst2 : ∀ j : Fin o.model.s, Fact (Irreducible (o.model.S j).field.toPoly) :=
    fun j => ⟨(hfield _ (List.getElem_mem _)).1.irreducible⟩
  obtain ⟨ρ₁, ρ₂, hB₁, hB₂, hK, hodd, hev, hiso, hbasic⟩ := @hM inst1 inst2
  obtain ⟨Fs, Φ, hW⟩ := hRV.classical
  have hbr := hbasic Fs Φ hW
  obtain ⟨hstab, -, hsurj, ψ, hψ⟩ := hW
  -- the jobs
  set jj : Fin jobs.length → ℕ := fun k => jobs.get k with hjj
  have hjm : ∀ k, jj k ∈ jobs := fun k => List.get_mem _ _
  have hjs : ∀ k : Fin jobs.length, jj k < o.model.s := fun k => (isJob_spec (hjob _ (hjm k))).1
  set SS : Fin jobs.length → SumPres := fun k => o.model.S ⟨jj k, hjs k⟩ with hSS
  have hgd : ∀ k : Fin jobs.length, summ.getD (jj k) defS = SS k := fun k =>
    List.getD_eq_getElem _ _ (hjs k)
  have hsrc : ∀ k : Fin jobs.length, (SS k).src₁ = some (i, dlt summ (jj k)) := fun k => by
    have := (isJob_spec (hjob _ (hjm k))).2.2
    rwa [hgd k] at this
  have hBk : ∀ k : Fin jobs.length, R.BasicOK (SS k).field (SS k).a
      (some (i, dlt summ (jj k))) (SS k).coord₁ (ρ₁ ⟨jj k, hjs k⟩) := fun k =>
    (hsrc k) ▸ hB₁ ⟨jj k, hjs k⟩
  have hi : i < R.t := (hBk ⟨0, by simp [hjobsdef]⟩).1
  set i₀ : Fin R.t := ⟨i, hi⟩
  -- the equations over the defining field, one for each summand
  have hdata : ∀ k : Fin jobs.length, ∃ (A B : Matrix (Fin (Fs i₀).n) (Fin (Fs i₀).n) (Fs i₀).K)
      (κ : (SS k).L → (Fs i₀).K), Function.Injective κ ∧
      ∀ (N : Matrix (Fin (R.d i)) (Fin (R.d i)) (ZMod R.p)) (l : (SS k).L),
        DComm R i N → SemEq R (SS k).field (SS k).a (SS k).coord₁ i (dlt summ (jj k))
          (decMat (SS k).field.dec (SS k).a (SS k).a
            (xMat x (offM summ (jj k)) (SS k).a (SS k).b (degL (SS k))))
          (decMat (SS k).field.dec (SS k).a (SS k).a
            (xMat y (offM summ (jj k)) (SS k).a (SS k).b (degL (SS k))))
          N l →
          zmat (ψ i₀) N * A = (B + κ l • 1) * zmat (ψ i₀) N := fun k =>
    bridge_summand hstab hsurj ψ hψ i₀ (hfield _ (List.getElem_mem _)).2 (hBk k)
      ((hbr ⟨jj k, hjs k⟩).1) _ _
  choose A B κ hκ H using hdata
  -- the solutions of the paths
  have hN : ∀ t : Fin paths.length, ∃ N : Matrix (Fin (dN J.dims i)) (Fin (dN J.dims i))
      (ZMod J.field.p), N ≠ 0 ∧ N ∈ spanM J.field.p (dN J.dims i) (initB J i) ∧
        ∀ q ∈ paths.get t, EqOK J summ x y i q N := fun t => hsol _ (List.get_mem _ _)
  choose N hN0 hNi hNeq using hN
  have hlen : ∀ t : Fin paths.length, (paths.get t).length = jobs.length := fun t => by
    rw [← hjobs _ (List.get_mem _ _), List.length_map]
  set ℓ : Fin paths.length → Fin jobs.length → FElt := fun t k =>
    ((paths.get t).get ⟨k, (hlen t).symm ▸ k.2⟩).2 with hℓ
  have hfst : ∀ (t : Fin paths.length) (k : Fin jobs.length), ((paths.get t).get ⟨k, (hlen t).symm ▸ k.2⟩).1 = jj k := by
    intro t k
    have h := List.getElem_of_eq (hjobs _ (List.get_mem paths t))
      (show (k : ℕ) < ((paths.get t).map Prod.fst).length by rw [List.length_map, hlen t]; exact k.2)
    rw [List.getElem_map] at h
    simpa [jj] using h
  have hmemq : ∀ (t : Fin paths.length) (k : Fin jobs.length), (jj k, ℓ t k) ∈ paths.get t := by
    intro t k
    rw [← hfst t k]
    exact List.get_mem _ _
  have hcandq : ∀ (t : Fin paths.length) (k : Fin jobs.length), ℓ t k ∈ candL J.field.p (degL (SS k)) J.budget := by
    intro t k
    have := hcand _ (List.get_mem _ _) _ (hmemq t k)
    rwa [hgd k] at this
  have hD' : ∀ t, DComm R i (N t) := fun t => dcomm_of_initB hRV hi (hNi t)
  have heq : ∀ (t : Fin paths.length) (k : Fin jobs.length), zmat (ψ i₀) (N t) * A k =
      (B k + κ k ((SS k).field.dec (ℓ t k)) • 1) * zmat (ψ i₀) (N t) := by
    intro t k
    have hV := (hfield _ (List.getElem_mem (hjs k))).1
    have hpS := (hfield _ (List.getElem_mem (hjs k))).2
    exact H k (N t) _ (hD' t) (semEq_of_eqOK (hjs k) hV hpS (hBk k) (hNeq t _ (hmemq t k)))
  -- the count
  set τ : Fin paths.length → Fin jobs.length → (Fs i₀).K := fun t k =>
    κ k ((SS k).field.dec (ℓ t k)) with hτ
  have hτinj : Function.Injective τ := by
    intro t t' htt
    have hℓeq : ∀ k, ℓ t k = ℓ t' k := by
      intro k
      have h1 := hκ k (congrFun htt k)
      have hV := (hfield _ (List.getElem_mem (hjs k))).1
      have hpS := (hfield _ (List.getElem_mem (hjs k))).2
      obtain ⟨hl1, hl2⟩ := mem_candL (hcandq t k)
      obtain ⟨hl1', hl2'⟩ := mem_candL (hcandq t' k)
      exact dec_injective_coef hV hl1 hl1' (fun c hc => hpS ▸ hl2 c hc)
        (fun c hc => hpS ▸ hl2' c hc) h1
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

end

end GroupIso.W6Cl
