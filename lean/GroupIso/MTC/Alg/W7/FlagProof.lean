import GroupIso.MTC.Alg.W7.FlagMath
import GroupIso.MTC.Alg.W7.FlagKer
import GroupIso.MTC.Alg.W7.FlagEps
import GroupIso.MTC.Alg.W7.FlagChain

/-!
# The radical powers and the obstruction flag of one layer: correctness

`flagAlg_spec`: for a correct quotient algorithm `qA` (`struct:algebra`), `flagAlg qA` meets the
specification `FlagSpec` of `layer_flag` on valid instances and layers `i ≥ 1` (`thm:matrix-tuple-now`, `lem:obstruction-space-structure`). The spans `P_k` of the lists `preL k` start at `ImS`, grow by the span of
`v_k` and the `b v_k b^*` (`b` in the listed basis of `F`), stay stable under `z ↦ a z a^*`
(`inv_span_sup_Im`), grow by at most `2n` dimensions (`finrank_sup_span_le`, since the
candidates `v_k = ε_j w ε_j^*` come from lifts `ε_j` of matrix units, which are primitive modulo
`J`, `prim_of_pi`), and end at `KerS` (`ker_le_of_cover`, with the cover of `1` by the matrix
units, `cover_of_pi`). The kept members form the flag (`flagU_of_steps`).
-/

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix

variable {x : NormInst}

/-- The decoded listed basis of `F`. -/
def BS (x : NormInst) : Set (E x.n x.field.K) := {w | ∃ b ∈ x.basis, decPair x.field.dec x.n b = w}

theorem decPair_conjP (hF : x.field.Valid) (a z : FPair) :
    decPair x.field.dec x.n (conjP x.field x.n a z) =
      decPair x.field.dec x.n a * decPair x.field.dec x.n z *
        estar x.n x.field.K (decPair x.field.dec x.n a) := by
  rw [conjP, decPair_mulP hF, decPair_mulP hF, decPair_starPairL]

theorem spanP_tL (hF : x.field.Valid) (v : FPair) :
    spanP x (tL x.field x.n x.basis v) = Submodule.span x.field.K
      (insert (decPair x.field.dec x.n v) ((fun b => b * decPair x.field.dec x.n v *
        estar x.n x.field.K b) '' BS x)) := by
  rw [spanP_eq, tL]
  congr 1
  ext z
  simp only [List.mem_cons, List.mem_map, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image,
    BS]
  constructor
  · rintro ⟨_, rfl | ⟨b, hb, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨_, ⟨b, hb, rfl⟩, (decPair_conjP hF b v).symm⟩
  · rintro (rfl | ⟨_, ⟨b, hb, rfl⟩, rfl⟩)
    · exact ⟨v, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inr ⟨b, hb, rfl⟩, decPair_conjP hF b v⟩

theorem spanP_preL_zero (bs U0 cands : List FPair) :
    spanP x (preL x.field x.n bs U0 cands 0) = spanP x U0 := by
  simp [preL]

theorem spanP_preL_succ (bs U0 cands : List FPair) {k : ℕ} (hk : k < cands.length) :
    spanP x (preL x.field x.n bs U0 cands (k + 1)) =
      spanP x (preL x.field x.n bs U0 cands k) ⊔ spanP x (tL x.field x.n bs (cands.getD k ([], []))) := by
  rw [preL, preL, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, spanP_append,
    List.getD_eq_getElem _ _ hk]

end GroupIso.W7MTC

namespace GroupIso.W7MTC

open GroupIso.MTC GroupIso.MTC.Alg GroupIso.MTC.Leaves GroupIso.W6MTC GroupIso.W5MTC GroupIso.FqLA
  Matrix

variable {x : NormInst}

theorem memSpan_iff_mem (hF : x.field.Valid) (L : List FPair) (v : FPair) :
    memSpan x.field (NN x.n) (L.map (pairToVec x.n)) (pairToVec x.n v) = true ↔
      decPair x.field.dec x.n v ∈ spanP x L := by
  rw [memSpan_iff hF, spanVecs_map_pairToVec, decVec_pairToVec, ← ιE_apply]
  constructor
  · rintro ⟨z, hz, hze⟩
    rw [LinearEquiv.coe_coe] at hze
    rwa [(ιE x).injective hze] at hz
  · intro h
    exact ⟨_, h, rfl⟩

/-- **Correctness of `flagAlg`**, for a correct quotient algorithm `qA`. -/
theorem flagAlg_spec {qA : AlgInst → AlgInst.QuotOut}
    (hqA : ∀ I : AlgInst, I.Valid → I.QuotSpec (qA I)) (x : NormInst) (i : ℕ) (hx : x.Valid)
    (hi : 1 ≤ i) : FlagSpec x i (flagAlg qA (x, i)) := by
  classical
  have hF := hx.1
  have hv := hx.2.2.1
  have := Fact.mk hF.prime
  have := Fact.mk hF.irreducible
  have := charP_two_of hx
  have : Module.Finite (ZMod x.field.p) x.field.K := Module.Finite.of_basis (powBasis hF)
  have : Finite x.field.K := Module.finite_of_finite (ZMod x.field.p)
  let _ : Fintype x.field.K := Fintype.ofFinite _
  set Q := qA (toAlgInst x.toSSQ) with hQdef
  have hQ : QuotOK x.toSSQ Q := quotOK_of_quotSpec hF hv (hqA _ (toAlgInst_valid hF hv))
  set Jg := radL x.field x.n x.basis Q with hJgdef
  have hJg : spanP x Jg = x.JJ := spanP_radL hx hQ
  set Ji := powL x.field x.n Jg i with hJidef
  set Ji1 := powL x.field x.n Jg (i + 1) with hJi1def
  have hJi : spanP x Ji = x.JJ ^ i := spanP_powL hF hJg i
  have hJi1 : spanP x Ji1 = x.JJ ^ (i + 1) := spanP_powL hF hJg (i + 1)
  set U0 := imSL x.field x.n Ji Ji1 with hU0def
  have hU0 : spanP x U0 = ImS x i := spanP_imSL hF hJi hJi1
  set kerG := kerSL x.field x.n Ji Ji1 with hkerGdef
  have hkerG : spanP x kerG = KerS x i := spanP_kerSL hx hJi hJi1
  set eps := epsL x.field x.n x.basis Q with hepsdef
  set cands := candL x.field x.n eps kerG with hcandsdef
  set pre := preL x.field x.n x.basis U0 cands with hpredef
  set N := cands.length with hNdef
  set Λ := lay hx i hi with hΛdef
  set s : ℕ → Bool := fun k => !memSpan x.field (NN x.n) ((pre k).map (pairToVec x.n))
    (pairToVec x.n (cands.getD k ([], []))) with hsdef
  have hout : flagAlg qA (x, i) =
      (Ji, Ji1, U0, ((List.range N).filter s).map fun k => pre (k + 1)) := rfl
  rw [hout]
  -- the quotient map
  obtain ⟨-, hQa, hQfield, hQlen, -, π, himg, hπ1, hπmul, hπsurj, hπker⟩ := hQ
  let _ : ∀ j : Fin Q.t, Field (Q.field x.toSSQ.field.p j).K := fun j => by
    haveI := Fact.mk (hQfield j).prime
    haveI := Fact.mk (hQfield j).irreducible
    exact inferInstance
  have heps := fun j => epsL_spec (x := x.toSSQ) hF hv hQlen himg hπsurj hQa hQfield j
  let ε : Fin Q.t → E x.n x.field.K := fun j => decPair x.field.dec x.n (eps.getD j ([], []))
  have hεF : ∀ j, ε j ∈ x.FF := fun j => (heps j).1
  have hπε : ∀ j, π (ε j) = e11P (K := fun j => (Q.field x.toSSQ.field.p j).K) hQa j :=
    fun j => (heps j).2
  have hker' : ∀ y ∈ x.FF.toSubring, π y = 0 ↔ y ∈ (x.JJ : Set (E x.n x.field.K)) :=
    fun y hy => hπker y hy
  have hmul' : ∀ y ∈ x.FF.toSubring, ∀ z ∈ x.FF.toSubring, π (y * z) = π y * π z :=
    fun y hy z hz => hπmul y hy z hz
  have hsurj' : ∀ w, ∃ y ∈ x.FF.toSubring, π y = w := hπsurj
  have hprim : ∀ j, ∀ y ∈ x.FF, y * ε j ∉ radF (BB x) →
      ∃ z ∈ x.FF, z * y * ε j - ε j ∈ radF (BB x) := fun j =>
    prim_of_pi hQa x.FF.toSubring _ π hmul' hsurj' hker' (hεF j) (hπε j)
  -- the candidates
  have hgetD : ∀ {l : List FPair} {k : ℕ}, k < l.length → l.getD k ([], []) ∈ l := by
    intro l k h
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  have hepsj : ∀ j : Fin Q.t, eps.getD j ([], []) ∈ eps := fun j =>
    hgetD (by rw [show eps = epsL x.field x.n x.basis Q from rfl, epsL, List.length_map,
      List.length_range]; exact j.2)
  have hcand : ∀ c ∈ cands, ∃ j : Fin Q.t, ∃ w ∈ kerG,
      c = conjP x.field x.n (eps.getD j ([], [])) w := by
    intro c hc
    obtain ⟨e, he, hce⟩ := List.mem_flatMap.1 hc
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hce
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 he
    refine ⟨⟨j, List.mem_range.1 hj⟩, w, hw, ?_⟩
    rw [show eps = epsL x.field x.n x.basis Q from rfl, epsL,
      getD_range_map _ _ _ (List.mem_range.1 hj)]
  have hcandK : ∀ c ∈ cands, ∃ j : Fin Q.t, ∃ w ∈ KerS x i,
      decPair x.field.dec x.n c = ε j * w * estar x.n x.field.K (ε j) := by
    intro c hc
    obtain ⟨j, w, hw, rfl⟩ := hcand c hc
    exact ⟨j, _, hkerG ▸ mem_spanP_of_mem hw, decPair_conjP hF _ _⟩
  have hcandMem : ∀ k < N, cands.getD k ([], []) ∈ cands := fun k hk => hgetD hk
  -- the subspaces
  have hBS : Submodule.span x.field.K (BS x) = Subalgebra.toSubmodule Λ.F :=
    span_basis_eq (x := x.toSSQ) hv
  have hBSF : ∀ b ∈ BS x, b ∈ Λ.F := fun b hb => by
    show b ∈ Subalgebra.toSubmodule Λ.F
    rw [← hBS]
    exact Submodule.subset_span hb
  let vk : ℕ → E x.n x.field.K := fun k => decPair x.field.dec x.n (cands.getD k ([], []))
  let Sk : ℕ → Submodule x.field.K (E x.n x.field.K) := fun k => Submodule.span x.field.K
    (insert (vk k) ((fun b => b * vk k * estar x.n x.field.K b) '' BS x))
  have hPsucc : ∀ k < N, spanP x (pre (k + 1)) = spanP x (pre k) ⊔ Sk k := fun k hk => by
    rw [hpredef, spanP_preL_succ _ _ _ hk, spanP_tL hF]
  have hP0 : spanP x (pre 0) = Λ.Im := by
    rw [hpredef, spanP_preL_zero, hU0]
    rfl
  have hvkK : ∀ k < N, vk k ∈ Λ.Ker := fun k hk => by
    obtain ⟨j, w, hw, he⟩ := hcandK _ (hcandMem k hk)
    show decPair x.field.dec x.n _ ∈ Λ.Ker
    rw [he]
    exact Λ.conjL_mem_Ker (hεF j) hw
  have hSkK : ∀ k < N, Sk k ≤ Λ.Ker := fun k hk => by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨b, hb, rfl⟩)
    · exact hvkK k hk
    · exact Λ.conjL_mem_Ker (hBSF b hb) (hvkK k hk)
  have hinv : ∀ k ≤ N, Λ.Im ≤ spanP x (pre k) ∧ spanP x (pre k) ≤ Λ.Ker ∧
      Inv Λ (spanP x (pre k)) := by
    intro k hk
    induction k with
    | zero => rw [hP0]; exact ⟨le_rfl, Λ.Im_le_Ker, inv_Im Λ⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [hPsucc k (by omega)]
      refine ⟨le_sup_of_le_left h1, sup_le h2 (hSkK k (by omega)), ?_⟩
      have heq : spanP x (pre k) ⊔ Sk k = spanP x (pre k) ⊔ (Sk k ⊔ Λ.Im) := by
        rw [sup_comm (Sk k), ← sup_assoc, sup_eq_left.2 h1]
      rw [heq]
      exact inv_sup Λ h3 (inv_span_sup_Im Λ hBS (hvkK k (by omega)))
  have hmono : ∀ k ≤ N, spanP x (pre k) ≤ spanP x (pre N) := by
    intro k hk
    induction hk using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih => exact le_trans (by rw [hPsucc k hk]; exact le_sup_left) ih
  have hvkP : ∀ k < N, vk k ∈ spanP x (pre (k + 1)) := fun k hk => by
    rw [hPsucc k hk]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))
  -- the end of the chain
  have htop : spanP x (pre N) = KerS x i := by
    refine le_antisymm (hinv N le_rfl).2.1 ?_
    obtain ⟨u, v, hu, hv', hcov⟩ := cover_of_pi hQa x.FF.toSubring _ π hmul' hsurj' hker'
      x.FF.one_mem hπ1 ε hεF hπε
    refine ker_le_of_cover hi rfl rfl rfl (Λ := Λ) (spanP x (pre N)) (hinv N le_rfl).1
      (hinv N le_rfl).2.2 ε hεF Sigma.fst u v hu hv' hcov fun j w hw => ?_
    have hle : KerS x i ≤ (spanP x (pre N)).comap (Λ.conjL (ε j)) := by
      rw [← hkerG, spanP_le_iff]
      intro g hg
      have hc : conjP x.field x.n (eps.getD j ([], [])) g ∈ cands :=
        List.mem_flatMap.2 ⟨_, hepsj j, List.mem_map.2 ⟨g, hg, rfl⟩⟩
      obtain ⟨k, hk, hkc⟩ := List.getElem_of_mem hc
      have := hmono (k + 1) hk (hvkP k hk)
      simp only [vk, List.getD_eq_getElem _ _ hk, hkc, decPair_conjP hF] at this
      exact this
    exact hle hw
  -- the flag
  have h0 : spanP x U0 = spanP x (pre 0) := by rw [hpredef, spanP_preL_zero]
  have hskip : ∀ k < N, s k = false → spanP x (pre (k + 1)) = spanP x (pre k) := by
    intro k hk hs
    have hmem : vk k ∈ spanP x (pre k) := by
      have : memSpan x.field (NN x.n) ((pre k).map (pairToVec x.n))
          (pairToVec x.n (cands.getD k ([], []))) = true := by
        simpa [hsdef] using hs
      exact (memSpan_iff_mem hF _ _).1 this
    rw [hPsucc k hk, sup_eq_left]
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨b, hb, rfl⟩)
    · exact hmem
    · exact (hinv k hk.le).2.2 b (hBSF b hb) _ hmem
  have hstrict : ∀ k < N, s k = true → spanP x (pre k) < spanP x (pre (k + 1)) := by
    intro k hk hs
    have hnot : vk k ∉ spanP x (pre k) := by
      intro hmem
      have := (memSpan_iff_mem hF (pre k) (cands.getD k ([], []))).2 hmem
      have hs' : (!memSpan x.field (NN x.n) ((pre k).map (pairToVec x.n))
          (pairToVec x.n (cands.getD k ([], [])))) = true := hs
      rw [this] at hs'
      exact absurd hs' (by decide)
    refine lt_of_le_of_ne (by rw [hPsucc k hk]; exact le_sup_left) fun h => hnot ?_
    rw [h]
    exact hvkP k hk
  have hdim : ∀ k < N, Module.finrank x.field.K ↥(spanP x (pre (k + 1))) ≤
      Module.finrank x.field.K ↥(spanP x (pre k)) + 2 * x.n := by
    intro k hk
    obtain ⟨j, w, hw, he⟩ := hcandK _ (hcandMem k hk)
    have hvk : vk k = ε j * w * Λ.σ (ε j) := he
    rw [hPsucc k hk]
    refine finrank_sup_span_le hi rfl rfl rfl rfl (spanP x (pre k)) (hinv k hk.le).1
      (hinv k hk.le).2.1 (hinv k hk.le).2.2 (hεF j) (hprim j) hw _ ?_
    rintro _ (rfl | ⟨b, hb, rfl⟩)
    · refine ⟨1, Λ.F.one_mem, ?_⟩
      rw [hvk, KInvolution.map_one, one_mul, mul_one]
    · refine ⟨b, hBSF b hb, ?_⟩
      rw [hvk]
      rfl
  obtain ⟨hc, ht, hq, hd⟩ := flagU_of_steps (x := x) U0 pre s (2 * x.n)
    (fun U => ∀ a ∈ x.FF, ∀ z ∈ U, a * z * estar x.n x.field.K a ∈ U) h0 N hskip hstrict hdim
    (fun k hk => (hinv k hk).2.2)
  exact ⟨hJi, hJi1, hU0, hc, ht.trans htop, hq, hd⟩

end GroupIso.W7MTC
