import GroupIso.GroupIsoSec.ModuleTransport.HomSpace
import GroupIso.GroupIsoSec.ModuleTransport.Semisimple

/-!
# Generators of `Aut_Q(M)` for a sum of simple modules

`group:matching-sums-simple-modules`, in the proof of `group:module-transport`: "For each type `S` identify its
copies and compute `D_S = End_Q(S)` by linear equations. … On the `m_S` copies take coordinate
swaps, diagonal multiplication by each nonzero element of `D_S` in one coordinate, and addition of
a `D_S`-multiple of one coordinate to another."

The algorithm `autsAlg` decomposes `M` into simple summands (`decomp`), computes the projections
`e_i` (`projL`), lists all maps `Y` between two summands (`homElems`), and keeps the invertible
matrices `1 + Y`. These are the transvections between copies and, with `Y = Z - e_i`, the
scalings of one copy by an automorphism; the coordinate swaps are products of these. They
generate `Aut_Q(M)` by the elimination of `Elim.lean` (`autsAlg_spec`), and `autGens_step`
follows.
-/

namespace GroupIso.GroupIsoSec.ModAlg

open Matrix Module Turing.MultiTapeTM GroupIso.CayleyTable

/-- The projections onto the summands of a decomposition. -/
def projsL (p a : ℕ) (st : DState) : List FMat := (List.range st.2.2).map (projL p a st.1 st.2.1)

/-- The pairs `(i, j)` with `i, j < n`. -/
def pairIdx (n : ℕ) : List (ℕ × ℕ) := (List.range n).flatMap fun i => (List.range n).map fun j => (i, j)

/-- The candidates `1 + Y` for the maps `Y` from the summand of `F` to the summand of `E`. -/
def autCands (p a budget : ℕ) (gens : List FMat) (E F : FMat) : List FMat :=
  (homElems p a budget gens E F).map (matAddF p a (idMatL a))

/-- The candidates for the pair `ij`. -/
def autCandsAt (p a budget : ℕ) (gens : List FMat) (es : List FMat) (ij : ℕ × ℕ) : List FMat :=
  autCands p a budget gens (es.getD ij.1 []) (es.getD ij.2 [])

/-- The invertible candidates over all pairs of summands. -/
def autsOf (p a budget : ℕ) (gens : List FMat) (st : DState) : List FMat :=
  ((pairIdx st.2.2).flatMap (autCandsAt p a budget gens (projsL p a st))).filter
    fun G => FpLA.rank p a a G == a

/-- **Generators of `Aut_Q(M)`** (`group:matching-sums-simple-modules`). -/
def autsAlg (p a budget : ℕ) (gens : List FMat) : List FMat :=
  autsOf p a budget gens (decomp p a budget gens)

/-! ### Polynomial time -/

section PolyTime

theorem labAt_polyTime : ComputableInPolyTime (fun x : List ℕ × ℕ => labAt x.1 x.2)
    (encPair (encList encUnary) encUnary) encUnary := by
  unfold labAt
  exact ComputableInPolyTime.listGetDWithInput (by polytime) (by polytime) 0

@[fun_prop]
theorem labAt_polyTime' {γ : Type} {enc : γ ↪ List Bool} {l : γ → List ℕ} {t : γ → ℕ}
    (hl : ComputableInPolyTime l enc (encList encUnary)) (ht : ComputableInPolyTime t enc encUnary) :
    ComputableInPolyTime (fun x => labAt (l x) (t x)) enc encUnary :=
  labAt_polyTime.comp (g := fun x => (l x, t x)) (hl.prod ht)

theorem diagLab_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × ℕ => diagLab x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair (encList encUnary) encUnary)) encFMat := by
  unfold diagLab
  polytime

theorem projL_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × List FVec × List ℕ) × ℕ => projL x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair (encList encFVec) (encList encUnary))))
      encUnary) encFMat := by
  have := colsToMat_polyTime
  have := diagLab_polyTime
  unfold projL
  polytime

theorem projsL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × DState => projsL x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encUnary encDState)) (encList encFMat) := by
  unfold projsL
  have hpar : ComputableInPolyTime (fun x : ℕ × ℕ × DState => (x.1, x.2.1, x.2.2.1, x.2.2.2.1))
      (encPair encUnary (encPair encUnary encDState))
      (encPair encUnary (encPair encUnary (encPair (encList encFVec) (encList encUnary)))) := by
    polytime
  have hlist : ComputableInPolyTime (fun x : ℕ × ℕ × DState => List.range x.2.2.2.2)
      (encPair encUnary (encPair encUnary encDState)) (encList encUnary) := by
    polytime
  exact ComputableInPolyTime.mapWith (encA := encUnary) (encB := encFMat)
    (f := fun q : (ℕ × ℕ × List FVec × List ℕ) × ℕ => projL q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2)
    (par := fun x : ℕ × ℕ × DState => (x.1, x.2.1, x.2.2.1, x.2.2.2.1))
    (list := fun x : ℕ × ℕ × DState => List.range x.2.2.2.2) projL_polyTime hpar hlist

theorem pairIdx_polyTime : ComputableInPolyTime pairIdx encUnary
    (encList (encPair encUnary encUnary)) := by
  unfold pairIdx
  polytime

/-- The encoding of the parameters `(p, a, budget, gens, es)`. -/
abbrev encAP : ℕ × ℕ × ℕ × List FMat × List FMat ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair encUnary (encPair (encList encFMat)
    (encList encFMat))))

theorem autCandsAt_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat × List FMat) × (ℕ × ℕ) =>
      autCandsAt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 x.2)
    (encPair encAP (encPair encUnary encUnary)) (encList encFMat) := by
  unfold autCandsAt autCands
  have hE : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat × List FMat) × (ℕ × ℕ) =>
      homElems x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 (x.1.2.2.2.2.getD x.2.1 [])
        (x.1.2.2.2.2.getD x.2.2 []))
      (encPair encAP (encPair encUnary encUnary)) (encList encFMat) := by
    have hg : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat × List FMat) × (ℕ × ℕ) =>
        (x.1.1, x.1.2.1, x.1.2.2.2.1, x.1.2.2.2.2.getD x.2.1 [], x.1.2.2.2.2.getD x.2.2 [],
          x.1.2.2.1)) (encPair encAP (encPair encUnary encUnary))
        (encPair encUnary (encPair encUnary (encPair (encList encFMat) (encPair encFMat
          (encPair encFMat encUnary))))) := by
      polytime
    exact homElems_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × List FMat × List FMat) × (ℕ × ℕ) =>
      (x.1.1, x.1.2.1, x.1.2.2.2.1, x.1.2.2.2.2.getD x.2.1 [], x.1.2.2.2.2.getD x.2.2 [],
        x.1.2.2.1)) hg
  have hf : ComputableInPolyTime (fun q : ℕ × ℕ × FMat => matAddF q.1 q.2.1 (idMatL q.2.1) q.2.2)
      (encPair encUnary (encPair encUnary encFMat)) encFMat := by
    polytime
  have hpar : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat × List FMat) × (ℕ × ℕ) =>
      (x.1.1, x.1.2.1)) (encPair encAP (encPair encUnary encUnary))
      (encPair encUnary encUnary) := by
    polytime
  exact ComputableInPolyTime.mapWith (encA := encFMat) (encB := encFMat)
    (f := fun q : (ℕ × ℕ) × FMat => matAddF q.1.1 q.1.2 (idMatL q.1.2) q.2)
    (par := fun x : (ℕ × ℕ × ℕ × List FMat × List FMat) × (ℕ × ℕ) => (x.1.1, x.1.2.1))
    (list := fun x => homElems x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2.1 (x.1.2.2.2.2.getD x.2.1 [])
      (x.1.2.2.2.2.getD x.2.2 []))
    (hf.comp (g := fun q : (ℕ × ℕ) × FMat => (q.1.1, q.1.2, q.2)) (by polytime)) hpar hE

theorem autsOf_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ × List FMat) × DState => autsOf x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat)))) encDState)
    (encList encFMat) := by
  unfold autsOf
  let E := encPair (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat))))
    encDState
  have hes : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat) × DState =>
      projsL x.1.1 x.1.2.1 x.2) E (encList encFMat) :=
    projsL_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ × List FMat) × DState => (x.1.1, x.1.2.1, x.2))
      (by polytime)
  have hpar : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat) × DState =>
      (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, projsL x.1.1 x.1.2.1 x.2)) E encAP := by
    polytime
  have hlist : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat) × DState =>
      pairIdx x.2.2.2) E (encList (encPair encUnary encUnary)) :=
    pairIdx_polyTime.comp (by polytime)
  have hfm := ComputableInPolyTime.flatMapWith (encA := encPair encUnary encUnary)
    (encB := encFMat) (encP := encAP)
    (f := fun q : (ℕ × ℕ × ℕ × List FMat × List FMat) × (ℕ × ℕ) =>
      autCandsAt q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2 q.2)
    (par := fun x : (ℕ × ℕ × ℕ × List FMat) × DState =>
      (x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2, projsL x.1.1 x.1.2.1 x.2))
    (list := fun x : (ℕ × ℕ × ℕ × List FMat) × DState => pairIdx x.2.2.2)
    autCandsAt_polyTime hpar hlist
  have htest : ComputableInPolyTime (fun q : (ℕ × ℕ) × FMat => FpLA.rank q.1.1 q.1.2 q.1.2 q.2 == q.1.2)
      (encPair (encPair encUnary encUnary) encFMat) encBool := by
    have := FpLA.rank_polyTime
    polytime
  have hpa : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ × List FMat) × DState => (x.1.1, x.1.2.1)) E
      (encPair encUnary encUnary) := by
    polytime
  exact ComputableInPolyTime.filterWith (encP := encPair encUnary encUnary) (encA := encFMat)
    (test := fun q : (ℕ × ℕ) × FMat => FpLA.rank q.1.1 q.1.2 q.1.2 q.2 == q.1.2)
    (par := fun x : (ℕ × ℕ × ℕ × List FMat) × DState => (x.1.1, x.1.2.1))
    (list := fun x => (pairIdx x.2.2.2).flatMap
      (autCandsAt x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 (projsL x.1.1 x.1.2.1 x.2))) htest hpa hfm

theorem autsAlg_polyTime : ComputableInPolyTime
    (fun x : (ℕ × ℕ × ℕ) × List FMat => autsAlg x.1.1 x.1.2.1 x.1.2.2 x.2)
    (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat)) (encList encFMat) := by
  unfold autsAlg
  have h : ComputableInPolyTime (fun x : (ℕ × ℕ × ℕ) × List FMat =>
      ((x.1.1, x.1.2.1, x.1.2.2, x.2), decomp x.1.1 x.1.2.1 x.1.2.2 x.2))
      (encPair (encPair encUnary (encPair encUnary encUnary)) (encList encFMat))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encList encFMat))))
        encDState) := by
    have := decomp_polyTime
    polytime
  exact autsOf_polyTime.comp (g := fun x : (ℕ × ℕ × ℕ) × List FMat =>
    ((x.1.1, x.1.2.1, x.1.2.2, x.2), decomp x.1.1 x.1.2.1 x.1.2.2 x.2)) h

end PolyTime

/-! ### Correctness -/

section Correct

variable {p : ℕ} [Fact p.Prime]

local notation "M[" n "] " A => decMat (decFp p) n n A

theorem isUnit_of_rank {a : ℕ} {G : FMat} (h : FpLA.rank p a a G = a) : IsUnit (M[a] G) := by
  rw [FpLA.rank_eq] at h
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hsurj : Function.Surjective (M[a] G).mulVecLin := by
    rw [← LinearMap.range_eq_top]
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; exact h)
  exact (LinearMap.injective_iff_surjective.2 hsurj)

theorem rank_of_isUnit {a : ℕ} {G : FMat} (h : IsUnit (M[a] G)) : FpLA.rank p a a G = a := by
  rw [FpLA.rank_eq, Matrix.rank_of_isUnit _ h, Fintype.card_fin]

theorem exists_forall₂_units {a : ℕ} {l : List FMat} (h : ∀ G ∈ l, IsUnit (M[a] G)) :
    ∃ L : List (GL (Fin a) (ZMod p)), List.Forall₂ (fun e α => (M[a] e) = α.val) l L := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons G l ih =>
    obtain ⟨L, hL⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨(h G List.mem_cons_self).unit :: L, List.Forall₂.cons
      (h G List.mem_cons_self).unit_spec.symm hL⟩

theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} {l : List α} {L : List β}
    (h : List.Forall₂ R l L) {x : α} (hx : x ∈ l) : ∃ y ∈ L, R x y := by
  induction h with
  | nil => exact absurd hx List.not_mem_nil
  | cons hr _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l : List α} {L : List β}
    (h : List.Forall₂ R l L) {y : β} (hy : y ∈ L) : ∃ x ∈ l, R x y := by
  induction h with
  | nil => exact absurd hy List.not_mem_nil
  | cons hr _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem mem_pairIdx {n i j : ℕ} : (i, j) ∈ pairIdx n ↔ i < n ∧ j < n := by
  simp [pairIdx]

/-- **Correctness of the generators of `Aut_Q(M)`** (`group:matching-sums-simple-modules`). -/
theorem autsAlg_spec {A : ActedTable} {hQ : IsGroupTable A.Q} [Fact A.p.Prime]
    (hgens : A.QGensOK hQ) {a budget : ℕ} (hb : A.p ^ a ≤ budget) {gens : List FMat}
    (hlen : gens.length = A.qgens.length)
    {θ : letI := hQ.group; TableGroup A.Q →* Matrix (Fin a) (Fin a) (ZMod A.p)}
    (hθ : A.QHomOK hQ (gens.map (decMat (decFp A.p) a a)) θ)
    (hss : letI := hQ.group; socle θ = ⊤) :
    ∃ L : List (GL (Fin a) (ZMod A.p)),
      List.Forall₂ (fun e α => decMat (decFp A.p) a a e = α.val) (autsAlg A.p a budget gens) L ∧
        (letI := hQ.group; Subgroup.closure {α | α ∈ L} = centGL θ) := by
  let := hQ.group
  have hinv := ginv_iff_invariant hgens hlen hθ
  have hcomm := comm_gens_iff hgens hlen hθ
  obtain ⟨hD, hlenB, -⟩ := decomp_spec hb θ gens hinv hss
  set st := decomp A.p a budget gens with hst
  have hDD : DecompData a θ st.1 st.2.1 st.2.2 :=
    ⟨hlenB, hD.len.trans hlenB, hD.li, hD.lab, hD.simple⟩
  have he := idem_of_decomp hDD
  have hP := hDD.isUnit
  set n := st.2.2
  have hes : ∀ i : Fin n, (projsL A.p a st).getD i [] = projL A.p a st.1 st.2.1 i := fun i => by
    rw [projsL, getD_map_range _ _ _ i.2]
  have hE : ∀ i : Fin n, decMat (decFp A.p) a a ((projsL A.p a st).getD i []) =
      projs (a := a) st.1 st.2.1 n i := fun i => by
    rw [hes i, projL_dec _ _ _ hP]
  -- the outputs
  have hout : ∀ G ∈ autsAlg A.p a budget gens, IsUnit (decMat (decFp A.p) a a G) ∧
      ∀ q, decMat (decFp A.p) a a G * θ q = θ q * decMat (decFp A.p) a a G := by
    intro G hG
    rw [autsAlg, ← hst, autsOf, List.mem_filter] at hG
    obtain ⟨hG, hrank⟩ := hG
    refine ⟨isUnit_of_rank (by simpa using hrank), ?_⟩
    obtain ⟨⟨i, j⟩, hij, hG⟩ := List.mem_flatMap.1 hG
    obtain ⟨hi, hj⟩ := mem_pairIdx.1 hij
    obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 hG
    have hYm := homElems_mem (θ := θ) hcomm (hE ⟨i, hi⟩) (hE ⟨j, hj⟩) hY
    intro q
    rw [matAddF_dec, idMatL_dec, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      hYm.2 q]
  obtain ⟨L, hL⟩ := exists_forall₂_units (fun G hG => (hout G hG).1)
  refine ⟨L, hL, le_antisymm ?_ ?_⟩
  · rw [Subgroup.closure_le]
    intro α hα q
    obtain ⟨G, hG, hGα⟩ := forall₂_mem_right hL hα
    rw [← hGα]
    exact (hout G hG).2 q
  · rw [← he.elim_closure, Subgroup.closure_le]
    rintro u ⟨i, j, hu⟩
    obtain ⟨X, hX, hXu⟩ := homElems_complete (θ := θ) hcomm (hE i) (hE j) he hb hu
    have hGmem : matAddF A.p a (idMatL a) X ∈ autsAlg A.p a budget gens := by
      have hval : decMat (decFp A.p) a a (matAddF A.p a (idMatL a) X) = u.val := by
        rw [matAddF_dec, idMatL_dec, hXu]; abel
      rw [autsAlg, ← hst, autsOf, List.mem_filter]
      refine ⟨List.mem_flatMap.2 ⟨(i, j), mem_pairIdx.2 ⟨i.2, j.2⟩, ?_⟩, ?_⟩
      · exact List.mem_map.2 ⟨X, hX, rfl⟩
      · rw [rank_of_isUnit (by rw [hval]; exact u.isUnit)]
        simp
    obtain ⟨α, hα, hGα⟩ := forall₂_mem_left hL hGmem
    have : α = u := by
      apply Units.ext
      rw [← hGα, matAddF_dec, idMatL_dec, hXu]
      abel
    rw [← this]
    exact Subgroup.subset_closure hα

end Correct

/-- **Generators of `Aut_Q(M)`** (`group:matching-sums-simple-modules`). For a sum of simple modules, generators of
`Aut_Q(M)` are computable in time `p^{O(a)} · poly(InSize)`: decompose `M` into simple summands,
compute the maps between summands by linear equations, and take the invertible matrices `1 + Y`
(transvections between copies and scalings by automorphisms of one copy); they generate by pivot
elimination over the summands (`autsAlg_spec`). -/
theorem autGens_step : ∃ auts : ModuleCompatInst → List FMat,
    ComputableInPolyTime auts ModuleCompatInst.enc (encList encFMat) ∧
    ∀ I, I.Valid → Semisimple I → ∀ (hQ : IsGroupTable I.base.Q) θ,
      I.base.QHomOK hQ (I.θ.map (decMat (decFp I.base.p) I.a I.a)) θ →
        ∃ L : List (GL (Fin I.a) (ZMod I.base.p)),
          List.Forall₂ (fun e α => decMat (decFp I.base.p) I.a I.a e = α.val) (auts I) L ∧
            Subgroup.closure {α | α ∈ L} = autQ I hQ θ := by
  refine ⟨fun I => autsAlg I.base.p I.a I.budget I.θ, ?_, fun I hI hss hQ θ hθ => ?_⟩
  · have hb : ComputableInPolyTime (fun I : ModuleCompatInst => I.budget) ModuleCompatInst.enc
        encUnary := by
      have h : ComputableInPolyTime (fun t : ModuleCompatInst.Tuple => t.2.2.2.2) encMCT
          encUnary := by
        polytime
      exact h.comp mc_equivTuple_polyTime
    exact autsAlg_polyTime.comp (g := fun I : ModuleCompatInst => ((I.base.p, I.a, I.budget), I.θ))
      ((mc_p_polyTime.prod (mc_a_polyTime.prod hb)).prod mc_θ_polyTime)
  · obtain ⟨θ', hθ'⟩ := hI.theta'
    have hs := (hss hQ θ θ' hθ hθ').1
    have := Fact.mk hI.base.prime
    obtain ⟨L, hL, hcl⟩ := autsAlg_spec hI.base.gens hI.budget hI.theta_len.1 hθ hs
    refine ⟨L, hL, hcl.trans ?_⟩
    ext α
    exact Iff.rfl

end GroupIso.GroupIsoSec.ModAlg
