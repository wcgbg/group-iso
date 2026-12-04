import GroupIso.Deg2.Alg.PolyTime
import GroupIso.Deg2.Alg.Correct
import GroupIso.GroupIsoSec.CohomTransport.Restrict.SLPEval

/-!
# Reuniting the coset answers of step R4

`struct:permutation-operations` (`transport:union`), `quadratic:completion` (Step L3 of `quadratic:completion`) and
`rewrite:common-algorithm` (step R4(d) of `rewrite:common-algorithm`). The transporter of a call `f` is cut into
the parts `Trans(f) ∩ u_j H_D` for coset representatives `u_j` of a subgroup `H_D ≤ H`; the part
of `u_j` is `u_j · T_j` with `T_j = {k ∈ H_D : u_j k ∈ Trans(f)}`, which the classical call of
the coset returns as `w_j ⟨gs_j⟩`. The parts are reunited by `transport:union`: with the first
witness `w₀`, `Trans(f) = w₀ ⟨gs_j, w₀⁻¹ u_j w_j : j⟩`.

* `solsOf m ans`: the nonempty parts `(u_j w_j, gs_j)` of the coset answers `(u_j, w_j ⟨gs_j⟩)`.
* `unionSols sg m sols`: their union, with a compressed generating set
  (`Cited.sims71_succinctGens`).
* `post_unionSols`, `solsOf_ok`: the union is the complete transporter of `f`.
-/

namespace GroupIso.Deg2.R4

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-! ### Definitions -/

/-- The nonempty parts `(u w, gs)` of the coset answers `(u, w ⟨gs⟩)`. -/
def solsOf (m : ℕ) (ans : List (List ℕ × TransOut)) : List (List ℕ × List (List ℕ)) :=
  ans.flatMap fun a => a.2.elim [] fun wg => [(permMulL m a.1 wg.1, wg.2)]

/-- The first witness of a list of parts. -/
def headW (sols : List (List ℕ × List (List ℕ))) : List ℕ := (sols.map Prod.fst).headD []

/-- The generators of all parts. -/
def allGens (sols : List (List ℕ × List (List ℕ))) : List (List ℕ) := sols.flatMap fun s => s.2

/-- The quotients `w₀⁻¹ w` of the witnesses of the parts by `w₀`. -/
def quots (m : ℕ) (w₀ : List ℕ) (sols : List (List ℕ × List (List ℕ))) : List (List ℕ) :=
  sols.map fun s => permMulL m (permInvL m w₀) s.1

/-- **`transport:union`** (`struct:permutation-operations`): emptiness if there is no part; otherwise the first
witness `w₀` and the generators of all parts together with the quotients `w₀⁻¹ w`, compressed to
a succinct generating set. -/
def unionSols (sg : ℕ × List (List ℕ) → List ℕ) (m : ℕ) (sols : List (List ℕ × List (List ℕ))) :
    TransOut :=
  if sols.isEmpty then none
  else some (headW sols, compress sg m (allGens sols ++ quots m (headW sols) sols))

/-- The union of the coset answers `(u, w ⟨gs⟩)`. -/
def unionAns (sg : ℕ × List (List ℕ) → List ℕ) (m : ℕ) (ans : List (List ℕ × TransOut)) :
    TransOut :=
  unionSols sg m (solsOf m ans)

/-! ### Polynomial time -/

section PolyTime

variable {sg : ℕ × List (List ℕ) → List ℕ}
  (hsg : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary))
include hsg

omit hsg in
theorem solsOf_polyTime : ComputableInPolyTime
    (fun x : ℕ × List (List ℕ × TransOut) => solsOf x.1 x.2)
    (encPair encUnary (encList (encPair encPermL QTMTInst.encOut)))
    (encList (encPair encPermL encPermLs)) := by
  unfold solsOf
  polytime

omit hsg in
theorem headW_polyTime : ComputableInPolyTime headW (encList (encPair encPermL encPermLs))
    encPermL := by
  have hmap : ComputableInPolyTime (fun sols : List (List ℕ × List (List ℕ)) => sols.map Prod.fst)
      (encList (encPair encPermL encPermLs)) encPermLs := by
    have : ComputableInPolyTime (Prod.fst : List ℕ × List (List ℕ) → List ℕ)
        (encPair encPermL encPermLs) encPermL := ComputableInPolyTime.fst _ _
    polytime
  have h := GroupIso.GroupIsoSec.CohomAlg2.getOr_polyTime hmap
    (ComputableInPolyTime.const (encIn := encList (encPair encPermL encPermLs)) 0)
    (ComputableInPolyTime.const (encIn := encList (encPair encPermL encPermLs)) ([] : List ℕ))
  convert h using 1
  funext sols
  rw [headW, GroupIso.GroupIsoSec.CohomAlg2.getOr_eq]
  cases sols <;> rfl

omit hsg in
theorem allGens_polyTime : ComputableInPolyTime allGens (encList (encPair encPermL encPermLs))
    encPermLs := by
  unfold allGens; polytime

omit hsg in
theorem quots_polyTime : ComputableInPolyTime
    (fun x : ℕ × List ℕ × List (List ℕ × List (List ℕ)) => quots x.1 x.2.1 x.2.2)
    (encPair encUnary (encPair encPermL (encList (encPair encPermL encPermLs)))) encPermLs := by
  unfold quots; polytime

theorem unionSols_polyTime : ComputableInPolyTime
    (fun x : ℕ × List (List ℕ × List (List ℕ)) => unionSols sg x.1 x.2)
    (encPair encUnary (encList (encPair encPermL encPermLs))) QTMTInst.encOut := by
  have hc := compress_polyTime hsg
  have h1 := headW_polyTime
  have h2 := allGens_polyTime
  have h3 := quots_polyTime
  have h4 : ComputableInPolyTime
      (fun x : ℕ × List (List ℕ × List (List ℕ)) => quots x.1 (headW x.2) x.2)
      (encPair encUnary (encList (encPair encPermL encPermLs))) encPermLs :=
    h3.comp (g := fun x : ℕ × List (List ℕ × List (List ℕ)) => (x.1, headW x.2, x.2))
      (by clear hsg hc h2 h3; polytime)
  clear hsg h3
  unfold unionSols
  polytime

theorem unionAns_polyTime : ComputableInPolyTime
    (fun x : ℕ × List (List ℕ × TransOut) => unionAns sg x.1 x.2)
    (encPair encUnary (encList (encPair encPermL QTMTInst.encOut))) QTMTInst.encOut := by
  have h1 := solsOf_polyTime
  have h2 := unionSols_polyTime hsg
  have h3 : ComputableInPolyTime (fun x : ℕ × List (List ℕ × TransOut) => (x.1, solsOf x.1 x.2))
      (encPair encUnary (encList (encPair encPermL QTMTInst.encOut)))
      (encPair encUnary (encList (encPair encPermL encPermLs))) := by
    clear hsg h2; polytime
  exact h2.comp h3

end PolyTime

/-! ### Correctness -/

variable {R : RootPar} {f : CallSt}

/-- A part `(w, gs)` of the transporter of `f`: listed permutations with `w ∈ Trans(f)`,
`gs ⊆ H` and `w · gs ⊆ Trans(f)`. -/
def PieceOK (R : RootPar) (f : CallSt) (s : List ℕ × List (List ℕ)) : Prop :=
  PermsOK R.m (s.1 :: s.2) ∧ decPerm R.m s.1 ∈ tr f R.m ∧
    ∀ l ∈ s.2, decPerm R.m l ∈ grp f R.m ∧ decPerm R.m s.1 * decPerm R.m l ∈ tr f R.m

/-- **`transport:union`** (`struct:permutation-operations`): if the parts are parts of the transporter and
every element of the transporter lies in some part `w ⟨gs⟩`, their union is the complete
transporter. -/
theorem post_unionSols (hf : Pre f R) {sg : ℕ × List (List ℕ) → List ℕ} (hsg : SgOK sg)
    (hmL : R.m ≤ R.L) {sols : List (List ℕ × List (List ℕ))} (hok : ∀ s ∈ sols, PieceOK R f s)
    (hcov : ∀ g ∈ grp f R.m, g ∈ tr f R.m →
      ∃ s ∈ sols, (decPerm R.m s.1)⁻¹ * g ∈ genGroup R.m s.2) :
    Post f R (unionSols sg R.m sols) := by
  have hTH := tr_subset hf
  rcases sols with _ | ⟨s₀, rest⟩
  · refine ⟨fun h hH hT => ?_, fun _ _ h => by simp [unionSols] at h⟩
    obtain ⟨s, hs, -⟩ := hcov h hH hT
    simp at hs
  · set sols := s₀ :: rest with hsols
    have hhead : headW sols = s₀.1 := rfl
    have hne : sols.isEmpty = false := rfl
    set w' := decPerm R.m s₀.1 with hw'
    have hok₀ := hok s₀ (List.mem_cons_self ..)
    have hw : PermRep R.m s₀.1 w' := decPerm_permRep (hok₀.1 _ (List.mem_cons_self ..))
    have hwT : w' ∈ tr f R.m := hok₀.2.1
    set gens := allGens sols ++ quots R.m s₀.1 sols with hgens
    -- the quotients `w₀⁻¹ w`
    have hq : ∀ s ∈ sols, PermRep R.m (permMulL R.m (permInvL R.m s₀.1) s.1)
        (w'⁻¹ * decPerm R.m s.1) := fun s hs =>
      permRep_permMulL (permInvL_decPerm ⟨_, hw⟩) (decPerm_permRep ((hok s hs).1 _
        (List.mem_cons_self ..)))
    have hmem : ∀ l ∈ gens, (∃ s ∈ sols, l ∈ s.2) ∨
        ∃ s ∈ sols, l = permMulL R.m (permInvL R.m s₀.1) s.1 := by
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨s, hs, hls⟩ := List.mem_flatMap.1 (show l ∈ sols.flatMap fun s => s.2 from hl)
        exact Or.inl ⟨s, hs, hls⟩
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1
          (show l ∈ sols.map fun s => permMulL R.m (permInvL R.m s₀.1) s.1 from hl)
        exact Or.inr ⟨s, hs, rfl⟩
    have hpall : PermsOK R.m gens := by
      intro l hl
      rcases hmem l hl with ⟨s, hs, hls⟩ | ⟨s, hs, rfl⟩
      · exact (hok s hs).1 l (List.mem_cons_of_mem _ hls)
      · exact ⟨_, hq s hs⟩
    have hcs := compress_spec hsg hpall
    -- the source stabilizer `{h ∈ H : w₀ h ∈ T}`
    let S : Subgroup (Equiv.Perm (Fin R.m)) :=
      { carrier := {h | h ∈ grp f R.m ∧ w' * h ∈ tr f R.m}
        one_mem' := ⟨(grp f R.m).one_mem, by rwa [mul_one]⟩
        mul_mem' := fun {x y} hx hy => ⟨(grp f R.m).mul_mem hx.1 hy.1, by
          have := tr_coset hf hx.2 hwT hy.2
          have e : w' * (x * y) = w' * x * w'⁻¹ * (w' * y) := by group
          rwa [e]⟩
        inv_mem' := fun {x} hx => ⟨(grp f R.m).inv_mem hx.1, by
          have := tr_coset hf hwT hx.2 hwT
          have e : w' * x⁻¹ = w' * (w' * x)⁻¹ * w' := by group
          rwa [e]⟩ }
    have hgS : genGroup R.m gens ≤ S := genGroup_le fun l hl σ hσ => by
      rcases hmem l hl with ⟨s, hs, hls⟩ | ⟨s, hs, rfl⟩
      · obtain ⟨-, hsT, hsl⟩ := hok s hs
        obtain ⟨hlH, hlT⟩ := hsl l hls
        rw [← decPerm_eq hσ]
        refine ⟨hlH, ?_⟩
        have := tr_coset hf hwT hsT hlT
        rwa [mul_assoc, inv_mul_cancel_left] at this
      · rw [(hq s hs).unique hσ |>.symm]
        have hsT := (hok s hs).2.1
        exact ⟨(grp f R.m).mul_mem ((grp f R.m).inv_mem (hTH hwT)) (hTH hsT),
          by rwa [mul_inv_cancel_left]⟩
    have hSg : ∀ h, h ∈ grp f R.m → w' * h ∈ tr f R.m → h ∈ genGroup R.m gens := by
      intro h hH hT
      obtain ⟨s, hs, hsg⟩ := hcov (w' * h) ((grp f R.m).mul_mem (hTH hwT) hH) hT
      have e : h = (w'⁻¹ * decPerm R.m s.1) * ((decPerm R.m s.1)⁻¹ * (w' * h)) := by group
      rw [e]
      refine (genGroup R.m gens).mul_mem ?_ ?_
      · exact mem_genGroup_of_permRep (List.mem_append_right _
          (show _ ∈ sols.map fun s => permMulL R.m (permInvL R.m s₀.1) s.1 from
            List.mem_map.2 ⟨s, hs, rfl⟩)) (hq s hs)
      · exact genGroup_mono (fun l hl => List.mem_append_left _
          (show l ∈ sols.flatMap fun s => s.2 from List.mem_flatMap.2 ⟨s, hs, hl⟩)) hsg
    have hpc : PermsOK R.m (compress sg R.m gens) := fun l hl => hpall l (hcs.1 l hl)
    simp only [unionSols, hne, hhead, Bool.false_eq_true, ite_false]
    refine ⟨⟨w', hw, hTH hwT, hwT, (compress sg R.m gens).map (decPerm R.m),
      forall₂_decPerm hpc, fun g hg => ?_, fun h => ?_⟩, fun _ _ h => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hg
      exact (hgS (hcs.2.1 ▸ decPerm_mem_genGroup hl (hpc l hl))).1
    · rw [← genGroup_eq_closure_decPerm hpc, hcs.2.1]
      exact ⟨fun hh => hgS hh, fun ⟨hH, hT⟩ => hSg h hH hT⟩
    · cases h
      exact hcs.2.2.trans (Nat.mul_le_mul hmL hmL)

/-- **The parts of the coset answers** (`quadratic:completion`): if `H = ⋃ u H_D` and the answer
of the coset of `u` is the complete transporter `T_u = {k ∈ H_D : u k ∈ Trans(f)}` in `H_D`,
the nonempty answers give parts of the transporter covering it. -/
theorem solsOf_ok {gD : List (List ℕ)} (hgD : genGroup R.m gD ≤ grp f R.m)
    {ans : List (List ℕ × TransOut)}
    (hans : ∀ a ∈ ans, ∃ σ, PermRep R.m a.1 σ ∧
      TransOutSpec (genGroup R.m gD) {k | k ∈ genGroup R.m gD ∧ σ * k ∈ tr f R.m} a.2)
    (hcov : ∀ g ∈ grp f R.m, ∃ a ∈ ans, ∃ σ, PermRep R.m a.1 σ ∧ σ⁻¹ * g ∈ genGroup R.m gD) :
    (∀ s ∈ solsOf R.m ans, PieceOK R f s) ∧
      ∀ g ∈ grp f R.m, g ∈ tr f R.m → ∃ s ∈ solsOf R.m ans,
        (decPerm R.m s.1)⁻¹ * g ∈ genGroup R.m s.2 := by
  -- the part of a nonempty answer
  have hpart : ∀ a ∈ ans, ∀ w gs, a.2 = some (w, gs) → ∃ σ w', PermRep R.m a.1 σ ∧
      PermRep R.m w w' ∧ w' ∈ genGroup R.m gD ∧ σ * w' ∈ tr f R.m ∧ PermsOK R.m gs ∧
      ∀ h, h ∈ genGroup R.m gs ↔ h ∈ genGroup R.m gD ∧ σ * (w' * h) ∈ tr f R.m := by
    intro a ha w gs hag
    obtain ⟨σ, hσ, hspec⟩ := hans a ha
    rw [hag] at hspec
    obtain ⟨w', hw, hwH, hwT, gs', hgs, -, hcl⟩ := hspec
    refine ⟨σ, w', hσ, hw, hwH, hwT.2, permsOK_of_forall₂ hgs, fun h => ?_⟩
    rw [← closure_eq_genGroup hgs, hcl h]
    exact ⟨fun hh => ⟨hh.1, hh.2.2⟩,
      fun hh => ⟨hh.1, (genGroup R.m gD).mul_mem hwH hh.1, hh.2⟩⟩
  have hsol : ∀ s ∈ solsOf R.m ans, ∃ a ∈ ans, ∃ w, a.2 = some (w, s.2) ∧
      s.1 = permMulL R.m a.1 w := by
    intro s hs
    obtain ⟨a, ha, hsa⟩ := List.mem_flatMap.1 hs
    rcases hag : a.2 with _ | ⟨w, gs⟩
    · rw [hag] at hsa; simp at hsa
    · rw [hag] at hsa
      simp only [Option.elim_some, List.mem_singleton] at hsa
      subst hsa
      exact ⟨a, ha, w, hag, rfl⟩
  refine ⟨fun s hs => ?_, fun g hg hgT => ?_⟩
  · obtain ⟨a, ha, w, hag, hs1⟩ := hsol s hs
    obtain ⟨σ, w', hσ, hw, hwH, hwT, hgs, hcl⟩ := hpart a ha w s.2 hag
    have hsw : PermRep R.m s.1 (σ * w') := hs1 ▸ permRep_permMulL hσ hw
    rw [PieceOK, decPerm_eq hsw]
    refine ⟨fun l hl => ?_, hwT, fun l hl => ?_⟩
    · rcases List.mem_cons.1 hl with rfl | hl
      · exact ⟨_, hsw⟩
      · exact hgs l hl
    · have hlg : decPerm R.m l ∈ genGroup R.m s.2 := decPerm_mem_genGroup hl (hgs l hl)
      obtain ⟨h1, h2⟩ := (hcl _).1 hlg
      exact ⟨hgD h1, by rwa [mul_assoc]⟩
  · obtain ⟨a, ha, σ, hσ, hσg⟩ := hcov g hg
    obtain ⟨σ₂, hσ₂, hspec⟩ := hans a ha
    rw [hσ.unique hσ₂] at hσg
    have hT : σ₂⁻¹ * g ∈ {k | k ∈ genGroup R.m gD ∧ σ₂ * k ∈ tr f R.m} :=
      ⟨hσg, by rwa [mul_inv_cancel_left]⟩
    rcases hag : a.2 with _ | ⟨w, gs⟩
    · rw [hag] at hspec
      exact absurd hT (hspec _ hσg)
    · obtain ⟨σ₃, w', hσ₃, hw, hwH, -, -, hcl⟩ := hpart a ha w gs hag
      rw [hσ₂.unique hσ₃] at hσg
      have hmem : (permMulL R.m a.1 w, gs) ∈ solsOf R.m ans :=
        List.mem_flatMap.2 ⟨a, ha, by rw [hag]; simp⟩
      refine ⟨_, hmem, ?_⟩
      rw [decPerm_eq (permRep_permMulL hσ₃ hw)]
      refine (hcl _).2 ⟨?_, ?_⟩
      · have e : (σ₃ * w')⁻¹ * g = w'⁻¹ * (σ₃⁻¹ * g) := by group
        rw [e]
        exact (genGroup R.m gD).mul_mem ((genGroup R.m gD).inv_mem hwH) hσg
      · have e : σ₃ * (w' * ((σ₃ * w')⁻¹ * g)) = g := by group
        rwa [e]

end GroupIso.Deg2.R4
