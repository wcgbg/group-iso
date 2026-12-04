import GroupIso.Deg2.R4.CoreGens
import GroupIso.Deg2.R4b.TransKernel
import GroupIso.Deg2.R4b.InstLin
import GroupIso.Deg2.R4b.MatsDefs
import GroupIso.Deg2.R4b.W5Main
import GroupIso.Deg2.R4b.W5PolyTime

/-!
# Steps L2 and L3: the classical instance of a core call and the return to the call

`quadratic:completion` (Steps L2 and L3 of `quadratic:completion`), `transport:quadratic-terminal` (proof of
`transport:quadratic-terminal`: "Hence projecting a witness and generators of the full source
stabilizer on `D̃` gives the complete transporter in `D`", and "Completeness and return to the
original group"), `rewrite:common-algorithm` (R4(c)–(d)) and `prelim:permutation-model` (straight-line programs evaluate any
additional action).

`GroupIso.Deg2.R4.classical_reduce` (`Deg2/R4b/Reduce.lean`) is proved here
(`classical_reduce_main`), with the recognition `GroupIso.W5R4.core_recognition`
(`Deg2/R4b/W5Recog.lean`, proved in wave 6 with the algorithm of `Deg2/W6R4/`), through:

* `classical_instance_mats` (Step L2; proved in wave 5 from `W5R4.core_recognition`, the
  expansion and the presentation being proved in `Deg2/R4b/W5*.lean`): from a classical core call
  `φ` whose kernel fixes `Q`, the instance of `prop:deg2-classical` (recognition of the classical
  factors with natural coordinates, expansion of the fixed spaces, the cover presented as a
  permutation group), the block-diagonal matrices on the factor modules of `φ` of the images of
  the instance generators, and the matrix `T` of the change of coordinates from the tensor module
  of `φ` to the expanded one (`InstMats`): the instance satisfies the conditions of validity other
  than the promises of `def:QTMT` and its translations (`W4R4.ClassicalPre`), the instance group
  maps onto the image `θ(G)` of the call on its factor modules by `μ`, `T` is injective, carries
  `N, P, x, y` to `N_I, P_I, x_I, y_I` and intertwines the action of each generator `g_k` with
  that of every element acting on the factor modules as `μ(g_k)`.

The rest is proved:

* `classical_instance_data` from `classical_instance_mats` (`instOf`, `instData_instOf`): the
  lifts of the listed matrices to the group of `φ` (`liftMat`, `Cited.sims71_membership`) and
  their translations, carried by `T`, as the translations of the instance (`InstData`).
* `classical_instance` (Step L2) from `classical_instance_data` (`instOK_of_data`): the promises
  of `def:QTMT` for the instance (`instData_promises`) and the correspondence of the transporters
  (`InstOK`: an element `h` of the instance group lies in its transporter exactly when
  `μ(h) = θ(g)` for some `g` in the transporter of the call; `W4R4.trans_iff`,
  `Deg2/R4b/InstLin.lean`, `transport:quadratic-terminal`), using `KerFree`.

The lifting part of Step L3:

* `backOf`: the witness and the stabilizer generators of a complete answer of the instance are
  lifted to the call by straight-line programs in the instance generators
  (`Cited.sims71_membership`) evaluated on the listed lifts (`liftEl`); generators of the kernel
  `K` of the action on the factor modules are added (`R4b.kerGens`), and the generating set is
  compressed (`Cited.sims71_succinctGens`).
* `back_abstract`: the group theory of the return (`transport:quadratic-terminal`: the transporter of the
  instance is the full preimage of that of `D`, as in `atrans_pullback`, and so is the
  transporter of the call, whose kernel `K` lies in every stabilizer, `tr_mul_ker`).
* `post_backOf`, `backOf_polyTime`, `classical_reduce_main`.
-/

namespace GroupIso.Deg2.W3R4

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.GroupIsoSec.ModAlg Matrix Turing.MultiTapeTM ComputableInPolyTime

/-! ### The specification of the sub-step -/

section Defs

variable (R : RootPar)

/-- **The specification of `classical_instance`** (Step L2 of `quadratic:completion`, `quadratic:step-classical`, and the proof of `transport:quadratic-terminal`). The output
`o = (I, ls)` of the call `φ` is a valid instance `I` of `prop:deg2-classical` and a list `ls` of
permutations of the points of `φ`, one for each generator of `I`, such that for every
representation `ρ` of `φ` there is a homomorphism `μ` from the group `H_I` of `I` to the target of
the action `θ` of `φ` on its factor modules with

* `θ(ls[k]) = μ(g_k)` for the generator `g_k` of `H_I` (the listed lifts, in the group `G` of `φ`);
* `μ(H_I) = θ(G)`;
* `h ∈ H_I` lies in the transporter of `I` exactly when `μ(h) = θ(g)` for some `g` in the
  transporter of `φ`. -/
structure InstOK (φ : CallSt) (o : ClassicalQTMTInst × List (List ℕ)) : Prop where
  valid : o.1.Valid
  len : o.2.length = o.1.qtmt.gens.length
  lifts : ∀ ρ, φ.1.RepOK (decFp R.p) ρ → ∃ μ : o.1.qtmt.H →* ActTgt R φ,
    (∀ (k : ℕ) (hk : k < o.1.qtmt.gens.length) (σ : Equiv.Perm (Fin o.1.qtmt.m))
        (hσ : PermRep o.1.qtmt.m o.1.qtmt.gens[k] σ),
      ∃ h : φ.1.H, PermRep φ.1.m (o.2.getD k []) h.1 ∧
        fullImage R φ ρ h = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩) ∧
    μ.range = (fullImage R φ ρ).range ∧
    ∀ ρI chI, o.1.qtmt.RepOK (decFp o.1.qtmt.field.p) ρI →
      o.1.qtmt.CocycleOK (decFp o.1.qtmt.field.p) ρI chI → ∀ h : o.1.qtmt.H,
        (h.1 ∈ o.1.qtmt.Trans (decFp o.1.qtmt.field.p) ρI chI ↔
          ∃ g : φ.1.H, g.1 ∈ tr φ φ.1.m ∧ fullImage R φ ρ g = μ h)

/-- **The specification of `classical_instance_data`** (Step L2 of `quadratic:completion`,
`quadratic:step-classical`, and the proof of `transport:quadratic-terminal`:
"Expanding bases of those fixed spaces leaves at most two natural, dual, or Frobenius-twisted
occurrences in each summand … the original numerator and denominator remain invariant linear
constraints in their joint direct sum"). The output `o = (I, ls, T)` of the call `φ` is an
instance `I` of `prop:deg2-classical` over `F_p` satisfying the conditions of
`ClassicalQTMTInst.Valid` other than the promises of `def:QTMT` (`W4R4.ClassicalPre`), a list
`ls` of permutations of the points of `φ`, one for each generator of `I`, and the matrix `T` of
the coordinate change from the tensor module `Z` of `φ` to the expanded tensor module `Z_I` of
`I`, such that for every representation `ρ` of `φ` there is a homomorphism `μ` from the group
`H_I` of `I` to the target of the action `θ` of `φ` on its factor modules with

* `θ(ls[k]) = μ(g_k)` for the generator `g_k` of `H_I` (the listed lifts, in the group `G` of `φ`);
* `μ(H_I) = θ(G)`;
* `T` injective, `T(N) = N_I`, `T(P) = P_I`, `T x ≡ x_I` and `T y ≡ y_I` modulo `P_I`;
* `L_I(g_k) T = T L(ls[k])` (the expanded module is the module of `φ` in new coordinates, with
  `H_I` acting through `μ`), and `c_I[k] ≡ T ĉ(ls[k])` modulo `P_I` (the translation of the
  lift). -/
structure InstData (φ : CallSt) (o : ClassicalQTMTInst × List (List ℕ) × FMat) : Prop where
  pre : W4R4.ClassicalPre o.1
  field_p : o.1.qtmt.field.p = R.p
  len : o.2.1.length = o.1.qtmt.gens.length
  lin : ∀ ρ, φ.1.RepOK (decFp R.p) ρ → ∃ μ : o.1.qtmt.H →* ActTgt R φ,
    (∀ (k : ℕ) (hk : k < o.1.qtmt.gens.length) (σ : Equiv.Perm (Fin o.1.qtmt.m))
        (hσ : PermRep o.1.qtmt.m o.1.qtmt.gens[k] σ),
      ∃ h : φ.1.H, PermRep φ.1.m (o.2.1.getD k []) h.1 ∧
        fullImage R φ ρ h = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩) ∧
    μ.range = (fullImage R φ ρ).range ∧
    Function.Injective (decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2).mulVec ∧
    o.1.qtmt.Nsp (decFp R.p) =
      (φ.1.Nsp (decFp R.p)).map (Matrix.toLin' (decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2)) ∧
    o.1.qtmt.Psp (decFp R.p) =
      (φ.1.Psp (decFp R.p)).map (Matrix.toLin' (decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2)) ∧
    decVec (decFp R.p) o.1.qtmt.D o.1.qtmt.x -
        decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 *ᵥ decVec (decFp R.p) φ.1.D φ.1.x ∈
      o.1.qtmt.Psp (decFp R.p) ∧
    decVec (decFp R.p) o.1.qtmt.D o.1.qtmt.y -
        decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 *ᵥ decVec (decFp R.p) φ.1.D φ.1.y ∈
      o.1.qtmt.Psp (decFp R.p) ∧
    (∀ ρI, o.1.qtmt.RepOK (decFp R.p) ρI → ∀ (k : ℕ) (hk : k < o.1.qtmt.gens.length)
        (σ : Equiv.Perm (Fin o.1.qtmt.m)) (hσ : PermRep o.1.qtmt.m o.1.qtmt.gens[k] σ)
        (h : φ.1.H), PermRep φ.1.m (o.2.1.getD k []) h.1 →
      o.1.qtmt.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ *
          decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 =
        decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 * φ.1.L ρ h) ∧
    ∀ ch, φ.1.CocycleOK (decFp R.p) ρ ch → ∀ (k : ℕ) (_ : k < o.1.qtmt.gens.length)
      (h : φ.1.H), PermRep φ.1.m (o.2.1.getD k []) h.1 →
      decVec (decFp R.p) o.1.qtmt.D (o.1.qtmt.c.getD k []) -
          decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 *ᵥ ch h ∈ o.1.qtmt.Psp (decFp R.p)

end Defs

/-! ### The return to the call (the lifting part of Step L3) -/

/-- **The lift of an element of the instance group** to the call: a straight-line program for `σ`
in the generators of the instance, evaluated on the listed lifts. -/
def liftEl (memb : PermGrp × List ℕ → Option SLP)
    (rec : CallSt → ClassicalQTMTInst × List (List ℕ)) (φ : CallSt) (σ : List ℕ) : List ℕ :=
  betaOf memb φ.1.m (rec φ).1.qtmt.m (rec φ).1.qtmt.gens (rec φ).2 σ

/-- **Step L3**: the complete answer of the call from a complete answer of the instance: the
lifted witness, and the lifted stabilizer generators with the kernel generators, compressed. -/
def backOf (rec : CallSt → ClassicalQTMTInst × List (List ℕ))
    (memb : PermGrp × List ℕ → Option SLP) (pws : PermGrp × List ℕ → ElemsOut)
    (sg : ℕ × List (List ℕ) → List ℕ) (x : CallSt × TransOut) : TransOut :=
  x.2.map fun wg => (liftEl memb rec x.1 wg.1,
    compress sg x.1.1.m (wg.2.map (liftEl memb rec x.1) ++ kerGens pws x.1.1))

/-! ### The group theory of the return -/

section Abstract

variable {m mI : ℕ} {G : Subgroup (Equiv.Perm (Fin m))} {T : Set (Equiv.Perm (Fin m))}
  {A : Type*} [Group A] (θ : G →* A)

/-- The source stabilizer `{g ∈ G : u g ∈ T}` of a point `u ∈ T` of a coset-closed set. -/
def stabOf (hTc : ∀ a b c, a ∈ T → b ∈ T → c ∈ T → a * b⁻¹ * c ∈ T) {u : G} (hu : u.1 ∈ T) :
    Subgroup G where
  carrier := {g | u.1 * g.1 ∈ T}
  one_mem' := by simpa using hu
  mul_mem' := by
    intro a b ha hb
    have := hTc _ _ _ ha hu hb
    simpa [mul_assoc] using this
  inv_mem' := by
    intro a ha
    have := hTc _ _ _ hu ha hu
    simpa [mul_assoc] using this

/-- **The return to the call** (`quadratic:completion`, `transport:quadratic-terminal`), for groups. Let `θ : G → A`,
`T` a coset-closed set stable under right multiplication by `ker θ` (the transporter of the
call; `KerFree`), `μ : H_I → A` with `μ(H_I) = θ(G)` and `T_I = μ⁻¹(θ(T))` (the transporter of
the instance), and lifts `L(σ) ∈ G` with `θ(L(σ)) = μ(σ)`. Then a complete answer `w ⟨gs⟩` for
`T_I` gives the complete answer `L(w) ⟨L(gs), ker θ⟩` for `T`. -/
theorem back_abstract (hTc : ∀ a b c, a ∈ T → b ∈ T → c ∈ T → a * b⁻¹ * c ∈ T)
    (hTk : ∀ g k : G, g.1 ∈ T → k ∈ θ.ker → (g * k).1 ∈ T)
    {HI : Subgroup (Equiv.Perm (Fin mI))} {TI : Set (Equiv.Perm (Fin mI))} (μ : HI →* A)
    (hμ : μ.range = θ.range) (hiff : ∀ h : HI, h.1 ∈ TI ↔ ∃ g : G, g.1 ∈ T ∧ θ g = μ h)
    {liftL : List ℕ → List ℕ}
    (hlift : ∀ (σl : List ℕ) (σ : Equiv.Perm (Fin mI)) (_ : PermRep mI σl σ) (hσH : σ ∈ HI),
      ∃ u : G, PermRep m (liftL σl) u.1 ∧ θ u = μ ⟨σ, hσH⟩)
    {kg : List (List ℕ)} (hkg : PermsOK m kg) (hkgG : genGroup m kg = θ.ker.map G.subtype)
    {sg : ℕ × List (List ℕ) → List ℕ} (hsg : SgOK sg) {out : TransOut}
    (hout : TransOutSpec HI TI out) :
    TransOutSpec G T (out.map fun wg => (liftL wg.1, compress sg m (wg.2.map liftL ++ kg))) ∧
      ∀ w gs, out.map (fun wg => (liftL wg.1, compress sg m (wg.2.map liftL ++ kg))) =
        some (w, gs) → gs.length ≤ m * m := by
  -- a point of `T` times a kernel element, and the lift of a point of `T_I`
  have hTk' : ∀ g u : G, g.1 ∈ T → θ g = θ u → u.1 ∈ T := by
    intro g u hg he
    have hk : g⁻¹ * u ∈ θ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
    have := hTk g (g⁻¹ * u) hg hk
    simpa using this
  have hpt : ∀ (h : HI) (u : G), h.1 ∈ TI → θ u = μ h → u.1 ∈ T := by
    intro h u hh hu
    obtain ⟨g, hg, hgh⟩ := (hiff h).1 hh
    exact hTk' g u hg (hgh.trans hu.symm)
  cases out with
  | none =>
    refine ⟨fun g hg hgT => ?_, fun w gs h => by cases h⟩
    have : θ ⟨g, hg⟩ ∈ μ.range := by rw [hμ]; exact ⟨_, rfl⟩
    obtain ⟨h, hh⟩ := this
    exact hout h.1 h.2 ((hiff h).2 ⟨⟨g, hg⟩, hgT, hh.symm⟩)
  | some wg =>
    obtain ⟨w, gs⟩ := wg
    obtain ⟨w', hw', hw'H, hw'T, gs', hgs', hgs'H, hcl⟩ := hout
    obtain ⟨uw, huw, hθuw⟩ := hlift w w' hw' hw'H
    have huwT : uw.1 ∈ T := hpt ⟨w', hw'H⟩ uw hw'T hθuw
    -- the lifts of the generators
    obtain ⟨us, hus1, hus2⟩ := forall₂_lift (F := liftL) (Q := fun l (u : G) => PermRep m l u.1)
      (T := fun (u : G) s' => ∃ hs : s' ∈ HI, θ u = μ ⟨s', hs⟩)
      (fun a b hab => by
        obtain ⟨u, hu1, hu2⟩ := hlift a b hab.1 hab.2
        exact ⟨u, hu1, hab.2, hu2⟩)
      (forall₂_and_mem_right hgs' hgs'H)
    set S := stabOf hTc huwT with hS
    set LL : Subgroup G := Subgroup.closure {u | u ∈ us} with hLL
    -- `⟨gs'⟩` as a subgroup of `H_I`
    set Y : Subgroup HI := Subgroup.closure {h | h.1 ∈ gs'} with hY
    have hYval : ∀ y : HI, y.1 ∈ Subgroup.closure {g | g ∈ gs'} → y ∈ Y := by
      intro y hy
      have e : Subgroup.closure {g | g ∈ gs'} = Y.map HI.subtype := by
        rw [hY, MonoidHom.map_closure]
        congr 1
        ext g
        simp only [Set.mem_ofPred_eq, Set.mem_image, Subgroup.coe_subtype]
        exact ⟨fun hg => ⟨⟨g, hgs'H g hg⟩, hg, rfl⟩, by rintro ⟨h, hh, rfl⟩; exact hh⟩
      rw [e] at hy
      obtain ⟨y', hy', hyy⟩ := hy
      rwa [Subtype.ext hyy] at hy'
    have hYθ : Y.map μ = LL.map θ := by
      rw [hY, hLL, MonoidHom.map_closure, MonoidHom.map_closure]
      congr 1
      ext a
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h, hh, rfl⟩
        obtain ⟨u, hu, hu'⟩ := forall₂_mem_right' hus2 hh
        obtain ⟨_, hθ⟩ := hu'
        exact ⟨u, hu, hθ⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨s', hs', hs'H, hθ⟩ := forall₂_mem_left' hus2 hu
        exact ⟨⟨s', hs'H⟩, hs', hθ.symm⟩
    have hLLS : LL ⊔ θ.ker = S := by
      apply le_antisymm
      · refine sup_le ?_ fun k hk => hTk uw k huwT hk
        rw [hLL, Subgroup.closure_le]
        intro u hu
        obtain ⟨s', hs', hs'H, hθ⟩ := forall₂_mem_left' hus2 hu
        have hs'cl : s' ∈ Subgroup.closure {g | g ∈ gs'} := Subgroup.subset_closure hs'
        have hws : w' * s' ∈ TI := ((hcl s').1 hs'cl).2
        have := hpt (⟨w', hw'H⟩ * ⟨s', hs'H⟩) (uw * u) hws (by rw [map_mul, map_mul, hθuw, hθ])
        exact this
      · intro g hg
        have hθg : θ g ∈ μ.range := by rw [hμ]; exact ⟨g, rfl⟩
        obtain ⟨y, hy⟩ := hθg
        have hwy : (⟨w', hw'H⟩ * y : HI).1 ∈ TI :=
          (hiff _).2 ⟨uw * g, hg, by rw [map_mul, map_mul, hθuw, hy]⟩
        have hyY : y ∈ Y := hYval y ((hcl y.1).2 ⟨y.2, hwy⟩)
        have hθgL : θ g ∈ LL.map θ := by rw [← hYθ, ← hy]; exact ⟨y, hyY, rfl⟩
        obtain ⟨l, hl, hlg⟩ := hθgL
        have hk : l⁻¹ * g ∈ θ.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hlg, inv_mul_cancel]
        have e : g = l * (l⁻¹ * g) := by group
        rw [e]
        exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right hk)
    -- the generating list
    have hrepL : List.Forall₂ (PermRep m) (gs.map liftL) (us.map Subtype.val) := by
      rw [List.forall₂_map_right_iff]; exact hus1
    have hok : PermsOK m (gs.map liftL ++ kg) := by
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · obtain ⟨σ, -, hσ⟩ := forall₂_mem_left' hrepL hl
        exact ⟨σ, hσ⟩
      · exact hkg l hl
    obtain ⟨hcsub, hcgen, hclen⟩ := compress_spec hsg hok
    set cg := compress sg m (gs.map liftL ++ kg) with hcg
    have hcok : PermsOK m cg := fun l hl => hok l (hcsub l hl)
    have hgen : genGroup m cg = S.map G.subtype := by
      rw [hcgen, genGroup_append, hkgG, ← closure_eq_genGroup hrepL, ← hLLS, Subgroup.map_sup]
      congr 1
      rw [hLL, MonoidHom.map_closure]
      congr 1
      ext σ
      simp
    refine ⟨⟨uw.1, huw, uw.2, huwT, cg.map (decPerm m), forall₂_decPerm hcok, ?_, ?_⟩,
      fun w'' gs'' h => ?_⟩
    · intro g hg
      have : g ∈ genGroup m cg := by
        rw [genGroup_eq_closure_decPerm hcok]; exact Subgroup.subset_closure hg
      rw [hgen] at this
      obtain ⟨g', -, rfl⟩ := this
      exact g'.2
    · intro h
      rw [← genGroup_eq_closure_decPerm hcok, hgen]
      constructor
      · rintro ⟨g, hg, rfl⟩
        exact ⟨g.2, hg⟩
      · rintro ⟨hG, hT⟩
        exact ⟨⟨h, hG⟩, hT, rfl⟩
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact hclen

end Abstract

/-! ### Correctness for a call -/

section Call

variable {R : RootPar} {φ : CallSt}

theorem fullImage_ker (hf : Pre φ R)
    (ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)) :
    (fullImage R φ ρ).ker = fullKer ρ := by
  ext h
  rw [mem_fullKer_iff hf, MonoidHom.mem_ker]
  constructor
  · intro h1 i
    by_cases hi : i < nmod φ
    · have := congrArg (fun y : ActTgt R φ =>
        ((y ⟨i, hi⟩ : (Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p))ˣ) :
          Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p))) h1
      simpa [fullImage] using this
    · exact matrix_subsingleton' (d_eq_zero_of_ge hi) _ _
  · intro h1
    funext i
    exact Units.ext (by simpa [fullImage] using h1 i)

variable {memb : PermGrp × List ℕ → Option SLP} {rec : CallSt → ClassicalQTMTInst × List (List ℕ)}

theorem exists_list_of_lt {β : Type*} {n : ℕ} {P : ℕ → β → Prop} (h : ∀ k < n, ∃ b, P k b) :
    ∃ l : List β, l.length = n ∧ ∀ k (hk : k < l.length), P k l[k] := by
  classical
  refine ⟨List.ofFn fun k : Fin n => Classical.choose (h k k.2), by simp, fun k hk => ?_⟩
  simp only [List.getElem_ofFn]
  exact Classical.choose_spec (h k (by simpa using hk))

/-- **The lift of an element of the instance group** (`quadratic:step-return`, `prelim:permutation-model`): for
`σ ∈ H_I`, `liftEl` lists an element `u` of the group of the call with `θ(u) = μ(σ)`. -/
theorem liftEl_spec (hmemb : MembOK' memb) (hI : InstOK R φ (rec φ))
    {ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)}
    {μ : (rec φ).1.qtmt.H →* ActTgt R φ}
    (hgen : ∀ (k : ℕ) (hk : k < (rec φ).1.qtmt.gens.length) (σ : Equiv.Perm (Fin (rec φ).1.qtmt.m))
        (hσ : PermRep (rec φ).1.qtmt.m (rec φ).1.qtmt.gens[k] σ),
      ∃ h : φ.1.H, PermRep φ.1.m ((rec φ).2.getD k []) h.1 ∧
        fullImage R φ ρ h = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩)
    (σl : List ℕ) (σ : Equiv.Perm (Fin (rec φ).1.qtmt.m))
    (hσ : PermRep (rec φ).1.qtmt.m σl σ) (hσH : σ ∈ (rec φ).1.qtmt.H) :
    ∃ u : φ.1.H, PermRep φ.1.m (liftEl memb rec φ σl) u.1 ∧ fullImage R φ ρ u = μ ⟨σ, hσH⟩ := by
  have hvI : (rec φ).1.qtmt.ValidOver (decFp (rec φ).1.qtmt.field.p) 2 := hI.valid.qtmt.2.2
  set gsI := hGens (rec φ).1.qtmt hvI with hgsI
  have hlenI : gsI.length = (rec φ).1.qtmt.gens.length := by simp [gsI, hGens]
  -- the lifts as elements of the group of the call
  have hex : ∀ k < (rec φ).1.qtmt.gens.length, ∃ h : φ.1.H,
      PermRep φ.1.m ((rec φ).2.getD k []) h.1 ∧
      ∀ hk' : k < gsI.length, fullImage R φ ρ h = μ (gsI[k]'hk') := by
    intro k hk
    obtain ⟨τ, hτ⟩ := hvI.perms _ (List.getElem_mem hk)
    obtain ⟨h, hh, hθ⟩ := hgen k hk τ hτ
    refine ⟨h, hh, fun hk' => ?_⟩
    rw [hθ]
    congr 1
    apply Subtype.ext
    simp [gsI, hGens, decPerm_eq hτ]
  obtain ⟨hsL, hlenL, hL⟩ := exists_list_of_lt hex
  have hrepL : List.Forall₂ (PermRep φ.1.m) (rec φ).2 (hsL.map φ.1.H.subtype) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hlenL, hI.len], fun k h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    have hk : k < hsL.length := by simpa using h2
    have := (hL k hk).1
    rwa [List.getD_eq_getElem _ _ h1] at this
  have hθμ : hsL.map (fullImage R φ ρ) = gsI.map μ := by
    refine List.ext_getElem (by simp [hlenL, hlenI]) fun k h1 h2 => ?_
    simp only [List.getElem_map]
    exact (hL k (by simpa using h1)).2 (by simpa using h2)
  have hΓ : (⟨(rec φ).1.qtmt.m, (rec φ).1.qtmt.gens⟩ : PermGrp).Valid := hvI.perms
  obtain ⟨P, hP, u, hu, hrep⟩ :=
    betaOf_slp (Γ := ⟨(rec φ).1.qtmt.m, (rec φ).1.qtmt.gens⟩) hmemb hΓ hσ hσH hrepL
  change P.eval ((rec φ).1.qtmt.gens.map (decPerm (rec φ).1.qtmt.m)) = [σ] at hP
  have hP' : P.eval (gsI.map (rec φ).1.qtmt.H.subtype) =
      [(rec φ).1.qtmt.H.subtype ⟨σ, hσH⟩] := by
    rw [hgsI, hGens_val hvI]; exact hP
  have hPI := eval_eq_of_map (rec φ).1.qtmt.H.subtype (rec φ).1.qtmt.H.subtype_injective hP'
  rw [SLP.eval_map, List.map_eq_singleton_iff] at hu
  obtain ⟨z, hz, hzu⟩ := hu
  refine ⟨z, ?_, ?_⟩
  · rw [show z.1 = u from hzu]; exact hrep
  · have e1 : P.eval (hsL.map (fullImage R φ ρ)) = [fullImage R φ ρ z] := by
      rw [SLP.eval_map, hz]; rfl
    have e2 : P.eval (gsI.map μ) = [μ ⟨σ, hσH⟩] := by
      rw [SLP.eval_map, hPI]; rfl
    rw [hθμ, e2] at e1
    exact (List.cons.inj e1).1.symm

/-- Right multiplication by an element acting trivially on the factor modules whose translation
lies in `P` preserves the transporter of an instance. -/
theorem trans_mul_ker {I : QTMTInst} (hp : I.field.p.Prime) {k0 : ℕ}
    (hv : I.ValidOver (decFp I.field.p) k0)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
    (hρ : I.RepOK (decFp I.field.p) ρ) {ch : I.H → Fin I.D → ZMod I.field.p}
    (hch : I.CocycleOK (decFp I.field.p) ρ ch) {g k : I.H}
    (hg : g.1 ∈ I.Trans (decFp I.field.p) ρ ch) (hk : ∀ i, ρ i k = 1)
    (hkP : ch k ∈ I.Psp (decFp I.field.p)) : (g * k).1 ∈ I.Trans (decFp I.field.p) ρ ch := by
  have := Fact.mk hp
  obtain ⟨g', hg'g, hg''⟩ := hg
  obtain rfl : g' = g := Subtype.ext hg'g
  refine ⟨g' * k, rfl, ?_⟩
  have hLk : I.L ρ k = 1 := by
    unfold QTMTInst.L
    rw [show (fun i => ρ i k) = fun _ => 1 from funext hk]
    exact shapeMat_one _
  refine mod_mul_of hch le_rfl (fun h => ?_) hg'' ?_
  · rintro _ ⟨v, hv', rfl⟩
    exact (hv.invariant ρ hρ h).2 ⟨v, hv', rfl⟩
  · rw [hLk, Matrix.one_mulVec, add_sub_cancel_left]
    exact hkP

/-- **The kernel of the action fixes the points of `Q`** (`KerFree`): the transporter of the call
is stable under right multiplication by the kernel of the action on the factor modules. -/
theorem tr_mul_ker (hf : Pre φ R) (hkf : KerFree R φ)
    {ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)}
    (hρ : φ.1.RepOK (decFp R.p) ρ) (g k : φ.1.H) (hg : g.1 ∈ tr φ φ.1.m)
    (hk : ∀ i, ρ i k = 1) : (g * k).1 ∈ tr φ φ.1.m := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := φ
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  have hv := hf.valid
  have := fact_prime hf
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have hg' : g.1 ∈ GroupIso.Deg2.Alg.tr _ R.m := hg
  rw [tr_eq_trans hf hρ hch] at hg'
  show (g * k).1 ∈ GroupIso.Deg2.Alg.tr _ R.m
  rw [tr_eq_trans hf hρ hch]
  exact trans_mul_ker hf.prime (pre_validM hf) hρ hch hg' hk (hkf ρ ch hρ hch k hk)

theorem tr_coset' (hf : Pre φ R) (a b c : Equiv.Perm (Fin φ.1.m)) (ha : a ∈ tr φ φ.1.m)
    (hb : b ∈ tr φ φ.1.m) (hc : c ∈ tr φ φ.1.m) : a * b⁻¹ * c ∈ tr φ φ.1.m := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := φ
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  exact tr_coset hf ha hb hc

theorem post_of_spec (hf : Pre φ R) {out : TransOut}
    (h1 : TransOutSpec φ.1.H (tr φ φ.1.m) out)
    (h2 : AnsOK R out) : Post φ R out := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := φ
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  exact ⟨h1, h2⟩

variable {pws : PermGrp × List ℕ → ElemsOut} {sg : ℕ × List (List ℕ) → List ℕ}

/-- **Step L3 is correct** (`quadratic:completion`, `transport:quadratic-terminal`): a complete answer of the instance
gives, through `backOf`, a complete answer of the call. -/
theorem post_backOf (hmemb : MembOK' memb) (hpws : PwsOK pws) (hsg : SgOK sg) (hB : R.Bounds)
    (hf : Pre φ R) (hkf : KerFree R φ) (hI : InstOK R φ (rec φ)) {out : TransOut}
    (hout : (rec φ).1.qtmt.SpecFp out) :
    Post φ R (backOf rec memb pws sg (φ, out)) := by
  have hvI := hI.valid.qtmt.2.2
  obtain ⟨ρI, hρI⟩ := hvI.rep
  obtain ⟨chI, hchI⟩ := hvI.cocycle ρI hρI
  have houtI := hout ρI hρI chI hchI
  obtain ⟨ρ0, hρ0⟩ := hf.valid.rep
  obtain ⟨μ, hgen, hμ, hiff⟩ := hI.lifts ρ0 hρ0
  obtain ⟨hkgOK, hkgG⟩ := kerGens_call hpws hf hρ0
  rw [← fullImage_ker hf ρ0] at hkgG
  have hTk : ∀ g k : φ.1.H, g.1 ∈ tr φ φ.1.m → k ∈ (fullImage R φ ρ0).ker →
      (g * k).1 ∈ tr φ φ.1.m := fun g k hg hk =>
    tr_mul_ker hf hkf hρ0 g k hg ((mem_fullKer_iff hf k).1 (by rwa [fullImage_ker hf ρ0] at hk))
  obtain ⟨hspec, hlen⟩ := back_abstract (fullImage R φ ρ0) (tr_coset' hf) hTk μ
    hμ (hiff ρI chI hρI hchI) (liftL := liftEl memb rec φ)
    (fun σl σ hσ hσH => liftEl_spec hmemb hI hgen σl σ hσ hσH) hkgOK hkgG hsg houtI
  refine post_of_spec hf hspec fun w gs h => ?_
  have := hlen w gs h
  rw [hf.m_eq] at this
  exact this.trans (Nat.mul_le_mul hB.m_le hB.m_le)

end Call

/-! ### Step L2 from the coordinate change -/

section Glue

variable {R : RootPar} {φ : CallSt}

/-- Membership in the transporter of a call, for a representation and translation lift. -/
theorem mem_tr_iff (hf : Pre φ R)
    {ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)}
    (hρ : φ.1.RepOK (decFp R.p) ρ) {ch : φ.1.H → Fin φ.1.D → ZMod R.p}
    (hch : φ.1.CocycleOK (decFp R.p) ρ ch) (σ : Equiv.Perm (Fin φ.1.m)) :
    σ ∈ tr φ φ.1.m ↔ σ ∈ φ.1.Trans (decFp R.p) ρ ch := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := φ
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  have := fact_prime hf
  show σ ∈ GroupIso.Deg2.Alg.tr _ R.m ↔ _
  rw [tr_eq_trans hf hρ hch]
  rfl

/-- The linear action of a call factors through its action on the factor modules. -/
theorem L_congr (hf : Pre φ R)
    {ρ : (i : ℕ) → φ.1.H →* Matrix (Fin (φ.1.d i)) (Fin (φ.1.d i)) (ZMod R.p)} {g g' : φ.1.H}
    (he : fullImage R φ ρ g = fullImage R φ ρ g') : φ.1.L ρ g = φ.1.L ρ g' := by
  have hk : g⁻¹ * g' ∈ (fullImage R φ ρ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  rw [fullImage_ker hf ρ, mem_fullKer_iff hf] at hk
  have hρ : ∀ i, ρ i g = ρ i g' := fun i => by
    conv_rhs => rw [← mul_inv_cancel_left g g']
    rw [map_mul (ρ i) g, hk i, mul_one]
  unfold QTMTInst.L
  rw [show (fun i => ρ i g) = fun i => ρ i g' from funext hρ]

variable {o : ClassicalQTMTInst × List (List ℕ) × FMat}

/-- **The promises of `def:QTMT` for the classical instance** (`transport:quadratic-terminal`: "Symmetry
conditions, field balancing, and the original numerator and denominator remain invariant linear
constraints in their joint direct sum"): from the coordinate change, `P_I ≤ N_I` are invariant,
the translations of the lifts give a cocycle, and the points lie in `N_I`. -/
theorem instData_promises (hf : Pre φ R) (hkf : KerFree R φ) (hd : InstData R φ o) (q : ℕ)
    (hq : q = R.p) :
    o.1.qtmt.Psp (decFp q) ≤ o.1.qtmt.Nsp (decFp q) ∧
    (∀ ρI, o.1.qtmt.RepOK (decFp q) ρI → ∀ g,
      (o.1.qtmt.Nsp (decFp q)).map (Matrix.toLin' (o.1.qtmt.L ρI g)) ≤
          o.1.qtmt.Nsp (decFp q) ∧
        (o.1.qtmt.Psp (decFp q)).map (Matrix.toLin' (o.1.qtmt.L ρI g)) ≤
          o.1.qtmt.Psp (decFp q)) ∧
    (∀ ρI, o.1.qtmt.RepOK (decFp q) ρI → ∃ ch, o.1.qtmt.CocycleOK (decFp q) ρI ch) ∧
    decVec (decFp q) o.1.qtmt.D o.1.qtmt.x ∈ o.1.qtmt.Nsp (decFp q) ∧
    decVec (decFp q) o.1.qtmt.D o.1.qtmt.y ∈ o.1.qtmt.Nsp (decFp q) := by
  subst hq
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hJ : φ.1.field.p = R.p := by rw [hf.field]; rfl
  have hI := hd.field_p
  obtain ⟨ρ, hρ⟩ := hf.valid.rep
  obtain ⟨ch, hch⟩ := hf.valid.cocycle ρ hρ
  obtain ⟨μ, hlift, hrange, -, hN, hP, hx, hy, hint, hcoc⟩ := hd.lin ρ hρ
  set T := decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 with hTdef
  set θ := fullImage R φ ρ with hθ
  have hθL : ∀ g g', θ g = θ g' → φ.1.L ρ g = φ.1.L ρ g' := fun g g' he => L_congr hf he
  have hμθ : μ.range ≤ θ.range := hrange.le
  have hJN : ∀ g, ∀ v ∈ φ.1.Nsp (decFp R.p), φ.1.L ρ g *ᵥ v ∈ φ.1.Nsp (decFp R.p) :=
    fun g v hv => (hf.valid.invariant ρ hρ g).1
      (Submodule.mem_map.2 ⟨v, hv, by rw [Matrix.toLin'_apply]⟩)
  have hJP : ∀ g, ∀ v ∈ φ.1.Psp (decFp R.p), φ.1.L ρ g *ᵥ v ∈ φ.1.Psp (decFp R.p) :=
    fun g v hv => (hf.valid.invariant ρ hρ g).2
      (Submodule.mem_map.2 ⟨v, hv, by rw [Matrix.toLin'_apply]⟩)
  have hθch : ∀ k, θ k = 1 → ch k ∈ φ.1.Psp (decFp R.p) := fun k hk =>
    hkf ρ ch hρ hch k ((mem_fullKer_iff hf k).1 (by rw [← fullImage_ker hf ρ]; exact hk))
  have hgen : ∀ ρI, o.1.qtmt.RepOK (decFp R.p) ρI → ∀ (k : ℕ) (hk : k < o.1.qtmt.gens.length)
      (σ : Equiv.Perm (Fin o.1.qtmt.m)) (hσ : PermRep o.1.qtmt.m o.1.qtmt.gens[k] σ),
      ∃ g : φ.1.H, θ g = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ ∧
        o.1.qtmt.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ * T =
          T * φ.1.L ρ g ∧
        decVec (decFp R.p) o.1.qtmt.D (o.1.qtmt.c.getD k []) - T *ᵥ ch g ∈
          o.1.qtmt.Psp (decFp R.p) := fun ρI hρI k hk σ hσ => by
    obtain ⟨h, hh, he⟩ := hlift k hk σ hσ
    exact ⟨h, he, hint ρI hρI k hk σ hσ h hh, hcoc ch hch k hk h hh⟩
  have hgen' : ∀ ρI, o.1.qtmt.RepOK (decFp R.p) ρI → ∀ (k : ℕ) (hk : k < o.1.qtmt.gens.length)
      (σ : Equiv.Perm (Fin o.1.qtmt.m)) (hσ : PermRep o.1.qtmt.m o.1.qtmt.gens[k] σ),
      ∃ g : φ.1.H, θ g = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ ∧
        o.1.qtmt.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ * T =
          T * φ.1.L ρ g := fun ρI hρI k hk σ hσ =>
    (hgen ρI hρI k hk σ hσ).imp fun _ h => ⟨h.1, h.2.1⟩
  have hPN : o.1.qtmt.Psp (decFp R.p) ≤ o.1.qtmt.Nsp (decFp R.p) := by
    rw [hN, hP]; exact Submodule.map_mono hf.valid.P_le_N
  have hmemN : ∀ {v w}, v ∈ φ.1.Nsp (decFp R.p) → w - T *ᵥ v ∈ o.1.qtmt.Psp (decFp R.p) →
      w ∈ o.1.qtmt.Nsp (decFp R.p) := fun {v w} hv hw => by
    have h1 : T *ᵥ v ∈ o.1.qtmt.Nsp (decFp R.p) := by
      rw [hN]; exact Submodule.mem_map.2 ⟨v, hv, by rw [Matrix.toLin'_apply]⟩
    rw [show w = (w - T *ᵥ v) + T *ᵥ v by abel]
    exact (o.1.qtmt.Nsp (decFp R.p)).add_mem (hPN hw) h1
  refine ⟨hPN, fun ρI hρI g => ⟨?_, ?_⟩, fun ρI hρI =>
    ⟨_, W4R4.cocycleOK_I hJ hI θ μ T hθL hμθ hch hJP hθch hN hP (hgen ρI hρI)⟩,
    hmemN hf.valid.x_mem hx, hmemN hf.valid.y_mem hy⟩
  · rw [hN]; exact W4R4.map_invariant hJ hI θ μ T hθL hμθ (hgen' ρI hρI) hJN g
  · rw [hP]; exact W4R4.map_invariant hJ hI θ μ T hθL hμθ (hgen' ρI hρI) hJP g

/-- **Step L2 from the coordinate change** (`transport:quadratic-terminal`): the output of
`classical_instance_data` gives a valid instance with lifts satisfying `InstOK`. Its validity is
`W4R4.ClassicalPre` with the promises of `instData_promises`; the transporter of the instance is
the full preimage of that of the call (`W4R4.trans_iff`, `transport:quadratic-terminal`), because the
kernel of the action of the call on its factor modules translates into `P` (`KerFree`). -/
theorem instOK_of_data (hf : Pre φ R) (hkf : KerFree R φ) (hd : InstData R φ o) :
    InstOK R φ (o.1, o.2.1) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hJ : φ.1.field.p = R.p := by rw [hf.field]; rfl
  have hI := hd.field_p
  have hval : o.1.Valid := by
    obtain ⟨hPN, hinv, hcocI, hxN, hyN⟩ := instData_promises hf hkf hd _ hI
    exact W4R4.valid_of_pre hd.pre hPN hinv hcocI hxN hyN
  refine ⟨hval, hd.len, fun ρ hρ => ?_⟩
  obtain ⟨μ, hlift, hrange, hT, hN, hP, hx, hy, hint, hcoc⟩ := hd.lin ρ hρ
  refine ⟨μ, hlift, hrange, ?_⟩
  have hvI : o.1.qtmt.ValidOver (decFp R.p) 2 := hI ▸ hval.qtmt.2.2
  obtain ⟨ch, hch⟩ := hf.valid.cocycle ρ hρ
  set T := decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 with hTdef
  set θ := fullImage R φ ρ with hθ
  have hθL : ∀ g g', θ g = θ g' → φ.1.L ρ g = φ.1.L ρ g' := fun g g' he => L_congr hf he
  have hJP : ∀ g, ∀ v ∈ φ.1.Psp (decFp R.p), φ.1.L ρ g *ᵥ v ∈ φ.1.Psp (decFp R.p) :=
    fun g v hv => (hf.valid.invariant ρ hρ g).2
      (Submodule.mem_map.2 ⟨v, hv, by rw [Matrix.toLin'_apply]⟩)
  have hθch : ∀ k, θ k = 1 → ch k ∈ φ.1.Psp (decFp R.p) := fun k hk =>
    hkf ρ ch hρ hch k ((mem_fullKer_iff hf k).1 (by rw [← fullImage_ker hf ρ]; exact hk))
  have main : ∀ q, q = R.p → ∀ ρI chI', o.1.qtmt.RepOK (decFp q) ρI →
      o.1.qtmt.CocycleOK (decFp q) ρI chI' → ∀ h : o.1.qtmt.H,
        (h.1 ∈ o.1.qtmt.Trans (decFp q) ρI chI' ↔
          ∃ g : φ.1.H, g.1 ∈ tr φ φ.1.m ∧ θ g = μ h) := by
    rintro q rfl ρI chI' hρI hchI' h
    have hgen : ∀ (k : ℕ) (hk : k < o.1.qtmt.gens.length)
        (σ : Equiv.Perm (Fin o.1.qtmt.m)) (hσ : PermRep o.1.qtmt.m o.1.qtmt.gens[k] σ),
        ∃ g : φ.1.H, θ g = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ ∧
          o.1.qtmt.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ * T =
            T * φ.1.L ρ g ∧
          decVec (decFp R.p) o.1.qtmt.D (o.1.qtmt.c.getD k []) - T *ᵥ ch g ∈
            o.1.qtmt.Psp (decFp R.p) := fun k hk σ hσ => by
      obtain ⟨g, hg, he⟩ := hlift k hk σ hσ
      exact ⟨g, he, hint ρI hρI k hk σ hσ g hg, hcoc ch hch k hk g hg⟩
    rw [W4R4.trans_iff hJ hI θ μ T hvI hρI hchI' hθL hrange.le hch hJP hθch hT hN hP hx hy hgen h]
    simp only [mem_tr_iff hf hρ hch]
  exact main _ hI

end Glue

/-! ### Polynomial time -/

section PolyTime

theorem cqtmt_polyTime : ComputableInPolyTime (fun I : ClassicalQTMTInst => I.qtmt)
    ClassicalQTMTInst.enc QTMTInst.enc :=
  (fst _ _).comp (of_eq fun _ => rfl : ComputableInPolyTime ClassicalQTMTInst.equivTuple
    ClassicalQTMTInst.enc (encPair QTMTInst.enc (encPair CentralProductPres.enc
      (encPair (encList (encPair encUnary encBool))
        (encList (encPair encUnary QTMTInst.encFMat))))))

variable {rec : CallSt → ClassicalQTMTInst × List (List ℕ)} {memb : PermGrp × List ℕ → Option SLP}
  {pws : PermGrp × List ℕ → ElemsOut} {sg : ℕ × List (List ℕ) → List ℕ}
  (hrecPT : ComputableInPolyTime rec encCallSt (encPair ClassicalQTMTInst.enc encPermLs))
  (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
  (hpwsPT : ComputableInPolyTime pws (encPair PermGrp.enc (encList encUnary)) encElemsOut)
  (hsgPT : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary))

include hrecPT hmembPT in
theorem liftEl_polyTime : ComputableInPolyTime (fun q : CallSt × List ℕ => liftEl memb rec q.1 q.2)
    (encPair encCallSt encPermL) encPermL := by
  have hr : ComputableInPolyTime (fun q : CallSt × List ℕ => rec q.1) (encPair encCallSt encPermL)
      (encPair ClassicalQTMTInst.enc encPermLs) := hrecPT.comp (fst _ _)
  have hI : ComputableInPolyTime (fun q : CallSt × List ℕ => (rec q.1).1.qtmt)
      (encPair encCallSt encPermL) QTMTInst.enc := cqtmt_polyTime.comp ((fst _ _).comp hr)
  have hargs : ComputableInPolyTime (fun q : CallSt × List ℕ =>
      (q.1.1.m, (rec q.1).1.qtmt.m, (rec q.1).1.qtmt.gens, (rec q.1).2, q.2))
      (encPair encCallSt encPermL) encBP :=
    (qm_polyTime.comp ((fst _ _).comp (fst _ _))).prod ((qm_polyTime.comp hI).prod
      ((qgens_polyTime.comp hI).prod (((snd _ _).comp hr).prod (snd _ _))))
  exact (betaOf_polyTime hmembPT).comp (g := fun q : CallSt × List ℕ =>
    (q.1.1.m, (rec q.1).1.qtmt.m, (rec q.1).1.qtmt.gens, (rec q.1).2, q.2)) hargs

include hrecPT hmembPT hpwsPT hsgPT in
/-- **Step L3 is computable in polynomial time.** -/
theorem backOf_polyTime : ComputableInPolyTime (backOf rec memb pws sg)
    (encPair encCallSt QTMTInst.encOut) QTMTInst.encOut := by
  set E := encPair (encPair encCallSt QTMTInst.encOut) (encPair encPermL encPermLs)
  have hL := liftEl_polyTime hrecPT hmembPT
  have hφ : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      q.1.1) E encCallSt := (fst _ _).comp (fst _ _)
  have hw : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      liftEl memb rec q.1.1 q.2.1) E encPermL :=
    hL.comp (g := fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) => (q.1.1, q.2.1))
      (hφ.prod ((fst _ _).comp (snd _ _)))
  have hgs : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      q.2.2.map (liftEl memb rec q.1.1)) E encPermLs := by
    refine mapWithInput (f := fun (q : (CallSt × TransOut) × (List ℕ × List (List ℕ)))
      (g : List ℕ) => liftEl memb rec q.1.1 g) ((snd _ _).comp (snd _ _)) ?_
    exact hL.comp (g := fun r : ((CallSt × TransOut) × (List ℕ × List (List ℕ))) × List ℕ =>
      (r.1.1.1, r.2)) ((hφ.comp (fst _ _)).prod (snd _ _))
  have hk : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      kerGens pws q.1.1.1) E encPermLs :=
    (kerGens_polyTime hpwsPT).comp ((fst _ _).comp hφ)
  have hall : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      q.2.2.map (liftEl memb rec q.1.1) ++ kerGens pws q.1.1.1) E encPermLs :=
    (listAppend encPermL).comp (hgs.prod hk)
  have hc : ComputableInPolyTime (fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      compress sg q.1.1.1.m (q.2.2.map (liftEl memb rec q.1.1) ++ kerGens pws q.1.1.1)) E
      encPermLs :=
    (compress_polyTime hsgPT).comp (g := fun q : (CallSt × TransOut) × (List ℕ × List (List ℕ)) =>
      (q.1.1.1.m, q.2.2.map (liftEl memb rec q.1.1) ++ kerGens pws q.1.1.1))
      ((qm_polyTime.comp ((fst _ _).comp hφ)).prod hall)
  unfold backOf
  exact optionMapWithInput (value := fun x : CallSt × TransOut => x.2)
    (f := fun (x : CallSt × TransOut) (wg : List ℕ × List (List ℕ)) =>
      (liftEl memb rec x.1 wg.1,
        compress sg x.1.1.m (wg.2.map (liftEl memb rec x.1) ++ kerGens pws x.1.1)))
    (snd _ _) (hw.prod hc)

end PolyTime

/-! ### The lifts and translations of Step L2 -/

section Mats

/-- The product of an `r × n` matrix and a vector of length `n`, over `F_p`, in normal form. -/
def matVecR (p r n : ℕ) (A : FMat) (v : FVec) : FVec :=
  (List.range r).map fun i => [FpA.dotP p n (A.getD i []) v]

theorem decVec_matVecR {p : ℕ} [Fact p.Prime] (r n : ℕ) (A : FMat) (v : FVec) :
    decVec (decFp p) r (matVecR p r n A v) = decMat (decFp p) r n A *ᵥ decVec (decFp p) n v := by
  funext i
  simp only [decVec, matVecR, Matrix.mulVec, dotProduct]
  rw [FpA.getD_map_range _ _ i.2, FpA.decFp_singleton, FpA.cast_dotP]
  rfl

theorem wf_matVecR {p : ℕ} (hp : 0 < p) (r n : ℕ) (A : FMat) (v : FVec) :
    WellFormedVec p 1 r (matVecR p r n A v) := by
  refine ⟨by simp [matVecR], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact dotP_lt hp _ _ _⟩

theorem matVecR_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat × FVec => matVecR x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair QTMTInst.encFMat
      QTMTInst.encFVec)))) QTMTInst.encFVec := by
  unfold matVecR; polytime

/-- The instance with its listed translations replaced. -/
def withC (I : ClassicalQTMTInst) (cs : List FVec) : ClassicalQTMTInst :=
  { I with qtmt := { I.qtmt with c := cs } }

/-- **The lifts and translations of Step L2** (`quadratic:step-classical` and the "translations from
lifts" of R4(c), `rewrite:step-local`): from the instance, the block-diagonal matrices on the
factor modules of `φ` of the images of its generators, and the coordinate change `T`, the lifts
`ls` of these matrices to the group of `φ` (`liftMat`, constructive membership in the action on
the vectors) and the translations `T ĉ(ls[k])` of the lifts (`elemData`, by their membership
programs), which replace the listed translations of the instance. -/
def instOf (memb : PermGrp × List ℕ → Option SLP) (φ : CallSt)
    (o : ClassicalQTMTInst × List FMat × FMat) : ClassicalQTMTInst × List (List ℕ) × FMat :=
  (withC o.1 ((o.2.1.map (liftMat memb φ.1)).map fun l =>
      matVecR φ.1.field.p o.1.qtmt.x.length φ.1.x.length o.2.2 (elemData memb φ.1 l).2.2),
    o.2.1.map (liftMat memb φ.1), o.2.2)

variable {R : RootPar} {φ : CallSt}

/-- **The lifts and translations of Step L2 are correct**: `instOf` turns an output of
`classical_instance_mats` into an output of `classical_instance_data`. The lifts are those of
`liftMat_call`; the translation of a lift is read off from its membership program
(`Alg2.elemData_rel`) and carried by `T` into `P_I`-classes. -/
theorem instData_instOf {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
    (hf : Pre φ R) {o : ClassicalQTMTInst × List FMat × FMat} (hm : InstMats R φ o) :
    InstData R φ (instOf memb φ o) := by
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hJ : φ.1.field.p = R.p := by rw [hf.field]; rfl
  have hpre := hm.pre
  have hdeg : o.1.qtmt.field.deg = 1 := by rw [hpre.field]; rfl
  have hxI : o.1.qtmt.x.length = o.1.qtmt.D :=
    (hpre.vecs_wf o.1.qtmt.x (by simp)).1
  have hxJ : φ.1.x.length = φ.1.D :=
    (hf.valid.vecs_wf φ.1.x (by simp)).1
  set ls := o.2.1.map (liftMat memb φ.1) with hls
  set T := decMat (decFp R.p) o.1.qtmt.D φ.1.D o.2.2 with hTdef
  set cs := ls.map fun l =>
    matVecR φ.1.field.p o.1.qtmt.x.length φ.1.x.length o.2.2 (elemData memb φ.1 l).2.2 with hcs
  have hinst : instOf memb φ o = (withC o.1 cs, ls, o.2.2) := rfl
  rw [hinst]
  -- the new translations are well formed
  have hcs_wf : ∀ v ∈ cs, WellFormedVec o.1.qtmt.field.p o.1.qtmt.field.deg o.1.qtmt.D v := by
    intro v hv
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hv
    rw [hdeg, ← hxI, hm.field_p.trans hJ.symm]
    exact wf_matVecR (hJ ▸ hf.prime.pos) _ _ _ _
  refine ⟨?_, hm.field_p, by simp [ls, hm.len]; rfl, fun ρ hρ => ?_⟩
  · -- the conditions of validity other than the promises
    refine { hpre with vecs_wf := fun v hv => ?_ }
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with ((hv | hv) | hv) | hv | hv
    · exact hpre.vecs_wf v (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hv)))
    · exact hpre.vecs_wf v (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ hv)))
    · exact hcs_wf v hv
    · exact hpre.vecs_wf v (List.mem_append_right _ (List.mem_cons.2 (Or.inl hv)))
    · exact hpre.vecs_wf v (List.mem_append_right _
        (List.mem_cons.2 (Or.inr (List.mem_singleton.2 hv))))
  obtain ⟨μ, hX, hrange, hT, hN, hP, hx, hy, hint⟩ := hm.lin ρ hρ
  -- the lifts
  have hlift : ∀ (k : ℕ) (hk : k < o.1.qtmt.gens.length) (σ : Equiv.Perm (Fin o.1.qtmt.m))
      (hσ : PermRep o.1.qtmt.m o.1.qtmt.gens[k] σ),
      ∃ h : φ.1.H, PermRep φ.1.m (ls.getD k []) h.1 ∧
        fullImage R φ ρ h = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ := by
    intro k hk σ hσ
    obtain ⟨h₀, hh₀⟩ := hrange.le ⟨⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩, rfl⟩
    have hX' : decMat (decFp R.p) (dimSum φ.1.dims) (dimSum φ.1.dims) (o.2.1.getD k []) =
        bdMat R.p φ.1 (fun i => ρ i h₀) := by
      rw [hX k hk σ hσ, ← hh₀, actFam_fullImage]
    obtain ⟨h, hrep, hρh⟩ := liftMat_call hmemb hf hρ hX'
    have hk' : k < o.2.1.length := hm.len ▸ hk
    refine ⟨h, ?_, (fullImage_congr hρh).trans hh₀⟩
    rw [hls, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
      ← List.getD_eq_getElem _ [] hk']
    exact hrep
  refine ⟨μ, hlift, hrange, hT, hN, hP, hx, hy, ?_, ?_⟩
  · intro ρI hρI k hk σ hσ h hh
    obtain ⟨h', hh', he⟩ := hlift k hk σ hσ
    obtain rfl : h = h' := Subtype.ext (hh.unique hh')
    exact hint ρI hρI k hk σ hσ h he
  · intro ch hch k hk h hh
    have hk' : k < ls.length := by
      have hk0 : k < o.1.qtmt.gens.length := hk
      simpa [ls, hm.len] using hk0
    have hv := hf.valid
    obtain ⟨g, hg, hrel⟩ := elemData_rel hv hJ hρ hch hmemb hh h.2
    obtain rfl : g = h := Subtype.ext hg
    have hc : cs.getD k [] =
        matVecR φ.1.field.p o.1.qtmt.x.length φ.1.x.length o.2.2
          (elemData memb φ.1 (ls.getD k [])).2.2 := by
      rw [hcs, List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map,
        ← List.getD_eq_getElem _ [] hk']
    show decVec (decFp R.p) o.1.qtmt.D (cs.getD k []) - T *ᵥ ch g ∈ o.1.qtmt.Psp (decFp R.p)
    rw [hc, hJ, hxI, hxJ, decVec_matVecR, ← Matrix.mulVec_sub, hP]
    exact Submodule.mem_map.2 ⟨_, hrel.2.2, by rw [Matrix.toLin'_apply]⟩

end Mats

/-! ### Polynomial time of the lifts and translations -/

section MatsPolyTime

/-- The tuple of an instance with its translations replaced. -/
def setCT (t : QTMTInst.Tuple) (cs : List FVec) : QTMTInst.Tuple :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1,
    cs, t.2.2.2.2.2.2.2.2.2)

theorem withC_eq (I : ClassicalQTMTInst) (cs : List FVec) :
    withC I cs = ClassicalQTMTInst.equivTuple.symm
      (QTMTInst.equivTuple.symm (setCT (QTMTInst.equivTuple I.qtmt) cs), I.cp, I.factorOf,
        I.coords) := by
  rcases I with ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, budget⟩, cp, fo, co⟩
  simp [withC, setCT, QTMTInst.equivTuple, ClassicalQTMTInst.equivTuple, Function.comp_def]

/-- The encoding of the tuple form of classical instances. -/
noncomputable abbrev encCT : QTMTInst × CentralProductPres × List (ℕ × Bool) × List (ℕ × FMat) ↪
    List Bool :=
  encPair QTMTInst.enc (encPair CentralProductPres.enc (encPair
    (encList (encPair encUnary encBool)) (encList (encPair encUnary QTMTInst.encFMat))))

theorem withC_polyTime : ComputableInPolyTime (fun z : ClassicalQTMTInst × List FVec => withC z.1 z.2)
    (encPair ClassicalQTMTInst.enc (encList QTMTInst.encFVec)) ClassicalQTMTInst.enc := by
  have hT : ComputableInPolyTime ClassicalQTMTInst.equivTuple ClassicalQTMTInst.enc encCT :=
    of_eq fun _ => rfl
  have hS : ComputableInPolyTime ClassicalQTMTInst.equivTuple.symm encCT ClassicalQTMTInst.enc :=
    of_eq fun t => by simp only [ClassicalQTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hQS : ComputableInPolyTime QTMTInst.equivTuple.symm encQT QTMTInst.enc :=
    of_eq fun t => by simp only [QTMTInst.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have hset : ComputableInPolyTime (fun z : QTMTInst.Tuple × List FVec => setCT z.1 z.2)
      (encPair encQT (encList QTMTInst.encFVec)) encQT := by
    unfold setCT; polytime
  have hz : ComputableInPolyTime (fun z : ClassicalQTMTInst × List FVec =>
      ClassicalQTMTInst.equivTuple z.1) (encPair ClassicalQTMTInst.enc (encList QTMTInst.encFVec))
      encCT := hT.comp (fst _ _)
  have hq : ComputableInPolyTime (fun z : ClassicalQTMTInst × List FVec =>
      QTMTInst.equivTuple.symm (setCT (QTMTInst.equivTuple z.1.qtmt) z.2))
      (encPair ClassicalQTMTInst.enc (encList QTMTInst.encFVec)) QTMTInst.enc :=
    hQS.comp (hset.comp (g := fun z : ClassicalQTMTInst × List FVec =>
      (QTMTInst.equivTuple z.1.qtmt, z.2))
      ((tuple_polyTime.comp ((fst _ _).comp hz)).prod (snd _ _)))
  have e : (fun z : ClassicalQTMTInst × List FVec => withC z.1 z.2) = fun z =>
      ClassicalQTMTInst.equivTuple.symm
        (QTMTInst.equivTuple.symm (setCT (QTMTInst.equivTuple z.1.qtmt) z.2),
          (ClassicalQTMTInst.equivTuple z.1).2) := by
    funext z; rw [withC_eq]; rfl
  rw [e]
  exact hS.comp (g := fun z : ClassicalQTMTInst × List FVec =>
    (QTMTInst.equivTuple.symm (setCT (QTMTInst.equivTuple z.1.qtmt) z.2),
      (ClassicalQTMTInst.equivTuple z.1).2)) (hq.prod ((snd _ _).comp hz))

theorem qp_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.field.p) QTMTInst.enc
    encUnary := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime (fun I : QTMTInst => (QTMTInst.equivTuple I).1.1)
    QTMTInst.enc encUnary by polytime)

theorem qxlen_polyTime : ComputableInPolyTime (fun I : QTMTInst => I.x.length) QTMTInst.enc
    encUnary := by
  have h := tuple_polyTime
  exact (show ComputableInPolyTime
    (fun I : QTMTInst => (QTMTInst.equivTuple I).2.2.2.2.2.2.2.2.2.1.length)
    QTMTInst.enc encUnary by polytime)

theorem instOf_polyTime {memb : PermGrp × List ℕ → Option SLP}
    (hmembPT : ComputableInPolyTime memb (encPair PermGrp.enc encPermL) (encOption SLP.enc))
    {rec : CallSt → ClassicalQTMTInst × List FMat × FMat}
    (hrecPT : ComputableInPolyTime rec encCallSt
      (encPair ClassicalQTMTInst.enc (encPair (encList QTMTInst.encFMat) QTMTInst.encFMat))) :
    ComputableInPolyTime (fun φ => instOf memb φ (rec φ)) encCallSt
      (encPair ClassicalQTMTInst.enc (encPair encPermLs QTMTInst.encFMat)) := by
  have hI : ComputableInPolyTime (fun φ : CallSt => (rec φ).1) encCallSt ClassicalQTMTInst.enc :=
    (fst _ _).comp hrecPT
  have hX : ComputableInPolyTime (fun φ : CallSt => (rec φ).2.1) encCallSt
      (encList QTMTInst.encFMat) := (fst _ _).comp ((snd _ _).comp hrecPT)
  have hT : ComputableInPolyTime (fun φ : CallSt => (rec φ).2.2) encCallSt QTMTInst.encFMat :=
    (snd _ _).comp ((snd _ _).comp hrecPT)
  have hq : ComputableInPolyTime (fun φ : CallSt => φ.1) encCallSt QTMTInst.enc := fst _ _
  have hls : ComputableInPolyTime (fun φ : CallSt => (rec φ).2.1.map (liftMat memb φ.1))
      encCallSt encPermLs :=
    mapWithInput (f := fun (φ : CallSt) (X : FMat) => liftMat memb φ.1 X) hX
      ((liftMat_polyTime hmembPT).comp (g := fun r : CallSt × FMat => (r.1.1, r.2))
        ((hq.comp (fst _ _)).prod (snd _ _)))
  have hcs : ComputableInPolyTime (fun φ : CallSt => ((rec φ).2.1.map (liftMat memb φ.1)).map
      fun l => matVecR φ.1.field.p (rec φ).1.qtmt.x.length φ.1.x.length (rec φ).2.2
        (elemData memb φ.1 l).2.2) encCallSt (encList QTMTInst.encFVec) := by
    refine mapWithInput (f := fun (φ : CallSt) (l : List ℕ) => matVecR φ.1.field.p
      (rec φ).1.qtmt.x.length φ.1.x.length (rec φ).2.2 (elemData memb φ.1 l).2.2) hls ?_
    have h1 : ComputableInPolyTime (fun r : CallSt × List ℕ => r.1.1) (encPair encCallSt encPermL)
        QTMTInst.enc := hq.comp (fst _ _)
    have hed : ComputableInPolyTime (fun r : CallSt × List ℕ => (elemData memb r.1.1 r.2).2.2)
        (encPair encCallSt encPermL) QTMTInst.encFVec :=
      (snd _ _).comp ((snd _ _).comp (elemData_polyTime' hmembPT h1 (snd _ _)))
    exact matVecR_polyTime.comp (g := fun r : CallSt × List ℕ => (r.1.1.field.p,
      (rec r.1).1.qtmt.x.length, r.1.1.x.length, (rec r.1).2.2, (elemData memb r.1.1 r.2).2.2))
      ((qp_polyTime.comp h1).prod ((qxlen_polyTime.comp (cqtmt_polyTime.comp
        (hI.comp (fst _ _)))).prod ((qxlen_polyTime.comp h1).prod ((hT.comp (fst _ _)).prod hed))))
  exact (withC_polyTime.comp (g := fun φ : CallSt => ((rec φ).1, ((rec φ).2.1.map
      (liftMat memb φ.1)).map fun l => matVecR φ.1.field.p (rec φ).1.qtmt.x.length φ.1.x.length
        (rec φ).2.2 (elemData memb φ.1 l).2.2)) (hI.prod hcs)).prod (hls.prod hT)

end MatsPolyTime

/-- **The classical instance of a core call, with the images of its generators and the
coordinate change** (Step L2 of `quadratic:completion`, `quadratic:step-classical`; R4(c), `rewrite:step-local`; proof of `transport:quadratic-terminal`). On a classical core call `φ` with two positions (`CoreGrp`) whose kernel fixes `Q`
(`KerFree`): recognize the classical factors of `D = π(∏ G_i)` with their natural coordinates
(`thm:large-component`(4)), expand the auxiliary modules and multiplicity spaces fixed by `D` in
their bases (each tensor summand becomes a sum of tensor products of at most two natural or dual
modules, repeated copies of one module merged), list for every argument space its factor, twist
and coordinate matrix (`sec:deg2-classical`), present `∏ G_i` faithfully as a permutation group (on
the vectors of the natural modules, degree `p^{O(d)}`) with the factor generators in factor order
and `C = 1`, and output the instance, the block-diagonal matrices on the factor modules of `φ` of
the images `π(g_k)` of the factor generators, and the matrix of the coordinate change
`Z → Z_I` (`InstMats`). The lifts of these matrices to the group of `φ` and their translations
(the remaining part of Step L2) are computed by `instOf`.

Why it is true (`transport:quadratic-terminal`). Every `p^{O(d)}` quantity is polynomial in the budget of
the call (`p^{Σ dims} ≤ budget`). `∏ G_i` acts on the expanded spaces through `π` by natural or
dual modules, in the coordinates computed by the recognition, with stable factors; `μ` is the
action of the instance group on the factor modules of `φ` (through `π`), and `T` is the change of
coordinates of the expansion, so that `N_I = T(N)`, `P_I = T(P)`, and `L_I(g_k) T = T L(h)`
whenever `h` acts on the factor modules as `π(g_k)`.

Proved (wave 5) from `GroupIso.W5R4.core_recognition` (the recognition of the classical factors
with natural coordinates and the decomposition of the active factor modules into labelled natural
and dual modules, `Deg2/R4b/W5Recog.lean`, proved in wave 6): `W5R4.buildOut` builds
the instance (`Deg2/R4b/W5Inst.lean`: the change of basis of the factor modules, the splitting of
every factor module into its pieces, `Deg2/R4b/W5Split.lean`, and the permutation group generated
by the listed block-diagonal matrices), `W5R4.instMats_buildOut` proves `InstMats`
(`Deg2/R4b/W5Spec.lean`, `W5Group.lean`, `W5Main.lean`) and `W5R4.buildOut_polyTime` its
polynomial time (`Deg2/R4b/W5Comp.lean`, `W5PolyTime.lean`). -/
theorem classical_instance_mats : ∃ rec : CallSt → ClassicalQTMTInst × List FMat × FMat,
    ComputableInPolyTime rec encCallSt
      (encPair ClassicalQTMTInst.enc (encPair (encList QTMTInst.encFMat) QTMTInst.encFMat)) ∧
    ∀ R : RootPar, R.r = 2 → R.Bounds → ∀ φ, Pre φ R → CoreGrp R φ → KerFree R φ →
      InstMats R φ (rec φ) := by
  obtain ⟨rcg, hrcgPT, hrcg⟩ := W5R4.core_recognition
  exact ⟨fun φ => W5R4.buildOut φ (rcg φ),
    W5R4.buildOut_polyTime.comp (g := fun φ => (φ, rcg φ)) (ComputableInPolyTime.id'.prod hrcgPT),
    fun R hr hB φ hφ hcg _ => W5R4.instMats_buildOut hr hφ hcg (hrcg R hr hB φ hφ hcg)⟩

/-- **The classical instance of a core call, with lifts and the coordinate change** (Step L2 of
`quadratic:completion`, `quadratic:step-classical`; R4(c), `rewrite:step-local`: "take for each factor
generator a lift in `G` and its translation"): the output of `classical_instance_mats`, with the
lifts of the listed matrices (`liftMat`, `Cited.sims71_membership` in the action on the vectors
of the factor modules) and their translations carried by `T` (`instOf`, `instData_instOf`). -/
theorem classical_instance_data : ∃ rec : CallSt → ClassicalQTMTInst × List (List ℕ) × FMat,
    ComputableInPolyTime rec encCallSt
      (encPair ClassicalQTMTInst.enc (encPair encPermLs QTMTInst.encFMat)) ∧
    ∀ R : RootPar, R.r = 2 → R.Bounds → ∀ φ, Pre φ R → CoreGrp R φ → KerFree R φ →
      InstData R φ (rec φ) := by
  obtain ⟨rec, hrecPT, hrec⟩ := classical_instance_mats
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  exact ⟨fun φ => instOf memb φ (rec φ), instOf_polyTime hmembPT hrecPT,
    fun R hr hB φ hφ hcg hkf => instData_instOf (fun G σ hG hσ => hmemb G σ hG hσ) hφ
      (hrec R hr hB φ hφ hcg hkf)⟩

/-- **The classical instance of a core call** (algorithmic sub-step: Step L2 of
`quadratic:completion`, `quadratic:step-classical`; R4(c), `rewrite:step-local`; proof of
`transport:quadratic-terminal`). On a classical core call `φ` with two
positions (`CoreGrp`) whose kernel fixes `Q` (`KerFree`), so that the affine action factors
through `G/K ≅ D = π(∏ G_i)`: recognize the classical factors of `D` with their natural
coordinates (`thm:large-component`(4)), expand the auxiliary modules and multiplicity spaces fixed
by `D` in their bases (each tensor summand becomes a sum of tensor products of at most two natural
or dual modules, repeated copies of one module merged), list for every argument space its factor,
twist and coordinate matrix (`sec:deg2-classical`), present `∏ G_i` faithfully as a permutation
group (on the vectors of the natural modules, degree `p^{O(d)}`) with the factor generators in
factor order and `C = 1`, take for each factor generator a lift in `G`
(`Cited.sims71_membership` in the permutation action on the vectors of the factor modules) and
its translation, and output the instance with the lifts (`InstOK`).

Why it is true (`transport:quadratic-terminal`). Every `p^{O(d)}` quantity is polynomial in the budget of
the call (`p^{Σ dims} ≤ budget`). The instance is valid: `∏ G_i` acts on the expanded spaces
through `π` by natural or dual modules, in the coordinates computed by the recognition, with
stable factors, and the affine action of `G` descends to `D` (`KerFree`). With `μ` the action of
the instance group on the factor modules of `φ` (through `π`), the transporter of the instance is
the full preimage of that of `D` (`atrans_pullback`, `transport:quadratic-terminal`), and the transporter of
`φ` is the full preimage of that of `D` under `θ : G ↠ D`.

Proved from `classical_instance_data` (the instance, the lifts and the coordinate change
`T : Z → Z_I`, `InstData`; itself proved from the algorithmic sub-step `classical_instance_mats`
by computing the lifts and their translations): the promises of `def:QTMT` for the instance and
the correspondence of the transporters are proved from the coordinate change (`instOK_of_data`,
`instData_promises`, `W4R4.trans_iff`); the algorithm forgets `T`. -/
theorem classical_instance : ∃ rec : CallSt → ClassicalQTMTInst × List (List ℕ),
    ComputableInPolyTime rec encCallSt (encPair ClassicalQTMTInst.enc encPermLs) ∧
    ∀ R : RootPar, R.r = 2 → R.Bounds → ∀ φ, Pre φ R → CoreGrp R φ → KerFree R φ →
      InstOK R φ (rec φ) := by
  obtain ⟨rec, hrecPT, hrec⟩ := classical_instance_data
  refine ⟨fun φ => ((rec φ).1, (rec φ).2.1), ?_, fun R hr hB φ hφ hcg hkf =>
    instOK_of_data hφ hkf (hrec R hr hB φ hφ hcg hkf)⟩
  exact ((fst _ _).comp hrecPT).prod ((fst _ _).comp ((snd _ _).comp hrecPT))

/-- **`R4.classical_reduce`**, proved from the sub-step `classical_instance` (Step L2) and the
cited permutation-group algorithms `Cited.sims71_membership` (the lifts),
`Cited.sims71_pointwiseStabilizer` (the kernel of the action on the factor modules) and
`Cited.sims71_succinctGens` (the compression): `red` is the instance of `classical_instance`, and
`back` is `backOf` (the lifting part of Step L3). -/
theorem classical_reduce_main :
    ∃ (red : CallSt → ClassicalQTMTInst) (back : CallSt × TransOut → TransOut),
      ComputableInPolyTime red encCallSt ClassicalQTMTInst.enc ∧
      ComputableInPolyTime back (encPair encCallSt QTMTInst.encOut) QTMTInst.encOut ∧
      ∀ R : RootPar, R.r = 2 → R.Bounds → ∀ φ, Pre φ R → CoreGrp R φ → KerFree R φ →
        (red φ).Valid ∧ ∀ out, (red φ).qtmt.SpecFp out → Post φ R (back (φ, out)) := by
  obtain ⟨rec, hrecPT, hrec⟩ := classical_instance
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨pws, hpwsPT, hpws⟩ := Cited.sims71_pointwiseStabilizer
  obtain ⟨sgA, hsgPT, hsgS⟩ := Cited.sims71_succinctGens
  let sg : ℕ × List (List ℕ) → List ℕ := fun p => sgA ⟨p.1, p.2⟩
  have hmkSg : ComputableInPolyTime (fun p : ℕ × List (List ℕ) => (⟨p.1, p.2⟩ : PermGrp))
      (encPair encUnary encPermLs) PermGrp.enc :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hsg_pt : ComputableInPolyTime sg (encPair encUnary encPermLs) (encList encUnary) :=
    hsgPT.comp hmkSg
  refine ⟨fun φ => (rec φ).1, backOf rec memb pws sg, (fst _ _).comp hrecPT,
    backOf_polyTime hrecPT hmembPT hpwsPT hsg_pt, fun R hr hB φ hφ hcg hkf => ?_⟩
  have hI := hrec R hr hB φ hφ hcg hkf
  exact ⟨hI.valid, fun out hout => post_backOf (fun G σ hG hσ => hmemb G σ hG hσ)
    (fun G A hG hA => hpws G A hG hA) (fun m gs h => hsgS ⟨m, gs⟩ h) hB hφ hkf hI hout⟩

end GroupIso.Deg2.W3R4
