import GroupIso.GroupIsoSec.Layer.LiftSelf

/-!
# The lifting step: correctness of the computations

`group:main` (proof of `group:main`), with the coordinates of `group:extension`. The
correctness of the algorithms of `Layer/LiftDefs.lean`, split along the stages of the algorithm.

## Proved

* `dimsOK_of_iso`: isomorphic groups pass the dimension test (`E` is characteristic).
* `modInst_ctx`, `modInst_valid`: the instance of `group:module-transport` is valid, and its
  representations are `θ_G`, `θ_H ∘ ψ̄` in the coordinates of `Layer/LiftSem.lean`.
* `modInst_none`: if it has no compatible pair, then `G ≇ H`.
* `cohInst_actions`: the actions of the instance of `group:h2-transport` (`Γ' = ι(K)`).
* `cohInst_ctx`: the semantic context of the instance of `group:h2-transport`: the witness
  `k₀ = (α₀, β₀)`, the group `K` of compatible pairs with `θ_G` on both sides, `Γ' = ι(K)`.
* `cohInst_xy`: the listed cochains `x`, `y` decode to `f_G` and to the cocycle of `pullExt`.
* `cohInst_cocycles`: the cocycle data of the instance (`N = Z²` and `P = B²` invariant, the
  cocycles `f_G` and `y`), in the coordinates of `Layer/LiftCochain.lean`.
* `cohInst_cochains`: the well-formedness of its listed data and its coefficient module, and
  `cohInst_valid`: that instance is valid, from `cohInst_actions` and `cohInst_cocycles`.
* `cohInst_sem`: the transporter of the instance, in pairs: `ι(A, β)` with `group:lift-equation`
  solvable from `(θ_G, f_G)` to `(θ_G, y)`.
* `cohInst_none`: if its transporter is empty, then `G ≇ H`, from `cohInst_sem`.
* `cohInst_some`: the listed map `liftIsoOut` is an isomorphism `G → H` (`Layer/LiftSolve.lean`).
* `cohInst_self_lifts`: with `G` on both sides, the lifts of the stabilizer generators generate the
  image of `pairOfAut` (`Layer/LiftSelf.lean`).
-/

namespace GroupIso.Layer

open CayleyTable GroupIsoSec Matrix

section Specs

variable {T S : CayleyTable} (hT : IsGroupTable T) (hS : IsGroupTable S)
  (hT' : IsGroupTable (desc T)) (hS' : IsGroupTable (desc S))
  (hrT : hasRad T = true) (hrS : hasRad S = true)
include hT hS hT' hS' hrT hrS

omit hT' hS' hrS in
/-- **Isomorphic groups pass the dimension test** (`group:main`: "Reject unequal kernel
orders"): `E(G) ≅ E(H)` as `E` is characteristic, so the primes and the dimensions agree. -/
theorem dimsOK_of_iso (h : Nonempty (TableIso hT hS)) : dimsOK T S = true :=
  dimsOK_of_iso' hT hS hrT h

variable {ψL : List ℕ} {gens : List (List ℕ)}

/-- The coordinates of the two tables and the semantic data of the instance of
`group:module-transport`: `θ_G`, `θ_H ∘ ψ̄` and `β : Γ → Aut(Q)` match the listed data. -/
theorem modInst_ctx (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens))) :
    letI := hT.group; letI := hS.group; letI := hT'.group; letI := hS'.group
    ∃ (cT : eachar (TableGroup T) ≃* Multiplicative (Fin (basisL T).length → ZMod (primeL T)))
      (_ : CoordSpec cT)
      (cS : eachar (TableGroup S) ≃* Multiplicative (Fin (basisL T).length → ZMod (primeL T)))
      (_ : CoordSpec cS)
      (qT : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T)) (hqT : QuotSpec qT)
      (qS : TableGroup (desc S) ≃* TableGroup S ⧸ eachar (TableGroup S)) (hqS : QuotSpec qS)
      (ψ : TableIso hT' hS') (_ : Represents (n := (desc T).length) (m := (desc S).length) ψL ψ)
      (auts : List (TableAut hT'))
      (hauts : List.Forall₂ (fun (l : List ℕ) (σ : TableAut hT') =>
        Represents (n := (desc T).length) (m := (desc T).length) l σ) gens auts)
      (_ : Subgroup.closure {σ | σ ∈ auts} = ⊤),
      (modInst T S ψL gens).base.QHomOK hT'
          ((modInst T S ψL gens).θ.map (decMat (decFp (primeL T)) (basisL T).length
            (basisL T).length))
          (thHom (Q := TableGroup (desc T)) (extQ (fun _ _ => rfl) hqT cT).θ) ∧
        (modInst T S ψL gens).base.QHomOK hT'
          ((modInst T S ψL gens).θ'.map (decMat (decFp (primeL T)) (basisL T).length
            (basisL T).length))
          (thHom (Q := TableGroup (desc T)) (extComap (extQ (fun _ _ => rfl) hqS cS)
            ψ.toMonoidHom).θ) ∧
        (modInst T S ψL gens).base.BetaOK hT' (autOfPerm hT' (genGroup_le_autPerms hauts)) := by
  let _ := hT.group
  let _ := hS.group
  let _ := hT'.group
  let _ := hS'.group
  obtain ⟨⟨ψ, hψ⟩, auts, hauts, hgen⟩ := hcos
  simp only [dimsOK, Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨hpe, hae⟩ := hd
  obtain ⟨cT, hcT⟩ := coords_exists (T := T) (fun _ _ => rfl) (srad_ne_bot_of_hasRad hT hrT) rfl rfl
  obtain ⟨cS, hcS⟩ := coords_exists (T := S) (fun _ _ => rfl) (srad_ne_bot_of_hasRad hS hrS)
    hpe.symm hae.symm
  obtain ⟨qT, hqT⟩ := descEquiv_exists hT hrT hT'
  obtain ⟨qS, hqS⟩ := descEquiv_exists hS hrS hS'
  have hθ : ∀ r (hr : r < (desc T).length),
      thHom (Q := TableGroup (desc T)) (extQ (fun _ _ => rfl) hqT cT).θ ⟨r, hr⟩ =
        (((List.range (desc T).length).map (thetaL T)).map
          (decMat (decFp (primeL T)) (basisL T).length (basisL T).length)).getD r 1 := by
    intro r hr
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map, List.getElem_map,
      List.getElem_range]
    exact (thetaL_spec (fun _ _ => rfl) hqT hcT ⟨r, hr⟩).symm
  have hθ' : ∀ r (hr : r < (desc T).length),
      thHom (Q := TableGroup (desc T)) (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom).θ
        ⟨r, hr⟩ = (((List.range (desc T).length).map (fun q => thetaL S (ψL.getD q 0))).map
          (decMat (decFp (primeL T)) (basisL T).length (basisL T).length)).getD r 1 := by
    intro r hr
    rw [List.getD_eq_getElem _ _ (by simpa using hr), List.getElem_map, List.getElem_map,
      List.getElem_range]
    have hψr : ψL.getD r 0 = (ψ ⟨r, hr⟩).1 := hψ.2 ⟨r, hr⟩
    rw [hψr]
    exact (thetaL_spec (fun _ _ => rfl) hqS hcS (ψ ⟨r, hr⟩)).symm
  refine ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, auts, hauts, hgen, fun r hr h => ?_,
    fun r hr h => ?_, fun r hr σ hσ => ?_⟩
  · have hr' : r < (desc T).length := by simpa [modInst, ModuleCompatInst.equivTuple] using hr
    have e : (⟨(List.range (desc T).length)[r]'(by simpa using hr'), h⟩ : TableGroup (desc T)) =
        ⟨r, hr'⟩ := Fin.ext (List.getElem_range _)
    exact (congrArg _ e).trans (hθ r hr')
  · have hr' : r < (desc T).length := by simpa [modInst, ModuleCompatInst.equivTuple] using hr
    have e : (⟨(List.range (desc T).length)[r]'(by simpa using hr'), h⟩ : TableGroup (desc T)) =
        ⟨r, hr'⟩ := Fin.ext (List.getElem_range _)
    exact (congrArg _ e).trans (hθ' r hr')
  · have hr' : r < gens.length := hr
    refine ⟨?_, fun i => ?_⟩
    · show (gens.getD r []).length = _
      rw [List.getD_eq_getElem _ _ hr']; exact hσ.1
    · show (gens.getD r []).getD i 0 = _
      rw [List.getD_eq_getElem _ _ hr']
      exact (hσ.2 i).trans (congrArg Fin.val (autOfPerm_apply hT' _ ⟨σ, _⟩ i)).symm

/-- **The instance of `group:module-transport` is valid** (`group:main`): `p` is prime,
`Q = G / E(G)` is generated by its elements, the generators of the quotient coset are
automorphisms of `Q`, `θ_G` and `θ_H ∘ ψ̄` are representations of `Q` in the coordinates of
`Layer/Coords.lean` (`θ(q) v = s(q) v s(q)⁻¹`), and `p^a = |E(G)| ≤ |G|`. -/
theorem modInst_valid (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens))) :
    (modInst T S ψL gens).Valid := by
  let _ := hT.group
  let _ := hT'.group
  obtain ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, auts, hauts, hgen, h1, h2, h3⟩ :=
    modInst_ctx hT hS hT' hS' hrT hrS hd hcos
  have hd' := hd
  simp only [dimsOK, Bool.and_eq_true, beq_iff_eq] at hd'
  obtain ⟨hpe, hae⟩ := hd'
  have hp0 : 0 < primeL T := hcT.prime.pos
  refine ⟨⟨hcT.prime, hT', ⟨fun q hq => List.mem_range.1 hq, ?_⟩, permsOK_of_forall₂ hauts, rfl,
    ⟨_, h3⟩⟩, ?_, ?_, ⟨_, h1⟩, ⟨_, h2⟩, pow_le_length_of_coordSpec hcT⟩
  · exact (eq_top_iff.2 fun x _ => Subgroup.subset_closure (List.mem_range.2 x.2) :
      Subgroup.closure {x : TableGroup (desc T) | x.1 ∈ List.range (desc T).length} = ⊤)
  · intro A hA
    rcases List.mem_append.1 hA with hA | hA
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hA
      exact thetaL_wf T hp0 q
    · obtain ⟨q, -, rfl⟩ := List.mem_map.1 hA
      have := thetaL_wf S (hpe ▸ hp0) (ψL.getD q 0)
      rw [← hpe, ← hae] at this
      exact this
  · exact ⟨by simp [modInst, ModuleCompatInst.equivTuple],
      by simp [modInst, ModuleCompatInst.equivTuple]⟩

/-- **No compatible pair: `G ≇ H`** (`group:extension`, `group:main`). An isomorphism `G → H` maps
`E(G)` to `E(H)` and, in coordinates, induces a compatible pair `(α, g)` with
`g = ψ̄⁻¹ φ̄ ∈ Aut(Q) = Γ` (`compat_of_iso`, from `GroupIsoSec.gq17_hom_iff`). -/
theorem modInst_none (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens)))
    (h : (modInst T S ψL gens).Spec none) : IsEmpty (TableIso hT hS) := by
  let _ := hT.group
  let _ := hS.group
  let _ := hT'.group
  let _ := hS'.group
  obtain ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, auts, hauts, hgen, h1, h2, h3⟩ :=
    modInst_ctx hT hS hT' hS' hrT hrS hd hcos
  have hspec := h hT' _ _ _ h1 h2 h3
  have : NeZero (primeL T) := ⟨hcT.prime.ne_zero⟩
  refine ⟨fun φ => ?_⟩
  let Φ : ExtGroup (extQ (fun _ _ => rfl) hqT cT) ≃*
      ExtGroup (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom) :=
    (eqvQ (fun _ _ => rfl) hqT cT).symm.trans
      (φ.trans ((eqvQ (fun _ _ => rfl) hqS cS).trans (comapEquiv _ ψ).symm))
  have hA : ∀ u, (Φ (GroupIsoSec.ExtGroup.mk _ u 1)).snd = 1 := by
    intro u
    have e1 := eqvQ_symm_mk_one (fun _ _ => rfl) hqT cT u
    have hmem : φ ((eqvQ (fun _ _ => rfl) hqT cT).symm (GroupIsoSec.ExtGroup.mk _ u 1)) ∈
        eachar (TableGroup S) := by
      rw [e1, ← map_eachar φ]
      exact ⟨_, (cT.symm _).2, rfl⟩
    have h2 := (eqvQ_snd_eq_one_iff (fun _ _ => rfl) hqS cS _).2 hmem
    show ψ.symm ((eqvQ (fun _ _ => rfl) hqS cS)
      (φ ((eqvQ (fun _ _ => rfl) hqT cT).symm (GroupIsoSec.ExtGroup.mk _ u 1)))).snd = 1
    rw [h2, map_one]
  obtain ⟨α, β, b, -, hcomp, -⟩ := compat_of_iso Φ hA
  have hβΓ : MulAut.toPerm (M := TableGroup (desc T)) β ∈ genGroup (desc T).length gens := by
    rw [genGroup_eq_autPerms hauts hgen]; exact ⟨β, rfl⟩
  have hβ' : autOfPerm hT' (genGroup_le_autPerms hauts) ⟨_, hβΓ⟩ = β :=
    MulEquiv.ext fun x => autOfPerm_apply hT' _ _ x
  let αE : AddMonoid.End (Fin (basisL T).length → ZMod (primeL T)) := α.toAddMonoidHom
  have key : ∀ q : TableGroup (desc T),
      thMat αE * thHom (Q := TableGroup (desc T)) (extQ (fun _ _ => rfl) hqT cT).θ q =
        thHom (Q := TableGroup (desc T)) (extComap (extQ (fun _ _ => rfl) hqS cS)
          ψ.toMonoidHom).θ (β q) * thMat αE := by
    intro q
    rw [thHom_apply, thHom_apply, ← thMat_mul, ← thMat_mul]
    congr 1
    ext u : 1
    exact hcomp q u
  refine hspec ⟨glOf α, MulAut.toPerm (M := TableGroup (desc T)) β⟩ ⟨trivial, hβΓ⟩ ⟨hβΓ, fun q => ?_⟩
  have := key q
  rw [← hβ'] at this
  exact this

variable {k₀ : FMat × List ℕ} {Kgens : List (FMat × List ℕ)}

/-- **The actions of the instance of `group:h2-transport`** (`group:main`): `Q` acts on
`A` by `θ_G`, and `Γ' = ι(K)` by `ι(A, g) ↦ A` on `A` and `ι(A, g) ↦ g` on `Q`, compatibly, because
the pairs of `K` are compatible with `θ_G` on both sides. -/
theorem cohInst_actions (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens)))
    (h : (modInst T S ψL gens).Spec (some (k₀, Kgens))) :
    ∃ ρ α β, (cohInst T S ψL k₀ Kgens).ActionsOK hT' ρ α β := by
  let _ := hT.group
  let _ := hS.group
  let _ := hT'.group
  let _ := hS'.group
  obtain ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, auts, hauts, hgen, h1, h2, h3⟩ :=
    modInst_ctx hT hS hT' hS' hrT hrS hd hcos
  obtain ⟨w', hw'R, hw'H, hw'C, gs', hgs'R, hgs'H, hK⟩ := h hT' _ _ _ h1 h2 h3
  set I := cohInst T S ψL k₀ Kgens
  set θT : TableGroup (desc T) →* Matrix (Fin (modInst T S ψL gens).a)
      (Fin (modInst T S ψL gens).a) (ZMod (modInst T S ψL gens).base.p) :=
    thHom (Q := TableGroup (desc T)) (extQ (fun _ _ => rfl) hqT cT).θ
  set Γ := genGroup (desc T).length gens
  set βΓ := autOfPerm hT' (genGroup_le_autPerms hauts)
  set ι : (modInst T S ψL gens).X →* Equiv.Perm (Fin (T.length + (desc T).length)) :=
    iotaHom (T := T) (n := (desc T).length) cT
  have hι : Function.Injective ι := iotaHom_injective cT
  set K := Subgroup.closure {x | x ∈ gs'}
  -- `Γ' = ι(K)`
  have hgsι : List.Forall₂ (fun l x => PermRep (T.length + (desc T).length) l (ι x))
      (Kgens.map (iotaL T)) gs' :=
    List.forall₂_map_left_iff.2 (hgs'R.imp fun _ _ hr =>
      iotaL_spec (fun _ _ => rfl) hcT hr.1 hr.2)
  have hΓ' : I.base.Γ = K.map ι := genGroup_eq_map_of_forall₂ ι hgsι
  let κ : I.base.Γ →* (modInst T S ψL gens).X :=
    (kOf hι (K := K)).comp (MulEquiv.subgroupCongr hΓ').toMonoidHom
  have hκK : ∀ g, κ g ∈ K := fun g => kOf_mem hι _
  have hκι : ∀ g : I.base.Γ, ι (κ g) = g.1 := fun g => iota_kOf hι _
  have hKH : ∀ x ∈ K, x ∈ (⊤ : Subgroup (GL (Fin (modInst T S ψL gens).a)
      (ZMod (modInst T S ψL gens).base.p))).prod Γ :=
    fun x hx => ((hK x).1 hx).1
  have hκΓ : ∀ g, (κ g).2 ∈ Γ := fun g => (hKH _ (hκK g)).2
  let α' : I.base.Γ →* Matrix (Fin (modInst T S ψL gens).a) (Fin (modInst T S ψL gens).a)
      (ZMod (modInst T S ψL gens).base.p) :=
    (Units.coeHom _).comp ((MonoidHom.fst _ _).comp κ)
  let β' : I.base.Γ →* TableAut hT' :=
    βΓ.comp (MonoidHom.codRestrict ((MonoidHom.snd _ _).comp κ) Γ hκΓ)
  set θH : TableGroup (desc T) →* Matrix (Fin (modInst T S ψL gens).a)
      (Fin (modInst T S ψL gens).a) (ZMod (modInst T S ψL gens).base.p) :=
    thHom (Q := TableGroup (desc T)) (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom).θ
  -- the pairs of `K` are compatible with `θ_G` on both sides
  have hcompat : ∀ (x : (modInst T S ψL gens).X) (hx : x ∈ K) q, x.1.1 * θT q =
      θT ((βΓ ⟨x.2, (hKH x hx).2⟩) q) * x.1.1 := by
    intro x hx q
    obtain ⟨-, hgx, hcx⟩ := (hK x).1 hx
    obtain ⟨hg0, hc0⟩ := hw'C
    set r := βΓ ⟨x.2, (hKH x hx).2⟩ q
    have hβmul : βΓ ⟨(w' * x).2, hgx⟩ q = βΓ ⟨w'.2, hg0⟩ r := by
      have e1 := autOfPerm_apply hT' (genGroup_le_autPerms hauts) ⟨(w' * x).2, hgx⟩ q
      have e2 := autOfPerm_apply hT' (genGroup_le_autPerms hauts) ⟨w'.2, hg0⟩ r
      have e3 := autOfPerm_apply hT' (genGroup_le_autPerms hauts) ⟨x.2, (hKH x hx).2⟩ q
      rw [e1, e2, show r = βΓ ⟨x.2, (hKH x hx).2⟩ q from rfl, e3]
      rfl
    have e3 : w'.1.1 * (x.1.1 * θT q) =
        w'.1.1 * (θT r * x.1.1) := by
      calc w'.1.1 * (x.1.1 * θT q)
          = (w' * x).1.1 * θT q := by simp [Matrix.mul_assoc]
        _ = θH (βΓ ⟨(w' * x).2, hgx⟩ q) * (w' * x).1.1 := hcx q
        _ = (θH (βΓ ⟨w'.2, hg0⟩ r) * w'.1.1) * x.1.1 := by
          rw [hβmul]; simp [Matrix.mul_assoc]
        _ = (w'.1.1 * θT r) * x.1.1 := congrArg (· * x.1.1) (hc0 r).symm
        _ = w'.1.1 * (θT r * x.1.1) := Matrix.mul_assoc _ _ _
    have := congrArg (fun M => (w'.1⁻¹).1 * M) e3
    simpa [← Matrix.mul_assoc] using this
  -- the generators
  have hgen' : ∀ (j : ℕ) (hj : j < Kgens.length) (σ : Equiv.Perm (Fin (T.length + (desc T).length)))
      (hσ : PermRep (T.length + (desc T).length) (iotaL T Kgens[j]) σ) (hmem : σ ∈ I.base.Γ),
      ∃ hj' : j < gs'.length, κ ⟨σ, hmem⟩ = gs'[j] := by
    intro j hj σ hσ hmem
    have hj' : j < gs'.length := hgs'R.length_eq ▸ hj
    refine ⟨hj', ?_⟩
    have hR := hgs'R.get hj hj'
    have hσι : σ = ι gs'[j] := hσ.unique (iotaL_spec (fun _ _ => rfl) hcT hR.1 hR.2)
    apply hι
    rw [hκι]
    exact hσι
  refine ⟨onFirst (M := TableGroup (desc T)) θT, onFirst α', β', fun k hk => ?_, fun k hk => ?_, fun r hr σ hσ => ?_,
    fun k g q => ?_⟩
  · obtain rfl : k = 0 := by simpa [I, cohInst, CohomTransInst.equivTuple] using hk
    intro r hr h
    have hr' : r < (desc T).length := by simpa [I, cohInst, CohomTransInst.equivTuple] using hr
    refine (h1 r (by simpa [modInst, ModuleCompatInst.equivTuple] using hr') h).trans ?_
    rw [List.getD_eq_getElem _ _ (by simp [modInst, ModuleCompatInst.equivTuple]; omega),
      List.getD_eq_getElem _ _ (by simp [cohInst, CohomTransInst.equivTuple]; omega)]
    simp [modInst, ModuleCompatInst.equivTuple, cohInst, CohomTransInst.equivTuple]
    rfl
  · obtain rfl : k = 0 := by simpa [I, cohInst, CohomTransInst.equivTuple] using hk
    intro j hj σ hσ
    have hj0 : j < Kgens.length := by simpa [I, cohInst, CohomTransInst.equivTuple] using hj
    have hσ' : PermRep (T.length + (desc T).length) (iotaL T Kgens[j]) σ := by
      simpa [I, cohInst, CohomTransInst.equivTuple] using hσ
    obtain ⟨hj', hκ⟩ := hgen' j hj0 σ hσ' (mem_genGroup_of_permRep (List.getElem_mem hj) hσ)
    have hR := hgs'R.get hj0 hj'
    have key : (I.alphaΓ.map fun r => decMat (decFp I.base.p) (I.d 0) (I.d 0) (r.getD 0 [])).getD j 1 =
        decMat (decFp (primeL T)) (basisL T).length (basisL T).length Kgens[j].1 := by
      rw [show I.alphaΓ = Kgens.map (fun k => [k.1]) from rfl,
        getD_map_map_singleton (fun k => k.1) _ Kgens j hj0]
      rfl
    exact (congrArg (fun y => y.1.1) hκ).trans (hR.1.symm.trans key.symm)
  · have hr0 : r < Kgens.length := by simpa [I, cohInst, CohomTransInst.equivTuple] using hr
    have hσ' : PermRep (T.length + (desc T).length) (iotaL T Kgens[r]) σ := by
      simpa [I, cohInst, CohomTransInst.equivTuple] using hσ
    obtain ⟨hj', hκ⟩ := hgen' r hr0 σ hσ' (mem_genGroup_of_permRep (List.getElem_mem hr) hσ)
    have hR := hgs'R.get hr0 hj'
    have hβ : I.base.βgens.getD r [] = Kgens[r].2 := by
      simp only [I, cohInst, CohomTransInst.equivTuple, Equiv.coe_fn_symm_mk]
      rw [List.getD_eq_getElem _ _ (by simpa using hr0), List.getElem_map]
    rw [hβ]
    refine ⟨hR.2.1, fun i => ?_⟩
    refine (hR.2.2 i).trans ?_
    have e := autOfPerm_apply hT' (genGroup_le_autPerms hauts)
      ⟨(κ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hr) hσ⟩).2, hκΓ _⟩ i
    refine Eq.trans ?_ (congrArg Fin.val e).symm
    exact congrArg (fun y : (modInst T S ψL gens).X => (y.2 i).1) hκ.symm
  · cases k with
    | zero => exact hcompat (κ g) (hκK g) q
    | succ k => rfl

set_option maxHeartbeats 400000 in
/-- **The semantic context of the instance of `group:h2-transport`** (`group:main`): the
coordinates of the two tables, the quotient isomorphism `ψ̄`, the witness `k₀ = (α₀, β₀)` of
`group:module-transport` (a compatible pair from `θ_G` to `θ_H ∘ ψ̄`), the group `K` generated by
the listed pairs, which is the group of compatible pairs with `θ_G` on both sides, `Γ' = ι(K)`, and
the listed generators as elements of `K`. -/
theorem cohInst_ctx (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens)))
    (h : (modInst T S ψL gens).Spec (some (k₀, Kgens))) :
    letI := hT.group; letI := hS.group; letI := hT'.group; letI := hS'.group
    ∃ (cT : eachar (TableGroup T) ≃* Multiplicative (Fin (basisL T).length → ZMod (primeL T)))
      (_ : CoordSpec cT)
      (cS : eachar (TableGroup S) ≃* Multiplicative (Fin (basisL T).length → ZMod (primeL T)))
      (_ : CoordSpec cS)
      (qT : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T)) (hqT : QuotSpec qT)
      (qS : TableGroup (desc S) ≃* TableGroup S ⧸ eachar (TableGroup S)) (hqS : QuotSpec qS)
      (ψ : TableIso hT' hS') (_ : Represents (n := (desc T).length) (m := (desc S).length) ψL ψ)
      (α₀ : (Fin (basisL T).length → ZMod (primeL T)) ≃+ (Fin (basisL T).length → ZMod (primeL T)))
      (β₀ : TableGroup (desc T) ≃* TableGroup (desc T))
      (_ : ∀ q u, α₀ ((extQ (fun _ _ => rfl) hqT cT).θ q u) =
        (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom).θ (β₀ q) (α₀ u))
      (_ : decMat (decFp (primeL T)) (basisL T).length (basisL T).length k₀.1 =
          thMat (α₀.toAddMonoidHom : AddMonoid.End _) ∧
        PermRep (desc T).length k₀.2 (MulAut.toPerm (M := TableGroup (desc T)) β₀))
      (K : Subgroup (GL (Fin (basisL T).length) (ZMod (primeL T)) ×
        Equiv.Perm (Fin (desc T).length))),
      (∀ x, x ∈ K ↔ ∃ β : TableGroup (desc T) ≃* TableGroup (desc T),
        MulAut.toPerm (M := TableGroup (desc T)) β = x.2 ∧
        ∀ q u, (x.1 : Matrix _ _ _) *ᵥ (extQ (fun _ _ => rfl) hqT cT).θ q u =
          (extQ (fun _ _ => rfl) hqT cT).θ (β q) ((x.1 : Matrix _ _ _) *ᵥ u)) ∧
      (cohInst T S ψL k₀ Kgens).base.Γ = K.map (iotaHom (T := T) (n := (desc T).length) cT) ∧
      ∀ (j : ℕ) (hj : j < Kgens.length), ∃ x ∈ K,
        PermRep (T.length + (desc T).length) (iotaL T Kgens[j])
          (iotaHom (T := T) (n := (desc T).length) cT x) ∧
        decMat (decFp (primeL T)) (basisL T).length (basisL T).length Kgens[j].1 = x.1 ∧
        PermRep (desc T).length Kgens[j].2 x.2 := by
  let _ := hT.group
  let _ := hS.group
  let _ := hT'.group
  let _ := hS'.group
  obtain ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, auts, hauts, hgen, h1, h2, h3⟩ :=
    modInst_ctx hT hS hT' hS' hrT hrS hd hcos
  obtain ⟨w', hw'R, -, hw'C, gs', hgs'R, hgs'H, hK⟩ := h hT' _ _ _ h1 h2 h3
  have hΓaut : genGroup (desc T).length gens = autPerms hT' := genGroup_eq_autPerms hauts hgen
  have hθT : ∀ q u, thHom (Q := TableGroup (desc T)) (extQ (fun _ _ => rfl) hqT cT).θ q *ᵥ u =
      (extQ (fun _ _ => rfl) hqT cT).θ q u := fun q u => by
    rw [thHom_apply, thMat_mulVec]
  have hθH : ∀ q u, thHom (Q := TableGroup (desc T))
      (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom).θ q *ᵥ u =
      (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom).θ q u := fun q u => by
    rw [thHom_apply, thMat_mulVec]
  have hβΓ : ∀ (σ : genGroup (desc T).length gens) q,
      autOfPerm hT' (genGroup_le_autPerms hauts) σ q = σ.1 q :=
    fun σ q => autOfPerm_apply hT' _ σ q
  obtain ⟨hg0, hc0⟩ := hw'C
  set β₀ := autOfPerm hT' (genGroup_le_autPerms hauts) ⟨w'.2, hg0⟩
  have hβ₀ : MulAut.toPerm (M := TableGroup (desc T)) β₀ = w'.2 := Equiv.ext fun q => hβΓ _ q
  have hc₀ : ∀ q u, glEquiv w'.1 ((extQ (fun _ _ => rfl) hqT cT).θ q u) =
      (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom).θ (β₀ q) (glEquiv w'.1 u) :=
    fun q u => mulVec_compat (a := (modInst T S ψL gens).a)
      (R := ZMod (modInst T S ψL gens).base.p) (hc0 q) (hθT q) (hθH _) u
  -- the pairs of `K`
  have hmemK : ∀ x : (modInst T S ψL gens).X, x ∈ Subgroup.closure {x | x ∈ gs'} ↔
      ∃ β : TableGroup (desc T) ≃* TableGroup (desc T),
        MulAut.toPerm (M := TableGroup (desc T)) β = x.2 ∧
        ∀ q u, glEquiv x.1 ((extQ (fun _ _ => rfl) hqT cT).θ q u) =
          (extQ (fun _ _ => rfl) hqT cT).θ (β q) (glEquiv x.1 u) := by
    intro x
    refine (hK x).trans ⟨?_, ?_⟩
    · rintro ⟨⟨-, hx2⟩, hgx, hcx⟩
      refine ⟨autOfPerm hT' (genGroup_le_autPerms hauts) ⟨x.2, hx2⟩,
        Equiv.ext fun q => hβΓ _ q, fun q u => ?_⟩
      let A : GL (Fin (basisL T).length) (ZMod (primeL T)) := w'.1
      let B : GL (Fin (basisL T).length) (ZMod (primeL T)) := x.1
      have hβmul : autOfPerm hT' (genGroup_le_autPerms hauts) ⟨(w' * x).2, hgx⟩ q =
          β₀ (autOfPerm hT' (genGroup_le_autPerms hauts) ⟨x.2, hx2⟩ q) :=
        (hβΓ _ q).trans ((congrArg w'.2 (hβΓ ⟨x.2, hx2⟩ q)).symm.trans (hβΓ ⟨w'.2, hg0⟩ _).symm)
      have e1 : glEquiv (A * B) ((extQ (fun _ _ => rfl) hqT cT).θ q u) =
          (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom).θ
            (autOfPerm hT' (genGroup_le_autPerms hauts) ⟨(w' * x).2, hgx⟩ q)
            (glEquiv (A * B) u) :=
        mulVec_compat (a := (modInst T S ψL gens).a) (R := ZMod (modInst T S ψL gens).base.p)
          (hcx q) (hθT q) (hθH _) u
      have e2 : glEquiv A ((extQ (fun _ _ => rfl) hqT cT).θ
            (autOfPerm hT' (genGroup_le_autPerms hauts) ⟨x.2, hx2⟩ q) (glEquiv B u)) =
          (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom).θ
            (β₀ (autOfPerm hT' (genGroup_le_autPerms hauts) ⟨x.2, hx2⟩ q))
            (glEquiv A (glEquiv B u)) :=
        mulVec_compat (a := (modInst T S ψL gens).a) (R := ZMod (modInst T S ψL gens).base.p)
          (hc0 _) (hθT _) (hθH _) _
      rw [hβmul, glEquiv_mul, glEquiv_mul, ← e2] at e1
      exact (glEquiv A).injective e1
    · rintro ⟨β, hβ, hcx⟩
      have hx2 : x.2 ∈ genGroup (desc T).length gens := by
        rw [hΓaut, ← hβ]; exact ⟨β, rfl⟩
      have hβx : autOfPerm hT' (genGroup_le_autPerms hauts) ⟨x.2, hx2⟩ = β := MulEquiv.ext fun q => by
        rw [hβΓ]; exact congrArg (fun σ : Equiv.Perm (TableGroup (desc T)) => σ q) hβ.symm
      have hgx : (w' * x).2 ∈ genGroup (desc T).length gens :=
        (genGroup (desc T).length gens).mul_mem hg0 hx2
      have hβmul : ∀ q, autOfPerm hT' (genGroup_le_autPerms hauts) ⟨(w' * x).2, hgx⟩ q =
          β₀ (β q) := by
        intro q
        refine (hβΓ _ q).trans ((congrArg w'.2 (hβΓ ⟨x.2, hx2⟩ q)).symm.trans ?_)
        rw [hβx]
        exact (hβΓ ⟨w'.2, hg0⟩ _).symm
      have hxm := fun q =>
        mat_compat (a := (modInst T S ψL gens).a) (R := ZMod (modInst T S ψL gens).base.p)
          (hcx q) (hθT q) (hθT (β q))
      exact ⟨⟨trivial, hx2⟩, hgx, compat_mul hc0 hxm hβmul⟩
  -- `Γ' = ι(K)`
  have hgsι : List.Forall₂ (fun l x => PermRep (T.length + (desc T).length) l
      (iotaHom (T := T) (n := (desc T).length) cT x)) (Kgens.map (iotaL T)) gs' :=
    List.forall₂_map_left_iff.2 (hgs'R.imp fun _ _ hr =>
      iotaL_spec (fun _ _ => rfl) hcT hr.1 hr.2)
  refine ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, glEquiv w'.1, β₀, hc₀,
    ⟨hw'R.1.trans (thMat_glEquiv _).symm, hβ₀ ▸ hw'R.2⟩, Subgroup.closure {x | x ∈ gs'}, hmemK,
    genGroup_eq_map_of_forall₂ _ hgsι, fun j hj => ?_⟩
  have hj' : j < gs'.length := hgs'R.length_eq ▸ hj
  have hR := hgs'R.get hj hj'
  exact ⟨gs'[j], Subgroup.subset_closure (List.getElem_mem hj'),
    iotaL_spec (fun _ _ => rfl) hcT hR.1 hR.2, hR.1, hR.2⟩

omit hrT hrS in
/-- **The listed cochains `x` and `y`** (`group:extension`, `group:main`): `x` decodes to the cocycle
`f_G` of `extQ`, and `y = T_{k₀}⁻¹ f_H` to the cocycle of `pullExt`, `α₀⁻¹ f_H(ψ̄ β₀ ·, ψ̄ β₀ ·)`. -/
theorem cohInst_xy
    {cT : letI := hT.group; eachar (TableGroup T) ≃*
      Multiplicative (Fin (basisL T).length → ZMod (primeL T))}
    (hcT : letI := hT.group; CoordSpec cT)
    {cS : letI := hS.group; eachar (TableGroup S) ≃*
      Multiplicative (Fin (basisL T).length → ZMod (primeL T))}
    (hcS : letI := hS.group; CoordSpec cS)
    {qT : letI := hT.group; letI := hT'.group;
      TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T)}
    (hqT : letI := hT.group; letI := hT'.group; QuotSpec qT)
    {qS : letI := hS.group; letI := hS'.group;
      TableGroup (desc S) ≃* TableGroup S ⧸ eachar (TableGroup S)}
    (hqS : letI := hS.group; letI := hS'.group; QuotSpec qS)
    {ψ : TableIso hT' hS'} (hψ : Represents (n := (desc T).length) (m := (desc S).length) ψL ψ)
    {α₀ : (Fin (basisL T).length → ZMod (primeL T)) ≃+ (Fin (basisL T).length → ZMod (primeL T))}
    {β₀ : letI := hT'.group; TableGroup (desc T) ≃* TableGroup (desc T)}
    (hc₀ : letI := hT.group; letI := hS.group; letI := hT'.group; letI := hS'.group;
      ∀ q u, α₀ ((extQ (fun _ _ => rfl) hqT cT).θ q u) =
        (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom).θ (β₀ q) (α₀ u))
    (hk₀ : letI := hT'.group;
      decMat (decFp (primeL T)) (basisL T).length (basisL T).length k₀.1 =
          thMat (α₀.toAddMonoidHom : AddMonoid.End _) ∧
        PermRep (desc T).length k₀.2 (MulAut.toPerm (M := TableGroup (desc T)) β₀)) :
    letI := hT.group; letI := hS.group; letI := hT'.group; letI := hS'.group
    (∀ q r : TableGroup (cohInst T S ψL k₀ Kgens).base.Q,
      toQQ ((cohInst T S ψL k₀ Kgens).decCochain hT' (xL T)) q r =
      (extQ (fun _ _ => rfl) hqT cT).f q r) ∧
    ∀ q r : TableGroup (cohInst T S ψL k₀ Kgens).base.Q,
      toQQ ((cohInst T S ψL k₀ Kgens).decCochain hT' (yL T S ψL k₀)) q r =
      (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
        (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀).f q r := by
  let _ := hT.group
  let _ := hS.group
  let _ := hT'.group
  let _ := hS'.group
  have := Fact.mk hcT.prime
  refine ⟨fun q r => ?_, fun q r => ?_⟩
  · exact (toQQ_decCochain_xL q r).trans (fV_spec (fun _ _ => rfl) hqT hcT (fun _ _ => rfl) q r)
  · refine (toQQ_decCochain_yL q r).trans ?_
    have h1 : k₀.2.getD q.1 0 = (β₀ q).1 := hk₀.2.2 q
    have h2 : k₀.2.getD r.1 0 = (β₀ r).1 := hk₀.2.2 r
    have h3 : ψL.getD (β₀ q).1 0 = (ψ (β₀ q)).1 := hψ.2 (β₀ q)
    have h4 : ψL.getD (β₀ r).1 0 = (ψ (β₀ r)).1 := hψ.2 (β₀ r)
    rw [h1, h2, h3, h4]
    exact (decVec_solve hk₀.1 _).trans (congrArg α₀.symm
      (fV_spec (fun _ _ => rfl) hqS hcS (fun _ _ => rfl) (ψ (β₀ q)) (ψ (β₀ r))))

/-- **The cocycle data of the instance of `group:h2-transport`** (`group:extension`, `group:main`): for every compatible choice of the actions (`ActionsOK`; then `ρ_0 = θ_G` since all of
`Q` is listed), the listed cochains are 2-cocycles (the basis of `Z²(Q, A)` computed as the kernel
of `z2Mat`, the zero translations, `f_G` and `y = T_{k₀}⁻¹ f_H`, both normalised cocycles of
extension data, `extQ` and `pullExt`), `N = Z²(Q, A)` and `P = B²(Q, A)` are invariant under
`Γ' = ι(K)` (the pairs of `K` are compatible with `θ_G`, so `T_{α,β}` maps cocycles to cocycles and
coboundaries to coboundaries), the zero translation is a cocycle of the affine action, and
`x, y ∈ N`. The cochains of the instance are valued in `F_p^D` with `D = a` (the single argument
space), through the reindexing of `shapeMat` for the shape `[[⟨0, false, 0⟩]]`
(`Layer/LiftCochain.lean`). -/
theorem cohInst_cocycles (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens)))
    (h : (modInst T S ψL gens).Spec (some (k₀, Kgens))) :
    let I := cohInst T S ψL k₀ Kgens
    ∀ ρ α β, I.ActionsOK hT' ρ α β →
      (∀ f ∈ I.N ++ I.P ++ I.c ++ [I.x, I.y], I.IsCocycle hT' ρ (I.decCochain hT' f)) ∧
      I.Psp hT' ρ ≤ I.Nsp hT' ρ ∧
      (∀ g, ∀ f ∈ I.Nsp hT' ρ, I.act hT' α β g f ∈ I.Nsp hT' ρ) ∧
      (∀ g, ∀ f ∈ I.Psp hT' ρ, I.act hT' α β g f ∈ I.Psp hT' ρ) ∧
      (∃ ch, I.CocycleOK hT' ρ α β ch) ∧
      I.decCochain hT' I.x ∈ I.Nsp hT' ρ ∧
      I.decCochain hT' I.y ∈ I.Nsp hT' ρ := by
  dsimp only
  intro ρ α β hA
  let _ := hT.group
  let _ := hS.group
  let _ := hT'.group
  let _ := hS'.group
  obtain ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, α₀, β₀, hc₀, hk₀, -⟩ :=
    cohInst_ctx hT hS hT' hS' hrT hrS hd hcos h
  obtain ⟨hx, hy⟩ := cohInst_xy (Kgens := Kgens) hT hS hT' hS' hcT hcS hqT hqS hψ hc₀ hk₀
  have hp : (cohInst T S ψL k₀ Kgens).base.p.Prime := hcT.prime
  have hρ := cohInst_rho hA
  let _ : Group (TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :=
    IsGroupTable.group (T := (cohInst T S ψL k₀ Kgens).base.Q) hT'
  have hθ : ∀ (q : TableGroup (cohInst T S ψL k₀ Kgens).base.Q)
      (v : Fin ((cohInst T S ψL k₀ Kgens).d 0) → ZMod (cohInst T S ψL k₀ Kgens).base.p),
      ρ 0 q *ᵥ v = (extQ (fun _ _ => rfl) hqT cT).θ q v := by
    intro q v
    rw [hρ q]
    exact (congrArg (· *ᵥ v) (thetaL_spec (fun _ _ => rfl) hqT hcT q)).trans (thMat_mulVec _ _)
  have hZx : IsZ2 (fun q => ρ 0 q) (toQQ ((cohInst T S ψL k₀ Kgens).decCochain hT' (xL T))) := by
    rw [show toQQ ((cohInst T S ψL k₀ Kgens).decCochain hT' (xL T)) =
      fun q r => (extQ (fun _ _ => rfl) hqT cT).f q r from funext fun q => funext fun r => hx q r]
    exact isZ2_of_extData (extQ (fun _ _ => rfl) hqT cT) _ hθ
  have hZy : IsZ2 (fun q => ρ 0 q)
      (toQQ ((cohInst T S ψL k₀ Kgens).decCochain hT' (yL T S ψL k₀))) := by
    rw [show toQQ ((cohInst T S ψL k₀ Kgens).decCochain hT' (yL T S ψL k₀)) =
      fun q r => (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
        (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀).f q r from
      funext fun q => funext fun r => hy q r]
    exact isZ2_of_extData (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
        (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀) _ hθ
  -- the compatibility of the actions
  have hcomp : ∀ g (q : TableGroup (cohInst T S ψL k₀ Kgens).base.Q),
      α 0 g * ρ 0 ((β g)⁻¹ q) = ρ 0 q * α 0 g := by
    intro g q
    rw [hA.2.2.2 0 g ((β g)⁻¹ q), MulAut.apply_inv_self]
  have hact : ∀ g (f : (cohInst T S ψL k₀ Kgens).Cochain hT'),
      toQQ ((cohInst T S ψL k₀ Kgens).act hT' α β g f) =
        fun q r => α 0 g *ᵥ toQQ f ((β g)⁻¹ q) ((β g)⁻¹ r) :=
    fun g f => funext fun q => funext fun r => toQQ_act α β g f q r
  have hc : ∀ (r : ℕ), r < (cohInst T S ψL k₀ Kgens).base.Γgens.length →
      (cohInst T S ψL k₀ Kgens).c.getD r [] = zeroCoch T := by
    intro r hr
    have hr' : r < Kgens.length := by simpa [cohInst, CohomTransInst.equivTuple] using hr
    show (Kgens.map fun _ => zeroCoch T).getD r [] = zeroCoch T
    rw [List.getD_eq_getElem _ _ (by simpa using hr'), List.getElem_map]
  refine ⟨fun f hf => ?_, ?_, fun g f hf => ?_, fun g f hf => ?_, ⟨0, fun _ => zero_mem _,
    fun g k => ?_, fun r hr σ hσ => ?_⟩, ?_, ?_⟩
  · simp only [cohInst, CohomTransInst.equivTuple, Equiv.coe_fn_symm_mk, List.append_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    show (cohInst T S ψL k₀ Kgens).IsCocycle hT' ρ ((cohInst T S ψL k₀ Kgens).decCochain hT' f)
    rw [isCocycle_iff ρ hp]
    rcases hf with (hf | hf) | hf | hf
    · exact (mem_Nsp_iff ρ hp hρ _).1 (Submodule.mem_sup_left (Submodule.subset_span ⟨f, hf, rfl⟩))
    · obtain ⟨k, -, hk⟩ := List.mem_map.1 hf
      have hf0 : f = zeroCoch T := hk.symm
      have h0 : (cohInst T S ψL k₀ Kgens).decCochain hT' (zeroCoch T) = 0 := decCochain_zeroCoch
      rw [hf0, h0]
      exact (z2Sub _).zero_mem
    · subst hf; exact hZx
    · subst hf; exact hZy
  · show (cohInst T S ψL k₀ Kgens).Psp hT' ρ ≤ (cohInst T S ψL k₀ Kgens).Nsp hT' ρ
    rw [Psp_eq_trivial ρ]
    exact le_sup_right
  · show (cohInst T S ψL k₀ Kgens).act hT' α β g f ∈ (cohInst T S ψL k₀ Kgens).Nsp hT' ρ
    rw [mem_Nsp_iff ρ hp hρ] at hf ⊢
    rw [hact]
    exact isZ2_act (h := (β g)⁻¹) (hcomp g) hf
  · show (cohInst T S ψL k₀ Kgens).act hT' α β g f ∈ (cohInst T S ψL k₀ Kgens).Psp hT' ρ
    rw [Psp_eq_trivial ρ] at hf ⊢
    rw [mem_trivial_iff ρ hp] at hf ⊢
    rw [hact]
    exact isB2_act (h := (β g)⁻¹) (hcomp g) hf
  · have h0 : (cohInst T S ψL k₀ Kgens).act hT' α β g 0 = 0 := by
      funext q
      simp [CohomTransInst.act]
    show (0 : (cohInst T S ψL k₀ Kgens).Cochain hT') -
      (0 + (cohInst T S ψL k₀ Kgens).act hT' α β g 0) ∈ (cohInst T S ψL k₀ Kgens).Psp hT' ρ
    rw [h0, add_zero, sub_zero]
    exact zero_mem _
  · show (0 : (cohInst T S ψL k₀ Kgens).Cochain hT') -
      (cohInst T S ψL k₀ Kgens).decCochain hT' ((cohInst T S ψL k₀ Kgens).c.getD r []) ∈
        (cohInst T S ψL k₀ Kgens).Psp hT' ρ
    have h0 : (cohInst T S ψL k₀ Kgens).decCochain hT' (zeroCoch T) = 0 := decCochain_zeroCoch
    rw [hc r hr, h0, sub_zero]
    exact zero_mem _
  · exact (mem_Nsp_iff ρ hp hρ _).2 hZx
  · exact (mem_Nsp_iff ρ hp hρ _).2 hZy

omit hT hS hT' hS' hrT hrS in
/-- The dimension of the coefficient module of the instance is `a`. -/
theorem cohInst_D : (cohInst T S ψL k₀ Kgens).D = (basisL T).length := by
  simp [cohInst, CohomTransInst.equivTuple, CohomTransInst.D, shapeDim, compDim,
    CohomTransInst.d]

/-- **The cochain data of the instance of `group:h2-transport`**: the listed vectors and cochains
are well formed, the coefficient module is `A` itself (`P_B = 0`, `N_B = A`), and the cocycle data
of `cohInst_cocycles`. -/
theorem cohInst_cochains (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens)))
    (h : (modInst T S ψL gens).Spec (some (k₀, Kgens))) :
    let I := cohInst T S ψL k₀ Kgens
    (∀ v ∈ I.PB ++ I.NB, WellFormedVec I.base.p 1 I.D v) ∧
    (∀ f ∈ I.N ++ I.P ++ I.c ++ [I.x, I.y],
      f.length = I.base.Q.length ^ I.j ∧ ∀ v ∈ f, WellFormedVec I.base.p 1 I.D v) ∧
    (I.PBsp ≤ I.NBsp ∧ ∀ ρ α β, I.ActionsOK hT' ρ α β →
      (∀ q, I.NBsp.map (Matrix.toLin' (I.LQ hT' ρ q)) ≤ I.NBsp ∧
        I.PBsp.map (Matrix.toLin' (I.LQ hT' ρ q)) ≤ I.PBsp) ∧
      ∀ g, I.NBsp.map (Matrix.toLin' (I.LΓ α g)) ≤ I.NBsp ∧
        I.PBsp.map (Matrix.toLin' (I.LΓ α g)) ≤ I.PBsp) ∧
    (∀ ρ α β, I.ActionsOK hT' ρ α β →
      (∀ f ∈ I.N ++ I.P ++ I.c ++ [I.x, I.y], I.IsCocycle hT' ρ (I.decCochain hT' f)) ∧
      I.Psp hT' ρ ≤ I.Nsp hT' ρ ∧
      (∀ g, ∀ f ∈ I.Nsp hT' ρ, I.act hT' α β g f ∈ I.Nsp hT' ρ) ∧
      (∀ g, ∀ f ∈ I.Psp hT' ρ, I.act hT' α β g f ∈ I.Psp hT' ρ) ∧
      (∃ ch, I.CocycleOK hT' ρ α β ch) ∧
      I.decCochain hT' I.x ∈ I.Nsp hT' ρ ∧
      I.decCochain hT' I.y ∈ I.Nsp hT' ρ) := by
  intro I
  let _ := hT.group
  obtain ⟨cT, hcT, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    modInst_ctx hT hS hT' hS' hrT hrS hd hcos
  have hp0 : 0 < primeL T := hcT.prime.pos
  have := Fact.mk hcT.prime
  have hD : I.D = (basisL T).length := cohInst_D
  have : Fact I.base.p.Prime := Fact.mk hcT.prime
  have hNB : I.NBsp = ⊤ := spanVecs_kernel_zero hD
  have hPB : I.PBsp = ⊥ := by
    show spanVecs _ _ [] = ⊥
    simp [spanVecs]
  refine ⟨fun v hv => ?_, fun f hf => ?_, ⟨by rw [hPB]; exact bot_le, fun ρ α β _ =>
    ⟨fun q => ⟨by rw [hNB]; exact le_top, by rw [hPB, Submodule.map_bot]⟩,
      fun g => ⟨by rw [hNB]; exact le_top, by rw [hPB, Submodule.map_bot]⟩⟩⟩,
    cohInst_cocycles hT hS hT' hS' hrT hrS hd hcos h⟩
  · rw [hD]
    simp only [I, cohInst, CohomTransInst.equivTuple, Equiv.coe_fn_symm_mk, List.nil_append] at hv
    exact FpLA.kernel_wellFormed (p := primeL T) _ _ _ v hv
  · have hlen : I.base.Q.length ^ I.j = (desc T).length * (desc T).length := by
      show (desc T).length ^ 2 = _
      ring
    rw [hlen, hD]
    simp only [I, cohInst, CohomTransInst.equivTuple, Equiv.coe_fn_symm_mk, List.append_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with (hf | hf) | hf | hf
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hf
      exact ⟨by simp, fun w hw => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hw
        exact chunkV_wf hp0 _ _⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hf
      refine ⟨by simp [zeroCoch], fun w hw => ?_⟩
      simp only [zeroCoch, List.mem_replicate] at hw
      rw [hw.2]
      refine ⟨by simp, fun e he => ?_⟩
      rw [List.mem_replicate] at he
      rw [he.2]
      exact ⟨rfl, fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact hp0⟩
    · subst hf
      exact ⟨by simp [xL], fun w hw => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hw
        exact fV_wf T hp0 _ _⟩
    · subst hf
      exact ⟨by simp [yL], fun w hw => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.1 hw
        exact fixV_wf hp0 _⟩

/-- **The instance of `group:h2-transport` is valid** (`group:main`), for a nonempty coset
`k₀ K` of compatible pairs: `K` acts faithfully on `G ⊔ Q` (`iotaL`), on `Q` by automorphisms and
on `A = F_p^a` compatibly with `θ_G` (`cohInst_actions`); the cochain data are those of
`cohInst_cochains`. -/
theorem cohInst_valid (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens)))
    (h : (modInst T S ψL gens).Spec (some (k₀, Kgens))) :
    (cohInst T S ψL k₀ Kgens).Valid := by
  let _ := hT.group
  let _ := hT'.group
  obtain ⟨cT, hcT, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3⟩ :=
    modInst_ctx hT hS hT' hS' hrT hrS hd hcos
  obtain ⟨ρ, α, β, hA⟩ := cohInst_actions hT hS hT' hS' hrT hrS hd hcos h
  obtain ⟨hwf, hcwf, hcoeff, hsub⟩ := cohInst_cochains hT hS hT' hS' hrT hrS hd hcos h
  have := Fact.mk hcT.prime
  obtain ⟨w', -, -, -, gs', hgs'R, -, -⟩ := h hT' _ _ _ h1 h2 h3
  have hD : (cohInst T S ψL k₀ Kgens).D = (basisL T).length := by
    simp [cohInst, CohomTransInst.equivTuple, CohomTransInst.D, shapeDim, compDim,
      CohomTransInst.d]
  refine ⟨⟨hcT.prime, hT', ⟨fun q hq => List.mem_range.1 hq, ?_⟩, ?_, by
      simp [cohInst, CohomTransInst.equivTuple], ⟨β, hA.2.2.1⟩⟩,
    Or.inr rfl, ?_, fun h => by simp [cohInst, CohomTransInst.equivTuple] at h,
    fun _ => ⟨rfl, rfl, rfl, ?_⟩,
    ⟨ρ, α, β, hA⟩, hwf, hcwf, hcoeff, hsub, ?_⟩
  · exact (eq_top_iff.2 fun x _ => Subgroup.subset_closure (List.mem_range.2 x.2) :
      Subgroup.closure {x : TableGroup (desc T) | x.1 ∈ List.range (desc T).length} = ⊤)
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 (show l ∈ Kgens.map (iotaL T) from hl)
    obtain ⟨x, -, hx⟩ := forall₂_exists_left hgs'R hk
    exact ⟨_, iotaL_spec (fun _ _ => rfl) hcT hx.1 hx.2⟩
  · intro c hc f hf
    simp only [cohInst, CohomTransInst.equivTuple, Equiv.coe_fn_symm_mk, List.map_cons,
      List.map_nil, List.mem_singleton] at hc
    subst hc
    simp only [List.mem_singleton] at hf
    subst hf
    exact ⟨by simp [cohInst, CohomTransInst.equivTuple], rfl⟩
  · have : Fact (cohInst T S ψL k₀ Kgens).base.p.Prime := Fact.mk hcT.prime
    exact spanVecs_kernel_zero hD
  · show primeL T ^ [(basisL T).length].sum ≤ T.length
    simpa using pow_le_length_of_coordSpec hcT

/-- **The transporter of the instance of `group:h2-transport`, in pairs** (`group:extension`, `group:main`). With the coordinates of the two tables (`extQ`; `θ_H ∘ ψ̄` and `f_H ∘ ψ̄` through the
quotient isomorphism `ψ̄`), the witness `k₀ = (α₀, β₀)` of `group:module-transport` and
`y = T_{k₀}⁻¹ f_H` (the cocycle of `pullExt`):

* the group `K` generated by the listed pairs is the group of compatible pairs `(A, β)` with `θ_G`
  on both sides, `β ∈ Aut(Q)`;
* the group `Γ'` of the instance is `ι(K)`, and the transporter of the instance consists of the
  `ι(A, β)` for which `group:lift-equation` from `(θ_G, f_G)` to `(θ_G, y)` is solvable.

The proof: `K = {h ∈ ⊤ × Aut(Q) | k₀ h compatible}` by the specification of
`group:module-transport`, and `k₀ h` is compatible exactly when `h` is compatible with `θ_G` on
both sides; `Γ' = ι(K)` (`genGroup_eq_map_of_forall₂`, `iotaL_spec`); with the actions of
`cohInst_actions` and `ĉ = 0`, the instance's `P` is the space of coboundaries (`P_B = 0`,
`N_B = A`), its action is `T_{A, β} f = A f(β⁻¹ ·, β⁻¹ ·)` in the coordinates `D = a`, and
`T_{A, β} f_G - y` is a coboundary exactly when `group:lift-equation` is solvable
(`GroupIsoSec.lift_solvable_iff`); `x` and `y` decode to `f_G` and `y` (`fV_spec`, and
`FpLA.solve_some` for `α₀⁻¹`). -/
theorem cohInst_sem (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens)))
    (h : (modInst T S ψL gens).Spec (some (k₀, Kgens))) :
    letI := hT.group; letI := hS.group; letI := hT'.group; letI := hS'.group
    ∃ (cT : eachar (TableGroup T) ≃* Multiplicative (Fin (basisL T).length → ZMod (primeL T)))
      (_ : CoordSpec cT)
      (cS : eachar (TableGroup S) ≃* Multiplicative (Fin (basisL T).length → ZMod (primeL T)))
      (_ : CoordSpec cS)
      (qT : TableGroup (desc T) ≃* TableGroup T ⧸ eachar (TableGroup T)) (hqT : QuotSpec qT)
      (qS : TableGroup (desc S) ≃* TableGroup S ⧸ eachar (TableGroup S)) (hqS : QuotSpec qS)
      (ψ : TableIso hT' hS') (_ : Represents (n := (desc T).length) (m := (desc S).length) ψL ψ)
      (α₀ : (Fin (basisL T).length → ZMod (primeL T)) ≃+ (Fin (basisL T).length → ZMod (primeL T)))
      (β₀ : TableGroup (desc T) ≃* TableGroup (desc T))
      (hc₀ : ∀ q u, α₀ ((extQ (fun _ _ => rfl) hqT cT).θ q u) =
        (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom).θ (β₀ q) (α₀ u))
      (_ : decMat (decFp (primeL T)) (basisL T).length (basisL T).length k₀.1 =
          thMat (α₀.toAddMonoidHom : AddMonoid.End _) ∧
        PermRep (desc T).length k₀.2 (MulAut.toPerm (M := TableGroup (desc T)) β₀))
      (K : Subgroup (GL (Fin (basisL T).length) (ZMod (primeL T)) ×
        Equiv.Perm (Fin (desc T).length))),
      (∀ x, x ∈ K ↔ ∃ β : TableGroup (desc T) ≃* TableGroup (desc T),
        MulAut.toPerm (M := TableGroup (desc T)) β = x.2 ∧
        ∀ q u, (x.1 : Matrix _ _ _) *ᵥ (extQ (fun _ _ => rfl) hqT cT).θ q u =
          (extQ (fun _ _ => rfl) hqT cT).θ (β q) ((x.1 : Matrix _ _ _) *ᵥ u)) ∧
      ∀ out, (cohInst T S ψL k₀ Kgens).Spec out →
        TransOutSpec (K.map (iotaHom (T := T) (n := (desc T).length) cT))
          {σ | ∃ x ∈ K, iotaHom cT x = σ ∧ ∃ β : TableGroup (desc T) ≃* TableGroup (desc T),
            MulAut.toPerm (M := TableGroup (desc T)) β = x.2 ∧
            ∃ b : TableGroup (desc T) → Fin (basisL T).length → ZMod (primeL T), ∀ q r,
              b q + (extQ (fun _ _ => rfl) hqT cT).θ (β q) (b r) - b (q * r) =
                (x.1 : Matrix _ _ _) *ᵥ (extQ (fun _ _ => rfl) hqT cT).f q r -
                  (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
                    (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀).f (β q) (β r)} out := by
  let _ := hT.group
  let _ := hS.group
  let _ := hT'.group
  let _ := hS'.group
  obtain ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, α₀, β₀, hc₀, hk₀, K, hK, hΓ, hgen⟩ :=
    cohInst_ctx hT hS hT' hS' hrT hrS hd hcos h
  refine ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, α₀, β₀, hc₀, hk₀, K, hK, fun out hout => ?_⟩
  obtain ⟨ρ, α, β, hA⟩ := cohInst_actions hT hS hT' hS' hrT hrS hd hcos h
  obtain ⟨hx, hy⟩ := cohInst_xy (Kgens := Kgens) hT hS hT' hS' hcT hcS hqT hqS hψ hc₀ hk₀
  have hp : (cohInst T S ψL k₀ Kgens).base.p.Prime := hcT.prime
  have hρ := cohInst_rho hA
  let _ : Group (TableGroup (cohInst T S ψL k₀ Kgens).base.Q) :=
    IsGroupTable.group (T := (cohInst T S ψL k₀ Kgens).base.Q) hT'
  have hι := iotaHom_injective (T := T) (n := (desc T).length) cT
  have hθ : ∀ (q : TableGroup (cohInst T S ψL k₀ Kgens).base.Q)
      (v : Fin ((cohInst T S ψL k₀ Kgens).d 0) → ZMod (cohInst T S ψL k₀ Kgens).base.p),
      ρ 0 q *ᵥ v = (extQ (fun _ _ => rfl) hqT cT).θ q v := by
    intro q v
    rw [hρ q]
    exact (congrArg (· *ᵥ v) (thetaL_spec (fun _ _ => rfl) hqT hcT q)).trans (thMat_mulVec _ _)
  have hspec := transOutSpec_of_eq hΓ (hout hT' ρ α β hA 0 (cohInst_cocycleOK_zero ρ α β))
  refine transOutSpec_congr (fun σ hσ => ?_) hspec
  have hσΓ : σ ∈ (cohInst T S ψL k₀ Kgens).base.Γ := hΓ ▸ hσ
  -- the pair of `σ`
  have hxK : kOfΓ hι hΓ ⟨σ, hσΓ⟩ ∈ K := kOfΓ_mem hι hΓ _
  have hιx : iotaHom cT (kOfΓ hι hΓ ⟨σ, hσΓ⟩) = σ := iota_kOfΓ hι hΓ _
  have hαg := cohInst_alpha hι hΓ hgen hA ⟨σ, hσΓ⟩
  have hβg := cohInst_beta hι hΓ hgen hA ⟨σ, hσΓ⟩
  -- the transporter condition is the solvability of the lift equation
  have hmem : (cohInst T S ψL k₀ Kgens).act hT' α β ⟨σ, hσΓ⟩
        ((cohInst T S ψL k₀ Kgens).decCochain hT' (cohInst T S ψL k₀ Kgens).x) +
        (0 : (cohInst T S ψL k₀ Kgens).base.Γ → (cohInst T S ψL k₀ Kgens).Cochain hT') ⟨σ, hσΓ⟩ -
        (cohInst T S ψL k₀ Kgens).decCochain hT' (cohInst T S ψL k₀ Kgens).y ∈
        (cohInst T S ψL k₀ Kgens).Psp hT' ρ ↔
      ∃ b : TableGroup (desc T) → Fin (basisL T).length → ZMod (primeL T), ∀ q r,
        b q + (extQ (fun _ _ => rfl) hqT cT).θ (β ⟨σ, hσΓ⟩ q) (b r) - b (q * r) =
          ((kOfΓ hι hΓ ⟨σ, hσΓ⟩).1 : Matrix _ _ _) *ᵥ (extQ (fun _ _ => rfl) hqT cT).f q r -
            (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
              (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀).f (β ⟨σ, hσΓ⟩ q) (β ⟨σ, hσΓ⟩ r) := by
    rw [Psp_eq_trivial ρ, mem_trivial_iff ρ hp]
    have hF : toQQ ((cohInst T S ψL k₀ Kgens).act hT' α β ⟨σ, hσΓ⟩
          ((cohInst T S ψL k₀ Kgens).decCochain hT' (cohInst T S ψL k₀ Kgens).x) +
          (0 : (cohInst T S ψL k₀ Kgens).base.Γ → (cohInst T S ψL k₀ Kgens).Cochain hT')
            ⟨σ, hσΓ⟩ -
          (cohInst T S ψL k₀ Kgens).decCochain hT' (cohInst T S ψL k₀ Kgens).y) =
        fun q r => ((kOfΓ hι hΓ ⟨σ, hσΓ⟩).1 : Matrix _ _ _) *ᵥ
            (extQ (fun _ _ => rfl) hqT cT).f ((β ⟨σ, hσΓ⟩).symm q) ((β ⟨σ, hσΓ⟩).symm r) -
          (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
            (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀).f q r := by
      funext q r
      have hx' : ∀ q r : TableGroup (cohInst T S ψL k₀ Kgens).base.Q,
          toQQ ((cohInst T S ψL k₀ Kgens).decCochain hT' (cohInst T S ψL k₀ Kgens).x) q r =
          (extQ (fun _ _ => rfl) hqT cT).f q r := hx
      have e1 := toQQ_act α β ⟨σ, hσΓ⟩
        ((cohInst T S ψL k₀ Kgens).decCochain hT' (cohInst T S ψL k₀ Kgens).x) q r
      rw [hαg, hx'] at e1
      have e2 : toQQ ((cohInst T S ψL k₀ Kgens).decCochain hT' (cohInst T S ψL k₀ Kgens).y) q r =
          (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
            (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀).f q r := hy q r
      have hsum : ∀ a b c : (cohInst T S ψL k₀ Kgens).Cochain hT',
          toQQ (a + b - c) q r = toQQ a q r + toQQ b q r - toQQ c q r := fun _ _ _ => rfl
      have h0 : toQQ ((0 : (cohInst T S ψL k₀ Kgens).base.Γ →
          (cohInst T S ψL k₀ Kgens).Cochain hT') ⟨σ, hσΓ⟩) q r = 0 := rfl
      rw [hsum, e1, e2, h0, add_zero]
      rfl
    rw [hF]
    exact isB2_iff_lift (extQ (fun _ _ => rfl) hqT cT)
      (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
        (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀) (fun q => ρ 0 q) hθ _ (β ⟨σ, hσΓ⟩)
  constructor
  · rintro ⟨g, hg, hgT⟩
    obtain rfl : g = ⟨σ, hσΓ⟩ := Subtype.ext hg
    refine ⟨_, hxK, hιx, β ⟨σ, hσΓ⟩, Equiv.ext fun q => hβg q, (hmem.1 hgT)⟩
  · rintro ⟨x', hx'K, hιx', β', hβ', b, hb⟩
    obtain rfl : x' = kOfΓ hι hΓ ⟨σ, hσΓ⟩ := hι (hιx'.trans hιx.symm)
    obtain rfl : β' = β ⟨σ, hσΓ⟩ := MulEquiv.ext fun q =>
      (congrArg (fun e : Equiv.Perm (TableGroup (desc T)) => e q) hβ').trans (hβg q).symm
    exact ⟨⟨σ, hσΓ⟩, rfl, hmem.2 ⟨b, hb⟩⟩

/-- **No liftable pair: `G ≇ H`** (`group:main`). An isomorphism `G → H`, composed with the
coordinates and with `k₀⁻¹` (`pullEquiv`), is an isomorphism of extensions from `(θ_G, f_G)` to
`(θ_G, y)` preserving the kernel; its pair `(A, β)` lies in `K` and solves `group:lift-equation`
(`compat_of_iso`), so `ι(A, β)` lies in the transporter (`cohInst_sem`). -/
theorem cohInst_none (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens)))
    (h : (modInst T S ψL gens).Spec (some (k₀, Kgens))) (h2 : (cohInst T S ψL k₀ Kgens).Spec none) :
    IsEmpty (TableIso hT hS) := by
  let _ := hT.group
  let _ := hS.group
  let _ := hT'.group
  let _ := hS'.group
  obtain ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, α₀, β₀, hc₀, -, K, hK, hspec⟩ :=
    cohInst_sem hT hS hT' hS' hrT hrS hd hcos h
  have hnone := hspec none h2
  have : NeZero (primeL T) := ⟨hcT.prime.ne_zero⟩
  refine ⟨fun φ => ?_⟩
  set EH := extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom
  set ET := extQ (fun _ _ => rfl) hqT cT
  let Φ : ExtGroup ET ≃* ExtGroup (pullExt EH ET.θ α₀ β₀ hc₀) :=
    (eqvQ (fun _ _ => rfl) hqT cT).symm.trans (φ.trans ((eqvQ (fun _ _ => rfl) hqS cS).trans
      ((comapEquiv _ ψ).symm.trans (pullEquiv EH ET.θ α₀ β₀ hc₀).symm)))
  have hA : ∀ u, (Φ (GroupIsoSec.ExtGroup.mk _ u 1)).snd = 1 := by
    intro u
    have e1 := eqvQ_symm_mk_one (fun _ _ => rfl) hqT cT u
    have hmem : φ ((eqvQ (fun _ _ => rfl) hqT cT).symm (GroupIsoSec.ExtGroup.mk _ u 1)) ∈
        eachar (TableGroup S) := by
      rw [e1, ← map_eachar φ]
      exact ⟨_, (cT.symm _).2, rfl⟩
    have h2' := (eqvQ_snd_eq_one_iff (fun _ _ => rfl) hqS cS _).2 hmem
    set y := (comapEquiv _ ψ).symm ((eqvQ (fun _ _ => rfl) hqS cS)
      (φ ((eqvQ (fun _ _ => rfl) hqT cT).symm (GroupIsoSec.ExtGroup.mk _ u 1))))
    have hy : y.snd = 1 := by
      show ψ.symm (_ : GroupIsoSec.ExtGroup _).snd = 1
      rw [h2', map_one]
    have e2 := pullEquiv_apply EH ET.θ α₀ β₀ hc₀ ((pullEquiv EH ET.θ α₀ β₀ hc₀).symm y)
    rw [MulEquiv.apply_symm_apply] at e2
    have e3 := congrArg GroupIsoSec.ExtGroup.snd e2
    rw [hy] at e3
    exact (MulEquiv.map_eq_one_iff β₀).1 e3.symm
  obtain ⟨α, β, b, -, hcomp, hlift⟩ := compat_of_iso Φ hA
  have hxK : ((glOf α, MulAut.toPerm (M := TableGroup (desc T)) β) :
      GL (Fin (basisL T).length) (ZMod (primeL T)) × Equiv.Perm (Fin (desc T).length)) ∈ K := by
    refine (hK _).2 ⟨β, rfl, fun q u => ?_⟩
    exact (glOf_mulVec α _).trans ((hcomp q u).trans (congrArg _ (glOf_mulVec α u).symm))
  refine hnone _ ⟨_, hxK, rfl⟩ ⟨_, hxK, rfl, β, rfl, b, fun q r => ?_⟩
  exact (hlift q r).trans (congrArg (fun v => v - _) (glOf_mulVec α _).symm)

/-- **The lifted isomorphism** (`group:main`). For the witness `w = ι(α_k, g_k)` of the
transporter, `T_k f_G - y` is a coboundary, so `group:lift-equation` from `(θ_G, f_G)` to
`(θ_G, y)` has a solution `b` (`GroupIsoSec.lift_solvable_iff`), found by `liftSol`; with
`k₀ = (α₀, g₀)`, `liftIsoOut` lists the isomorphism
`u s(q) ↦ c_H⁻¹(α₀ (α_k u + b(q))) s_H(ψ̄ g₀ g_k q)` (`GroupIsoSec.gq17_iso_iff`).

The proof: by `cohInst_sem` the witness is `ι(A, β)` with `(A, β) ∈ K` and
`group:lift-equation` solvable; `decA_spec`, `decG_spec` decode `(A, β)` from `w`; `yL` decodes to
the cocycle `y` of `pullExt` (`cohInst_xy`); the solution `liftSol T A g y` solves
`group:lift-equation` (`liftSol_spec`); and `liftL` lists the composite
`eqvQ_S⁻¹ ∘ comapEquiv ∘ pullEquiv ∘ extMap ∘ eqvQ_T` (`liftL_represents`). -/
theorem cohInst_some (hd : dimsOK T S = true) (hcos : IsoCosetSpec hT' hS' (some (ψL, gens)))
    {w : List ℕ} {gs : List (List ℕ)}
    (h : (modInst T S ψL gens).Spec (some (k₀, Kgens)))
    (h2 : (cohInst T S ψL k₀ Kgens).Spec (some (w, gs))) :
    ∃ ψ : TableIso hT hS, Represents (n := T.length) (m := S.length) (liftIsoOut T S ψL k₀ w) ψ := by
  let _ := hT.group
  let _ := hS.group
  let _ := hT'.group
  let _ := hS'.group
  obtain ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, α₀, β₀, hc₀, hk₀, K, hK, hspec⟩ :=
    cohInst_sem hT hS hT' hS' hrT hrS hd hcos h
  obtain ⟨w', hw'rep, -, ⟨x, hxK, hιx, βx, hβx, b, hb⟩, -⟩ := hspec _ h2
  have := Fact.mk hcT.prime
  have hp0 : 0 < primeL T := hcT.prime.pos
  subst hιx
  have hA : decMat (decFp (primeL T)) (basisL T).length (basisL T).length (decA T w) =
      (x.1 : Matrix _ _ _) := decA_spec hcT hw'rep
  have hG : PermRep (desc T).length (decG T w) x.2 := decG_spec hw'rep
  have hg : ∀ q : TableGroup (desc T), (decG T w).getD q.1 0 = (βx q).1 := fun q =>
    (hG.2 q).trans (by rw [← hβx]; rfl)
  obtain ⟨-, hy⟩ := cohInst_xy (Kgens := Kgens) hT hS hT' hS' hcT hcS hqT hqS hψ hc₀ hk₀
  have hyL : ∀ q r : TableGroup (desc T), decVec (decFp (primeL T)) (basisL T).length
      ((yL T S ψL k₀).getD (q.1 * (desc T).length + r.1) []) =
      (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
        (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀).f q r := fun q r =>
    (toQQ_decCochain (S := S) (ψL := ψL) (k₀ := k₀) (Kgens := Kgens) (hQ := hT')
      (yL T S ψL k₀) q r).symm.trans (hy q r)
  have hθ : ∀ (q : TableGroup (desc T)) (v : Fin (basisL T).length → ZMod (primeL T)),
      decMat (decFp (primeL T)) (basisL T).length (basisL T).length (thetaL T q.1) *ᵥ v =
        (extQ (fun _ _ => rfl) hqT cT).θ q v := fun q v => by
    rw [thetaL_spec (fun _ _ => rfl) hqT hcT q, thMat_mulVec]
  have hf : ∀ q r : TableGroup (desc T),
      decVec (decFp (primeL T)) (basisL T).length (fV T q.1 r.1) =
        (extQ (fun _ _ => rfl) hqT cT).f q r :=
    fV_spec (fun _ _ => rfl) hqT hcT (fun _ _ => rfl)
  -- the solution listed by `liftSol`
  have hsol := liftSol_spec (Q := desc T) rfl rfl rfl (fun _ _ => rfl) (decA T w) (decG T w)
    (yL T S ψL k₀) (velt_yL_lt T S ψL k₀ hp0) βx hg ⟨b, fun q s => by
      rw [hθ, hA, hf, hyL]; exact hb q s⟩
  have hb' : ∀ q s : TableGroup (desc T),
      bF (decVec (decFp (primeL T)) ((desc T).length * (basisL T).length)
          (liftSol T (decA T w) (decG T w) (yL T S ψL k₀))) q +
        (extQ (fun _ _ => rfl) hqT cT).θ (βx q)
          (bF (decVec (decFp (primeL T)) ((desc T).length * (basisL T).length)
            (liftSol T (decA T w) (decG T w) (yL T S ψL k₀))) s) -
        bF (decVec (decFp (primeL T)) ((desc T).length * (basisL T).length)
          (liftSol T (decA T w) (decG T w) (yL T S ψL k₀))) (q * s) =
      glEquiv x.1 ((extQ (fun _ _ => rfl) hqT cT).f q s) -
        (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
          (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀).f (βx q) (βx s) := by
    intro q s
    have e := hsol q s
    rw [hθ, hA, hf, hyL] at e
    exact e
  -- the compatibility of the pair
  obtain ⟨β', hβ', hcx⟩ := (hK x).1 hxK
  obtain rfl : β' = βx := MulEquiv.ext fun q =>
    congrArg (fun e : Equiv.Perm (TableGroup (desc T)) => e q) (hβ'.trans hβx.symm)
  obtain ⟨F, hF⟩ := (gq17_iso_iff (E := extQ (fun _ _ => rfl) hqT cT)
    (E' := pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
      (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀) (glEquiv x.1) β'
    (bF (decVec (decFp (primeL T)) ((desc T).length * (basisL T).length)
      (liftSol T (decA T w) (decG T w) (yL T S ψL k₀))))).2 ⟨fun q u => hcx q u, hb'⟩
  let Φ : TableGroup T ≃* TableGroup S :=
    (eqvQ (fun _ _ => rfl) hqT cT).trans (F.trans
      ((pullEquiv (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
        (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀).trans
        ((comapEquiv _ ψ).trans (eqvQ (fun _ _ => rfl) hqS cS).symm)))
  refine ⟨Φ, ?_⟩
  unfold liftIsoOut
  refine liftL_represents (fun _ _ => rfl) (fun _ _ => rfl) hqT hqS hcT hcS _ _ _ _
    (fun q => ψ (β₀ (β' q))) (fun q => ?_) Φ (fun y => ?_)
  · rw [List.getD_eq_getElem _ _ (by simpa using q.2), List.getElem_map, List.getElem_range]
    show ψL.getD (k₀.2.getD ((decG T w).getD q.1 0) 0) 0 = _
    rw [hg q, hk₀.2.2 (β' q)]
    exact hψ.2 _
  · show (eqvQ (fun _ _ => rfl) hqS cS).symm ((comapEquiv _ ψ) ((pullEquiv _ _ α₀ β₀ hc₀)
      (F (eqvQ (fun _ _ => rfl) hqT cT y)))) = _
    congr 1
    rw [comapEquiv_apply, pullEquiv_apply, hF]
    refine ExtGroup.ext ?_ rfl
    simp only [ExtGroup.fst_mk, extMap, hk₀.1, hA]
    exact (thMat_mulVec (α₀.toAddMonoidHom :
      AddMonoid.End (Fin (basisL T).length → ZMod (primeL T))) _).symm

end Specs

set_option maxHeartbeats 400000 in
/-- **The lifts of the stabilizer generators** (`group:main`), with `G` on both sides and
`ψ̄ = 1`: the transporter is the coset of the pairs `(α, β)` with `[T_{α,β} f_G] = [f_G]` (the
image of `pairOfAut`, by `GroupIsoSec.gq17_iso_iff` and `GroupIsoSec.lift_solvable_iff`); its
source stabilizer is that image, and `liftAutOut` lifts each stabilizer generator `ι(α_h, g_h)` to
the automorphism `u s(q) ↦ c⁻¹(α_h u + b(q)) s(g_h q)`.

The proof: by `cohInst_sem` (with `S = T`) a stabilizer generator `ι(A, β)` with witness
`ι(A_w, β_w)` gives isomorphisms `F_w`, `F_{wh}` from `(θ_G, f_G)` to `(θ_G, y)`, and
`F_w⁻¹ F_{wh}` is an automorphism of `(θ_G, f_G)` with pair `(A, β)` (`extMap_trans`,
`extMap_symm`), so `group:lift-equation` from `(θ_G, f_G)` to itself is solvable and `liftSol`,
`liftL` give the automorphism (as in `cohInst_some`); conversely the pair of every automorphism `τ`
of `G`, in coordinates (`iso_pair`), lies in `K` and `w ι(pair τ)` in the transporter, so it lies in
the stabilizer; the map `coordPair` from `MulAut E(G) × MulAut (G / E(G))` to pairs in coordinates
is an injective homomorphism sending `pairOfAut` to the coordinate pairs (`coordPair_pairOfAut`). -/
theorem cohInst_self_lifts {T : CayleyTable} (hT : IsGroupTable T) (hT' : IsGroupTable (desc T))
    (hrT : hasRad T = true) {gens : List (List ℕ)} {k₀ : FMat × List ℕ}
    {Kgens : List (FMat × List ℕ)} (hcos : IsoCosetSpec hT' hT' (some (List.range (desc T).length, gens)))
    {w : List ℕ} {gs : List (List ℕ)}
    (h : (modInst T T (List.range (desc T).length) gens).Spec (some (k₀, Kgens)))
    (h2 : (cohInst T T (List.range (desc T).length) k₀ Kgens).Spec (some (w, gs))) :
    letI := hT.group
    ∃ lifts : List (TableAut hT),
      List.Forall₂ (fun (l : List ℕ) (σ : TableAut hT) =>
        Represents (n := T.length) (m := T.length) l σ) (gs.map (liftAutOut T)) lifts ∧
      (pairOfAut (G := TableGroup T)).range ≤
        Subgroup.closure (pairOfAut (G := TableGroup T) '' {σ | σ ∈ lifts}) := by
  let _ := hT.group
  let _ := hT'.group
  have hd : dimsOK T T = true := by simp [dimsOK]
  obtain ⟨cT, hcT, cS, hcS, qT, hqT, qS, hqS, ψ, hψ, α₀, β₀, hc₀, hk₀, K, hK, hspec⟩ :=
    cohInst_sem hT hT hT' hT' hrT hrT hd hcos h
  obtain ⟨w', -, -, hw'S, gs', hgs, hgsH, hcl⟩ := hspec _ h2
  have := Fact.mk hcT.prime
  have hp0 := hcT.prime.pos
  have hι : Function.Injective (iotaHom (T := T) (n := (desc T).length) cT) :=
    iotaHom_injective cT
  have hθ : ∀ (q : TableGroup (desc T)) (v : Fin (basisL T).length → ZMod (primeL T)),
      decMat (decFp (primeL T)) (basisL T).length (basisL T).length (thetaL T q.1) *ᵥ v =
        (extQ (fun _ _ => rfl) hqT cT).θ q v := fun q v => by
    rw [thetaL_spec (fun _ _ => rfl) hqT hcT q, thMat_mulVec]
  have hf : ∀ q r : TableGroup (desc T),
      decVec (decFp (primeL T)) (basisL T).length (fV T q.1 r.1) =
        (extQ (fun _ _ => rfl) hqT cT).f q r :=
    fV_spec (fun _ _ => rfl) hqT hcT (fun _ _ => rfl)
  -- the pairs of `K` that lift from `(θ_G, f_G)` to `(θ_G, y)` give isomorphisms of extensions
  have isoY : ∀ x ∈ K, ∀ β : TableGroup (desc T) ≃* TableGroup (desc T),
      MulAut.toPerm (M := TableGroup (desc T)) β = x.2 →
      ∀ b : TableGroup (desc T) → Fin (basisL T).length → ZMod (primeL T), (∀ q r,
        b q + (extQ (fun _ _ => rfl) hqT cT).θ (β q) (b r) - b (q * r) =
          (x.1 : Matrix _ _ _) *ᵥ (extQ (fun _ _ => rfl) hqT cT).f q r -
            (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
              (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀).f (β q) (β r)) →
      ∃ F : ExtGroup (extQ (fun _ _ => rfl) hqT cT) ≃*
          ExtGroup (pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
            (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀),
        ∀ y, F y = extMap _ _ (glEquiv x.1 : (Fin (basisL T).length → ZMod (primeL T)) →+ _)
          β.toMonoidHom b y := by
    intro x hx β hβ b hb
    obtain ⟨β', hβ', hcx⟩ := (hK x).1 hx
    obtain rfl : β' = β := MulEquiv.ext fun q =>
      congrArg (fun e : Equiv.Perm (TableGroup (desc T)) => e q) (hβ'.trans hβ.symm)
    obtain ⟨F, hF⟩ := (gq17_iso_iff (E := extQ (fun _ _ => rfl) hqT cT)
      (E' := pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
        (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀) (glEquiv x.1) β' b).2
      ⟨fun q u => hcx q u, hb⟩
    exact ⟨F, fun y => congrFun hF y⟩
  -- the witness
  obtain ⟨xw, hxwK, hιxw, βw, hβw, bw, hbw⟩ := hw'S
  obtain ⟨Fw, hFw⟩ := isoY xw hxwK βw hβw bw hbw
  -- the lifts of the generators
  have hex : ∀ (l : List ℕ) (g : Equiv.Perm (Fin (T.length + (desc T).length))),
      PermRep (T.length + (desc T).length) l g → g ∈ gs' →
      ∃ τ : TableAut hT, Represents (n := T.length) (m := T.length) (liftAutOut T l) τ ∧
        iotaHom (T := T) (n := (desc T).length) cT
          (coordPair cT qT (pairOfAut (G := TableGroup T) τ)) = g := by
    intro l g hl hg
    obtain ⟨xg, hxgK, rfl⟩ := hgsH g hg
    obtain ⟨-, x'', hx''K, hιx'', β'', hβ'', b'', hb''⟩ :=
      (hcl _).1 (Subgroup.subset_closure hg)
    obtain rfl : x'' = xw * xg := hι (by rw [hιx'', map_mul, hιxw])
    obtain ⟨F'', hF''⟩ := isoY _ hx''K β'' hβ'' b'' hb''
    -- the pair of `xg` lifts from `(θ_G, f_G)` to itself
    set βg : TableGroup (desc T) ≃* TableGroup (desc T) := β''.trans βw.symm
    have hβg : MulAut.toPerm (M := TableGroup (desc T)) βg = xg.2 := by
      refine Equiv.ext fun q => ?_
      have e1 : β'' q = βw (xg.2 q) := by
        have h1 := congrArg (fun e : Equiv.Perm (TableGroup (desc T)) => e q) hβ''
        have h2 := congrArg (fun e : Equiv.Perm (TableGroup (desc T)) => e (xg.2 q)) hβw
        exact h1.trans h2.symm
      show βw.symm (β'' q) = xg.2 q
      exact (congrArg βw.symm e1).trans (βw.symm_apply_apply _)
    have hΦ := extMap_trans F'' Fw.symm hF'' (extMap_symm Fw hFw)
    have hm : ∀ v, glEquiv (xw * xg).1 v = glEquiv xw.1 (glEquiv xg.1 v) :=
      fun v => glEquiv_fst_mul xw xg v
    obtain ⟨-, hlg⟩ := (gq17_iso_iff (E := extQ (fun _ _ => rfl) hqT cT)
      (E' := extQ (fun _ _ => rfl) hqT cT) (glEquiv xg.1) βg
      (fun q => (glEquiv xw.1).symm (b'' q) + -(glEquiv xw.1).symm (bw (βw.symm (β'' q))))).1
      ⟨F''.trans Fw.symm, funext fun y => (hΦ y).trans (by
        refine ExtGroup.ext ?_ rfl
        show (glEquiv xw.1).symm (glEquiv (xw * xg).1 y.fst) + _ = glEquiv xg.1 y.fst + _
        rw [hm, AddEquiv.symm_apply_apply]
        rfl)⟩
    -- the solution listed by `liftSol`
    have hA : decMat (decFp (primeL T)) (basisL T).length (basisL T).length (decA T l) =
        (xg.1 : Matrix _ _ _) := decA_spec hcT hl
    have hG : PermRep (desc T).length (decG T l) xg.2 := decG_spec hl
    have hgl : ∀ q : TableGroup (desc T), (decG T l).getD q.1 0 = (βg q).1 := fun q =>
      (hG.2 q).trans (by rw [← hβg]; rfl)
    have hsol := liftSol_spec (Q := desc T) rfl rfl rfl (fun _ _ => rfl) (decA T l) (decG T l)
      (xL T) (velt_xL_lt T hp0) βg hgl ⟨_, fun q s => by
        rw [hθ, hA, hf, xL_getD T (βg s).2 (βg q).2, hf]; exact hlg q s⟩
    have hb' : ∀ q s : TableGroup (desc T),
        bF (decVec (decFp (primeL T)) ((desc T).length * (basisL T).length)
            (liftSol T (decA T l) (decG T l) (xL T))) q +
          (extQ (fun _ _ => rfl) hqT cT).θ (βg q)
            (bF (decVec (decFp (primeL T)) ((desc T).length * (basisL T).length)
              (liftSol T (decA T l) (decG T l) (xL T))) s) -
          bF (decVec (decFp (primeL T)) ((desc T).length * (basisL T).length)
            (liftSol T (decA T l) (decG T l) (xL T))) (q * s) =
        glEquiv xg.1 ((extQ (fun _ _ => rfl) hqT cT).f q s) -
          (extQ (fun _ _ => rfl) hqT cT).f (βg q) (βg s) := by
      intro q s
      have e := hsol q s
      rw [hθ, hA, hf, xL_getD T (βg s).2 (βg q).2, hf] at e
      exact e
    obtain ⟨βx, hβx, hcx⟩ := (hK xg).1 hxgK
    obtain rfl : βx = βg := MulEquiv.ext fun q =>
      congrArg (fun e : Equiv.Perm (TableGroup (desc T)) => e q) (hβx.trans hβg.symm)
    obtain ⟨F', hF'⟩ := (gq17_iso_iff (E := extQ (fun _ _ => rfl) hqT cT)
      (E' := extQ (fun _ _ => rfl) hqT cT) (glEquiv xg.1) βg _).2 ⟨fun q u => hcx q u, hb'⟩
    refine ⟨(eqvQ (fun _ _ => rfl) hqT cT).trans (F'.trans (eqvQ (fun _ _ => rfl) hqT cT).symm),
      ?_, ?_⟩
    · unfold liftAutOut
      refine liftL_represents (fun _ _ => rfl) (fun _ _ => rfl) hqT hqT hcT hcT _ _ _ _ βg hgl
        _ (fun y => ?_)
      show (eqvQ (fun _ _ => rfl) hqT cT).symm (F' (eqvQ (fun _ _ => rfl) hqT cT y)) = _
      rw [hF']
      congr 1
      refine ExtGroup.ext ?_ rfl
      simp only [extMap, ExtGroup.fst_mk, decMat_idMatL, Matrix.one_mulVec, hA]
      rfl
    · have hconj : ∀ y, ((eqvQ (fun _ _ => rfl) hqT cT).symm.trans
          (((eqvQ (fun _ _ => rfl) hqT cT).trans (F'.trans (eqvQ (fun _ _ => rfl) hqT cT).symm)).trans
            (eqvQ (fun _ _ => rfl) hqT cT))) y =
          extMap _ _ (glEquiv xg.1 : (Fin (basisL T).length → ZMod (primeL T)) →+ _)
            βg.toMonoidHom (bF (decVec (decFp (primeL T)) ((desc T).length * (basisL T).length)
              (liftSol T (decA T l) (decG T l) (xL T)))) y := by
        intro y
        simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
        rw [hF']
      rw [coordPair_pairOfAut (fun _ _ => rfl) hqT cT _ hconj
        (lift_b_one (α := (glEquiv xg.1 : (Fin (basisL T).length → ZMod (primeL T)) →+ _))
          (β := βg.toMonoidHom) hb'), glOf_glEquiv, hβg]
      rfl
  -- the coordinate pairs, with values in `GL(a, p) × Sym(n)`
  let cp : MulAut (eachar (TableGroup T)) × MulAut (TableGroup T ⧸ eachar (TableGroup T)) →*
      GL (Fin (basisL T).length) (ZMod (primeL T)) × Equiv.Perm (Fin (desc T).length) :=
    coordPair (Q := TableGroup (desc T)) cT qT
  have hcpinj : Function.Injective cp := coordPair_injective cT qT
  have hex' : ∀ (l : List ℕ) (g : Equiv.Perm (Fin (T.length + (desc T).length))),
      PermRep (T.length + (desc T).length) l g → g ∈ gs' →
      ∃ τ : TableAut hT, Represents (n := T.length) (m := T.length) (liftAutOut T l) τ ∧
        iotaHom (T := T) (n := (desc T).length) cT (cp (pairOfAut (G := TableGroup T) τ)) = g :=
    hex
  obtain ⟨lifts, hlifts, hU⟩ := forall₂_exists hgs hex'
  refine ⟨lifts, List.forall₂_map_left_iff.2 hlifts, ?_⟩
  -- the transporter is generated by the coordinate pairs of the lifts
  have hclgs : Subgroup.closure {g | g ∈ gs'} =
      ((Subgroup.closure (pairOfAut (G := TableGroup T) '' {σ | σ ∈ lifts})).map cp).map
        (iotaHom (T := T) (n := (desc T).length) cT) := by
    rw [MonoidHom.map_closure, MonoidHom.map_closure, set_eq_of_forall₂ hU, Set.image_image,
      Set.image_image]
  rintro _ ⟨τ, rfl⟩
  -- the coordinate form of `τ`
  have hkerτ : ∀ u, (((eqvQ (fun _ _ => rfl) hqT cT).symm.trans
      (τ.trans (eqvQ (fun _ _ => rfl) hqT cT))) (ExtGroup.mk _ u 1)).snd = 1 := by
    intro u
    simp only [MulEquiv.trans_apply]
    rw [eqvQ_symm_mk_one (fun _ _ => rfl) hqT cT u,
      eqvQ_snd_eq_one_iff (fun _ _ => rfl) hqT cT]
    exact apply_mem_eachar τ (cT.symm (Multiplicative.ofAdd u)).2
  obtain ⟨ατ, βτ, bτ, hτ, hb1, hcτ, -⟩ := iso_pair _ hkerτ
  obtain ⟨xτ, hxτ⟩ : ∃ xτ : GL (Fin (basisL T).length) (ZMod (primeL T)) ×
      Equiv.Perm (Fin (desc T).length),
      xτ = (glOf ατ, MulAut.toPerm (M := TableGroup (desc T)) βτ) := ⟨_, rfl⟩
  have hcp : cp (pairOfAut τ) = xτ :=
    (coordPair_pairOfAut (fun _ _ => rfl) hqT cT τ hτ hb1).trans hxτ.symm
  have hxτ1 : xτ.1 = glOf ατ := by rw [hxτ]
  have hxτ2 : xτ.2 = MulAut.toPerm (M := TableGroup (desc T)) βτ := by rw [hxτ]
  have hxτK : xτ ∈ K :=
    (hK _).2 ⟨βτ, hxτ2.symm, fun q u => by rw [hxτ1, glOf_mulVec, glOf_mulVec]; exact hcτ q u⟩
  -- `w' ι(xτ)` lies in the transporter: compose with the witness
  have hcomp := extMap_trans _ Fw hτ hFw
  obtain ⟨-, hlc⟩ := (gq17_iso_iff (E := extQ (fun _ _ => rfl) hqT cT)
    (E' := pullExt (extComap (extQ (fun _ _ => rfl) hqS cS) ψ.toMonoidHom)
      (extQ (fun _ _ => rfl) hqT cT).θ α₀ β₀ hc₀) (ατ.trans (glEquiv xw.1)) (βτ.trans βw)
    (fun q => glEquiv xw.1 (bτ q) + bw (βτ q))).1
    ⟨((eqvQ (fun _ _ => rfl) hqT cT).symm.trans (τ.trans (eqvQ (fun _ _ => rfl) hqT cT))).trans Fw,
      funext fun y => hcomp y⟩
  have hmemcl : iotaHom (T := T) (n := (desc T).length) cT xτ ∈
      Subgroup.closure {g | g ∈ gs'} := by
    refine (hcl _).2 ⟨⟨_, hxτK, rfl⟩, xw * xτ, K.mul_mem hxwK hxτK, by rw [map_mul, hιxw],
      βτ.trans βw, Equiv.ext fun q => ?_,
      fun q => glEquiv xw.1 (bτ q) + bw (βτ q), fun q r => ?_⟩
    · show βw (βτ q) = (xw.2 * xτ.2) q
      rw [hxτ2]
      exact congrArg (fun e : Equiv.Perm (TableGroup (desc T)) => e (βτ q)) hβw
    have hm1 : ∀ v, glEquiv (xw * xτ).1 v = glEquiv xw.1 (glEquiv xτ.1 v) :=
      fun v => glEquiv_fst_mul xw xτ v
    have hm2 : ∀ v, glEquiv xτ.1 v = ατ v := fun v => by
      rw [hxτ1, glEquiv_apply, glOf_mulVec]
    rw [← glEquiv_apply, hm1, hm2]
    exact hlc q r
  rw [hclgs] at hmemcl
  obtain ⟨y, hy, hyι⟩ := Subgroup.mem_map.1 hmemcl
  obtain rfl := hι hyι
  obtain ⟨π, hπ, hπy⟩ := Subgroup.mem_map.1 hy
  rw [← hcp] at hπy
  rwa [hcpinj hπy] at hπ


/-- The identity of the quotient with the generators of its automorphism group is a complete
coset. -/
theorem isoCosetSpec_self {D : CayleyTable} (hD : IsGroupTable D) {gens : List (List ℕ)}
    (auts : List (TableAut hD))
    (hauts : letI := hD.group; List.Forall₂ (fun (l : List ℕ) (σ : TableAut hD) =>
      Represents (n := D.length) (m := D.length) l σ) gens auts)
    (hgen : letI := hD.group; Subgroup.closure {σ | σ ∈ auts} = ⊤) :
    IsoCosetSpec hD hD (some (List.range D.length, gens)) := by
  let _ := hD.group
  refine ⟨⟨MulEquiv.refl _, ?_⟩, auts, hauts, hgen⟩
  refine ⟨List.length_range, fun i => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_range]
  rfl

end GroupIso.Layer
