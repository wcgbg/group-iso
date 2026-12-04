import GroupIso.Deg2.W8ClTwo.ResidualDecode
import GroupIso.MTC.Alg.W5.QuadGroup
import GroupIso.Algo.FpLinAlg.Spec

/-!
# The additive residual equations of one branch: correctness

`resAlg_spec`: with an algorithm `ak` meeting the specification of `struct:additive-kernel`, the
residual step `resAlg ak` (`W8ClTwo/ResidualAlg.lean`) turns an answer of the form step
(`FormsSpec`: a coset `aS` in `qInv` and a homomorphism `δ : ⟨S⟩ → F_p^{m_B}` given on the
generators, with the elements of `D` satisfying `Q` exactly the `a h`, `δ(h) = t`) into a list of
cosets of `qInv` describing the elements of `D` satisfying `Q`.

The group `⟨S⟩` is carried to the permutation group `H` of the numbered vectors of `W⁺` by the
faithful action `ιW` (`W5MTC.genGroup_eq_map`), and `δ` to `η = δ ∘ ψ`, `ψ` the inverse of `ιW`
on `H`. From a basis `b_i` of `η(H)` with lifts `h_i` and generators of `ker η`, either `t` is not
in the span of the `b_i` (and no element satisfies `Q`), or `t = Σ_i c_i b_i`, `h₀ = Π_i h_i^{c_i}` has
`δ(h₀) = t`, and the answer is `a h₀ ⟨ker δ⟩`.
-/

namespace GroupIso.W8ClTwo

open Matrix GroupIso.Classical GroupIso.Deg2 GroupIso.Deg2.Cl GroupIso.Deg2.W3Cl GroupIso.W5Cl
  GroupIso.W7ClTwo GroupIso.Deg2.R4b GroupIso.GroupIsoSec GroupIso.GroupIsoSec.ModAlg Deg2.Alg
  Deg2.Alg2.FpA

noncomputable section

/-! ### Linear algebra -/

section Lin

variable {p : ℕ} [Fact p.Prime]

theorem colsL_mulVec (mB : ℕ) (bs : List FVec) (x : Fin bs.length → ZMod p) :
    decMat (decFp p) mB bs.length (colsL mB bs) *ᵥ x =
      ∑ i : Fin bs.length, x i • decVec (decFp p) mB bs[i] := by
  funext r
  simp only [mulVec, dotProduct, decMat, colsL, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [getD_map_range _ _ r.2, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    decFp_singleton, mul_comm]
  rfl

theorem pow_ofAdd {mB : ℕ} (v : Fin mB → ZMod p) (k : ℕ) :
    (Multiplicative.ofAdd v) ^ k = Multiplicative.ofAdd (((k : ℕ) : ZMod p) • v) := by
  rw [← ofAdd_nsmul, Nat.cast_smul_eq_nsmul]

theorem prodLifts_ofAdd {mB : ℕ} (vs : List (Fin mB → ZMod p)) (c : FVec) (n : ℕ)
    (hn : n ≤ vs.length) :
    prodLifts (vs.map Multiplicative.ofAdd) c n =
      Multiplicative.ofAdd (∑ i : Fin n, ((vel c i : ℕ) : ZMod p) • vs[i]) := by
  induction n with
  | zero => simp [prodLifts]
  | succ n ih =>
    rw [prodLifts_succ, ih (by omega), Fin.sum_univ_castSucc,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, pow_ofAdd, ← ofAdd_add]
    rfl

end Lin

theorem forall₂_imp_mem {α β : Type*} {P Q : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ P l₁ l₂) (H : ∀ a b, b ∈ l₂ → P a b → Q a b) : List.Forall₂ Q l₁ l₂ := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    exact List.Forall₂.cons (H _ _ List.mem_cons_self hab)
      (ih fun a b hb => H a b (List.mem_cons_of_mem _ hb))

/-! ### The residual step -/

section Spec

variable {J : QTMTInst}

local notation "R" => toRR J

/-- **The additive residual step is correct**. -/
theorem resAlg_spec {ak : AddKerInst → AddKerInst.Out}
    (hak : ∀ I : AddKerInst, I.Valid → I.Spec (ak I)) (hRV : (toRR J).Valid)
    {Q : (toRR J).grp → Prop} {fo : FormsOut} (hfo : FormsSpec (toRR J) Q fo) :
    ∃ cs : List ((toRR J).Amb × List (toRR J).Amb),
      List.Forall₂ (fun o c => TupRep (toRR J) o.1 c.1 ∧ List.Forall₂ (TupRep (toRR J)) o.2 c.2)
        (resAlg ak (J, fo)) cs ∧
      (∀ c ∈ cs, c.1 ∈ qInv (toRR J) ∧ ∀ g ∈ c.2, g ∈ qInv (toRR J)) ∧
      ∀ g : (toRR J).grp, Q g ↔
        ∃ c ∈ cs, c.1⁻¹ * (g : (toRR J).Amb) ∈ Subgroup.closure {h | h ∈ c.2} := by
  have : Fact (toRR J).p.Prime := ⟨hRV.prime⟩
  rcases fo with _ | ⟨w, gs, mB, es, t⟩
  · exact ⟨[], List.Forall₂.nil, by simp, fun g => by simpa using hfo g⟩
  obtain ⟨a, S, hw, hgs, haq, hSq, hlen, hwf, htwf, δ, hδ, hQ⟩ := hfo
  have hb := wB_bound hRV
  set B := wB (toRR J).p (toRR J).budget with hBdef
  set AK := akIn (toRR J).p (toRR J).dims B gs mB es with hAK
  have hrep : List.Forall₂ (fun l x => PermRep AK.m l (ιW hb x)) AK.gens S := by
    show List.Forall₂ _ (gs.map (permOfL (toRR J).p (toRR J).dims B)) S
    rw [List.forall₂_map_left_iff]
    exact hgs.imp fun _ _ h => permOfL_rep hb h
  have hH : genGroup AK.m AK.gens = (Subgroup.closure {x | x ∈ S}).map (ιW hb) :=
    W5MTC.genGroup_eq_map hrep
  set ψ := W5MTC.preHom (ιW_injective hb) (Subgroup.closure {x | x ∈ S}) hH with hψ
  set η : genGroup AK.m AK.gens →* Multiplicative (Fin mB → ZMod (toRR J).p) :=
    δ.comp ψ with hη
  have hSle : Subgroup.closure {x | x ∈ S} ≤ qInv (toRR J) :=
    (Subgroup.closure_le _).2 fun s hs => hSq s hs
  have hψι : ∀ (x : (toRR J).Amb) (hx : ιW hb x ∈ genGroup AK.m AK.gens),
      (ψ ⟨ιW hb x, hx⟩ : (toRR J).Amb) = x := fun x hx => W5MTC.preHom_apply _ _ _ hx
  have hmemS : ∀ (x : (toRR J).Amb), ιW hb x ∈ genGroup AK.m AK.gens →
      x ∈ Subgroup.closure {x | x ∈ S} := by
    intro x hx
    rw [← hψι x hx]
    exact (ψ ⟨ιW hb x, hx⟩).2
  have hmemH : ∀ (x : (toRR J).Amb), x ∈ Subgroup.closure {x | x ∈ S} →
      ιW hb x ∈ genGroup AK.m AK.gens := by
    intro x hx
    rw [hH]; exact Subgroup.mem_map_of_mem _ hx
  have hηι : ∀ (x : (toRR J).Amb) (hx : ιW hb x ∈ genGroup AK.m AK.gens),
      η ⟨ιW hb x, hx⟩ = δ ⟨x, hmemS x hx⟩ := by
    intro x hx
    have e : ψ ⟨ιW hb x, hx⟩ = ⟨x, hmemS x hx⟩ := Subtype.ext (hψι x hx)
    show δ (ψ ⟨ιW hb x, hx⟩) = _
    rw [e]
  -- the instance of `struct:additive-kernel`
  have hEta : AK.EtaOK η := by
    intro j hj σ hσ
    have hjg : j < gs.length := by simpa [hAK, akIn] using hj
    have hj' : j < S.length := by rw [← hgs.length_eq]; exact hjg
    have hσ' : σ = ιW hb S[j] := by
      refine PermRep.unique hσ ?_
      have := permOfL_rep hb (hgs.get hjg hj')
      have e : (gs.map (permOfL (toRR J).p (toRR J).dims B))[j]'(by simpa using hjg) =
          permOfL (toRR J).p (toRR J).dims B gs[j] := List.getElem_map _
      show PermRep AK.m (gs.map (permOfL (toRR J).p (toRR J).dims B))[j] _
      exact e ▸ this
    subst hσ'
    refine (hηι S[j] _).trans ?_
    show _ = (es.map fun v => Multiplicative.ofAdd (decVec (decFp (toRR J).p) mB v)).getD j 1
    rw [List.getD_eq_getElem _ _ (by simp [hlen]; exact hjg), List.getElem_map]
    convert hδ j hj' using 3
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hjg)]
  have hValid : AK.Valid := by
    refine ⟨hRV.prime, ?_, by simp [hAK, akIn, hlen], hwf, η, hEta⟩
    intro l hl
    obtain ⟨x, -, hx⟩ := W5MTC.forall₂_mem_left hrep hl
    exact ⟨_, hx⟩
  obtain ⟨-, hspan, ⟨hs', hrep', hval'⟩, ks, hks, hker⟩ := hak _ hValid η hEta
  set ao := ak AK with hao
  have hres : resAlg ak (J, some (w, gs, mB, es, t)) =
      resOut (toRR J).p (toRR J).dims B w mB t ao := rfl
  rw [hres, resOut]
  -- membership of `t`
  have hspan' : ∀ v, v ∈ Set.range (fun h => (η h).toAdd) →
      ∃ x, decMat (decFp (toRR J).p) mB ao.1.length (colsL mB ao.1) *ᵥ x = v := by
    intro v hv
    have hv' : v ∈ Submodule.span (ZMod (toRR J).p)
        {v | ∃ w ∈ ao.1, decVec (decFp (toRR J).p) mB w = v} := by
      have e : Submodule.span (ZMod (toRR J).p)
          {v | ∃ w ∈ ao.1, decVec (decFp (toRR J).p) mB w = v} =
          Submodule.span (ZMod (toRR J).p) (Set.range fun h => (η h).toAdd) := hspan
      rw [e]; exact Submodule.subset_span hv
    have hset : {v | ∃ w ∈ ao.1, decVec (decFp (toRR J).p) mB w = v} =
        Set.range fun i : Fin ao.1.length => decVec (decFp (toRR J).p) mB ao.1[i] := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_range, List.mem_iff_getElem]
      constructor
      · rintro ⟨w, ⟨i, hi, rfl⟩, rfl⟩
        exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨_, ⟨i, i.2, rfl⟩, rfl⟩
    rw [hset, Submodule.mem_span_range_iff_exists_fun] at hv'
    obtain ⟨x, hx⟩ := hv'
    exact ⟨x, by rw [colsL_mulVec]; exact hx⟩
  rcases hsol : FpLA.solve (toRR J).p mB ao.1.length (colsL mB ao.1) t with _ | c
  · -- no element satisfies `Q`
    refine ⟨[], List.Forall₂.nil, by simp, fun g => ?_⟩
    simp only [List.not_mem_nil, false_and, exists_false, iff_false]
    intro hg
    obtain ⟨h, hh, -, hht⟩ := (hQ g).1 hg
    have hιh := hmemH h hh
    obtain ⟨x, hx⟩ := hspan' (decVec (decFp (toRR J).p) mB t)
      ⟨⟨ιW hb h, hιh⟩, by
        show Multiplicative.toAdd (η ⟨ιW hb h, hιh⟩) = _
        rw [hηι, hht]; rfl⟩
    exact (FpLA.solve_eq_none_iff (p := (toRR J).p) _ _ _ _).1 hsol ⟨x, hx⟩
  · obtain ⟨hsc, -⟩ := FpLA.solve_some hsol
    -- the element `h₀`
    have hl1 : ao.2.1.length = ao.1.length := by
      rw [hrep'.length_eq, ← hval'.length_eq]
    have hPrep : PermRep AK.m (prodLiftsL AK.m ao.2.1 c)
        (prodLifts hs' c ao.2.1.length).1 := by
      have h1 := prodLiftsL_rep (m := AK.m) (hs := ao.2.1) (σs := hs'.map Subtype.val)
        (List.forall₂_map_right_iff.2 hrep') c
      have h2 := map_prodLifts (genGroup AK.m AK.gens).subtype hs' c ao.2.1.length
      simp only [Subgroup.coe_subtype] at h2
      rw [h2]
      exact h1
    have hηP : η (prodLifts hs' c ao.2.1.length) =
        Multiplicative.ofAdd (decVec (decFp (toRR J).p) mB t) := by
      rw [map_prodLifts]
      have e2 : hs'.map η =
          (ao.1.map (decVec (decFp (toRR J).p) mB)).map Multiplicative.ofAdd := by
        rw [List.map_map]
        refine List.ext_get (by simp [hval'.length_eq]) fun i h1 h2 => ?_
        simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply]
        have := hval'.get (by simpa [hval'.length_eq] using h2) (by simpa using h1)
        exact (congrArg Multiplicative.ofAdd this).symm
      rw [e2, hl1, prodLifts_ofAdd _ _ _ (by simp), ← hsc, colsL_mulVec]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [List.getElem_map, Fin.getElem_fin]
      rfl
    obtain ⟨h₀, hh₀S, hιh₀⟩ : ∃ h₀ ∈ Subgroup.closure {x | x ∈ S},
        ιW hb h₀ = (prodLifts hs' c ao.2.1.length).1 := by
      have : (prodLifts hs' c ao.2.1.length).1 ∈
          (Subgroup.closure {x | x ∈ S}).map (ιW hb) := by
        rw [← hH]; exact (prodLifts hs' c ao.2.1.length).2
      obtain ⟨x, hx, e⟩ := this
      exact ⟨x, hx, e⟩
    have hδh₀ : δ ⟨h₀, hh₀S⟩ = Multiplicative.ofAdd (decVec (decFp (toRR J).p) mB t) := by
      have e : (⟨ιW hb h₀, hmemH h₀ hh₀S⟩ : genGroup AK.m AK.gens) =
          prodLifts hs' c ao.2.1.length := Subtype.ext hιh₀
      rw [← hηP, ← e, hηι]
    -- the kernel generators
    have hksH : ∀ k ∈ ks, ∃ x ∈ Subgroup.closure {x | x ∈ S}, ιW hb x = k := by
      intro k hk
      obtain ⟨h, rfl, -⟩ := (hker k).1 (Subgroup.subset_closure hk)
      have : h.1 ∈ (Subgroup.closure {x | x ∈ S}).map (ιW hb) := by
        rw [← hH]; exact h.2
      obtain ⟨x, hx, e⟩ := this
      exact ⟨x, hx, e⟩
    have hinv : ∀ k ∈ ks, ιW hb (Function.invFun (ιW hb) k) = k := by
      intro k hk
      obtain ⟨x, -, e⟩ := hksH k hk
      exact Function.invFun_eq ⟨x, e⟩
    have hinvS : ∀ k ∈ ks, Function.invFun (ιW hb) k ∈ Subgroup.closure {x | x ∈ S} := by
      intro k hk
      obtain ⟨x, hx, e⟩ := hksH k hk
      have : Function.invFun (ιW hb) k = x := ιW_injective hb ((hinv k hk).trans e.symm)
      rw [this]; exact hx
    have hclos : ∀ x : (toRR J).Amb,
        x ∈ Subgroup.closure {h | h ∈ ks.map (Function.invFun (ιW hb))} ↔
          ιW hb x ∈ Subgroup.closure {g | g ∈ ks} := by
      have e : Subgroup.closure {g | g ∈ ks} =
          (Subgroup.closure {h | h ∈ ks.map (Function.invFun (ιW hb))}).map (ιW hb) := by
        rw [MonoidHom.map_closure]
        congr 1
        ext g
        constructor
        · intro hg
          exact ⟨_, List.mem_map.2 ⟨g, hg, rfl⟩, hinv g hg⟩
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
          show ιW hb (Function.invFun (ιW hb) k) ∈ ks
          rw [hinv k hk]; exact hk
      intro x
      rw [e]
      exact (Subgroup.mem_map_iff_mem (ιW_injective hb)).symm
    refine ⟨[(a * h₀, ks.map (Function.invFun (ιW hb)))],
      List.Forall₂.cons ⟨?_, ?_⟩ List.Forall₂.nil, ?_, fun g => ?_⟩
    · -- the witness
      refine tupMulL_rep hw (prL_Γw (matOfPermK_decode hb ?_))
      rw [hιh₀]; exact hPrep
    · -- the generators
      show List.Forall₂ (TupRep (toRR J)) (ao.2.2.map (tupOfPermL (toRR J).p (toRR J).dims B))
        (ks.map (Function.invFun (ιW hb)))
      rw [List.forall₂_map_left_iff]
      refine List.forall₂_map_right_iff.2 ?_
      refine forall₂_imp_mem hks fun l k hk hlk => prL_Γw (matOfPermK_decode hb ?_)
      rw [hinv k hk]; exact hlk
    · -- in `qInv`
      intro c hc
      rw [List.mem_singleton] at hc
      subst hc
      refine ⟨(qInv (toRR J)).mul_mem haq (hSle hh₀S), fun g hg => ?_⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hg
      exact hSle (hinvS k hk)
    · -- the elements of `D` satisfying `Q`
      simp only [List.mem_singleton, exists_eq_left]
      rw [hclos, hQ g]
      constructor
      · rintro ⟨h, hh, hgh, hht⟩
        have hyS : h₀⁻¹ * h ∈ Subgroup.closure {x | x ∈ S} := mul_mem (inv_mem hh₀S) hh
        have hηy : η ⟨ιW hb (h₀⁻¹ * h), hmemH _ hyS⟩ = 1 := by
          rw [hηι]
          have e : (⟨h₀⁻¹ * h, hmemS _ (hmemH _ hyS)⟩ : Subgroup.closure {x | x ∈ S}) =
              (⟨h₀, hh₀S⟩)⁻¹ * ⟨h, hh⟩ := rfl
          rw [e, map_mul, map_inv, hδh₀, hht, inv_mul_cancel]
        have hk := (hker (ιW hb (h₀⁻¹ * h))).2 ⟨⟨_, hmemH _ hyS⟩, rfl, hηy⟩
        have e : (a * h₀)⁻¹ * (g : (toRR J).Amb) = h₀⁻¹ * h := by
          rw [hgh, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
        rw [e]
        exact hk
      · intro hk
        obtain ⟨⟨_, hyH⟩, e, hηy⟩ := (hker _).1 hk
        simp only at e
        subst e
        have hyS := hmemS _ hyH
        refine ⟨h₀ * ((a * h₀)⁻¹ * (g : (toRR J).Amb)), mul_mem hh₀S hyS, ?_, ?_⟩
        · group
        · have e : (⟨h₀ * ((a * h₀)⁻¹ * (g : (toRR J).Amb)), mul_mem hh₀S hyS⟩ :
              Subgroup.closure {x | x ∈ S}) = ⟨h₀, hh₀S⟩ * ⟨_, hyS⟩ := rfl
          rw [e, map_mul, hδh₀, ← hηι _ hyH]
          exact (congrArg (fun z => Multiplicative.ofAdd (decVec (decFp (toRR J).p) mB t) * z)
            hηy).trans (mul_one _)

end Spec

end

end GroupIso.W8ClTwo
