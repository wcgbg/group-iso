import GroupIso.F1Prelim.TKDefs

/-!
# Removing translations of a linear kernel: correctness

`transport:translation-kernel`, proof of `transport:translation-kernel`. `tkAlg_spec`: for correct
membership and normal closure algorithms, `tkAlg` returns the complete transporter
`Trans_{G,α}(0, y) = g₀ Stab_{G,α}(0)` with generators of the full source stabilizer.

* `cOf_spec`: the computed translation of an element is `c_h`;
* `liftJ_spec`: the computed lift lies in `G` and maps to the given element of `J`;
* `kerEta`, `kerInst_valid`: `τ` on `K_lin` as the input of `struct:additive-kernel`;
* `corr_spec`: the correction `u ∈ K_lin` has `τ(u) = z` for `z ∈ E`;
* `mem_QT_iff`, `E_inv`: `λ(h) ∈ Trans_J(0 + E, y + E)` exactly when `c_h - y ∈ E`, and `E` is
  `ρ̂(G)`-invariant (`transport:translation-kernel`).
-/

namespace GroupIso.F1Prelim

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.W4DMisc GroupIso.GroupIsoSec
  GroupIso.GroupIsoSec.AddKer GroupIso.GroupIsoSec.SmallSubsetAlg Matrix

/-- The specification of a membership algorithm, as in `GroupIso.Cited.sims71_membership`. -/
def MembOK (memb : PermGrp × List ℕ → Option SLP) : Prop :=
  ∀ (P : PermGrp) (σ : List ℕ), P.Valid → (∃ τ, PermRep P.m σ τ) → P.MembSpec σ (memb (P, σ))

theorem exists_forall₂_of {α β : Type*} {R : α → β → Prop} {l : List α}
    (h : ∀ a ∈ l, ∃ b, R a b) : ∃ bs, List.Forall₂ R l bs := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: bs, List.Forall₂.cons hb hbs⟩

/-- A membership program for a member evaluates to it. -/
theorem memb_eval {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb) {P : PermGrp}
    (hP : P.Valid) {σ : List ℕ} {g : Equiv.Perm (Fin P.m)} (hσ : PermRep P.m σ g)
    (hg : g ∈ P.G) : (memSLP memb P σ).eval (P.gens.map (decPerm P.m)) = [g] := by
  have h := hmemb P σ hP ⟨_, hσ⟩
  unfold memSLP
  cases hm : memb (P, σ) with
  | none =>
    rw [hm] at h
    exact absurd (decPerm_eq hσ ▸ hg) h
  | some Q =>
    rw [hm] at h
    obtain ⟨-, hs, hrep, heval⟩ := h
    obtain ⟨τ, hτ, rfl⟩ : ∃ τ, PermRep P.m σ τ ∧ hs = [τ] := by
      cases hrep with
      | cons h1 h2 => cases h2; exact ⟨_, h1, rfl⟩
    rw [Option.getD_some, heval, hτ.unique hσ]

variable {I : TKInst}

/-! ### The generators as elements of `G` -/

theorem decPerm_getD_mem' (hP : PermsOK I.m I.gens) (k : ℕ) :
    decPerm I.m (I.gens.getD k []) ∈ I.G := by
  by_cases hk : k < I.gens.length
  · rw [List.getD_eq_getElem _ _ hk]
    obtain ⟨σ, hσ⟩ := hP _ (List.getElem_mem hk)
    rw [decPerm_eq hσ]
    exact mem_genGroup_of_permRep (List.getElem_mem hk) hσ
  · rw [List.getD_eq_default _ _ (not_lt.1 hk)]
    unfold decPerm
    split
    · next h =>
      have hm : I.m = 0 := by simpa using h.choose_spec.1.symm
      have : h.choose = 1 := Equiv.ext fun i => absurd i.isLt (by omega)
      rw [this]
      exact Subgroup.one_mem _
    · exact Subgroup.one_mem _

/-- The generator `s_k` as an element of `G`. -/
noncomputable def genG (hP : PermsOK I.m I.gens) (k : ℕ) : I.G :=
  ⟨decPerm I.m (I.gens.getD k []), decPerm_getD_mem' hP k⟩

/-- The generators of `G`, as elements of `G`. -/
noncomputable def gensG (hP : PermsOK I.m I.gens) : List I.G :=
  (List.range I.gens.length).map (genG hP)

theorem gensG_val (hP : PermsOK I.m I.gens) :
    (gensG hP).map Subtype.val = I.gens.map (decPerm I.m) := by
  apply List.ext_getElem (by simp [gensG])
  intro i h1 h2
  simp only [gensG, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply,
    genG]
  rw [List.getD_eq_getElem _ _ (by simpa using h2)]

/-- A membership program for an element of `G` evaluates to it on the generators of `G`. -/
theorem memSLP_evalG {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb)
    (hP : PermsOK I.m I.gens) {σ : List ℕ} {g : I.G} (hσ : PermRep I.m σ g.1) :
    (memSLP memb (gGrp I) σ).eval (gensG hP) = [g] := by
  have h := memb_eval hmemb (P := gGrp I) hP hσ g.2
  have h2 := SLP.eval_map I.G.subtype (gensG hP) (memSLP memb (gGrp I) σ)
  change (memSLP memb (gGrp I) σ).eval ((gensG hP).map Subtype.val) = _ at h2
  rw [gensG_val] at h2
  change (memSLP memb (gGrp I) σ).eval (I.gens.map (decPerm I.m)) = [g.1] at h
  rw [h] at h2
  apply List.map_injective_iff.2 Subtype.val_injective
  exact h2.symm

/-! ### Affine data -/

section Affine

variable {ρ : I.G →* Matrix (Fin I.d) (Fin I.d) (ZMod I.p)} {c : I.G → Fin I.d → ZMod I.p}

theorem cocycle_one (hc : I.CocOK ρ c) : c 1 = 0 := by
  have := hc.1 1 1
  simp only [mul_one, map_one, one_mulVec] at this
  simpa using this

theorem cocycle_inv (hc : I.CocOK ρ c) (g : I.G) : c g⁻¹ = -(ρ g⁻¹).mulVec (c g) := by
  have := hc.1 g⁻¹ g
  rw [inv_mul_cancel, cocycle_one hc] at this
  exact eq_neg_of_add_eq_zero_left this.symm

/-- The homomorphism `h ↦ (c_h, h)` into the semidirect product `W ⋊ G`. -/
noncomputable def psiG (hc : I.CocOK ρ c) :
    I.G →* Multiplicative (Fin I.d → ZMod I.p) ⋊[matAut ρ] I.G where
  toFun g := ⟨Multiplicative.ofAdd (c g), g⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ rfl
    simp [cocycle_one hc]
  map_mul' g h := by
    refine SemidirectProduct.ext ?_ rfl
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul_left]
    simp [hc.1 g h]

variable [Fact I.p.Prime]

/-- **The computed translation of an element of `G` is `c_h`.** -/
theorem cOf_spec {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb)
    (hP : PermsOK I.m I.gens) (hlen : I.act.length = I.gens.length) (hρ : I.RepOK ρ)
    (hc : I.CocOK ρ c) {σ : List ℕ} {g : I.G} (hσ : PermRep I.m σ g.1) :
    decVec (decFp I.p) I.d (cOf memb I σ) = c g := by
  have hrel : List.Forall₂ (AffRel ρ) I.act ((gensG hP).map (psiG hc)) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [gensG, hlen], fun i h1 h2 => ?_⟩
    have hi : (i : ℕ) < I.gens.length := hlen ▸ h1
    obtain ⟨τ, hτ⟩ := hP _ (List.getElem_mem hi)
    have hgen : genG hP i = ⟨τ, mem_genGroup_of_permRep (List.getElem_mem hi) hτ⟩ := by
      refine Subtype.ext ?_
      show decPerm I.m (I.gens.getD i []) = τ
      rw [List.getD_eq_getElem _ _ hi, decPerm_eq hτ]
    simp only [List.get_eq_getElem, List.getElem_map, gensG, List.getElem_range, hgen]
    refine ⟨?_, ?_⟩
    · show _ = c _
      rw [hc.2 i hi τ hτ, List.getD_eq_getElem _ _ h1]
    · have := hρ i hi τ hτ
      rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_map] at this
      exact this.symm
  have h := affEval_spec hrel (memSLP memb (gGrp I) σ)
  rw [SLP.eval_map, memSLP_evalG hmemb hP hσ, List.map_cons, List.map_nil] at h
  unfold cOf elemData
  generalize affEval (I.p, I.d) I.act (memSLP memb (gGrp I) σ) = E at h ⊢
  cases h with
  | cons h1 h2 =>
    cases h2
    rw [List.headD_cons, FpA.decVec_normVecP, h1.1]
    rfl

end Affine

/-! ### Lifts of elements of `J` -/

/-- **The computed lift of an element of `J` lies in `G` and maps to it.** -/
theorem liftJ_spec {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb)
    (hJ : PermsOK I.mJ I.jgens) (hll : I.lifts.length = I.jgens.length)
    (hlifts : ∀ l ∈ I.lifts, ∃ σ, PermRep I.m l σ ∧ σ ∈ I.G)
    {lam : I.G →* Equiv.Perm (Fin I.mJ)} (hlam : I.LamOK lam) {a : List ℕ}
    {a' : Equiv.Perm (Fin I.mJ)} (ha : PermRep I.mJ a a') (haJ : a' ∈ I.J) :
    ∃ h : I.G, PermRep I.m (liftJ memb I a) h.1 ∧ lam h = a' := by
  obtain ⟨hs, hhs⟩ := exists_forall₂_of (R := fun (l : List ℕ) (g : I.G) => PermRep I.m l g.1)
    (l := I.lifts) fun l hl => by
      obtain ⟨σ, hσ, hG⟩ := hlifts l hl
      exact ⟨⟨σ, hG⟩, hσ⟩
  have hmap : hs.map lam = I.jgens.map (decPerm I.mJ) := by
    have hlen := hhs.length_eq
    apply List.ext_getElem (by simp [← hlen, hll])
    intro i h1 h2
    simp only [List.getElem_map]
    have hi : i < I.lifts.length := by simpa [hlen] using h1
    have hR := (List.forall₂_iff_get.1 hhs).2 i hi (by simpa using h1)
    simp only [List.get_eq_getElem] at hR
    rw [hlam.2.2 i hi _ hR, List.getD_eq_getElem _ _ (by simpa using h2)]
  have hev := memb_eval hmemb (P := jGrp I) hJ ha haJ
  set P := memSLP memb (jGrp I) a
  have hR := GroupIso.GroupIsoSec.CohomAlg2.slpEval_spec
    (one := fun m : ℕ => List.range m) (mul := mulN) (inv := invN) (par := I.m)
    (R := fun (l : List ℕ) (g : I.G) => PermRep I.m l g.1) permRep_range
    (fun _ _ _ _ h1 h2 => permRep_mulN h1 h2) (fun _ _ h1 => permRep_invN h1) hhs P
  have hlam' : (P.eval hs).map lam = [a'] := by
    rw [← SLP.eval_map, hmap]
    exact hev
  obtain ⟨h, hh⟩ : ∃ h, P.eval hs = [h] := by
    obtain ⟨x, l, hx, -, hl⟩ := List.map_eq_cons_iff.1 hlam'
    rw [List.map_eq_nil_iff] at hl
    exact ⟨x, by rw [hx, hl]⟩
  rw [hh] at hR hlam'
  refine ⟨h, ?_, by simpa using hlam'⟩
  unfold liftJ
  change List.Forall₂ (fun (l : List ℕ) (g : I.G) => PermRep I.m l g.1)
    (permEval I.m I.lifts P) [h] at hR
  generalize permEval I.m I.lifts P = E at hR ⊢
  cases hR with
  | cons h1 h2 =>
    cases h2
    exact h1

/-! ### The additive kernel of `τ` -/

section Kernel

variable {ρ : I.G →* Matrix (Fin I.d) (Fin I.d) (ZMod I.p)} {c : I.G → Fin I.d → ZMod I.p}
  {lam : I.G →* Equiv.Perm (Fin I.mJ)}

/-- The linear kernel `K_lin = ⟨kgens⟩`. -/
abbrev KL (I : TKInst) : Subgroup (Equiv.Perm (Fin I.m)) := genGroup I.m I.kgens

theorem KL_le (hk : ∀ l ∈ I.kgens, ∃ σ, PermRep I.m l σ ∧ σ ∈ I.G) : KL I ≤ I.G := by
  rw [KL, genGroup, Subgroup.closure_le]
  rintro σ ⟨l, hl, hσ⟩
  obtain ⟨τ, hτ, hG⟩ := hk l hl
  rw [hσ.unique hτ]
  exact hG

theorem lam_incl (hprops : I.Props ρ c lam) (hKG : KL I ≤ I.G) (k : KL I) :
    lam (Subgroup.inclusion hKG k) = 1 := by
  obtain ⟨h, hh, hl⟩ := (hprops.1 k.1).1 k.2
  have : h = Subgroup.inclusion hKG k := Subtype.ext hh
  rw [← this, hl]

/-- `τ(u) = c_u` on `K_lin`, a homomorphism to `(W, +)` (`transport:translation-kernel`). -/
noncomputable def kerEta (hc : I.CocOK ρ c) (hprops : I.Props ρ c lam) (hKG : KL I ≤ I.G) :
    KL I →* Multiplicative (Fin I.d → ZMod I.p) where
  toFun k := Multiplicative.ofAdd (c (Subgroup.inclusion hKG k))
  map_one' := by simp [cocycle_one hc]
  map_mul' k k' := by
    rw [map_mul, hc.1, hprops.2.1 _ (lam_incl hprops hKG k), one_mulVec]
    rfl

theorem kerEta_toAdd (hc : I.CocOK ρ c) (hprops : I.Props ρ c lam) (hKG : KL I ≤ I.G)
    (k : KL I) : (kerEta hc hprops hKG k).toAdd = c (Subgroup.inclusion hKG k) := rfl

variable [Fact I.p.Prime]

/-- **The instance of `struct:additive-kernel` for `τ` is valid**, with `η = τ`. -/
theorem kerInst_etaOK {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb)
    (hP : PermsOK I.m I.gens) (hlen : I.act.length = I.gens.length) (hρ : I.RepOK ρ)
    (hc : I.CocOK ρ c) (hprops : I.Props ρ c lam) (hKG : KL I ≤ I.G) :
    (kerInst memb I).EtaOK (kerEta hc hprops hKG) := by
  have : Fact (Nat.Prime (kerInst memb I).p) := inferInstanceAs (Fact I.p.Prime)
  intro j hj σ hσ
  have h := cOf_spec hmemb hP hlen hρ hc
    (g := Subgroup.inclusion hKG ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) hσ
  rw [getD_map_of_lt _ _ _ (by simpa [kerInst] using hj)]
  simp only [kerInst, List.getElem_map]
  exact congrArg Multiplicative.ofAdd h.symm

theorem kerInst_valid {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK memb)
    (hP : PermsOK I.m I.gens) (hlen : I.act.length = I.gens.length) (hρ : I.RepOK ρ)
    (hc : I.CocOK ρ c) (hprops : I.Props ρ c lam)
    (hk : ∀ l ∈ I.kgens, ∃ σ, PermRep I.m l σ ∧ σ ∈ I.G) : (kerInst memb I).Valid := by
  have : Fact (Nat.Prime (kerInst memb I).p) := inferInstanceAs (Fact I.p.Prime)
  refine ⟨Fact.out, fun l hl => ?_, by simp [kerInst], fun v hv => ?_,
    ⟨_, kerInst_etaOK hmemb hP hlen hρ hc hprops (KL_le hk)⟩⟩
  · obtain ⟨σ, hσ, -⟩ := hk l hl
    exact ⟨σ, hσ⟩
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv
    exact FpA.wellFormed_normVecP _ _

/-- The span of `τ(K_lin)` is `E`. -/
theorem span_kerEta (hc : I.CocOK ρ c) (hprops : I.Props ρ c lam) (hKG : KL I ≤ I.G) :
    Submodule.span (ZMod I.p) (Set.range fun k => (kerEta hc hprops hKG k).toAdd) = I.E c lam := by
  unfold TKInst.E
  congr 1
  ext v
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, lam_incl hprops hKG k, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hK : u.1 ∈ KL I := (hprops.1 u.1).2 ⟨u, rfl, hu⟩
    exact ⟨⟨u.1, hK⟩, rfl⟩

end Kernel

/-! ### Corrections and the quotient transporter -/

section Corr

variable {ρ : I.G →* Matrix (Fin I.d) (Fin I.d) (ZMod I.p)} {c : I.G → Fin I.d → ZMod I.p}
  {lam : I.G →* Equiv.Perm (Fin I.mJ)} [Fact I.p.Prime]

theorem forall₂_getD_of {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {i : ℕ} (hi : i < l₁.length) (d₁ : α) (d₂ : β) :
    R (l₁.getD i d₁) (l₂.getD i d₂) := by
  have hi' : i < l₂.length := h.length_eq ▸ hi
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi']
  have := (List.forall₂_iff_get.1 h).2 i hi hi'
  simpa using this

/-- **The correction has the prescribed translation**: for `z ∈ E`, `corr` lists an element
`u ∈ K_lin` with `τ(u) = z` (`transport:translation-kernel`). -/
theorem corr_spec {memb : PermGrp × List ℕ → Option SLP} (hc : I.CocOK ρ c)
    (hprops : I.Props ρ c lam) (hKG : KL I ≤ I.G) {ao : AddKerInst.Out}
    (hao : (kerInst memb I).Spec ao) (hEta : (kerInst memb I).EtaOK (kerEta hc hprops hKG))
    {z : FVec} (hz : decVec (decFp I.p) I.d z ∈ I.E c lam) :
    ∃ u : I.G, PermRep I.m (corr ao I z) u.1 ∧ lam u = 1 ∧ c u = decVec (decFp I.p) I.d z := by
  obtain ⟨-, hspan, -, -⟩ := hao _ hEta
  obtain ⟨hs, hrep, hval⟩ : ∃ hs : List (KL I),
      List.Forall₂ (fun l (h : KL I) => PermRep I.m l h.1) ao.2.1 hs ∧
      List.Forall₂ (fun w (h : KL I) => decVec (decFp I.p) I.d w =
        (kerEta hc hprops hKG h).toAdd) ao.1 hs :=
    (hao _ hEta).2.2.1
  change Submodule.span (ZMod I.p) {v | ∃ w ∈ ao.1, decVec (decFp I.p) I.d w = v} =
    Submodule.span (ZMod I.p) (Set.range fun k => (kerEta hc hprops hKG k).toAdd) at hspan
  rw [span_kerEta] at hspan
  have hmem : decVec (decFp I.p) I.d z ∈ spanVecs (decFp I.p) I.d ao.1 := by
    rw [spanVecs, hspan]; exact hz
  have hcoef := coefK_spec (p := I.p) I.d ao.1 z hmem
  set cs := coefK I.p I.d ao.1 z
  have hl1 := hrep.length_eq
  have hl2 := hval.length_eq
  let uK : KL I := ((List.range ao.2.1.length).map fun i => hs.getD i 1 ^ cs.getD i 0).prod
  have hperm : PermRep I.m (corr ao I z) uK.1 := by
    have h := permRep_wordN (n := I.m) (hs := ao.2.1) (f := fun i => (hs.getD i 1).1)
      (fun i hi => forall₂_getD_of hrep hi [] 1) cs
    rw [Subgroup.val_list_prod, List.map_map]
    have e : List.map (Subtype.val ∘ fun i => hs.getD i 1 ^ cs.getD i 0) (List.range ao.2.1.length)
        = List.map (fun i => (hs.getD i 1).1 ^ cs.getD i 0) (List.range ao.2.1.length) :=
      List.map_congr_left fun i _ => by simp
    rw [e]
    exact h
  have heta : (kerEta hc hprops hKG uK).toAdd = decVec (decFp I.p) I.d z := by
    show (kerEta hc hprops hKG
      ((List.range ao.2.1.length).map fun i => hs.getD i 1 ^ cs.getD i 0).prod).toAdd = _
    rw [← hcoef, map_list_prod, toAdd_list_sum, List.map_map, List.map_map, sum_range_eq_sum_fin]
    rw [sum_fin_congr (show ao.2.1.length = ao.1.length by rw [hl1, hl2])]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply]
    rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod I.p)]
    have hv := forall₂_getD_of hval (i := i) i.isLt [] 1
    rw [List.getD_eq_getElem _ _ i.isLt] at hv
    rw [← hv]
    rfl
  exact ⟨Subgroup.inclusion hKG uK, hperm, lam_incl hprops hKG uK, heta⟩

/-- `ρ̂_h(c_u) = c_{h u h⁻¹}` for `u ∈ K_lin` (`transport:translation-kernel`). -/
theorem rho_c_conj (hc : I.CocOK ρ c) (hprops : I.Props ρ c lam) (h u : I.G) (hu : lam u = 1) :
    (ρ h).mulVec (c u) = c (h * u * h⁻¹) := by
  have e1 : c (h * u * h⁻¹) = c (h * u) + (ρ (h * u)).mulVec (c h⁻¹) := hc.1 _ _
  have e2 : c (h * u) = c h + (ρ h).mulVec (c u) := hc.1 _ _
  have e3 : ρ (h * u) = ρ h := by rw [map_mul, hprops.2.1 u hu, mul_one]
  have e4 : c h + (ρ h).mulVec (c h⁻¹) = 0 := by rw [← hc.1, mul_inv_cancel, cocycle_one hc]
  rw [e1, e2, e3, add_right_comm, e4, zero_add]

/-- **`E` is `ρ̂(G)`-invariant** (`transport:translation-kernel`). -/
theorem E_inv (hc : I.CocOK ρ c) (hprops : I.Props ρ c lam) (h : I.G) {v : Fin I.d → ZMod I.p}
    (hv : v ∈ I.E c lam) : (ρ h).mulVec v ∈ I.E c lam := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨u, hu, rfl⟩ := hv
    rw [rho_c_conj hc hprops h u hu]
    exact Submodule.subset_span ⟨_, by rw [map_mul, map_mul, hu, map_inv]; group, rfl⟩
  | zero => simp
  | add v w _ _ hv hw => rw [mulVec_add]; exact add_mem hv hw
  | smul a v _ hv => rw [mulVec_smul]; exact Submodule.smul_mem _ a hv

/-- **`λ(h)` lies in the quotient transporter exactly when `c_h - y ∈ E`**: the action on `W / E`
factors through `J` (`transport:translation-kernel`). -/
theorem mem_QT_iff (hc : I.CocOK ρ c) (hprops : I.Props ρ c lam) (g : I.G) :
    lam g ∈ I.QT c lam ↔ c g - decVec (decFp I.p) I.d I.y ∈ I.E c lam := by
  constructor
  · rintro ⟨h, hh, hE⟩
    have hk : lam (h⁻¹ * g) = 1 := by rw [map_mul, map_inv, hh, inv_mul_cancel]
    have e : c g = c h + (ρ h).mulVec (c (h⁻¹ * g)) := by
      rw [← hc.1, mul_inv_cancel_left]
    rw [e, show c h + (ρ h).mulVec (c (h⁻¹ * g)) - decVec (decFp I.p) I.d I.y =
      (c h - decVec (decFp I.p) I.d I.y) + (ρ h).mulVec (c (h⁻¹ * g)) by abel]
    exact add_mem hE (E_inv hc hprops h (Submodule.subset_span ⟨_, hk, rfl⟩))
  · intro h
    exact ⟨g, rfl, h⟩

end Corr

/-! ### Correctness -/

/-- A subgroup is generated by its intersection with a kernel together with elements whose
images generate its image (as `GroupIso.GroupIsoSec.subgroup_eq_closure_of_map`). -/
theorem subgroup_eq_closure_of_map' {G J : Type*} [Group G] [Group J] (lam : G →* J)
    {S : Subgroup G} (X : Set G) (hX : X ⊆ S)
    (hmap : S.map lam ≤ (Subgroup.closure X).map lam) :
    S = Subgroup.closure ((S ⊓ lam.ker : Subgroup G) ∪ X) := by
  apply le_antisymm
  · intro s hs
    obtain ⟨x, hx, hxs⟩ := hmap ⟨s, hs, rfl⟩
    have hxS : x ∈ S := (Subgroup.closure_le S).2 hX hx
    have hk : x⁻¹ * s ∈ S ⊓ lam.ker :=
      Subgroup.mem_inf.2 ⟨S.mul_mem (S.inv_mem hxS) hs, MonoidHom.mem_ker.2 (by simp [hxs])⟩
    rw [show s = x * (x⁻¹ * s) by group]
    exact mul_mem (Subgroup.closure_mono Set.subset_union_right hx)
      (Subgroup.subset_closure (Or.inl hk))
  · rw [Subgroup.closure_le]
    rintro x (hx | hx)
    · exact hx.1
    · exact hX hx

theorem forall₂_build {α β γ : Type*} {R : α → β → Prop} {S : α → γ → Prop} {f : γ → β}
    {l₁ : List α} {l₂ : List β} (h : List.Forall₂ R l₁ l₂)
    (hstep : ∀ a b, R a b → b ∈ l₂ → ∃ x, S a x ∧ f x = b) :
    ∃ l₃ : List γ, List.Forall₂ S l₁ l₃ ∧ l₃.map f = l₂ := by
  induction h with
  | nil => exact ⟨[], List.Forall₂.nil, rfl⟩
  | @cons a b l₁ l₂ hab _ ih =>
    obtain ⟨x, hx, hfx⟩ := hstep a b hab (List.mem_cons_self ..)
    obtain ⟨l₃, h₃, hf₃⟩ := ih fun a' b' h' hb' => hstep a' b' h' (List.mem_cons_of_mem _ hb')
    exact ⟨x :: l₃, List.Forall₂.cons hx h₃, by simp [hfx, hf₃]⟩

theorem forall₂_exists_right' {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

section Main

variable {ρ : I.G →* Matrix (Fin I.d) (Fin I.d) (ZMod I.p)} {c : I.G → Fin I.d → ZMod I.p}

/-- The source stabilizer `Stab_{G,α}(0) = {h : c_h = 0}`. -/
def stabG (hc : I.CocOK ρ c) : Subgroup I.G where
  carrier := {h | c h = 0}
  one_mem' := cocycle_one hc
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [hc.1, ha, hb, mulVec_zero, add_zero]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [cocycle_inv hc, ha, mulVec_zero, neg_zero]

theorem rho_inv_mulVec (h : I.G) (v : Fin I.d → ZMod I.p) :
    (ρ h⁻¹).mulVec ((ρ h).mulVec v) = v := by
  rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]

end Main

/-- **Correctness of the algorithm of `transport:translation-kernel`**, for
correct membership and normal closure algorithms. -/
theorem tkAlg_spec {memb : PermGrp × List ℕ → Option SLP}
    {nc : PermGrp × List (List ℕ) → ElemsOut} (hmemb : MembOK memb) (hnc : NCSpec nc)
    (I : TKInst) (hI : I.Valid) : I.Spec (tkAlg memb nc I) := by
  obtain ⟨hp, hP, hlen, -, hJ, -, -, hll, hlifts, hk, -, ⟨-, -, lam, -, -, hlam⟩, hall⟩ := hI
  have := Fact.mk hp
  intro ρ c hρ hc
  have hprops := hall ρ c lam hρ hc hlam
  have hKG := KL_le hk
  have hEta := kerInst_etaOK hmemb hP hlen hρ hc hprops hKG
  have hao : (kerInst memb I).Spec (addKerAlg nc (kerInst memb I)) :=
    addKerAlg_spec hnc _ (kerInst_valid hmemb hP hlen hρ hc hprops hk)
  set ao := addKerAlg nc (kerInst memb I) with hao_def
  have hT := hprops.2.2
  set y := decVec (decFp I.p) I.d I.y with hy
  unfold tkAlg
  cases hq : I.qout with
  | none =>
    rw [hq] at hT
    intro g hg hgT
    obtain ⟨hg', hcy⟩ := hgT
    apply hT (lam ⟨g, hg'⟩) (hlam.2.1 ▸ ⟨_, rfl⟩)
    refine (mem_QT_iff hc hprops _).2 ?_
    rw [hcy, sub_self]
    exact zero_mem _
  | some ag =>
    obtain ⟨a, sbar⟩ := ag
    rw [hq] at hT
    obtain ⟨a', ha, haJ, haT, gs', hgs, hgsJ, hgen⟩ := hT
    obtain ⟨h0, hh0, hlh0⟩ := liftJ_spec hmemb hJ hll hlifts hlam ha haJ
    have hc0 : c h0 - y ∈ I.E c lam := (mem_QT_iff hc hprops h0).1 (hlh0 ▸ haT)
    have hcOf : ∀ {l : List ℕ} {g : I.G}, PermRep I.m l g.1 →
        decVec (decFp I.p) I.d (cOf memb I l) = c g := fun hl => cOf_spec hmemb hP hlen hρ hc hl
    -- the witness
    obtain ⟨u0, hu0, hlu0, hcu0⟩ := corr_spec hc hprops hKG hao hEta
      (z := FpA.vecAddP I.p I.d I.y (FpA.vecNegP I.p I.d (cOf memb I (liftJ memb I a)))) (by
        rw [FpA.decVec_vecAddP, FpA.decVec_vecNegP, hcOf hh0, ← hy,
          show y + -c h0 = -(c h0 - y) by abel]
        exact neg_mem hc0)
    rw [FpA.decVec_vecAddP, FpA.decVec_vecNegP, hcOf hh0, ← hy] at hcu0
    have hg0 : c (u0 * h0) = y := by
      rw [hc.1, hprops.2.1 u0 hlu0, one_mulVec, hcu0]
      abel
    have hg0rep : PermRep I.m (fixW memb ao I a) (u0 * h0).1 := permRep_mulN hu0 hh0
    -- the stabilizer generators
    obtain ⟨X, hX, hXmap⟩ := forall₂_build (S := fun (s : List ℕ) (x : I.G) =>
        PermRep I.m (fixS memb ao I s) x.1 ∧ c x = 0) (f := lam) hgs (by
      intro s s' hs hs'
      have hs'J := hgsJ s' hs'
      have hT' := ((hgen s').1 (Subgroup.subset_closure hs')).2
      obtain ⟨hh, hhrep, hlhh⟩ := liftJ_spec hmemb hJ hll hlifts hlam hs hs'J
      have h1 : c (h0 * hh) - y ∈ I.E c lam := by
        refine (mem_QT_iff hc hprops _).1 ?_
        rw [map_mul, hlh0, hlhh]
        exact hT'
      have h2 : (ρ h0).mulVec (c hh) ∈ I.E c lam := by
        have := sub_mem h1 hc0
        rwa [hc.1, show c h0 + (ρ h0).mulVec (c hh) - y - (c h0 - y) = (ρ h0).mulVec (c hh) by
          abel] at this
      have h3 : c hh ∈ I.E c lam := by
        have := E_inv hc hprops h0⁻¹ h2
        rwa [rho_inv_mulVec] at this
      obtain ⟨us, hus, hlus, hcus⟩ := corr_spec hc hprops hKG hao hEta
        (z := FpA.vecNegP I.p I.d (cOf memb I (liftJ memb I s))) (by
          rw [FpA.decVec_vecNegP, hcOf hhrep]
          exact neg_mem h3)
      rw [FpA.decVec_vecNegP, hcOf hhrep] at hcus
      refine ⟨us * hh, ⟨permRep_mulN hus hhrep, ?_⟩, ?_⟩
      · rw [hc.1, hprops.2.1 us hlus, one_mulVec, hcus, neg_add_cancel]
      · rw [map_mul, hlus, one_mul, hlhh])
    -- the kernel generators
    obtain ⟨ks, hks, hkcl⟩ : ∃ ks : List (Equiv.Perm (Fin I.m)),
        List.Forall₂ (PermRep I.m) ao.2.2 ks ∧ ∀ g, g ∈ Subgroup.closure {x | x ∈ ks} ↔
          ∃ h : KL I, h.1 = g ∧ kerEta hc hprops hKG h = 1 := (hao _ hEta).2.2.2
    have hksG : ∀ g ∈ ks, g ∈ I.G := by
      intro g hg
      obtain ⟨h, rfl, -⟩ := (hkcl g).1 (Subgroup.subset_closure hg)
      exact hKG h.2
    let KS : Set I.G := {u | u.1 ∈ ks}
    let XS : Set I.G := {x | x ∈ X}
    have himg : I.G.subtype '' (KS ∪ XS) = {g | g ∈ X.map Subtype.val ++ ks} := by
      ext g
      simp only [Set.mem_image, Set.mem_union, List.mem_append, List.mem_map, Set.mem_ofPred_eq,
        KS, XS]
      constructor
      · rintro ⟨u, hu | hu, rfl⟩
        · exact Or.inr hu
        · exact Or.inl ⟨u, hu, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | hg)
        · exact ⟨x, Or.inr hx, rfl⟩
        · exact ⟨⟨g, hksG g hg⟩, Or.inl hg, rfl⟩
    have hKS : ∀ u : I.G, u.1 ∈ Subgroup.closure {x | x ∈ ks} → u ∈ Subgroup.closure KS := by
      intro u hu
      have e : (Subgroup.closure KS).map I.G.subtype = Subgroup.closure {x | x ∈ ks} := by
        rw [MonoidHom.map_closure]
        congr 1
        ext g
        simp only [Set.mem_image, Set.mem_ofPred_eq, KS]
        exact ⟨fun ⟨u, hu, hug⟩ => hug ▸ hu, fun hg => ⟨⟨g, hksG g hg⟩, hg, rfl⟩⟩
      rw [← e] at hu
      obtain ⟨v, hv, hvu⟩ := hu
      rwa [Subtype.ext hvu] at hv
    have hXS : XS ⊆ stabG hc := by
      intro x hx
      obtain ⟨s, -, hs⟩ := forall₂_exists_right' hX hx
      exact hs.2
    have hstab : stabG hc = Subgroup.closure (KS ∪ XS) := by
      apply le_antisymm
      · have hmap : (stabG hc).map lam ≤ (Subgroup.closure XS).map lam := by
          rintro _ ⟨h, hh, rfl⟩
          have himgX : lam '' XS = {g | g ∈ gs'} := by
            rw [← hXmap]
            ext g
            simp [XS]
          rw [MonoidHom.map_closure, himgX]
          refine (hgen _).2 ⟨hlam.2.1 ▸ ⟨h, rfl⟩, ?_⟩
          rw [← hlh0, ← map_mul]
          refine (mem_QT_iff hc hprops _).2 ?_
          have hh' : c h = 0 := hh
          rw [hc.1, hh', mulVec_zero, add_zero]
          exact hc0
        rw [subgroup_eq_closure_of_map' lam XS hXS hmap]
        rw [Subgroup.closure_le]
        rintro u (⟨hu1, hu2⟩ | hu)
        swap
        · exact Subgroup.subset_closure (Or.inr hu)
        have hu1' : c u = 0 := hu1
        have hK : u.1 ∈ KL I := (hprops.1 u.1).2 ⟨u, rfl, hu2⟩
        have hcl : u.1 ∈ Subgroup.closure {x | x ∈ ks} := by
          refine (hkcl u.1).2 ⟨⟨u.1, hK⟩, rfl, ?_⟩
          apply Multiplicative.toAdd.injective
          rw [kerEta_toAdd, toAdd_one]
          exact hu1'
        exact Subgroup.closure_mono Set.subset_union_left (hKS u hcl)
      · rw [Subgroup.closure_le]
        rintro u (hu | hu)
        · obtain ⟨h, hh, hη⟩ := (hkcl u.1).1 (Subgroup.subset_closure hu)
          have e : Subgroup.inclusion hKG h = u := Subtype.ext hh
          show c u = 0
          rw [← e, ← kerEta_toAdd hc hprops hKG h, hη, toAdd_one]
        · exact hXS hu
    show TransOutSpec I.G (I.GT c)
      (some (fixW memb ao I a, sbar.map (fixS memb ao I) ++ ao.2.2))
    refine ⟨(u0 * h0).1, hg0rep, (u0 * h0).2, ⟨(u0 * h0).2, hg0⟩, X.map Subtype.val ++ ks, ?_,
      ?_, fun h => ?_⟩
    · refine List.rel_append ?_ hks
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      exact hX.imp fun _ _ h => h.1
    · intro g hg
      rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
        exact x.2
      · exact hksG g hg
    · rw [← himg, ← MonoidHom.map_closure, ← hstab]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨u.2, (u0 * h0 * u).2, ?_⟩
        show c (u0 * h0 * u) = y
        have hu' : c u = 0 := hu
        rw [hc.1, hu', mulVec_zero, add_zero, hg0]
      · rintro ⟨hG, hg, hcy⟩
        refine ⟨⟨h, hG⟩, ?_, rfl⟩
        have e : c (u0 * h0 * ⟨h, hG⟩) = y := hcy
        rw [hc.1, hg0] at e
        have e2 : (ρ (u0 * h0)).mulVec (c ⟨h, hG⟩) = 0 := by
          have := congrArg (· - y) e
          simpa using this
        show c ⟨h, hG⟩ = 0
        have := rho_inv_mulVec (ρ := ρ) (u0 * h0) (c ⟨h, hG⟩)
        rw [e2, mulVec_zero] at this
        exact this.symm

end GroupIso.F1Prelim
