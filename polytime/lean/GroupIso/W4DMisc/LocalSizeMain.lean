import GroupIso.W4DMisc.LocalSizeSpec
import GroupIso.W4DMisc.LocalSizePT
import GroupIso.Cited.Algorithmic.Sims71

/-!
# `transport:local-size` for a symbolic affine group

`transport:local-size` (restated `transport:local-size`; proof of `transport:local-size`): items (i)–(iii) for `S ≤ E ≤ M⁺ ⋊ G` given by
generator pairs, in polynomial time.

* `spec_lifts`, `spec_basis`, `spec_memb`, `spec_compress`, `spec_J`, `spec_corr`: the six outputs
  of `lsAlg` satisfy the six clauses of `AffGroupInst.Spec`.
* `localSize_alg`: the algorithm, from the cited `sims71_membership`, `sims71_succinctGens` and
  `kl90_presentation` (the presentation of `π(S)`, `prelim:quotient-model`, `K = 1`).
-/

namespace GroupIso.W4DMisc

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.GroupIsoSec.ModAlg Matrix
  Turing.MultiTapeTM

section Spec

variable {memb : PermGrp × List ℕ → Option SLP} {pres : QuotGrp → ElemsOut × List QuotGrp.Word}
  {succ : PermGrp → List ℕ}
  (hmemb : ∀ (G : PermGrp) (σ : List ℕ), G.Valid → (∃ τ, PermRep G.m σ τ) →
    G.MembSpec σ (memb (G, σ)))
  (hpres : ∀ Q : QuotGrp, Q.Valid → Q.PresSpec (pres Q))
  (hsucc : ∀ G : PermGrp, G.Valid → G.SuccinctSpec (succ G))
  {I : AffGroupInst} (hv : I.Valid)
  {ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)} (hρ : I.RepOK ρ)

local notation "S" => I.pairGroup ρ I.sGens

include hv in
theorem map_rightHom_eq : (S).map SemidirectProduct.rightHom =
    Subgroup.closure (SemidirectProduct.rightHom '' {x | x ∈ sElts hv ρ}) := by
  rw [pairGroup_sGens hv, MonoidHom.map_closure]

include hv in
/-- (i) The generators of `S` lift generators of `π(S)`. -/
theorem spec_lifts : ∃ xs : List (I.SD ρ), List.Forall₂ AffGroupInst.PairRep I.sGens xs ∧
    (∀ x ∈ xs, x ∈ S) ∧
    Subgroup.closure {g | ∃ x ∈ xs, x.right = g} = (S).map SemidirectProduct.rightHom := by
  refine ⟨sElts hv ρ, sElts_rep hv, fun x hx => sElts_mem hv hx, ?_⟩
  rw [map_rightHom_eq hv]
  congr 1

include hmemb hpres hv hρ in
theorem inlSub_eq [Fact I.p.Prime] :
    inlSub S = spanVecs (decFp I.p) I.n (kerBasis memb pres I) := by
  ext v
  exact inl_mem_iff hmemb hpres hv hρ v

include hv in
theorem kerBasis_li : LinearIndependent (ZMod I.p)
    (fun k : Fin (kerBasis memb pres I).length =>
      decVec (decFp I.p) I.n (kerBasis memb pres I)[k]) := by
  have := Fact.mk hv.prime
  exact (spanClose_spec (p := I.p) (n := I.n) _ _).1

include hmemb hpres hv hρ in
/-- (i) A basis of `S ∩ M`. -/
theorem spec_basis : LinearIndependent (ZMod I.p)
      (fun k : Fin (kerBasis memb pres I).length =>
        decVec (decFp I.p) I.n (kerBasis memb pres I)[k]) ∧
    ((Submodule.span (ZMod I.p) {v | ∃ u ∈ kerBasis memb pres I, decVec (decFp I.p) I.n u = v} :
      Submodule (ZMod I.p) (Fin I.n → ZMod I.p)) : Set (Fin I.n → ZMod I.p)) =
      {v | SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ S} := by
  refine ⟨kerBasis_li hv, ?_⟩
  ext v
  exact (inl_mem_iff hmemb hpres hv hρ v).symm

include hmemb hpres hv hρ in
/-- (ii) Membership. -/
theorem spec_memb : membAns memb pres I = true ↔
    ∃ x, AffGroupInst.PairRep I.query x ∧ x ∈ S := by
  have := Fact.mk hv.prime
  have hqmem : I.query ∈ I.eGens ++ I.sGens ++ [I.query] := List.mem_append_right _ (by simp)
  obtain ⟨hqrep, hqG⟩ := pair_perm hv hqmem
  unfold membAns
  rw [Bool.and_eq_true, Option.isSome_iff_ne_none]
  by_cases hin : decPerm I.m I.query.2 ∈ (sGrp I).G
  · obtain ⟨y, hyS, hψ, hrel⟩ := sElem_spec hmemb hv hρ hqrep hin
    have hsome : memb (sGrp I, I.query.2) ≠ none := by
      intro hnone
      have h := hmemb (sGrp I) I.query.2 (sPerms_ok hv) ⟨_, hqrep⟩
      rw [hnone] at h
      exact h hin
    have hyr : y.right = ⟨decPerm I.m I.query.2, hqG⟩ := Subtype.ext hψ
    rw [FpLA.memSpan_iff, decVec_vecAddP, decVec_vecNegP, hrel.1]
    constructor
    · rintro ⟨-, hmem⟩
      rw [← inl_mem_iff hmemb hpres hv hρ] at hmem
      refine ⟨SemidirectProduct.inl (Multiplicative.ofAdd (decVec (decFp I.p) I.n I.query.1 +
        -Multiplicative.toAdd y.left)) * y, ⟨?_, ?_⟩, Subgroup.mul_mem _ hmem hyS⟩
      · rw [toAdd_mul_left]
        simp
      · show PermRep I.m I.query.2 (y.right).1
        rw [hyr]; exact hqrep
    · rintro ⟨x, hx, hxS⟩
      refine ⟨hsome, ?_⟩
      have hxr : x.right = y.right := by
        rw [hyr]; exact Subtype.ext (decPerm_eq hx.2).symm
      have h1 : x * y⁻¹ ∈ S := Subgroup.mul_mem _ hxS (Subgroup.inv_mem _ hyS)
      have h2 := mem_kerBasis_of_mem hmemb hpres hv hρ h1 (mul_inv_right hxr)
      rw [toAdd_mul_inv_left hxr, ← hx.1, ← sub_eq_add_neg] at *
      exact h2
  · have hnone : memb (sGrp I, I.query.2) = none := by
      by_contra hne
      obtain ⟨P, hP⟩ := Option.ne_none_iff_exists'.1 hne
      have h := hmemb (sGrp I) I.query.2 (sPerms_ok hv) ⟨_, hqrep⟩
      rw [hP] at h
      obtain ⟨-, hs, hrep, heval⟩ := h
      obtain ⟨τ, hτ, rfl⟩ : ∃ τ, PermRep I.m I.query.2 τ ∧ hs = [τ] := by
        cases hrep with
        | cons h1 h2 => cases h2; exact ⟨_, h1, rfl⟩
      apply hin
      rw [decPerm_eq hτ]
      have : τ ∈ (sGrp I).G := by
        have hmem := SLP.eval_mem_closure ((sGrp I).gens.map (decPerm (sGrp I).m)) P τ
          (by rw [heval]; exact List.mem_singleton_self _)
        show τ ∈ genGroup I.m (sPerms I)
        rw [genGroup_eq_closure_decPerm (sPerms_ok hv)]
        exact hmem
      exact this
    simp only [hnone, ne_eq, not_true_eq_false, false_and, false_iff, not_exists, not_and]
    intro x hx hxS
    apply hin
    have h1 : x.right ∈ (S).map SemidirectProduct.rightHom := ⟨x, hxS, rfl⟩
    rw [mem_map_rightHom_iff hv] at h1
    rwa [decPerm_eq hx.2]

/-! ### Compression and `S ∩ π⁻¹(J)` -/

theorem exists_forall₂ {α β : Type*} {R : α → β → Prop} {l : List α}
    (h : ∀ a ∈ l, ∃ b, R a b) : ∃ bs, List.Forall₂ R l bs := by
  induction l with
  | nil => exact ⟨[], List.Forall₂.nil⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨bs, hbs⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: bs, List.Forall₂.cons hb hbs⟩

theorem forall₂_exists_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, h⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- The translations by the basis vectors. -/
noncomputable def basisElts (ρ : I.G →* Matrix (Fin I.n) (Fin I.n) (ZMod I.p)) (B : List FVec) :
    List (I.SD ρ) :=
  B.map fun b => SemidirectProduct.inl (Multiplicative.ofAdd (decVec (decFp I.p) I.n b))

theorem basisElts_rep (B : List FVec) :
    List.Forall₂ AffGroupInst.PairRep (B.map (idPair I)) (basisElts ρ B) := by
  unfold basisElts
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.2 fun b _ => ⟨rfl, ?_⟩
  exact permRep_range

include hmemb hpres hv hρ in
theorem basisElts_mem {x : I.SD ρ} (hx : x ∈ basisElts ρ (kerBasis memb pres I)) : x ∈ S := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
  exact (inl_mem_iff hmemb hpres hv hρ _).2 (Submodule.subset_span ⟨b, hb, rfl⟩)

include hmemb hpres hv hρ in
/-- An element of `S` lies in a subgroup containing the translations by the basis and an element
with the same image in `G`. -/
theorem mem_of_same_right {H : Subgroup (I.SD ρ)}
    (hB : ∀ x ∈ basisElts ρ (kerBasis memb pres I), x ∈ H) {s y : I.SD ρ} (hs : s ∈ S)
    (hy : y ∈ S) (hyH : y ∈ H) (hr : y.right = s.right) : s ∈ H := by
  have := Fact.mk hv.prime
  have h1 : s * y⁻¹ ∈ S := Subgroup.mul_mem _ hs (Subgroup.inv_mem _ hy)
  have h2 := mem_kerBasis_of_mem hmemb hpres hv hρ h1 (mul_inv_right hr.symm)
  have hle : spanVecs (decFp I.p) I.n (kerBasis memb pres I) ≤ inlSub H := by
    rw [spanVecs, Submodule.span_le]
    rintro _ ⟨b, hb, rfl⟩
    exact hB _ (List.mem_map_of_mem hb)
  have h3 : s * y⁻¹ ∈ H := by
    rw [eq_inl_of_right (mul_inv_right hr.symm)]
    exact hle h2
  have : s = s * y⁻¹ * y := by group
  rw [this]
  exact H.mul_mem h3 hyH

theorem log_add_le {A : ℕ} (hA : A ≠ 0) {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    Nat.log 2 A + k ≤ Nat.log 2 (A * p ^ k) := by
  have h2 : ∀ k, Nat.log 2 (A * 2 ^ k) = Nat.log 2 A + k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, Nat.log_mul_base (by norm_num) (by positivity), ih]
      ring
  rw [← h2 k]
  exact Nat.log_mono_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp k))

include hmemb hpres hv hρ in
theorem card_inlSub [Fact I.p.Prime] :
    Nat.card (inlSub S) = I.p ^ (kerBasis memb pres I).length := by
  rw [inlSub_eq hmemb hpres hv hρ]
  have hspan : spanVecs (decFp I.p) I.n (kerBasis memb pres I) = Submodule.span (ZMod I.p)
      (Set.range fun k : Fin (kerBasis memb pres I).length =>
        decVec (decFp I.p) I.n (kerBasis memb pres I)[k]) := by
    unfold spanVecs
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨v, hv', rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv'
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, List.getElem_mem k.2, rfl⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod I.p), hspan,
    finrank_span_eq_card (kerBasis_li hv), Nat.card_zmod, Fintype.card_fin]

include hv in
theorem card_map_rightHom : Nat.card ((S).map SemidirectProduct.rightHom) = Nat.card (sGrp I).G := by
  rw [← Subgroup.card_map_of_injective (f := I.G.subtype) Subtype.val_injective]
  congr 2
  ext σ
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact (mem_map_rightHom_iff hv g).1 hg
  · intro hσ
    have hσG : σ ∈ I.G := by
      have : (sGrp I).G ≤ I.G := by
        show genGroup I.m (sPerms I) ≤ _
        rw [genGroup, Subgroup.closure_le]
        rintro τ ⟨l, hl, hτ⟩
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hl
        rw [← decPerm_eq hτ]
        exact (sGen_perm hv hq).2
      exact this hσ
    exact ⟨⟨σ, hσG⟩, (mem_map_rightHom_iff hv _).2 hσ, rfl⟩

include hmemb hpres hsucc hv hρ in
/-- (ii) Compression. -/
theorem spec_compress : ∃ xs : List (I.SD ρ),
    List.Forall₂ AffGroupInst.PairRep (compressed memb pres succ I) xs ∧
      Subgroup.closure {x | x ∈ xs} = S ∧ xs.length ≤ Nat.log 2 (Nat.card S) := by
  have := Fact.mk hv.prime
  obtain ⟨hidx, hlen, hcl⟩ := hsucc (sGrp I) (sPerms_ok hv)
  have hlenS : (sPerms I).length = I.sGens.length := List.length_map _
  have hsl : (sElts hv ρ).length = I.sGens.length := by simp [sElts]
  let ys := (succ (sGrp I)).map fun i => (sElts hv ρ).getD i 1
  have hys : List.Forall₂ AffGroupInst.PairRep ((succ (sGrp I)).map fun i =>
      I.sGens.getD i ([], [])) ys := by
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    refine List.forall₂_same.2 fun i hi => ?_
    have hi' : i < I.sGens.length := hlenS ▸ hidx i hi
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ (hsl ▸ hi')]
    exact (List.forall₂_iff_get.1 (sElts_rep hv (ρ := ρ))).2 i hi' (hsl ▸ hi')
  have hysS : ∀ y ∈ ys, y ∈ S := by
    intro y hy
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    rw [List.getD_eq_getElem?_getD]
    cases h : (sElts hv ρ)[i]? with
    | none => exact Subgroup.one_mem _
    | some x => exact sElts_mem hv (List.mem_of_getElem? h)
  refine ⟨ys ++ basisElts ρ (kerBasis memb pres I),
    List.rel_append hys (basisElts_rep _), le_antisymm ?_ ?_, ?_⟩
  · rw [Subgroup.closure_le]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hysS x hx
    · exact basisElts_mem hmemb hpres hv hρ hx
  · intro s hs
    -- an element of the closure of the lifts with the same image
    have hmap : (S).map SemidirectProduct.rightHom ≤
        (Subgroup.closure {x | x ∈ ys}).map SemidirectProduct.rightHom := by
      intro g hg
      rw [mem_map_rightHom_iff hv, ← hcl] at hg
      have hle : Subgroup.closure {σ | ∃ i ∈ succ (sGrp I),
          decPerm (sGrp I).m ((sGrp I).gens.getD i []) = σ} ≤
          ((Subgroup.closure {x | x ∈ ys}).map SemidirectProduct.rightHom).map I.G.subtype := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, hi, rfl⟩
        have hi' : i < I.sGens.length := hlenS ▸ hidx i hi
        refine ⟨((sElts hv ρ).getD i 1).right, ⟨_, Subgroup.subset_closure
          (List.mem_map_of_mem hi), rfl⟩, ?_⟩
        rw [List.getD_eq_getElem _ _ (hsl ▸ hi')]
        simp only [sElts, List.getElem_map, List.getElem_attach, sGrp, sPerms]
        rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
        rfl
      obtain ⟨g', hg', hgg'⟩ := hle hg
      rwa [Subtype.ext hgg'] at hg'
    obtain ⟨y, hy, hyr⟩ := hmap ⟨s, hs, rfl⟩
    have hyS : y ∈ S := (Subgroup.closure_le _).2 (fun y hy => hysS y hy) hy
    exact mem_of_same_right hmemb hpres hv hρ
      (fun x hx => Subgroup.subset_closure (List.mem_append_right _ hx)) hs hyS
      (Subgroup.closure_mono (fun x hx => List.mem_append_left _ hx) hy) hyr
  · rw [List.length_append, card_eq_mul, card_map_rightHom hv, card_inlSub hmemb hpres hv hρ]
    have hA : Nat.card (sGrp I).G ≠ 0 := Nat.card_pos.ne'
    have h1 : ys.length ≤ Nat.log 2 (Nat.card (sGrp I).G) := by
      simpa [ys] using hlen
    have h2 := log_add_le hA hv.prime.two_le (kerBasis memb pres I).length
    simp only [basisElts, List.length_map]
    exact (Nat.add_le_add_right h1 _).trans h2

include hmemb hpres hv hρ in
/-- (ii) Generators of `S ∩ π⁻¹(J)`. -/
theorem spec_J : ∃ xs : List (I.SD ρ), List.Forall₂ AffGroupInst.PairRep (jOut memb pres I) xs ∧
    Subgroup.closure {x | x ∈ xs} =
      S ⊓ (Subgroup.closure {σ : I.G | ∃ l ∈ I.jGens, PermRep I.m l σ.1}).comap
        SemidirectProduct.rightHom := by
  have := Fact.mk hv.prime
  let R : List ℕ → I.SD ρ → Prop := fun l y =>
    AffGroupInst.PairRep ((sElem memb I l).1, l) y ∧ y ∈ S
  have hex : ∀ l ∈ I.jGens, ∃ y, R l y := by
    intro l hl
    obtain ⟨σ, hσ, hσG⟩ := hv.jgens l hl
    have hJ := hv.J_le ρ hρ l hl ⟨σ, hσG⟩ hσ
    rw [mem_map_rightHom_iff hv] at hJ
    obtain ⟨y, hyS, hψ, hrel⟩ := sElem_spec hmemb hv hρ hσ hJ
    exact ⟨y, ⟨hrel.1.symm, by rw [show (y.right : Equiv.Perm (Fin I.m)) = σ from hψ]; exact hσ⟩, hyS⟩
  obtain ⟨ys, hys⟩ := exists_forall₂ hex
  have hysS : ∀ y ∈ ys, y ∈ S := fun y hy => by
    obtain ⟨l, -, h⟩ := forall₂_exists_right hys hy
    exact h.2
  refine ⟨ys ++ basisElts ρ (kerBasis memb pres I), List.rel_append ?_ (basisElts_rep _),
    le_antisymm ?_ ?_⟩
  · rw [List.forall₂_map_left_iff]
    exact hys.imp fun _ _ h => h.1
  · rw [Subgroup.closure_le]
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨l, hl, hr, hxS⟩ := forall₂_exists_right hys hx
      refine ⟨hxS, Subgroup.subset_closure ⟨l, hl, hr.2⟩⟩
    · refine ⟨basisElts_mem hmemb hpres hv hρ hx, ?_⟩
      obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      show _ ∈ Subgroup.comap SemidirectProduct.rightHom _
      rw [Subgroup.mem_comap, SemidirectProduct.rightHom_inl]
      exact Subgroup.one_mem _
  · rintro s ⟨hs, hsJ⟩
    have hle : Subgroup.closure {σ : I.G | ∃ l ∈ I.jGens, PermRep I.m l σ.1} ≤
        (Subgroup.closure {x | x ∈ ys}).map SemidirectProduct.rightHom := by
      rw [Subgroup.closure_le]
      rintro σ ⟨l, hl, hσ⟩
      obtain ⟨y, hy, hr, -⟩ := forall₂_exists_left hys hl
      refine ⟨y, Subgroup.subset_closure hy, Subtype.ext ?_⟩
      exact (PermRep.unique hr.2 hσ)
    obtain ⟨y, hy, hyr⟩ := hle hsJ
    have hyS : y ∈ S := (Subgroup.closure_le _).2 (fun y hy => hysS y hy) hy
    exact mem_of_same_right hmemb hpres hv hρ
      (fun x hx => Subgroup.subset_closure (List.mem_append_right _ hx)) hs hyS
      (Subgroup.closure_mono (fun x hx => List.mem_append_left _ hx) hy) hyr

/-! ### The correction equation -/

/-- The matrix with columns the decoded basis vectors. -/
noncomputable def basisMat (p n : ℕ) (B : List FVec) : Matrix (Fin n) (Fin B.length) (ZMod p) :=
  fun l j => decVec (decFp p) n B[j] l

theorem decVec_combo {p : ℕ} [Fact p.Prime] (n : ℕ) (B : List FVec) (c : FVec) :
    decVec (decFp p) n (combo p n B c) = (basisMat p n B).mulVec (decVec (decFp p) B.length c) := by
  funext i
  simp only [decVec, combo, Matrix.mulVec, dotProduct]
  rw [getD_map_range _ _ i.2, decFp_singleton, cast_dotP]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  simp only [vel, basisMat, decVec, decFp]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  rfl

theorem decMat_corrMat {p : ℕ} [Fact p.Prime] {n : ℕ} (A : FMat) (B : List FVec) :
    decMat (decFp p) A.length B.length
        (A.map fun row => B.map fun b => [dotP p n row b]) =
      decMat (decFp p) A.length n A * basisMat p n B := by
  ext i j
  have h1 : (A.map fun row => B.map fun b => [dotP p n row b]).getD i [] =
      B.map fun b => [dotP p n A[(i : ℕ)] b] := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  simp only [decMat, Matrix.mul_apply]
  rw [h1, List.getD_eq_getElem _ _ (by simp), List.getElem_map, decFp_singleton, cast_dotP]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [vel, basisMat, decVec, decFp]
  rw [List.getD_eq_getElem _ _ i.2]
  rfl

theorem mem_spanVecs_iff {p : ℕ} [Fact p.Prime] (n : ℕ) (B : List FVec) (v : Fin n → ZMod p) :
    v ∈ spanVecs (decFp p) n B ↔ ∃ c, (basisMat p n B).mulVec c = v := by
  have hspan : spanVecs (decFp p) n B = Submodule.span (ZMod p)
      (Set.range fun k : Fin B.length => decVec (decFp p) n B[k]) := by
    unfold spanVecs
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, List.getElem_mem k.2, rfl⟩
  rw [hspan, Submodule.mem_span_range_iff_exists_fun]
  have : ∀ c : Fin B.length → ZMod p,
      ∑ k, c k • decVec (decFp p) n B[k] = (basisMat p n B).mulVec c := by
    intro c
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, basisMat]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [this]

include hmemb hpres hv hρ in
/-- (iii) The correction equation in `S ∩ M`. -/
theorem spec_corr :
    match corrSol memb pres I with
    | none => ∀ u ∈ {v | SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ S},
        (decMat (decFp I.p) I.corrA.length I.n I.corrA).mulVec u ≠
          decVec (decFp I.p) I.corrA.length I.corrB
    | some u => decVec (decFp I.p) I.n u ∈ {v | SemidirectProduct.inl (Multiplicative.ofAdd v) ∈ S} ∧
        (decMat (decFp I.p) I.corrA.length I.n I.corrA).mulVec (decVec (decFp I.p) I.n u) =
          decVec (decFp I.p) I.corrA.length I.corrB := by
  have := Fact.mk hv.prime
  set B := kerBasis memb pres I with hB
  have hM : decMat (decFp I.p) I.corrA.length B.length (corrMat memb pres I) =
      decMat (decFp I.p) I.corrA.length I.n I.corrA * basisMat I.p I.n B :=
    decMat_corrMat I.corrA B
  unfold corrSol
  rw [← hB]
  cases hs : FpLA.solve I.p I.corrA.length B.length (corrMat memb pres I) I.corrB with
  | none =>
    simp only [Option.map_none]
    intro u hu heq
    have hu' := (inl_mem_iff hmemb hpres hv hρ u).1 hu
    rw [← hB, mem_spanVecs_iff] at hu'
    obtain ⟨c, rfl⟩ := hu'
    refine (FpLA.solve_eq_none_iff _ _ _ _).1 hs ⟨c, ?_⟩
    rw [hM, ← Matrix.mulVec_mulVec, heq]
  | some c =>
    simp only [Option.map_some]
    obtain ⟨hc, -⟩ := FpLA.solve_some hs
    refine ⟨?_, ?_⟩
    · show _ ∈ S
      rw [inl_mem_iff hmemb hpres hv hρ, ← hB, mem_spanVecs_iff, decVec_combo]
      exact ⟨_, rfl⟩
    · rw [decVec_combo, Matrix.mulVec_mulVec, ← hM, hc]

omit hρ in
include hmemb hpres hsucc hv in
/-- **The outputs are correct.** -/
theorem lsAlg_spec : AffGroupInst.Spec I (lsAlg memb pres succ I) := by
  intro ρ hρ
  exact ⟨spec_lifts hv, spec_basis hmemb hpres hv hρ, spec_memb hmemb hpres hv hρ,
    spec_compress hmemb hpres hsucc hv hρ, spec_J hmemb hpres hv hρ, spec_corr hmemb hpres hv hρ⟩

end Spec

/-- **`transport:local-size`**, the interface for symbolic affine groups (`transport:local-size`; proof of `transport:local-size`), from the cited permutation-group operations. -/
theorem localSize_alg : ∃ alg : AffGroupInst → AffGroupInst.Out,
    ComputableInPolyTime alg AffGroupInst.enc AffGroupInst.encOut ∧
      ∀ I : AffGroupInst, I.Valid → AffGroupInst.Spec I (alg I) := by
  obtain ⟨memb, hmembPT, hmemb⟩ := Cited.sims71_membership
  obtain ⟨pres, hpresPT, hpres⟩ := Cited.kl90_presentation
  obtain ⟨succ, hsuccPT, hsucc⟩ := Cited.sims71_succinctGens
  exact ⟨lsAlg memb pres succ, lsAlg_polyTime hmembPT hpresPT hsuccPT, fun I hv =>
    lsAlg_spec (fun G σ hG hσ => hmemb G σ hG hσ) hpres hsucc hv⟩

end GroupIso.W4DMisc
