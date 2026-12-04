import GroupIso.MatrixGroup.Alg.LayerGroup
import GroupIso.MatrixGroup.LC.FacPerm
import GroupIso.Cited.Algorithmic.KantorLuks90
import GroupIso.Cited.Algorithmic.Sims71

/-!
# `app:matrix-layer`: quotient-group operations on listed matrices

`app:matrix-operations`: a matrix group on `F_p^d` acts faithfully on its
`p^d` vectors, the permutation-group and quotient-group operations run on this action, and the
straight-line programs they return are evaluated on the original matrices. This file wraps three
of these operations as functions on lists of matrices, given the algorithms as parameters, and
proves their specifications in `GL(F_p^d)`:

* `serM`: a composition series of `⟨gs⟩` (`Cited.kl90_compositionSeries` with `K = 1`):
  `serM_spec`;
* `cenM`: the centraliser `C_X(Y)` of a normal subgroup `Y ⊴ X` (`Cited.kl90_centralizer` with
  `K = 1`): `cenM_spec`;
* `derM`: the derived subgroup `[X, X]`, as the normal closure of the commutators of the generators
  (`Cited.sims71_normalClosure`): `derM_spec`.

The context `c = (p, d, b)` collects the prime, the dimension and the budget `b ≥ p^d`.
-/

namespace GroupIso.MatrixGroup.W3Layer

open Turing.MultiTapeTM GroupIso.MatrixGroup.LCLinks GroupIso.GroupIsoSec.ModAlg
open GroupIso.GroupIsoSec.AddKer (commN permRep_commN)

/-! ### The operations -/

/-- The context `(p, d, b)`. -/
abbrev Ctx : Type := ℕ × ℕ × ℕ

/-- The number of vectors listed by `allVecs`: the degree of the permutation action. -/
abbrev deg (c : Ctx) : ℕ := (allVecs c.1 c.2.1 c.2.2).length

/-- Listed matrices as permutations of the vectors. -/
def toP (c : Ctx) (gs : List FMat) : List (List ℕ) := gs.map (vecPermL c.1 c.2.1 c.2.2)

/-- A straight-line program evaluated on listed matrices, in normal form. -/
def ev (c : Ctx) (gs : List FMat) (P : SLP) : List FMat :=
  (matOpsF.evalL (c.1, c.2.1) gs P).map (normF c.1 c.2.1)

/-- The quotient group `⟨gs⟩ / 1` of the Kantor–Luks model. -/
abbrev qg (c : Ctx) (gs : List FMat) : QuotGrp := ⟨deg c, toP c gs, []⟩

/-- The permutation group `⟨gs⟩`. -/
abbrev pg (c : Ctx) (gs : List FMat) : PermGrp := ⟨deg c, toP c gs⟩

/-- **A composition series** of `⟨gs⟩`, each term by generators. -/
def serM (cs : QuotGrp → List ElemsOut) (c : Ctx) (gs : List FMat) : List (List FMat) :=
  (cs (qg c gs)).map fun o => ev c gs o.2

/-- **The centraliser** of `⟨ys⟩` in `⟨xs⟩`, by generators. -/
def cenM (cen : QuotGrp × List (List ℕ) → ElemsOut) (c : Ctx) (xy : List FMat × List FMat) :
    List FMat :=
  ev c xy.1 (cen (qg c xy.1, toP c xy.2)).2

/-- The commutators of the listed generators, as permutations. -/
def commRels (c : Ctx) (gs : List FMat) : List (List ℕ) :=
  (toP c gs).flatMap fun a => (toP c gs).map fun b => commN (deg c) a b

/-- **The derived subgroup** of `⟨gs⟩`, by generators. -/
def derM (nc : PermGrp × List (List ℕ) → ElemsOut) (c : Ctx) (gs : List FMat) : List FMat :=
  ev c gs (nc (pg c gs, commRels c gs)).2

/-! ### Specifications of the cited operations -/

/-- The specification of `Cited.kl90_compositionSeries`. -/
def CompSpecA (cs : QuotGrp → List ElemsOut) : Prop :=
  ∀ I : QuotGrp, I.Valid → I.CompSpec (cs I)

/-- The specification of `Cited.kl90_centralizer`. -/
def CenSpecA (cen : QuotGrp × List (List ℕ) → ElemsOut) : Prop :=
  ∀ (I : QuotGrp) (N : List (List ℕ)), I.Valid → I.RepsOK N → NormalIn I.G (I.preL N) →
    I.RepsSpec (cen (I, N)) {g | g ∈ I.G ∧ ∀ n ∈ I.preL N, g * n * g⁻¹ * n⁻¹ ∈ I.K}

/-- The specification of `Cited.sims71_normalClosure`. -/
def NCSpecA (nc : PermGrp × List (List ℕ) → ElemsOut) : Prop :=
  ∀ (I : PermGrp) (T : List (List ℕ)), I.Valid → PermsOK I.m T →
    (∀ t ∈ T, decPerm I.m t ∈ I.G) →
    GensOutSpec I.m I.gens (nc (I, T)) (conjClosureIn I.G {x | ∃ t ∈ T, decPerm I.m t = x})

/-! ### Transfer along an injective homomorphism -/

section Transfer

variable {G G' : Type*} [Group G] [Group G'] {f : G →* G'} (hf : Function.Injective f)
include hf

theorem normalIn_map_iff {A B : Subgroup G} :
    NormalIn (A.map f) (B.map f) ↔ NormalIn A B := by
  constructor
  · intro h g hg x hx
    obtain ⟨y, hy, hxy⟩ := h (f g) ⟨g, hg, rfl⟩ (f x) ⟨x, hx, rfl⟩
    rw [← map_inv, ← map_mul, ← map_mul] at hxy
    rwa [← hf hxy]
  · rintro h _ ⟨g, hg, rfl⟩ _ ⟨x, hx, rfl⟩
    exact ⟨g * x * g⁻¹, h g hg x hx, by simp⟩

theorem maxNormal_of_map {A B : Subgroup G} (hle : B.map f ≤ A.map f) (hne : B.map f ≠ A.map f)
    (hn : NormalIn (A.map f) (B.map f))
    (hmax : ∀ L', B.map f ≤ L' → L' ≤ A.map f → NormalIn (A.map f) L' →
      L' = B.map f ∨ L' = A.map f) : MaxNormal A B := by
  refine ⟨(Subgroup.map_le_map_iff_of_injective hf).1 hle, fun h => hne (by rw [h]),
    (normalIn_map_iff hf).1 hn, fun L' h1 h2 h3 => ?_⟩
  rcases hmax (L'.map f) (Subgroup.map_mono h1) (Subgroup.map_mono h2)
      ((normalIn_map_iff hf).2 h3) with h | h
  · exact Or.inl (Subgroup.map_injective hf h)
  · exact Or.inr (Subgroup.map_injective hf h)

end Transfer

/-! ### Correctness -/

section Spec

variable {p : ℕ} [Fact p.Prime] {d b : ℕ}

theorem ev_spec {gs : List FMat} {es : List (GLin (ZMod p) (Vec p d))}
    (h : List.Forall₂ (IsLift p d) gs es) (P : SLP) :
    List.Forall₂ (IsLift p d) (ev (p, d, b) gs P) (P.eval es) := by
  rw [ev, List.forall₂_map_left_iff]
  exact (matOpsF_evalL_spec h P).imp fun _ _ h => isLift_normF h

/-- Evaluated programs give lifts in the group generated by the inputs. -/
theorem ev_liftsOK {H : Subgroup (GLin (ZMod p) (Vec p d))} {gs : List FMat}
    (h : LiftsOK p d H gs) (P : SLP) : LiftsOK p d H (ev (p, d, b) gs P) := by
  obtain ⟨es, hes, hesH⟩ := exists_forall₂_lifts h
  intro M hM
  rw [ev, List.mem_map] at hM
  obtain ⟨M', hM', rfl⟩ := hM
  obtain ⟨e, he, hMe⟩ := forall₂_mem_left (matOpsF_evalL_spec hes P) hM'
  exact liftsOK_normF_of_isLift hMe (SLP.eval_mem H es hesH P e he)

theorem matGroup_ev {gs : List FMat} {es : List (GLin (ZMod p) (Vec p d))}
    (h : List.Forall₂ (IsLift p d) gs es) (P : SLP) :
    matGroup p d (ev (p, d, b) gs P) = Subgroup.closure {e | e ∈ P.eval es} :=
  matGroup_eq_closure (ev_spec h P)

omit [Fact p.Prime] in
theorem decPerm_map_of_forall₂ {m : ℕ} {ls : List (List ℕ)} {hs : List (Equiv.Perm (Fin m))}
    (h : List.Forall₂ (PermRep m) ls hs) : ls.map (decPerm m) = hs := by
  induction h with
  | nil => rfl
  | cons hab _ ih => rw [List.map_cons, decPerm_eq hab, ih]

variable (hb : p ^ d ≤ b)
include hb

theorem toP_rep {gs : List FMat} {es : List (GLin (ZMod p) (Vec p d))}
    (h : List.Forall₂ (IsLift p d) gs es) :
    List.Forall₂ (PermRep (deg (p, d, b))) (toP (p, d, b) gs) (es.map (vecHom hb)) := by
  rw [toP, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp fun _ _ h => vecPermL_rep hb h

theorem toP_permsOK {gs : List FMat} {es : List (GLin (ZMod p) (Vec p d))}
    (h : List.Forall₂ (IsLift p d) gs es) : PermsOK (deg (p, d, b)) (toP (p, d, b) gs) :=
  fun l hl => by
    obtain ⟨σ, -, hσ⟩ := forall₂_mem_left (toP_rep hb h) hl
    exact ⟨σ, hσ⟩

theorem toP_dec {gs : List FMat} {es : List (GLin (ZMod p) (Vec p d))}
    (h : List.Forall₂ (IsLift p d) gs es) :
    (toP (p, d, b) gs).map (decPerm (deg (p, d, b))) = es.map (vecHom hb) :=
  decPerm_map_of_forall₂ (toP_rep hb h)

theorem genGroup_toP {gs : List FMat} {es : List (GLin (ZMod p) (Vec p d))}
    (h : List.Forall₂ (IsLift p d) gs es) :
    genGroup (deg (p, d, b)) (toP (p, d, b) gs) = (matGroup p d gs).map (vecHom hb) := by
  rw [genGroup_eq_closure_decPerm (toP_permsOK hb h), toP_dec hb h, matGroup_eq_closure h,
    MonoidHom.map_closure]
  congr 1
  ext σ
  simp only [List.mem_map, Set.mem_image, Set.mem_ofPred_eq]

omit hb in
theorem genGroup_nil (m : ℕ) : genGroup m [] = ⊥ := by
  rw [genGroup, eq_bot_iff, Subgroup.closure_le]
  rintro σ ⟨l, hl, -⟩
  simp at hl

theorem qg_G {gs : List FMat} {es : List (GLin (ZMod p) (Vec p d))}
    (h : List.Forall₂ (IsLift p d) gs es) :
    (qg (p, d, b) gs).G = (matGroup p d gs).map (vecHom hb) := genGroup_toP hb h

omit hb in
theorem qg_K (c : Ctx) (gs : List FMat) : (qg c gs).K = ⊥ := genGroup_nil _

theorem qg_valid {gs : List FMat} {es : List (GLin (ZMod p) (Vec p d))}
    (h : List.Forall₂ (IsLift p d) gs es) : (qg (p, d, b) gs).Valid := by
  refine ⟨toP_permsOK hb h, fun l hl => by simp at hl, ?_, ?_⟩
  · rw [qg_K]; exact bot_le
  · rw [qg_K]; intro g _ x hx; rw [Subgroup.mem_bot] at hx ⊢; rw [hx]; group

/-- The preimage of the subgroup given by evaluated representatives. -/
theorem qg_pre_evalS {gs : List FMat} {es : List (GLin (ZMod p) (Vec p d))}
    (h : List.Forall₂ (IsLift p d) gs es) (P : SLP) :
    (qg (p, d, b) gs).pre ((qg (p, d, b) gs).evalS P) =
      (matGroup p d (ev (p, d, b) gs P)).map (vecHom hb) := by
  rw [QuotGrp.pre, qg_K, bot_sup_eq, QuotGrp.evalS, matGroup_ev h, MonoidHom.map_closure]
  show Subgroup.closure {g | g ∈ P.eval ((toP (p, d, b) gs).map (decPerm _))} = _
  rw [toP_dec hb h, SLP.eval_map]
  congr 1
  ext σ
  simp only [List.mem_map, Set.mem_image, Set.mem_ofPred_eq]

theorem qg_preL {gs ys : List FMat} {fs : List (GLin (ZMod p) (Vec p d))}
    (hy : List.Forall₂ (IsLift p d) ys fs) :
    (qg (p, d, b) gs).preL (toP (p, d, b) ys) = (matGroup p d ys).map (vecHom hb) := by
  rw [QuotGrp.preL, QuotGrp.pre, qg_K, bot_sup_eq]
  show Subgroup.closure {g | g ∈ (toP (p, d, b) ys).map (decPerm (deg (p, d, b)))} = _
  rw [toP_dec hb hy, matGroup_eq_closure hy, MonoidHom.map_closure]
  congr 1
  ext σ
  simp only [List.mem_map, Set.mem_image, Set.mem_ofPred_eq]

/-- **The composition series.** -/
theorem serM_spec {cs : QuotGrp → List ElemsOut} (hcs : CompSpecA cs)
    {H : Subgroup (GLin (ZMod p) (Vec p d))} {gs : List FMat} (h : LiftsOK p d H gs) :
    (∀ X ∈ serM cs (p, d, b) gs, LiftsOK p d H X) ∧
      IsCompSeries (matGroup p d gs)
        (fun i => matGroup p d ((serM cs (p, d, b) gs).getD i []))
        (serM cs (p, d, b) gs).length := by
  obtain ⟨es, hes, hesH⟩ := exists_forall₂_lifts h
  set I := qg (p, d, b) gs with hI
  obtain ⟨-, hne, h0, hlast, hstep⟩ := hcs I (qg_valid hb hes)
  set out := cs I with hout
  beta_reduce at h0 hlast hstep
  have hP : ∀ i, i < out.length →
      (matGroup p d ((serM cs (p, d, b) gs).getD i [])).map (vecHom hb) =
        I.pre (I.evalS (out.getD i ([], ⟨[], []⟩)).2) := by
    intro i hi
    rw [qg_pre_evalS hb hes, serM, ← hout, List.getD_eq_getElem _ _ (by simpa using hi),
      List.getElem_map, List.getD_eq_getElem _ _ hi]
  have hlen : (serM cs (p, d, b) gs).length = out.length := by rw [serM, List.length_map]
  have hpos : 0 < out.length := List.length_pos_iff.2 hne
  refine ⟨fun X hX => ?_, ⟨by omega, ?_, ?_, fun i hi => ?_⟩⟩
  · rw [serM, List.mem_map] at hX
    obtain ⟨o, -, rfl⟩ := hX
    exact ev_liftsOK h o.2
  · apply Subgroup.map_injective (vecHom_injective hb)
    rw [hP 0 hpos, h0, qg_G hb hes]
  · apply Subgroup.map_injective (vecHom_injective hb)
    rw [hlen, hP _ (by omega), hlast, qg_K, Subgroup.map_bot]
  · rw [hlen] at hi
    obtain ⟨-, hle, hne', hn, hmax⟩ := hstep i hi
    refine maxNormal_of_map (vecHom_injective hb) ?_ ?_ ?_ ?_ <;>
      simp only [hP i (by omega), hP (i + 1) hi]
    · exact hle
    · exact hne'
    · exact hn
    · exact hmax

/-- **The centraliser of a normal subgroup.** -/
theorem cenM_spec {cen : QuotGrp × List (List ℕ) → ElemsOut} (hcen : CenSpecA cen)
    {H : Subgroup (GLin (ZMod p) (Vec p d))} {xs ys : List FMat} (hx : LiftsOK p d H xs)
    (hy : LiftsOK p d H ys) (hle : matGroup p d ys ≤ matGroup p d xs)
    (hn : NormalIn (matGroup p d xs) (matGroup p d ys)) :
    LiftsOK p d H (cenM cen (p, d, b) (xs, ys)) ∧
      matGroup p d (cenM cen (p, d, b) (xs, ys)) = cent (matGroup p d xs) (matGroup p d ys) := by
  obtain ⟨es, hes, -⟩ := exists_forall₂_lifts hx
  obtain ⟨fs, hfs, -⟩ := exists_forall₂_lifts hy
  set I := qg (p, d, b) xs with hI
  have hRepsOK : I.RepsOK (toP (p, d, b) ys) := by
    refine ⟨toP_permsOK hb hfs, fun l hl => ?_⟩
    obtain ⟨σ, hσ, hlσ⟩ := forall₂_mem_left (toP_rep hb hfs) hl
    obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hσ
    rw [decPerm_eq hlσ, qg_G hb hes]
    refine ⟨y, hle ?_, rfl⟩
    rw [matGroup_eq_closure hfs]
    exact Subgroup.subset_closure hy'
  have hNorm : NormalIn I.G (I.preL (toP (p, d, b) ys)) := by
    rw [qg_G hb hes, qg_preL hb hfs]
    exact (normalIn_map_iff (vecHom_injective hb)).2 hn
  obtain ⟨-, hset⟩ := hcen I _ (qg_valid hb hes) hRepsOK hNorm
  refine ⟨ev_liftsOK hx _, ?_⟩
  have hset' : ((matGroup p d (cenM cen (p, d, b) (xs, ys))).map (vecHom hb) : Set _) =
      {g | g ∈ (matGroup p d xs).map (vecHom hb) ∧
        ∀ n ∈ (matGroup p d ys).map (vecHom hb), g * n * g⁻¹ * n⁻¹ ∈ (⊥ : Subgroup _)} := by
    rw [← qg_K (p, d, b) xs, ← qg_preL hb hfs (gs := xs), ← qg_G hb hes]
    rw [cenM, ← qg_pre_evalS hb hes]
    exact hset
  ext x
  have hx' := congrArg (fun S : Set _ => vecHom hb x ∈ S) hset'
  simp only [Subgroup.coe_map, Set.mem_image, (vecHom_injective hb).eq_iff, exists_eq_right,
    SetLike.mem_coe, Set.mem_ofPred_eq, Subgroup.mem_map, Subgroup.mem_bot] at hx'
  rw [hx', mem_cent]
  constructor
  · rintro ⟨hxX, hc⟩
    refine ⟨hxX, fun n hn' => ?_⟩
    have := hc (vecHom hb n) ⟨n, hn', rfl⟩
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_one (vecHom hb)] at this
    have e := vecHom_injective hb this
    calc n * x = (x * n * x⁻¹ * n⁻¹)⁻¹ * (x * n) := by group
      _ = x * n := by rw [e, inv_one, one_mul]
  · rintro ⟨hxX, hc⟩
    refine ⟨hxX, ?_⟩
    rintro _ ⟨n, hn', rfl⟩
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← hc n hn']
    simp

/-- **The derived subgroup.** -/
theorem derM_spec {nc : PermGrp × List (List ℕ) → ElemsOut} (hnc : NCSpecA nc)
    {H : Subgroup (GLin (ZMod p) (Vec p d))} {gs : List FMat} (h : LiftsOK p d H gs) :
    LiftsOK p d H (derM nc (p, d, b) gs) ∧
      matGroup p d (derM nc (p, d, b) gs) = ⁅matGroup p d gs, matGroup p d gs⁆ := by
  obtain ⟨es, hes, -⟩ := exists_forall₂_lifts h
  refine ⟨ev_liftsOK h _, ?_⟩
  set N := deg (p, d, b) with hN
  set φ := vecHom (p := p) (d := d) hb with hφ
  set perms := toP (p, d, b) gs with hperms_def
  have hperms : List.Forall₂ (PermRep N) perms (es.map φ) := toP_rep hb hes
  have hdec : perms.map (decPerm N) = es.map φ := toP_dec hb hes
  set K := Subgroup.closure {e | e ∈ es} with hK
  have hG : (pg (p, d, b) gs).G = K.map φ := by
    show genGroup N perms = _
    rw [genGroup_toP hb hes, matGroup_eq_closure hes]
  have hvalid : (pg (p, d, b) gs).Valid := toP_permsOK hb hes
  set C : Set (GLin (ZMod p) (Vec p d)) :=
    {x | ∃ a ∈ {e | e ∈ es}, ∃ b ∈ {e | e ∈ es}, a * b * (b * a)⁻¹ = x} with hC
  have hrels : ∀ t ∈ commRels (p, d, b) gs, ∃ c ∈ C, PermRep N t (φ c) := by
    intro t ht
    simp only [commRels, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨a, ha, b, hb', rfl⟩ := ht
    obtain ⟨σ, hσ, haσ⟩ := forall₂_mem_left hperms ha
    obtain ⟨τ, hτ, hbτ⟩ := forall₂_mem_left hperms hb'
    obtain ⟨ea, hea, rfl⟩ := List.mem_map.1 hσ
    obtain ⟨eb, heb, rfl⟩ := List.mem_map.1 hτ
    refine ⟨ea * eb * (eb * ea)⁻¹, ⟨ea, hea, eb, heb, rfl⟩, ?_⟩
    rw [map_mul, map_inv, map_mul, map_mul]
    exact permRep_commN haσ hbτ
  have hT : PermsOK N (commRels (p, d, b) gs) := fun t ht => by
    obtain ⟨c, -, hc⟩ := hrels t ht
    exact ⟨_, hc⟩
  have hCK : C ⊆ K := by
    rintro _ ⟨a, ha, b, hb', rfl⟩
    have ha' : a ∈ K := Subgroup.subset_closure ha
    have hb'' : b ∈ K := Subgroup.subset_closure hb'
    exact K.mul_mem (K.mul_mem ha' hb'') (K.inv_mem (K.mul_mem hb'' ha'))
  have hTmem : ∀ t ∈ commRels (p, d, b) gs, decPerm N t ∈ (pg (p, d, b) gs).G := by
    intro t ht
    obtain ⟨c, hc, hct⟩ := hrels t ht
    rw [decPerm_eq hct, hG]
    exact ⟨c, hCK hc, rfl⟩
  have hTset : {x | ∃ t ∈ commRels (p, d, b) gs, decPerm N t = x} = φ '' C := by
    ext σ
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨c, hc, hct⟩ := hrels t ht
      exact ⟨c, hc, (decPerm_eq hct).symm⟩
    · rintro ⟨_, ⟨ea, hea, eb, heb, rfl⟩, rfl⟩
      obtain ⟨a, ha, haσ⟩ := forall₂_mem_right hperms (List.mem_map_of_mem (f := φ) hea)
      obtain ⟨b, hb', hbτ⟩ := forall₂_mem_right hperms (List.mem_map_of_mem (f := φ) heb)
      refine ⟨commN N a b, ?_, ?_⟩
      · simp only [commRels, List.mem_flatMap, List.mem_map]
        exact ⟨a, ha, b, hb', rfl⟩
      · rw [decPerm_eq (permRep_commN haσ hbτ), map_mul, map_inv, map_mul, map_mul]
  obtain ⟨-, hcl⟩ := hnc _ _ hvalid hT hTmem
  set P := (nc (pg (p, d, b) gs, commRels (p, d, b) gs)).2 with hP
  set E := P.eval es with hE
  have hEφ : P.eval ((pg (p, d, b) gs).gens.map (decPerm N)) = E.map φ := by
    show P.eval (perms.map (decPerm N)) = _
    rw [hdec, SLP.eval_map]
  have hcl' : Subgroup.closure {h | h ∈ E.map φ} = conjClosureIn (K.map φ) (φ '' C) := by
    apply SetLike.ext'
    rw [← hG, ← hTset, ← hEφ]
    exact hcl
  have hclE : Subgroup.closure {e | e ∈ E} = ⁅K, K⁆ := by
    apply Subgroup.map_injective (vecHom_injective hb)
    rw [MonoidHom.map_closure, ← conjClosureIn_comm_eq, map_conjClosureIn]
    rw [← hcl']
    congr 1
    ext σ
    simp [hφ]
  rw [derM, matGroup_ev hes, ← hP, ← hE, hclE, matGroup_eq_closure hes]

end Spec

end GroupIso.MatrixGroup.W3Layer
