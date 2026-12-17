import GroupIso.Deg2.R4b.KerGens
import GroupIso.Deg2.R4.Core
import GroupIso.GroupIsoSec.AddKer.Spec
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Removing the translations of the kernel (Step L1)

`quadratic:step-kernel` (Step L1 of `quadratic:completion`: "Compute `Δ = c(K) ≤ Q` and set
`Q_tr = Q/Δ`, using `transport:translation-kernel`"), `rewrite:step-local` (R4(b)), `transport:translation-kernel`
(`transport:translation-kernel`). For the kernel `K` of the action of `H` on the factor modules
(`kerGens`), every `k ∈ K` acts trivially on `Z` (`L_ker`), so `c|_K` is a homomorphism modulo
`P`, and its image `Δ` is `H`-invariant (`L_g c_k ≡ c_{g k g⁻¹}`). The new call replaces `P` by a
basis of `P + Δ`, spanned by `P` and the translations of the generators of `K` (`newP`).

* `kerC`, `newP`, `tkOf`: the translations of the kernel generators, the basis of `P + Δ`, and
  the new call (`quotCall`).
* `span_newP`, `ch_mem_newP`, `subOK_newP`: `⟨newP⟩ = P + Δ` contains `ĉ(K)` and is an invariant
  intermediate subspace.
* `pre_tkOf`, `coreGrp_tkOf`, `kerFree_tkOf`: the new call satisfies the invariants, is a
  classical core call when the old one is, and its kernel fixes `Q`.
-/

namespace GroupIso.Deg2.R4b

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.R4 Matrix
  Turing.MultiTapeTM

/-! ### Definitions -/

/-- The translations of the kernel generators, by their membership programs. -/
def kerC (memb : PermGrp × List ℕ → Option SLP) (pws : PermGrp × List ℕ → ElemsOut)
    (I : QTMTInst) : List FVec :=
  (kerGens pws I).map fun l => (elemData memb I l).2.2

/-- **A basis of `P + Δ`**, `Δ = c(K)`: Gaussian elimination on `P` and the translations of the
kernel generators. -/
def newP (memb : PermGrp × List ℕ → Option SLP) (pws : PermGrp × List ℕ → ElemsOut)
    (I : QTMTInst) : List FVec :=
  FpLA.spanBasis I.field.p I.x.length (I.P ++ kerC memb pws I)

/-- **The call with the translations of the kernel removed** (Step L1): `P` replaced by a basis
of `P + Δ`; the group, factors, translations and points are unchanged. -/
def tkOf (memb : PermGrp × List ℕ → Option SLP) (pws : PermGrp × List ℕ → ElemsOut)
    (φ : CallSt) : CallSt :=
  quotCall φ (newP memb pws φ.1)

theorem spanVecs_append {K : Type*} [Semiring K] (dec : FElt → K) (n : ℕ) (l₁ l₂ : List FVec) :
    spanVecs dec n (l₁ ++ l₂) = spanVecs dec n l₁ ⊔ spanVecs dec n l₂ := by
  rw [spanVecs, spanVecs, spanVecs, ← Submodule.span_union]
  congr 1
  ext w
  simp only [List.mem_append, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv | hv, rfl⟩
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨v, Or.inl hv, rfl⟩
    · exact ⟨v, Or.inr hv, rfl⟩

/-! ### The kernel acts trivially on `Z` -/

section Kernel

variable {I : QTMTInst} [Fact I.field.p.Prime]
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}

/-- An element acting trivially on every factor module acts trivially on `Z`. -/
theorem L_ker {h : I.H} (hh : h ∈ (bdHom ρ).ker) : I.L ρ h = 1 := by
  have e : (fun i => ρ i h) = fun i => (1 : Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)) :=
    funext ((bdHom_eq_one_iff ρ h).1 hh)
  show shapeMat I.field.p I.d (fun i => ρ i h) I.shape = 1
  rw [e]
  exact shapeMat_one _

/-- The kernel is normal in `H`. -/
theorem conj_mem_ker {g h : I.H} (hh : h ∈ (bdHom ρ).ker) : g * h * g⁻¹ ∈ (bdHom ρ).ker := by
  rw [MonoidHom.mem_ker] at hh ⊢
  rw [map_mul, map_mul, hh, mul_one, ← map_mul, mul_inv_cancel, map_one]

variable {ch : I.H → Fin I.D → ZMod I.field.p} (hch : I.CocycleOK (decFp I.field.p) ρ ch)
include hch

/-- On the kernel, `ĉ` is additive modulo `P`. -/
theorem ch_mul_ker {g : I.H} (hg : g ∈ (bdHom ρ).ker) (h : I.H) :
    ch (g * h) - (ch g + ch h) ∈ I.Psp (decFp I.field.p) := by
  have := hch.2.1 g h
  rwa [L_ker hg, one_mulVec] at this

theorem ch_inv_ker {g : I.H} (hg : g ∈ (bdHom ρ).ker) :
    ch g⁻¹ + ch g ∈ I.Psp (decFp I.field.p) := by
  have := ch_inv_mem' rfl hch g
  rwa [L_ker (inv_mem hg), one_mulVec] at this

/-- **Conjugation of a kernel translation** (`quadratic:step-kernel`): `L_g c_k ≡ c_{g k g⁻¹}`
modulo `P`, for `k` in the kernel. -/
theorem L_ch_ker {k : I.H} (hk : k ∈ (bdHom ρ).ker) (g : I.H) :
    (I.L ρ g).mulVec (ch k) - ch (g * k * g⁻¹) ∈ I.Psp (decFp I.field.p) := by
  -- `c_{g k} = c_g + L_g c_k = c_{g k g⁻¹} + L_{g k g⁻¹} c_g = c_{g k g⁻¹} + c_g`
  have h1 := hch.2.1 g k
  have h2 := hch.2.1 (g * k * g⁻¹) g
  rw [L_ker (conj_mem_ker hk), one_mulVec, show g * k * g⁻¹ * g = g * k by group] at h2
  have e : (I.L ρ g).mulVec (ch k) - ch (g * k * g⁻¹) =
      (ch (g * k) - (ch (g * k * g⁻¹) + ch g)) - (ch (g * k) - (ch g + (I.L ρ g).mulVec (ch k))) := by
    abel
  rw [e]
  exact Submodule.sub_mem _ h2 h1

end Kernel

/-! ### The subspace `P + Δ` -/

section NewP

variable {I : QTMTInst} [Fact I.field.p.Prime] {k : ℕ} (hv : I.ValidOver (decFp I.field.p) k)
  (hdeg : I.field.deg = 1)
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
  (hρ : I.RepOK (decFp I.field.p) ρ)
  {ch : I.H → Fin I.D → ZMod I.field.p} (hch : I.CocycleOK (decFp I.field.p) ρ ch)
  {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
  {pws : PermGrp × List ℕ → ElemsOut} (hpws : PwsOK pws)

local notation "P" => I.Psp (decFp I.field.p)
local notation "SV" => spanVecs (decFp I.field.p) I.D

include hpws hv hdeg hρ in
/-- The listed kernel generators are kernel elements. -/
theorem kerGens_mem {l : List ℕ} (hl : l ∈ kerGens pws I) :
    ∃ h : I.H, h ∈ (bdHom ρ).ker ∧ PermRep I.m l h.1 := by
  obtain ⟨hperm, hgen⟩ := kerGens_spec hpws hv hdeg hρ
  obtain ⟨σ, hσ⟩ := hperm l hl
  have hmem : σ ∈ genGroup I.m (kerGens pws I) := mem_genGroup_of_permRep hl hσ
  rw [hgen] at hmem
  obtain ⟨h, hh, rfl⟩ := hmem
  exact ⟨h, hh, hσ⟩

include hpws hv hdeg hρ in
/-- The group generated by the kernel generators is the kernel. -/
theorem mem_genGroup_kerGens {σ : Equiv.Perm (Fin I.m)} :
    σ ∈ genGroup I.m (kerGens pws I) ↔ ∃ h : I.H, h ∈ (bdHom ρ).ker ∧ h.1 = σ := by
  rw [(kerGens_spec hpws hv hdeg hρ).2]
  constructor
  · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh, rfl⟩

include hv hdeg hρ hch hmemb hpws in
/-- The listed translation of a kernel generator represents `ĉ` modulo `P`. -/
theorem kerC_rel {l : List ℕ} (hl : l ∈ kerGens pws I) :
    ∃ h : I.H, h ∈ (bdHom ρ).ker ∧ PermRep I.m l h.1 ∧
      QRel I I.field.p ρ ch (elemData memb I l) h := by
  obtain ⟨h, hh, hlh⟩ := kerGens_mem hv hdeg hρ hpws hl
  obtain ⟨g, hg, hrel⟩ := elemData_rel hv rfl hρ hch hmemb hlh h.2
  have : g = h := Subtype.ext hg
  subst this
  exact ⟨g, hh, hlh, hrel⟩

include hv in
theorem span_newP :
    SV (newP memb pws I) = P ⊔ SV (kerC memb pws I) := by
  rw [newP, xlen_eq' hv, FpLA.spanBasis_span, spanVecs_append]
  rfl

include hv hdeg hρ hch hmemb hpws in
/-- **`ĉ(K) ⊆ P + Δ`**: the translation of every kernel element lies in `⟨newP⟩`. -/
theorem ch_mem_newP {h : I.H} (hh : h ∈ (bdHom ρ).ker) : ch h ∈ SV (newP memb pws I) := by
  rw [span_newP hv]
  set T := P ⊔ SV (kerC memb pws I)
  have hPT : P ≤ T := le_sup_left
  -- the kernel is generated by the listed generators
  have hgen : h.1 ∈ genGroup I.m (kerGens pws I) :=
    (mem_genGroup_kerGens hv hdeg hρ hpws).2 ⟨h, hh, rfl⟩
  suffices key : ∀ σ ∈ genGroup I.m (kerGens pws I), ∀ g : I.H, g.1 = σ → ch g ∈ T from
    key _ hgen h rfl
  intro σ hσ
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    intro g hg
    obtain ⟨g', hg', hlg', hrel⟩ := kerC_rel hv hdeg hρ hch hmemb hpws hl
    have : g = g' := Subtype.ext (hg.trans (hxl.unique hlg'))
    subst this
    have hc : decVec (decFp I.field.p) I.D (elemData memb I l).2.2 ∈ T :=
      le_sup_right (a := P) (Submodule.subset_span ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, rfl⟩)
    have e : ch g = decVec (decFp I.field.p) I.D (elemData memb I l).2.2 -
        (decVec (decFp I.field.p) I.D (elemData memb I l).2.2 - ch g) := by abel
    rw [e]
    exact T.sub_mem hc (hPT hrel.2.2)
  | one =>
    intro g hg
    have : g = 1 := Subtype.ext hg
    subst this
    exact hPT (ch_one_mem rfl hch)
  | mul x y hx hy ihx ihy =>
    intro g hg
    have hxH : x ∈ I.H := by
      obtain ⟨g', -, rfl⟩ := (mem_genGroup_kerGens hv hdeg hρ hpws).1 hx; exact g'.2
    have hyH : y ∈ I.H := by
      obtain ⟨g', -, rfl⟩ := (mem_genGroup_kerGens hv hdeg hρ hpws).1 hy; exact g'.2
    have hxK : (⟨x, hxH⟩ : I.H) ∈ (bdHom ρ).ker := by
      obtain ⟨g', hg', hgx⟩ := (mem_genGroup_kerGens hv hdeg hρ hpws).1 hx
      have : g' = ⟨x, hxH⟩ := Subtype.ext hgx
      rwa [← this]
    have e : g = ⟨x, hxH⟩ * ⟨y, hyH⟩ := Subtype.ext hg
    subst e
    have h1 := ch_mul_ker hch hxK ⟨y, hyH⟩
    have e : ch (⟨x, hxH⟩ * ⟨y, hyH⟩) = (ch (⟨x, hxH⟩ * ⟨y, hyH⟩) - (ch ⟨x, hxH⟩ + ch ⟨y, hyH⟩)) +
        (ch ⟨x, hxH⟩ + ch ⟨y, hyH⟩) := by abel
    rw [e]
    exact T.add_mem (hPT h1) (T.add_mem (ihx _ rfl) (ihy _ rfl))
  | inv x hx ihx =>
    intro g hg
    have hxH : x ∈ I.H := by
      obtain ⟨g', -, rfl⟩ := (mem_genGroup_kerGens hv hdeg hρ hpws).1 hx; exact g'.2
    have hxK : (⟨x, hxH⟩ : I.H) ∈ (bdHom ρ).ker := by
      obtain ⟨g', hg', hgx⟩ := (mem_genGroup_kerGens hv hdeg hρ hpws).1 hx
      have : g' = ⟨x, hxH⟩ := Subtype.ext hgx
      rwa [← this]
    have e : g = (⟨x, hxH⟩ : I.H)⁻¹ := Subtype.ext hg
    subst e
    have h1 := ch_inv_ker hch hxK
    have e : ch (⟨x, hxH⟩ : I.H)⁻¹ = (ch (⟨x, hxH⟩ : I.H)⁻¹ + ch ⟨x, hxH⟩) - ch ⟨x, hxH⟩ := by
      abel
    rw [e]
    exact T.sub_mem (hPT h1) (ihx _ rfl)

include hv hdeg hρ hch hmemb hpws in
/-- `P ≤ P + Δ ≤ N`. -/
theorem newP_le_N : SV (newP memb pws I) ≤ I.Nsp (decFp I.field.p) := by
  rw [span_newP hv]
  refine sup_le hv.P_le_N ?_
  rw [spanVecs, Submodule.span_le]
  rintro _ ⟨v, hv', rfl⟩
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv'
  obtain ⟨g, -, -, hrel⟩ := kerC_rel hv hdeg hρ hch hmemb hpws hl
  have e : decVec (decFp I.field.p) I.D (elemData memb I l).2.2 =
      (decVec (decFp I.field.p) I.D (elemData memb I l).2.2 - ch g) + ch g := by abel
  rw [e]
  exact Submodule.add_mem _ (hv.P_le_N hrel.2.2) (hch.1 g)

include hv hdeg hρ hch hmemb hpws in
/-- **`P + Δ` is invariant** (`quadratic:step-kernel`). -/
theorem newP_inv (g : I.H) :
    (SV (newP memb pws I)).map (Matrix.toLin' (I.L ρ g)) ≤ SV (newP memb pws I) := by
  have hT := span_newP (memb := memb) (pws := pws) hv
  rw [Submodule.map_le_iff_le_comap, hT]
  refine sup_le ?_ ?_
  · intro v hvP
    rw [Submodule.mem_comap]
    exact le_sup_left (b := SV (kerC memb pws I)) ((hv.invariant ρ hρ g).2 ⟨v, hvP, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨v, hv', rfl⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hv'
    obtain ⟨k', hk', -, hrel⟩ := kerC_rel hv hdeg hρ hch hmemb hpws hl
    rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.toLin'_apply]
    have e : (I.L ρ g).mulVec (decVec (decFp I.field.p) I.D (elemData memb I l).2.2) =
        (I.L ρ g).mulVec (decVec (decFp I.field.p) I.D (elemData memb I l).2.2 - ch k') +
          ((I.L ρ g).mulVec (ch k') - ch (g * k' * g⁻¹)) + ch (g * k' * g⁻¹) := by
      rw [Matrix.mulVec_sub]; abel
    rw [e]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact le_sup_left (b := SV (kerC memb pws I)) ((hv.invariant ρ hρ g).2 ⟨_, hrel.2.2, rfl⟩)
    · exact le_sup_left (b := SV (kerC memb pws I)) (L_ch_ker hch hk' g)
    · exact hT ▸ ch_mem_newP hv hdeg hρ hch hmemb hpws (conj_mem_ker hk')

end NewP

/-! ### The new call -/

section Call

variable {R : RootPar} {f : CallSt} {memb : PermGrp × List ℕ → Option SLP}
  {pws : PermGrp × List ℕ → ElemsOut}

/-- **`P + Δ` is an invariant intermediate subspace** (`quadratic:step-kernel`). -/
theorem subOK_newP (hmemb : MembOK' memb) (hpws : PwsOK pws) (hf : Pre f R) :
    SubOK R f (newP memb pws f.1) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hv := hf.valid
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hdeg : (FieldPres.mk R.p [0, 1]).deg = 1 := rfl
  obtain ⟨ρ0, hρ0⟩ := hv.rep
  obtain ⟨ch0, hch0⟩ := hv.cocycle ρ0 hρ0
  have hx : x.length = QTMTInst.D ⟨⟨R.p, [0, 1]⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩ :=
    xlen_eq' hv
  have hnb : newP memb pws (⟨⟨R.p, [0, 1]⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk).1 =
      FpLA.spanBasis R.p (QTMTInst.D ⟨⟨R.p, [0, 1]⟩, m, gens, dims, reps, shape, P, N, c, x, y,
        bud⟩) (P ++ kerC memb pws ⟨⟨R.p, [0, 1]⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩) := by
    show FpLA.spanBasis R.p x.length _ = _
    rw [hx]
  refine ⟨?_, ?_, ?_, newP_le_N hv hdeg hρ0 hch0 hmemb hpws, fun ρ hρ h => ?_⟩
  · rw [hnb]
    exact FpLA.spanBasis_wellFormed (p := R.p) _ _
  · rw [hnb]
    have hli := FpLA.spanBasis_linearIndependent (p := R.p) (QTMTInst.D ⟨⟨R.p, [0, 1]⟩, m, gens,
      dims, reps, shape, P, N, c, x, y, bud⟩) (P ++ kerC memb pws ⟨⟨R.p, [0, 1]⟩, m, gens, dims,
        reps, shape, P, N, c, x, y, bud⟩)
    have := hli.fintype_card_le_finrank
    simpa using this
  · show _ ≤ spanVecs _ _ _
    rw [span_newP hv]
    exact le_sup_left
  · obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    exact newP_inv hv hdeg hρ hch hmemb hpws h

theorem pre_tkOf (hmemb : MembOK' memb) (hpws : PwsOK pws) (hf : Pre f R) :
    Pre (tkOf memb pws f) R :=
  pre_quotCall hf (subOK_newP hmemb hpws hf)

/-- The new call has the same group and factor actions, so it is a classical core call when
the old one is. -/
theorem coreGrp_tkOf (hcg : CoreGrp R f) : CoreGrp R (tkOf memb pws f) := hcg

/-- **The kernel fixes `Q` in the new call** (`quadratic:step-kernel`, after Step L1). -/
theorem kerFree_tkOf (hmemb : MembOK' memb) (hpws : PwsOK pws) (hf : Pre f R) :
    KerFree R (tkOf memb pws f) := by
  have hpre := pre_tkOf hmemb hpws hf
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hv := hf.valid
  have hv' := hpre.valid
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hdeg : (FieldPres.mk R.p [0, 1]).deg = 1 := rfl
  intro ρ ch hρ hch h hh
  have : Fact (tkOf memb pws (⟨⟨R.p, [0, 1]⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩,
    bk)).1.field.p.Prime := ⟨hf.prime⟩
  obtain ⟨ch0, hch0⟩ := hv.cocycle ρ hρ
  have hsub := subOK_newP hmemb hpws hf
  have hch0' : QTMTInst.CocycleOK (tkOf memb pws (⟨⟨R.p, [0, 1]⟩, m, gens, dims, reps, shape, P, N,
      c, x, y, bud⟩, bk)).1 (decFp R.p) ρ ch0 :=
    ⟨hch0.1, fun g h => hsub.P_le (hch0.2.1 g h), fun j hj σ hσ => hsub.P_le (hch0.2.2 j hj σ hσ)⟩
  have hd := cocycle_unique (p := R.p) hv' rfl hρ hch hch0' h
  have hk : h ∈ (bdHom ρ).ker := (bdHom_eq_one_iff ρ h).2 hh
  have h0 := ch_mem_newP hv hdeg hρ hch0 hmemb hpws hk
  have h1 := Submodule.add_mem _ hd h0
  exact (sub_add_cancel (G := Fin (tkOf memb pws (⟨⟨R.p, [0, 1]⟩, m, gens, dims, reps, shape, P,
    N, c, x, y, bud⟩, bk)).1.D → ZMod R.p) (ch h) (ch0 h)) ▸ h1

end Call

end GroupIso.Deg2.R4b
