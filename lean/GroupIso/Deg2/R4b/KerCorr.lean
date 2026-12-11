import GroupIso.Deg2.R4b.KerTrans

/-!
# Kernel corrections (Step L3, `transport:translation-kernel`)

`quadratic:completion` (Step L3 of `quadratic:completion`: "Lift the witness and every stabilizer
generator to `H` and correct their translations using `K`, as in
`transport:translation-kernel`. Include generators of `ker(c|_K)`"), `transport:translation-kernel`
(`transport:translation-kernel`) and `struct:additive-kernel`.

Coordinates of `F_p^D / P` are given by a basis `u_1, …, u_t` of the vectors orthogonal to `P`
(`annP`): `Π(v) = (u_i ⬝ v)_i` has kernel exactly `P` (`mem_Psp_iff_piU`). On the kernel `K`,
`η = Π ∘ ĉ` is a homomorphism (`etaK`), given on the generators of `K` by the translations
`kerC`; `struct:additive-kernel` (`akInst`) gives a basis of `η(K)`, lifts and generators of
`ker η`. For a vector `v ∈ P + Δ`, `corrK` is an element `k ∈ K` with `ĉ_k ≡ v` modulo `P`
(`corrK_spec`).

The orthogonal complements (`annL`, `mem_spanVecs_iff_annL`) are a copy of the generic part of
`GroupIso/ThreeTensor/Alg2/Untwist.lean`, which cannot be imported here.
-/

namespace GroupIso.Deg2.R4b

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.Alg2.FpA GroupIso.Deg2.R4 Matrix
  Turing.MultiTapeTM
open GroupIso.GroupIsoSec (AddKerInst)
open GroupIso.GroupIsoSec.AddKer (wordN coefK permRep_wordN coefK_spec)

/-! ### Orthogonal complements -/

/-- A basis of the vectors of `F_p^c` orthogonal to all of `S`: the kernel of the matrix with
rows `S`. -/
def annL (p c : ℕ) (S : List FVec) : List FVec := FpLA.kernel p S.length c S

section Orth

variable {K : Type*} [Field K] {c : ℕ}

/-- **Double orthogonality.** A vector lies in a subspace of `K^c` iff it is orthogonal to every
vector orthogonal to the subspace. -/
theorem mem_iff_forall_orth (W : Submodule K (Fin c → K)) (w : Fin c → K) :
    w ∈ W ↔ ∀ z : Fin c → K, (∀ a ∈ W, a ⬝ᵥ z = 0) → w ⬝ᵥ z = 0 := by
  classical
  constructor
  · intro hw z hz; exact hz w hw
  · intro h
    by_contra hw
    obtain ⟨f, hfx, hfW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw inferInstance
    set z : Fin c → K := fun i => f (Pi.single i 1)
    have hf : ∀ v, f v = v ⬝ᵥ z := by
      intro v
      have hv : v = ∑ i, v i • (Pi.single i (1 : K) : Fin c → K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, dotProduct, z]
    apply hfx
    rw [hf]
    refine h z fun a ha => ?_
    rw [← hf]
    have : f a ∈ W.map f := Submodule.mem_map_of_mem ha
    rw [hfW] at this
    simpa using this

end Orth

section Decode2

variable {p : ℕ} [hp : Fact p.Prime]

/-- The rows of a listed matrix vanish on `y` iff `y` is in its kernel. -/
theorem mulVec_eq_zero_iff_rows (m : ℕ) (R : FMat) (y : Fin m → ZMod p) :
    decMat (decFp p) R.length m R *ᵥ y = 0 ↔ ∀ r ∈ R, decVec (decFp p) m r ⬝ᵥ y = 0 := by
  have hrow : ∀ i (hi : i < R.length),
      (decMat (decFp p) R.length m R *ᵥ y) ⟨i, hi⟩ = decVec (decFp p) m R[i] ⬝ᵥ y := by
    intro i hi
    show (fun j : Fin m => decFp p ((R.getD i []).getD j [])) ⬝ᵥ y = _
    rw [List.getD_eq_getElem _ _ hi]
    rfl
  constructor
  · intro h r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    rw [← hrow i hi, h]
    rfl
  · intro h
    funext i
    rw [show i = ⟨i, i.2⟩ from rfl, hrow i i.2, h _ (List.getElem_mem i.2), Pi.zero_apply]

/-- **Membership by orthogonality.** -/
theorem mem_spanVecs_iff_annL (c : ℕ) (S : List FVec) (w : Fin c → ZMod p) :
    w ∈ spanVecs (decFp p) c S ↔ ∀ z ∈ annL p c S, decVec (decFp p) c z ⬝ᵥ w = 0 := by
  have hker := FpLA.kernel_span (p := p) S.length c S
  have hrow : ∀ z : Fin c → ZMod p, decMat (decFp p) S.length c S *ᵥ z = 0 ↔
      ∀ a ∈ spanVecs (decFp p) c S, a ⬝ᵥ z = 0 := by
    intro z
    rw [mulVec_eq_zero_iff_rows]
    constructor
    · intro h a ha
      refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x y _ _ hx hy => ?_)
        (fun t x _ hx => ?_) ha
      · obtain ⟨r, hr, rfl⟩ := hx; exact h r hr
      · rw [add_dotProduct, hx, hy, add_zero]
      · rw [smul_dotProduct, hx, smul_zero]
    · intro h r hr
      exact h _ (Submodule.subset_span ⟨r, hr, rfl⟩)
  rw [mem_iff_forall_orth]
  constructor
  · intro h z hz
    rw [dotProduct_comm]
    refine h _ fun a ha => ?_
    have hz' : decVec (decFp p) c z ∈ spanVecs (decFp p) c (annL p c S) :=
      Submodule.subset_span ⟨z, hz, rfl⟩
    rw [annL, hker, LinearMap.mem_ker, mulVecLin_apply] at hz'
    exact (hrow _).1 hz' a ha
  · intro h z hz
    have hz' : z ∈ spanVecs (decFp p) c (annL p c S) := by
      rw [annL, hker, LinearMap.mem_ker, mulVecLin_apply]
      exact (hrow z).2 hz
    rw [dotProduct_comm]
    refine Submodule.span_induction (fun x hx => ?_) (by simp) (fun x y _ _ hx hy => ?_)
      (fun t x _ hx => ?_) hz'
    · obtain ⟨r, hr, rfl⟩ := hx; exact h r hr
    · rw [add_dotProduct, hx, hy, add_zero]
    · rw [smul_dotProduct, hx, smul_zero]

end Decode2

/-! ### Definitions -/

/-- The coordinates `(u ⬝ v)_{u ∈ U}` of `v ∈ F_p^D`. -/
def projP (p D : ℕ) (U : List FVec) (v : FVec) : FVec := U.map fun u => [md p (dotP p D u v)]

/-- The basis of the vectors orthogonal to `P`, in `F_p^D` with `D` read from `x`. -/
def annP (I : QTMTInst) : List FVec := annL I.field.p I.x.length I.P

/-- **The instance of `struct:additive-kernel`** for `η = Π ∘ ĉ` on the kernel `K`. -/
def akInst (memb : PermGrp × List ℕ → Option SLP) (pws : PermGrp × List ℕ → ElemsOut)
    (I : QTMTInst) : AddKerInst :=
  ⟨I.m, kerGens pws I, I.field.p, (annP I).length,
    (kerC memb pws I).map (projP I.field.p I.x.length (annP I))⟩

/-- **The correction** of `v ∈ P + Δ`: the word `Π_i h_i^{c_i}` in the lifts `h_i` of the basis
`b_i` of `η(K)`, with `Π(v) = Σ_i c_i b_i`. -/
def corrK (ao : AddKerInst.Out) (I : QTMTInst) (v : FVec) : List ℕ :=
  wordN I.m ao.2.1 (coefK I.field.p (annP I).length ao.1 (projP I.field.p I.x.length (annP I) v))

/-- The coordinates `Π(v) = (u_i ⬝ v)_i` modulo `P`. -/
noncomputable def piU (I : QTMTInst) (v : Fin I.D → ZMod I.field.p) :
    Fin (annP I).length → ZMod I.field.p :=
  fun i => decVec (decFp I.field.p) I.D ((annP I)[i]) ⬝ᵥ v

theorem piU_add (I : QTMTInst) (v v' : Fin I.D → ZMod I.field.p) :
    piU I (v + v') = piU I v + piU I v' := by
  funext i; simp [piU, dotProduct_add]

theorem piU_sub (I : QTMTInst) (v v' : Fin I.D → ZMod I.field.p) :
    piU I (v - v') = piU I v - piU I v' := by
  funext i; simp [piU, dotProduct_sub]

theorem piU_smul (I : QTMTInst) (a : ZMod I.field.p) (v : Fin I.D → ZMod I.field.p) :
    piU I (a • v) = a • piU I v := by
  funext i; simp [piU, dotProduct_smul]

theorem piU_zero (I : QTMTInst) : piU I 0 = 0 := by
  funext i; simp [piU]

/-! ### Quotient coordinates -/

section Coord

variable {I : QTMTInst} [Fact I.field.p.Prime] {k : ℕ} (hv : I.ValidOver (decFp I.field.p) k)
include hv

/-- **`Π` has kernel exactly `P`.** -/
theorem mem_Psp_iff_piU (v : Fin I.D → ZMod I.field.p) :
    v ∈ I.Psp (decFp I.field.p) ↔ piU I v = 0 := by
  have h := mem_spanVecs_iff_annL (p := I.field.p) I.D I.P v
  have hA : annP I = annL I.field.p I.D I.P := by rw [annP, xlen_eq' hv]
  show v ∈ spanVecs (decFp I.field.p) I.D I.P ↔ _
  rw [h, ← hA]
  constructor
  · intro hz
    funext i
    exact hz _ (List.getElem_mem i.2)
  · intro hz z hzm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hzm
    exact congrFun hz ⟨i, hi⟩

theorem decVec_projP (v : FVec) :
    decVec (decFp I.field.p) (annP I).length (projP I.field.p I.x.length (annP I) v) =
      piU I (decVec (decFp I.field.p) I.D v) := by
  funext i
  simp only [decVec, projP, piU]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, decFp_singleton, cast_md,
    xlen_eq' hv, cast_dotP]
  rfl

omit hv in
theorem wf_projP (v : FVec) :
    WellFormedVec I.field.p 1 (annP I).length (projP I.field.p I.x.length (annP I) v) := by
  refine ⟨by simp [projP], fun e he => ?_⟩
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun a ha => by rw [List.mem_singleton.1 ha]; exact md_lt _⟩

end Coord

/-! ### The homomorphism `η` on the kernel -/

section Eta

variable {I : QTMTInst} [Fact I.field.p.Prime] {k : ℕ}
  {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)}
  {ch : I.H → Fin I.D → ZMod I.field.p}
  {memb : PermGrp × List ℕ → Option SLP} {pws : PermGrp × List ℕ → ElemsOut}

open Classical in
/-- `ĉ` read on permutations (`0` outside `H`). -/
noncomputable def chK (ch : I.H → Fin I.D → ZMod I.field.p) (g : Equiv.Perm (Fin I.m)) :
    Fin I.D → ZMod I.field.p :=
  if h : g ∈ I.H then ch ⟨g, h⟩ else 0

theorem chK_eq (g : I.H) : chK ch g.1 = ch g := by
  simp [chK, g.2]

variable (hv : I.ValidOver (decFp I.field.p) k) (hdeg : I.field.deg = 1)
  (hρ : I.RepOK (decFp I.field.p) ρ) (hch : I.CocycleOK (decFp I.field.p) ρ ch)
  (hmemb : MembOK' memb) (hpws : PwsOK pws)

include hv hdeg hρ hpws in
theorem exists_ker_of_mem {g : Equiv.Perm (Fin I.m)} (hg : g ∈ genGroup I.m (kerGens pws I)) :
    ∃ h : I.H, h ∈ (bdHom ρ).ker ∧ h.1 = g :=
  (mem_genGroup_kerGens hv hdeg hρ hpws).1 hg

/-- **`η = Π ∘ ĉ` on the kernel** is a homomorphism to `(F_p^t, +)`. -/
noncomputable def etaK : genGroup I.m (kerGens pws I) →*
    Multiplicative (Fin (annP I).length → ZMod I.field.p) where
  toFun g := Multiplicative.ofAdd (piU I (chK ch g.1))
  map_one' := by
    rw [← ofAdd_zero]
    congr 1
    have h1 : chK ch (1 : Equiv.Perm (Fin I.m)) = ch 1 := chK_eq (ch := ch) (1 : I.H)
    show piU I (chK ch 1) = 0
    rw [h1]
    exact (mem_Psp_iff_piU hv _).1 (ch_one_mem rfl hch)
  map_mul' g h := by
    rw [← ofAdd_add, ← piU_add]
    congr 1
    obtain ⟨g', hg', hgg⟩ := exists_ker_of_mem hv hdeg hρ hpws g.2
    obtain ⟨h', -, hhh⟩ := exists_ker_of_mem hv hdeg hρ hpws h.2
    have e1 : chK ch (g * h).1 = ch (g' * h') := by
      rw [← chK_eq (ch := ch) (g' * h')]; congr 1; rw [Subgroup.coe_mul, Subgroup.coe_mul, hgg, hhh]
    have e2 : chK ch g.1 = ch g' := by rw [← chK_eq (ch := ch) g', hgg]
    have e3 : chK ch h.1 = ch h' := by rw [← chK_eq (ch := ch) h', hhh]
    rw [e1, e2, e3]
    have := (mem_Psp_iff_piU hv _).1 (ch_mul_ker hch hg' h')
    rw [piU_sub] at this
    rw [sub_eq_zero.1 this]

theorem etaK_apply (g : genGroup I.m (kerGens pws I)) :
    (etaK hv hdeg hρ hch hpws g).toAdd = piU I (chK ch g.1) := rfl

include hmemb in
/-- **The instance of `struct:additive-kernel` is valid**, with `η = Π ∘ ĉ`. -/
theorem akInst_valid :
    (akInst memb pws I).Valid ∧ (akInst memb pws I).EtaOK (etaK hv hdeg hρ hch hpws) := by
  have hperm := (kerGens_spec hpws hv hdeg hρ).1
  have hEta : (akInst memb pws I).EtaOK (etaK hv hdeg hρ hch hpws) := by
    intro j hj σ hσ
    replace hj : j < (kerGens pws I).length := hj
    show etaK hv hdeg hρ hch hpws ⟨σ, _⟩ = (((kerC memb pws I).map
        (projP I.field.p I.x.length (annP I))).map fun v =>
          Multiplicative.ofAdd (decVec (decFp I.field.p) (annP I).length v)).getD j 1
    have hjC : j < (kerC memb pws I).length := by simpa [kerC] using hj
    rw [List.getD_eq_getElem _ _ (by simpa using hjC), List.getElem_map, List.getElem_map,
      decVec_projP hv]
    apply Multiplicative.toAdd.injective
    rw [etaK_apply, toAdd_ofAdd]
    obtain ⟨h, -, hlh, hrel⟩ := kerC_rel hv hdeg hρ hch hmemb hpws
      (List.getElem_mem (l := kerGens pws I) hj)
    have hσh : σ = h.1 := (show PermRep I.m (kerGens pws I)[j] σ from hσ).unique hlh
    have e : (kerC memb pws I)[j] = (elemData memb I (kerGens pws I)[j]).2.2 := by
      simp [kerC]
    rw [e]
    have hc : chK ch σ = ch h := by rw [hσh, chK_eq]
    rw [hc]
    have := (mem_Psp_iff_piU hv _).1 hrel.2.2
    rw [piU_sub] at this
    exact (sub_eq_zero.1 this).symm
  refine ⟨⟨(Fact.out : I.field.p.Prime), hperm, by simp [akInst, kerC], fun v hv' => ?_, _, hEta⟩, hEta⟩
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hv'
  exact wf_projP u

include hmemb in
/-- **The correction** (`quadratic:completion`, `transport:translation-kernel`): if `Π(v)` lies in
`η(K)`, then `corrK` lists an element `k ∈ K` with `ĉ_k ≡ v` modulo `P`. -/
theorem corrK_spec {ak : AddKerInst → AddKerInst.Out}
    (hak : ∀ A : AddKerInst, A.Valid → A.Spec (ak A)) {v : FVec}
    (hvm : piU I (decVec (decFp I.field.p) I.D v) ∈ Submodule.span (ZMod I.field.p)
      (Set.range fun g => (etaK hv hdeg hρ hch hpws g).toAdd)) :
    ∃ g : I.H, g ∈ (bdHom ρ).ker ∧ PermRep I.m (corrK (ak (akInst memb pws I)) I v) g.1 ∧
      ch g - decVec (decFp I.field.p) I.D v ∈ I.Psp (decFp I.field.p) := by
  obtain ⟨hval, hEta⟩ := akInst_valid hv hdeg hρ hch hmemb hpws
  set η := etaK hv hdeg hρ hch hpws with hηdef
  obtain ⟨-, hspan, hlift, -⟩ := hak _ hval η hEta
  obtain ⟨hsH, hsrep, hsval⟩ : ∃ hs' : List (genGroup I.m (kerGens pws I)),
      List.Forall₂ (fun l (h : genGroup I.m (kerGens pws I)) => PermRep I.m l h.1)
        (ak (akInst memb pws I)).2.1 hs' ∧
      List.Forall₂ (fun w (h : genGroup I.m (kerGens pws I)) =>
        decVec (decFp I.field.p) (annP I).length w = (η h).toAdd) (ak (akInst memb pws I)).1 hs' :=
    hlift
  replace hspan : spanVecs (decFp I.field.p) (annP I).length (ak (akInst memb pws I)).1 =
      Submodule.span (ZMod I.field.p) (Set.range fun h => (η h).toAdd) := hspan
  set bs := (ak (akInst memb pws I)).1
  set hs := (ak (akInst memb pws I)).2.1
  set τ := decVec (decFp I.field.p) (annP I).length (projP I.field.p I.x.length (annP I) v)
    with hτ
  have hτ' : τ = piU I (decVec (decFp I.field.p) I.D v) := decVec_projP hv v
  have hmem : τ ∈ spanVecs (decFp I.field.p) (annP I).length bs := by
    rw [hspan, hτ']; exact hvm
  have hc := coefK_spec (annP I).length bs (projP I.field.p I.x.length (annP I) v) hmem
  set c := coefK I.field.p (annP I).length bs (projP I.field.p I.x.length (annP I) v)
  have hlen1 := hsrep.length_eq
  have hlen2 := hsval.length_eq
  let wH : genGroup I.m (kerGens pws I) :=
    ((List.range hs.length).map fun i => hsH.getD i 1 ^ c.getD i 0).prod
  have hrepi : ∀ i < hs.length, PermRep I.m (hs.getD i []) (hsH.getD i 1).1 := by
    intro i hi
    have := (List.forall₂_iff_get.1 hsrep).2 i hi (hlen1 ▸ hi)
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen1 ▸ hi)]
    exact this
  have hrepw : PermRep I.m (wordN I.m hs c) wH.1 := by
    have h := permRep_wordN (n := I.m) (hs := hs) (f := fun i => (hsH.getD i 1).1) hrepi c
    have e : wH.1 = ((List.range hs.length).map fun i => (hsH.getD i 1).1 ^ c.getD i 0).prod := by
      simp only [wH, Subgroup.val_list_prod, List.map_map, Function.comp_def,
        Subgroup.coe_pow]
    rw [e]
    exact h
  have hvali : ∀ i < bs.length, (η (hsH.getD i 1)).toAdd =
      decVec (decFp I.field.p) (annP I).length (bs.getD i []) := by
    intro i hi
    have := (List.forall₂_iff_get.1 hsval).2 i hi (hlen2 ▸ hi)
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (hlen2 ▸ hi)]
    exact this.symm
  have hηw : (η wH).toAdd = τ := by
    rw [hτ, ← hc]
    simp only [wH, map_list_prod, toAdd_list_sum, List.map_map]
    rw [GroupIso.GroupIsoSec.AddKer.sum_range_eq_sum_fin]
    simp only [Function.comp_def]
    rw [GroupIso.GroupIsoSec.AddKer.sum_fin_congr (hlen1.trans hlen2.symm)
      (fun i => (η (hsH.getD i 1 ^ c.getD i 0)).toAdd)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, toAdd_pow, ← Nat.cast_smul_eq_nsmul (ZMod I.field.p), hvali i i.2,
      List.getD_eq_getElem _ _ i.2]
    rfl
  obtain ⟨g, hg, hgw⟩ := exists_ker_of_mem hv hdeg hρ hpws wH.2
  refine ⟨g, hg, hgw ▸ hrepw, ?_⟩
  rw [mem_Psp_iff_piU hv, piU_sub, ← hτ', ← hηw, etaK_apply, ← hgw, chK_eq, sub_self]

end Eta

end GroupIso.Deg2.R4b
