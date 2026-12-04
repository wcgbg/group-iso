import GroupIso.ThreeTensor.TTI2.Deep.G1.ChildAct
import GroupIso.Deg2.Alg.Sem

/-!
# The layer comparisons of a split along an invariant subspace: validity and transporters

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`, `tensor:G1-proof`) and
`transport:fiber`. For a parent `J` in the form of `tensor:state`
(`ParOK`) and a basis `B` of `V_k` whose first `l` vectors span an invariant subspace:

* `child_top`: the comparison on the top layer (`V_k/L`) is valid, its `N` is the image of `N`
  under `Phi`, and its transporter is `{h ∈ H : Phi(α_h(x) - y) = 0}`; in particular it contains
  the transporter of `J`.
* `child_bot`: if `N` lies in the bottom layer (in the new coordinates), the comparison on the
  bottom layer (`L`) is valid, with the same transporter as `J`.
-/

namespace GroupIso.W4Deep

open Matrix GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.GroupIsoSec.ModAlg (matMulF idMatL velt)
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.Deg2.Alg (rep_unique trans_unique)

variable {p : ℕ}

/-- **A parent of layer comparisons**: a valid instance over `F_p` in the form of
`tensor:state` (`Z = V₁ ⊗ V₂ ⊗ V₃`, `P = 0`), with three or six listed modules. -/
structure ParOK (J : QTMTInst) (p : ℕ) : Prop where
  field : J.field = FieldPres.prime p
  valid : J.ValidOver (decFp p) 3
  shape : J.shape = rootShape
  P_nil : J.P = []
  mods : J.dims.length = 3 ∨ J.dims.length = 6

/-! ### Well-formedness -/

theorem foldl_mod_lt {α : Type*} (hp : 0 < p) (f : α → ℕ) :
    ∀ (l : List α) (init : ℕ), init < p → l.foldl (fun acc j => (acc + f j) % p) init < p
  | [], _, h => h
  | _ :: l, _, _ => foldl_mod_lt hp f l _ (Nat.mod_lt _ hp)

theorem wf_boxVec (hp : 0 < p) (n m o : ℕ × ℕ × ℕ) (E : FMat × FMat × FMat) (v : FVec) :
    WellFormedVec p 1 (m.1 * m.2.1 * m.2.2) (boxVec p n m o E v) := by
  refine ⟨by simp [boxVec], fun e he => ?_⟩
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton] at ha
  subst ha
  unfold GroupIso.GroupIsoSec.ModAlg.dotRow
  rw [show max p 1 = p from max_eq_left hp]
  exact foldl_mod_lt hp _ _ _ hp

theorem wf_selMatL (hp : 0 < p) (mk off : ℕ) (C : FMat) :
    WellFormedMat p 1 mk mk (selMatL p mk off C) := by
  refine ⟨by simp [selMatL], fun r hr => ?_⟩
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simp, fun e he => ?_⟩
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 he
  exact ⟨rfl, fun x hx => by
    rw [List.mem_singleton.1 hx]; exact Nat.mod_lt _ hp⟩

theorem spanVecs_nil' (n : ℕ) : spanVecs (decFp p) n ([] : List FVec) = ⊥ := by
  simp [spanVecs]

variable [Fact p.Prime]

local notation "Mt[" n "] " A => decMat (decFp p) n n A

theorem sum_dims3 {J : QTMTInst} (h : J.dims.length = 3) : J.dims.sum = J.d 0 + J.d 1 + J.d 2 := by
  obtain ⟨fl, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩ := J
  match dims, h with
  | [a, b, c], _ => simp [QTMTInst.d]; ring

theorem sum_dims6 {J : QTMTInst} (h : J.dims.length = 6) :
    J.dims.sum = J.d 0 + J.d 1 + J.d 2 + (J.d 3 + J.d 4 + J.d 5) := by
  obtain ⟨fl, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩ := J
  match dims, h with
  | [a, b, c, d, e, f], _ => simp [QTMTInst.d]; ring

theorem cdim_le (J : QTMTInst) {k mk : ℕ} (hk : mk ≤ J.d k) (i : ℕ) : cdim J k mk i ≤ J.d i := by
  unfold cdim; split_ifs with h
  · subst h; exact hk
  · exact le_rfl

theorem castL_injective {a b : ℕ} (h : a = b) : Function.Injective (castL (p := p) h) := by
  intro u v huv
  funext t
  have := congrFun huv (Fin.cast h t)
  simpa [castL, LinearMap.funLeft_apply] using this

/-! ### Validity -/

section Valid

variable {J : QTMTInst} {k off mk l : ℕ} {B Bi : FMat}

theorem decVec_c_getD (hp : J.field.p = p) (hs : J.shape = rootShape) (hk : k < 3)
    (hbox : mk + off ≤ J.d k) (j : ℕ) :
    decVec (decFp p) (childInst J k off mk B Bi).D ((childInst J k off mk B Bi).c.getD j []) =
      Phi B Bi hs hk hbox (decVec (decFp p) J.D (J.c.getD j [])) := by
  by_cases hj : j < J.c.length
  · show decVec (decFp p) _ ((J.c.map (cvec J k off mk Bi)).getD j []) = _
    rw [getD_map_lt _ _ hj _ [], decVec_cvec hp hs hk hbox]
  · show decVec (decFp p) _ ((J.c.map (cvec J k off mk Bi)).getD j []) = _
    rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega)]
    have h0 : decVec (decFp p) J.D ([] : FVec) = 0 := by funext t; simp [decVec, decFp]
    rw [h0, map_zero]
    funext t; simp [decVec, decFp]

theorem child_Nsp (hJ : ParOK J p) (hk : k < 3) (hbox : mk + off ≤ J.d k) :
    (childInst J k off mk B Bi).Nsp (decFp p) = (J.Nsp (decFp p)).map (Phi B Bi hJ.shape hk hbox) := by
  have hp : J.field.p = p := by rw [hJ.field]; rfl
  show spanVecs (decFp p) _ (FpLA.spanBasis J.field.p _ _) = _
  rw [show cdim J k mk 0 * cdim J k mk 1 * cdim J k mk 2 = (childInst J k off mk B Bi).D from
    (childInst_D _ _ _ _ _ _).symm, hp, FpLA.spanBasis_span]
  exact spanVecs_map_lin _ _ (fun v => decVec_cvec hp hJ.shape hk hbox v) _

/-- **The layer comparison is valid**, with `N` the image under `Phi`, and transporter
`{h ∈ H : Phi(α_h(x) - y) = 0}`, when `Phi` intertwines the actions on `N`. -/
theorem child_valid (hJ : ParOK J p) (hk : k < 3) (hbox : mk + off ≤ J.d k)
    (hmode : Mode J k off mk l) (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (htri : ∀ ρ, J.RepOK (decFp p) ρ → TriK J k B Bi hinv ρ l)
    (hI : ∀ ρ (hρ : J.RepOK (decFp p) ρ) g, ∀ u ∈ J.Nsp (decFp p),
      Phi B Bi hJ.shape hk hbox (J.L ρ g *ᵥ u) =
        (childInst J k off mk B Bi).L (rhoC hk hbox hmode hinv ρ (htri ρ hρ)) g *ᵥ
          Phi B Bi hJ.shape hk hbox u) :
    (childInst J k off mk B Bi).ValidOver (decFp p) 3 ∧
    ∀ ρ ch, J.RepOK (decFp p) ρ → J.CocycleOK (decFp p) ρ ch →
      ∀ ρ' ch', (childInst J k off mk B Bi).RepOK (decFp p) ρ' →
        (childInst J k off mk B Bi).CocycleOK (decFp p) ρ' ch' →
        ∀ σ, σ ∈ (childInst J k off mk B Bi).Trans (decFp p) ρ' ch' ↔
          ∃ h : J.H, h.1 = σ ∧ Phi B Bi hJ.shape hk hbox
            (J.L ρ h *ᵥ decVec (decFp p) J.D J.x + ch h - decVec (decFp p) J.D J.y) = 0 := by
  have hp : J.field.p = p := by rw [hJ.field]; rfl
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hdeg : J.field.deg = 1 := by rw [hJ.field]; rfl
  have hv := hJ.valid
  set C := childInst J k off mk B Bi with hC
  set Φ := Phi (p := p) B Bi hJ.shape hk hbox with hΦ
  have hN := child_Nsp (B := B) (Bi := Bi) hJ hk hbox
  have hPC : C.Psp (decFp p) = ⊥ := spanVecs_nil' (p := p) _
  have hPJ : J.Psp (decFp p) = ⊥ := by
    show spanVecs _ _ J.P = ⊥; rw [hJ.P_nil]; exact spanVecs_nil' (p := p) _
  have hlen : J.reps.length = J.gens.length := hv.reps_len
  -- the representation and cocycle of the child built from a pair of `J`
  have pairC : ∀ ρ (hρ : J.RepOK (decFp p) ρ) ch, J.CocycleOK (decFp p) ρ ch →
      C.RepOK (decFp p) (rhoC hk hbox hmode hinv ρ (htri ρ hρ)) ∧
      C.CocycleOK (decFp p) (rhoC hk hbox hmode hinv ρ (htri ρ hρ)) (fun h => Φ (ch h)) := by
    intro ρ hρ ch hch
    have key1 : ∀ g h : J.H, Φ (ch (g * h)) - (Φ (ch g) +
        C.L (rhoC hk hbox hmode hinv ρ (htri ρ hρ)) g *ᵥ Φ (ch h)) = 0 := by
      intro g h
      have e := hch.2.1 g h
      rw [hPJ, Submodule.mem_bot] at e
      have e' : ch (g * h) = ch g + (J.L ρ g) *ᵥ ch h := sub_eq_zero.1 e
      rw [e', map_add, hI ρ hρ g _ (hch.1 h)]
      exact sub_self _
    have key2 : ∀ (j : ℕ) (hj : j < J.gens.length) (σ : Equiv.Perm (Fin J.m))
        (hσ : PermRep J.m J.gens[j] σ),
        Φ (ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩) -
          decVec (decFp p) C.D (C.c.getD j []) = 0 := by
      intro j hj σ hσ
      have e := hch.2.2 j hj σ hσ
      rw [hPJ, Submodule.mem_bot] at e
      rw [decVec_c_getD hp hJ.shape hk hbox, ← sub_eq_zero.1 e]
      exact sub_self _
    refine ⟨repOK_rhoC hp hlen hJ.mods hk hbox hmode hinv (htri ρ hρ) hρ, ?_, ?_, ?_⟩
    · intro h
      rw [hN]
      exact Submodule.mem_map_of_mem (hch.1 h)
    · intro g h
      rw [hPC, Submodule.mem_bot]
      exact key1 g h
    · intro j hj σ hσ
      rw [hPC, Submodule.mem_bot]
      exact key2 j hj σ hσ
  obtain ⟨ρ0, hρ0⟩ := hv.rep
  obtain ⟨ch0, hch0⟩ := hv.cocycle ρ0 hρ0
  have hvalid : C.ValidOver (decFp p) 3 := by
    refine ⟨hv.perms, by simp [C, childInst, hlen], ?_, ⟨_, (pairC ρ0 hρ0 ch0 hch0).1⟩, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hl0, hwf0⟩ := hv.reps_wf r0 hr0
      refine ⟨by simp only [crep, List.length_map, List.length_range]; exact (childInst_dims_length J k off mk B Bi).symm, fun i hi => ?_⟩
      rw [childInst_dims_length] at hi
      rw [show (crep J k off mk B Bi r0).getD i [] = cmat J k off mk B Bi r0 i from
        GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ hi]
      show WellFormedMat J.field.p J.field.deg _ _ _
      rw [hdeg, childInst_d_eq, ite_eq_left hi]
      unfold cmat
      by_cases hi3 : i < 3
      · simp only [hi3, ↓reduceIte]
        unfold cdim
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte]
          rw [hp]; exact wf_selMatL hp0 _ _ _
        · simp only [hik, ↓reduceIte]
          have := hwf0 i (by rcases hJ.mods with h | h <;> omega)
          rwa [hdeg] at this
      · simp only [hi3, ↓reduceIte]
        have := hwf0 (oi J (i - 3)) (by unfold oi; split_ifs <;> rcases hJ.mods with h | h <;> omega)
        rwa [hdeg] at this
    · intro c hc f hf
      simp [C, childInst, rootShape] at hc
      subst hc
      simp at hf
      rcases hf with rfl | rfl | rfl <;>
        (show _ < (childInst J k off mk B Bi).dims.length; rw [childInst_dims_length]; norm_num)
    · show TensorShape.degree rootShape ≤ 3
      decide
    · intro v hv'
      simp only [C, childInst, List.nil_append, List.mem_append, List.mem_cons, List.mem_nil_iff,
        or_false] at hv'
      have hD := childInst_D J k off mk B Bi
      show WellFormedVec J.field.p J.field.deg C.D v
      rw [hdeg, hD, hp]
      rcases hv' with (hv' | hv') | rfl | rfl
      · rw [hp] at hv'; exact FpLA.spanBasis_wellFormed _ _ v hv'
      · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hv'
        unfold cvec; rw [hp]; exact wf_boxVec hp0 _ _ _ _ _
      · unfold cvec; rw [hp]; exact wf_boxVec hp0 _ _ _ _ _
      · unfold cvec; rw [hp]; exact wf_boxVec hp0 _ _ _ _ _
    · rw [hPC]; exact bot_le
    · intro ρ hρ h
      obtain rfl := rep_unique hρ (pairC ρ0 hρ0 ch0 hch0).1
      refine ⟨?_, by rw [hPC, Submodule.map_bot]⟩
      rw [hN]
      rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [Matrix.toLin'_apply, ← hI ρ0 hρ0 h u hu]
      exact Submodule.mem_map_of_mem ((hv.invariant ρ0 hρ0 h).1 ⟨u, hu, rfl⟩)
    · intro ρ hρ
      obtain rfl := rep_unique hρ (pairC ρ0 hρ0 ch0 hch0).1
      exact ⟨_, (pairC ρ0 hρ0 ch0 hch0).2⟩
    · show decVec (decFp p) C.D (cvec J k off mk Bi J.x) ∈ _
      rw [decVec_cvec hp hJ.shape hk hbox, hN]
      exact Submodule.mem_map_of_mem hv.x_mem
    · show decVec (decFp p) C.D (cvec J k off mk Bi J.y) ∈ _
      rw [decVec_cvec hp hJ.shape hk hbox, hN]
      exact Submodule.mem_map_of_mem hv.y_mem
    · show C.field.p ^ (C.field.deg * C.dims.sum) ≤ C.budget
      have hb := hv.budget
      rw [hdeg, one_mul, hp] at hb
      show J.field.p ^ (J.field.deg * C.dims.sum) ≤ C.budget
      rw [hdeg, one_mul, hp, childInst_dims_sum]
      have h0 := cdim_le J (le_trans (Nat.le_add_right _ _) hbox) 0
      have h1 := cdim_le J (le_trans (Nat.le_add_right _ _) hbox) 1
      have h2 := cdim_le J (le_trans (Nat.le_add_right _ _) hbox) 2
      rcases hJ.mods with h3 | h6
      · rw [sum_dims3 h3] at hb
        simp only [C, childInst, oi, h3, show (3 : ℕ) ≠ 6 by norm_num, ↓reduceIte]
        calc p ^ _ ≤ p ^ ((J.d 0 + J.d 1 + J.d 2) + (J.d 0 + J.d 1 + J.d 2)) :=
              Nat.pow_le_pow_right hp0 (by omega)
          _ = p ^ (J.d 0 + J.d 1 + J.d 2) * p ^ (J.d 0 + J.d 1 + J.d 2) := pow_add _ _ _
          _ ≤ J.budget * J.budget := Nat.mul_le_mul hb hb
      · rw [sum_dims6 h6] at hb
        simp only [C, childInst, oi, h6, ↓reduceIte, Nat.add_zero, Nat.reduceAdd]
        exact le_trans (Nat.pow_le_pow_right hp0 (by omega)) hb
  refine ⟨hvalid, fun ρ ch hρ hch ρ' ch' hρ' hch' σ => ?_⟩
  have hCp : C.field.p = p := hp
  obtain ⟨hρC, hchC⟩ := pairC ρ hρ ch hch
  rw [trans_unique hvalid hCp hρ' hρC hch' hchC]
  simp only [QTMTInst.Trans, hPC, Submodule.mem_bot]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  have ex : decVec (decFp p) C.D C.x = Φ (decVec (decFp p) J.D J.x) := decVec_cvec hp hJ.shape hk hbox _
  have ey : decVec (decFp p) C.D C.y = Φ (decVec (decFp p) J.D J.y) := decVec_cvec hp hJ.shape hk hbox _
  rw [ex, ey, ← hI ρ hρ h _ hv.x_mem, map_sub, map_add]

/-- **The comparison on the top layer** `V_k/L` (`tensor:G1`, `transport:fiber` at
`transport:fiber`): valid, with transporter `{h ∈ H : Phi(α_h(x) - y) = 0}`. -/
theorem child_top (hJ : ParOK J p) (hk : k < 3) (hl : l ≤ J.d k)
    (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (htri : ∀ ρ, J.RepOK (decFp p) ρ → TriK J k B Bi hinv ρ l) :
    (childInst J k l (J.d k - l) B Bi).ValidOver (decFp p) 3 ∧
    ∀ ρ ch, J.RepOK (decFp p) ρ → J.CocycleOK (decFp p) ρ ch →
      ∀ ρ' ch', (childInst J k l (J.d k - l) B Bi).RepOK (decFp p) ρ' →
        (childInst J k l (J.d k - l) B Bi).CocycleOK (decFp p) ρ' ch' →
        ∀ σ, σ ∈ (childInst J k l (J.d k - l) B Bi).Trans (decFp p) ρ' ch' ↔
          ∃ h : J.H, h.1 = σ ∧ Phi (off := l) (mk := J.d k - l) B Bi hJ.shape hk (by omega)
            (J.L ρ h *ᵥ decVec (decFp p) J.D J.x + ch h - decVec (decFp p) J.D J.y) = 0 := by
  have hp : J.field.p = p := by rw [hJ.field]; rfl
  exact child_valid (off := l) (mk := J.d k - l) hJ hk (by omega) (mode_top (by omega)) hinv htri
    fun ρ hρ g u _ => Phi_L_top hp hJ.shape hk (by omega) (by omega) hinv (htri ρ hρ) g u

/-- **The comparison on the bottom layer** `L` (`tensor:G1`): when `N` lies in the bottom
layer in the new coordinates, it is valid and has the transporter of `J`. -/
theorem child_bot (hJ : ParOK J p) (hk : k < 3) (hl : l + 0 ≤ J.d k)
    (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (htri : ∀ ρ, J.RepOK (decFp p) ρ → TriK J k B Bi hinv ρ l)
    (hN : ∀ u ∈ J.Nsp (decFp p),
      Supp (childBox (B := B) (Bi := Bi) hk hl) (Tm J k Bi *ᵥ castL (D_root hJ.shape) u)) :
    (childInst J k 0 l B Bi).ValidOver (decFp p) 3 ∧
    ∀ ρ ch, J.RepOK (decFp p) ρ → J.CocycleOK (decFp p) ρ ch →
      ∀ ρ' ch', (childInst J k 0 l B Bi).RepOK (decFp p) ρ' →
        (childInst J k 0 l B Bi).CocycleOK (decFp p) ρ' ch' →
        (childInst J k 0 l B Bi).Trans (decFp p) ρ' ch' = J.Trans (decFp p) ρ ch := by
  have hp : J.field.p = p := by rw [hJ.field]; rfl
  have hv := hJ.valid
  obtain ⟨hval, htr⟩ := child_valid hJ hk hl mode_bot hinv htri
    fun ρ hρ g u hu => Phi_L_bot hp hJ.shape hk hl hinv (htri ρ hρ) g u (hN u hu)
  refine ⟨hval, fun ρ ch hρ hch ρ' ch' hρ' hch' => ?_⟩
  have hPJ : J.Psp (decFp p) = ⊥ := by
    show spanVecs _ _ J.P = ⊥; rw [hJ.P_nil]; exact spanVecs_nil' (p := p) _
  ext σ
  rw [htr ρ ch hρ hch ρ' ch' hρ' hch' σ]
  simp only [QTMTInst.Trans, hPJ, Submodule.mem_bot]
  refine exists_congr fun h => and_congr_right fun _ => ?_
  have hw : J.L ρ h *ᵥ decVec (decFp p) J.D J.x + ch h - decVec (decFp p) J.D J.y ∈
      J.Nsp (decFp p) :=
    (J.Nsp (decFp p)).sub_mem ((J.Nsp (decFp p)).add_mem
      ((hv.invariant ρ hρ h).1 ⟨_, hv.x_mem, rfl⟩) (hch.1 h)) hv.y_mem
  set w := J.L ρ h *ᵥ decVec (decFp p) J.D J.x + ch h - decVec (decFp p) J.D J.y
  constructor
  · intro h0
    rw [Phi_apply] at h0
    exact castL_injective (D_root hJ.shape) (by
      rw [map_zero]
      exact Tm_injective hinv (by
        rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_zero]
        exact selL_inj _ (hN w hw) h0))
  · intro h0; rw [h0, map_zero]

end Valid

end GroupIso.W4Deep
