import GroupIso.GroupIsoSec.CohomTransport.Restrict.Cochain
import GroupIso.GroupIsoSec.Cohomology

/-!
# The fixed-point filtration of the coefficients, at the cochain level

`group:reduction-to-trivial-coefficients` ("Reduction to trivial coefficients", in the proof of `group:h1-transport` and
`group:h2-transport`). For an instance of `group:cohomology-problem` whose table group `Q` is a
`p`-group, the coefficient module `B = N_B / P_B` is filtered by `B_0 = 0`,
`B_{i+1}/B_i = (B/B_i)^Q` (`fixed_filtration`). At the level of cochains:

* `NBi i`: the preimage of `B_i` in `N_B`, so `NBi 0 = P_B` and `NBi (i+1)` consists of the
  `v ∈ N_B` with `q v - v ∈ NBi i` for all `q ∈ Q`.
* `Zi i`: the cochains with values in `NBi i` that are cocycles modulo `P_B`, the cochain-level
  `H^j(Q, B_i)`.
* `Ui i = (N ∩ (Z_i + T)) + P`, with `T` the trivial cochains: the preimage of the term
  `W_i = ((N ∩ F_i) + P)/P` of the induced filtration of `W = N/P`, `F_i` the image of
  `H^j(Q, B_i)` (`group:reduction-to-trivial-coefficients`).
* `TransLevel i`: the transporter modulo `W_i`, `{g ∈ Γ : ψ_g(x) - y ∈ Ui i}`.

The results used by the top-down loop of `transport:successive`:

* `transLevel_zero`: `W_0 = 0`, so the transporter modulo `W_0` is `Trans_Γ(x, y)`;
* `transLevel_mono`: the levels are nested;
* `transLevel_top`: for a `p`-group, `B_{dim Z_B} = B`, so every element of `Γ` lies in the
  transporter modulo `W_{dim Z_B} = W`. Its input `NBsp_le_NBi_D` is the dimension count of
  `fixed_filtration`.
-/

namespace GroupIso.GroupIsoSec.CohomAlg2

open GroupIso.GroupIsoSec.CohomAlg GroupIso.CayleyTable Matrix

namespace Filt

variable (I : CohomTransInst) (hQ : IsGroupTable I.base.Q)
  (ρ : (k : ℕ) → (letI := hQ.group; TableGroup I.base.Q →*
    Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p)))

/-- The preimage `NBi i` in `N_B` of the term `B_i` of the fixed-point filtration of
`B = N_B / P_B`. -/
def NBi : ℕ → Submodule (ZMod I.base.p) I.Vec
  | 0 => I.PBsp
  | i + 1 =>
    { carrier := {v | v ∈ I.NBsp ∧ ∀ q, I.LQ hQ ρ q *ᵥ v - v ∈ NBi i}
      add_mem' := fun {v w} hv hw => ⟨add_mem hv.1 hw.1, fun q => by
        rw [Matrix.mulVec_add, add_sub_add_comm]; exact add_mem (hv.2 q) (hw.2 q)⟩
      zero_mem' := ⟨zero_mem _, fun q => by simp⟩
      smul_mem' := fun c v hv => ⟨Submodule.smul_mem _ c hv.1, fun q => by
        rw [Matrix.mulVec_smul, ← smul_sub]; exact Submodule.smul_mem _ c (hv.2 q)⟩ }

theorem delta_add (f f' : I.Cochain hQ) : I.δ hQ ρ (f + f') = I.δ hQ ρ f + I.δ hQ ρ f' := by
  let _ := hQ.group
  exact cobdry_add _ f f'

theorem delta_smul (c : ZMod I.base.p) (f : I.Cochain hQ) :
    I.δ hQ ρ (c • f) = c • I.δ hQ ρ f := by
  let _ := hQ.group
  funext q
  simp only [CohomTransInst.δ, cobdry, Pi.smul_apply, LinearMap.toAddMonoidHom_coe,
    Matrix.toLin'_apply, Matrix.mulVec_smul, smul_add, Finset.smul_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  · rw [smul_comm]

theorem delta_zero : I.δ hQ ρ (0 : I.Cochain hQ) = 0 := by
  let _ := hQ.group
  exact cobdry_zero _

/-- `Zi i`: the cochains with values in `NBi i` that are cocycles modulo `P_B`. -/
def Zi (i : ℕ) : Submodule (ZMod I.base.p) (I.Cochain hQ) where
  carrier := {f | (∀ q, f q ∈ NBi I hQ ρ i) ∧ ∀ q, I.δ hQ ρ f q ∈ I.PBsp}
  add_mem' := fun {f f'} hf hf' => ⟨fun q => add_mem (hf.1 q) (hf'.1 q), fun q => by
    rw [delta_add]; exact add_mem (hf.2 q) (hf'.2 q)⟩
  zero_mem' := ⟨fun q => zero_mem _, fun q => by rw [delta_zero]; exact zero_mem _⟩
  smul_mem' := fun c f hf => ⟨fun q => Submodule.smul_mem _ c (hf.1 q), fun q => by
    rw [delta_smul]; exact Submodule.smul_mem _ c (hf.2 q)⟩

/-- `Ui i = (N ∩ (Z_i + T)) + P`: the preimage of the term `W_i` of the induced filtration of
`W = N/P`. -/
def Ui (i : ℕ) : Submodule (ZMod I.base.p) (I.Cochain hQ) :=
  (I.Nsp hQ ρ ⊓ (Zi I hQ ρ i ⊔ I.Trivial hQ ρ)) ⊔ I.Psp hQ ρ

variable (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))
  (β : I.base.Γ →* TableAut hQ) (ch : I.base.Γ → I.Cochain hQ)

/-- The transporter modulo `W_i`: `{g ∈ Γ : ψ_g(x) - y ∈ Ui i}`. -/
def TransLevel (i : ℕ) : Set (Equiv.Perm (Fin I.base.m)) :=
  {σ | ∃ g : I.base.Γ, g.1 = σ ∧
    I.act hQ α β g (I.decCochain hQ I.x) + ch g - I.decCochain hQ I.y ∈ Ui I hQ ρ i}

variable {I hQ ρ α β ch}

theorem trivial_le_Psp : I.Trivial hQ ρ ≤ I.Psp hQ ρ := le_sup_right

theorem trivial_le_Nsp : I.Trivial hQ ρ ≤ I.Nsp hQ ρ := le_sup_right

theorem Zi_zero_le : Zi I hQ ρ 0 ≤ I.Trivial hQ ρ := fun _ hf =>
  Submodule.subset_span (Or.inr hf.1)

theorem Ui_zero : Ui I hQ ρ 0 = I.Psp hQ ρ := by
  refine le_antisymm (sup_le ?_ le_rfl) le_sup_right
  exact inf_le_right.trans ((sup_le Zi_zero_le le_rfl).trans trivial_le_Psp)

/-- `W_0 = 0`: the transporter modulo `W_0` is `Trans_Γ(x, y)`. -/
theorem transLevel_zero : TransLevel I hQ ρ α β ch 0 = I.Trans hQ ρ α β ch := by
  simp only [TransLevel, Ui_zero, CohomTransInst.Trans]

theorem NBi_mono (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (i : ℕ) :
    NBi I hQ ρ i ≤ NBi I hQ ρ (i + 1) := by
  induction i with
  | zero =>
    intro v hv
    refine ⟨hI.coeff.1 hv, fun q => sub_mem ?_ hv⟩
    have := ((hI.coeff.2 ρ α β hA).1 q).2 ⟨v, hv, rfl⟩
    rwa [Matrix.toLin'_apply] at this
  | succ i ih =>
    intro v hv
    exact ⟨hv.1, fun q => ih (hv.2 q)⟩

theorem Ui_mono (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (i : ℕ) :
    Ui I hQ ρ i ≤ Ui I hQ ρ (i + 1) := by
  refine sup_le_sup (inf_le_inf le_rfl (sup_le_sup ?_ le_rfl)) le_rfl
  exact fun f hf => ⟨fun q => NBi_mono hI hA i (hf.1 q), hf.2⟩

/-- The levels are nested. -/
theorem transLevel_mono (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (i : ℕ) :
    TransLevel I hQ ρ α β ch i ⊆ TransLevel I hQ ρ α β ch (i + 1) := by
  rintro σ ⟨g, rfl, hg⟩
  exact ⟨g, rfl, Ui_mono hI hA i hg⟩

theorem transLevel_mono' (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) {i k : ℕ} (hik : i ≤ k) :
    TransLevel I hQ ρ α β ch i ⊆ TransLevel I hQ ρ α β ch k := by
  induction hik with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (transLevel_mono hI hA _)

theorem NBi_le_NBsp (hI : I.Valid) (i : ℕ) : NBi I hQ ρ i ≤ I.NBsp := by
  cases i with
  | zero => exact hI.coeff.1
  | succ i => exact fun v hv => hv.1

theorem LQ_mul (hp : I.base.p.Prime) (q q' : TableGroup I.base.Q) :
    (letI := hQ.group; I.LQ hQ ρ (q * q')) = I.LQ hQ ρ q * I.LQ hQ ρ q' := by
  let _ := hQ.group
  have : Fact I.base.p.Prime := ⟨hp⟩
  show shapeMat I.base.p I.d (fun k => ρ k (q * q')) I.shape =
    shapeMat I.base.p I.d (fun k => ρ k q) I.shape * shapeMat I.base.p I.d (fun k => ρ k q') I.shape
  rw [← shapeMat_mul]
  congr 1
  funext k
  exact map_mul (ρ k) q q'

theorem LQ_one (hp : I.base.p.Prime) :
    (letI := hQ.group; I.LQ hQ ρ 1) = 1 := by
  let _ := hQ.group
  have : Fact I.base.p.Prime := ⟨hp⟩
  show shapeMat I.base.p I.d (fun k => ρ k 1) I.shape = 1
  rw [← shapeMat_one (p := I.base.p) (d := I.d) I.shape]
  congr 1
  funext k
  exact map_one (ρ k)

theorem LQ_NBsp (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (q : TableGroup I.base.Q) {v : I.Vec}
    (hv : v ∈ I.NBsp) : I.LQ hQ ρ q *ᵥ v ∈ I.NBsp := by
  have := ((hI.coeff.2 ρ α β hA).1 q).1 ⟨v, hv, rfl⟩
  rwa [Matrix.toLin'_apply] at this

theorem LQ_NBi (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (i : ℕ) (q : TableGroup I.base.Q)
    {v : I.Vec} (hv : v ∈ NBi I hQ ρ i) : I.LQ hQ ρ q *ᵥ v ∈ NBi I hQ ρ i := by
  let _ := hQ.group
  cases i with
  | zero =>
    have := ((hI.coeff.2 ρ α β hA).1 q).2 ⟨v, hv, rfl⟩
    rwa [Matrix.toLin'_apply] at this
  | succ i =>
    refine ⟨LQ_NBsp hI hA q hv.1, fun q' => ?_⟩
    have e : I.LQ hQ ρ q' *ᵥ (I.LQ hQ ρ q *ᵥ v) - I.LQ hQ ρ q *ᵥ v =
        (I.LQ hQ ρ (q' * q) *ᵥ v - v) - (I.LQ hQ ρ q *ᵥ v - v) := by
      rw [LQ_mul hI.base.prime, ← Matrix.mulVec_mulVec]; abel
    rw [e]
    exact sub_mem (hv.2 _) (hv.2 _)

variable (hQ ρ) in
/-- The representation of `Q` on `N_B`. -/
noncomputable def repN (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) :
    letI := hQ.group; Representation (ZMod I.base.p) (TableGroup I.base.Q) I.NBsp :=
  letI := hQ.group
  { toFun := fun q => (Matrix.toLin' (I.LQ hQ ρ q)).restrict fun v hv => by
      rw [Matrix.toLin'_apply]; exact LQ_NBsp hI hA q hv
    map_one' := by
      ext v
      simp [LinearMap.restrict_apply, LQ_one hI.base.prime]
    map_mul' := fun q q' => by
      ext v
      simp [LinearMap.restrict_apply, LQ_mul hI.base.prime, Matrix.mulVec_mulVec] }

theorem repN_apply (hI : I.Valid) (hA : I.ActionsOK hQ ρ α β) (q : TableGroup I.base.Q)
    (v : I.NBsp) : ((letI := hQ.group; repN hQ ρ hI hA q v) : I.Vec) = I.LQ hQ ρ q *ᵥ v := by
  rfl

/-- A proper level grows: the `p`-group `Q` fixes a nonzero vector of `N_B / NBi i`. -/
theorem NBi_grows (hI : I.Valid) (hP : I.IsPGroup) (hA : I.ActionsOK hQ ρ α β) {i : ℕ}
    (hne : ¬ I.NBsp ≤ NBi I hQ ρ i) : ∃ v ∈ NBi I hQ ρ (i + 1), v ∉ NBi I hQ ρ i := by
  let _ := hQ.group
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  obtain ⟨k, hk⟩ := hP
  have hPG : IsPGroup I.base.p (TableGroup I.base.Q) := IsPGroup.of_card (n := k) (by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_fin _).trans hk)
  set S := (NBi I hQ ρ i).comap I.NBsp.subtype
  have hS : ∀ q, S ≤ S.comap (repN hQ ρ hI hA q) := fun q v hv => by
    show ((repN hQ ρ hI hA q v : I.NBsp) : I.Vec) ∈ NBi I hQ ρ i
    rw [repN_apply]
    exact LQ_NBi hI hA i q hv
  have hnt : Nontrivial (I.NBsp ⧸ S) := by
    rw [Submodule.Quotient.nontrivial_iff]
    intro htop
    refine hne fun v hv => ?_
    have : (⟨v, hv⟩ : I.NBsp) ∈ S := htop ▸ Submodule.mem_top
    exact this
  have : Finite (I.NBsp ⧸ S) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  obtain ⟨x, hx0, hfix⟩ := exists_fixed_ne_zero hPG ((repN hQ ρ hI hA).quotient S hS)
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ x
  refine ⟨w.1, ⟨w.2, fun q => ?_⟩, fun hw => hx0 ?_⟩
  · have h := hfix q
    simp only [Representation.quotient_apply, Submodule.mkQ_apply, Submodule.mapQ_apply] at h
    have h' := (Submodule.Quotient.eq S).1 h
    have : ((repN hQ ρ hI hA q w - w : I.NBsp) : I.Vec) ∈ NBi I hQ ρ i := h'
    simpa [repN_apply] using this
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hw

/-- **The filtration reaches `N_B` within `dim Z_B` steps** for a `p`-group (`group:reduction-to-trivial-coefficients`,
`fixed_filtration`): each `NBi i ≠ N_B` is properly contained in `NBi (i + 1)`, because the
`p`-group `Q` fixes a nonzero vector of `N_B / NBi i` (`NBi_grows`). -/
theorem NBsp_le_NBi_D (hI : I.Valid) (hP : I.IsPGroup) (hA : I.ActionsOK hQ ρ α β) :
    I.NBsp ≤ NBi I hQ ρ I.D := by
  have : Fact I.base.p.Prime := ⟨hI.base.prime⟩
  by_contra hne
  have hmono : ∀ i k, i ≤ k → NBi I hQ ρ i ≤ NBi I hQ ρ k := by
    intro i k hik
    induction hik with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (NBi_mono hI hA _)
  have hall : ∀ i ≤ I.D, ¬ I.NBsp ≤ NBi I hQ ρ i :=
    fun i hi h => hne (h.trans (hmono i I.D hi))
  have hrank : ∀ i ≤ I.D, i ≤ Module.finrank (ZMod I.base.p) (NBi I hQ ρ i) := by
    intro i hi
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have ih' := ih (by omega)
      obtain ⟨v, hv, hvn⟩ := NBi_grows hI hP hA (hall i (by omega))
      have hlt : NBi I hQ ρ i < NBi I hQ ρ (i + 1) :=
        lt_of_le_of_ne (NBi_mono hI hA i) fun h => hvn (h ▸ hv)
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  have h1 := hrank I.D le_rfl
  have hne' : NBi I hQ ρ I.D ≠ ⊤ := fun h => hall I.D le_rfl (h ▸ le_top)
  have h2 := Submodule.finrank_lt hne'
  rw [Module.finrank_fin_fun] at h2
  omega

theorem Nsp_le_Ui_D (hI : I.Valid) (hP : I.IsPGroup) (hA : I.ActionsOK hQ ρ α β) :
    I.Nsp hQ ρ ≤ Ui I hQ ρ I.D := by
  have hN : ∀ f ∈ I.N, I.decCochain hQ f ∈ Zi I hQ ρ I.D := by
    intro f hf
    have h := (hI.subquotient ρ α β hA).1 f (by simp [hf])
    exact ⟨fun q => NBsp_le_NBi_D hI hP hA (h.1 q), h.2⟩
  have hspan : Submodule.span (ZMod I.base.p) {f | ∃ g ∈ I.N, I.decCochain hQ g = f} ≤
      Zi I hQ ρ I.D := by
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    exact hN g hg
  intro f hf
  refine Submodule.mem_sup_left ⟨hf, ?_⟩
  exact (sup_le_sup_right hspan _) hf

/-- **Every element of `Γ` lies in the transporter modulo `W_{dim Z_B} = W`**, for a `p`-group. -/
theorem transLevel_top (hI : I.Valid) (hP : I.IsPGroup) (hA : I.ActionsOK hQ ρ α β)
    (hch : I.CocycleOK hQ ρ α β ch) (g : I.base.Γ) :
    g.1 ∈ TransLevel I hQ ρ α β ch I.D := by
  obtain ⟨-, -, hN, -, -, hx, hy⟩ := hI.subquotient ρ α β hA
  refine ⟨g, rfl, Nsp_le_Ui_D hI hP hA ?_⟩
  exact sub_mem (add_mem (hN g _ hx) (hch.1 g)) hy

/-- The levels lie in `Γ`. -/
theorem transLevel_subset (i : ℕ) : TransLevel I hQ ρ α β ch i ⊆ I.base.Γ := by
  rintro σ ⟨g, rfl, -⟩
  exact g.2

end Filt

end GroupIso.GroupIsoSec.CohomAlg2
