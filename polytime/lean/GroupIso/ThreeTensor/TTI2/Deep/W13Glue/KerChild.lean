import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.Ker

/-!
# The action through the original spaces: the two constructions of the children

The children of the steps of Algorithm `tensor:algorithm` are built from two constructions
(`tensor:state`, `tensor:splitting-argument-along-invariant-subspace`, `tensor:the-tensor-reductions`, `transport:fiber`): the fibre instance of
`transport:fiber` (`Deg2.Alg2.fibInst`, the restricted comparison `(tensor:restricted-call)` and the
fibres after a quotient answer), whose group is a subgroup with the restricted representation and
the translations `β_k = α_k(x) - x`; and the layer comparison of a split along an invariant
subspace (`W4Deep.childInst`), whose arguments are a block of the parent's in an adapted basis,
with the original spaces listed. Both preserve the invariant `KerI` (`kerI_fibInst`,
`kerI_childInst`): their arguments are subquotients of the parent's with the induced action, and
their translations are images of the parent's.
-/

namespace GroupIso.W13Glue

open Matrix GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.Deg2.Alg (CallSt Book grp tr pOf instM rep_unique cocycle_unique)
open GroupIso.Deg2.Alg2 (fibInst MembOK' FibIn resRep resCh resRep_ok resCh_ok fibInst_valid
  fibInst_H_le inclHom fibInst_hp)
open GroupIso.ThreeTensor.TTI (TRoot rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep

/-! ### Matrix values -/

theorem mv_one' {K : Type*} [CommRing K] {a : ℕ} (i j : ℕ) :
    mv (1 : Matrix (Fin a) (Fin a) K) i j = if i < a ∧ j < a ∧ i = j then 1 else 0 := by
  unfold mv
  by_cases h : i < a ∧ j < a
  · rw [dite_eq_left h, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [h]
    · simp [hij, h, Fin.ext_iff]
  · rw [dite_eq_right h]
    by_cases h' : i < a ∧ j < a ∧ i = j
    · exact absurd ⟨h'.1, h'.2.1⟩ h
    · rw [ite_eq_right h']

/-- A shifted compression of the identity is the identity. -/
theorem compF_one_shift {K : Type*} [CommRing K] {n m c : ℕ} (h : m + c ≤ n) :
    compF (1 : Matrix (Fin n) (Fin n) K) m (· + c) = 1 := by
  refine matrix_eq_of_mv fun a b => ?_
  rw [mv_compF', mv_one', mv_one']
  by_cases ha : a < m
  · by_cases hb : b < m
    · by_cases hab : a = b
      · subst hab
        rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ⟨by omega, by omega, rfl⟩, ite_eq_left ⟨ha, hb, rfl⟩]
      · rw [ite_eq_left ⟨ha, hb⟩, ite_eq_right (fun h' => hab (by omega)), ite_eq_right (fun h' => hab h'.2.2)]
    · rw [ite_eq_right (fun h' => hb h'.2), ite_eq_right (fun h' => hb h'.2.1)]
  · rw [ite_eq_right (fun h' => ha h'.1), ite_eq_right (fun h' => ha h'.1)]

/-- A full compression with the identity map is the matrix itself, read through `mv`. -/
theorem mv_compF_id {K : Type*} [CommRing K] {n m : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (h : m = n) (a b : ℕ) : mv (compF M m (fun a => a)) a b = mv M a b := by
  subst h
  rw [mv_compF']
  by_cases hab : a < m ∧ b < m
  · rw [ite_eq_left hab]
  · rw [ite_eq_right hab]
    unfold mv; rw [dite_eq_right hab]

/-- The action on `Z = V₀ ⊗ V₁ ⊗ V₂` of an element acting trivially on the three arguments. -/
theorem L_eq_one {I : QTMTInst} [Fact I.field.p.Prime] (hs : I.shape = rootShape)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod I.field.p)} {g : I.H}
    (h : ∀ i < 3, ρ i g = 1) : I.L ρ g = 1 := by
  have key : ∀ Z : TensorShape, Z = rootShape →
      shapeMat I.field.p I.d (fun i => ρ i g) Z = 1 := by
    intro Z hZ
    subst hZ
    rw [← shapeMat_one (p := I.field.p) (d := I.d) (K := ZMod I.field.p) rootShape]
    exact GroupIso.W4Deep.shapeMat_root_congr _ _ h
  exact key _ hs

/-! ### The fibre instance -/

section Fib

variable {f : CallSt} [Fact (pOf f).Prime] (hv : f.1.ValidOver (decFp (pOf f)) 3)
  (hfield : f.1.field = FieldPres.prime (pOf f)) (hs : f.1.shape = rootShape)
  {memb : PermGrp × List ℕ → Option SLP} (hmemb : MembOK' memb)
  {F : List FVec} {a : List ℕ} {gs : List (List ℕ)} (hF : FibIn f.1 (pOf f) F a gs)

include hv hfield hs hmemb hF in
/-- **The fibre instance of `transport:fiber` preserves the invariant**: its group is a subgroup,
acting by the restricted representation, and its translations `β_k = α_k(x) - x` vanish (modulo
`P`) on the elements acting trivially on the arguments with translation in `P`. -/
theorem kerI_fibInst (hk : KerI f) (b : Book) : KerI (fibInst memb f.1 F a gs, b) := by
  intro ρ' hρ' ch' hch' κ hκ
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
  have hle := fibInst_H_le (memb := memb) hF
  have hρJ := resRep_ok hv hfield hmemb hF hρ
  obtain rfl := rep_unique hρ' hρJ
  have hchJ := resCh_ok hv hfield hmemb hF hρ hch
  have hvJ : (fibInst memb f.1 F a gs).ValidOver (decFp (pOf f)) 3 :=
    fibInst_valid hv hfield hmemb hF
  have e := cocycle_unique hvJ (fibInst_hp hfield) hρJ hch' hchJ κ
  obtain ⟨h1, h2⟩ := hk ρ hρ ch hch (inclHom hle κ) hκ
  refine ⟨fun k hk3 => h1 k hk3, ?_⟩
  have hL : f.1.L ρ (inclHom hle κ) = 1 := L_eq_one hs h1
  have hr : resCh hle ρ ch κ ∈ (fibInst memb f.1 F a gs).Psp (decFp (pOf f)) := by
    show f.1.L ρ (inclHom hle κ) *ᵥ decVec (decFp (pOf f)) f.1.D f.1.x + ch (inclHom hle κ) -
      decVec (decFp (pOf f)) f.1.D f.1.x ∈ f.1.Psp (decFp (pOf f))
    rw [hL, Matrix.one_mulVec, add_sub_cancel_left]
    exact h2
  exact (Submodule.sub_mem_iff_left _ hr).1 e

end Fib

/-! ### The layer comparison -/

section Child

variable {J : QTMTInst} [Fact J.field.p.Prime] {k off mk l : ℕ} {B Bi : FMat}
  (hJ : ParOK J J.field.p) (hk : k < 3) (hbox : mk + off ≤ J.d k) (hmode : Mode J k off mk l)
  (hinv : (decMat (decFp J.field.p) (J.d k) (J.d k) B) *
    (decMat (decFp J.field.p) (J.d k) (J.d k) Bi) = 1)
  (htri : ∀ ρ, J.RepOK (decFp J.field.p) ρ → TriK J k B Bi hinv ρ l)
  (hI : ∀ ρ (hρ : J.RepOK (decFp J.field.p) ρ) g, ∀ u ∈ J.Nsp (decFp J.field.p),
    Phi B Bi hJ.shape hk hbox (J.L ρ g *ᵥ u) =
      (childInst J k off mk B Bi).L (rhoC hk hbox hmode hinv ρ (htri ρ hρ)) g *ᵥ
        Phi B Bi hJ.shape hk hbox u)

include hJ hI in
/-- The translations of the layer comparison: the images under `Phi` of those of the parent
form a translation lift (as in `W4Deep.child_valid`). -/
theorem cocycleOK_childInst {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod J.field.p)}
    (hρ : J.RepOK (decFp J.field.p) ρ) {ch : J.H → Fin J.D → ZMod J.field.p}
    (hch : J.CocycleOK (decFp J.field.p) ρ ch) :
    (childInst J k off mk B Bi).CocycleOK (decFp J.field.p) (rhoC hk hbox hmode hinv ρ (htri ρ hρ))
      (fun h => Phi B Bi hJ.shape hk hbox (ch h)) := by
  set C := childInst J k off mk B Bi with hC
  set Φ := Phi (p := J.field.p) B Bi hJ.shape hk hbox with hΦ
  have hN := child_Nsp (B := B) (Bi := Bi) (off := off) (mk := mk) hJ hk hbox
  have hPC : C.Psp (decFp J.field.p) = ⊥ := spanVecs_nil' (p := J.field.p) _
  have hPJ : J.Psp (decFp J.field.p) = ⊥ := by
    show spanVecs _ _ J.P = ⊥; rw [hJ.P_nil]; exact spanVecs_nil' (p := J.field.p) _
  refine ⟨fun h => ?_, fun g h => ?_, fun j hj σ hσ => ?_⟩
  · rw [hN]
    exact Submodule.mem_map_of_mem (hch.1 h)
  · rw [hPC, Submodule.mem_bot]
    have e := hch.2.1 g h
    rw [hPJ, Submodule.mem_bot] at e
    have e' : ch (g * h) = ch g + (J.L ρ g) *ᵥ ch h := sub_eq_zero.1 e
    show Φ (ch (g * h)) - (Φ (ch g) + C.L (rhoC hk hbox hmode hinv ρ (htri ρ hρ)) g *ᵥ Φ (ch h)) = 0
    rw [e', map_add, hI ρ hρ g _ (hch.1 h)]
    exact sub_self _
  · rw [hPC, Submodule.mem_bot]
    have e := hch.2.2 j hj σ hσ
    rw [hPJ, Submodule.mem_bot] at e
    show Φ (ch _) - decVec (decFp J.field.p) C.D (C.c.getD j []) = 0
    rw [decVec_c_getD rfl hJ.shape hk hbox, ← sub_eq_zero.1 e]
    exact sub_self _

include hJ hI in
/-- **The layer comparison preserves the invariant**: its arguments are blocks of the parent's in
an adapted basis, its listed original spaces are the parent's, and its translations are images of
the parent's. -/
theorem kerI_childInst (b b' : Book) (hker : KerI (J, b)) :
    KerI (childInst J k off mk B Bi, b') := by
  intro ρ' hρ' ch' hch' κ hκ
  obtain ⟨σ, hσ⟩ := κ
  have hσJ : σ ∈ J.H := hσ
  have hval := (child_valid hJ hk hbox hmode hinv htri hI).1
  obtain ⟨ρ, hρ⟩ := hJ.valid.rep
  obtain ⟨ch, hch⟩ := hJ.valid.cocycle ρ hρ
  have hρC := repOK_rhoC rfl hJ.valid.reps_len hJ.mods hk hbox hmode hinv (htri ρ hρ) hρ
  obtain rfl := rep_unique hρ' hρC
  have hchC := cocycleOK_childInst hJ hk hbox hmode hinv htri hI hρ hch
  have e := cocycle_unique hval rfl hρC hch' hchC ⟨σ, hσ⟩
  have hPC : (childInst J k off mk B Bi).Psp (decFp J.field.p) = ⊥ :=
    spanVecs_nil' (p := J.field.p) _
  have hPJ : J.Psp (decFp J.field.p) = ⊥ := by
    show spanVecs _ _ J.P = ⊥; rw [hJ.P_nil]; exact spanVecs_nil' (p := J.field.p) _
  -- the original spaces of the child are those of the parent
  have horig : ∀ i < 3, ρ (origIdx (J, b) i) ⟨σ, hσJ⟩ = 1 := by
    intro i hi
    have h6 : origIdx (childInst J k off mk B Bi, b') i = 3 + i := by
      simp [origIdx, childInst_dims_length]
    have h1 := hκ i hi
    rw [h6] at h1
    have hge : ¬ 3 + i < 3 := by omega
    change rhoC hk hbox hmode hinv ρ (htri ρ hρ) (3 + i) ⟨σ, hσJ⟩ = 1 at h1
    rw [rhoC_ge hk hbox hmode hinv ρ (htri ρ hρ) hge] at h1
    have hoi : oi J (3 + i - 3) = origIdx (J, b) i := by simp [oi, origIdx]
    have hd : (childInst J k off mk B Bi).d (3 + i) = J.d (oi J (3 + i - 3)) := by
      rw [childInst_d_eq, ite_eq_left (by omega), ite_eq_right hge]
    rw [← hoi]
    refine matrix_eq_of_mv fun a c => ?_
    have h2 : mv (compF (ρ (oi J (3 + i - 3)) ⟨σ, hσJ⟩) ((childInst J k off mk B Bi).d (3 + i))
        (fun a => a)) a c =
        mv (1 : Matrix (Fin ((childInst J k off mk B Bi).d (3 + i)))
          (Fin ((childInst J k off mk B Bi).d (3 + i))) (ZMod J.field.p)) a c := by
      rw [h1]
    rw [mv_compF_id _ hd] at h2
    rw [h2, mv_one', mv_one', hd]
  obtain ⟨h1, h2⟩ := hker ρ hρ ch hch ⟨σ, hσJ⟩ horig
  rw [hPJ, Submodule.mem_bot] at h2
  refine ⟨fun i hi => ?_, ?_⟩
  · change rhoC hk hbox hmode hinv ρ (htri ρ hρ) i ⟨σ, hσJ⟩ = 1
    rw [rhoC_lt hk hbox hmode hinv ρ (htri ρ hρ) hi]
    have hr : rho1 J k B Bi hinv ρ i ⟨σ, hσJ⟩ = 1 := by
      by_cases hik : i = k
      · subst hik
        rw [rho1_k, h1 i hi, Matrix.mul_one]
        exact mul_eq_one_comm.1 hinv
      · rw [rho1_ne hinv ρ hik, h1 i hi]
    rw [hr]
    exact compF_one_shift (childBox (B := B) (Bi := Bi) hk hbox i hi)
  · have hX : Phi B Bi hJ.shape hk hbox (ch ⟨σ, hσJ⟩) ∈
        (childInst J k off mk B Bi).Psp (decFp J.field.p) := by
      rw [h2, map_zero]; exact Submodule.zero_mem _
    exact (Submodule.sub_mem_iff_left _ hX).1 e

end Child

end GroupIso.W13Glue
