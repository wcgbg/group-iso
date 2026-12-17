import GroupIso.ThreeTensor.TTI2.Deep.G1.ChildRep

/-!
# The layer comparisons of a split along an invariant subspace: the actions

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`, `tensor:G1-proof`).

* `repOK_rhoC`: the listed matrices of `childInst` are the values of `rhoC` on the generators.
* `Phi_L_top`: for the top block (`V_k/L`), `Phi` intertwines the actions on all vectors.
* `Phi_L_bot`, `supp_L_bot`: for the bottom block (`L`), `Phi` intertwines the actions on the
  vectors whose image under the change of coordinates is supported on the block, which stay
  supported.
* `supp_of_top`: the vectors whose top selection vanishes are supported on the bottom block.
-/

namespace GroupIso.W4Deep

open Matrix GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.GroupIsoSec.ModAlg (matMulF idMatL velt matMulF_dec idMatL_dec)
open GroupIso.ThreeTensor.TTI (rootShape)

variable {p : ℕ} [Fact p.Prime]

local notation "Mt[" n "] " A => decMat (decFp p) n n A

/-! ### Entries -/

section Entries

variable {K : Type*} [Zero K]

theorem mv_decMat (dec : FElt → K) (n : ℕ) (L : FMat) (a b : ℕ) :
    mv (decMat dec n n L) a b = if a < n ∧ b < n then dec ((L.getD a []).getD b []) else 0 := by
  unfold mv; split_ifs <;> rfl

theorem mv_compF' {K : Type*} [CommRing K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (m : ℕ)
    (sl : ℕ → ℕ) (a b : ℕ) :
    mv (compF M m sl) a b = if a < m ∧ b < m then mv M (sl a) (sl b) else 0 := by
  by_cases h : a < m ∧ b < m
  · rw [mv, dite_eq_left h, ite_eq_left h]; rfl
  · rw [mv, dite_eq_right h, ite_eq_right h]

theorem getD_map_lt {α β : Type*} (l : List α) (f : α → β) {j : ℕ} (hj : j < l.length) (d : β)
    (d' : α) : (l.map f).getD j d = f (l.getD j d') := by
  simp [List.getD_eq_getElem?_getD, hj]

end Entries

/-- The coordinate `i` of a triple of indices. -/
def crd {d : ℕ → ℕ} (x : Tri d) (i : ℕ) : ℕ := if i = 0 then x.1 else if i = 1 then x.2.1 else x.2.2

@[simp] theorem crd_zero {d : ℕ → ℕ} (x : Tri d) : crd x 0 = x.1 := rfl
@[simp] theorem crd_one {d : ℕ → ℕ} (x : Tri d) : crd x 1 = x.2.1 := rfl
@[simp] theorem crd_two {d : ℕ → ℕ} (x : Tri d) : crd x 2 = x.2.2 := rfl

theorem tri_factor_zero {K : Type*} [CommRing K] {d : ℕ → ℕ} {k : ℕ} (hk : k < 3)
    (M : (i : ℕ) → Matrix (Fin (d i)) (Fin (d i)) K) (a c : Tri d)
    (h : mv (M k) (crd a k) (crd c k) = 0) :
    M 0 a.1 c.1 * (M 1 a.2.1 c.2.1 * M 2 a.2.2 c.2.2) = 0 := by
  have h3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h3 with rfl | rfl | rfl
  · have e : M 0 a.1 c.1 = 0 := (mv_fin (M 0) a.1 c.1).symm.trans h
    rw [e, zero_mul]
  · have e : M 1 a.2.1 c.2.1 = 0 := (mv_fin (M 1) a.2.1 c.2.1).symm.trans h
    rw [e, zero_mul, mul_zero]
  · have e : M 2 a.2.2 c.2.2 = 0 := (mv_fin (M 2) a.2.2 c.2.2).symm.trans h
    rw [e, mul_zero, mul_zero]

section Box

variable {J : QTMTInst} {k off mk : ℕ} {B Bi : FMat}

theorem crd_selT (hk : k < 3) (hbox : mk + off ≤ J.d k) (a : Tri (childInst J k off mk B Bi).d) :
    crd (selT (childBox hk hbox) a) k = crd a k + off := by
  have h3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h3 with rfl | rfl | rfl <;> simp [selT, coff]

theorem crd_lt {d : ℕ → ℕ} (c : Tri d) {k : ℕ} (hk : k < 3) : crd c k < d k := by
  have h3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h3 with rfl | rfl | rfl <;> simp

/-- A triple outside the box is outside it in the factor `k`. -/
theorem not_range_k (hk : k < 3) (hbox : mk + off ≤ J.d k) (c : Tri J.d)
    (hc : ∀ b, selT (childBox (B := B) (Bi := Bi) hk hbox) b ≠ c) :
    crd c k < off ∨ mk + off ≤ crd c k := by
  by_contra hne
  push Not at hne
  have hd : ∀ i < 3, (childInst J k off mk B Bi).d i = cdim J k mk i :=
    fun i hi => childInst_d _ _ _ _ _ _ hi
  have key : ∀ i < 3, ∀ x : ℕ, x < J.d i → (i = k → off ≤ x ∧ x < mk + off) →
      coff k off i ≤ x ∧ x < (childInst J k off mk B Bi).d i + coff k off i := by
    intro i hi x hx hk'
    rw [hd i hi]
    unfold cdim coff
    by_cases hik : i = k
    · subst hik; simp only [eq_self, ↓reduceIte]; exact hk' rfl
    · simp only [hik, ↓reduceIte, add_zero]; exact ⟨Nat.zero_le _, hx⟩
  have h3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  obtain ⟨b, hb⟩ := exists_selT (childBox (B := B) (Bi := Bi) hk hbox) c
    (key 0 (by norm_num) _ c.1.2 (fun h => by subst h; simpa using hne))
    (key 1 (by norm_num) _ c.2.1.2 (fun h => by subst h; simpa using hne))
    (key 2 (by norm_num) _ c.2.2.2 (fun h => by subst h; simpa using hne))
  exact hc b hb

/-- A triple in the factor `k` range of the box is in the box. -/
theorem mem_range_k (hk : k < 3) (hbox : mk + off ≤ J.d k) (c : Tri J.d)
    (h1 : off ≤ crd c k) (h2 : crd c k < mk + off) :
    ∃ b, selT (childBox (B := B) (Bi := Bi) hk hbox) b = c := by
  by_contra hne
  push Not at hne
  rcases not_range_k hk hbox c hne with h | h <;> omega

end Box

/-! ### The representations on the generators -/

section RepOK

variable {J : QTMTInst} {k off mk : ℕ} {B Bi : FMat}

theorem repOK_apply {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)}
    (hρ : J.RepOK (decFp p) ρ) (hlen : J.reps.length = J.gens.length) {i : ℕ}
    (hi : i < J.dims.length) {j : ℕ} (hj : j < J.gens.length) {σ : Equiv.Perm (Fin J.m)}
    (hσ : PermRep J.m J.gens[j] σ)
    (g : J.H) (hg : g.1 = σ) : ρ i g = Mt[J.d i] ((J.reps.getD j []).getD i []) := by
  obtain ⟨σ', hσ'⟩ := g
  dsimp only at hg
  subst hg
  exact (hρ i hi j hj σ' hσ).trans (getD_map_lt _ _ (by omega) _ [])

/-- **The representations of the layer comparison take the listed values.** -/
theorem repOK_rhoC (hp : J.field.p = p) (hlen : J.reps.length = J.gens.length)
    (hmods : J.dims.length = 3 ∨ J.dims.length = 6) (hk : k < 3) (hbox : mk + off ≤ J.d k)
    {l : ℕ} (hmode : Mode J k off mk l) (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)}
    (htri : TriK J k B Bi hinv ρ l) (hρ : J.RepOK (decFp p) ρ) :
    (childInst J k off mk B Bi).RepOK (decFp p) (rhoC hk hbox hmode hinv ρ htri) := by
  show ∀ i < (childInst J k off mk B Bi).dims.length, ∀ (j : ℕ) (hj : j < J.gens.length)
      (σ : Equiv.Perm (Fin J.m)) (hσ : PermRep J.m J.gens[j] σ),
      rhoC (G := J.H) hk hbox hmode hinv ρ htri i
        ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
      ((J.reps.map (crep J k off mk B Bi)).map fun r =>
        decMat (decFp p) ((childInst J k off mk B Bi).d i) ((childInst J k off mk B Bi).d i)
          (r.getD i [])).getD j 1
  intro i hi j hj' σ hσ'
  rw [childInst_dims_length] at hi
  have hjr : j < J.reps.length := by omega
  set g : J.H := ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj') hσ'⟩ with hg
  rw [List.map_map, getD_map_lt _ _ hjr _ [], Function.comp_apply, crep,
    GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ hi]
  refine matrix_eq_of_mv fun a b => ?_
  rw [mv_decMat]
  by_cases hi3 : i < 3
  · simp only [rhoC, hi3, ↓reduceDIte, blkHom_apply]
    rw [mv_compF', childInst_d _ _ _ _ _ _ hi3]
    unfold cmat
    rw [ite_eq_left hi3]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl, rho1_k]
      unfold cdim coff
      simp only [eq_self, ↓reduceIte]
      split_ifs with hab
      · rw [selMatL, GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ hab.1,
          GroupIso.GroupIsoSec.ModAlg.getD_map_range _ _ _ hab.2, decFp, List.headD_cons]
        have hp0 : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
        rw [hp, GroupIso.GroupIsoSec.ModAlg.entry_cast,
          ← GroupIso.GroupIsoSec.ModAlg.decMat_apply (p := p) (J.d i) _ ⟨a + off, by omega⟩
          ⟨b + off, by omega⟩, matMulF_dec, matMulF_dec, ← repOK_apply (i := i) hρ hlen
          (by rcases hmods with h | h <;> omega) hj' hσ' g rfl, mv,
          dite_eq_left ⟨by omega, by omega⟩]
      · rfl
    · rw [ite_eq_right hik, rho1_ne _ _ hik]
      unfold cdim coff
      simp only [hik, ↓reduceIte, add_zero]
      split_ifs with hab
      · rw [repOK_apply (i := i) hρ hlen (by rcases hmods with h | h <;> omega) hj' hσ' g rfl, mv_decMat,
          ite_eq_left hab]
      · rfl
  · simp only [rhoC, hi3, ↓reduceDIte, blkHom_apply]
    rw [mv_compF']
    unfold cmat
    rw [ite_eq_right hi3]
    have hoi : oi J (i - 3) < J.dims.length := by
      unfold oi; split_ifs <;> omega
    have hd : (childInst J k off mk B Bi).d i = J.d (oi J (i - 3)) := by
      rw [childInst_d_eq, ite_eq_left hi, ite_eq_right hi3]
    rw [hd]
    split_ifs with hab
    · rw [repOK_apply (i := oi J (i - 3)) hρ hlen hoi hj' hσ' g rfl, mv_decMat, ite_eq_left hab]
    · rfl

end RepOK

/-! ### The actions -/

section Act

variable {J : QTMTInst} {k off mk : ℕ} {B Bi : FMat}

theorem mode_top (hmode : off + mk = J.d k) : Mode J k off mk off := Or.inl ⟨rfl, hmode⟩

theorem mode_bot : Mode J k 0 mk mk := Or.inr ⟨rfl, rfl⟩

theorem L_root (hp : J.field.p = p) (hs : J.shape = rootShape)
    (ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)) (g : J.H)
    (u : Fin J.D → ZMod p) :
    castL (D_root hs) (J.L ρ g *ᵥ u) =
      shapeMat p J.d (fun i => ρ i g) rootShape *ᵥ castL (D_root hs) u := by
  obtain ⟨⟨p', poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩ := J
  dsimp only at hp hs
  subst hp hs
  rfl

theorem childL (hk : k < 3) (hbox : mk + off ≤ J.d k) {l : ℕ} (hmode : Mode J k off mk l)
    (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)}
    (htri : TriK J k B Bi hinv ρ l) (hp : J.field.p = p) (g : J.H) :
    (childInst J k off mk B Bi).L (rhoC hk hbox hmode hinv ρ htri) g =
      shapeMat p (childInst J k off mk B Bi).d
        (fun i => compF (rho1 J k B Bi hinv ρ i g) ((childInst J k off mk B Bi).d i)
          (· + coff k off i)) rootShape := by
  show shapeMat J.field.p _ _ rootShape = _
  rw [hp]
  exact shapeMat_root_congr _ _ fun i hi => rhoC_lt _ _ _ _ _ _ hi g

/-- **`Phi` intertwines the actions for the top block.** -/
theorem Phi_L_top (hp : J.field.p = p) (hs : J.shape = rootShape) (hk : k < 3)
    (hbox : mk + off ≤ J.d k) (hmode : off + mk = J.d k)
    (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)}
    (htri : TriK J k B Bi hinv ρ off) (g : J.H) (u : Fin J.D → ZMod p) :
    Phi B Bi hs hk hbox (J.L ρ g *ᵥ u) =
      (childInst J k off mk B Bi).L (rhoC hk hbox (mode_top hmode) hinv ρ htri) g *ᵥ
        Phi B Bi hs hk hbox u := by
  rw [childL _ _ _ _ _ hp, Phi_apply, Phi_apply, L_root hp hs, Matrix.mulVec_mulVec, Tm_mul hinv,
    ← Matrix.mulVec_mulVec]
  refine sel_mulVec p _ _ _ fun a c hc => ?_
  refine mul_eq_zero_of_left
    (tri_factor_zero hk (fun i => rho1 J k B Bi hinv ρ i g) (selT _ a) c ?_) _
  rw [crd_selT hk hbox]
  rcases not_range_k hk hbox c hc with h | h
  · exact htri g _ _ h (by omega)
  · have := crd_lt c hk; omega

/-- **`Phi` intertwines the actions for the bottom block** on supported vectors. -/
theorem Phi_L_bot (hp : J.field.p = p) (hs : J.shape = rootShape) (hk : k < 3)
    (hbox : mk + 0 ≤ J.d k) (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)}
    (htri : TriK J k B Bi hinv ρ mk) (g : J.H) (u : Fin J.D → ZMod p)
    (hu : Supp (childBox (B := B) (Bi := Bi) hk hbox) (Tm J k Bi *ᵥ castL (D_root hs) u)) :
    Phi B Bi hs hk hbox (J.L ρ g *ᵥ u) =
      (childInst J k 0 mk B Bi).L (rhoC hk hbox mode_bot hinv ρ htri) g *ᵥ
        Phi B Bi hs hk hbox u := by
  rw [childL _ _ _ _ _ hp, Phi_apply, Phi_apply, L_root hp hs, Matrix.mulVec_mulVec, Tm_mul hinv,
    ← Matrix.mulVec_mulVec]
  refine sel_mulVec p _ _ _ fun a c hc => ?_
  rw [hu c hc, mul_zero]

/-- Supported vectors stay supported (bottom block). -/
theorem supp_L_bot (hp : J.field.p = p) (hs : J.shape = rootShape) (hk : k < 3)
    (hbox : mk + 0 ≤ J.d k) (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)}
    (htri : TriK J k B Bi hinv ρ mk) (g : J.H) (u : Fin J.D → ZMod p)
    (hu : Supp (childBox (B := B) (Bi := Bi) hk hbox) (Tm J k Bi *ᵥ castL (D_root hs) u)) :
    Supp (childBox (B := B) (Bi := Bi) hk hbox) (Tm J k Bi *ᵥ castL (D_root hs) (J.L ρ g *ᵥ u)) := by
  rw [L_root hp hs, Matrix.mulVec_mulVec, Tm_mul hinv, ← Matrix.mulVec_mulVec]
  refine supp_mulVec p _ _ (fun c e hc he => ?_) hu
  obtain ⟨b, rfl⟩ := he
  refine tri_factor_zero hk (fun i => rho1 J k B Bi hinv ρ i g) c (selT _ b) ?_
  rw [crd_selT hk hbox]
  rcases not_range_k hk hbox c hc with h | h
  · omega
  · have : crd b k < mk := by
      have := crd_lt b hk
      rwa [childInst_d _ _ _ _ _ _ hk, cdim, ite_eq_left rfl] at this
    exact htri g _ _ (by omega) (by omega)

/-- **The vectors whose top selection vanishes are supported on the bottom block.** -/
theorem supp_of_top (hs : J.shape = rootShape) (hk : k < 3) {l : ℕ} (hl : l ≤ J.d k)
    (u : Fin J.D → ZMod p)
    (hu : Phi (off := l) (mk := J.d k - l) B Bi hs hk (by omega) u = 0) :
    Supp (childBox (B := B) (Bi := Bi) (off := 0) (mk := l) hk (by omega))
      (Tm J k Bi *ᵥ castL (D_root hs) u) := by
  have hb1 : J.d k - l + l ≤ J.d k := by omega
  intro c hc
  rcases not_range_k hk (by omega) c hc with h | h
  · omega
  · obtain ⟨b, hb⟩ := mem_range_k (B := B) (Bi := Bi) (off := l) (mk := J.d k - l) hk hb1
      c (by omega) (by have := crd_lt c hk; omega)
    have := congrFun hu (eG _ b)
    rw [Phi_apply, selL_apply, hb] at this
    exact this

end Act

end GroupIso.W4Deep
