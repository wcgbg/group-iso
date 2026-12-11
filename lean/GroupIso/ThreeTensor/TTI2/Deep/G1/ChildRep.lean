import GroupIso.ThreeTensor.TTI2.Deep.G1.Child

/-!
# The layer comparisons of a split along an invariant subspace: representations

Step G1 of Algorithm `tensor:algorithm` (`tensor:G1`, `tensor:G1-proof`). For an instance `J`
over `F_p`, a basis `B` of `V_k` with inverse `Bi`, and a representation `ρ` of `J`:

* `Tm`: the change of coordinates of `Z = V₁ ⊗ V₂ ⊗ V₃` (`Bi` on the factor `k`), and `rho1`:
  the representation in the new coordinates (`Bi ρ_k B` on the factor `k`); `Tm_mul`.
* `Phi`: the vectors of the layer comparison, `Tm` followed by the box selection;
  `decVec_cvec`: the listed vectors of `childInst` decode to it.
* `rhoC`: the representations of the layer comparison (blocks of `rho1` on the box, and the
  original spaces), when the factor `k` is block triangular for the split point `l` (`TriK`)
  and the box is the top or the bottom block (`Mode`); `repOK_rhoC`.
* `Phi_L_top`, `Phi_L_bot`, `supp_L_bot`: `Phi` intertwines the actions, on all vectors for the
  top block, and on vectors supported on the bottom block, which stay supported.
-/

namespace GroupIso.W4Deep

open Matrix GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.GroupIsoSec.ModAlg (matMulF idMatL velt matMulF_dec idMatL_dec)
open GroupIso.ThreeTensor.TTI (rootShape)

variable {p : ℕ} [Fact p.Prime]

local notation "Mt[" n "] " A => decMat (decFp p) n n A

/-! ### The change of coordinates -/

section Change

variable (J : QTMTInst) (k : ℕ) (B Bi : FMat)

/-- The matrices of the change of coordinates of the factors. -/
noncomputable def Ed (i : ℕ) : Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p) :=
  Mt[J.d i] (esMat J k Bi i)

theorem Ed_eq (i : ℕ) : Ed (p := p) J k Bi i = if i = k then Mt[J.d i] Bi else 1 := by
  unfold Ed esMat
  split_ifs
  · rfl
  · exact idMatL_dec _

/-- The change of coordinates of `Z`: `Bi` on the factor `k`. -/
noncomputable def Tm : Matrix (Fin (shapeDim J.d rootShape)) (Fin (shapeDim J.d rootShape)) (ZMod p) :=
  shapeMat p J.d (Ed J k Bi) rootShape

variable {G : Type*} [Group G]

/-- The representation in the new coordinates: `Bi ρ_k B` on the factor `k`. -/
noncomputable def rho1 (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)) (i : ℕ) :
    G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p) :=
  if h : i = k then conjHom (ρ i) (Mt[J.d i] Bi) (Mt[J.d i] B) (by subst h; exact hinv) else ρ i

variable {J k B Bi}

theorem rho1_k (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)) (g : G) :
    rho1 J k B Bi hinv ρ k g = (Mt[J.d k] Bi) * ρ k g * (Mt[J.d k] B) := by
  simp [rho1, conjHom_apply]

theorem rho1_ne (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)) {i : ℕ} (hi : i ≠ k) (g : G) :
    rho1 J k B Bi hinv ρ i g = ρ i g := by
  simp [rho1, hi]

theorem Tm_mul (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)) (g : G) :
    Tm J k Bi * shapeMat p J.d (fun i => ρ i g) rootShape =
      shapeMat p J.d (fun i => rho1 J k B Bi hinv ρ i g) rootShape * Tm J k Bi := by
  unfold Tm
  rw [← shapeMat_mul, ← shapeMat_mul]
  congr 1
  funext i
  rw [Ed_eq]
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl, rho1_k]
    rw [Matrix.mul_assoc _ (Mt[J.d i] B), hinv, Matrix.mul_one]
  · rw [ite_eq_right hik, rho1_ne hinv ρ hik, Matrix.one_mul, Matrix.mul_one]

/-- The inverse change of coordinates. -/
theorem Tm_injective (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1) :
    Function.Injective (Matrix.toLin' (Tm (p := p) J k Bi)) := by
  have hT : shapeMat p J.d (fun i => if i = k then Mt[J.d i] B else 1) rootShape * Tm J k Bi = 1 := by
    unfold Tm
    rw [← shapeMat_mul, ← shapeMat_one (p := p) (d := J.d) rootShape]
    congr 1
    funext i
    rw [Ed_eq]
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl, ite_eq_left rfl, hinv]
    · rw [ite_eq_right hik, ite_eq_right hik, Matrix.one_mul]
  intro u v huv
  have := congrArg (fun w => shapeMat p J.d (fun i => if i = k then Mt[J.d i] B else 1)
    rootShape *ᵥ w) huv
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hT, Matrix.one_mulVec] at this
  exact this

end Change

/-! ### The box and the vectors -/

section Box

variable {J : QTMTInst} {k off mk : ℕ} {B Bi : FMat}

theorem childBox (hk : k < 3) (hbox : mk + off ≤ J.d k) :
    BoxLe J.d (childInst J k off mk B Bi).d (coff k off) := by
  intro i hi
  rw [childInst_d _ _ _ _ _ _ hi]
  unfold cdim coff
  split_ifs with h
  · subst h; omega
  · omega

theorem D_root (hs : J.shape = rootShape) : J.D = shapeDim J.d rootShape := by
  simp [QTMTInst.D, hs]

/-- A cast of the coordinates. -/
noncomputable def castL {a b : ℕ} (h : a = b) : (Fin a → ZMod p) →ₗ[ZMod p] (Fin b → ZMod p) :=
  LinearMap.funLeft _ _ (Fin.cast h.symm)

variable (B Bi) in
/-- **The vectors of the layer comparison**: the change of coordinates, then the box. -/
noncomputable def Phi (hs : J.shape = rootShape) (hk : k < 3) (hbox : mk + off ≤ J.d k) :
    (Fin J.D → ZMod p) →ₗ[ZMod p] (Fin (childInst J k off mk B Bi).D → ZMod p) :=
  selL (childBox hk hbox) ∘ₗ Matrix.toLin' (Tm J k Bi) ∘ₗ castL (D_root hs)

theorem Phi_apply (hs : J.shape = rootShape) (hk : k < 3) (hbox : mk + off ≤ J.d k)
    (u : Fin J.D → ZMod p) :
    Phi B Bi hs hk hbox u = selL (childBox hk hbox) (Tm J k Bi *ᵥ castL (D_root hs) u) := rfl

/-- **The listed vectors of the layer comparison decode to `Phi`.** -/
theorem decVec_cvec (hp : J.field.p = p) (hs : J.shape = rootShape) (hk : k < 3)
    (hbox : mk + off ≤ J.d k) (v : FVec) :
    decVec (decFp p) (childInst J k off mk B Bi).D (cvec J k off mk Bi v) =
      Phi B Bi hs hk hbox (decVec (decFp p) J.D v) := by
  have h := decVec_boxVec (p := p) J.d (childInst J k off mk B Bi).d (coff k off)
    (childBox hk hbox) (esMat J k Bi) v
  rw [childInst_d _ _ _ _ _ _ (by norm_num : 0 < 3), childInst_d _ _ _ _ _ _ (by norm_num : 1 < 3),
    childInst_d _ _ _ _ _ _ (by norm_num : 2 < 3)] at h
  unfold cvec
  rw [hp, Phi_apply]
  rw [show castL (D_root hs) (decVec (decFp p) J.D v) =
    decVec (decFp p) (shapeDim J.d rootShape) v from by funext t; rfl]
  exact h

/-- The span of the images of listed vectors. -/
theorem spanVecs_map_lin {n m : ℕ} (φ : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p))
    (g : FVec → FVec) (hg : ∀ v, decVec (decFp p) m (g v) = φ (decVec (decFp p) n v))
    (vs : List FVec) :
    spanVecs (decFp p) m (vs.map g) = (spanVecs (decFp p) n vs).map φ := by
  unfold spanVecs
  rw [Submodule.map_span]
  congr 1
  ext w
  simp only [List.mem_map, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨v, hv, rfl⟩, (hg v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨g v, ⟨v, hv, rfl⟩, hg v⟩

end Box

/-! ### The representations of the layer comparison -/

section Rep

variable {J : QTMTInst} {k off mk : ℕ} {B Bi : FMat}

/-- The box is the top block (`off = l`, `mk = dim V_k - l`) or the bottom block (`off = 0`,
`mk = l`) of the split point `l`. -/
def Mode (J : QTMTInst) (k off mk l : ℕ) : Prop := (off = l ∧ l + mk = J.d k) ∨ (off = 0 ∧ mk = l)

/-- The factor `k` of `rho1` is block triangular for the split point `l`: the span of the first
`l` basis vectors is invariant. -/
def TriK {G : Type*} [Group G] (J : QTMTInst) (k : ℕ) (B Bi : FMat)
    (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)) (l : ℕ) : Prop :=
  ∀ g a b, b < l → l ≤ a → mv (rho1 J k B Bi hinv ρ k g) a b = 0

variable {G : Type*} [Group G]

theorem box_hlt (hk : k < 3) (hbox : mk + off ≤ J.d k) {i : ℕ} (hi : i < 3) :
    ∀ a < (childInst J k off mk B Bi).d i, a + coff k off i < J.d i := by
  intro a ha
  have := childBox (B := B) (Bi := Bi) hk hbox i hi
  omega

theorem box_hφ (hk : k < 3) (hbox : mk + off ≤ J.d k) {l : ℕ} (hmode : Mode J k off mk l)
    (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    {ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)} (htri : TriK J k B Bi hinv ρ l)
    {i : ℕ} (hi : i < 3) :
    ∀ g h, ∀ a < (childInst J k off mk B Bi).d i, ∀ b < (childInst J k off mk B Bi).d i,
      ∀ c < J.d i, mv (rho1 J k B Bi hinv ρ i g) (a + coff k off i) c *
        mv (rho1 J k B Bi hinv ρ i h) c (b + coff k off i) ≠ 0 →
      ∃ a' < (childInst J k off mk B Bi).d i, c = a' + coff k off i := by
  intro g h a ha b hb c hc hne
  rw [childInst_d _ _ _ _ _ _ hi] at ha hb ⊢
  unfold cdim at ha hb ⊢
  unfold coff at hne ⊢
  by_cases hik : i = k
  · subst hik
    simp only [eq_self, ↓reduceIte] at ha hb hne ⊢
    rcases hmode with ⟨rfl, hsum⟩ | ⟨rfl, rfl⟩
    · by_cases hcl : c < off
      · exact absurd (by rw [htri g _ _ hcl (by omega), zero_mul]) hne
      · exact ⟨c - off, by omega, by omega⟩
    · by_cases hcl : c < mk
      · exact ⟨c, hcl, by omega⟩
      · exact absurd (by rw [htri h _ _ (by omega) (by omega), mul_zero]) hne
  · simp only [hik, ↓reduceIte] at ha hb ⊢
    exact ⟨c, hc, by omega⟩

theorem orig_d {i : ℕ} (hi : ¬ i < 3) (a : ℕ) :
    a < (childInst J k off mk B Bi).d i ↔ i < 6 ∧ a < J.d (oi J (i - 3)) := by
  rw [childInst_d_eq]
  by_cases h6 : i < 6
  · simp [h6, hi]
  · simp [h6]

theorem orig_hlt {i : ℕ} (hi : ¬ i < 3) :
    ∀ a < (childInst J k off mk B Bi).d i, a < J.d (oi J (i - 3)) :=
  fun a ha => ((orig_d hi a).1 ha).2

/-- **The representations of the layer comparison.** -/
noncomputable def rhoC (hk : k < 3) (hbox : mk + off ≤ J.d k) {l : ℕ} (hmode : Mode J k off mk l)
    (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p))
    (htri : TriK J k B Bi hinv ρ l) (i : ℕ) :
    G →* Matrix (Fin ((childInst J k off mk B Bi).d i)) (Fin ((childInst J k off mk B Bi).d i))
      (ZMod p) :=
  if hi : i < 3 then
    blkHom (rho1 J k B Bi hinv ρ i) (· + coff k off i) (box_hlt hk hbox hi)
      (fun a _ b _ h => by omega) (box_hφ hk hbox hmode hinv htri hi)
  else
    blkHom (ρ (oi J (i - 3))) (fun a => a) (orig_hlt hi) (fun a _ b _ h => h)
      (fun _ _ a ha _ _ c hc _ => ⟨c, (orig_d hi c).2 ⟨((orig_d hi a).1 ha).1, hc⟩, rfl⟩)

theorem rhoC_lt (hk : k < 3) (hbox : mk + off ≤ J.d k) {l : ℕ} (hmode : Mode J k off mk l)
    (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p))
    (htri : TriK J k B Bi hinv ρ l) {i : ℕ} (hi : i < 3) (g : G) :
    rhoC hk hbox hmode hinv ρ htri i g =
      compF (rho1 J k B Bi hinv ρ i g) ((childInst J k off mk B Bi).d i) (· + coff k off i) := by
  simp [rhoC, hi, blkHom_apply]

theorem rhoC_ge (hk : k < 3) (hbox : mk + off ≤ J.d k) {l : ℕ} (hmode : Mode J k off mk l)
    (hinv : (Mt[J.d k] B) * (Mt[J.d k] Bi) = 1)
    (ρ : (i : ℕ) → G →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p))
    (htri : TriK J k B Bi hinv ρ l) {i : ℕ} (hi : ¬ i < 3) (g : G) :
    rhoC hk hbox hmode hinv ρ htri i g =
      compF (ρ (oi J (i - 3)) g) ((childInst J k off mk B Bi).d i) (fun a => a) := by
  simp [rhoC, hi, blkHom_apply]

end Rep

end GroupIso.W4Deep
