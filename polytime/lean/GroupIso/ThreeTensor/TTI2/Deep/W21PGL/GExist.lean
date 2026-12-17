import GroupIso.ThreeTensor.TTI2.Deep.W21PGL.GVal
import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Exist

/-!
# The patterns with at least two pairs: existence of compatible field-value systems

The existence part of `tensor:compatible-field-quotients` (proof of `tensor:compatible-field-quotients`)
for the projected operators of `tensor:projected-pairing-contractions` (proof of `tensor:projected-pairing-contractions`), in the abstract setting of `TTI2/Deep/W18Paired/TupMath.lean`: if every triple of
admissible marks has a field quotient whose kernel annihilates at least `need > a/2` dimensions,
every mark `ξ` has an admissible mark `(ξ, η)`, and `6 dim U_v < need` for every admissible
mark `v`, then there is a compatible field-value system of the projected operators
(`W20PNoFail.PSys`) whose values are `F_p`-linear in `ξ`.

* `opT`, `dv`: the operator `X` with `X N₀ = T(ξ)` and the projected operator `P_v X P_v`;
* `rAlgP`, `EmbP`: the algebras `alg(𝕂, P_v, P_v X_v P_v : v ∈ I)` of finite sets of admissible
  marks and their ring maps with a large annihilator;
* `rank_sub_dv`: `rank (X_v - P_v X_v P_v) ≤ 2 dim U_v` (`tensor:projected-pairing-contractions`: "differ by
  operators of rank at most ...");
* `emb_pv`, `emb_dv_lin`: in every field quotient with a large annihilator, `P_v ↦ 1`
  (`tensor:projected-pairing-contractions`) and the values of the projected operators are linear in `ξ` and do not
  depend on `η` (`tensor:projected-pairing-contractions`: a nonzero image acts invertibly on the annihilator, so has
  rank at least `need`);
* `exists_embP_omega`: compatible embeddings of all these quotients into one large finite field
  `Ω` (`tensor:compatible-field-quotients`, the gluing `ThreeTensor.exists_compatible_family`);
* `exists_psys_omega`: the system with values in `Ω`;
* `exists_psys_field`: the system with values in a given finite field `K` over a given embedding
  `ε : 𝕂 → K`, as soon as `K` receives field quotients of algebras containing the projected
  operators of admissible marks of the unit vectors (`tensor:compatible-field-quotients`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W21PGL

open Matrix Module
open GroupIso.W16Jz (commSub)
open GroupIso.W17Bal (Ten con Setting QPass rank_add_le' rank_sub_le' con_add_left con_smul_left)
open GroupIso.W18Paired (exists_op op_cancel)
open GroupIso.W17FMaps (s1 frobK ker_eq_of_large exists_frob_of_ker)
open GroupIso.W18FMaps (exists_hom_same_ker annKer_comp_inj annKer_le_comp annKer_eq_top
  eq_zero_of_isField finrank_sub_le ringHom_zsmul')
open GroupIso.W14T23 (annKer)

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] {m a b L : ℕ}
  {D : Subgroup G} {A : G →* Matrix (Fin a) (Fin a) (ZMod p)}
  {B : G →* Matrix (Fin b) (Fin b) (ZMod p)}
  {Jl Jj : Set (Ten (ZMod p) m a b)} {N₀ : Matrix (Fin a) (Fin b) (ZMod p)} {o : Bool}

/-! ### The operators and the algebras of finite sets of marks -/

/-- **The operator `X` with `X N₀ = Z`** (`0` if there is none). -/
noncomputable def opT (N₀ : Matrix (Fin a) (Fin b) (ZMod p)) (Z : Matrix (Fin a) (Fin b) (ZMod p)) :
    Matrix (Fin a) (Fin a) (ZMod p) :=
  if h : ∃ X : Matrix (Fin a) (Fin a) (ZMod p), X * N₀ = Z then h.choose else 0

theorem opT_spec (hS : Setting D A B N₀) (Z : Matrix (Fin a) (Fin b) (ZMod p)) :
    opT N₀ Z * N₀ = Z := by
  have h : ∃ X : Matrix (Fin a) (Fin a) (ZMod p), X * N₀ = Z := exists_op hS Z
  unfold opT
  split_ifs
  exact h.choose_spec

theorem opT_eq (hS : Setting D A B N₀) {X : Matrix (Fin a) (Fin a) (ZMod p)}
    {Z : Matrix (Fin a) (Fin b) (ZMod p)} (hX : X * N₀ = Z) : opT N₀ Z = X :=
  op_cancel hS (by rw [opT_spec hS, hX])

/-- **The projected operator** `P_v X P_v` of a mark, `X N₀ = T(ξ)`. -/
noncomputable def dv (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) (ZMod p)) (Jl Jj : Set (Ten (ZMod p) m a b)) (N₀ : Matrix (Fin a) (Fin b) (ZMod p))
    (T : Ten (ZMod p) m a b) (v : MG (ZMod p) m a) : Matrix (Fin a) (Fin a) (ZMod p) :=
  pvG D A Jl Jj N₀ v * opT N₀ (con T v.1) * pvG D A Jl Jj N₀ v

/-- The generators other than `𝕂` of the algebra of a finite set of marks. -/
def pSetI (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) (ZMod p)) (Jl Jj : Set (Ten (ZMod p) m a b)) (N₀ : Matrix (Fin a) (Fin b) (ZMod p))
    (T : Ten (ZMod p) m a b) (I : Finset (MG (ZMod p) m a)) : Set (Matrix (Fin a) (Fin a) (ZMod p)) :=
  {M | ∃ v ∈ I, M = pvG D A Jl Jj N₀ v ∨ M = dv D A Jl Jj N₀ T v}

/-- **The algebra `alg(𝕂, P_v, P_v X_v P_v : v ∈ I)`** of a finite set of marks. -/
def rAlgP (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) (ZMod p))
    (Jl Jj : Set (Ten (ZMod p) m a b)) (N₀ : Matrix (Fin a) (Fin b) (ZMod p))
    (T : Ten (ZMod p) m a b) (I : Finset (MG (ZMod p) m a)) :
    Subalgebra (ZMod p) (Matrix (Fin a) (Fin a) (ZMod p)) :=
  Algebra.adjoin (ZMod p)
    ((commSub D A : Set (Matrix (Fin a) (Fin a) (ZMod p))) ∪ pSetI D A Jl Jj N₀ T I)

/-- The ring maps of `rAlgP I` to `Ω` whose kernel annihilates at least `need` dimensions. -/
def EmbP (D : Subgroup G) (A : G →* Matrix (Fin a) (Fin a) (ZMod p))
    (Jl Jj : Set (Ten (ZMod p) m a b)) (N₀ : Matrix (Fin a) (Fin b) (ZMod p))
    (T : Ten (ZMod p) m a b) (need : ℕ) (Ω : Type) [Ring Ω] (I : Finset (MG (ZMod p) m a)) : Type :=
  {f : rAlgP D A Jl Jj N₀ T I →+* Ω //
    need ≤ finrank (ZMod p) (annKer (rAlgP D A Jl Jj N₀ T I) f)}

section Alg

variable {T : Ten (ZMod p) m a b}

theorem rAlgP_mono {I J : Finset (MG (ZMod p) m a)} (h : I ⊆ J) :
    rAlgP D A Jl Jj N₀ T I ≤ rAlgP D A Jl Jj N₀ T J := by
  refine Algebra.adjoin_mono (Set.union_subset_union_right _ ?_)
  rintro M ⟨v, hv, hM⟩
  exact ⟨v, h hv, hM⟩

theorem comm_le_rAlgP (I : Finset (MG (ZMod p) m a)) : commSub D A ≤ rAlgP D A Jl Jj N₀ T I :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem pvG_mem_rAlgP {I : Finset (MG (ZMod p) m a)} {v : MG (ZMod p) m a} (hv : v ∈ I) :
    pvG D A Jl Jj N₀ v ∈ rAlgP D A Jl Jj N₀ T I :=
  Algebra.subset_adjoin (Or.inr ⟨v, hv, Or.inl rfl⟩)

theorem dv_mem_rAlgP {I : Finset (MG (ZMod p) m a)} {v : MG (ZMod p) m a} (hv : v ∈ I) :
    dv D A Jl Jj N₀ T v ∈ rAlgP D A Jl Jj N₀ T I :=
  Algebra.subset_adjoin (Or.inr ⟨v, hv, Or.inr rfl⟩)

theorem rAlgP_empty : rAlgP D A Jl Jj N₀ T ∅ = commSub D A := by
  have h : pSetI D A Jl Jj N₀ T (∅ : Finset (MG (ZMod p) m a)) = ∅ := by
    ext M; simp [pSetI]
  rw [rAlgP, h, Set.union_empty, Algebra.adjoin_eq]

/-- **The projected tuple algebra is the algebra of the set of its marks.** -/
theorem tAlgG_eq_rAlgP (hS : Setting D A B N₀) (V : Fin 3 → MG (ZMod p) m a) :
    tAlgG D A Jl Jj N₀ T V = rAlgP D A Jl Jj N₀ T (Finset.univ.image V) := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro M (hM | ⟨k, rfl⟩ | ⟨k, X, hX, rfl⟩)
    · exact comm_le_rAlgP _ hM
    · exact pvG_mem_rAlgP (Finset.mem_image_of_mem V (Finset.mem_univ k))
    · have e : X = opT N₀ (con T (V k).1) := (opT_eq hS hX).symm
      subst e
      exact dv_mem_rAlgP (Finset.mem_image_of_mem V (Finset.mem_univ k))
  · refine Algebra.adjoin_le ?_
    rintro M (hM | ⟨v, hv, hM | hM⟩)
    · exact comm_mem hM
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      rw [hM]; exact pvG_mem k
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      rw [hM]; exact d_mem k (opT_spec hS _)

end Alg

/-! ### Ranks and values -/

section Vals

variable {T : Ten (ZMod p) m a b}

theorem rank_smul_le {n : ℕ} (c : ZMod p) (M : Matrix (Fin n) (Fin n) (ZMod p)) :
    (c • M).rank ≤ M.rank := by
  rw [show c • M = (c • (1 : Matrix (Fin n) (Fin n) (ZMod p))) * M by
    rw [Matrix.smul_mul, Matrix.one_mul]]
  exact Matrix.rank_mul_le_right _ _

/-- `rank (1 - P_v) ≤ dim U_v`. -/
theorem rank_one_sub_pv {v : MG (ZMod p) m a} (hv : AdmG o D A Jl Jj N₀ v) :
    (1 - pvG D A Jl Jj N₀ v).rank ≤ finrank (ZMod p) (UvG D A Jl v) := by
  have := rank_one_sub_le (isProj_pvG hv) 1
  rwa [Matrix.one_mul] at this

/-- **`rank (X - P_v X P_v) ≤ 2 dim U_v`.** -/
theorem rank_sub_pxp {v : MG (ZMod p) m a} (hv : AdmG o D A Jl Jj N₀ v)
    (X : Matrix (Fin a) (Fin a) (ZMod p)) :
    (X - pvG D A Jl Jj N₀ v * X * pvG D A Jl Jj N₀ v).rank ≤ 2 * finrank (ZMod p) (UvG D A Jl v) := by
  set P := pvG D A Jl Jj N₀ v
  have e : X - P * X * P = X * (1 - P) + (1 - P) * (X * P) := by noncomm_ring
  rw [e]
  have h1 := rank_add_le' (X * (1 - P)) ((1 - P) * (X * P))
  have h2 : (X * (1 - P)).rank ≤ finrank (ZMod p) (UvG D A Jl v) := rank_one_sub_le (isProj_pvG hv) X
  have h3 := Matrix.rank_mul_le_left (1 - P) (X * P)
  have h4 : (1 - P).rank ≤ finrank (ZMod p) (UvG D A Jl v) := rank_one_sub_pv hv
  omega

/-- A field quotient with a large annihilator kills the elements of small rank. -/
theorem emb_eq_zero_of_rank {n : ℕ} {Bs : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
    {Ω : Type*} [Field Ω] [Finite Ω] (f : Bs →+* Ω) {need : ℕ}
    (hn : need ≤ finrank (ZMod p) (annKer Bs f)) (z : Bs)
    (hz : (z : Matrix (Fin n) (Fin n) (ZMod p)).rank < need) : f z = 0 := by
  by_contra h
  have := rank_ge_of_ne f hn z h
  omega

/-- **`P_v ↦ 1`** in a field quotient with a large annihilator (`tensor:projected-pairing-contractions`). -/
theorem emb_pv {Bs : Subalgebra (ZMod p) (Matrix (Fin a) (Fin a) (ZMod p))}
    {Ω : Type*} [Field Ω] [Finite Ω] (f : Bs →+* Ω) {need : ℕ}
    (hn : need ≤ finrank (ZMod p) (annKer Bs f)) {v : MG (ZMod p) m a}
    (hv : AdmG o D A Jl Jj N₀ v) (hu : finrank (ZMod p) (UvG D A Jl v) < need) (x : Bs)
    (hx : (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ v) : f x = 1 := by
  have hidem : x * x = x := Subtype.ext (by
    rw [Subalgebra.coe_mul, hx]; exact pp_idem hv)
  have h2 : f x * f x = f x := by rw [← map_mul, hidem]
  have h2' : f x * (f x - 1) = 0 := by rw [mul_sub, mul_one, h2, sub_self]
  rcases mul_eq_zero.1 h2' with h0 | h1
  · exfalso
    have h3 : f (1 - x) = 1 := by rw [map_sub, map_one, h0, sub_zero]
    have h4 := emb_eq_zero_of_rank f hn (1 - x) (by
      rw [Subalgebra.coe_sub, Subalgebra.coe_one, hx]
      exact lt_of_le_of_lt (rank_one_sub_pv hv) hu)
    rw [h3] at h4
    exact one_ne_zero h4
  · exact (sub_eq_zero.1 h1)

/-- **The values of the projected operators are linear** (`tensor:projected-pairing-contractions`): if
`ξ_w = c₁ ξ_u + c₂ ξ_v` for admissible marks `u, v, w` with `6 dim U < need`, the value of
`P_w X_w P_w` is `c₁` times that of `P_u X_u P_u` plus `c₂` times that of `P_v X_v P_v` in every
field quotient with a large annihilator of an algebra containing them. -/
theorem emb_dv_lin (hS : Setting D A B N₀) {need : ℕ}
    {Bs : Subalgebra (ZMod p) (Matrix (Fin a) (Fin a) (ZMod p))}
    {Ω : Type*} [Field Ω] [Finite Ω] [Algebra (ZMod p) Ω] (f : Bs →+* Ω)
    (hn : need ≤ finrank (ZMod p) (annKer Bs f)) {u v w : MG (ZMod p) m a}
    (hu : AdmG o D A Jl Jj N₀ u) (hv : AdmG o D A Jl Jj N₀ v) (hw : AdmG o D A Jl Jj N₀ w)
    (hu6 : 6 * finrank (ZMod p) (UvG D A Jl u) < need) (hv6 : 6 * finrank (ZMod p) (UvG D A Jl v) < need)
    (hw6 : 6 * finrank (ZMod p) (UvG D A Jl w) < need) (c₁ c₂ : ZMod p)
    (hlin : w.1 = c₁ • u.1 + c₂ • v.1)
    (xu xv xw : Bs) (hxu : (xu : Matrix (Fin a) (Fin a) (ZMod p)) = dv D A Jl Jj N₀ T u)
    (hxv : (xv : Matrix (Fin a) (Fin a) (ZMod p)) = dv D A Jl Jj N₀ T v)
    (hxw : (xw : Matrix (Fin a) (Fin a) (ZMod p)) = dv D A Jl Jj N₀ T w) :
    f xw = c₁ • f xu + c₂ • f xv := by
  set Xu := opT N₀ (con T u.1)
  set Xv := opT N₀ (con T v.1)
  set Xw := opT N₀ (con T w.1)
  have hX : Xw = c₁ • Xu + c₂ • Xv := by
    refine opT_eq hS ?_
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, opT_spec hS, opT_spec hS, hlin,
      con_add_left, con_smul_left, con_smul_left]
  have hz := emb_eq_zero_of_rank f hn (xw - c₁ • xu - c₂ • xv) (by
    have e : ((xw - c₁ • xu - c₂ • xv : Bs) : Matrix (Fin a) (Fin a) (ZMod p)) =
        -(Xw - dv D A Jl Jj N₀ T w) + c₁ • (Xu - dv D A Jl Jj N₀ T u) +
          c₂ • (Xv - dv D A Jl Jj N₀ T v) := by
      rw [Subalgebra.coe_sub, Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_smul, hxu,
        hxv, hxw, hX]
      simp only [smul_sub]
      abel
    rw [e]
    have h1 := rank_add_le' (-(Xw - dv D A Jl Jj N₀ T w) + c₁ • (Xu - dv D A Jl Jj N₀ T u))
      (c₂ • (Xv - dv D A Jl Jj N₀ T v))
    have h2 := rank_add_le' (-(Xw - dv D A Jl Jj N₀ T w)) (c₁ • (Xu - dv D A Jl Jj N₀ T u))
    have h3 : (-(Xw - dv D A Jl Jj N₀ T w)).rank = (Xw - dv D A Jl Jj N₀ T w).rank := by
      rw [show -(Xw - dv D A Jl Jj N₀ T w) = (-1 : ZMod p) • (Xw - dv D A Jl Jj N₀ T w) by simp]
      refine le_antisymm (rank_smul_le _ _) ?_
      have := rank_smul_le (-1 : ZMod p) ((-1 : ZMod p) • (Xw - dv D A Jl Jj N₀ T w))
      rwa [smul_smul, neg_one_mul, neg_neg, one_smul] at this
    have h4 := rank_smul_le c₁ (Xu - dv D A Jl Jj N₀ T u)
    have h5 := rank_smul_le c₂ (Xv - dv D A Jl Jj N₀ T v)
    have h6 : (Xw - dv D A Jl Jj N₀ T w).rank ≤ 2 * finrank (ZMod p) (UvG D A Jl w) := rank_sub_pxp hw Xw
    have h7 : (Xu - dv D A Jl Jj N₀ T u).rank ≤ 2 * finrank (ZMod p) (UvG D A Jl u) := rank_sub_pxp hu Xu
    have h8 : (Xv - dv D A Jl Jj N₀ T v).rank ≤ 2 * finrank (ZMod p) (UvG D A Jl v) := rank_sub_pxp hv Xv
    omega)
  rw [map_sub, map_sub, ringHom_zsmul', ringHom_zsmul'] at hz
  rw [← sub_eq_zero, ← sub_sub]
  exact hz

end Vals

/-! ### Compatible embeddings into one large finite field -/

section Glue

variable {T : Ten (ZMod p) m a b} {need : ℕ}

instance (Ω : Type) [Field Ω] [Algebra (ZMod p) Ω] (I : Finset (MG (ZMod p) m a)) :
    MulAction (Ω ≃ₐ[ZMod p] Ω) (EmbP D A Jl Jj N₀ T need Ω I) where
  smul g f := ⟨g.toRingEquiv.toRingHom.comp f.1, by
    rw [annKer_comp_inj _ _ g.injective]; exact f.2⟩
  one_smul _ := Subtype.ext (RingHom.ext fun _ => rfl)
  mul_smul _ _ _ := Subtype.ext (RingHom.ext fun _ => rfl)

open _root_.Classical in
/-- **Compatible embeddings of the field quotients of the algebras of all sets of at most three
admissible marks into one finite field `Ω`** (`tensor:compatible-field-quotients`), when every triple of
admissible marks passes and `Ω` has degree divisible by every positive integer up to `a²`. -/
theorem exists_embP_omega (hS : Setting D A B N₀) (hc : a < 2 * need) (hcn : need ≤ a)
    (hFd : IsField (commSub D A))
    (hpass : ∀ V, AdmVG o D A Jl Jj N₀ V → QPass need (tAlgG D A Jl Jj N₀ T V))
    {Ω : Type} [Field Ω] [Finite Ω] [Algebra (ZMod p) Ω]
    (hdvd : ∀ k, 0 < k → k ≤ a * a → k ∣ finrank (ZMod p) Ω) :
    ∃ ψ : ∀ I : Finset (MG (ZMod p) m a), I ⊆ Finset.univ.filter (AdmG o D A Jl Jj N₀) →
        I.card ≤ 3 → EmbP D A Jl Jj N₀ T need Ω I,
      ∀ I J (hIJ : I ⊆ J) (hJ : J ⊆ Finset.univ.filter (AdmG o D A Jl Jj N₀)) (hJc : J.card ≤ 3)
        (x : Matrix (Fin a) (Fin a) (ZMod p)) (hx : x ∈ rAlgP D A Jl Jj N₀ T I)
        (hx' : x ∈ rAlgP D A Jl Jj N₀ T J),
        (ψ I (hIJ.trans hJ) ((Finset.card_le_card hIJ).trans hJc)).1 ⟨x, hx⟩ =
          (ψ J hJ hJc).1 ⟨x, hx'⟩ := by
  set τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) Ω
  let C : ∀ I J, EmbP D A Jl Jj N₀ T need Ω I → EmbP D A Jl Jj N₀ T need Ω J → Prop :=
    fun I J f g => ∀ x (hx : x ∈ rAlgP D A Jl Jj N₀ T I) (hx' : x ∈ rAlgP D A Jl Jj N₀ T J),
      f.1 ⟨x, hx⟩ = g.1 ⟨x, hx'⟩
  refine ThreeTensor.exists_compatible_family (Finset.univ.filter (AdmG o D A Jl Jj N₀)) τ
    (EmbP D A Jl Jj N₀ T need Ω) C ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro I J f g z h x hx hx'
    show τ ^ z • f.1 ⟨x, hx⟩ = τ ^ z • g.1 ⟨x, hx'⟩
    rw [h x hx hx']
  · intro I J T' f g h hIJ h1 h2 x hx hx'
    exact (h1 x hx (rAlgP_mono hIJ hx)).trans (h2 x _ hx')
  · intro I J hIJ _ _ g
    refine ⟨⟨g.1.comp (Subalgebra.inclusion (rAlgP_mono hIJ)).toRingHom,
      le_trans g.2 (Submodule.finrank_mono (annKer_le_comp _ _))⟩, fun x hx hx' => rfl⟩
  · intro I _ _ f g
    obtain ⟨e, he⟩ := exists_frob_of_ker (p := p) f.1 g.1
      (fun x hx => ker_eq_of_large f.1 g.1 hc f.2 g.2 x hx)
    refine ⟨e, Subtype.ext (RingHom.ext fun x => ?_)⟩
    rw [he x, zpow_natCast]
    rfl
  · intro I hI hIc
    rcases I.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
    · have heq : rAlgP D A Jl Jj N₀ T ∅ = commSub D A := rAlgP_empty
      let _ : Field (commSub D A) := hFd.toField
      have hf : 0 < finrank (ZMod p) (commSub D A) := by
        have : Module.Finite (ZMod p) (commSub D A) := Module.Finite.of_finite
        exact Module.finrank_pos
      obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := commSub D A)
        (L := Ω) (hdvd _ hf (finrank_sub_le (commSub D A)))
      let f : rAlgP D A Jl Jj N₀ T ∅ →+* Ω :=
        ι.toRingHom.comp (Subalgebra.equivOfEq _ _ heq).toRingEquiv.toRingHom
      refine ⟨⟨f, ?_⟩⟩
      rw [annKer_eq_top f fun x hx => ?_, finrank_top, Module.finrank_fin_fun]
      · exact hcn
      · have h1 : (Subalgebra.equivOfEq _ _ heq) x = 0 :=
          (map_eq_zero_iff _ ι.toRingHom.injective).1 hx
        exact (map_eq_zero_iff _ (Subalgebra.equivOfEq _ _ heq).injective).1 h1
    · -- list the marks of `I` as a triple
      let V : Fin 3 → MG (ZMod p) m a := fun k => I.toList.getD k v0
      have hlen : I.toList.length = I.card := Finset.length_toList I
      have hVI : ∀ k, V k ∈ I := by
        intro k
        by_cases hk : (k : ℕ) < I.toList.length
        · show I.toList.getD k v0 ∈ I
          rw [List.getD_eq_getElem _ _ hk, ← Finset.mem_toList]
          exact List.getElem_mem _
        · show I.toList.getD k v0 ∈ I
          rw [List.getD_eq_default _ _ (by omega)]
          exact hv0
      have himg : Finset.univ.image V = I := by
        apply Finset.Subset.antisymm
        · intro v hv
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
          exact hVI k
        · intro v hv
          obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hv)
          have hk3 : k < 3 := by rw [hlen] at hk; omega
          refine Finset.mem_image.2 ⟨⟨k, hk3⟩, Finset.mem_univ _, ?_⟩
          show I.toList.getD k v0 = v
          rw [List.getD_eq_getElem _ _ hk, hkv]
      have hV : AdmVG o D A Jl Jj N₀ V := fun k => (Finset.mem_filter.1 (hI (hVI k))).2
      have heq : tAlgG D A Jl Jj N₀ T V = rAlgP D A Jl Jj N₀ T I := by
        rw [tAlgG_eq_rAlgP hS V, himg]
      obtain ⟨L', _, φ, hφ⟩ := hpass V hV
      let φ' : rAlgP D A Jl Jj N₀ T I →+* L' :=
        φ.comp (Subalgebra.equivOfEq _ _ heq.symm).toRingEquiv.toRingHom
      have hφ' : need ≤ finrank (ZMod p) (annKer (rAlgP D A Jl Jj N₀ T I) φ') :=
        le_trans hφ (Submodule.finrank_mono fun u hu x hx => hu ⟨x.1, by rw [heq]; exact x.2⟩ hx)
      obtain ⟨χ, hχ⟩ := exists_hom_same_ker (finrank_sub_le (rAlgP D A Jl Jj N₀ T I)) φ' hdvd
      have hann : annKer (rAlgP D A Jl Jj N₀ T I) φ' = annKer (rAlgP D A Jl Jj N₀ T I) χ := by
        ext u
        exact ⟨fun hu x hx => hu x ((hχ x).1 hx), fun hu x hx => hu x ((hχ x).2 hx)⟩
      exact ⟨⟨χ, hann ▸ hφ'⟩⟩
  · intro I J f f' g hIJ _ _ h h'
    exact Subtype.ext (RingHom.ext fun ⟨x, hx⟩ =>
      (h x hx (rAlgP_mono hIJ hx)).trans (h' x hx _).symm)
  · intro I f x hx hx'
    rfl
  · intro I _ _ hIn h h' hloc
    obtain ⟨v0, hv0⟩ := hIn
    refine Subtype.ext (RingHom.ext fun ⟨x, hx⟩ => ?_)
    have hFd' : ∀ y (hy : y ∈ commSub D A) (hy' : y ∈ rAlgP D A Jl Jj N₀ T I),
        h.1 ⟨y, hy'⟩ = h'.1 ⟨y, hy'⟩ := by
      intro y hy hy'
      obtain ⟨z, hz1, hz2⟩ := hloc v0 hv0
      exact (hz1 y (comm_le_rAlgP _ hy) hy').symm.trans (hz2 y (comm_le_rAlgP _ hy) hy')
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨w, hw, hy⟩
      · exact hFd' y hy _
      · obtain ⟨z, hz1, hz2⟩ := hloc w hw
        have hmem : y ∈ rAlgP D A Jl Jj N₀ T {w} := by
          rcases hy with rfl | rfl
          · exact pvG_mem_rAlgP (Finset.mem_singleton_self w)
          · exact dv_mem_rAlgP (Finset.mem_singleton_self w)
        exact (hz1 _ hmem _).symm.trans (hz2 _ hmem _)
    | algebraMap r => exact hFd' _ ((commSub D A).algebraMap_mem r) _
    | add y z hy hz ihy ihz =>
      have e : (⟨y + z, Subalgebra.add_mem _ hy hz⟩ : rAlgP D A Jl Jj N₀ T I) =
        ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add, map_add, ihy, ihz]
    | mul y z hy hz ihy ihz =>
      have e : (⟨y * z, Subalgebra.mul_mem _ hy hz⟩ : rAlgP D A Jl Jj N₀ T I) =
        ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul, map_mul, ihy, ihz]

end Glue

/-! ### The system with values in a large finite field -/

section SysOmega

variable {T : Ten (ZMod p) m a b} {need : ℕ}

open _root_.Classical in
/-- **A compatible field-value system of the projected operators with values in a finite field
`Ω`** (`tensor:compatible-field-quotients`, `tensor:projected-pairing-contractions`): an embedding `ε₀ : 𝕂 → Ω`, an `F_p`-linear map `λ`
and, for every triple `V` of admissible marks, a ring map `ψ_V` on its projected algebra extending
`ε₀`, with `ψ_V(P_v) = 1`, `ψ_V(P_v X_v P_v) = λ(ξ_v)` and a kernel annihilating at least `need`
dimensions. -/
theorem exists_psys_omega (hS : Setting D A B N₀) (hc : a < 2 * need) (hcn : need ≤ a)
    (hFd : IsField (commSub D A))
    (hpass : ∀ V, AdmVG o D A Jl Jj N₀ V → QPass need (tAlgG D A Jl Jj N₀ T V))
    (hmk : ∀ ξ : Fin m → ZMod p, ∃ η, AdmG o D A Jl Jj N₀ (ξ, η))
    (hu6 : ∀ v, AdmG o D A Jl Jj N₀ v → 6 * finrank (ZMod p) (UvG D A Jl v) < need)
    {Ω : Type} [Field Ω] [Finite Ω] [Algebra (ZMod p) Ω]
    (hdvd : ∀ k, 0 < k → k ≤ a * a → k ∣ finrank (ZMod p) Ω) :
    ∃ (ε₀ : commSub D A →+* Ω) (lam : (Fin m → ZMod p) → Ω),
      (∀ u v, lam (u + v) = lam u + lam v) ∧ (∀ (c : ZMod p) v, lam (c • v) = c • lam v) ∧
      ∀ V, AdmVG o D A Jl Jj N₀ V → ∃ ψ : tAlgG D A Jl Jj N₀ T V →+* Ω,
        (∀ (x : tAlgG D A Jl Jj N₀ T V)
          (hx : (x : Matrix (Fin a) (Fin a) (ZMod p)) ∈ commSub D A), ψ x = ε₀ ⟨x, hx⟩) ∧
        (∀ (x : tAlgG D A Jl Jj N₀ T V) (k : Fin 3),
          (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V k) → ψ x = 1) ∧
        (∀ (x : tAlgG D A Jl Jj N₀ T V) (k : Fin 3),
          (x : Matrix (Fin a) (Fin a) (ZMod p)) = dv D A Jl Jj N₀ T (V k) → ψ x = lam (V k).1) ∧
        need ≤ finrank (ZMod p) (annKer (tAlgG D A Jl Jj N₀ T V) ψ) := by
  obtain ⟨ψ, hψ⟩ := exists_embP_omega hS hc hcn hFd hpass hdvd
  have hmem : ∀ {v}, AdmG o D A Jl Jj N₀ v → v ∈ Finset.univ.filter (AdmG o D A Jl Jj N₀) :=
    fun hv => Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩
  have hadm : ∀ {v}, v ∈ Finset.univ.filter (AdmG o D A Jl Jj N₀) → AdmG o D A Jl Jj N₀ v :=
    fun hv => (Finset.mem_filter.1 hv).2
  -- the chosen marks
  let μ : (Fin m → ZMod p) → MG (ZMod p) m a := fun ξ => (ξ, (hmk ξ).choose)
  have hμ : ∀ ξ, AdmG o D A Jl Jj N₀ (μ ξ) := fun ξ => (hmk ξ).choose_spec
  have hs : ∀ {v}, AdmG o D A Jl Jj N₀ v →
      ({v} : Finset (MG (ZMod p) m a)) ⊆ Finset.univ.filter (AdmG o D A Jl Jj N₀) :=
    fun hv => Finset.singleton_subset_iff.2 (hmem hv)
  have hsc : ∀ v, ({v} : Finset (MG (ZMod p) m a)).card ≤ 3 := fun v => by simp
  have he : (∅ : Finset (MG (ZMod p) m a)) ⊆ Finset.univ.filter (AdmG o D A Jl Jj N₀) :=
    Finset.empty_subset _
  have hec : (∅ : Finset (MG (ZMod p) m a)).card ≤ 3 := by simp
  let ε₀ : commSub D A →+* Ω :=
    (ψ ∅ he hec).1.comp (Subalgebra.inclusion (comm_le_rAlgP (T := T) (Jl := Jl) (Jj := Jj)
      (N₀ := N₀) ∅)).toRingHom
  let lam : (Fin m → ZMod p) → Ω := fun ξ =>
    (ψ {μ ξ} (hs (hμ ξ)) (hsc _)).1
      ⟨dv D A Jl Jj N₀ T (μ ξ), dv_mem_rAlgP (Finset.mem_singleton_self _)⟩
  have hu' : ∀ v, AdmG o D A Jl Jj N₀ v → finrank (ZMod p) (UvG D A Jl v) < need := fun v hv => by
    have := hu6 v hv; omega
  -- the value of a projected operator in any admissible set
  have key : ∀ J (hJ : J ⊆ Finset.univ.filter (AdmG o D A Jl Jj N₀)) (hJc : J.card ≤ 3) v
      (hv : v ∈ J), (ψ J hJ hJc).1 ⟨dv D A Jl Jj N₀ T v, dv_mem_rAlgP hv⟩ = lam v.1 := by
    intro J hJ hJc v hv
    have hva := hadm (hJ hv)
    set J2 : Finset (MG (ZMod p) m a) := {v, μ v.1}
    have hJ2 : J2 ⊆ Finset.univ.filter (AdmG o D A Jl Jj N₀) :=
      Finset.insert_subset_iff.2 ⟨hmem hva, hs (hμ v.1)⟩
    have hJ2c : J2.card ≤ 3 := Finset.card_le_two.trans (by norm_num)
    have hv2 : v ∈ J2 := Finset.mem_insert_self _ _
    have hm2 : μ v.1 ∈ J2 := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have e1 := emb_dv_lin (T := T) hS (ψ J2 hJ2 hJ2c).1 (ψ J2 hJ2 hJ2c).2 (hμ v.1) (hμ v.1) hva
      (hu6 _ (hμ v.1)) (hu6 _ (hμ v.1)) (hu6 _ hva) 1 0 (by simp [μ])
      ⟨_, dv_mem_rAlgP hm2⟩ ⟨_, dv_mem_rAlgP hm2⟩ ⟨_, dv_mem_rAlgP hv2⟩ rfl rfl rfl
    rw [one_smul, zero_smul, add_zero] at e1
    have e2 := hψ {v} J2 (Finset.singleton_subset_iff.2 hv2) hJ2 hJ2c _
      (dv_mem_rAlgP (Finset.mem_singleton_self v)) (dv_mem_rAlgP hv2)
    have e3 := hψ {v} J (Finset.singleton_subset_iff.2 hv) hJ hJc _
      (dv_mem_rAlgP (Finset.mem_singleton_self v)) (dv_mem_rAlgP hv)
    have e4 := hψ {μ v.1} J2 (Finset.singleton_subset_iff.2 hm2) hJ2 hJ2c _
      (dv_mem_rAlgP (Finset.mem_singleton_self _)) (dv_mem_rAlgP hm2)
    show _ = (ψ {μ v.1} (hs (hμ v.1)) (hsc _)).1 ⟨_, _⟩
    rw [← e3, e2, e1, ← e4]
  refine ⟨ε₀, lam, fun u v => ?_, fun c v => ?_, fun V hV => ?_⟩
  · set J3 : Finset (MG (ZMod p) m a) := {μ u, μ v, μ (u + v)}
    have hJ3 : J3 ⊆ Finset.univ.filter (AdmG o D A Jl Jj N₀) :=
      Finset.insert_subset_iff.2 ⟨hmem (hμ u), Finset.insert_subset_iff.2 ⟨hmem (hμ v),
        hs (hμ (u + v))⟩⟩
    have hJ3c : J3.card ≤ 3 := Finset.card_le_three
    have h1 : μ u ∈ J3 := Finset.mem_insert_self _ _
    have h2 : μ v ∈ J3 := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have h3 : μ (u + v) ∈ J3 :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have e := emb_dv_lin (T := T) hS (ψ J3 hJ3 hJ3c).1 (ψ J3 hJ3 hJ3c).2 (hμ u) (hμ v)
      (hμ (u + v)) (hu6 _ (hμ u)) (hu6 _ (hμ v)) (hu6 _ (hμ (u + v))) 1 1 (by simp [μ])
      ⟨_, dv_mem_rAlgP h1⟩ ⟨_, dv_mem_rAlgP h2⟩ ⟨_, dv_mem_rAlgP h3⟩ rfl rfl rfl
    rw [one_smul, one_smul, key J3 hJ3 hJ3c _ h1, key J3 hJ3 hJ3c _ h2,
      key J3 hJ3 hJ3c _ h3] at e
    exact e
  · set J2 : Finset (MG (ZMod p) m a) := {μ v, μ (c • v)}
    have hJ2 : J2 ⊆ Finset.univ.filter (AdmG o D A Jl Jj N₀) :=
      Finset.insert_subset_iff.2 ⟨hmem (hμ v), hs (hμ (c • v))⟩
    have hJ2c : J2.card ≤ 3 := Finset.card_le_two.trans (by norm_num)
    have h1 : μ v ∈ J2 := Finset.mem_insert_self _ _
    have h2 : μ (c • v) ∈ J2 := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have e := emb_dv_lin (T := T) hS (ψ J2 hJ2 hJ2c).1 (ψ J2 hJ2 hJ2c).2 (hμ v) (hμ v)
      (hμ (c • v)) (hu6 _ (hμ v)) (hu6 _ (hμ v)) (hu6 _ (hμ (c • v))) c 0 (by simp [μ])
      ⟨_, dv_mem_rAlgP h1⟩ ⟨_, dv_mem_rAlgP h1⟩ ⟨_, dv_mem_rAlgP h2⟩ rfl rfl rfl
    rw [zero_smul, add_zero, key J2 hJ2 hJ2c _ h1, key J2 hJ2 hJ2c _ h2] at e
    exact e
  · -- the map of a triple
    set IS : Finset (MG (ZMod p) m a) := Finset.univ.image V
    have hIS : IS ⊆ Finset.univ.filter (AdmG o D A Jl Jj N₀) := by
      intro v hv
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
      exact hmem (hV k)
    have hISc : IS.card ≤ 3 :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hVk : ∀ k, V k ∈ IS := fun k => Finset.mem_image_of_mem V (Finset.mem_univ k)
    have hle : tAlgG D A Jl Jj N₀ T V ≤ rAlgP D A Jl Jj N₀ T IS := le_of_eq (tAlgG_eq_rAlgP hS V)
    refine ⟨(ψ IS hIS hISc).1.comp (Subalgebra.inclusion hle).toRingHom, fun x hx => ?_,
      fun x k hx => ?_, fun x k hx => ?_, ?_⟩
    · exact (hψ ∅ IS (Finset.empty_subset _) hIS hISc x.1 (comm_le_rAlgP ∅ hx) (hle x.2)).symm
    · exact emb_pv (ψ IS hIS hISc).1 (ψ IS hIS hISc).2 (hV k) (hu' _ (hV k)) _ hx
    · have e : (Subalgebra.inclusion hle x : rAlgP D A Jl Jj N₀ T IS) =
          ⟨dv D A Jl Jj N₀ T (V k), dv_mem_rAlgP (hVk k)⟩ := Subtype.ext hx
      show (ψ IS hIS hISc).1 (Subalgebra.inclusion hle x) = _
      rw [e]
      exact key IS hIS hISc _ (hVk k)
    · exact le_trans (ψ IS hIS hISc).2 (Submodule.finrank_mono (annKer_le_comp _ _))

end SysOmega

/-! ### The system in a given finite field -/

section SysField

variable {T : Ten (ZMod p) m a b} {need : ℕ}

/-- **A compatible field-value system of the projected operators in a given finite field `K'`
over a given embedding `ε : 𝕂 → K'`** (`tensor:compatible-field-quotients`), when `K'` receives, for each unit
vector `eᵢ`, a field quotient with a large annihilator of an algebra contained in the singleton
algebra of an admissible mark `(eᵢ, η)` and containing its projected operator: the values of the
system of `exists_psys_omega` lie in the copy of `K'` inside `Ω` (they are generated by `ε₀(𝕂)`
and the values on the unit vectors, by linearity), and a Frobenius power matches the embeddings of
`𝕂`. -/
theorem exists_psys_fieldT (hS : Setting D A B N₀) (hc : a < 2 * need) (hcn : need ≤ a)
    (hFd : IsField (commSub D A))
    (hpass : ∀ V, AdmVG o D A Jl Jj N₀ V → QPass need (tAlgG D A Jl Jj N₀ T V))
    (hmk : ∀ ξ : Fin m → ZMod p, ∃ η, AdmG o D A Jl Jj N₀ (ξ, η))
    (hu6 : ∀ v, AdmG o D A Jl Jj N₀ v → 6 * finrank (ZMod p) (UvG D A Jl v) < need)
    {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K] (ε : commSub D A →+* K)
    (hsing : ∀ i : Fin m, ∃ v, AdmG o D A Jl Jj N₀ v ∧ v.1 = Pi.single i 1 ∧
      ∃ (B' : Subalgebra (ZMod p) (Matrix (Fin a) (Fin a) (ZMod p)))
        (_ : B' ≤ tAlgG D A Jl Jj N₀ T (s1 v)) (_ : dv D A Jl Jj N₀ T v ∈ B') (χ : B' →+* K),
        need ≤ finrank (ZMod p) (annKer B' χ)) :
    ∃ lam : (Fin m → ZMod p) → K,
      (∀ u v, lam (u + v) = lam u + lam v) ∧ (∀ (c : ZMod p) v, lam (c • v) = c • lam v) ∧
      ∀ V, AdmVG o D A Jl Jj N₀ V → ∃ ψ : tAlgG D A Jl Jj N₀ T V →+* K,
        (∀ (x : tAlgG D A Jl Jj N₀ T V)
          (hx : (x : Matrix (Fin a) (Fin a) (ZMod p)) ∈ commSub D A), ψ x = ε ⟨x, hx⟩) ∧
        (∀ (x : tAlgG D A Jl Jj N₀ T V) (k : Fin 3),
          (x : Matrix (Fin a) (Fin a) (ZMod p)) = pvG D A Jl Jj N₀ (V k) → ψ x = 1) ∧
        (∀ (x : tAlgG D A Jl Jj N₀ T V) (k : Fin 3),
          (x : Matrix (Fin a) (Fin a) (ZMod p)) = dv D A Jl Jj N₀ T (V k) → ψ x = lam (V k).1) ∧
        need ≤ finrank (ZMod p) (annKer (tAlgG D A Jl Jj N₀ T V) ψ) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  set Dk := finrank (ZMod p) K with hDdef
  have hD : 0 < Dk := Module.finrank_pos
  have hN : Dk * (a * a).factorial ≠ 0 := Nat.mul_ne_zero hD.ne' (Nat.factorial_ne_zero _)
  let Ω := GaloisField p (Dk * (a * a).factorial)
  have : Fintype Ω := Fintype.ofFinite Ω
  have hΩ : finrank (ZMod p) Ω = Dk * (a * a).factorial := GaloisField.finrank p hN
  have hdvd : ∀ k, 0 < k → k ≤ a * a → k ∣ finrank (ZMod p) Ω := fun k hk hkn => by
    rw [hΩ]; exact Dvd.dvd.mul_left (Nat.dvd_factorial hk hkn) _
  obtain ⟨ε₀, lam₀, hadd₀, hsm₀, hsys₀⟩ := exists_psys_omega (T := T) hS hc hcn hFd hpass hmk hu6
    hdvd
  choose Ψ hΨF hΨP hΨD hΨA using hsys₀
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K) (L := Ω)
    (by rw [hΩ]; exact dvd_mul_right _ _)
  have hinj : Function.Injective ι := ι.toRingHom.injective
  -- the copy of `K` in `Ω`: the elements fixed by `y ↦ y^(p^D)`
  have hcardK : Fintype.card K = p ^ Dk := (FiniteField.pow_finrank_eq_card p K).symm
  have hfixK : ∀ z : K, z ^ (p ^ Dk) = z := fun z => by rw [← hcardK]; exact FiniteField.pow_card z
  have hp1 : 1 < p ^ Dk := Nat.one_lt_pow hD.ne' (Fact.out : p.Prime).one_lt
  have hrange : ∀ y : Ω, y ^ (p ^ Dk) = y → y ∈ ι.range := by
    intro y hy
    set Tf := Finset.univ.filter fun y : Ω => y ^ (p ^ Dk) = y
    have hpoly : (Polynomial.X ^ (p ^ Dk) - Polynomial.X : Polynomial Ω) ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero hp1
    have hT : Tf ⊆ (Polynomial.X ^ (p ^ Dk) - Polynomial.X : Polynomial Ω).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly]
      simp only [Tf, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [Polynomial.IsRoot, hz]
    have hTc : Tf.card ≤ p ^ Dk :=
      (Finset.card_le_card hT).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_X_pow_sub_X hp1).le))
    have hsub : Finset.univ.image ι ⊆ Tf := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hz
      simp only [Tf, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← map_pow, hfixK]
    have hcard : (Finset.univ.image ι).card = p ^ Dk := by
      rw [Finset.card_image_of_injective _ (show Function.Injective ι from ι.toRingHom.injective),
        Finset.card_univ, hcardK]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hTc)
    have hyT : y ∈ Tf := by simp [Tf, hy]
    rw [← heq] at hyT
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hyT
    exact ⟨w, hw⟩
  set τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) Ω
  have hτ : ∀ (e : ℕ) (y : Ω), y ∈ ι.range → (τ ^ e) y ∈ ι.range := by
    intro e y hy
    refine hrange _ ?_
    obtain ⟨w, rfl⟩ := hy
    rw [← map_pow, ← map_pow, hfixK]
  -- the values on `𝕂`
  have hε₀ : ∀ x : commSub D A, ε₀ x ∈ ι.range := by
    intro x
    obtain ⟨e, he⟩ := exists_frob_of_ker (p := p) (ι.toRingHom.comp ε) ε₀ fun y hy => by
      rw [eq_zero_of_isField hFd _ y hy, map_zero]
    rw [he x]
    exact hτ e _ ⟨ε x, rfl⟩
  -- the values on the unit vectors
  have hunit : ∀ i : Fin m, lam₀ (Pi.single i 1) ∈ ι.range := by
    intro i
    obtain ⟨v, hv, hv1, B', hB, hDB, χ, hχ⟩ := hsing i
    have hV := admVG_s1 hS hv
    let Ψ' : B' →+* Ω := (Ψ (s1 v) hV).comp (Subalgebra.inclusion hB).toRingHom
    have hΨ' : need ≤ finrank (ZMod p) (annKer B' Ψ') :=
      le_trans (hΨA _ hV) (Submodule.finrank_mono (annKer_le_comp _ _))
    have hχ' : need ≤ finrank (ZMod p) (annKer B' (ι.toRingHom.comp χ)) := by
      rw [annKer_comp_inj _ _ ι.injective]; exact hχ
    obtain ⟨e, he⟩ := exists_frob_of_ker (p := p) (ι.toRingHom.comp χ) Ψ'
      (ker_eq_of_large _ _ hc hχ' hΨ')
    have hval : Ψ' ⟨_, hDB⟩ = lam₀ (Pi.single i 1) := by
      rw [← hv1]
      exact hΨD _ hV (Subalgebra.inclusion hB ⟨_, hDB⟩) 0 rfl
    rw [← hval, he]
    exact hτ e _ ⟨_, rfl⟩
  -- the values of `λ`
  let lamA : (Fin m → ZMod p) →+ Ω := AddMonoidHom.mk' lam₀ hadd₀
  have hlam : ∀ v, lam₀ v ∈ ι.range := by
    intro v
    have hv : v = ∑ i, v i • (Pi.single i 1 : Fin m → ZMod p) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      refine Finset.sum_congr rfl fun i _ => ?_
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [hv, show lam₀ (∑ i, v i • (Pi.single i 1 : Fin m → ZMod p)) =
      lamA (∑ i, v i • (Pi.single i 1 : Fin m → ZMod p)) from rfl, map_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    show lam₀ (v i • Pi.single i 1) ∈ ι.range
    rw [hsm₀]
    exact Subalgebra.smul_mem _ (hunit i) _
  -- the values of the ring maps
  have hΨr : ∀ V (hV : AdmVG o D A Jl Jj N₀ V) (x : tAlgG D A Jl Jj N₀ T V), Ψ V hV x ∈ ι.range := by
    intro V hV ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨k, rfl⟩ | ⟨k, X, hX, rfl⟩
      · rw [hΨF V hV _ hy]; exact hε₀ _
      · rw [hΨP V hV _ k rfl]; exact Subalgebra.one_mem _
      · have e : X = opT N₀ (con T (V k).1) := (opT_eq hS hX).symm
        subst e
        rw [hΨD V hV _ k rfl]; exact hlam _
    | algebraMap r =>
      rw [hΨF V hV _ ((commSub D A).algebraMap_mem r)]; exact hε₀ _
    | add y z hy hz ihy ihz =>
      have e : (⟨y + z, Subalgebra.add_mem _ hy hz⟩ : tAlgG D A Jl Jj N₀ T V) =
        ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add]; exact Subalgebra.add_mem _ ihy ihz
    | mul y z hy hz ihy ihz =>
      have e : (⟨y * z, Subalgebra.mul_mem _ hy hz⟩ : tAlgG D A Jl Jj N₀ T V) =
        ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul]; exact Subalgebra.mul_mem _ ihy ihz
  -- pulling back to `K`
  let eι := AlgEquiv.ofInjective ι ι.injective
  have heι : ∀ w : ι.range, ι (eι.symm w) = w := fun w => by
    rw [← AlgEquiv.ofInjective_apply ι ι.injective, AlgEquiv.apply_symm_apply]
  let pull : ∀ V (hV : AdmVG o D A Jl Jj N₀ V), tAlgG D A Jl Jj N₀ T V →+* K := fun V hV =>
    eι.symm.toRingEquiv.toRingHom.comp ((Ψ V hV).codRestrict ι.range (hΨr V hV))
  have hpullι : ∀ V hV x, ι (pull V hV x) = Ψ V hV x := fun V hV x => heι _
  let εK : commSub D A →+* K := eι.symm.toRingEquiv.toRingHom.comp (ε₀.codRestrict ι.range hε₀)
  have hεKι : ∀ x, ι (εK x) = ε₀ x := fun x => heι _
  let lamK : (Fin m → ZMod p) → K := fun v => eι.symm ⟨lam₀ v, hlam v⟩
  have hlamKι : ∀ v, ι (lamK v) = lam₀ v := fun v => heι _
  obtain ⟨e, he⟩ := exists_frob_of_ker (p := p) ε εK fun y hy => by
    rw [eq_zero_of_isField hFd _ y hy, map_zero]
  let σ : K ≃ₐ[ZMod p] K := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K ^ e).symm
  refine ⟨fun v => σ (lamK v), fun u v => ?_, fun r v => ?_, fun V hV =>
    ⟨σ.toRingEquiv.toRingHom.comp (pull V hV), fun x hx => ?_, fun x k hx => ?_,
      fun x k hx => ?_, ?_⟩⟩
  · have : lamK (u + v) = lamK u + lamK v :=
      hinj (by rw [map_add, hlamKι, hlamKι, hlamKι, hadd₀])
    show σ (lamK (u + v)) = σ (lamK u) + σ (lamK v)
    rw [this, map_add]
  · have : lamK (r • v) = r • lamK v :=
      hinj (by rw [map_smul, hlamKι, hlamKι, hsm₀])
    show σ (lamK (r • v)) = r • σ (lamK v)
    rw [this, map_smul]
  · have h1 : pull V hV x = εK ⟨x, hx⟩ :=
      hinj (by rw [hpullι, hεKι, hΨF V hV x hx])
    show σ (pull V hV x) = ε ⟨x, hx⟩
    rw [h1, he]
    exact σ.apply_symm_apply _
  · have h1 : pull V hV x = 1 := hinj (by rw [hpullι, map_one, hΨP V hV x k hx])
    show σ (pull V hV x) = 1
    rw [h1, map_one]
  · have h1 : pull V hV x = lamK (V k).1 :=
      hinj (by rw [hpullι, hlamKι, hΨD V hV x k hx])
    show σ (pull V hV x) = σ (lamK (V k).1)
    rw [h1]
  · have hann : annKer (tAlgG D A Jl Jj N₀ T V) (σ.toRingEquiv.toRingHom.comp (pull V hV)) =
        annKer (tAlgG D A Jl Jj N₀ T V) (Ψ V hV) := by
      rw [annKer_comp_inj _ _ σ.injective]
      ext u
      constructor
      · intro hu x hx
        exact hu x (by
          apply hinj
          rw [hpullι, hx, map_zero])
      · intro hu x hx
        exact hu x (by rw [← hpullι, hx, map_zero])
    rw [hann]
    exact hΨA V hV

/-- **A compatible field-value system of the projected operators in a given field
`K ≤ Mat_L(F_p)`** over a given embedding `ε : 𝕂 → K` (`exists_psys_fieldT` for the subalgebra
`K`): an `F_p`-linear system in the sense of `W20PNoFail.PSys`. -/
theorem exists_psys_field (hS : Setting D A B N₀) (hc : a < 2 * need) (hcn : need ≤ a)
    (hFd : IsField (commSub D A))
    (hpass : ∀ V, AdmVG o D A Jl Jj N₀ V → QPass need (tAlgG D A Jl Jj N₀ T V))
    (hmk : ∀ ξ : Fin m → ZMod p, ∃ η, AdmG o D A Jl Jj N₀ (ξ, η))
    (hu6 : ∀ v, AdmG o D A Jl Jj N₀ v → 6 * finrank (ZMod p) (UvG D A Jl v) < need)
    {K : Subalgebra (ZMod p) (Matrix (Fin L) (Fin L) (ZMod p))} (hK : IsField K)
    (ε : commSub D A →+* K)
    (hsing : ∀ i : Fin m, ∃ v, AdmG o D A Jl Jj N₀ v ∧ v.1 = Pi.single i 1 ∧
      ∃ (B' : Subalgebra (ZMod p) (Matrix (Fin a) (Fin a) (ZMod p)))
        (_ : B' ≤ tAlgG D A Jl Jj N₀ T (s1 v)) (_ : dv D A Jl Jj N₀ T v ∈ B') (χ : B' →+* K),
        need ≤ finrank (ZMod p) (annKer B' χ)) :
    ∃ lam : (Fin m → ZMod p) → K,
      (∀ u v, lam (u + v) = lam u + lam v) ∧ (∀ (c : ZMod p) v, lam (c • v) = c • lam v) ∧
      PSysG o D A Jl Jj N₀ need T K ε fun ξ => (lam ξ : Matrix (Fin L) (Fin L) (ZMod p)) := by
  let _ : Field K := hK.toField
  have : Finite K := Subtype.finite
  obtain ⟨lam, hadd, hsm, hsys⟩ := exists_psys_fieldT (T := T) hS hc hcn hFd hpass hmk hu6 ε hsing
  refine ⟨lam, hadd, hsm, fun V hV => ?_⟩
  obtain ⟨ψ, hF, hP, hD, hA⟩ := hsys V hV
  refine ⟨ψ, hF, hP, fun x k X hX hx => ?_, hA⟩
  have e : X = opT N₀ (con T (V k).1) := (opT_eq hS hX).symm
  subst e
  rw [hD x k hx]

end SysField

end GroupIso.W21PGL
