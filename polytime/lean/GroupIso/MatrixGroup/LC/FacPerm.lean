import GroupIso.MatrixGroup.Components
import GroupIso.MatrixGroup.Alg.OrbitSpec
import GroupIso.GroupIsoSec.ModuleTransport.SLPList
import GroupIso.GroupIsoSec.AddKer.Lists

/-!
# `app:matrix-links`: matrix groups as permutation groups

`app:matrix-operations`: "A matrix group on an `r`-dimensional prime-field
space acts faithfully on its `p^r` vectors", and the permutation-group operations return
straight-line programs that are evaluated on the original lifts. Shared tools for the
sub-steps of `app:matrix-links`:

* `vecPermL`: the image list of a matrix on the vectors of `F_p^d`, numbered by `allVecs`;
  `vecHom`: the faithful action of `GL(F_p^d)` on these `p^d` points (`vecHom_injective`), and
  `vecPermL_rep`: `vecPermL` lists it.
* `matOpsF`: invertible `d × d` matrices over `F_p` as list-level group operations, with
  `matOpsF_evalL_spec` (a straight-line program evaluated on listed lifts lists the evaluated
  group elements) and `matOpsF_evalL_polyTime`; `normF` normalizes a matrix
  (`normF_wf`, `normF_dec`).
* group theory: `comm_closure_le` (the derived subgroup of `⟨S⟩` lies in every subgroup
  normalized by `⟨S⟩` that contains the commutators of `S`), `conjClosureIn_comm_eq` (it is
  the normal closure of these commutators), `comm_sup_eq` (`[A·O, A·O]·O = [A, A]·O` for `O`
  normalized by `A`), `map_conjClosureIn`;
* `matGroup_eq_closure`, `exists_forall₂_lifts`: listed matrices and the group elements they
  represent.
-/

namespace GroupIso.MatrixGroup.LCLinks

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.GroupIsoSec.ModAlg Matrix

/-! ### Group theory -/

section Group

variable {Γ : Type*} [Group Γ]

theorem normalIn_le_normalizer {K N : Subgroup Γ} (h : NormalIn K N) :
    K ≤ Subgroup.normalizer (N : Set Γ) := by
  intro g hg
  rw [Subgroup.mem_normalizer_iff]
  intro n
  refine ⟨fun hn => h g hg n hn, fun hn => ?_⟩
  have := h g⁻¹ (K.inv_mem hg) _ hn
  simpa [mul_assoc] using this

/-- **The derived subgroup of `⟨S⟩`** lies in every subgroup `N` normalized by `⟨S⟩` that contains
the commutators of the elements of `S`. -/
theorem comm_closure_le {S : Set Γ} {N : Subgroup Γ} (hN : NormalIn (Subgroup.closure S) N)
    (h : ∀ a ∈ S, ∀ b ∈ S, a * b * a⁻¹ * b⁻¹ ∈ N) :
    ⁅Subgroup.closure S, Subgroup.closure S⁆ ≤ N := by
  have step1 : ∀ t ∈ S, ∀ g ∈ Subgroup.closure S, g * t * g⁻¹ * t⁻¹ ∈ N := by
    intro t ht g hg
    induction hg using Subgroup.closure_induction with
    | mem a ha => exact h a ha t ht
    | one => simp [N.one_mem]
    | mul a b ha hb iha ihb =>
      have e : a * b * t * (a * b)⁻¹ * t⁻¹ =
          a * (b * t * b⁻¹ * t⁻¹) * a⁻¹ * (a * t * a⁻¹ * t⁻¹) := by group
      rw [e]
      exact N.mul_mem (hN a ha _ ihb) iha
    | inv a ha iha =>
      have e : a⁻¹ * t * a⁻¹⁻¹ * t⁻¹ = a⁻¹ * (a * t * a⁻¹ * t⁻¹)⁻¹ * a⁻¹⁻¹ := by group
      rw [e]
      exact hN a⁻¹ (Subgroup.inv_mem _ ha) _ (N.inv_mem iha)
  have step2 : ∀ g ∈ Subgroup.closure S, ∀ k ∈ Subgroup.closure S, g * k * g⁻¹ * k⁻¹ ∈ N := by
    intro g hg k hk
    induction hk using Subgroup.closure_induction with
    | mem t ht => exact step1 t ht g hg
    | one => simp [N.one_mem]
    | mul a b ha hb iha ihb =>
      have e : g * (a * b) * g⁻¹ * (a * b)⁻¹ =
          (g * a * g⁻¹ * a⁻¹) * (a * (g * b * g⁻¹ * b⁻¹) * a⁻¹) := by group
      rw [e]
      exact N.mul_mem iha (hN a ha _ ihb)
    | inv a ha iha =>
      have e : g * a⁻¹ * g⁻¹ * a⁻¹⁻¹ = a⁻¹ * (g * a * g⁻¹ * a⁻¹)⁻¹ * a⁻¹⁻¹ := by group
      rw [e]
      exact hN a⁻¹ (Subgroup.inv_mem _ ha) _ (N.inv_mem iha)
  rw [Subgroup.commutator_le]
  intro g hg k hk
  rw [commutatorElement_def]
  exact step2 g hg k hk

theorem comm_le_self (A : Subgroup Γ) : ⁅A, A⁆ ≤ A :=
  Subgroup.commutator_le.2 fun g hg k hk => by
    rw [commutatorElement_def]
    exact A.mul_mem (A.mul_mem (A.mul_mem hg hk) (A.inv_mem hg)) (A.inv_mem hk)

/-- The commutator subgroup `[K, K]` is normalized by `K`. -/
theorem normalIn_comm (K : Subgroup Γ) : NormalIn K ⁅K, K⁆ := by
  intro g hg x hx
  have hmap : ⁅K, K⁆.map (MulAut.conj g).toMonoidHom = ⁅K, K⁆ := by
    rw [Subgroup.map_commutator]
    have hK : K.map (MulAut.conj g).toMonoidHom = K := by
      apply le_antisymm
      · rintro _ ⟨y, hy, rfl⟩
        exact K.mul_mem (K.mul_mem hg hy) (K.inv_mem hg)
      · intro y hy
        refine ⟨g⁻¹ * y * g, K.mul_mem (K.mul_mem (K.inv_mem hg) hy) hg, ?_⟩
        simp [mul_assoc]
    rw [hK]
  rw [← hmap]
  exact ⟨x, hx, rfl⟩

/-- **The derived subgroup of `⟨S⟩`** is the normal closure in `⟨S⟩` of the commutators of the
elements of `S`. -/
theorem conjClosureIn_comm_eq (S : Set Γ) :
    conjClosureIn (Subgroup.closure S) {x | ∃ a ∈ S, ∃ b ∈ S, a * b * (b * a)⁻¹ = x} =
      ⁅Subgroup.closure S, Subgroup.closure S⁆ := by
  apply le_antisymm
  · refine conjClosureIn_le ?_ (normalIn_comm _)
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := Subgroup.commutator_mem_commutator (Subgroup.subset_closure ha)
      (Subgroup.subset_closure hb : b ∈ Subgroup.closure S)
    rw [commutatorElement_def] at this
    have e : a * b * (b * a)⁻¹ = a * b * a⁻¹ * b⁻¹ := by group
    rw [SetLike.mem_coe, e]
    exact this
  · refine comm_closure_le (normalIn_conjClosureIn _ _) fun a ha b hb => ?_
    refine subset_conjClosureIn _ _ ⟨a, ha, b, hb, ?_⟩
    group

/-- `[A·O, A·O]·O = [A, A]·O` when `A` normalizes `O`. -/
theorem comm_sup_eq {A O : Subgroup Γ} (hO : NormalIn A O) :
    O ⊔ ⁅A ⊔ O, A ⊔ O⁆ = ⁅A, A⁆ ⊔ O := by
  apply le_antisymm
  · refine sup_le le_sup_right ?_
    have hcl : A ⊔ O = Subgroup.closure ((A : Set Γ) ∪ O) := by
      rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.closure_eq]
    rw [hcl]
    -- `A ⊔ O` normalizes `[A, A] ⊔ O`
    have hOO : NormalIn O O := fun g hg x hx => O.mul_mem (O.mul_mem hg hx) (O.inv_mem hg)
    have hnorm : NormalIn (Subgroup.closure ((A : Set Γ) ∪ O)) (⁅A, A⁆ ⊔ O) := by
      have hle : Subgroup.closure ((A : Set Γ) ∪ O) ≤
          Subgroup.normalizer ((⁅A, A⁆ ⊔ O : Subgroup Γ) : Set Γ) := by
        rw [Subgroup.closure_le]
        rintro g (hg | hg)
        · -- `g ∈ A` normalizes both `[A, A]` and `O`
          rw [SetLike.mem_coe, Subgroup.mem_normalizer_iff]
          have hmap : ∀ g ∈ A, (⁅A, A⁆ ⊔ O).map (MulAut.conj g).toMonoidHom ≤ ⁅A, A⁆ ⊔ O := by
            intro g hg
            rw [Subgroup.map_sup]
            refine sup_le_sup ?_ ?_
            · rintro _ ⟨y, hy, rfl⟩; exact normalIn_comm A g hg y hy
            · rintro _ ⟨y, hy, rfl⟩; exact hO g hg y hy
          intro n
          refine ⟨fun hn => hmap g hg ⟨n, hn, rfl⟩, fun hn => ?_⟩
          have := hmap g⁻¹ (A.inv_mem hg) ⟨_, hn, rfl⟩
          simpa [mul_assoc] using this
        · -- `g ∈ O` normalizes `[A, A] ⊔ O`
          rw [SetLike.mem_coe]
          have hmap : ∀ g ∈ O, (⁅A, A⁆ ⊔ O).map (MulAut.conj g).toMonoidHom ≤ ⁅A, A⁆ ⊔ O := by
            intro g hg
            rw [Subgroup.map_sup]
            refine sup_le ?_ ?_
            · rintro _ ⟨y, hy, rfl⟩
              have hyA : y ∈ A := comm_le_self A hy
              have e : (MulAut.conj g).toMonoidHom y = (g * (y * g⁻¹ * y⁻¹)) * y := by
                simp [mul_assoc]
              rw [e]
              refine Subgroup.mul_mem _ (Subgroup.mem_sup_right ?_) (Subgroup.mem_sup_left hy)
              exact O.mul_mem hg (by simpa [mul_assoc] using hO y hyA _ (O.inv_mem hg))
            · rintro _ ⟨y, hy, rfl⟩
              exact Subgroup.mem_sup_right (hOO g hg y hy)
          rw [Subgroup.mem_normalizer_iff]
          intro n
          refine ⟨fun hn => hmap g hg ⟨n, hn, rfl⟩, fun hn => ?_⟩
          have := hmap g⁻¹ (O.inv_mem hg) ⟨_, hn, rfl⟩
          simpa [mul_assoc] using this
      intro g hg x hx
      exact (Subgroup.mem_normalizer_iff.1 (hle hg) x).1 hx
    refine comm_closure_le hnorm ?_
    rintro a (ha | ha) b (hb | hb)
    · exact Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator ha hb)
    · exact Subgroup.mem_sup_right (O.mul_mem (hO a ha b hb) (O.inv_mem hb))
    · have e : a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) := by group
      rw [e]
      exact Subgroup.mem_sup_right (O.mul_mem ha (hO b hb _ (O.inv_mem ha)))
    · exact Subgroup.mem_sup_right
        (O.mul_mem (O.mul_mem (O.mul_mem ha hb) (O.inv_mem ha)) (O.inv_mem hb))
  · refine sup_le ?_ le_sup_left
    exact le_sup_of_le_right (Subgroup.commutator_mono le_sup_left le_sup_left)

/-- The image of a normal closure in `K` is the normal closure in the image of `K`. -/
theorem map_conjClosureIn {Δ : Type*} [Group Δ] (f : Γ →* Δ) (K : Subgroup Γ) (s : Set Γ) :
    (conjClosureIn K s).map f = conjClosureIn (K.map f) (f '' s) := by
  rw [conjClosureIn, conjClosureIn, MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨g, hg, t, ht, rfl⟩, rfl⟩
    exact ⟨f g, ⟨g, hg, rfl⟩, f t, ⟨t, ht, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨g * t * g⁻¹, ⟨g, hg, t, ht, rfl⟩, by simp⟩

end Group

/-! ### Listed matrices and group elements -/

section Lifts

variable {p d : ℕ}

/-- `M` lists the matrix of `g`. -/
def IsLift (p d : ℕ) (M : FMat) (g : GLin (ZMod p) (Vec p d)) : Prop :=
  matLin p d M = (g : Vec p d →ₗ[ZMod p] Vec p d)

theorem isLift_unique {M : FMat} {g h : GLin (ZMod p) (Vec p d)} (hg : IsLift p d M g)
    (hh : IsLift p d M h) : g = h :=
  Units.ext (hg.symm.trans hh)

/-- Lifts in `H` are represented by group elements in `H`. -/
theorem exists_forall₂_lifts {H : Subgroup (GLin (ZMod p) (Vec p d))} {gs : List FMat}
    (h : LiftsOK p d H gs) :
    ∃ es : List (GLin (ZMod p) (Vec p d)), List.Forall₂ (IsLift p d) gs es ∧ ∀ e ∈ es, e ∈ H := by
  induction gs with
  | nil => exact ⟨[], List.Forall₂.nil, by simp⟩
  | cons M gs ih =>
    obtain ⟨es, hes, hH⟩ := ih fun M' hM' => h M' (List.mem_cons_of_mem _ hM')
    obtain ⟨-, e, he, hMe⟩ := h M List.mem_cons_self
    refine ⟨e :: es, List.Forall₂.cons hMe.symm hes, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact he
    · exact hH x hx

theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {x : α} (hx : x ∈ l₁) : ∃ y ∈ l₂, R x y := by
  induction h with
  | nil => simp at hx
  | cons hab _ ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨y, hy, hxy⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem forall₂_mem_right {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {y : β} (hy : y ∈ l₂) : ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => simp at hy
  | cons hab _ ih =>
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨x, hx, hxy⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

/-- **The group generated by listed matrices** is generated by the elements they list. -/
theorem matGroup_eq_closure {gs : List FMat} {es : List (GLin (ZMod p) (Vec p d))}
    (h : List.Forall₂ (IsLift p d) gs es) : matGroup p d gs = Subgroup.closure {e | e ∈ es} := by
  unfold matGroup
  congr 1
  ext g
  change (∃ M ∈ gs, (g : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d M) ↔ g ∈ es
  constructor
  · rintro ⟨M, hM, hg⟩
    obtain ⟨e, he, hMe⟩ := forall₂_mem_left h hM
    rwa [isLift_unique (g := g) hg.symm hMe]
  · intro hg
    obtain ⟨M, hM, hMe⟩ := forall₂_mem_right h hg
    exact ⟨M, hM, hMe.symm⟩

end Lifts

/-! ### Matrices as permutations of the vectors -/

/-- The image list of the matrix `A` on the vectors of `F_p^d`, numbered by their position in
`allVecs`. -/
def vecPermL (p d budget : ℕ) (A : FMat) : List ℕ :=
  (allVecs p d budget).map fun w =>
    @List.idxOf _ instBEqOfDecidableEq (mulVecF p d A w) (allVecs p d budget)

/-- `GL(V)` acting on `V`. -/
def glinPerm (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :
    GLin K V →* Equiv.Perm V where
  toFun g :=
    { toFun := fun v => (g : V →ₗ[K] V) v
      invFun := fun v => ((g⁻¹ : GLin K V) : V →ₗ[K] V) v
      left_inv := fun v => by
        show ((g⁻¹ * g : GLin K V) : V →ₗ[K] V) v = v
        rw [inv_mul_cancel]; rfl
      right_inv := fun v => by
        show ((g * g⁻¹ : GLin K V) : V →ₗ[K] V) v = v
        rw [mul_inv_cancel]; rfl }
  map_one' := by ext v; rfl
  map_mul' g h := by ext v; rfl

theorem glinPerm_injective (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V] :
    Function.Injective (glinPerm K V) := by
  intro g h hgh
  exact Units.ext (LinearMap.ext fun v => DFunLike.congr_fun hgh v)

section Vectors

variable {p : ℕ} [Fact p.Prime] {d budget : ℕ} (hb : p ^ d ≤ budget)
include hb

/-- The numbering of the vectors of `F_p^d` by their position in `allVecs`. -/
noncomputable def vecEquivL : Fin (allVecs p d budget).length ≃ Vec p d :=
  Equiv.ofBijective (fun k => decVec (decFp p) d (allVecs p d budget)[k]) <| by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun y => ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := allVecs_complete hb y
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
      exact ⟨⟨k, hk⟩, rfl⟩
    · rw [Fintype.card_fin]
      unfold allVecs
      rw [(allVecs_iter budget (Fact.out : p.Prime).one_lt.le d hb).1]
      simp [ZMod.card]

/-- **The faithful action of `GL(F_p^d)` on its `p^d` vectors** (`app:matrix-operations`), as
permutations of the positions in `allVecs`. -/
noncomputable def vecHom :
    GLin (ZMod p) (Vec p d) →* Equiv.Perm (Fin (allVecs p d budget).length) :=
  (Equiv.permCongrHom (vecEquivL hb).symm).toMonoidHom.comp (glinPerm (ZMod p) (Vec p d))

theorem vecHom_injective : Function.Injective (vecHom hb) :=
  (Equiv.permCongrHom _).injective.comp (glinPerm_injective _ _)

theorem vecHom_apply (g : GLin (ZMod p) (Vec p d)) (t : Fin (allVecs p d budget).length) :
    vecHom hb g t = (vecEquivL hb).symm ((g : Vec p d →ₗ[ZMod p] Vec p d) (vecEquivL hb t)) :=
  rfl

/-- **`vecPermL` lists the action** of the element represented by a matrix. -/
theorem vecPermL_rep {A : FMat} {g : GLin (ZMod p) (Vec p d)} (hA : IsLift p d A g) :
    PermRep (allVecs p d budget).length (vecPermL p d budget A) (vecHom hb g) := by
  refine ⟨by simp [vecPermL], fun t => ?_⟩
  have hmem : mulVecF p d A (allVecs p d budget)[(t : ℕ)] ∈ allVecs p d budget :=
    (Alg.mem_allVecs_iff hb _).2 (Alg.mulVecF_isDigit A _)
  set j := @List.idxOf _ instBEqOfDecidableEq (mulVecF p d A (allVecs p d budget)[(t : ℕ)])
    (allVecs p d budget) with hjdef
  have hj : j < (allVecs p d budget).length :=
    @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ hmem
  have hval : (vecPermL p d budget A).getD t 0 = j := by
    rw [vecPermL, List.getD_eq_getElem _ _ (by simp), List.getElem_map]
  have hsymm : vecHom hb g t = ⟨j, hj⟩ := by
    have hjx : (allVecs p d budget)[j]'hj = mulVecF p d A (allVecs p d budget)[(t : ℕ)] :=
      @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ hj
    rw [vecHom_apply, Equiv.symm_apply_eq]
    show (g : Vec p d →ₗ[ZMod p] Vec p d) (decVec (decFp p) d (allVecs p d budget)[(t : ℕ)]) =
      decVec (decFp p) d (allVecs p d budget)[j]
    rw [hjx, mulVecF_dec, ← hA, matLin, Matrix.toLin'_apply]
  rw [hval, hsymm]

end Vectors

/-! ### Straight-line programs evaluated on matrices -/

/-- The zero `n × n` matrix. -/
def zeroF (n : ℕ) : FMat := (List.range n).map fun _ => (List.range n).map fun _ => [0]

/-- The normal form of an `n × n` matrix over `F_p` (entries reduced modulo `p`). -/
def normF (p n : ℕ) (X : FMat) : FMat := matAddF p n X (zeroF n)

/-- Invertible `d × d` matrices over `F_p` (parameter `(p, d)`), in normal form. -/
def matOpsF : LOps (ℕ × ℕ) FMat where
  one pa := idMatL pa.2
  norm pa X := normF pa.1 pa.2 X
  mul pa := matMulF pa.1 pa.2
  inv pa := invL pa.1 pa.2

section MatSpec

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

theorem zeroF_dec (n : ℕ) : decMat (decFp p) n n (zeroF n) = 0 := by
  ext i j
  simp only [decMat_apply, zeroF, Matrix.zero_apply]
  rw [velt_mat n _ i.2 j.2]
  simp

theorem normF_dec (n : ℕ) (X : FMat) :
    decMat (decFp p) n n (normF p n X) = decMat (decFp p) n n X := by
  rw [normF, matAddF_dec, zeroF_dec, add_zero]

omit [Fact p.Prime] in
theorem normF_wf (hp : 1 ≤ p) (n : ℕ) (X : FMat) : WellFormedMat p 1 n n (normF p n X) := by
  refine ⟨by simp [normF, matAddF], fun r hr => ?_⟩
  simp only [normF, matAddF, List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  refine ⟨by simp, fun e he => ?_⟩
  simp only [List.mem_map, List.mem_range] at he
  obtain ⟨j, -, rfl⟩ := he
  refine ⟨rfl, fun a ha => ?_⟩
  rw [List.mem_singleton] at ha
  subst ha
  have := Nat.mod_lt (FpLA.entry p X i j + FpLA.entry p (zeroF n) i j) (by omega : 0 < max p 1)
  rw [max_eq_left hp] at this ⊢
  exact this

/-- The matrix of an element of `GL(F_p^d)`. -/
noncomputable def psiM : GLin (ZMod p) (Vec p d) →* Matrix (Fin d) (Fin d) (ZMod p) where
  toFun g := LinearMap.toMatrix' (g : Vec p d →ₗ[ZMod p] Vec p d)
  map_one' := LinearMap.toMatrix'_id
  map_mul' g h := by
    rw [Units.val_mul, Module.End.mul_eq_comp, LinearMap.toMatrix'_comp]

theorem isLift_iff {M : FMat} {g : GLin (ZMod p) (Vec p d)} :
    IsLift p d M g ↔ decMat (decFp p) d d M = psiM g := by
  unfold IsLift matLin
  constructor
  · intro h
    show _ = LinearMap.toMatrix' _
    rw [← h, LinearMap.toMatrix'_toLin']
  · intro h
    show _ = _
    rw [h]
    exact Matrix.toLin'_toMatrix' _

theorem isLift_normF {M : FMat} {g : GLin (ZMod p) (Vec p d)} (h : IsLift p d M g) :
    IsLift p d (normF p d M) g := by
  rw [isLift_iff, normF_dec]
  exact isLift_iff.1 h

/-- A lift of an element of `H` is a lift in the sense of `LiftsOK` once normalized. -/
theorem liftsOK_normF_of_isLift {H : Subgroup (GLin (ZMod p) (Vec p d))} {M : FMat}
    {g : GLin (ZMod p) (Vec p d)} (h : IsLift p d M g) (hg : g ∈ H) :
    MatOK p d (normF p d M) ∧
      ∃ g ∈ H, (g : Vec p d →ₗ[ZMod p] Vec p d) = matLin p d (normF p d M) := by
  have h' := isLift_normF h
  refine ⟨⟨normF_wf (Fact.out : p.Prime).one_lt.le d M, ?_⟩, g, hg, h'.symm⟩
  rw [isLift_iff.1 h']
  exact ((Group.isUnit g).map (psiM (p := p) (d := d))).map Matrix.detMonoidHom

/-- **Matrix evaluation.** If the listed matrices are lifts of the generators, the outputs of a
straight-line program evaluated on them are lifts of its outputs. -/
theorem matOpsF_evalL_spec {gens : List FMat} {gs : List (GLin (ZMod p) (Vec p d))}
    (hg : List.Forall₂ (IsLift p d) gens gs) (P : SLP) :
    List.Forall₂ (IsLift p d) (matOpsF.evalL (p, d) gens P) (P.eval gs) := by
  have hg' : List.Forall₂ (fun X g => decMat (decFp p) d d X = psiM g) gens gs :=
    hg.imp fun _ _ h => isLift_iff.1 h
  have := matOpsF.evalL_spec (par := (p, d)) (R := fun X g => decMat (decFp p) d d X = psiM g)
    ?_ ?_ ?_ ?_ hg' P
  · exact this.imp fun _ _ h => isLift_iff.2 h
  · show decMat (decFp p) d d (idMatL d) = psiM 1
    rw [idMatL_dec, map_one]
  · intro X g h
    show decMat (decFp p) d d (normF p d X) = psiM g
    rw [normF_dec, h]
  · intro X Y g g' h h'
    show decMat (decFp p) d d (matMulF p d X Y) = psiM (g * g')
    rw [matMulF_dec, h, h', map_mul]
  · intro X g h
    show decMat (decFp p) d d (invL p d X) = psiM g⁻¹
    have hu : IsUnit (decMat (decFp p) d d X) := by
      rw [h]
      exact (Group.isUnit g).map (psiM (p := p) (d := d))
    rw [(invL_dec d X hu).1, h]
    exact Matrix.inv_eq_left_inv (by rw [← map_mul, inv_mul_cancel, map_one])

end MatSpec

/-! ### Polynomial time -/

section PolyTime

theorem vecPermL_polyTime : ComputableInPolyTime
    (fun x : ℕ × ℕ × ℕ × FMat => vecPermL x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFMat)))
    (encList encUnary) := by
  have hbody : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × FMat) × FVec =>
      @List.idxOf _ instBEqOfDecidableEq (mulVecF q.1.1 q.1.2.1 q.1.2.2.2 q.2)
        (allVecs q.1.1 q.1.2.1 q.1.2.2.1))
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFMat)))
        QTMTInst.encFVec) encUnary := by
    have h : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ × FMat) × FVec =>
        (allVecs q.1.1 q.1.2.1 q.1.2.2.1, mulVecF q.1.1 q.1.2.1 q.1.2.2.2 q.2))
        (encPair (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFMat)))
          QTMTInst.encFVec)
        (encPair (encList QTMTInst.encFVec) QTMTInst.encFVec) := by
      polytime
    exact (ComputableInPolyTime.idxOf QTMTInst.encFVec).comp h
  have hl : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × FMat => allVecs x.1 x.2.1 x.2.2.1)
      (encPair encUnary (encPair encUnary (encPair encUnary QTMTInst.encFMat)))
      (encList QTMTInst.encFVec) := by
    polytime
  exact mapWithInput (f := fun (x : ℕ × ℕ × ℕ × FMat) (w : FVec) =>
    @List.idxOf _ instBEqOfDecidableEq (mulVecF x.1 x.2.1 x.2.2.2 w) (allVecs x.1 x.2.1 x.2.2.1))
    hl hbody

theorem length_normF_le (p a : ℕ) (A : FMat) :
    (QTMTInst.encFMat (normF p a A)).length ≤ cleanMatSize p a := by
  unfold cleanMatSize QTMTInst.encFMat
  refine (length_encList_le _ _ (b := a * (2 * (2 * p + 1) + 1)) fun row hrow => ?_).trans
    (by simp [normF, matAddF])
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hrow
  refine (length_encList_le _ _ (b := 2 * p + 1) fun e he => ?_).trans (by simp)
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 he
  simp only [QTMTInst.encElt, encList_cons, encList_nil, List.length_append, length_frame,
    encUnary_apply, List.length_replicate, List.length_nil]
  have := Nat.mod_lt (FpLA.entry p A i j + FpLA.entry p (zeroF a) i j) (by omega : 0 < max p 1)
  omega

theorem normF_polyTime : ComputableInPolyTime (fun q : (ℕ × ℕ) × FMat => normF q.1.1 q.1.2 q.2)
    (encPair (encPair encUnary encUnary) QTMTInst.encFMat) QTMTInst.encFMat := by
  unfold normF zeroF
  polytime

theorem matOpsF_evalL_polyTime : ComputableInPolyTime
    (fun x : ((ℕ × ℕ) × List FMat) × SLP => matOpsF.evalL x.1.1 x.1.2 x.2)
    (encPair (encPair (encPair encUnary encUnary) (encList QTMTInst.encFMat)) SLP.enc)
    (encList QTMTInst.encFMat) := by
  refine matOpsF.evalL_polyTime (encP := encPair encUnary encUnary) (encA := QTMTInst.encFMat)
    (bound := fun pa => cleanMatSize pa.1 pa.2) (by unfold matOpsF; polytime)
    (by unfold matOpsF; exact normF_polyTime) (by unfold matOpsF; polytime) ?_ ?_ ?_
  · have := invL_polyTime
    unfold matOpsF
    polytime
  · intro pa X
    exact length_normF_le _ _ _
  · have hp : PolyBounded (fun pa : ℕ × ℕ => (encPair encUnary encUnary pa).length)
        fun pa => pa.1 :=
      PolyBounded.mono PolyBounded.self fun pa => by simp; omega
    have ha : PolyBounded (fun pa : ℕ × ℕ => (encPair encUnary encUnary pa).length)
        fun pa => pa.2 :=
      PolyBounded.mono PolyBounded.self fun pa => by simp
    unfold cleanMatSize
    exact ha.mul (((PolyBounded.const 2).mul (ha.mul (((PolyBounded.const 2).mul
      (((PolyBounded.const 2).mul hp).add (PolyBounded.const 1))).add (PolyBounded.const 1)))).add
      (PolyBounded.const 1))

end PolyTime

end GroupIso.MatrixGroup.LCLinks
