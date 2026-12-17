import GroupIso.ThreeTensor.Alg3.W9Cubic.Square
import GroupIso.ThreeTensor.Alg3.W10Ax.Final

/-!
# Detection over `F_p` for the partition `2 + 1`

The step `GroupIso.W8Cubic.fp_detect_two_one` of `cubic:detection` (proof of `cubic:detection`): two of the three positions of `T = V₁ ⊗_{F_p} V₂ ⊗_{F_p} V₃` lie on one factor `G_j`
of the cover of an explicit central product, the third on another factor `G_k` (the partition
`2 + 1` of `cubic:independent-factors`). Write `A` for the product of the two positions on `G_j` and `B`
for the third, so that `T ≅ A ⊗ B` (`e`).

* `jSub`: `J = e(A^G ⊗ B)`; this is `J(T)` (`detect_one`, `detect_two`, `detect_three`, as in
  `W5Cubic.lonely₁`–`₃`: the invariants of two positions on different factors vanish).
* `mem_jSub_of_fix_left`, `mem_jSub_of_fix_right`: `G_j` and `G_k` have no fixed vectors in `T/J`
  (`tensor:cubic-cohomology`: `(A/A^G)^{G_j} = 0` since `G_j` is perfect, and `B^{G_k} = 0`).
* `mem_jSub_of_nat_map`: no natural module of `G_j` maps nontrivially to `T/J`, given the square
  socle exclusion `W9Cubic.square_hom_inv` (`W9Cubic/Square.lean`).
* `soc_not_deg2`: the socle of `T/J` has no constituent of degree at most two
  (`tensor:insertion-support` (ii), `tensor:insertion-support`, for this target): each such constituent
  is trivial on `G_j` or on `G_k`, or contains a natural module of `G_j` (`nat_in_sq`).
* `jSub_sq`: the constituents of `J` are those of `B`.
* `core_detect`: the socle argument (`cubic:socle-witness`, `W8Cubic.socle_argument`) with the
  actual submodules of `W10Ax.cubic_witness_two_one` (`cubic:detection`, proved since wave 10
  from `W10Ax.square_witness`, i.e. the cited `Cited.steinberg_square_witness_eqTwist` and
  `Cited.steinberg_twistProduct_absIrred`; until wave 10 it was the axiom
  `Cited.steinberg_cubic_witness_two_one`).
* `two_one_detect`: the three arrangements of the positions.
-/

namespace GroupIso.W9Cubic

open GroupIso.Classical GroupIso.W7Cubic GroupIso.W8Cubic GroupIso.W5Cubic GroupIso.Deg2 Matrix
open scoped TensorProduct


/-- The embedding of the factor `j` in the cover `∏ G_i`. -/
noncomputable abbrev sgl (cp : CentralProductPres) (j : cp.ι) :
    ↥(cp.factors[j]).group →* cp.Cover :=
  MonoidHom.mulSingle (fun i : cp.ι => ↥(cp.factors[i]).group) j

section Core

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} {A B T : Type}
  [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
  [AddCommGroup T] [Module (ZMod p) T]
  {ρA : Representation (ZMod p) cp.Cover A} {ρB : Representation (ZMod p) cp.Cover B}
  {ρT : Representation (ZMod p) cp.Cover T}

variable (ρA) in
/-- `J = e(A^G ⊗ B)`, the insertion of the invariants of the two positions on one factor. -/
noncomputable def jSub (e : A ⊗[ZMod p] B ≃ₗ[ZMod p] T) : Submodule (ZMod p) T :=
  (LinearMap.range (LinearMap.rTensor B ρA.invariants.subtype)).map e.toLinearMap

theorem mem_jSub_iff (e : A ⊗[ZMod p] B ≃ₗ[ZMod p] T) (x : T) :
    x ∈ jSub ρA e ↔ e.symm x ∈ LinearMap.range (LinearMap.rTensor B ρA.invariants.subtype) := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · intro h
    exact ⟨_, h, by simp⟩

variable (e : A ⊗[ZMod p] B ≃ₗ[ZMod p] T)
  (he : ∀ x t, e (TensorProduct.map (ρA x) (ρB x) t) = ρT x (e t))

include he in
theorem symm_equiv (x : cp.Cover) (y : T) :
    e.symm (ρT x y) = TensorProduct.map (ρA x) (ρB x) (e.symm y) := by
  apply e.injective
  rw [he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

include he in
theorem jSub_inv : Inv (fun g => ρT g) (jSub ρA e) := by
  intro g x hx
  rw [mem_jSub_iff] at hx ⊢
  rw [symm_equiv e he]
  obtain ⟨s, hs⟩ := hx
  rw [← hs]
  refine ⟨TensorProduct.map (LinearMap.id) (ρB g) s, ?_⟩
  clear hs
  induction s using TensorProduct.inductionOn with
  | tmul a y => simp [(a.2 g)]
  | add s s' hs hs' => simp only [map_add, hs, hs']

theorem mem_invariants_of_dep {j : cp.ι} (hA : DepOn ρA j) {a : A}
    (ha : ∀ g, ρA (sgl cp j g) a = a) : a ∈ ρA.invariants := by
  intro x
  rw [hA x (sgl cp j (x j)) (by simp)]
  exact ha _

include he in
/-- **The factor `G_j` has no fixed vectors in `T/J`** (`tensor:cubic-cohomology`, `G_j` perfect):
if `G_j` acts trivially on `x` modulo `J`, then `x ∈ J`. -/
theorem mem_jSub_of_fix_left [FiniteDimensional (ZMod p) B] {j : cp.ι}
    (hperf : commutator ↥(cp.factors[j]).group = ⊤) (hA : DepOn ρA j)
    (hBj : ∀ a, ρB (sgl cp j a) = 1) (x : T)
    (hx : ∀ a, ρT (sgl cp j a) x - x ∈ jSub ρA e) : x ∈ jSub ρA e := by
  rw [mem_jSub_iff]
  refine mem_of_coord fun β => ?_
  have h0 := h0QuotZero_invariants_of_perfect (ρA.comp (sgl cp j)) hperf
  refine mem_invariants_of_dep hA (h0 _ (AddSubgroup.mem_top _) fun a => ?_)
  have h1 := coord_mem ((mem_jSub_iff e _).1 (hx a)) β
  rw [map_sub, symm_equiv e he, hBj, Module.End.one_eq_id, map_sub, tensorCoord_map,
    LinearMap.comp_id] at h1
  exact fun g => by
    have := h1 (sgl cp j g)
    simpa [MonoidHom.comp_apply] using this

include he in
/-- **The factor `G_k` has no fixed vectors in `T/J`** (`tensor:cubic-cohomology`): `B^{G_k} = 0`. -/
theorem mem_jSub_of_fix_right [FiniteDimensional (ZMod p) A] {k : cp.ι}
    (hAk : ∀ a, ρA (sgl cp k a) = 1) (hB0 : H0Zero (ρB.comp (sgl cp k))) (x : T)
    (hx : ∀ a, ρT (sgl cp k a) x - x ∈ jSub ρA e) : x ∈ jSub ρA e := by
  rw [mem_jSub_iff, ← rTensor_mkQ, LinearMap.mem_ker]
  have hu : ∀ a, TensorProduct.map LinearMap.id (ρB (sgl cp k a))
      (LinearMap.rTensor B ρA.invariants.mkQ (e.symm x)) =
      LinearMap.rTensor B ρA.invariants.mkQ (e.symm x) := by
    intro a
    have h1 := (mem_jSub_iff e _).1 (hx a)
    rw [← rTensor_mkQ, LinearMap.mem_ker, map_sub, symm_equiv e he, hAk,
      Module.End.one_eq_id, map_sub, sub_eq_zero] at h1
    rw [← rTensor_map_id, h1]
  refine (TensorProduct.comm (ZMod p) _ B).injective ?_
  rw [map_zero]
  refine tensor_eq_zero_of_coord (Module.finBasis (ZMod p) (A ⧸ ρA.invariants)) _ fun i => ?_
  refine AddSubgroup.mem_bot.1 (hB0 _ (AddSubgroup.mem_top _) fun a => ?_)
  rw [AddSubgroup.mem_bot, sub_eq_zero, MonoidHom.comp_apply]
  conv_rhs => rw [← hu a, comm_map_id, tensorCoord_map, LinearMap.comp_id]

include he in
/-- **No natural module of `G_j` maps nontrivially to `T/J`**, given the square socle exclusion
for `A` (`hSb`): a map `h : X → T` from a module of `G_j`, equivariant for `G_j` modulo `J`, takes
values in `J`. Contract `B` with a functional `β`: the contraction is `G_j`-equivariant modulo
`A^G`, so it takes values in `A^G` by `hSb`; all contractions in `A^G` means `J`. -/
theorem mem_jSub_of_nat_map [FiniteDimensional (ZMod p) B] {j : cp.ι} (hA : DepOn ρA j)
    (hBj : ∀ a, ρB (sgl cp j a) = 1) {X : Type} [AddCommGroup X] [Module (ZMod p) X]
    {ρX : Representation (ZMod p) cp.Cover X} (hX : DepOn ρX j)
    (hSb : ∀ f : X →ₗ[ZMod p] A, (∀ x v, f (ρX x v) - ρA x (f v) ∈ ρA.invariants) →
      ∀ v, f v ∈ ρA.invariants)
    (h : X →ₗ[ZMod p] T)
    (hh : ∀ a v, h (ρX (sgl cp j a) v) - ρT (sgl cp j a) (h v) ∈ jSub ρA e) (v : X) :
    h v ∈ jSub ρA e := by
  rw [mem_jSub_iff]
  refine mem_of_coord fun β => ?_
  refine hSb ((tensorCoord β ∘ₗ e.symm.toLinearMap) ∘ₗ h) (fun x w => ?_) v
  have h1 := coord_mem ((mem_jSub_iff e _).1 (hh (x j) w)) β
  rw [map_sub, symm_equiv e he, hBj, Module.End.one_eq_id, map_sub, tensorCoord_map,
    LinearMap.comp_id] at h1
  rw [hX x (sgl cp j (x j)) (by simp), hA x (sgl cp j (x j)) (by simp)]
  simpa using h1

end Core

section Generic

variable {F G V V' : Type*} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup V']
  [Module F V']

/-- A simple subquotient inside the image of an injective equivariant map comes from one of the
source. -/
theorem sq_comap {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} (ι : V' →ₗ[F] V)
    (hι : Function.Injective ι) (hιe : ∀ g y, ι (B g y) = A g (ι y)) {N P : Submodule F V}
    (hs : SQ A N P) (hN : N ≤ LinearMap.range ι) :
    SQ B (N.comap ι) (P.comap ι) ∧ SQIso B (N.comap ι) (P.comap ι) A N P := by
  have hPr : ∀ y ∈ P, y ∈ (P.comap ι).map ι := by
    intro y hy
    obtain ⟨x, rfl⟩ := hN (hs.le hy)
    exact ⟨x, hy, rfl⟩
  refine ⟨⟨Submodule.comap_mono hs.le, fun g x hx => ?_, fun g x hx => ?_,
    fun X hPX hXN hX => ?_⟩, ⟨ι, fun x hx => hx, fun x _ => Iff.rfl, fun y hy => ?_,
    fun g x _ => ?_⟩⟩
  · show ι (B g x) ∈ N
    rw [hιe]
    exact hs.invN g _ hx
  · show ι (B g x) ∈ P
    rw [hιe]
    exact hs.invP g _ hx
  · have hX' : Inv A (X.map ι) := inv_map ι hιe hX
    rcases hs.simple (X.map ι) (fun y hy => Submodule.map_mono hPX (hPr y hy))
      (fun y hy => by obtain ⟨x, hx, rfl⟩ := hy; exact hXN hx) hX' with h | h
    · left
      rw [← h, Submodule.comap_map_eq_of_injective hι]
    · right
      rw [← h, Submodule.comap_map_eq_of_injective hι]
  · obtain ⟨x, rfl⟩ := hN hy
    exact ⟨x, hy, by rw [sub_self]; exact P.zero_mem⟩
  · rw [hιe, sub_self]
    exact P.zero_mem

/-- A trivial action on an isomorphic subquotient. -/
theorem fix_of_sqIso {A : G → V →ₗ[F] V} {B : G → V' →ₗ[F] V'} {S J : Submodule F V}
    {N P : Submodule F V'} (hS : Inv A S) (hiso : SQIso A S J B N P) {g : G}
    (hg : ∀ y ∈ N, B g y - y ∈ P) : ∀ x ∈ S, A g x - x ∈ J := by
  obtain ⟨f, hfN, hfP, -, hfe⟩ := hiso
  intro x hx
  refine (hfP _ (S.sub_mem (hS g x hx) hx)).1 ?_
  have e : f (A g x - x) = (f (A g x) - B g (f x)) + (B g (f x) - f x) := by
    rw [map_sub]; abel
  rw [e]
  exact P.add_mem (hfe g x hx) (hg _ (hfN x hx))

theorem isq_iff {k H W : Type*} [Field k] [Group H] [AddCommGroup W] [Module k W]
    (ρ : Representation k H W) (N P : Submodule k W) :
    IsSimpleSubquot ρ N P ↔ SQ (fun h => ρ h) N P ∧ N ≠ P :=
  ⟨fun h => ⟨⟨h.le.le, h.invN, h.invP, h.simple⟩, ne_of_gt h.le⟩,
    fun h => ⟨lt_of_le_of_ne h.1.le (Ne.symm h.2), h.1.invN, h.1.invP, h.1.simple⟩⟩

end Generic

section Extract

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} {X Y : Type} [AddCommGroup X]
  [Module (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y]

/-- **A copy of the natural module of `G_j` in a subquotient of `X ⊗ Y`**: if `X` is simple and
depends only on `G_j`, and `G_j` acts trivially on `Y`, every nonzero invariant subquotient
`N/P` of `X ⊗ Y` contains a `G_j`-submodule isomorphic to `X` (as `G_j`-modules `X ⊗ Y` is a sum
of copies of `X`). -/
theorem nat_in_sq [FiniteDimensional (ZMod p) X] [FiniteDimensional (ZMod p) Y]
    {ρX : Representation (ZMod p) cp.Cover X} {ρY : Representation (ZMod p) cp.Cover Y}
    {j : cp.ι} (hXs : ∀ U : Submodule (ZMod p) X, (∀ g, ∀ x ∈ U, ρX g x ∈ U) → U = ⊥ ∨ U = ⊤)
    (hXd : DepOn ρX j) (hYj : ∀ a, ρY (sgl cp j a) = 1)
    {N P : Submodule (ZMod p) (X ⊗[ZMod p] Y)} (hN : Inv (fun g => (ρX.tprod ρY) g) N)
    (hP : Inv (fun g => (ρX.tprod ρY) g) P) (hPN : P < N) :
    ∃ f : X →ₗ[ZMod p] X ⊗[ZMod p] Y, (∀ v, f v ∈ N) ∧ (∀ v, f v ∈ P → v = 0) ∧
      ∀ a v, f (ρX (sgl cp j a) v) - (ρX.tprod ρY) (sgl cp j a) (f v) ∈ P := by
  classical
  set Aj : ↥(cp.factors[j]).group → X ⊗[ZMod p] Y →ₗ[ZMod p] X ⊗[ZMod p] Y :=
    fun a => (ρX.tprod ρY) (sgl cp j a) with hAj
  set AX : ↥(cp.factors[j]).group → X →ₗ[ZMod p] X := fun a => ρX (sgl cp j a) with hAX
  have hN' : Inv Aj N := fun a => hN _
  have hP' : Inv Aj P := fun a => hP _
  obtain ⟨Z, hPZ, hZN, hsZ⟩ := exists_sq_above hP' hN' hPN
  let b := Module.finBasis (ZMod p) Y
  let ι : Fin (Module.finrank (ZMod p) Y) → X →ₗ[ZMod p] X ⊗[ZMod p] Y :=
    fun l => (TensorProduct.mk (ZMod p) X Y).flip (b l)
  have hιe : ∀ l a v, ι l (AX a v) = Aj a (ι l v) := by
    intro l a v
    show ρX (sgl cp j a) v ⊗ₜ b l = (ρX.tprod ρY) (sgl cp j a) (v ⊗ₜ b l)
    rw [Representation.tprod_apply, TensorProduct.map_tmul, hYj]
    rfl
  have hW : ∀ l, Inv Aj (LinearMap.range (ι l)) := by
    rintro l a _ ⟨v, rfl⟩
    exact ⟨AX a v, hιe l a v⟩
  have hbot : Inv Aj (⊥ : Submodule (ZMod p) (X ⊗[ZMod p] Y)) := by
    intro g x hx
    rw [(Submodule.mem_bot _).1 hx, map_zero]
    exact Submodule.zero_mem _
  have hle : Z ≤ ⊥ ⊔ ⨆ l ∈ (Finset.univ : Finset (Fin (Module.finrank (ZMod p) Y))),
      LinearMap.range (ι l) := by
    intro t _
    refine Submodule.mem_sup_right ?_
    rw [tensor_eq_sum_coord b t]
    exact Submodule.sum_mem _ fun l _ => Submodule.mem_iSup_of_mem l
      (Submodule.mem_iSup_of_mem (Finset.mem_univ _) ⟨_, rfl⟩)
  obtain ⟨l, -, N₁, P₁, -, hN₁W, hs₁, hne₁, hiso₁⟩ :=
    sq_of_iSup (fun l => LinearMap.range (ι l)) hW hbot Finset.univ (fun _ _ => bot_le) Z P hsZ
      (ne_of_gt hPZ) bot_le hle
  have hιinj : Function.Injective (ι l) := by
    intro v w hvw
    have := congrArg (tensorCoord (b.coord l)) hvw
    simpa [ι] using this
  obtain ⟨hs₀, hiso₀⟩ := sq_comap (ι l) hιinj (hιe l) hs₁ hN₁W
  -- the subquotient of `X` is `X / 0`
  have hinvX : ∀ U : Submodule (ZMod p) X, Inv AX U → U = ⊥ ∨ U = ⊤ := by
    intro U hU
    refine hXs U fun g x hx => ?_
    rw [hXd g (sgl cp j (g j)) (by simp)]
    exact hU _ x hx
  have hne₀ : N₁.comap (ι l) ≠ P₁.comap (ι l) := by
    intro h
    apply hne₁
    refine le_antisymm (fun y hy => ?_) hs₁.le
    obtain ⟨x, rfl⟩ := hN₁W hy
    have : x ∈ N₁.comap (ι l) := hy
    rw [h] at this
    exact this
  have hP₀ : P₁.comap (ι l) = ⊥ := by
    rcases hinvX _ hs₀.invP with h | h
    · exact h
    · exfalso
      apply hne₀
      refine le_antisymm ?_ hs₀.le
      rw [h]
      exact le_top
  have hN₀ : N₁.comap (ι l) = ⊤ := by
    rcases hinvX _ hs₀.invN with h | h
    · exfalso
      apply hne₀
      rw [h, hP₀]
    · exact h
  rw [hP₀, hN₀] at hiso₀ hs₀
  have hiso := sqIso_trans hs₁.le hiso₀ (sqIso_symm hsZ hs₁ hiso₁)
  obtain ⟨f, hfN, hfP, -, hfe⟩ := hiso
  refine ⟨f, fun v => hZN (hfN v trivial), fun v hv => ?_, fun a v => hfe a v trivial⟩
  exact (Submodule.mem_bot _).1 ((hfP v trivial).1 hv)

end Extract

section Nat

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres}

theorem depOn_tprod {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
    [Module (ZMod p) Y] {ρX : Representation (ZMod p) cp.Cover X}
    {ρY : Representation (ZMod p) cp.Cover Y} {j : cp.ι} (hX : DepOn ρX j) (hY : DepOn ρY j) :
    DepOn (ρX.tprod ρY) j := by
  intro x x' h
  rw [Representation.tprod_apply, Representation.tprod_apply, hX x x' h, hY x x' h]

theorem tensorComm_equiv {X Y : Type} [AddCommGroup X] [Module (ZMod p) X] [AddCommGroup Y]
    [Module (ZMod p) Y] (ρX : Representation (ZMod p) cp.Cover X)
    (ρY : Representation (ZMod p) cp.Cover Y) (g : cp.Cover) (t : X ⊗[ZMod p] Y) :
    TensorProduct.comm (ZMod p) X Y ((ρX.tprod ρY) g t) =
      (ρY.tprod ρX) g (TensorProduct.comm (ZMod p) X Y t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [Representation.tprod_apply]
  | add s s' hs hs' => simp only [map_add, hs, hs']

end Nat

section Socle

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} {A B T : Type}
  [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
  [AddCommGroup T] [Module (ZMod p) T]
  {ρA : Representation (ZMod p) cp.Cover A} {ρB : Representation (ZMod p) cp.Cover B}
  {ρT : Representation (ZMod p) cp.Cover T}
  (e : A ⊗[ZMod p] B ≃ₗ[ZMod p] T)
  (he : ∀ x t, e (TensorProduct.map (ρA x) (ρB x) t) = ρT x (e t))

include he in
/-- **The simple subquotients of `J = A^G ⊗ B` are those of `B`**: `J` is the sum of the copies
`e(a ⊗ B)`, `a ∈ A^G`, of `B`. -/
theorem jSub_sq [FiniteDimensional (ZMod p) A] {N P : Submodule (ZMod p) T}
    (hNJ : N ≤ jSub ρA e) (hs : SQ (fun g => ρT g) N P) (hne : N ≠ P) :
    ∃ N' P' : Submodule (ZMod p) B, IsSimpleSubquot ρB N' P' ∧ SubquotIso ρT N P ρB N' P' := by
  classical
  have : Finite A := Module.finite_of_finite (ZMod p)
  let _ : Fintype ρA.invariants := Fintype.ofFinite _
  let ι : ρA.invariants → B →ₗ[ZMod p] T :=
    fun a => e.toLinearMap ∘ₗ TensorProduct.mk (ZMod p) A B a
  have hιe : ∀ a g y, ι a (ρB g y) = ρT g (ι a y) := by
    intro a g y
    simp only [ι, LinearMap.comp_apply, TensorProduct.mk_apply, LinearEquiv.coe_coe]
    rw [← he, TensorProduct.map_tmul, a.2 g]
  have hW : ∀ a, Inv (fun g => ρT g) (LinearMap.range (ι a)) := by
    rintro a g _ ⟨y, rfl⟩
    exact ⟨ρB g y, hιe a g y⟩
  have hbot : Inv (fun g => ρT g) (⊥ : Submodule (ZMod p) T) := by
    intro g x hx
    rw [(Submodule.mem_bot _).1 hx, map_zero]
    exact Submodule.zero_mem _
  have hle : N ≤ ⊥ ⊔ ⨆ a ∈ (Finset.univ : Finset ρA.invariants), LinearMap.range (ι a) := by
    intro x hx
    refine Submodule.mem_sup_right ?_
    obtain ⟨t, ⟨s, rfl⟩, rfl⟩ := hNJ hx
    clear hx
    induction s using TensorProduct.inductionOn with
    | tmul a y =>
      exact Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem (Finset.mem_univ _)
        ⟨y, by simp [ι]⟩)
    | add s s' hs hs' => simpa only [map_add] using Submodule.add_mem _ hs hs'
  obtain ⟨a, -, N₁, P₁, -, hN₁W, hs₁, hne₁, hiso₁⟩ :=
    sq_of_iSup (fun a => LinearMap.range (ι a)) hW hbot Finset.univ (fun _ _ => bot_le) N P hs
      hne bot_le hle
  have ha : (a : A) ≠ 0 := by
    intro h0
    apply hne₁
    have hr : LinearMap.range (ι a) = ⊥ := by
      rw [LinearMap.range_eq_bot]
      ext y
      simp [ι, h0]
    exact le_antisymm (hN₁W.trans (hr.le.trans bot_le)) hs₁.le
  obtain ⟨α, hα⟩ : ∃ α : Module.Dual (ZMod p) A, α a ≠ 0 := by
    by_contra h
    push Not at h
    exact ha ((Module.forall_dual_apply_eq_zero_iff (ZMod p) (a : A)).1 h)
  have hinj : Function.Injective (ι a) := by
    intro y y' hyy
    have := congrArg (fun t => TensorProduct.lid (ZMod p) B (LinearMap.rTensor B α (e.symm t))) hyy
    simp only [ι, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      TensorProduct.mk_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul] at this
    exact smul_right_injective B hα this
  obtain ⟨hs₀, hiso₀⟩ := sq_comap (B := fun g => ρB g) (ι a) hinj (hιe a) hs₁ hN₁W
  refine ⟨_, _, (isq_iff _ _ _).2 ⟨hs₀, fun h => hne₁ ?_⟩,
    sqIso_trans hs₁.le hiso₁ (sqIso_symm hs₀ hs₁ hiso₀)⟩
  refine le_antisymm (fun y hy => ?_) hs₁.le
  obtain ⟨x, rfl⟩ := hN₁W hy
  have : x ∈ N₁.comap (ι a) := hy
  rw [h] at this
  exact this

/-- Occurrence in degree at most two is invariant under isomorphism of subquotients. -/
theorem deg_of_sqIso {js : List cp.ι} {N P N' P' : Submodule (ZMod p) T}
    (hs : SQ (fun g => ρT g) N P) (hs' : SQ (fun g => ρT g) N' P')
    (hiso : SQIso (fun g => ρT g) N P (fun g => ρT g) N' P')
    (hd : Cited.OccursDeg2Fp cp js ρT N' P') : Cited.OccursDeg2Fp cp js ρT N P := by
  rcases hd with htriv | ⟨i, hi, b, X, iX, mX, ρX, hX, N'', P'', hsq, hiso'⟩ |
    ⟨i, hi, i', hi', b, b', X, Y, iX, mX, iY, mY, ρX, ρY, hX, hY, N'', P'', hsq, hiso'⟩
  · exact Or.inl fun g => fix_of_sqIso hs.invN hiso (htriv g)
  · exact Or.inr (Or.inl ⟨i, hi, b, X, iX, mX, ρX, hX, N'', P'', hsq,
      sqIso_trans hs'.le hiso hiso'⟩)
  · exact Or.inr (Or.inr ⟨i, hi, i', hi', b, b', X, Y, iX, mX, iY, mY, ρX, ρY, hX, hY, N'', P'',
      hsq, sqIso_trans hs'.le hiso hiso'⟩)

include he in
/-- **The socle of `T/J` has no constituent of degree at most two** (`tensor:insertion-support` (ii), for a target whose third position lies on another factor). The
constituents of degree at most two are trivial on `G_j` or on `G_k`, which have no fixed vectors
in `T/J` (`mem_jSub_of_fix_left`, `mem_jSub_of_fix_right`), or contain a natural module of `G_j`,
which does not map to `T/J` (`mem_jSub_of_nat_map`, from the square socle exclusion `hSb`). -/
theorem soc_not_deg2 (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {j k : cp.ι}
    (hjk : j ≠ k) {js : List cp.ι} (hjs : ∀ i ∈ js, i = j ∨ i = k)
    [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B] (hA : DepOn ρA j) {bk : Bool}
    (hB : Cited.IsNatFp cp k bk ρB)
    (hSb : ∀ (b : Bool) (X : Type) [AddCommGroup X] [Module (ZMod p) X]
      (ρX : Representation (ZMod p) cp.Cover X), Cited.IsNatFp cp j b ρX →
      ∀ f : X →ₗ[ZMod p] A, (∀ x v, f (ρX x v) - ρA x (f v) ∈ ρA.invariants) →
        ∀ v, f v ∈ ρA.invariants)
    {S : Submodule (ZMod p) T} (hs : SQ (fun g => ρT g) S (jSub ρA e)) (hne : S ≠ jSub ρA e) :
    ¬Cited.OccursDeg2Fp cp js ρT S (jSub ρA e) := by
  obtain ⟨eB, heB⟩ := natAct_of hB
  have hBd : DepOn ρB k := depOn_of heB
  have hBj : ∀ a, ρB (sgl cp j a) = 1 := fun a => hBd.single_ne hjk.symm a
  have hAk : ∀ a, ρA (sgl cp k a) = 1 := fun a => hA.single_ne hjk a
  have hperf : commutator ↥(cp.factors[j]).group = ⊤ :=
    Cl2.group_perfect (hcp.factors _ (List.getElem_mem j.2)).1 (hst _ (List.getElem_mem j.2))
  have hB0 := fp_h0Zero_single hcp hst heB
  have hleft : (∀ a, ∀ x ∈ S, ρT (sgl cp j a) x - x ∈ jSub ρA e) → False := fun h =>
    hne (le_antisymm (fun x hx => mem_jSub_of_fix_left e he hperf hA hBj x fun a => h a x hx)
      hs.le)
  have hright : (∀ a, ∀ x ∈ S, ρT (sgl cp k a) x - x ∈ jSub ρA e) → False := fun h =>
    hne (le_antisymm (fun x hx => mem_jSub_of_fix_right e he hAk hB0 x fun a => h a x hx) hs.le)
  -- a pair of a natural module of `G_j` and a module of `G_k`
  have hpair : ∀ (b b' : Bool) (X Y : Type) [AddCommGroup X] [Module (ZMod p) X]
      [AddCommGroup Y] [Module (ZMod p) Y] (ρX : Representation (ZMod p) cp.Cover X)
      (ρY : Representation (ZMod p) cp.Cover Y), Cited.IsNatFp cp j b ρX →
      Cited.IsNatFp cp k b' ρY → ∀ N P, IsSimpleSubquot (ρX.tprod ρY) N P →
      SubquotIso ρT S (jSub ρA e) (ρX.tprod ρY) N P → False := by
    intro b b' X Y _ _ _ _ ρX ρY hX hY N P hsq hiso
    obtain ⟨eX, heX⟩ := natAct_of hX
    obtain ⟨eY, heY⟩ := natAct_of hY
    have := finiteDimensional_of hcp eX
    have := finiteDimensional_of hcp eY
    have := natRep_nontrivial hcp hst eX
    obtain ⟨hsq', hne'⟩ := (isq_iff _ _ _).1 hsq
    obtain ⟨f₀, hf₀N, hf₀P, hf₀e⟩ := nat_in_sq (natRep_simple hcp hst heX) (depOn_of heX)
      (fun a => (depOn_of heY).single_ne hjk.symm a) hsq'.invN hsq'.invP
      (lt_of_le_of_ne hsq'.le (Ne.symm hne'))
    obtain ⟨g, hgN, hgP, -, hge⟩ := sqIso_symm hs hsq' hiso
    have key := mem_jSub_of_nat_map e he hA hBj (depOn_of heX) (hSb b X ρX hX) (g ∘ₗ f₀)
      (fun a v => by
        have e1 : (g ∘ₗ f₀) (ρX (sgl cp j a) v) - ρT (sgl cp j a) ((g ∘ₗ f₀) v) =
            g (f₀ (ρX (sgl cp j a) v) - (ρX.tprod ρY) (sgl cp j a) (f₀ v)) +
              (g ((ρX.tprod ρY) (sgl cp j a) (f₀ v)) - ρT (sgl cp j a) (g (f₀ v))) := by
          rw [LinearMap.comp_apply, LinearMap.comp_apply, map_sub]
          abel
        rw [e1]
        exact Submodule.add_mem _ ((hgP _ (N.sub_mem (hf₀N _) (hsq'.invN _ _ (hf₀N v)))).2
          (hf₀e a v)) (hge _ _ (hf₀N v)))
    obtain ⟨v, hv⟩ := exists_ne (0 : X)
    exact hv (hf₀P v ((hgP _ (hf₀N v)).1 (key v)))
  intro hdeg
  rcases hdeg with htriv | ⟨i, hi, b, X, iX, mX, ρX, hX, N'', P'', hsq, hiso⟩ |
    ⟨i, hi, i', hi', b, b', X, Y, iX, mX, iY, mY, ρX, ρY, hX, hY, N'', P'', hsq, hiso⟩
  · exact hleft fun a => htriv _
  · obtain ⟨eX, heX⟩ := natAct_of hX
    rcases hjs i hi with rfl | rfl
    · refine hright fun a => fix_of_sqIso hs.invN hiso fun y _ => ?_
      rw [(depOn_of heX).single_ne hjk a, one_apply_eq_self, sub_self]
      exact Submodule.zero_mem _
    · refine hleft fun a => fix_of_sqIso hs.invN hiso fun y _ => ?_
      rw [(depOn_of heX).single_ne hjk.symm a, one_apply_eq_self, sub_self]
      exact Submodule.zero_mem _
  · obtain ⟨eX, heX⟩ := natAct_of hX
    obtain ⟨eY, heY⟩ := natAct_of hY
    have hXd := depOn_of heX
    have hYd := depOn_of heY
    rcases hjs i hi with rfl | rfl <;> rcases hjs i' hi' with rfl | rfl
    · refine hright fun a => fix_of_sqIso hs.invN hiso fun y _ => ?_
      rw [Representation.tprod_apply, hXd.single_ne hjk a, hYd.single_ne hjk a,
        Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply,
        sub_self]
      exact Submodule.zero_mem _
    · exact hpair b b' X Y ρX ρY hX hY N'' P'' hsq hiso
    · obtain ⟨hsq', hne'⟩ := (isq_iff _ _ _).1 hsq
      set Φ := TensorProduct.comm (ZMod p) X Y
      have hΦ : ∀ g t, Φ ((ρX.tprod ρY) g t) = (ρY.tprod ρX) g (Φ t) := tensorComm_equiv ρX ρY
      have hiso₂ := sqIso_of_equiv (A := fun g => (ρX.tprod ρY) g)
        (B := fun g => (ρY.tprod ρX) g) Φ hΦ N'' P''
      have hs₂ := hsq'.of_sqIso hiso₂ (Submodule.map_mono hsq'.le) (inv_map_equiv Φ hΦ hsq'.invN)
        (inv_map_equiv Φ hΦ hsq'.invP)
      exact hpair b' b Y X ρY ρX hY hX _ _ ((isq_iff _ _ _).2 ⟨hs₂, ne_of_sqIso hsq' hne' hiso₂⟩)
        (sqIso_trans hsq'.le hiso hiso₂)
    · refine hleft fun a => fix_of_sqIso hs.invN hiso fun y _ => ?_
      rw [Representation.tprod_apply, hXd.single_ne hjk.symm a, hYd.single_ne hjk.symm a,
        Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_apply,
        sub_self]
      exact Submodule.zero_mem _

include he in
/-- **Detection for the partition `2 + 1`, abstract form** (`cubic:socle-witness`, the socle
argument): with `T ≅ A ⊗ B`, `J = A^G ⊗ B`, the square socle exclusion `hSb` and an actual
submodule `Q` with exactly one composition type outside degree two (`hwit`), a nonzero simple
subquotient `N/P` of `T` outside degree two embeds in `T/J`. -/
theorem core_detect (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {j k : cp.ι}
    (hjk : j ≠ k) {js : List cp.ι} (hjs : ∀ i ∈ js, i = j ∨ i = k) (hk : k ∈ js)
    [FiniteDimensional (ZMod p) A] [FiniteDimensional (ZMod p) B] (hA : DepOn ρA j) {bk : Bool}
    (hB : Cited.IsNatFp cp k bk ρB)
    (hSb : ∀ (b : Bool) (X : Type) [AddCommGroup X] [Module (ZMod p) X]
      (ρX : Representation (ZMod p) cp.Cover X), Cited.IsNatFp cp j b ρX →
      ∀ f : X →ₗ[ZMod p] A, (∀ x v, f (ρX x v) - ρA x (f v) ∈ ρA.invariants) →
        ∀ v, f v ∈ ρA.invariants)
    {N P : Submodule (ZMod p) T} (hs : SQ (fun g => ρT g) N P) (hne : N ≠ P)
    (hnd : ¬Cited.OccursDeg2Fp cp js ρT N P)
    (hwit : ∃ Q : Submodule (ZMod p) T, (∀ g, ∀ x ∈ Q, ρT g x ∈ Q) ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρT N' P' ∧ SubquotIso ρT N' P' ρT N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρT N' P' →
        Cited.OccursDeg2Fp cp js ρT N' P' ∨ SubquotIso ρT N' P' ρT N P) :
    ∃ φ, Emb (fun g => ρT g) (fun g => ρT g) N P (jSub ρA e) φ := by
  have : FiniteDimensional (ZMod p) T := LinearEquiv.finiteDimensional e
  obtain ⟨Q, hQ, ⟨N', P', hN'Q, hsN', hiso⟩, hone⟩ := hwit
  obtain ⟨hsN'', hneN'⟩ := (isq_iff _ _ _).1 hsN'
  exact socle_argument (A := fun g => ρT g) (fun N P => Cited.OccursDeg2Fp cp js ρT N P)
    (fun N P N' P' hs hs' hiso hd => deg_of_sqIso hs hs' hiso hd) (jSub_inv e he)
    (fun N P hNJ hs hne => by
      obtain ⟨N', P', hsq, hiso⟩ := jSub_sq e he hNJ hs hne
      exact Or.inr (Or.inl ⟨k, hk, bk, B, inferInstance, inferInstance, ρB, hB, N', P', hsq,
        hiso⟩))
    (fun Z hs hne => soc_not_deg2 e he hcp hst hjk hjs hA hB hSb hs hne) hs hne hnd hQ
    ⟨N', P', hN'Q, hsN'', hneN', hiso⟩
    (fun N' P' hN'Q hsN' hneN' => hone N' P' hN'Q ((isq_iff _ _ _).2 ⟨hsN', hneN'⟩))

end Socle

section Arrange

variable {p : ℕ} [Fact p.Prime] {cp : CentralProductPres} {V₁ V₂ V₃ : Type}
  [AddCommGroup V₁] [Module (ZMod p) V₁] [AddCommGroup V₂] [Module (ZMod p) V₂]
  [AddCommGroup V₃] [Module (ZMod p) V₃]
  {ρ₁ : Representation (ZMod p) cp.Cover V₁} {ρ₂ : Representation (ZMod p) cp.Cover V₂}
  {ρ₃ : Representation (ZMod p) cp.Cover V₃}

/-- The square socle exclusion for a pair of natural modules of one factor (`square_hom_inv`), in
the form used by `core_detect`. -/
theorem sb_pair (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {Va Vb : Type}
    [AddCommGroup Va] [Module (ZMod p) Va] [AddCommGroup Vb] [Module (ZMod p) Vb]
    {ρa : Representation (ZMod p) cp.Cover Va} {ρb : Representation (ZMod p) cp.Cover Vb}
    {j : cp.ι} {ba bb : Bool} (ha : Cited.IsNatFp cp j ba ρa) (hb : Cited.IsNatFp cp j bb ρb) :
    ∀ (b : Bool) (X : Type) [AddCommGroup X] [Module (ZMod p) X]
      (ρX : Representation (ZMod p) cp.Cover X), Cited.IsNatFp cp j b ρX →
      ∀ f : X →ₗ[ZMod p] Va ⊗[ZMod p] Vb,
        (∀ x v, f (ρX x v) - (ρa.tprod ρb) x (f v) ∈ (ρa.tprod ρb).invariants) →
        ∀ v, f v ∈ (ρa.tprod ρb).invariants :=
  fun _ _ _ _ _ hX f hf => square_hom_inv hcp hst hX ha hb f hf

/-- **Third position on its own factor**: `j₁ = j₂ = j ≠ k = j₃`, `T = (V₁ ⊗ V₂) ⊗ V₃`. -/
theorem detect_three (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {j k : cp.ι}
    (hjk : j ≠ k) {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp j b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp j b₂ ρ₂) (h₃ : Cited.IsNatFp cp k b₃ ρ₃)
    {N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃))}
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) N P) (hne : N ≠ P)
    (hnd : ¬Cited.OccursDeg2Fp cp [j, j, k] (cubeRep ρ₁ ρ₂ ρ₃) N P) :
    ∃ φ, Emb (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) N P
      (pairingSub ρ₁ ρ₂ ρ₃) φ := by
  obtain ⟨e₁, he₁⟩ := natAct_of h₁
  obtain ⟨e₂, he₂⟩ := natAct_of h₂
  obtain ⟨e₃, he₃⟩ := natAct_of h₃
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have d₁ := depOn_of he₁
  have d₂ := depOn_of he₂
  have d₃ := depOn_of he₃
  have f₃ := fp_h0Zero_single hcp hst he₃
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (sgl cp k) (fun a => d₂.single_ne hjk a) f₃
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (sgl cp k) (fun a => d₁.single_ne hjk a) f₃
  set e := TensorProduct.assoc (ZMod p) V₁ V₂ V₃
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ = jSub (ρ₁.tprod ρ₂) e := by
    rw [pairingSub_eq_sup, hB₁, hB₂, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
      LinearMap.range_zero, bot_sup_eq]
    rw [LinearMap.range_comp]
    rfl
  have he : ∀ x t, e (TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ x) t) =
      cubeRep ρ₁ ρ₂ ρ₃ x (e t) := by
    intro x t
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₂) x) (ρ₃ x) =
        cubeRep ρ₁ ρ₂ ρ₃ x ∘ₗ e.toLinearMap from LinearMap.congr_fun h t
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply]
  have hwit := W10Ax.cubic_witness_two_one hcp hst ρ₁ ρ₂ ρ₃ j j k b₁ b₂ b₃ h₁ h₂ h₃
    (fun h => hjk h.2.symm) (Or.inl rfl) N P ((isq_iff _ _ _).2 ⟨hs, hne⟩) hnd
  rw [hJ]
  exact core_detect e he hcp hst hjk (js := [j, j, k]) (by simp) (by simp)
    (depOn_tprod d₁ d₂) h₃ (sb_pair hcp hst h₁ h₂) hs hne hnd hwit

/-- **Second position on its own factor**: `j₁ = j₃ = j ≠ k = j₂`, `T ≅ (V₁ ⊗ V₃) ⊗ V₂`. -/
theorem detect_two (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {j k : cp.ι}
    (hjk : j ≠ k) {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp j b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp k b₂ ρ₂) (h₃ : Cited.IsNatFp cp j b₃ ρ₃)
    {N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃))}
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) N P) (hne : N ≠ P)
    (hnd : ¬Cited.OccursDeg2Fp cp [j, k, j] (cubeRep ρ₁ ρ₂ ρ₃) N P) :
    ∃ φ, Emb (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) N P
      (pairingSub ρ₁ ρ₂ ρ₃) φ := by
  obtain ⟨e₁, he₁⟩ := natAct_of h₁
  obtain ⟨e₂, he₂⟩ := natAct_of h₂
  obtain ⟨e₃, he₃⟩ := natAct_of h₃
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have d₁ := depOn_of he₁
  have d₂ := depOn_of he₂
  have d₃ := depOn_of he₃
  have f₂ := fp_h0Zero_single hcp hst he₂
  have hB₁ : pB₁ ρ₂ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (sgl cp k) f₂ (fun a => d₃.single_ne hjk a)
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ :=
    tprod_invariants_eq_bot_right _ _ (sgl cp k) (fun a => d₁.single_ne hjk a) f₂
  set e := (TensorProduct.assoc (ZMod p) V₁ V₃ V₂).trans
    (LinearEquiv.lTensor V₁ (TensorProduct.comm (ZMod p) V₃ V₂))
  have hκ : (kappa₂ : _ →ₗ[ZMod p] V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃)) = e.toLinearMap :=
    TensorProduct.ext_threefold fun a b c => by simp [kappa₂, e]
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ = jSub (ρ₁.tprod ρ₃) e := by
    rw [pairingSub_eq_sup, hB₁, hB₃, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.lTensor_zero, LinearMap.rTensor_zero, LinearMap.comp_zero,
      LinearMap.range_zero, sup_bot_eq, bot_sup_eq]
    rw [LinearMap.range_comp, hκ]
    rfl
  have he : ∀ x t, e (TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ x) t) =
      cubeRep ρ₁ ρ₂ ρ₃ x (e t) := by
    intro x t
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₁.tprod ρ₃) x) (ρ₂ x) =
        cubeRep ρ₁ ρ₂ ρ₃ x ∘ₗ e.toLinearMap from LinearMap.congr_fun h t
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply]
  have hwit := W10Ax.cubic_witness_two_one hcp hst ρ₁ ρ₂ ρ₃ j k j b₁ b₂ b₃ h₁ h₂ h₃
    (fun h => hjk h.1.symm) (Or.inr (Or.inl rfl)) N P ((isq_iff _ _ _).2 ⟨hs, hne⟩) hnd
  rw [hJ]
  exact core_detect e he hcp hst hjk (js := [j, k, j]) (by simp) (by simp)
    (depOn_tprod d₁ d₃) h₂ (sb_pair hcp hst h₁ h₃) hs hne hnd hwit

/-- **First position on its own factor**: `j₂ = j₃ = j ≠ k = j₁`, `T ≅ (V₂ ⊗ V₃) ⊗ V₁`. -/
theorem detect_one (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable) {j k : cp.ι}
    (hjk : j ≠ k) {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp k b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp j b₂ ρ₂) (h₃ : Cited.IsNatFp cp j b₃ ρ₃)
    {N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃))}
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) N P) (hne : N ≠ P)
    (hnd : ¬Cited.OccursDeg2Fp cp [k, j, j] (cubeRep ρ₁ ρ₂ ρ₃) N P) :
    ∃ φ, Emb (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) N P
      (pairingSub ρ₁ ρ₂ ρ₃) φ := by
  obtain ⟨e₁, he₁⟩ := natAct_of h₁
  obtain ⟨e₂, he₂⟩ := natAct_of h₂
  obtain ⟨e₃, he₃⟩ := natAct_of h₃
  have := finiteDimensional_of hcp e₁
  have := finiteDimensional_of hcp e₂
  have := finiteDimensional_of hcp e₃
  have d₁ := depOn_of he₁
  have d₂ := depOn_of he₂
  have d₃ := depOn_of he₃
  have f₁ := fp_h0Zero_single hcp hst he₁
  have hB₂ : pB₂ ρ₁ ρ₃ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (sgl cp k) f₁ (fun a => d₃.single_ne hjk a)
  have hB₃ : pB₃ ρ₁ ρ₂ = ⊥ :=
    tprod_invariants_eq_bot_left _ _ (sgl cp k) f₁ (fun a => d₂.single_ne hjk a)
  set e := TensorProduct.comm (ZMod p) (V₂ ⊗[ZMod p] V₃) V₁
  have hJ : pairingSub ρ₁ ρ₂ ρ₃ = jSub (ρ₂.tprod ρ₃) e := by
    rw [pairingSub_eq_sup, hB₂, hB₃, submodule_bot_subtype, submodule_bot_subtype]
    simp only [LinearMap.rTensor_zero, LinearMap.comp_zero, LinearMap.range_zero, sup_bot_eq]
    rw [← LinearMap.comm_comp_rTensor_comp_comm_eq, LinearMap.range_comp,
      LinearEquiv.range_comp]
    rfl
  have he : ∀ x t, e (TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ x) t) =
      cubeRep ρ₁ ρ₂ ρ₃ x (e t) := by
    intro x t
    suffices h : e.toLinearMap ∘ₗ TensorProduct.map ((ρ₂.tprod ρ₃) x) (ρ₁ x) =
        cubeRep ρ₁ ρ₂ ρ₃ x ∘ₗ e.toLinearMap from LinearMap.congr_fun h t
    refine TensorProduct.ext_threefold fun a b c => ?_
    simp [e, cubeRep, Representation.tprod_apply]
  have hwit := W10Ax.cubic_witness_two_one hcp hst ρ₁ ρ₂ ρ₃ k j j b₁ b₂ b₃ h₁ h₂ h₃
    (fun h => hjk h.1) (Or.inr (Or.inr rfl)) N P ((isq_iff _ _ _).2 ⟨hs, hne⟩) hnd
  rw [hJ]
  exact core_detect e he hcp hst hjk (js := [k, j, j]) (by simp) (by simp)
    (depOn_tprod d₂ d₃) h₁ (sb_pair hcp hst h₂ h₃) hs hne hnd hwit

/-- **Detection over `F_p` for the partition `2 + 1`** (`cubic:socle-witness`, `cubic:detection`):
two of the positions on one factor, the third on another; every nonzero simple subquotient of
`T = V₁ ⊗ V₂ ⊗ V₃` that does not occur in degree at most two embeds in `T/J(T)`. -/
theorem two_one_detect (hcp : cp.Valid p) (hst : ∀ F ∈ cp.factors, F.Stable)
    {j₁ j₂ j₃ : cp.ι} {b₁ b₂ b₃ : Bool} (h₁ : Cited.IsNatFp cp j₁ b₁ ρ₁)
    (h₂ : Cited.IsNatFp cp j₂ b₂ ρ₂) (h₃ : Cited.IsNatFp cp j₃ b₃ ρ₃)
    (hj : ¬(j₂ = j₁ ∧ j₃ = j₁)) (hj₂ : j₁ = j₂ ∨ j₁ = j₃ ∨ j₂ = j₃)
    {N P : Submodule (ZMod p) (V₁ ⊗[ZMod p] (V₂ ⊗[ZMod p] V₃))}
    (hs : SQ (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) N P) (hne : N ≠ P)
    (hnd : ¬Cited.OccursDeg2Fp cp [j₁, j₂, j₃] (cubeRep ρ₁ ρ₂ ρ₃) N P) :
    ∃ φ, Emb (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) (fun g => cubeRep ρ₁ ρ₂ ρ₃ g) N P
      (pairingSub ρ₁ ρ₂ ρ₃) φ := by
  rcases hj₂ with h | h | h
  · subst h
    exact detect_three hcp hst (fun h' => hj ⟨rfl, h'.symm⟩) h₁ h₂ h₃ hs hne hnd
  · subst h
    exact detect_two hcp hst (fun h' => hj ⟨h'.symm, rfl⟩) h₁ h₂ h₃ hs hne hnd
  · subst h
    exact detect_one hcp hst (fun h' => hj ⟨h', h'⟩) h₁ h₂ h₃ hs hne hnd

end Arrange

end GroupIso.W9Cubic
