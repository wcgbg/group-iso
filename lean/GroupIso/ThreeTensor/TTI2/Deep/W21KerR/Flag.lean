import GroupIso.MatrixGroup.LC.SelGroup

/-!
# Flags with layers moved by at most one component

Generic bookkeeping for `W20KerR.orig_blocks` (`thm:large-component`, items 1, 2 and 4, on the
original spaces, `thm:large-component`, as used at `tensor:restriction-c-r`). A group `Γ` acts
linearly on an `F_p`-module `M` through `act`; `O ≤ Γ` and `Q_1, …, Q_r ≤ Γ` are subgroups.

* `NatLayer act Q j A B`: the layer `B/A` is, through an additive map `ψ : K^m → M`, the natural
  module of a homomorphism `π : Q_j → GL(m, K)` whose image is a classical group in natural
  coordinates (`K` a finite field of characteristic `p`).
* `GoodLayer act O Q A B`: `O` acts trivially on `B/A`, and at most one `Q_j` acts nontrivially,
  either with an alternating central quotient of `Q_j/O` or through a natural layer.
* `GoodFlag act O Q A B`: a `Q`-invariant flag from `A` to `B` whose layers are good.
* `goodFlag_refl`, `goodFlag_single`, `goodFlag_trans`, `goodFlag_chain`: flags concatenate.
* `goodFlag_sup`: a good flag from `A` to `B` gives one from `A + P` to `B + P` when `P` is
  invariant and `B ∩ P ≤ A`.
* `goodFlag_comap`: a good flag from `A` to `B` pulls back along an equivariant map
  `ι : U → M` when `B ≤ ι(U) + A`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W21KerR

open GroupIso.MatrixGroup GroupIso.MatrixGroup.LCSel Matrix

section Defs

variable {p : ℕ} {Γ M : Type*} [Group Γ] [AddCommGroup M] [Module (ZMod p) M]
  (act : Γ → M →ₗ[ZMod p] M) (O : Subgroup Γ) {r : ℕ} (Q : Fin r → Subgroup Γ)

/-- The layer `B/A` is the natural module of a classical group `π(Q_j)` through `ψ`. -/
def NatLayer (j : Fin r) (A B : Submodule (ZMod p) M) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : CharP K p) (m : ℕ)
    (π : ↥(Q j) →* GL (Fin m) K) (ψ : (Fin m → K) →+ M),
    IsClassicalMatrixGroup 0 0 π.range ∧ (∀ y, ψ y ∈ B) ∧
    (∀ y, ψ y ∈ A → y = 0) ∧
    (∀ u ∈ B, ∃ y, u - ψ y ∈ A) ∧
    ∀ (q : ↥(Q j)) y,
      act q (ψ y) - ψ (((π q : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ y) ∈ A

/-- `O` acts trivially on `B/A`, and at most one `Q_j` acts nontrivially, either with an
alternating central quotient of `Q_j/O` or through a natural layer. -/
def GoodLayer (A B : Submodule (ZMod p) M) : Prop :=
  (∀ o ∈ O, ∀ v ∈ B, act o v - v ∈ A) ∧
    ∃ ι : Option (Fin r),
      (∀ j, ι ≠ some j → ∀ q ∈ Q j, ∀ v ∈ B, act q v - v ∈ A) ∧
      ∀ j, ι = some j → ¬ CQNonalt (Q j) O ∨ NatLayer act Q j A B

/-- `A` is invariant under every `Q_j`. -/
def QInv (A : Submodule (ZMod p) M) : Prop := ∀ j, ∀ q ∈ Q j, ∀ v ∈ A, act q v ∈ A

/-- A `Q`-invariant flag from `A` to `B` with good layers. -/
def GoodFlag (A B : Submodule (ZMod p) M) : Prop :=
  ∃ (n : ℕ) (Fl : ℕ → Submodule (ZMod p) M), Fl 0 = A ∧ Fl n = B ∧
    (∀ i < n, Fl i ≤ Fl (i + 1)) ∧ (∀ i ≤ n, QInv act Q (Fl i)) ∧
    ∀ i < n, GoodLayer act O Q (Fl i) (Fl (i + 1))

end Defs

section Combine

variable {p : ℕ} {Γ M : Type*} [Group Γ] [AddCommGroup M] [Module (ZMod p) M]
  {act : Γ → M →ₗ[ZMod p] M} {O : Subgroup Γ} {r : ℕ} {Q : Fin r → Subgroup Γ}

theorem flag_le_of_mono {Fl : ℕ → Submodule (ZMod p) M} {n : ℕ}
    (hmono : ∀ i < n, Fl i ≤ Fl (i + 1)) : ∀ i j, i ≤ j → j ≤ n → Fl i ≤ Fl j := by
  intro i j hij hjn
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h | h
    · exact (ih (by omega) (by omega)).trans (hmono j (by omega))
    · rw [show i = j + 1 by omega]

theorem GoodFlag.le {A B : Submodule (ZMod p) M} (h : GoodFlag act O Q A B) : A ≤ B := by
  obtain ⟨n, Fl, h0, hn, hmono, -, -⟩ := h
  rw [← h0, ← hn]
  exact flag_le_of_mono hmono 0 n (Nat.zero_le _) le_rfl

theorem GoodFlag.qinv_left {A B : Submodule (ZMod p) M} (h : GoodFlag act O Q A B) :
    QInv act Q A := by
  obtain ⟨n, Fl, h0, -, -, hinv, -⟩ := h
  rw [← h0]; exact hinv 0 (Nat.zero_le _)

theorem GoodFlag.qinv_right {A B : Submodule (ZMod p) M} (h : GoodFlag act O Q A B) :
    QInv act Q B := by
  obtain ⟨n, Fl, -, hn, -, hinv, -⟩ := h
  rw [← hn]; exact hinv n le_rfl

theorem goodFlag_refl {A : Submodule (ZMod p) M} (hA : QInv act Q A) : GoodFlag act O Q A A :=
  ⟨0, fun _ => A, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ => hA,
    fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

theorem goodFlag_single {A B : Submodule (ZMod p) M} (hAB : A ≤ B) (hA : QInv act Q A)
    (hB : QInv act Q B) (h : GoodLayer act O Q A B) : GoodFlag act O Q A B := by
  refine ⟨1, fun i => if i = 0 then A else B, rfl, rfl, fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · obtain rfl : i = 0 := by omega
    simpa using hAB
  · by_cases h0 : i = 0
    · simp only [h0, ite_true]; exact hA
    · simp only [h0, ite_false]; exact hB
  · obtain rfl : i = 0 := by omega
    simpa using h

theorem goodFlag_trans {A B C : Submodule (ZMod p) M} (h₁ : GoodFlag act O Q A B)
    (h₂ : GoodFlag act O Q B C) : GoodFlag act O Q A C := by
  obtain ⟨n, Fl, h0, hn, hmono, hinv, hgood⟩ := h₁
  obtain ⟨n', Fl', h0', hn', hmono', hinv', hgood'⟩ := h₂
  refine ⟨n + n', fun i => if i ≤ n then Fl i else Fl' (i - n), by simp [h0], ?_, ?_, ?_, ?_⟩
  · by_cases hn0 : n' = 0
    · subst hn0; simp only [Nat.add_zero, le_refl, ite_true]; rw [hn, ← h0', ← hn']
    · simp only [show ¬ n + n' ≤ n by omega, ite_false, Nat.add_sub_cancel_left]; exact hn'
  · intro i hi
    by_cases h1 : i + 1 ≤ n
    · simp only [h1, show i ≤ n by omega, ite_true]; exact hmono i h1
    · by_cases h2 : i = n
      · subst h2
        simp only [le_refl, ite_true, h1, ite_false]
        rw [hn, show i + 1 - i = 0 + 1 by omega, ← h0']
        exact hmono' 0 (by omega)
      · simp only [show ¬ i ≤ n by omega, h1, ite_false]
        rw [show i + 1 - n = (i - n) + 1 by omega]
        exact hmono' _ (by omega)
  · intro i hi
    by_cases h1 : i ≤ n
    · simp only [h1, ite_true]; exact hinv i h1
    · simp only [h1, ite_false]; exact hinv' _ (by omega)
  · intro i hi
    by_cases h1 : i + 1 ≤ n
    · simp only [h1, show i ≤ n by omega, ite_true]; exact hgood i h1
    · by_cases h2 : i = n
      · subst h2
        simp only [le_refl, ite_true, h1, ite_false]
        rw [hn, show i + 1 - i = 0 + 1 by omega, ← h0']
        exact hgood' 0 (by omega)
      · simp only [show ¬ i ≤ n by omega, h1, ite_false]
        rw [show i + 1 - n = (i - n) + 1 by omega]
        exact hgood' _ (by omega)

theorem goodFlag_chain (F : ℕ → Submodule (ZMod p) M) (hF0 : QInv act Q (F 0)) :
    ∀ n, (∀ i < n, GoodFlag act O Q (F i) (F (i + 1))) → GoodFlag act O Q (F 0) (F n) := by
  intro n
  induction n with
  | zero => intro _; exact goodFlag_refl hF0
  | succ n ih =>
    intro h
    exact goodFlag_trans (ih fun i hi => h i (by omega)) (h n (by omega))

end Combine

section Sup

variable {p : ℕ} {Γ M : Type*} [Group Γ] [AddCommGroup M] [Module (ZMod p) M]
  {act : Γ → M →ₗ[ZMod p] M} {O : Subgroup Γ} {r : ℕ} {Q : Fin r → Subgroup Γ}

theorem qinv_sup {A P : Submodule (ZMod p) M} (hA : QInv act Q A) (hP : QInv act Q P) :
    QInv act Q (A ⊔ P) := by
  intro j q hq v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add]
  exact Submodule.add_mem_sup (hA j q hq a ha) (hP j q hq b hb)

omit [Group Γ] in
/-- Triviality on a layer passes to the layer `(B + P)/(A + P)`. -/
theorem triv_sup {A B P : Submodule (ZMod p) M} {g : Γ} (hP : ∀ v ∈ P, act g v ∈ P)
    (h : ∀ v ∈ B, act g v - v ∈ A) : ∀ v ∈ B ⊔ P, act g v - v ∈ A ⊔ P := by
  intro v hv
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
  have e : act g (b + c) - (b + c) = (act g b - b) + (act g c - c) := by rw [map_add]; abel
  rw [e]
  exact Submodule.add_mem_sup (h b hb) (P.sub_mem (hP c hc) hc)

/-- A good layer `B/A` gives the good layer `(B + P)/(A + P)` when `P` is invariant and
`B ∩ P ≤ A`. -/
theorem goodLayer_sup {A B P : Submodule (ZMod p) M} (hAB : A ≤ B)
    (hPO : ∀ o ∈ O, ∀ v ∈ P, act o v ∈ P)
    (hPQ : QInv act Q P) (hdisj : B ⊓ P ≤ A) (h : GoodLayer act O Q A B) :
    GoodLayer act O Q (A ⊔ P) (B ⊔ P) := by
  obtain ⟨hO, ι, hQ, hnat⟩ := h
  refine ⟨fun o ho => triv_sup (hPO o ho) (hO o ho), ι,
    fun j hj q hq => triv_sup (hPQ j q hq) (hQ j hj q hq), fun j hj => ?_⟩
  rcases hnat j hj with h | ⟨K, _, _, _, m, π, ψ, hcl, h1, h2, h3, h4⟩
  · exact Or.inl h
  refine Or.inr ⟨K, inferInstance, inferInstance, inferInstance, m, π, ψ, hcl,
    fun y => Submodule.mem_sup_left (h1 y), fun y hy => ?_, fun u hu => ?_,
    fun q y => Submodule.mem_sup_left (h4 q y)⟩
  · obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.1 hy
    have hce : c = ψ y - a := by rw [← hac]; abel
    have hcB : c ∈ B := by rw [hce]; exact B.sub_mem (h1 y) (hAB ha)
    have hcA : c ∈ A := hdisj ⟨hcB, hc⟩
    apply h2
    rw [← hac]
    exact A.add_mem ha hcA
  · obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨y, hy⟩ := h3 b hb
    refine ⟨y, ?_⟩
    have e : b + c - ψ y = (b - ψ y) + c := by abel
    rw [e]
    exact Submodule.add_mem_sup hy hc

/-- A good flag from `A` to `B` gives one from `A + P` to `B + P` when `P` is invariant and
`B ∩ P ≤ A`. -/
theorem goodFlag_sup {A B P : Submodule (ZMod p) M} (hPO : ∀ o ∈ O, ∀ v ∈ P, act o v ∈ P)
    (hPQ : QInv act Q P) (hdisj : B ⊓ P ≤ A) (h : GoodFlag act O Q A B) :
    GoodFlag act O Q (A ⊔ P) (B ⊔ P) := by
  obtain ⟨n, Fl, h0, hn, hmono, hinv, hgood⟩ := h
  have hle : ∀ i ≤ n, A ≤ Fl i ∧ Fl i ≤ B := fun i hi => by
    rw [← h0, ← hn]
    exact ⟨flag_le_of_mono hmono 0 i (Nat.zero_le _) hi, flag_le_of_mono hmono i n hi le_rfl⟩
  refine ⟨n, fun i => Fl i ⊔ P, by simp only [h0], by simp only [hn],
    fun i hi => sup_le_sup_right (hmono i hi) _,
    fun i hi => qinv_sup (hinv i hi) hPQ, fun i hi => goodLayer_sup (hmono i hi) hPO hPQ ?_
      (hgood i hi)⟩
  exact (inf_le_inf_right P (hle (i + 1) hi).2).trans (hdisj.trans (hle i hi.le).1)

end Sup

section Comap

variable {p : ℕ} {Γ U M : Type*} [Group Γ] [AddCommGroup U] [Module (ZMod p) U]
  [AddCommGroup M] [Module (ZMod p) M]
  {actU : Γ → U →ₗ[ZMod p] U} {act : Γ → M →ₗ[ZMod p] M} {O : Subgroup Γ} {r : ℕ}
  {Q : Fin r → Subgroup Γ} (ι : U →ₗ[ZMod p] M)
  (heq : ∀ g u, act g (ι u) = ι (actU g u))

include heq in
theorem qinv_comap {A : Submodule (ZMod p) M} (hA : QInv act Q A) :
    QInv actU Q (A.comap ι) := by
  intro j q hq v hv
  show ι (actU q v) ∈ A
  rw [← heq]; exact hA j q hq _ hv

omit [Group Γ] in
include heq in
theorem triv_comap {A B : Submodule (ZMod p) M} {g : Γ} (h : ∀ v ∈ B, act g v - v ∈ A) :
    ∀ v ∈ B.comap ι, actU g v - v ∈ A.comap ι := by
  intro v hv
  show ι (actU g v - v) ∈ A
  rw [map_sub, ← heq]; exact h _ hv

/-- A lift through `ι` of an additive map into `B`, modulo `A`, when `B ≤ ι(U) + A`. -/
theorem exists_lift [Fact p.Prime] {A B : Submodule (ZMod p) M} (hAB : A ≤ B)
    (hB : B ≤ LinearMap.range ι ⊔ A)
    {X : Type*} [AddCommGroup X] (φ : X →+ M) (hφ : ∀ x, φ x ∈ B) :
    ∃ φU : X →+ U, ∀ x, ι (φU x) ∈ B ∧ ι (φU x) - φ x ∈ A := by
  classical
  let A' : Submodule (ZMod p) B := A.comap B.subtype
  let θ : (B.comap ι) →ₗ[ZMod p] (B ⧸ A') :=
    A'.mkQ.comp ((ι.domRestrict (B.comap ι)).codRestrict B fun u => u.2)
  have hθ : Function.Surjective θ := by
    rintro ⟨b, hb⟩
    obtain ⟨_, ⟨u, rfl⟩, a, ha, hua⟩ := Submodule.mem_sup.1 (hB hb)
    have hu : ι u ∈ B := by
      have : ι u = b - a := by rw [← hua]; abel
      rw [this]; exact B.sub_mem hb (hAB ha)
    refine ⟨⟨u, hu⟩, ?_⟩
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    show ι u - b ∈ A
    have : ι u - b = -a := by rw [← hua]; abel
    rw [this]; exact A.neg_mem ha
  obtain ⟨g, hg⟩ := θ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hθ)
  let f : X → U := fun x => (g (Submodule.Quotient.mk ⟨φ x, hφ x⟩) : U)
  have hf : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    simp only [f]
    rw [← Submodule.coe_add, ← map_add, ← Submodule.Quotient.mk_add]
    congr 3
    exact Subtype.ext (map_add φ x y)
  refine ⟨AddMonoidHom.mk' f hf, fun x => ⟨(g _).2, ?_⟩⟩
  have h1 := LinearMap.congr_fun hg (Submodule.Quotient.mk ⟨φ x, hφ x⟩)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
  have h2 : θ (g (Submodule.Quotient.mk ⟨φ x, hφ x⟩)) =
      Submodule.Quotient.mk ⟨ι (f x), (g _).2⟩ := rfl
  rw [h2, Submodule.Quotient.eq] at h1
  exact h1

include heq in
/-- A good layer pulls back along an equivariant map `ι` when `B ≤ ι(U) + A`. -/
theorem goodLayer_comap [Fact p.Prime] {A B : Submodule (ZMod p) M} (hAB : A ≤ B)
    (hA : QInv act Q A)
    (hB : B ≤ LinearMap.range ι ⊔ A) (h : GoodLayer act O Q A B) :
    GoodLayer actU O Q (A.comap ι) (B.comap ι) := by
  obtain ⟨hO, κ, hQ, hnat⟩ := h
  refine ⟨fun o ho => triv_comap ι heq (hO o ho), κ,
    fun j hj q hq => triv_comap ι heq (hQ j hj q hq), fun j hj => ?_⟩
  rcases hnat j hj with h | ⟨K, _, _, _, m, π, ψ, hcl, h1, h2, h3, h4⟩
  · exact Or.inl h
  obtain ⟨ψU, hψU⟩ := exists_lift ι hAB hB ψ h1
  refine Or.inr ⟨K, inferInstance, inferInstance, inferInstance, m, π, ψU, hcl,
    fun y => (hψU y).1, fun y hy => h2 y ?_, fun u hu => ?_, fun q y => ?_⟩
  · have e : ψ y = ι (ψU y) - (ι (ψU y) - ψ y) := by abel
    rw [e]; exact A.sub_mem hy (hψU y).2
  · obtain ⟨y, hy⟩ := h3 _ hu
    refine ⟨y, ?_⟩
    show ι (u - ψU y) ∈ A
    have e : ι (u - ψU y) = (ι u - ψ y) - (ι (ψU y) - ψ y) := by rw [map_sub]; abel
    rw [e]; exact A.sub_mem hy (hψU y).2
  · show ι (actU q (ψU y) - ψU _) ∈ A
    set y' := ((π q : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) *ᵥ y
    have e : ι (actU q (ψU y) - ψU y') = (act q (ψ y) - ψ y') +
        act q (ι (ψU y) - ψ y) - (ι (ψU y') - ψ y') := by
      rw [map_sub, ← heq, map_sub]; abel
    rw [e]
    exact A.sub_mem (A.add_mem (h4 q y) (hA j q q.2 _ (hψU y).2)) (hψU y').2

include heq in
/-- A good flag pulls back along an equivariant map `ι` when `B ≤ ι(U) + A`. -/
theorem goodFlag_comap [Fact p.Prime] {A B : Submodule (ZMod p) M}
    (hB : B ≤ LinearMap.range ι ⊔ A)
    (h : GoodFlag act O Q A B) : GoodFlag actU O Q (A.comap ι) (B.comap ι) := by
  obtain ⟨n, Fl, h0, hn, hmono, hinv, hgood⟩ := h
  have hle : ∀ i ≤ n, A ≤ Fl i ∧ Fl i ≤ B := fun i hi => by
    rw [← h0, ← hn]
    exact ⟨flag_le_of_mono hmono 0 i (Nat.zero_le _) hi, flag_le_of_mono hmono i n hi le_rfl⟩
  refine ⟨n, fun i => (Fl i).comap ι, by simp only [h0], by simp only [hn],
    fun i hi => Submodule.comap_mono (hmono i hi), fun i hi => qinv_comap ι heq (hinv i hi),
    fun i hi => goodLayer_comap ι heq (hmono i hi) (hinv i hi.le) ?_ (hgood i hi)⟩
  exact (hle (i + 1) hi).2.trans (hB.trans (sup_le_sup_left (hle i hi.le).1 _))

end Comap

end GroupIso.W21KerR
