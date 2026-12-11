import GroupIso.Classical.F2ClMod.Split

/-!
# Composition factors of the joint chain modules (wave F2, `ClMod`)

Helpers for the separation clauses of `family:odd-image` (proof of `family:odd-image`) and
`family:binary-adjoint`. The joint sum `⊕_i M_i` of the nonsemisimple
components has the chains `K_i I < M_{i,0} < M_i` of `ChainProps`; its composition factors are
trivial or isomorphic to one of the simple middle factors `H_i = M_{i,0}/K_i I`. So a module whose
composition factors are nontrivial and not isomorphic to any `H_i` is composition-disjoint from the
chain part, and the two-sided Chinese remainder theorem (`F2ClMod.exists_sep`) separates it.

* Generic (Jordan–Hölder step, without the full theorem): `simple_step` (a simple subquotient
  `N/P` and an invariant `X` give an isomorphic simple subquotient of `X` or one above `X`),
  `IntGood` (every simple subquotient between two invariant subgroups is trivial or isomorphic to
  one of a given family of subquotients), `intGood_trans`, `intGood_trivial`, `intGood_simple`;
  `simple_map_of_injOn` (simple subquotients along an equivariant map injective on them).
* Classical: the action `jointRep` of a group `G → ∏ D_i` on `(⊕_i Mat(n_i, K_i)) × S`, the chain
  `chainL k lev` (factors `< k` in `M_i`, factor `k` in `lev k`, the rest `0`), its layers
  (`layer_scal`, `layer_mid`, `layer_top`), and `intGood_chain`: every simple subquotient of
  `(⊕_i M_i) × 0` is trivial or isomorphic to some `H_i`. Then `compDisjZ_chain`.

All proved, without axioms beyond Lean's core.
-/

namespace GroupIso.F2ClMod

open GroupIso.Classical Matrix

/-! ### Generic Jordan–Hölder steps -/

section Generic

variable {D W W' : Type*} [Group D] [AddCommGroup W] [AddCommGroup W']

theorem isInv_inf {ρ : Representation ℤ D W} {A B : AddSubgroup W} (hA : IsInv ρ A)
    (hB : IsInv ρ B) : IsInv ρ (A ⊓ B) := fun g x hx => ⟨hA g x hx.1, hB g x hx.2⟩

theorem isInv_sup {ρ : Representation ℤ D W} {A B : AddSubgroup W} (hA : IsInv ρ A)
    (hB : IsInv ρ B) : IsInv ρ (A ⊔ B) := by
  intro g x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hx
  rw [map_add]
  exact AddSubgroup.add_mem_sup (hA g a ha) (hB g b hb)

/-- **One Jordan–Hölder step.** For a simple subquotient `N/P` and an invariant `X`, either
`(N ∩ X)/(P ∩ X)` or `(N + X)/(P + X)` is a simple subquotient isomorphic to `N/P`. -/
theorem simple_step {ρ : Representation ℤ D W} {N P X : AddSubgroup W} (hs : IsSimpleAdd ρ N P)
    (hX : IsInv ρ X) :
    (IsSimpleAdd ρ (N ⊓ X) (P ⊓ X) ∧ QIso ρ N P ρ (N ⊓ X) (P ⊓ X)) ∨
      (IsSimpleAdd ρ (N ⊔ X) (P ⊔ X) ∧ QIso ρ N P ρ (N ⊔ X) (P ⊔ X)) := by
  have hPN := hs.lt.le
  rcases hs.simple ((N ⊓ X) ⊔ P) le_sup_right (sup_le inf_le_left hPN)
      (isInv_sup (isInv_inf hs.invN hX) hs.invP) with h | h
  · -- `N ∩ X ≤ P`: the subquotient above `X`
    right
    have hNXP : N ⊓ X ≤ P := le_sup_left.trans h.le
    have hmem : ∀ x ∈ N, x ∈ P ⊔ X → x ∈ P := by
      intro x hx hxPX
      obtain ⟨q, hq, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 hxPX
      have hyN : y ∈ N := by
        have : y = (q + y) - q := by abel
        rw [this]; exact N.sub_mem hx (hPN hq)
      exact P.add_mem hq (hNXP ⟨hyN, hy⟩)
    refine ⟨⟨lt_of_le_of_ne (sup_le_sup_right hPN X) fun heq => ?_, isInv_sup hs.invN hX,
      isInv_sup hs.invP hX, fun Z hPZ hZN hZ => ?_⟩, ?_⟩
    · refine hs.lt.not_ge fun n hn => hmem n hn ?_
      rw [heq]; exact AddSubgroup.mem_sup_left hn
    · rcases hs.simple (Z ⊓ N) (le_inf (le_sup_left.trans hPZ) hPN) inf_le_right
          (isInv_inf hZ hs.invN) with h' | h'
      · left
        refine le_antisymm (fun z hz => ?_) hPZ
        obtain ⟨n, hn, y, hy, rfl⟩ := AddSubgroup.mem_sup.1 (hZN hz)
        have hnZ : n ∈ Z := by
          have : n = (n + y) - y := by abel
          rw [this]; exact Z.sub_mem hz (hPZ (AddSubgroup.mem_sup_right hy))
        have : n ∈ P := by rw [← h']; exact ⟨hnZ, hn⟩
        exact AddSubgroup.add_mem_sup this hy
      · right
        exact le_antisymm hZN (sup_le (h' ▸ inf_le_left) (le_sup_right.trans hPZ))
    · refine qIso_of_map (isInv_sup hs.invP hX) (AddMonoidHom.id W)
        (fun x hx => AddSubgroup.mem_sup_left hx)
        (fun x hx => ⟨hmem x hx, fun h => AddSubgroup.mem_sup_left h⟩) (fun y hy => ?_)
        (fun g x _ => by simp)
      obtain ⟨n, hn, x, hx, rfl⟩ := AddSubgroup.mem_sup.1 hy
      refine ⟨n, hn, ?_⟩
      have : (AddMonoidHom.id W) n - (n + x) = -x := by simp
      rw [this]
      exact (P ⊔ X).neg_mem (AddSubgroup.mem_sup_right hx)
  · -- `N = (N ∩ X) + P`: the subquotient inside `X`
    left
    refine ⟨⟨lt_of_le_of_ne (inf_le_inf_right X hPN) fun heq => ?_, isInv_inf hs.invN hX,
      isInv_inf hs.invP hX, fun Z hPZ hZN hZ => ?_⟩, ?_⟩
    · apply hs.lt.ne
      rw [← h, ← heq]
      exact (sup_eq_right.2 (inf_le_left : P ⊓ X ≤ P)).symm
    · rcases hs.simple (Z ⊔ P) le_sup_right (sup_le (hZN.trans inf_le_left) hPN)
          (isInv_sup hZ hs.invP) with h' | h'
      · left
        exact le_antisymm (le_inf (le_sup_left.trans h'.le) (hZN.trans inf_le_right)) hPZ
      · right
        refine le_antisymm hZN fun x hx => ?_
        have hxZP : x ∈ Z ⊔ P := by rw [h']; exact hx.1
        obtain ⟨z, hz, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hxZP
        have hqX : q ∈ X := by
          have : q = (z + q) - z := by abel
          rw [this]; exact X.sub_mem hx.2 (hZN hz).2
        exact Z.add_mem hz (hPZ ⟨hq, hqX⟩)
    · refine (qIso_of_map (N := N ⊓ X) (P := P ⊓ X) (N' := N) (P' := P) hs.invP
        (AddMonoidHom.id W) (fun x hx => hx.1)
        (fun x hx => ⟨fun h => ⟨h, hx.2⟩, fun h => h.1⟩) (fun y hy => ?_)
        (fun g x _ => by simp)).symm
      have hy' : y ∈ (N ⊓ X) ⊔ P := by rw [h]; exact hy
      obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hy'
      refine ⟨a, ha, ?_⟩
      have : (AddMonoidHom.id W) a - (a + b) = -b := by simp
      rw [this]
      exact P.neg_mem hb

/-- A simple subquotient along an equivariant additive map that is injective on a subgroup
containing it. -/
theorem simple_map_of_injOn {ρ : Representation ℤ D W} {ρ' : Representation ℤ D W'}
    (f : W →+ W') (hf : ∀ g x, f (ρ g x) = ρ' g (f x)) {Y N P : AddSubgroup W} (hNY : N ≤ Y)
    (hinj : ∀ x ∈ Y, ∀ y ∈ Y, f x = f y → x = y) (hs : IsSimpleAdd ρ N P) :
    IsSimpleAdd ρ' (N.map f) (P.map f) ∧ QIso ρ N P ρ' (N.map f) (P.map f) := by
  have hPN := hs.lt.le
  have hmemP : ∀ x ∈ N, f x ∈ P.map f → x ∈ P := by
    rintro x hx ⟨q, hq, he⟩
    rw [← hinj q (hNY (hPN hq)) x (hNY hx) he]; exact hq
  have hinvP : IsInv ρ' (P.map f) := by
    rintro g _ ⟨q, hq, rfl⟩
    exact ⟨ρ g q, hs.invP g q hq, hf g q⟩
  refine ⟨⟨lt_of_le_of_ne (AddSubgroup.map_mono hPN) fun heq => ?_, ?_, hinvP,
    fun Z hPZ hZN hZ => ?_⟩, ?_⟩
  · refine hs.lt.not_ge fun n hn => hmemP n hn ?_
    rw [heq]; exact ⟨n, hn, rfl⟩
  · rintro g _ ⟨n, hn, rfl⟩
    exact ⟨ρ g n, hs.invN g n hn, hf g n⟩
  · set Z' := Z.comap f ⊓ N
    have h1 : P ≤ Z' := fun q hq => ⟨hPZ ⟨q, hq, rfl⟩, hPN hq⟩
    have h3 : IsInv ρ Z' := fun g x hx => ⟨by
      change f (ρ g x) ∈ Z
      rw [hf]; exact hZ g _ hx.1, hs.invN g x hx.2⟩
    have hZe : Z = Z'.map f := by
      refine le_antisymm (fun z hz => ?_) ?_
      · obtain ⟨n, hn, rfl⟩ := hZN hz
        exact ⟨n, ⟨hz, hn⟩, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩; exact hx.1
    rcases hs.simple Z' h1 inf_le_right h3 with h | h
    · left; rw [hZe, h]
    · right; rw [hZe, h]
  · refine qIso_of_map hinvP f (fun x hx => ⟨x, hx, rfl⟩)
      (fun x hx => ⟨hmemP x hx, fun h => ⟨x, h, rfl⟩⟩) ?_ (fun g x _ => by simp [hf])
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n, hn, by simp⟩

variable {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]

/-- A subquotient is trivial or isomorphic to one of the subquotients `HN i / HP i`. -/
def Good (Hρ : ∀ i, Representation ℤ D (V i)) (HN HP : ∀ i, AddSubgroup (V i))
    (ρ : Representation ℤ D W) (N P : AddSubgroup W) : Prop :=
  (∀ g, ∀ x ∈ N, ρ g x - x ∈ P) ∨ ∃ i, QIso ρ N P (Hρ i) (HN i) (HP i)

/-- Every simple subquotient between `L` and `H` is `Good`. -/
def IntGood (Hρ : ∀ i, Representation ℤ D (V i)) (HN HP : ∀ i, AddSubgroup (V i))
    (ρ : Representation ℤ D W) (L H : AddSubgroup W) : Prop :=
  ∀ N P : AddSubgroup W, L ≤ P → N ≤ H → IsSimpleAdd ρ N P → Good Hρ HN HP ρ N P

variable {Hρ : ∀ i, Representation ℤ D (V i)} {HN HP : ∀ i, AddSubgroup (V i)}
  {ρ : Representation ℤ D W}

theorem good_of_qIso {N P N' P' : AddSubgroup W} (hq : QIso ρ N P ρ N' P') (hN : IsInv ρ N)
    (hN' : IsInv ρ N') (hg : Good Hρ HN HP ρ N' P') : Good Hρ HN HP ρ N P := by
  rcases hg with ht | ⟨i, hi⟩
  · exact Or.inl (hq.symm.trivial hN' hN ht)
  · exact Or.inr ⟨i, hq.trans hi hN'⟩

theorem intGood_trans {L M H : AddSubgroup W} (hLM : L ≤ M) (hMH : M ≤ H) (hM : IsInv ρ M)
    (h1 : IntGood Hρ HN HP ρ L M) (h2 : IntGood Hρ HN HP ρ M H) : IntGood Hρ HN HP ρ L H := by
  intro N P hLP hNH hs
  rcases simple_step hs hM with ⟨hs', hq⟩ | ⟨hs', hq⟩
  · exact good_of_qIso hq hs.invN hs'.invN (h1 _ _ (le_inf hLP hLM) inf_le_right hs')
  · exact good_of_qIso hq hs.invN hs'.invN (h2 _ _ le_sup_right (sup_le hNH hMH) hs')

theorem intGood_trivial {L H : AddSubgroup W} (ht : ∀ g, ∀ x ∈ H, ρ g x - x ∈ L) :
    IntGood Hρ HN HP ρ L H :=
  fun _ _ hLP hNH _ => Or.inl fun g x hx => hLP (ht g x (hNH hx))

theorem intGood_simple {L H : AddSubgroup W} (hs0 : IsSimpleAdd ρ H L) (i : ι)
    (hq : QIso ρ H L (Hρ i) (HN i) (HP i)) : IntGood Hρ HN HP ρ L H := by
  intro N P hLP hNH hs
  have hP : P = L := ((hs0.simple P hLP (hs.lt.le.trans hNH) hs.invP).resolve_right
    fun h => hs.lt.not_ge (hNH.trans h.ge)).symm ▸ rfl
  have hN : N = H := (hs0.simple N (hLP.trans hs.lt.le) hNH hs.invN).resolve_left
    fun h => hs.lt.not_ge (h ▸ hLP)
  subst hP hN
  exact Or.inr ⟨i, hq⟩

end Generic

/-! ### The joint chain modules -/

section Classical

variable {G : Type*} [Group G] {p t : ℕ} (Fs : Fin t → ClFactor p) (φ : G →* ClProd Fs)
  {S : Type*} [AddCommGroup S] (σ : Representation ℤ G S)

/-- The joint matrix space `⊕_i Mat(n_i, K_i)`. -/
abbrev Mats : Type := ∀ i, Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K

/-- The action of `G` on `(⊕_i Mat(n_i, K_i)) × S`: conjugation through `φ : G → ∏ D_i` on the
matrices, `σ` on `S`. -/
noncomputable abbrev jointRep : Representation ℤ G (Mats Fs × S) :=
  Representation.prod ((jointConjRep Fs).comp φ) σ

/-- The conjugation action of `G` on `Mat(n_i, K_i)` through the factor `i`. -/
noncomputable def facRep (i : Fin t) :
    Representation ℤ G (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K) :=
  (conjRep (Fs i).form).comp ((Pi.evalMonoidHom _ i).comp φ)

theorem jointRep_fst (g : G) (x : Mats Fs × S) (i : Fin t) :
    (jointRep Fs φ σ g x).1 i = conjRep (Fs i).form (φ g i) (x.1 i) := rfl

theorem jointRep_snd (g : G) (x : Mats Fs × S) : (jointRep Fs φ σ g x).2 = σ g x.2 := rfl

/-- The chain point: factors `< k` in `M_i`, factor `k` in `lev k`, the others `0`, and `0` in
`S`. -/
noncomputable def chainL (k : ℕ) (lev : ∀ i, AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)) :
    AddSubgroup (Mats Fs × S) :=
  (AddSubgroup.pi Set.univ fun i : Fin t => if (i : ℕ) < k then adjM (Fs i).form
    else if (i : ℕ) = k then lev i else ⊥).prod ⊥

variable {Fs}

theorem mem_chainL {k : ℕ} {lev : ∀ i, AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)}
    {x : Mats Fs × S} :
    x ∈ chainL Fs (S := S) k lev ↔ (∀ i : Fin t, x.1 i ∈ (if (i : ℕ) < k then adjM (Fs i).form
      else if (i : ℕ) = k then lev i else ⊥)) ∧ x.2 = 0 := by
  simp [chainL, AddSubgroup.mem_prod, AddSubgroup.mem_pi]

theorem chainL_mono {k : ℕ} {lev lev' : ∀ i, AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n)
    (Fs i).K)} (h : ∀ i, lev i ≤ lev' i) : chainL Fs (S := S) k lev ≤ chainL Fs k lev' := by
  intro x hx
  rw [mem_chainL] at hx ⊢
  refine ⟨fun i => ?_, hx.2⟩
  have := hx.1 i
  split_ifs at this ⊢ with h1 h2
  · exact this
  · exact h i this
  · exact this

theorem chainL_zero : chainL Fs (S := S) 0 (fun _ => ⊥) = ⊥ := by
  ext x
  rw [mem_chainL, AddSubgroup.mem_bot]
  constructor
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun i => ?_) h2
    have := h1 i
    simp only [Nat.not_lt_zero, ite_false] at this
    split_ifs at this <;> simpa using this
  · rintro rfl
    refine ⟨fun i => ?_, rfl⟩
    split_ifs <;> exact AddSubgroup.zero_mem _

theorem chainL_succ (k : ℕ) :
    chainL Fs (S := S) (k + 1) (fun _ => ⊥) = chainL Fs k (fun i => adjM (Fs i).form) := by
  ext x
  rw [mem_chainL, mem_chainL]
  refine and_congr_left fun _ => forall_congr' fun i => ?_
  by_cases h1 : (i : ℕ) < k
  · have h2 : (i : ℕ) < k + 1 := by omega
    simp [h1, h2]
  · by_cases h3 : (i : ℕ) = k
    · simp [h3]
    · have h2 : ¬(i : ℕ) < k + 1 := by omega
      simp only [h1, h2, h3, ite_false]
      split_ifs <;> rfl

theorem chainL_top : chainL Fs (S := S) t (fun _ => ⊥) =
    (AddSubgroup.pi Set.univ fun i => adjM (Fs i).form).prod ⊥ := by
  ext x
  rw [mem_chainL, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_bot]
  refine and_congr_left fun _ => ⟨fun h i _ => ?_, fun h i => ?_⟩
  · simpa [i.2] using h i
  · simpa [i.2] using h i (Set.mem_univ _)

variable (Fs)

theorem isInv_chainL (hV : ∀ i, (Fs i).form.Valid) (k : ℕ)
    (lev : ∀ i, AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K))
    (hlev : ∀ i, IsInv (conjRep (Fs i).form) (lev i)) :
    IsInv (jointRep Fs φ σ) (chainL Fs k lev) := by
  intro g x hx
  rw [mem_chainL] at hx ⊢
  refine ⟨fun i => ?_, by rw [jointRep_snd, hx.2, map_zero]⟩
  have := hx.1 i
  rw [jointRep_fst]
  split_ifs at this ⊢ with h1 h2
  · exact P6bOddImg.isInv_adjM _ (hV i) _ _ this
  · exact hlev i _ _ this
  · rw [AddSubgroup.mem_bot] at this ⊢
    rw [this, map_zero]

/-- The bottom layer of factor `k`: the scalars are fixed. -/
theorem layer_scal (hV : ∀ i, (Fs i).form.Valid) (k : ℕ) :
    ∀ g, ∀ x ∈ chainL Fs (S := S) k (fun i => scalM (Fs i).form),
      jointRep Fs φ σ g x - x ∈ chainL Fs k (fun _ => ⊥) := by
  intro g x hx
  rw [mem_chainL] at hx ⊢
  refine ⟨fun i => ?_, by simp [hx.2]⟩
  have := hx.1 i
  simp only [Prod.fst_sub, Pi.sub_apply, jointRep_fst]
  split_ifs at this ⊢ with h1 h2
  · exact (adjM (Fs i).form).sub_mem (P6bOddImg.isInv_adjM _ (hV i) _ _ this) this
  · rw [scalM_le_fixedSub _ this, sub_self]; exact AddSubgroup.zero_mem _
  · rw [AddSubgroup.mem_bot] at this ⊢
    rw [this, map_zero, sub_zero]

/-- The top layer of factor `k`: conjugation preserves the trace. -/
theorem layer_top (hV : ∀ i, (Fs i).form.Valid) (k : ℕ) :
    ∀ g, ∀ x ∈ chainL Fs (S := S) k (fun i => adjM (Fs i).form),
      jointRep Fs φ σ g x - x ∈ chainL Fs k (fun i => adjM0 (Fs i).form) := by
  intro g x hx
  rw [mem_chainL] at hx ⊢
  refine ⟨fun i => ?_, by simp [hx.2]⟩
  have := hx.1 i
  simp only [Prod.fst_sub, Pi.sub_apply, jointRep_fst]
  split_ifs at this ⊢ with h1 h2
  · exact (adjM (Fs i).form).sub_mem (P6bOddImg.isInv_adjM _ (hV i) _ _ this) this
  · refine ⟨(adjM (Fs i).form).sub_mem (P6bOddImg.isInv_adjM _ (hV i) _ _ this) this, ?_⟩
    show _ ∈ (Matrix.traceAddMonoidHom (Fin (Fs i).n) (Fs i).K).ker
    rw [AddMonoidHom.mem_ker, map_sub, Matrix.traceAddMonoidHom_apply,
      Matrix.traceAddMonoidHom_apply, P6bOddImg.trace_conjRep, sub_self]
  · rw [AddSubgroup.mem_bot] at this ⊢
    rw [this, map_zero, sub_zero]

/-- The middle layer of factor `i₀` is the simple module `H_{i₀}`. -/
theorem layer_mid (hV : ∀ i, (Fs i).form.Valid) (hφ : Function.Surjective φ) (i₀ : Fin t)
    (hsimp : IsSimpleAdd (conjRep (Fs i₀).form) (adjM0 (Fs i₀).form) (scalM (Fs i₀).form)) :
    IsSimpleAdd (jointRep Fs φ σ) (chainL Fs i₀ fun i => adjM0 (Fs i).form)
        (chainL Fs i₀ fun i => scalM (Fs i).form) ∧
      QIso (jointRep Fs φ σ) (chainL Fs i₀ fun i => adjM0 (Fs i).form)
        (chainL Fs i₀ fun i => scalM (Fs i).form) (facRep Fs φ i₀) (adjM0 (Fs i₀).form)
        (scalM (Fs i₀).form) := by
  classical
  set f : Mats Fs × S →+ Matrix (Fin (Fs i₀).n) (Fin (Fs i₀).n) (Fs i₀).K :=
    (Pi.evalAddMonoidHom _ i₀).comp (AddMonoidHom.fst _ _)
  have hf : ∀ x : Mats Fs × S, f x = x.1 i₀ := fun _ => rfl
  have hfe : ∀ g x, f (jointRep Fs φ σ g x) = facRep Fs φ i₀ g (f x) := fun _ _ => rfl
  -- the element `(e_{i₀} m, 0)`
  let sg : Matrix (Fin (Fs i₀).n) (Fin (Fs i₀).n) (Fs i₀).K → Mats Fs × S :=
    fun m => (Pi.single i₀ m, 0)
  have hfsg : ∀ m, f (sg m) = m := fun m => by simp [hf, sg]
  have hsg : ∀ (lev : ∀ i, AddSubgroup (Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)) m,
      m ∈ lev i₀ → sg m ∈ chainL Fs (S := S) i₀ lev := by
    intro lev m hm
    rw [mem_chainL]
    refine ⟨fun i => ?_, rfl⟩
    by_cases hi : i = i₀
    · subst hi; simp [sg, hm]
    · have : (sg m).1 i = 0 := by simp [sg, Pi.single_eq_of_ne hi]
      rw [this]; split_ifs <;> exact AddSubgroup.zero_mem _
  -- coordinates of the two chain points
  have hcoord : ∀ x, x ∈ chainL Fs (S := S) i₀ (fun i => adjM0 (Fs i).form) →
      f x ∈ scalM (Fs i₀).form → x ∈ chainL Fs (S := S) i₀ (fun i => scalM (Fs i).form) := by
    intro x hx hfx
    rw [mem_chainL] at hx ⊢
    refine ⟨fun i => ?_, hx.2⟩
    have := hx.1 i
    by_cases hi : i = i₀
    · subst hi; rw [hf] at hfx; simpa using hfx
    · have hne : (i : ℕ) ≠ i₀ := fun h => hi (Fin.ext h)
      simp only [hne, ite_false] at this ⊢
      exact this
  have hsub : ∀ x y, x ∈ chainL Fs (S := S) i₀ (fun i => adjM0 (Fs i).form) →
      y ∈ chainL Fs (S := S) i₀ (fun i => adjM0 (Fs i).form) → f x = f y →
      x - y ∈ chainL Fs (S := S) i₀ (fun i => scalM (Fs i).form) := by
    intro x y hx hy hxy
    refine hcoord _ ((chainL Fs i₀ _).sub_mem hx hy) ?_
    rw [map_sub, hxy, sub_self]; exact AddSubgroup.zero_mem _
  have hfN : ∀ x ∈ chainL Fs (S := S) i₀ (fun i => adjM0 (Fs i).form), f x ∈ adjM0 (Fs i₀).form :=
    fun x hx => by simpa [hf] using (mem_chainL.1 hx).1 i₀
  have hfP : ∀ x ∈ chainL Fs (S := S) i₀ (fun i => scalM (Fs i).form), f x ∈ scalM (Fs i₀).form :=
    fun x hx => by simpa [hf] using (mem_chainL.1 hx).1 i₀
  have hPN : chainL Fs (S := S) i₀ (fun i => scalM (Fs i).form) ≤
      chainL Fs i₀ (fun i => adjM0 (Fs i).form) := by
    intro x hx
    rw [mem_chainL] at hx ⊢
    refine ⟨fun i => ?_, hx.2⟩
    have := hx.1 i
    by_cases hi : i = i₀
    · subst hi; simp only [lt_irrefl, ite_false, ite_true] at this ⊢
      exact hsimp.lt.le this
    · have hne : (i : ℕ) ≠ i₀ := fun h => hi (Fin.ext h)
      simp only [hne, ite_false] at this ⊢
      exact this
  have hinvS : IsInv (facRep Fs φ i₀) (scalM (Fs i₀).form) := fun g => P6bOddImg.isInv_scalM _ _
  have hinvP : IsInv (jointRep Fs φ σ) (chainL Fs i₀ fun i => scalM (Fs i).form) :=
    isInv_chainL Fs φ σ hV i₀ _ fun i => P6bOddImg.isInv_scalM _
  have hinvN : IsInv (jointRep Fs φ σ) (chainL Fs i₀ fun i => adjM0 (Fs i).form) :=
    isInv_chainL Fs φ σ hV i₀ _ fun i => P6bOddImg.isInv_adjM0 _ (hV i)
  -- every element of the factor `D_{i₀}` comes from `G`
  have hsurj : ∀ h : (Fs i₀).form.derived, ∃ g : G, φ g i₀ = h := by
    intro h
    obtain ⟨g, hg⟩ := hφ (Pi.mulSingle i₀ h)
    exact ⟨g, by rw [hg]; simp⟩
  refine ⟨⟨lt_of_le_of_ne hPN fun heq => ?_, hinvN, hinvP, fun Z hPZ hZN hZ => ?_⟩, ?_⟩
  · -- strictness: `K I < M₀` in the factor `i₀`
    obtain ⟨m, hm, hmP⟩ := IsConcreteLE.exists_of_lt hsimp.lt
    have : sg m ∈ chainL Fs (S := S) i₀ (fun i => scalM (Fs i).form) := by
      rw [heq]; exact hsg _ m hm
    exact hmP (by simpa [hfsg] using hfP _ this)
  · -- simplicity through the coordinate `i₀`
    have hZ' : IsInv (conjRep (Fs i₀).form) (Z.map f) := by
      rintro h _ ⟨z, hz, rfl⟩
      obtain ⟨g, rfl⟩ := hsurj h
      exact ⟨jointRep Fs φ σ g z, hZ g z hz, hfe g z⟩
    rcases hsimp.simple (Z.map f) (fun m hm => ⟨sg m, hPZ (hsg _ m hm), hfsg m⟩)
        (fun _ ⟨z, hz, he⟩ => he ▸ hfN z (hZN hz)) hZ' with h | h
    · left
      refine le_antisymm (fun z hz => hcoord z (hZN hz) ?_) hPZ
      rw [← h]; exact ⟨z, hz, rfl⟩
    · right
      refine le_antisymm hZN fun x hx => ?_
      have : f x ∈ Z.map f := by rw [h]; exact hfN x hx
      obtain ⟨z, hz, hzx⟩ := this
      have hxz := hsub x z hx (hZN hz) hzx.symm
      have : x = (x - z) + z := by abel
      rw [this]
      exact Z.add_mem (hPZ hxz) hz
  · refine qIso_of_map hinvS f hfN (fun x hx => ⟨hcoord x hx, hfP x⟩) (fun m hm => ?_)
      (fun g x _ => by rw [hfe, sub_self]; exact AddSubgroup.zero_mem _)
    exact ⟨sg m, hsg _ m hm, by rw [hfsg, sub_self]; exact AddSubgroup.zero_mem _⟩

/-- Every simple subquotient of the chain point `chainL k 0` (the factors `< k`) is trivial or
isomorphic to one of the middle factors `H_i`. -/
theorem intGood_chain (hV : ∀ i, (Fs i).form.Valid) (hφ : Function.Surjective φ)
    (hsimp : ∀ i, IsSimpleAdd (conjRep (Fs i).form) (adjM0 (Fs i).form) (scalM (Fs i).form)) :
    ∀ k ≤ t, IntGood (facRep Fs φ) (fun i => adjM0 (Fs i).form) (fun i => scalM (Fs i).form)
      (jointRep Fs φ σ) (chainL Fs 0 fun _ => ⊥) (chainL Fs k fun _ => ⊥) := by
  have hinv0 : ∀ k, IsInv (jointRep Fs φ σ) (chainL Fs k fun _ => ⊥) := fun k =>
    isInv_chainL Fs φ σ hV k _ fun i g x hx => by
      rw [AddSubgroup.mem_bot] at hx ⊢; rw [hx, map_zero]
  intro k
  induction k with
  | zero =>
    intro _ N P hLP hNH hs
    exact absurd (hNH.trans hLP) hs.lt.not_ge
  | succ k ih =>
    intro hk
    have hkt : k < t := hk
    set i₀ : Fin t := ⟨k, hkt⟩
    have hlay : IntGood (facRep Fs φ) (fun i => adjM0 (Fs i).form) (fun i => scalM (Fs i).form)
        (jointRep Fs φ σ) (chainL Fs k fun _ => ⊥) (chainL Fs (k + 1) fun _ => ⊥) := by
      rw [chainL_succ]
      have hm := layer_mid Fs φ σ hV hφ i₀ (hsimp i₀)
      have h12 : chainL Fs (S := S) k (fun _ => ⊥) ≤ chainL Fs k fun i => scalM (Fs i).form :=
        chainL_mono fun _ => bot_le
      have h23 : chainL Fs (S := S) k (fun i => scalM (Fs i).form) ≤
          chainL Fs k fun i => adjM0 (Fs i).form := hm.1.lt.le
      have h34 : chainL Fs (S := S) k (fun i => adjM0 (Fs i).form) ≤
          chainL Fs k fun i => adjM (Fs i).form := chainL_mono fun i => inf_le_left
      refine intGood_trans (h12.trans h23) h34 hm.1.invN ?_
        (intGood_trivial (layer_top Fs φ σ hV k))
      exact intGood_trans h12 h23 hm.1.invP (intGood_trivial (layer_scal Fs φ σ hV k))
        (intGood_simple hm.1 i₀ hm.2)
    have h0 : chainL Fs (S := S) 0 (fun _ => ⊥) ≤ chainL Fs k fun _ => ⊥ := by
      rw [chainL_zero]; exact bot_le
    have hkk : chainL Fs (S := S) k (fun _ => ⊥) ≤ chainL Fs (k + 1) fun _ => ⊥ := by
      rw [chainL_succ]; exact chainL_mono fun _ => bot_le
    exact intGood_trans h0 hkk (hinv0 k) (ih (by omega)) hlay

/-- **The chain part and the remaining types are composition-disjoint** (`family:odd-image`): if
every simple subquotient of `S` is nontrivial and not isomorphic to any middle factor `H_i`, then
`(⊕_i M_i) × 0` and `0 × S` are composition-disjoint. -/
theorem compDisjZ_chain (hV : ∀ i, (Fs i).form.Valid) (hφ : Function.Surjective φ)
    (hsimp : ∀ i, IsSimpleAdd (conjRep (Fs i).form) (adjM0 (Fs i).form) (scalM (Fs i).form))
    (htypes : ∀ N P : AddSubgroup S, IsSimpleAdd σ N P →
      ¬(∀ g, ∀ x ∈ N, σ g x - x ∈ P) ∧
        ∀ i, ¬QIso σ N P (facRep Fs φ i) (adjM0 (Fs i).form) (scalM (Fs i).form)) :
    CompDisjZ (jointRep Fs φ σ) ((AddSubgroup.pi Set.univ fun i => adjM (Fs i).form).prod ⊥)
      ((⊥ : AddSubgroup (Mats Fs)).prod ⊤) := by
  intro N P N' P' hN hN' hs hs' hiso
  have hg := intGood_chain Fs φ σ hV hφ hsimp t le_rfl N P (by rw [chainL_zero]; exact bot_le)
    (by rw [chainL_top]; exact hN) hs
  have hinj : ∀ x ∈ (⊥ : AddSubgroup (Mats Fs)).prod (⊤ : AddSubgroup S),
      ∀ y ∈ (⊥ : AddSubgroup (Mats Fs)).prod (⊤ : AddSubgroup S),
      AddMonoidHom.snd (Mats Fs) S x = AddMonoidHom.snd (Mats Fs) S y → x = y := by
    intro x hx y hy hxy
    have hx1 : x.1 = 0 := (AddSubgroup.mem_prod.1 hx).1
    have hy1 : y.1 = 0 := (AddSubgroup.mem_prod.1 hy).1
    exact Prod.ext (hx1.trans hy1.symm) hxy
  obtain ⟨hs'', hq⟩ := simple_map_of_injOn (ρ := jointRep Fs φ σ) (ρ' := σ)
    (AddMonoidHom.snd (Mats Fs) S) (fun g x => rfl) hN' hinj hs'
  have hc := hiso.trans hq hs'.invN
  obtain ⟨hnt, hnH⟩ := htypes _ _ hs''
  rcases hg with ht | ⟨i, hi⟩
  · exact hnt (hc.trivial hs.invN hs''.invN ht)
  · exact hnH i (hc.symm.trans hi hs.invN)

end Classical

end GroupIso.F2ClMod
