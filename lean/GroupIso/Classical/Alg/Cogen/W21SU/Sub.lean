import GroupIso.Classical.Alg.Cogen.W20SU.Lin
import GroupIso.Classical.Alg.Defs
import GroupIso.Classical.CharTwo.P6bC2Img.DualRegular

/-!
# Subquotients, injectivity and embeddings under change of group and of module

A helper for `W20CogenSU.su_fqOut_injective_models` (`family:combined-characteristic-two-action`, `family:representation-reduction`),
namespace `GroupIso.W21CogenSU`. Generic facts used to move the statement from the module `M` of
a reduction instance to the standard model of one component (`Std.lean`):

* `isAInjective_of_comp_surj`: injectivity for a group `G'` mapping onto `G` gives injectivity
  for `G` (a module on which `G'` acts through the relations of `G` is a module for `G`);
* `isAInjective_of_rel`: injectivity only depends on the relations of the enveloping algebra;
* `isSimpleAdd_of_comp_surj`: simplicity is unchanged by a surjective change of group;
* `isSimpleAdd_of_isoAdd`, `isoAdd_symm`, `embedsAdd_of_isoAdd`: subquotient isomorphisms
  preserve simplicity, can be inverted over `F_p`, and compose with embeddings;
* `exists_isoAdd_pi`: a simple subquotient of a power `W^m` is isomorphic to a simple subquotient
  of `W` (projection onto the last coordinate on which it lives).

All proved; no citation.
-/

namespace GroupIso.W21CogenSU

open GroupIso.Classical

section Group

variable {G G' W WA : Type*} [Group G] [Group G'] [AddCommGroup W] [AddCommGroup WA]

/-- A relation pulled back along `Φ` is the pushed-forward relation. -/
theorem sum_comp_eq {V : Type*} [AddCommGroup V] (Φ : G' →* G) (τ : Representation ℤ G V)
    (c : G' →₀ ℤ) :
    (c.sum fun g k => k • (τ.comp Φ) g) = (Finsupp.mapDomain Φ c).sum fun g k => k • τ g := by
  rw [Finsupp.sum_mapDomain_index (h := fun g k => k • τ g) (fun _ => zero_smul _ _)
    (fun _ _ _ => add_smul _ _ _)]
  rfl

/-- **Injectivity descends along a surjective change of group.** -/
theorem isAInjective_of_comp_surj (Φ : G' →* G) (hΦ : Function.Surjective Φ)
    (ρA : Representation ℤ G WA) (ρ : Representation ℤ G W) (N P : AddSubgroup W)
    (h : IsAInjective (ρA.comp Φ) (ρ.comp Φ) N P) : IsAInjective ρA ρ N P := by
  intro U _ σ hrel U₀ hU₀ f hfN hfeq
  have hrel' : ∀ c : G' →₀ ℤ, (c.sum fun g k => k • (ρA.comp Φ) g) = 0 →
      (c.sum fun g k => k • (σ.comp Φ) g) = 0 := by
    intro c hc
    rw [sum_comp_eq] at hc ⊢
    exact hrel _ hc
  obtain ⟨f', h1, h2, h3⟩ := h U (σ.comp Φ) hrel' U₀ (fun g' u hu => hU₀ (Φ g') u hu) f hfN
    (fun g' u hu => hfeq (Φ g') u hu)
  refine ⟨f', h1, fun g u => ?_, h3⟩
  obtain ⟨g', rfl⟩ := hΦ g
  exact h2 g' u

/-- **Injectivity depends only on the relations**: if every relation of `ρA` is a relation of
`ρA'`, injectivity over the algebra of `ρA` gives injectivity over that of `ρA'`. -/
theorem isAInjective_of_rel {WA' : Type*} [AddCommGroup WA'] (ρA : Representation ℤ G WA)
    (ρA' : Representation ℤ G WA') (ρ : Representation ℤ G W) (N P : AddSubgroup W)
    (hrel : ∀ c : G →₀ ℤ, (c.sum fun g k => k • ρA g) = 0 → (c.sum fun g k => k • ρA' g) = 0)
    (h : IsAInjective ρA ρ N P) : IsAInjective ρA' ρ N P :=
  fun U _ σ hσ => h U σ fun c hc => hσ c (hrel c hc)

/-- **Simplicity is unchanged by a surjective change of group.** -/
theorem isSimpleAdd_comp_surj (Φ : G' →* G) (hΦ : Function.Surjective Φ)
    (ρ : Representation ℤ G W) {N P : AddSubgroup W} (h : IsSimpleAdd ρ N P) :
    IsSimpleAdd (ρ.comp Φ) N P := by
  refine ⟨h.lt, fun g' x hx => h.invN (Φ g') x hx, fun g' x hx => h.invP (Φ g') x hx,
    fun X hPX hXN hX => h.simple X hPX hXN fun g x hx => ?_⟩
  obtain ⟨g', rfl⟩ := hΦ g
  exact hX g' x hx

/-- The sum of invariant subgroups is invariant. -/
theorem isInv_sup {ρ : Representation ℤ G W} {A B : AddSubgroup W} (hA : IsInv ρ A)
    (hB : IsInv ρ B) : IsInv ρ (A ⊔ B) := by
  intro g x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := AddSubgroup.mem_sup.1 hx
  rw [map_add]
  exact AddSubgroup.add_mem_sup (hA g a ha) (hB g b hb)

/-- The intersection of invariant subgroups is invariant. -/
theorem isInv_inf {ρ : Representation ℤ G W} {A B : AddSubgroup W} (hA : IsInv ρ A)
    (hB : IsInv ρ B) : IsInv ρ (A ⊓ B) :=
  fun g x hx => ⟨hA g x hx.1, hB g x hx.2⟩

end Group

section Iso

variable {G W W' W'' : Type*} [Group G] [AddCommGroup W] [AddCommGroup W'] [AddCommGroup W'']

/-- **An isomorphic image of a simple subquotient is simple.** -/
theorem isSimpleAdd_of_isoAdd {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'}
    {N P : AddSubgroup W} {N' P' : AddSubgroup W'} (hs : IsSimpleAdd ρ N P)
    (hiso : IsoAdd ρ N P ρ' N' P') (hN' : IsInv ρ' N') (hP' : IsInv ρ' P') (hPN : P' ≤ N') :
    IsSimpleAdd ρ' N' P' := by
  obtain ⟨f, ⟨hfN, hfP, hfeq⟩, hinj, hsurj⟩ := hiso
  refine ⟨lt_of_le_of_ne hPN ?_, hN', hP', fun X hPX hXN hX => ?_⟩
  · intro heq
    obtain ⟨x, hxN, hxP⟩ := IsConcreteLE.exists_of_lt hs.lt
    exact hxP (hinj x hxN (heq ▸ hfN x hxN))
  · let Y : AddSubgroup W := N ⊓ X.comap f
    have hY : IsInv ρ Y := by
      intro g x hx
      refine ⟨hs.invN g x hx.1, ?_⟩
      show f (ρ g x) ∈ X
      have := X.add_mem (hPX (hfeq g x hx.1)) (hX g _ hx.2)
      simpa using this
    have hPY : P ≤ Y := fun x hx => ⟨hs.lt.le hx, hPX (hfP x hx)⟩
    rcases hs.simple Y hPY inf_le_left hY with hYP | hYN
    · left
      refine le_antisymm (fun y hy => ?_) hPX
      obtain ⟨x, hxN, hxy⟩ := hsurj y (hXN hy)
      have hfx : f x ∈ X := by
        have := X.add_mem (hPX hxy) hy
        simpa using this
      have hxY : x ∈ Y := ⟨hxN, hfx⟩
      rw [hYP] at hxY
      have := P'.sub_mem (hfP x hxY) hxy
      simpa using this
    · right
      refine le_antisymm hXN (fun y hy => ?_)
      obtain ⟨x, hxN, hxy⟩ := hsurj y hy
      have hxY : x ∈ Y := by rw [hYN]; exact hxN
      have := X.sub_mem hxY.2 (hPX hxy)
      simpa using this

/-- **Subquotient isomorphisms compose with embeddings.** -/
theorem embedsAdd_of_isoAdd {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'}
    {ρ'' : Representation ℤ G W''} {N P : AddSubgroup W} {N' P' : AddSubgroup W'}
    {N'' P'' : AddSubgroup W''} (hiso : IsoAdd ρ N P ρ' N' P')
    (hemb : EmbedsAdd ρ' N' P' ρ'' N'' P'') : EmbedsAdd ρ N P ρ'' N'' P'' := by
  obtain ⟨f, ⟨hfN, hfP, hfeq⟩, hinj, -⟩ := hiso
  obtain ⟨h, hhN, hhinj, hhP, hheq⟩ := hemb
  refine ⟨h.comp f, fun x hx => hhN _ (hfN x hx), fun x hx hx' => hinj x hx
    (hhinj _ (hfN x hx) hx'), fun x hx => hhP _ (hfP x hx), fun g x hx => ?_⟩
  have e : h (f (ρ g x)) - ρ'' g (h (f x)) =
      h (f (ρ g x) - ρ' g (f x)) + (h (ρ' g (f x)) - ρ'' g (h (f x))) := by
    rw [map_sub]; abel
  simp only [AddMonoidHom.coe_comp, Function.comp_apply]
  rw [e]
  exact P''.add_mem (hhP _ (hfeq g x hx)) (hheq g _ (hfN x hx))

/-- **Subquotient isomorphisms of `F_p`-spaces can be inverted.** -/
theorem isoAdd_symm (p : ℕ) [Fact p.Prime] [Module (ZMod p) W] [Module (ZMod p) W']
    {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'} {N P : AddSubgroup W}
    {N' P' : AddSubgroup W'} (hN : IsInv ρ N) (hN' : IsInv ρ' N') (hP' : IsInv ρ' P')
    (hiso : IsoAdd ρ N P ρ' N' P') : IsoAdd ρ' N' P' ρ N P := by
  obtain ⟨f, ⟨hfN, hfP, hfeq⟩, hinj, hsurj⟩ := hiso
  set PL : Submodule (ZMod p) W' := AddSubgroup.toZModSubmodule p P' with hPL
  let φ : W →+ W' ⧸ PL := PL.mkQ.toAddMonoidHom.comp f
  obtain ⟨s, hs⟩ := W20CogenSU.exists_section (p := p) φ N
  have hmk : ∀ y y' : W', PL.mkQ y = PL.mkQ y' ↔ y - y' ∈ P' := fun y y' =>
    Submodule.Quotient.eq PL
  let k : W' →+ W := s.comp PL.mkQ.toAddMonoidHom
  -- the key property of `k`
  have hk : ∀ y ∈ N', k y ∈ N ∧ f (k y) - y ∈ P' := by
    intro y hy
    obtain ⟨x, hxN, hxy⟩ := hsurj y hy
    have hmem : PL.mkQ y ∈ N.map φ := ⟨x, hxN, (hmk _ _).2 hxy⟩
    obtain ⟨h1, h2⟩ := hs _ hmem
    exact ⟨h1, (hmk _ _).1 h2⟩
  refine ⟨k, ⟨fun y hy => (hk y hy).1, fun y hy => ?_, fun g y hy => ?_⟩, fun y hy hky => ?_,
    fun x hx => ⟨f x, hfN x hx, ?_⟩⟩
  · have h0 : PL.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero PL).2 hy
    change s (PL.mkQ y) ∈ P
    rw [h0, map_zero]
    exact P.zero_mem
  · obtain ⟨h1, h2⟩ := hk _ (hN' g y hy)
    obtain ⟨h3, h4⟩ := hk y hy
    refine hinj _ (N.sub_mem h1 (hN g _ h3)) ?_
    have a1 := hfeq g _ h3
    have a2 := hP' g _ h4
    rw [map_sub] at a2
    have := P'.sub_mem (P'.sub_mem h2 a1) a2
    rw [map_sub]
    convert this using 1
    abel
  · have := P'.sub_mem (hfP _ hky) (hk y hy).2
    simpa using this
  · obtain ⟨h1, h2⟩ := hk _ (hfN x hx)
    exact hinj _ (N.sub_mem h1 hx) (by rw [map_sub]; exact h2)

/-- **Subquotient isomorphisms compose.** -/
theorem isoAdd_trans {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'}
    {ρ'' : Representation ℤ G W''} {N P : AddSubgroup W} {N' P' : AddSubgroup W'}
    {N'' P'' : AddSubgroup W''} (h₁ : IsoAdd ρ N P ρ' N' P') (h₂ : IsoAdd ρ' N' P' ρ'' N'' P'') :
    IsoAdd ρ N P ρ'' N'' P'' := by
  obtain ⟨f, ⟨hfN, hfP, hfeq⟩, hfinj, hfsurj⟩ := h₁
  obtain ⟨g, ⟨hgN, hgP, hgeq⟩, hginj, hgsurj⟩ := h₂
  refine ⟨g.comp f, ⟨fun x hx => hgN _ (hfN x hx), fun x hx => hgP _ (hfP x hx),
    fun k x hx => ?_⟩, fun x hx hx' => hfinj x hx (hginj _ (hfN x hx) hx'), fun y hy => ?_⟩
  · have e : g (f (ρ k x)) - ρ'' k (g (f x)) =
        g (f (ρ k x) - ρ' k (f x)) + (g (ρ' k (f x)) - ρ'' k (g (f x))) := by
      rw [map_sub]; abel
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [e]
    exact P''.add_mem (hgP _ (hfeq k x hx)) (hgeq k _ (hfN x hx))
  · obtain ⟨y', hy', hy'y⟩ := hgsurj y hy
    obtain ⟨x, hx, hxy'⟩ := hfsurj y' hy'
    refine ⟨x, hx, ?_⟩
    have e : g (f x) - y = g (f x - y') + (g y' - y) := by rw [map_sub]; abel
    simp only [AddMonoidHom.coe_comp, Function.comp_apply]
    rw [e]
    exact P''.add_mem (hgP _ hxy') hy'y

/-- **An equivariant additive isomorphism identifies subquotients with their images.** -/
theorem isoAdd_of_addEquiv {ρ : Representation ℤ G W} {ρ' : Representation ℤ G W'} (Θ : W ≃+ W')
    (hΘ : ∀ g w, Θ (ρ g w) = ρ' g (Θ w)) (N P : AddSubgroup W) :
    IsoAdd ρ N P ρ' (N.map Θ.toAddMonoidHom) (P.map Θ.toAddMonoidHom) := by
  refine ⟨Θ.toAddMonoidHom, ⟨fun x hx => ⟨x, hx, rfl⟩, fun x hx => ⟨x, hx, rfl⟩,
    fun g x _ => ?_⟩, fun x _ hx => ?_, fun y hy => ?_⟩
  · rw [AddEquiv.coe_toAddMonoidHom, hΘ, sub_self]
    exact AddSubgroup.zero_mem _
  · obtain ⟨x', hx', hxx⟩ := hx
    rw [Θ.injective hxx] at hx'
    exact hx'
  · obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx, by rw [sub_self]; exact AddSubgroup.zero_mem _⟩

end Iso

section Pi

variable {G W : Type*} [Group G] [AddCommGroup W]

open P6bC2Img

/-- The vectors of `W^m` supported on the coordinates `< k`. -/
def lowE (m k : ℕ) : AddSubgroup (Fin m → W) where
  carrier := {y | ∀ i : Fin m, k ≤ i.val → y i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
  neg_mem' := fun {a} ha i hi => by simp [ha i hi]

theorem lowE_inv (R : Representation ℤ G W) (m k : ℕ) : IsInv (piRep (Fin m) R) (lowE m k) :=
  fun g y hy i hi => by
    change R g (y i) = 0
    rw [hy i hi, map_zero]

theorem lowE_top (m : ℕ) : lowE (W := W) m m = ⊤ :=
  eq_top_iff.2 fun _ _ i hi => absurd i.2 (not_lt.2 hi)

theorem lowE_zero (m : ℕ) : lowE (W := W) m 0 = ⊥ :=
  eq_bot_iff.2 fun _ hy => (AddSubgroup.mem_bot).2 (funext fun i => hy i (Nat.zero_le _))

/-- **A simple subquotient of a power `W^m` is isomorphic to a simple subquotient of `W`.** Let
`k` be least with `N ≤ P + E_k` (`E_k` the vectors supported on the coordinates `< k`); then
`N ∩ (P + E_{k-1}) = P`, and the projection onto `E_k` along `P` followed by the coordinate
`k - 1` identifies `N/P` with a subquotient of `W`. -/
theorem exists_isoAdd_pi (p : ℕ) [Fact p.Prime] [Module (ZMod p) W]
    (R : Representation ℤ G W) (m : ℕ) {N P : AddSubgroup (Fin m → W)}
    (hs : IsSimpleAdd (piRep (Fin m) R) N P) :
    ∃ N' P' : AddSubgroup W, IsSimpleAdd R N' P' ∧ IsoAdd (piRep (Fin m) R) N P R N' P' := by
  classical
  have hex : ∃ k, N ≤ P ⊔ lowE m k := ⟨m, by rw [lowE_top]; exact le_sup_of_le_right le_top⟩
  set k := Nat.find hex with hkdef
  have hk : N ≤ P ⊔ lowE m k := Nat.find_spec hex
  have hkm : k ≤ m := Nat.find_min' hex (by rw [lowE_top]; exact le_sup_of_le_right le_top)
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, lowE_zero, sup_bot_eq] at hk
    exact (not_le_of_gt hs.lt) hk
  set i := k - 1 with hidef
  have hi : i < m := by omega
  have hmin : ¬N ≤ P ⊔ lowE m i := Nat.find_min hex (by omega)
  -- `N ∩ (P + E_i) = P`
  have hNi : N ⊓ (P ⊔ lowE m i) = P := by
    rcases hs.simple _ (le_inf hs.lt.le le_sup_left) inf_le_left
        (isInv_inf hs.invN (isInv_sup hs.invP (lowE_inv R m i))) with h | h
    · exact h
    · exact absurd (h ▸ inf_le_right) hmin
  -- the projection onto `E_k` along `P`
  obtain ⟨s, hs'⟩ := W20CogenSU.exists_proj (p := p) (lowE (W := W) m k) P
  have hsN : ∀ x ∈ N, s x ∈ lowE m k ∧ x - s x ∈ P := fun x hx =>
    hs' x (by rw [sup_comm]; exact hk hx)
  set ev : (Fin m → W) →+ W := Pi.evalAddMonoidHom (fun _ => W) ⟨i, hi⟩ with hev
  have hev_eq : ∀ g y, ev (piRep (Fin m) R g y) = R g (ev y) := fun _ _ => rfl
  -- elements of `E_k` vanishing at `i` lie in `E_i`
  have hEi : ∀ y ∈ lowE (W := W) m k, ev y = 0 → y ∈ lowE m i := by
    intro y hy hy0 j hj
    by_cases hji : j.val = i
    · have : j = ⟨i, hi⟩ := Fin.ext hji
      rw [this]
      exact hy0
    · exact hy j (by omega)
  set N' : AddSubgroup W := ((N ⊔ P) ⊓ lowE m k).map ev with hN'
  set P' : AddSubgroup W := (P ⊓ lowE m k).map ev with hP'
  have hinvN' : IsInv R N' := by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨_, isInv_inf (isInv_sup hs.invN hs.invP) (lowE_inv R m k) g y hy, hev_eq g y⟩
  have hinvP' : IsInv R P' := by
    rintro g _ ⟨y, hy, rfl⟩
    exact ⟨_, isInv_inf hs.invP (lowE_inv R m k) g y hy, hev_eq g y⟩
  have hPN' : P' ≤ N' := AddSubgroup.map_mono (inf_le_inf_right _ le_sup_right)
  have hiso : IsoAdd (piRep (Fin m) R) N P R N' P' := by
    refine ⟨ev.comp s, ⟨fun x hx => ?_, fun x hx => ?_, fun g x hx => ?_⟩, fun x hx hxP => ?_,
      fun y hy => ?_⟩
    · obtain ⟨h1, h2⟩ := hsN x hx
      refine ⟨s x, ⟨?_, h1⟩, rfl⟩
      have : s x = x - (x - s x) := by abel
      rw [this]
      exact AddSubgroup.sub_mem _ (AddSubgroup.mem_sup_left hx) (AddSubgroup.mem_sup_right h2)
    · obtain ⟨h1, h2⟩ := hsN x (hs.lt.le hx)
      refine ⟨s x, ⟨?_, h1⟩, rfl⟩
      have : s x = x - (x - s x) := by abel
      rw [this]
      exact P.sub_mem hx h2
    · obtain ⟨h1, h2⟩ := hsN _ (hs.invN g x hx)
      obtain ⟨h3, h4⟩ := hsN x hx
      refine ⟨s (piRep (Fin m) R g x) - piRep (Fin m) R g (s x),
        ⟨?_, (lowE m k).sub_mem h1 (lowE_inv R m k g _ h3)⟩, ?_⟩
      · have a := hs.invP g _ h4
        rw [map_sub] at a
        have e : s (piRep (Fin m) R g x) - piRep (Fin m) R g (s x) =
            (piRep (Fin m) R g x - piRep (Fin m) R g (s x)) -
              (piRep (Fin m) R g x - s (piRep (Fin m) R g x)) := by abel
        rw [e]
        exact P.sub_mem a h2
      · simp only [AddMonoidHom.coe_comp, Function.comp_apply, map_sub]
        rfl
    · obtain ⟨q, ⟨hqP, hqE⟩, hq⟩ := hxP
      obtain ⟨h1, h2⟩ := hsN x hx
      have hd : s x - q ∈ lowE m i :=
        hEi _ ((lowE m k).sub_mem h1 hqE) (by
          rw [map_sub, sub_eq_zero]
          exact hq.symm)
      have hx' : x ∈ P ⊔ lowE m i := by
        have : x = ((x - s x) + q) + (s x - q) := by abel
        rw [this]
        exact AddSubgroup.add_mem_sup (P.add_mem h2 hqP) hd
      rw [← hNi]
      exact ⟨hx, hx'⟩
    · obtain ⟨z, ⟨hzNP, hzE⟩, rfl⟩ := hy
      obtain ⟨n, hn, q, hq, rfl⟩ := AddSubgroup.mem_sup.1 hzNP
      obtain ⟨h1, h2⟩ := hsN n hn
      refine ⟨n, hn, s n - (n + q), ⟨?_, (lowE m k).sub_mem h1 hzE⟩, ?_⟩
      · have : s n - (n + q) = -((n - s n) + q) := by abel
        rw [this]
        exact P.neg_mem (P.add_mem h2 hq)
      · simp only [AddMonoidHom.coe_comp, Function.comp_apply, map_sub]
  exact ⟨N', P', isSimpleAdd_of_isoAdd hs hiso hinvN' hinvP' hPN', hiso⟩

end Pi

end GroupIso.W21CogenSU
