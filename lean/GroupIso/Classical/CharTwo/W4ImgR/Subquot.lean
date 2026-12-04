import GroupIso.Classical.Basic

/-!
# Subquotient isomorphisms: symmetry, composition, and the Jordan–Hölder step

Helpers for `GroupIso.Classical.P6bC2Img.orthogonal_sqTwistNoCommon` (`family:orthogonal-image`). For subquotients of representations over a field:

* `subquotIso_trans`, `subquotIso_symm`: `SubquotIso` composes and inverts (for invariant
  subquotients);
* `exists_chain_iso`: given a chain `0 = M₀ ≤ M₁ ≤ ⋯ ≤ M_L = W` of invariant subspaces whose
  steps are simple, every simple subquotient `N/P` is isomorphic to a step `M_{t+1}/M_t`, and is a
  trivial module when that step is (the Zassenhaus argument behind the Jordan–Hölder theorem).
-/

namespace GroupIso.W4ImgR

open GroupIso.Classical

variable {k G W W' W'' : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W]
  [AddCommGroup W'] [Module k W'] [AddCommGroup W''] [Module k W'']

/-- Composition of subquotient isomorphisms. -/
theorem subquotIso_trans {ρ : Representation k G W} {ρ' : Representation k G W'}
    {ρ'' : Representation k G W''} {N P : Submodule k W} {N' P' : Submodule k W'}
    {N'' P'' : Submodule k W''}
    (hN : ∀ g, ∀ x ∈ N, ρ g x ∈ N) (hN' : ∀ g, ∀ x ∈ N', ρ' g x ∈ N')
    (h₁ : SubquotIso ρ N P ρ' N' P') (h₂ : SubquotIso ρ' N' P' ρ'' N'' P'') :
    SubquotIso ρ N P ρ'' N'' P'' := by
  obtain ⟨f, f1, f2, f3, f4⟩ := h₁
  obtain ⟨f', f1', f2', f3', f4'⟩ := h₂
  refine ⟨f' ∘ₗ f, fun x hx => f1' _ (f1 x hx), fun x hx => ?_, fun y hy => ?_,
    fun g x hx => ?_⟩
  · simp only [LinearMap.comp_apply]; rw [f2' _ (f1 x hx), f2 x hx]
  · obtain ⟨x', hx', e'⟩ := f3' y hy
    obtain ⟨x, hx, e⟩ := f3 x' hx'
    refine ⟨x, hx, ?_⟩
    have hd : f x - x' ∈ N' := N'.sub_mem (f1 x hx) hx'
    have h1 : f' (f x - x') ∈ P'' := (f2' _ hd).2 e
    have := P''.add_mem h1 e'
    rwa [map_sub, sub_add_sub_cancel] at this
  · simp only [LinearMap.comp_apply]
    have hd : f (ρ g x) - ρ' g (f x) ∈ N' := N'.sub_mem (f1 _ (hN g x hx)) (hN' g _ (f1 x hx))
    have h1 : f' (f (ρ g x) - ρ' g (f x)) ∈ P'' := (f2' _ hd).2 (f4 g x hx)
    have := P''.add_mem h1 (f4' g (f x) (f1 x hx))
    rwa [map_sub, sub_add_sub_cancel] at this

/-- Inversion of subquotient isomorphisms (for invariant `N`, `N'`, `P'`). -/
theorem subquotIso_symm {ρ : Representation k G W} {ρ' : Representation k G W'}
    {N P : Submodule k W} {N' P' : Submodule k W'}
    (hN : ∀ g, ∀ x ∈ N, ρ g x ∈ N) (hN' : ∀ g, ∀ x ∈ N', ρ' g x ∈ N')
    (hP' : ∀ g, ∀ x ∈ P', ρ' g x ∈ P')
    (h : SubquotIso ρ N P ρ' N' P') : SubquotIso ρ' N' P' ρ N P := by
  obtain ⟨f, f1, f2, f3, f4⟩ := h
  set P'' : Submodule k N' := P'.comap N'.subtype
  let fN : N →ₗ[k] N' ⧸ P'' := P''.mkQ ∘ₗ f.restrict (p := N) (q := N') f1
  have hfN : ∀ x : N, fN x = P''.mkQ ⟨f x, f1 x x.2⟩ := fun _ => rfl
  have hsurj : LinearMap.range fN = ⊤ := by
    refine LinearMap.range_eq_top.2 fun q => ?_
    obtain ⟨⟨y, hy⟩, rfl⟩ := P''.mkQ_surjective q
    obtain ⟨x, hx, e⟩ := f3 y hy
    refine ⟨⟨x, hx⟩, ?_⟩
    rw [hfN, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact e
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective fN hsurj
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (N.subtype ∘ₗ s ∘ₗ P''.mkQ)
  have key : ∀ y ∈ N', g y ∈ N ∧ f (g y) - y ∈ P' := by
    intro y hy
    have e1 : g y = (s (P''.mkQ ⟨y, hy⟩) : W) := LinearMap.congr_fun hg ⟨y, hy⟩
    refine ⟨e1 ▸ (s _).2, ?_⟩
    have e2 := LinearMap.congr_fun hs (P''.mkQ ⟨y, hy⟩)
    rw [LinearMap.comp_apply, hfN, LinearMap.id_apply, Submodule.mkQ_apply,
      Submodule.mkQ_apply, Submodule.Quotient.eq] at e2
    rw [e1]; exact e2
  refine ⟨g, fun y hy => (key y hy).1, fun y hy => ?_, fun x hx => ?_, fun h y hy => ?_⟩
  · obtain ⟨hgN, hgP⟩ := key y hy
    constructor
    · intro hgy
      have := P'.sub_mem ((f2 _ hgN).2 hgy) hgP
      rwa [sub_sub_cancel] at this
    · intro hyP
      refine (f2 _ hgN).1 ?_
      have := P'.add_mem hgP hyP
      rwa [sub_add_cancel] at this
  · refine ⟨f x, f1 x hx, ?_⟩
    obtain ⟨hgN, hgP⟩ := key (f x) (f1 x hx)
    refine (f2 _ (N.sub_mem hgN hx)).1 ?_
    rwa [map_sub]
  · obtain ⟨hgN, hgP⟩ := key y hy
    obtain ⟨hgN2, hgP2⟩ := key (ρ' h y) (hN' h y hy)
    have hmem : g (ρ' h y) - ρ h (g y) ∈ N := N.sub_mem hgN2 (hN h _ hgN)
    refine (f2 _ hmem).1 ?_
    have h3 := f4 h (g y) hgN
    have h4 := hP' h _ hgP
    rw [map_sub] at h4
    have := P'.sub_mem (P'.add_mem hgP2 (P'.neg_mem h4)) h3
    convert this using 1
    rw [map_sub]; abel

/-- **The Jordan–Hölder step.** Let `0 = M₀ ≤ M₁ ≤ ⋯ ≤ M_L = W` be invariant subspaces whose steps
`M_{t+1}/M_t` admit no invariant subspace strictly between. Then every simple subquotient `N/P` is
isomorphic to a nonzero step `M_{t+1}/M_t`, and `N/P` is a trivial module if that step is. -/
theorem exists_chain_iso {ρ : Representation k G W} (M : ℕ → Submodule k W) (L : ℕ)
    (h0 : M 0 = ⊥) (hL : M L = ⊤) (hmono : ∀ t, M t ≤ M (t + 1))
    (hinv : ∀ t g, ∀ x ∈ M t, ρ g x ∈ M t)
    (hsimp : ∀ t < L, ∀ X : Submodule k W, M t ≤ X → X ≤ M (t + 1) →
      (∀ g, ∀ x ∈ X, ρ g x ∈ X) → X = M t ∨ X = M (t + 1))
    {N P : Submodule k W} (hNP : IsSimpleSubquot ρ N P) :
    ∃ t < L, M t < M (t + 1) ∧ SubquotIso ρ N P ρ (M (t + 1)) (M t) ∧
      ((∀ g, ∀ x ∈ M (t + 1), ρ g x - x ∈ M t) → ∀ g, ∀ x ∈ N, ρ g x - x ∈ P) := by
  obtain ⟨hlt, hN, hP, hsimple⟩ := hNP
  set Qt : ℕ → Submodule k W := fun t => P ⊔ (N ⊓ M t) with hQt
  have hQinv : ∀ t g, ∀ x ∈ Qt t, ρ g x ∈ Qt t := by
    intro t g x hx
    obtain ⟨p, hp, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hP g p hp)
      ⟨hN g y (Submodule.mem_inf.1 hy).1, hinv t g y (Submodule.mem_inf.1 hy).2⟩
  have hQ : ∀ t, Qt t = P ∨ Qt t = N := fun t =>
    hsimple (Qt t) le_sup_left (sup_le hlt.le inf_le_left) (hQinv t)
  have hQL : Qt L = N := by
    simp only [hQt, hL, inf_top_eq]; exact sup_eq_right.2 hlt.le
  have hL0 : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · exfalso
      have : N ≤ P := by
        intro x _
        have : x ∈ M 0 := by rw [hL]; trivial
        rw [h0] at this
        rw [(Submodule.mem_bot k).1 this]; exact P.zero_mem
      exact (not_le_of_gt hlt) this
    · exact h
  have hex : ∃ t, Qt (t + 1) = N := ⟨L - 1, by rw [Nat.sub_add_cancel hL0]; exact hQL⟩
  classical
  set t := Nat.find hex with ht
  have hQt1 : Qt (t + 1) = N := Nat.find_spec hex
  have hQt0 : Qt t = P := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h]; simp only [hQt, h0, inf_bot_eq, sup_bot_eq]
    · obtain ⟨t', ht'⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have := Nat.find_min hex (show t' < Nat.find hex by omega)
      rw [ht']
      exact (hQ (t' + 1)).resolve_right this
  have htL : t < L := by
    have : t ≤ L - 1 := Nat.find_min' hex (by rw [Nat.sub_add_cancel hL0]; exact hQL)
    omega
  set Ls := N ⊓ M (t + 1) with hLs
  have hLsinv : ∀ g, ∀ x ∈ Ls, ρ g x ∈ Ls := fun g x hx =>
    ⟨hN g x hx.1, hinv (t + 1) g x hx.2⟩
  have ha : P ⊔ Ls = N := hQt1
  have hb : N ⊓ M t ≤ P := by
    have : N ⊓ M t ≤ Qt t := le_sup_right
    rwa [hQt0] at this
  have hc : ¬Ls ≤ M t := by
    intro h
    have : Ls ≤ P := fun x hx => hb ⟨hx.1, h hx⟩
    rw [sup_eq_left.2 this] at ha
    exact hlt.ne ha
  have hd : Ls ⊔ M t = M (t + 1) := by
    rcases hsimp t htL (Ls ⊔ M t) le_sup_right (sup_le inf_le_right (hmono t)) (by
      intro g x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup (hLsinv g y hy) (hinv t g z hz)) with h | h
    · exact absurd (le_sup_left.trans h.le) hc
    · exact h
  have he : Ls ⊓ P ≤ M t := by
    rcases hsimp t htL ((Ls ⊓ P) ⊔ M t) le_sup_right
      (sup_le (inf_le_left.trans inf_le_right) (hmono t)) (by
      intro g x hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [map_add]
      exact Submodule.add_mem_sup ⟨hLsinv g y hy.1, hP g y hy.2⟩ (hinv t g z hz)) with h | h
    · exact le_sup_left.trans h.le
    · exfalso
      have hLP : Ls ≤ P := by
        intro y hy
        have hy' : y ∈ (Ls ⊓ P) ⊔ M t := by rw [h]; exact hy.2
        obtain ⟨p, hp, m, hm, hpm⟩ := Submodule.mem_sup.1 hy'
        have hmN : m ∈ N := by
          have : m = y - p := by rw [← hpm]; abel
          rw [this]; exact N.sub_mem hy.1 hp.1.1
        rw [← hpm]; exact P.add_mem hp.2 (hb ⟨hmN, hm⟩)
      rw [sup_eq_left.2 hLP] at ha
      exact hlt.ne ha
  have hstrict : M t < M (t + 1) :=
    lt_of_le_of_ne (hmono t) fun h => hc (by rw [h]; exact inf_le_right)
  -- the two identity isomorphisms out of `Ls / (Ls ∩ M t)`
  have isoA : SubquotIso ρ Ls (Ls ⊓ M t) ρ N P := by
    refine ⟨LinearMap.id, fun x hx => hx.1, fun x hx => ⟨fun h => ⟨hx, he ⟨hx, h⟩⟩,
      fun h => hb ⟨h.1.1, h.2⟩⟩, fun y hy => ?_, fun g x _ => by simp⟩
    rw [← ha] at hy
    obtain ⟨p, hp, x, hx, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨x, hx, by simpa using P.neg_mem hp⟩
  have isoB : SubquotIso ρ Ls (Ls ⊓ M t) ρ (M (t + 1)) (M t) := by
    refine ⟨LinearMap.id, fun x hx => hx.2, fun x hx => ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩,
      fun y hy => ?_, fun g x _ => by simp⟩
    rw [← hd] at hy
    obtain ⟨x, hx, m, hm, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨x, hx, by simpa using (M t).neg_mem hm⟩
  refine ⟨t, htL, hstrict, subquotIso_trans hN hLsinv (subquotIso_symm hLsinv hN hP isoA) isoB,
    fun htriv g x hx => ?_⟩
  rw [← ha] at hx
  obtain ⟨p, hp, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
  have h1 : ρ g y - y ∈ N ⊓ M t := ⟨N.sub_mem (hN g y hy.1) hy.1, htriv g y hy.2⟩
  have : ρ g (p + y) - (p + y) = (ρ g p - p) + (ρ g y - y) := by rw [map_add]; abel
  rw [this]
  exact P.add_mem (P.sub_mem (hP g p hp) hp) (hb h1)

end GroupIso.W4ImgR
