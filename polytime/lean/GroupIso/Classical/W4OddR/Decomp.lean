import GroupIso.Classical.W4OddR.SumSimple

/-!
# Decompositions `S ⊕ ⊕_j R_j` with `R_j ≅ M`

Helpers for `GroupIso.Classical.odd_image_sameFactor` (`family:odd-image`), namespace
`GroupIso.Classical.W4OddR`. `HasDecomp ρ ρM M div` is the conclusion of `SameFactorDecomp` for a
representation `ρ` on `W` (a semisimple `S`, independent `R_j` each equivariantly isomorphic to
`M ≤ V` under `ρM`, and no `R_j` unless `div`), with a finite index type in place of `Fin k`
(`HasDecomp.toFin` converts). It is stable under equivariant additive isomorphisms of `W`
(`HasDecomp.comap`), of the target (`HasDecomp.target`), and under finite direct sums
(`hasDecomp_pi`). `hasDecomp_mk` absorbs the `R_j` into `S` when `div` fails and `M` is
semisimple.
-/

namespace GroupIso.Classical.W4OddR

open Matrix

variable {D W V : Type*} [Group D] [AddCommGroup W] [AddCommGroup V]

/-- The conclusion of `SameFactorDecomp`, with a finite index type. -/
def HasDecomp (ρ : Representation ℤ D W) (ρM : Representation ℤ D V) (M : AddSubgroup V)
    (div : Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : AddSubgroup W) (R : ι → AddSubgroup W),
    IsInv ρ S ∧ (∀ j, IsInv ρ (R j)) ∧ iSupIndep R ∧ S ⊓ (⨆ j, R j) = ⊥ ∧
      S ⊔ (⨆ j, R j) = ⊤ ∧ SumSimple ρ S ∧ (Nonempty ι → div) ∧
      ∀ j, ∃ f : W →+ V, (∀ x ∈ R j, f x = 0 → x = 0) ∧ (R j).map f = M ∧
        ∀ g, ∀ x ∈ R j, f (ρ g x) = ρM g (f x)

/-- Convert the index type to `Fin k`. -/
theorem HasDecomp.toFin [Finite W] {ρ : Representation ℤ D W} {ρM : Representation ℤ D V}
    {M : AddSubgroup V} {div : Prop} (h : HasDecomp ρ ρM M div) :
    ∃ (S : AddSubgroup W) (k : ℕ) (R : Fin k → AddSubgroup W),
      IsInv ρ S ∧ (∀ j, IsInv ρ (R j)) ∧ iSupIndep R ∧
      S ⊓ (⨆ j, R j) = ⊥ ∧ S ⊔ (⨆ j, R j) = ⊤ ∧ IsSemisimpleAdd ρ S ∧ (0 < k → div) ∧
      ∀ j, ∃ f : W →+ V, (∀ x ∈ R j, f x = 0 → x = 0) ∧ (R j).map f = M ∧
        ∀ g, ∀ x ∈ R j, f (ρ g x) = ρM g (f x) := by
  obtain ⟨ι, _, S, R, hS, hR, hind, hinf, hsup, hss, hdiv, hf⟩ := h
  let e := Fintype.equivFin ι
  refine ⟨S, Fintype.card ι, R ∘ e.symm, hS, fun j => hR _, hind.comp e.symm.injective, ?_, ?_,
    ss_of_sumSimple hss, fun hk => hdiv (Fintype.card_pos_iff.1 hk), fun j => hf _⟩
  · rw [← hinf]
    congr 1
    exact e.symm.iSup_comp (g := R)
  · rw [← hsup]
    congr 1
    exact e.symm.iSup_comp (g := R)

/-- A sum of simples is a decomposition without `R_j`. -/
theorem hasDecomp_of_sumSimple {ρ : Representation ℤ D W} (ρM : Representation ℤ D V)
    (M : AddSubgroup V) (div : Prop) (h : SumSimple ρ ⊤) : HasDecomp ρ ρM M div :=
  ⟨PEmpty, inferInstance, ⊤, PEmpty.elim, isInv_top ρ, fun j => j.elim,
    iSupIndep_subsingleton _, by simp, by simp, h, fun h => (h.some).elim, fun j => j.elim⟩

/-- **Assembling a decomposition**: when `div` fails and `M` is a sum of simples, the `R_j` are
absorbed into `S`. -/
theorem hasDecomp_mk {ρ : Representation ℤ D W} {ρM : Representation ℤ D V} {M : AddSubgroup V}
    {div : Prop} (hM : ¬div → SumSimple ρM M) (ι : Type) [Fintype ι] (S : AddSubgroup W)
    (R : ι → AddSubgroup W) (hS : IsInv ρ S) (hR : ∀ j, IsInv ρ (R j)) (hind : iSupIndep R)
    (hinf : S ⊓ (⨆ j, R j) = ⊥) (hsup : S ⊔ (⨆ j, R j) = ⊤) (hss : SumSimple ρ S)
    (hf : ∀ j, ∃ f : W →+ V, (∀ x ∈ R j, f x = 0 → x = 0) ∧ (R j).map f = M ∧
        ∀ g, ∀ x ∈ R j, f (ρ g x) = ρM g (f x)) : HasDecomp ρ ρM M div := by
  by_cases hd : div
  · exact ⟨ι, inferInstance, S, R, hS, hR, hind, hinf, hsup, hss, fun _ => hd, hf⟩
  refine hasDecomp_of_sumSimple ρM M div ?_
  rw [← hsup]
  refine sumSimple_sup hss (sumSimple_iSup fun j => ?_)
  obtain ⟨f, hinj, hmap, heq⟩ := hf j
  exact sumSimple_comap id Function.surjective_id f (hR j) hinj hmap heq (hM hd)

/-- **Transport along an equivariant additive isomorphism** of the modules. -/
theorem HasDecomp.comap {W' : Type*} [AddCommGroup W'] {ρ : Representation ℤ D W}
    {ρ' : Representation ℤ D W'} {ρM : Representation ℤ D V} {M : AddSubgroup V} {div : Prop}
    (e : W ≃+ W') (he : ∀ g x, e (ρ g x) = ρ' g (e x)) (h : HasDecomp ρ' ρM M div) :
    HasDecomp ρ ρM M div := by
  obtain ⟨ι, _, S, R, hS, hR, hind, hinf, hsup, hss, hdiv, hf⟩ := h
  let O := e.comapAddSubgroup
  have hO : ∀ X : AddSubgroup W', O X = X.comap e.toAddMonoidHom := fun _ => rfl
  have hinv : ∀ X, IsInv ρ' X → IsInv ρ (O X) := fun X hX g x hx => by
    rw [hO] at hx ⊢
    change e (ρ g x) ∈ X
    rw [he]
    exact hX g _ hx
  refine ⟨ι, inferInstance, O S, fun j => O (R j), hinv S hS, fun j => hinv _ (hR j),
    hind.map_orderIso O, ?_, ?_, ?_, hdiv, fun j => ?_⟩
  · rw [← O.map_iSup, ← O.map_inf, hinf, O.map_bot]
  · rw [← O.map_iSup, ← O.map_sup, hsup, O.map_top]
  · refine sumSimple_comap id Function.surjective_id e.toAddMonoidHom (hinv S hS)
      (fun x _ hx => e.injective (by rw [map_zero]; exact hx)) ?_ (fun g x _ => he g x) hss
    rw [hO]
    exact AddSubgroup.map_comap_eq_self_of_surjective e.surjective S
  · obtain ⟨f, hinj, hmap, heq⟩ := hf j
    refine ⟨f.comp e.toAddMonoidHom, fun x hx h0 => e.injective ?_, ?_, fun g x hx => ?_⟩
    · rw [map_zero]
      exact hinj _ hx h0
    · rw [← hmap, ← AddSubgroup.map_map]
      change AddSubgroup.map f (AddSubgroup.map e.toAddMonoidHom
        ((R j).comap e.toAddMonoidHom)) = _
      rw [AddSubgroup.map_comap_eq_self_of_surjective e.surjective]
    · change f (e (ρ g x)) = ρM g (f (e x))
      rw [he]
      exact heq g _ hx

/-- **Change of target** along an additive map injective and equivariant on `M`. -/
theorem HasDecomp.target {V' : Type*} [AddCommGroup V'] {ρ : Representation ℤ D W}
    {ρM : Representation ℤ D V} {ρM' : Representation ℤ D V'} {M : AddSubgroup V}
    {M' : AddSubgroup V'} {div : Prop} (h' : V →+ V') (hinj : ∀ y ∈ M, h' y = 0 → y = 0)
    (hmap : M.map h' = M') (heq : ∀ g, ∀ y ∈ M, h' (ρM g y) = ρM' g (h' y))
    (h : HasDecomp ρ ρM M div) : HasDecomp ρ ρM' M' div := by
  obtain ⟨ι, _, S, R, hS, hR, hind, hinf, hsup, hss, hdiv, hf⟩ := h
  refine ⟨ι, inferInstance, S, R, hS, hR, hind, hinf, hsup, hss, hdiv, fun j => ?_⟩
  obtain ⟨f, hfinj, hfmap, hfeq⟩ := hf j
  have hfM : ∀ x ∈ R j, f x ∈ M := fun x hx => hfmap ▸ ⟨x, hx, rfl⟩
  refine ⟨h'.comp f, fun x hx h0 => hfinj x hx (hinj _ (hfM x hx) h0), ?_, fun g x hx => ?_⟩
  · rw [← AddSubgroup.map_map, hfmap, hmap]
  · change h' (f (ρ g x)) = ρM' g (h' (f x))
    rw [hfeq g x hx]
    exact heq g _ (hfM x hx)

/-- The componentwise representation on `Fin m → W`. -/
noncomputable def piRep {m : ℕ} (ρ : Fin m → Representation ℤ D W) :
    Representation ℤ D (Fin m → W) where
  toFun g := AddMonoidHom.toIntLinearMap
    { toFun := fun x j => ρ j g (x j)
      map_zero' := by ext j; simp
      map_add' := fun x y => by ext j; simp }
  map_one' := by ext x j; simp
  map_mul' g h := by ext x j; simp

@[simp] theorem piRep_apply {m : ℕ} (ρ : Fin m → Representation ℤ D W) (g : D) (x : Fin m → W)
    (j : Fin m) : piRep ρ g x j = ρ j g (x j) := rfl

theorem mem_map_single {m : ℕ} {j : Fin m} {X : AddSubgroup W} {x : Fin m → W}
    (hx : x ∈ X.map (AddMonoidHom.single (fun _ : Fin m => W) j)) : x j ∈ X ∧ ∀ j' ≠ j, x j' = 0 := by
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨by simpa using hy, fun j' hj' => ?_⟩
  simp [hj']

theorem map_eval_map_single {m : ℕ} (j : Fin m) (X : AddSubgroup W) :
    (X.map (AddMonoidHom.single (fun _ : Fin m => W) j)).map (Pi.evalAddMonoidHom (fun _ : Fin m => W) j) = X := by
  rw [AddSubgroup.map_map]
  convert AddSubgroup.map_id X using 2
  ext y
  simp

/-- **Finite direct sums** of decompositions. -/
theorem hasDecomp_pi {m : ℕ} {ρ : Fin m → Representation ℤ D W} {ρM : Representation ℤ D V}
    {M : AddSubgroup V} {div : Prop} (h : ∀ j, HasDecomp (ρ j) ρM M div) :
    HasDecomp (piRep ρ) ρM M div := by
  choose ι hι S R hS hR hind hinf hsup hss hdiv hf using h
  let sg : ∀ j : Fin m, W →+ (Fin m → W) := fun j => AddMonoidHom.single (fun _ : Fin m => W) j
  let ev : ∀ j : Fin m, (Fin m → W) →+ W := fun j => Pi.evalAddMonoidHom _ j
  let S' : AddSubgroup (Fin m → W) := ⨆ j, (S j).map (sg j)
  let R' : (Σ j, ι j) → AddSubgroup (Fin m → W) := fun s => (R s.1 s.2).map (sg s.1)
  have hsg_eq : ∀ j g y, sg j (ρ j g y) = piRep ρ g (sg j y) := fun j g y => by
    ext j'
    by_cases h : j' = j
    · subst h; simp [sg]
    · simp [sg, h]
  have hinv_map : ∀ j (X : AddSubgroup W), IsInv (ρ j) X → IsInv (piRep ρ) (X.map (sg j)) := by
    rintro j X hX g _ ⟨y, hy, rfl⟩
    exact ⟨ρ j g y, hX g y hy, hsg_eq j g y⟩
  have hev_le : ∀ j : Fin m, (⨆ s, R' s).map (ev j) ≤ ⨆ a, R j a := by
    intro j
    rw [AddSubgroup.map_iSup]
    refine iSup_le fun s => ?_
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    by_cases h : s.1 = j
    · obtain ⟨j', a⟩ := s
      simp only at h
      subst h
      exact AddSubgroup.mem_iSup_of_mem a (by simpa [ev, sg] using hy)
    · have : ev j (sg s.1 y) = 0 := by simp [ev, sg, Ne.symm h]
      rw [this]
      exact zero_mem _
  have hS'mem : ∀ x ∈ S', ∀ j, x j ∈ S j := by
    intro x hx j
    have : x j ∈ S'.map (ev j) := ⟨x, hx, rfl⟩
    rw [AddSubgroup.map_iSup] at this
    refine (iSup_le fun j' => ?_ : (⨆ j', ((S j').map (sg j')).map (ev j)) ≤ S j) this
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    by_cases h : j' = j
    · subst h; simpa [ev, sg] using hy
    · have : ev j (sg j' y) = 0 := by simp [ev, sg, Ne.symm h]
      rw [this]
      exact zero_mem _
  refine ⟨Σ j, ι j, inferInstance, S', R', ?_, fun s => hinv_map s.1 _ (hR s.1 s.2), ?_, ?_, ?_,
    ?_, fun ⟨s⟩ => hdiv s.1 ⟨s.2⟩, fun s => ?_⟩
  · intro g x hx
    have : S' ≤ S'.comap (piRep ρ g).toAddMonoidHom :=
      iSup_le fun j y hy => AddSubgroup.mem_iSup_of_mem j (hinv_map j _ (hS j) g y hy)
    exact this hx
  · rw [iSupIndep_def]
    rintro ⟨j, a⟩
    rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    obtain ⟨hxj, hx0⟩ := mem_map_single hx1
    have hj : x j ∈ (⨆ b, ⨆ (_ : b ≠ a), R j b) := by
      have : x j ∈ (⨆ (s : Σ j, ι j) (_ : s ≠ ⟨j, a⟩), R' s).map (ev j) := ⟨x, hx2, rfl⟩
      rw [AddSubgroup.map_iSup] at this
      have key : (⨆ (s : Σ j, ι j), (⨆ (_ : s ≠ ⟨j, a⟩), R' s).map (ev j)) ≤
          ⨆ b, ⨆ (_ : b ≠ a), R j b := by
        refine iSup_le fun s => ?_
        rw [AddSubgroup.map_iSup]
        refine iSup_le fun hs => ?_
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        by_cases h : s.1 = j
        · obtain ⟨j', b⟩ := s
          simp only at h
          subst h
          have hb : b ≠ a := fun hb => hs (by rw [hb])
          exact AddSubgroup.mem_iSup_of_mem b (AddSubgroup.mem_iSup_of_mem hb
            (by simpa [ev, sg] using hy))
        · have : ev j (sg s.1 y) = 0 := by simp [ev, sg, Ne.symm h]
          rw [this]
          exact zero_mem _
      exact key this
    have h0 : x j ∈ (⊥ : AddSubgroup W) := by
      have := (iSupIndep_def.1 (hind j) a)
      rw [disjoint_iff] at this
      rw [← this]
      exact ⟨hxj, hj⟩
    rw [AddSubgroup.mem_bot] at h0 ⊢
    ext j'
    by_cases h : j' = j
    · subst h; exact h0
    · exact hx0 j' h
  · rw [eq_bot_iff]
    rintro x ⟨hxS, hxR⟩
    rw [AddSubgroup.mem_bot]
    ext j
    have h1 := hS'mem x hxS j
    have h2 : x j ∈ ⨆ a, R j a := hev_le j ⟨x, hxR, rfl⟩
    have : x j ∈ S j ⊓ ⨆ a, R j a := ⟨h1, h2⟩
    rw [hinf j, AddSubgroup.mem_bot] at this
    exact this
  · rw [eq_top_iff]
    intro x _
    rw [← Finset.univ_sum_single x]
    refine sum_mem fun j _ => ?_
    have hxj : x j ∈ S j ⊔ ⨆ a, R j a := by rw [hsup j]; exact AddSubgroup.mem_top _
    have : (S j ⊔ ⨆ a, R j a).map (sg j) ≤ S' ⊔ ⨆ s, R' s := by
      rw [AddSubgroup.map_sup, AddSubgroup.map_iSup]
      exact sup_le_sup (le_iSup (fun j => (S j).map (sg j)) j)
        (iSup_le fun a => le_iSup R' ⟨j, a⟩)
    exact this ⟨x j, hxj, rfl⟩
  · refine sumSimple_iSup fun j => ?_
    refine sumSimple_comap id Function.surjective_id (ev j) (hinv_map j _ (hS j)) ?_ ?_ ?_
      (hss j)
    · intro x hx h0
      obtain ⟨-, hx0⟩ := mem_map_single hx
      ext j'
      by_cases h : j' = j
      · subst h; exact h0
      · exact hx0 j' h
    · exact map_eval_map_single j (S j)
    · intro g x _
      rfl
  · obtain ⟨j, a⟩ := s
    obtain ⟨f, hinj, hmap, heq⟩ := hf j a
    refine ⟨f.comp (ev j), fun x hx h0 => ?_, ?_, fun g x hx => ?_⟩
    · obtain ⟨hxj, hx0⟩ := mem_map_single hx
      ext j'
      by_cases h : j' = j
      · subst h; exact hinj _ hxj h0
      · exact hx0 j' h
    · rw [← AddSubgroup.map_map, map_eval_map_single, hmap]
    · exact heq g (x j) (mem_map_single hx).1

end GroupIso.Classical.W4OddR
