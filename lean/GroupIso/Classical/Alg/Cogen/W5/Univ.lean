import GroupIso.Classical.OddChainInj

/-!
# The odd-characteristic cogenerator: detection by a fixed universal model

A helper for `W3Cogen.oddModel_of_fieldData` (`family:representation-reduction`), namespace
`GroupIso.Classical.W4OddR` (it reuses the private vocabulary of `Classical/W4OddR/Emb/`).

"Proposition `family:odd-image` and Lemma `family:chain-injectives` give the injective types and
their embeddings in full matrix spaces modulo fixed scalar subspaces. The semisimple types are
already summands of the input matrix spaces" (`family:representation-reduction`). The proof of
`chain_injectives_embedding` (`W4OddR.embeds_of_decomp`) detects every vector `x ∈ N \ P` of a
subquotient of a `HomSum` `B` by a map into one of finitely many target models that depend only on
`B` and the factors: `B` itself (with zero denominator) or one of the chain injectives
`chainModel e` of the factors with `p ∣ n_i` (`divIdx`). `univ_detect` records this: the direct sum
of these models is a cogenerator for every subquotient of `B` that does not depend on `N` and `P`,
which the algorithm can therefore write down in coordinates before knowing `N/P`.

* `divSet`, `divIdx`: the factors with `p ∣ n_i`, in increasing order.
* `UnivDetect`: `x` is detected by an equivariant map `B → B` vanishing on `P`, or by a map into a
  chain injective with image in its numerator.
* `univ_of_decomp`: the proof of `W4OddR.embeds_of_decomp` with this conclusion (`family:matrix-enveloping-algebras-injective-quotients`).
* `univ_detect`: for every `HomSum`, from `family:odd-image` (as in `family_chain_injectives`).
  Proved; it uses `W4OddR.crossFactor_semisimple` (proved in wave 5, `W5Cogen.crossFactor_ss`)
  through `W4OddR.homSum_decomp`.
-/

namespace GroupIso.Classical.W4OddR

open Matrix

variable {p t : ℕ} [Fact p.Prime] {Fs : Fin t → ClFactor p}

/-! ### The factors with `p ∣ n_i` -/

variable (Fs) in
/-- The factors with `p ∣ n_i`. -/
def divSet : Finset (Fin t) := Finset.univ.filter fun i => p ∣ (Fs i).n

variable (Fs) in
/-- The factors with `p ∣ n_i`, in increasing order. -/
def divIdx : Fin (divSet Fs).card → Fin t := fun j => (divSet Fs).orderEmbOfFin rfl j

omit [Fact p.Prime] in
variable (Fs) in
theorem divIdx_injective : Function.Injective (divIdx Fs) :=
  fun _ _ h => ((divSet Fs).orderEmbOfFin rfl).injective h

omit [Fact p.Prime] in
variable (Fs) in
theorem divIdx_dvd (j : Fin (divSet Fs).card) : p ∣ (Fs (divIdx Fs j)).n :=
  (Finset.mem_filter.1 ((divSet Fs).orderEmbOfFin_mem rfl j)).2

omit [Fact p.Prime] in
variable (Fs) in
theorem exists_divIdx (i : Fin t) (hi : p ∣ (Fs i).n) : ∃ j, divIdx Fs j = i := by
  have : i ∈ Set.range ((divSet Fs).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  exact this

/-! ### Detection -/

/-- **Detection of `x ∈ N \ P` by the universal model**: by an equivariant (on `N`) additive map
`B → B` vanishing on `P` and not on `x`, or by an additive map `f` into the chain injective
`chainN e / chainP e` of the factors with `p ∣ n_i` with image in `chainN e`, `f(P) ≤ chainP e`,
equivariant on `N` modulo `chainP e`, and `f x ∉ chainP e`. -/
def UnivDetect (Hs : HomSum Fs) (N P : AddSubgroup Hs.B) (x : Hs.B) : Prop :=
  (∃ f : Hs.B →+ Hs.B, (∀ y ∈ P, f y = 0) ∧ (∀ g, ∀ y ∈ N, f (Hs.rep g y) = Hs.rep g (f y)) ∧
    f x ≠ 0) ∨
  ∃ (e : Option (Fin (divSet Fs).card)) (f : Hs.B →+ P6bC2Adj.JW (subFam Fs (divIdx Fs))),
    (∀ y, f y ∈ chainN Fs (divIdx Fs) e) ∧ (∀ y ∈ P, f y ∈ chainP Fs (divIdx Fs) e) ∧
    (∀ g, ∀ y ∈ N, f (Hs.rep g y) - chainRep Fs (divIdx Fs) g (f y) ∈
      chainP Fs (divIdx Fs) e) ∧
    f x ∉ chainP Fs (divIdx Fs) e

/-- **Detection by the universal model, for a decomposed `HomSum`** (`family:matrix-enveloping-algebras-injective-quotients`; the
proof of `W4OddR.embeds_of_decomp`, with the target of each vector made explicit). Every
`x ∈ N \ P` is detected either by an equivariant map `B → B` vanishing on `P` (a projection onto a
semisimple submodule of `B`, `family:chain-injectives`), or by a map into one of the chain injectives
`chainN e / chainP e` of the factors with `p ∣ n_i` (`family:chain-injectives`), with image in `chainN e`.
-/
theorem univ_of_decomp (hp : p ≠ 2) (hF : ClProd.Stable Fs)
    (hf : ∀ i, OddFactorFacts p (Fs i).form) (hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n))
    (hs : ∀ i, p ∣ (Fs i).n → SingleChainAlgebra (Fs i).form) (Hs : HomSum Fs)
    {κ : Type} [Fintype κ] (R : κ → AddSubgroup Hs.B) (ix : κ → Fin t)
    (fR : ∀ k, Hs.B →+ Matrix (Fin (Fs (ix k)).n) (Fin (Fs (ix k)).n) (Fs (ix k)).K)
    (hRinv : ∀ k, IsInv Hs.rep (R k)) (hdiv : ∀ k, p ∣ (Fs (ix k)).n)
    (hinj : ∀ k, ∀ x ∈ R k, fR k x = 0 → x = 0)
    (himg : ∀ k, (R k).map (fR k) = adjM (Fs (ix k)).form)
    (heq : ∀ k g, ∀ x ∈ R k, fR k (Hs.rep g x) = conjRep (Fs (ix k)).form (g (ix k)) (fR k x))
    (S : AddSubgroup Hs.B) (_hSinv : IsInv Hs.rep S) (hSss : IsSemisimpleAdd Hs.rep S)
    (hSR : S ⊓ (⨆ k, R k) = ⊥) (hSR' : S ⊔ (⨆ k, R k) = ⊤)
    (N P : AddSubgroup Hs.B) (hPN : P ≤ N) (hN : IsInv Hs.rep N) (hP : IsInv Hs.rep P)
    (x : Hs.B) (hxN : x ∈ N) (hxP : x ∉ P) : UnivDetect Hs N P x := by
  classical
  -- the factors with `p ∣ n_i`
  unfold UnivDetect
  set ι : Fin (divSet Fs).card → Fin t := divIdx Fs with hιdef
  have hι : Function.Injective ι := divIdx_injective Fs
  have hdivι : ∀ j, p ∣ (Fs (ι j)).n := divIdx_dvd Fs
  have hI : ∀ i, p ∣ (Fs i).n → ∃ j, ι j = i := exists_divIdx Fs
  set ρ := Hs.rep with hρ
  have hW := homSum_p Hs
  have hW' := chainW_p Fs ι
  have hPinv := isInv_chainP Fs ι
  have hPNE := chainP_le Fs ι hF
  -- the linked part of `S` and its complement
  set 𝒯 : Set (AddSubgroup Hs.B) := {Y | Y ≤ S ∧ IsSimpleInv ρ Y ∧
    Linked ρ (chainRep Fs ι) (chainN Fs ι) (chainP Fs ι) Y ⊥} with h𝒯
  have : Fintype 𝒯 := Fintype.ofFinite _
  set Slk := ⨆ Y : 𝒯, (Y : AddSubgroup Hs.B) with hSlk
  have hSlkinv : IsInv ρ Slk := isInv_sSup ρ (𝒯 := Set.range fun Y : 𝒯 => (Y : AddSubgroup Hs.B))
    (by rintro _ ⟨Y, rfl⟩; exact Y.2.2.1.1)
  have hSlkS : Slk ≤ S := iSup_le fun Y => Y.2.1
  obtain ⟨So, hSoinv, hSoS, hSoSlk, hSosup⟩ := hSss Slk hSlkS hSlkinv
  have hSoss : IsSemisimpleAdd ρ So := ss_of_le hSss hSoS hSoinv
  have hRsupinv : IsInv ρ (⨆ k, R k) := isInv_sSup ρ (𝒯 := Set.range R)
    (by rintro _ ⟨k, rfl⟩; exact hRinv k)
  set X := (⨆ k, R k) ⊔ Slk with hX
  have hXinv : IsInv ρ X := P6bOddImg.isInv_sup ρ hRsupinv hSlkinv
  have hgood : Good ρ (chainRep Fs ι) (chainN Fs ι) (chainP Fs ι) X := by
    refine good_sup hW hW' hPinv hPNE hRsupinv hSlkinv
      (good_iSup hW hW' hPinv hPNE hRinv fun k => ?_)
      (good_iSup hW hW' hPinv hPNE (fun Y => Y.2.2.1.1) fun Y => good_of_simple Y.2.2.1 Y.2.2.2)
    obtain ⟨j, hj⟩ := hI (ix k) (hdiv k)
    exact good_chain' hp hF hW j hj (hs _ (hdiv k)) (hRinv k) (fR k) (hinj k) (himg k) (heq k)
  have hrel : RelOn ρ (chainRep Fs ι) X := by
    refine relOn_sup (relOn_iSup fun k => ?_) (relOn_iSup fun Y => relOn_linked Y.2.2.1.1 Y.2.2.2)
    obtain ⟨j, hj⟩ := hI (ix k) (hdiv k)
    exact relOn_chain' j hj (hRinv k) (fR k) (hinj k) (heq k)
  have hXSo' : X ⊔ So = ⊤ := by
    rw [hX, sup_assoc, sup_comm Slk So, hSosup, sup_comm]
    exact hSR'
  have hXSo : So ⊓ X = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxSo, hxX⟩
    obtain ⟨r, hr, l, hl, rfl⟩ := AddSubgroup.mem_sup.1 hxX
    have hr0 : r ∈ S ⊓ ⨆ k, R k := by
      refine AddSubgroup.mem_inf.2 ⟨?_, hr⟩
      have : r = (r + l) - l := by abel
      rw [this]
      exact sub_mem (hSoS hxSo) (hSlkS hl)
    rw [hSR, AddSubgroup.mem_bot] at hr0
    subst hr0
    rw [zero_add] at hxSo ⊢
    have : l ∈ So ⊓ Slk := ⟨hxSo, hl⟩
    rwa [hSoSlk] at this
  have hno : ∀ Y ≤ So, IsSimpleInv ρ Y →
      Linked ρ (chainRep Fs ι) (chainN Fs ι) (chainP Fs ι) Y ⊥ → Y = ⊥ := by
    intro Y hYSo hYs hYl
    have hYlk : Y ≤ Slk := le_iSup (fun Y : 𝒯 => (Y : AddSubgroup Hs.B))
      ⟨Y, hYSo.trans hSoS, hYs, hYl⟩
    exact le_bot_iff.1 (hSoSlk ▸ le_inf hYSo hYlk)
  obtain ⟨π, hπSo, hπX, -⟩ := exists_proj hW hXSo
  obtain ⟨hπmem, hπeq⟩ := proj_props hXinv hSoinv hXSo' hπSo hπX
  have hG : ∀ {M : AddSubgroup Hs.B}, IsInv ρ M → ∀ m ∈ M, π m ∈ M := fun hM =>
    goursat hW hXinv hSoinv hXSo' hgood hSoss hno hπSo hπX hM
  obtain ⟨P', hP'inv, hPP', hP'N, hxP', hmono⟩ := exists_monolithic ρ hP hPN hxP
  by_cases hxS : π x ∈ P'
  · -- the `X`-part `x' = x - π x`
    set x' := x - π x with hx'
    have hx'X : x' ∈ X := (hπmem x).2
    have hx'N : x' ∈ N := sub_mem hxN (hG hN x hxN)
    have hx'P : x' ∉ P' := fun h => hxP' (by
      have : x = x' + π x := by rw [hx']; abel
      rw [this]
      exact add_mem h hxS)
    have hPXinv : IsInv ρ (P' ⊓ X) := P6bOddImg.isInv_inf ρ hP'inv hXinv
    have hmonoX : ∀ Y : AddSubgroup Hs.B, IsInv ρ Y → P' ⊓ X ≤ Y → Y ≤ N ⊓ X → Y ≠ P' ⊓ X →
        x' ∈ Y := by
      intro Y hY hPY hYN hne
      have hYP' : Y ⊔ P' ≠ P' := fun h => hne (le_antisymm
        (le_inf (le_sup_left.trans h.le) (hYN.trans inf_le_right)) hPY)
      obtain ⟨a, ha, b, hb, hab⟩ := AddSubgroup.mem_sup.1 (hmono (Y ⊔ P')
        (P6bOddImg.isInv_sup ρ hY hP'inv) le_sup_right (sup_le (hYN.trans inf_le_left) hP'N) hYP')
      have hπa : π a = 0 := hπX a (hYN ha).2
      have hbX : b - π b ∈ P' ⊓ X :=
        AddSubgroup.mem_inf.2 ⟨sub_mem hb (hG hP'inv b hb), (hπmem b).2⟩
      have : x' = a + (b - π b) := by rw [hx', ← hab, map_add, hπa]; abel
      rw [this]
      exact add_mem ha (hPY hbX)
    obtain ⟨U₀, ⟨hU₀inv, hPU₀, hU₀N, hx'U₀⟩, hU₀min⟩ := Set.Finite.exists_minimal
      (s := {Y : AddSubgroup Hs.B | IsInv ρ Y ∧ P' ⊓ X ≤ Y ∧ Y ≤ N ⊓ X ∧ x' ∈ Y})
      (Set.toFinite _) ⟨N ⊓ X, P6bOddImg.isInv_inf ρ hN hXinv, inf_le_inf_right _ hP'N, le_rfl,
        hx'N, hx'X⟩
    obtain ⟨W₁, W₂, hW₁inv, hW₂inv, hPW₂, hW₂₁, hW₁U, hnW, e, f, hfN, hfP, hfP', hfeq⟩ :=
      hgood U₀ (P' ⊓ X) hU₀inv hPXinv hPU₀ (hU₀N.trans inf_le_right)
        (fun h => hx'P (h hx'U₀).1)
    have hW₂eq : W₂ = P' ⊓ X := by
      by_contra hne
      have hx'W₂ := hmonoX W₂ hW₂inv hPW₂ ((hW₂₁.trans hW₁U).trans hU₀N) hne
      have := hU₀min ⟨hW₂inv, hPW₂, (hW₂₁.trans hW₁U).trans hU₀N, hx'W₂⟩
        (hW₂₁.trans hW₁U)
      exact hnW (hW₁U.trans this)
    subst hW₂eq
    have hx'W₁ : x' ∈ W₁ := hmonoX W₁ hW₁inv (hPW₂.trans hW₂₁) (hW₁U.trans hU₀N)
      fun h => hnW (h ▸ hPW₂)
    -- injectivity extends `f` from `W₁` to `X`
    have hinjE := isAInjective_chain Fs ι hp hF hι hdivι (fun j => hf (ι j)) (fun j => hc (ι j))
      (fun j => hs (ι j) (hdivι j)) e
    obtain ⟨f', hf'N, hf'eq, hf'ext⟩ := hinjE X (subRep ρ hXinv) (subRep_rel hXinv hrel)
      (W₁.comap X.subtype) (fun g u hu => hW₁inv g _ hu) (f.comp X.subtype)
      (fun u hu => hfN _ hu) (fun g u hu => hfeq g _ hu)
    let πX : Hs.B →+ X := (AddMonoidHom.id Hs.B - π).codRestrict X fun b => (hπmem b).2
    have hπX' : ∀ b, (πX b : Hs.B) = b - π b := fun _ => rfl
    have hπXeq : ∀ g b, πX (ρ g b) = subRep ρ hXinv g (πX b) := fun g b => by
      apply Subtype.ext
      rw [hπX', subRep_apply, hπX', map_sub, hπeq]
    refine Or.inr ⟨e, f'.comp πX, fun y => hf'N _, fun y hy => ?_, fun g y _ => ?_, fun hx => ?_⟩
    · have hyX : y - π y ∈ P' ⊓ X :=
        AddSubgroup.mem_inf.2 ⟨sub_mem (hPP' hy) (hG hP'inv y (hPP' hy)), (hπmem y).2⟩
      have h1 := hf'ext (πX y) (hPW₂.trans hW₂₁ hyX)
      have h2 := hfP' _ hyX
      change f' (πX y) ∈ chainP Fs ι e
      have : f' (πX y) = (f' (πX y) - f (πX y : Hs.B)) + f (y - π y) := by
        rw [hπX']; abel
      rw [this]
      exact add_mem h1 h2
    · have h := hf'eq g (πX y)
      rw [← hπXeq] at h
      show f' (πX (ρ g y)) - chainRep Fs ι g (f' (πX y)) ∈ chainP Fs ι e
      exact h
    · change f' (πX x) ∈ chainP Fs ι e at hx
      have h1 := hf'ext (πX x) hx'W₁
      have : f x' ∈ chainP Fs ι e := by
        have e1 : f x' = f' (πX x) - (f' (πX x) - f (πX x : Hs.B)) := by rw [hπX']; abel
        rw [e1]
        exact sub_mem hx h1
      exact hx'P (hfP x' hx'W₁ this).1
  · -- the semisimple part: project onto a complement of `P' ∩ S_o` in `S_o`
    have hPSinv : IsInv ρ (P' ⊓ So) := P6bOddImg.isInv_inf ρ hP'inv hSoinv
    obtain ⟨Y, hYinv, hYSo, hYP, hYsup⟩ := hSoss (P' ⊓ So) inf_le_right hPSinv
    obtain ⟨q, hqY, hqP, -⟩ := exists_proj hW hYP
    have hdec : ∀ b, ∃ y ∈ Y, ∃ s ∈ P' ⊓ So, π b = y + s := fun b => by
      have : π b ∈ Y ⊔ (P' ⊓ So) := by rw [hYsup]; exact (hπmem b).1
      obtain ⟨y, hy, s, hs, h⟩ := AddSubgroup.mem_sup.1 this
      exact ⟨y, hy, s, hs, h.symm⟩
    have hqπ : ∀ b, ∀ y ∈ Y, ∀ s ∈ P' ⊓ So, π b = y + s → q (π b) = y := fun b y hy s hs h => by
      rw [h, map_add, hqY y hy, hqP s hs, add_zero]
    refine Or.inl ⟨q.comp π, fun y hy => ?_, fun g y _ => ?_, fun hx => ?_⟩
    · have hπy : π y ∈ P' ⊓ So := ⟨hG hP'inv y (hPP' hy), (hπmem y).1⟩
      change q (π y) = 0
      exact hqP _ hπy
    · obtain ⟨a, ha, s, hs, h⟩ := hdec y
      change q (π (ρ g y)) = ρ g (q (π y))
      rw [hqπ y a ha s hs h, hπeq, h, map_add, map_add, hqY _ (hYinv g a ha),
        hqP _ (hPSinv g s hs), add_zero]
    · obtain ⟨a, ha, s, hs, h⟩ := hdec x
      change q (π x) = 0 at hx
      rw [hqπ x a ha s hs h] at hx
      subst hx
      rw [zero_add] at h
      exact hxS (h ▸ hs.1)
/-- **Detection by the universal model** (`family:matrix-enveloping-algebras-injective-quotients`, used at `family:representation-reduction`): for odd `p`
and a stable family, every vector `x ∈ N \ P` of a subquotient of a `HomSum` is detected by an
equivariant map into `B` itself or into one of the chain injectives of the factors with `p ∣ n_i`
(`UnivDetect`). The cited inputs of `family:odd-image` enter as in `family_chain_injectives`. -/
theorem univ_detect (hp : p ≠ 2) (hF : ClProd.Stable Fs) (Hs : HomSum Fs)
    (N P : AddSubgroup Hs.B) (hPN : P ≤ N) (hN : IsInv Hs.rep N) (hP : IsInv Hs.rep P)
    (x : Hs.B) (hxN : x ∈ N) (hxP : x ∉ P) : UnivDetect Hs N P x := by
  have hf : ∀ i, OddFactorFacts p (Fs i).form := fun i =>
    oddFactorFacts hp (Fs i).form (hF i).1 (hF i).2
  have hodd := family_odd_image hp Fs hF
  have hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n) := fun i => (hodd.1 i).1
  have hsame : ∀ i, SameFactorDecomp Fs i := fun i => (hodd.1 i).2
  have hs : ∀ i, p ∣ (Fs i).n → SingleChainAlgebra (Fs i).form := fun i hdiv =>
    odd_image_singleChain hp (Fs i) (hF i).1 (hF i).2 (hf i) hdiv (hc i)
  obtain ⟨κ, _, R, ix, f, S, hR, hdiv, hinj, himg, heq, hS, hss, hSR, hSR'⟩ :=
    homSum_decomp Hs hp hF hsame
  exact univ_of_decomp hp hF hf hc hs Hs R ix f hR hdiv hinj himg heq S hS hss hSR hSR' N P hPN
    hN hP x hxN hxP

end GroupIso.Classical.W4OddR
