import GroupIso.Classical.W4OddR.Emb.ChainGood

/-!
# Embedding subquotients of a decomposed `HomSum` in target models

The core of `chain_injectives_embedding` (`family:chain-injectives`, `family:matrix-enveloping-algebras-injective-quotients`),
namespace `GroupIso.Classical.W4OddR`: `embeds_of_decomp`. Suppose the ambient module `B` of a
`HomSum` is `S ⊕ ⊕_k R_k` with `S` semisimple and each `R_k` equivariantly isomorphic to the matrix
module `M_{i_k}` of a factor with `p ∣ n_{i_k}` (`family:odd-image`: the only nonsemisimple
components are the `M_i`). Then every subquotient `N/P` of `B` embeds in an odd-characteristic
target model. Following `family:chain-injectives`:

* the targets are the chain injectives `M_j/K_j I` and `(⊕_j M_j)/P_*` of the factors with
  `p ∣ n_j` (`chainN`, `chainP`), injective over the enveloping algebra (`isAInjective_chain`);
* `S_lk`, the sum of the simple submodules of `S` that embed in a target, has a complement `S_o`
  in `S`; `X = ⊕_k R_k + S_lk` is good (`good_chain`, `good_of_simple`, `good_sup`) and satisfies
  the relations of the algebra (`relOn_chain`, `relOn_linked`), and every invariant subgroup is
  the sum of its parts in `X` and in `S_o` (`goursat`);
* for `x ∈ N \ P`, choose `P' ≥ P` maximal avoiding `x` (`exists_monolithic`). If the `S_o`-part
  of `x` is outside `P'`, project onto a complement of `P' ∩ S_o` in `S_o`, a submodule of `B`
  (the semisimple factors embed in their original tensor summands, `family:chain-injectives`).
  Otherwise the `X`-part `x'` of `x` lies in a simple subquotient `U₀/(P' ∩ X)` of `X`, which
  embeds in a chain injective; injectivity extends the embedding to `X` (`family:chain-injectives`);
* `embeds_of_local` assembles the maps for all `x` into one target model (`family:chain-injectives`).

Wave F1: the local step is `localEmbB_of_decomp`, which also bounds the size of each local target
(`LocalEmbB`, `card_natHomSum_le`); `F1ClMod.embeds_of_odd_image_dim` uses it for the auxiliary
dimension of `family:chain-injectives`.

All proved, from the cited facts passed as hypotheses.
-/

namespace GroupIso.Classical.W4OddR

open Matrix

variable {p t : ℕ} [Fact p.Prime] {Fs : Fin t → ClFactor p}

theorem homSum_p (Hs : HomSum Fs) (x : Hs.B) : p • x = 0 := by
  funext j
  ext a b
  simp

instance homSum_finite (Hs : HomSum Fs) : Finite Hs.B :=
  inferInstanceAs (Finite (∀ j, Fin (Hs.a j) → Fin (Hs.b j) → Hs.L j))

/-- Invariant subgroups of a semisimple subgroup are semisimple. -/
theorem ss_of_le {D W : Type*} [Group D] [AddCommGroup W] {ρ : Representation ℤ D W}
    {S T : AddSubgroup W} (hS : IsSemisimpleAdd ρ S) (hTS : T ≤ S) (hT : IsInv ρ T) :
    IsSemisimpleAdd ρ T := by
  intro X hXT hX
  obtain ⟨Y, hY, -, hYX, hYsup⟩ := hS X (hXT.trans hTS) hX
  refine ⟨Y ⊓ T, P6bOddImg.isInv_inf ρ hY hT, inf_le_right, ?_,
    le_antisymm (sup_le inf_le_right hXT) fun x hx => ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨⟨hxY, -⟩, hxX⟩
    have : x ∈ Y ⊓ X := ⟨hxY, hxX⟩
    rwa [hYX] at this
  · obtain ⟨y, hy, x', hx', rfl⟩ := AddSubgroup.mem_sup.1 (hYsup ▸ hTS hx : x ∈ Y ⊔ X)
    refine AddSubgroup.add_mem_sup (AddSubgroup.mem_inf.2 ⟨hy, ?_⟩) hx'
    have : y = (y + x') - x' := by abel
    rw [this]
    exact sub_mem hx (hXT hx')

/-- `good_chain` for a factor index given up to equality. -/
theorem good_chain' {t' : ℕ} {ι : Fin t' → Fin t} {W : Type*} [AddCommGroup W] [Finite W]
    {ρ : Representation ℤ (ClProd Fs) W} (hp : p ≠ 2) (hF : ClProd.Stable Fs)
    (hW : ∀ x : W, p • x = 0) {i : Fin t} (j : Fin t') (hj : ι j = i)
    (hs : SingleChainAlgebra (Fs i).form) {R : AddSubgroup W} (hR : IsInv ρ R)
    (f : W →+ Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)
    (hinj : ∀ x ∈ R, f x = 0 → x = 0) (himg : R.map f = adjM (Fs i).form)
    (heq : ∀ g, ∀ x ∈ R, f (ρ g x) = conjRep (Fs i).form (g i) (f x)) :
    Good ρ (chainRep Fs ι) (chainN Fs ι) (chainP Fs ι) R := by
  subst hj
  exact good_chain hp hF hW j hs hR f hinj himg heq

omit [Fact p.Prime] in
/-- `relOn_chain` for a factor index given up to equality. -/
theorem relOn_chain' {t' : ℕ} {ι : Fin t' → Fin t} {W : Type*} [AddCommGroup W]
    {ρ : Representation ℤ (ClProd Fs) W} {i : Fin t} (j : Fin t') (hj : ι j = i)
    {R : AddSubgroup W} (hR : IsInv ρ R) (f : W →+ Matrix (Fin (Fs i).n) (Fin (Fs i).n) (Fs i).K)
    (hinj : ∀ x ∈ R, f x = 0 → x = 0)
    (heq : ∀ g, ∀ x ∈ R, f (ρ g x) = conjRep (Fs i).form (g i) (f x)) :
    RelOn ρ (chainRep Fs ι) R := by
  subst hj
  exact relOn_chain j hR f hinj heq

/-- `LocalEmb` with a bound `c` on the size of the target model (wave F1, for the auxiliary
dimension of `family:chain-injectives`). -/
def LocalEmbB (Hs : HomSum Fs) (N P : AddSubgroup Hs.B) (x : Hs.B) (c : ℕ) : Prop :=
  ∃ (Mo : OddTargetModel Fs) (f : Hs.B →+ Mo.B), (∀ y ∈ P, f y ∈ Mo.C) ∧
    (∀ g, ∀ y ∈ N, f (Hs.rep g y) - Mo.rep g (f y) ∈ Mo.C) ∧ f x ∉ Mo.C ∧ Nat.card Mo.B ≤ c

theorem LocalEmbB.toLocalEmb {Hs : HomSum Fs} {N P : AddSubgroup Hs.B} {x : Hs.B} {c : ℕ}
    (h : LocalEmbB Hs N P x c) : LocalEmb Hs N P x :=
  let ⟨Mo, f, h1, h2, h3, _⟩ := h
  ⟨Mo, f, h1, h2, h3⟩

/-- `|⊕_j Mat(n_{ι j}, K_{ι j})| ≤ |⊕_i Mat(n_i, K_i)|` for an injective `ι` (wave F1). -/
theorem card_natHomSum_le {t' : ℕ} (ι : Fin t' → Fin t) (hι : Function.Injective ι) :
    Nat.card (natHomSum Fs ι).B ≤ ∏ i, Nat.card (Fs i).K ^ ((Fs i).n * (Fs i).n) := by
  classical
  have hB : Nat.card (natHomSum Fs ι).B =
      ∏ j, Nat.card (Fs (ι j)).K ^ ((Fs (ι j)).n * (Fs (ι j)).n) := by
    change Nat.card (∀ j : Fin t', Fin (Fs (ι j)).n → Fin (Fs (ι j)).n → (Fs (ι j)).K) = _
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul, mul_comm]
  rw [hB, ← Finset.prod_image (f := fun i => Nat.card (Fs i).K ^ ((Fs i).n * (Fs i).n))
    (fun a _ b _ h => hι h)]
  exact Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _)
    (fun i _ _ => Nat.one_le_pow _ _ Nat.card_pos)

/-- **Bounded local embeddings of a decomposed `HomSum`** (`family:chain-injectives`; wave F1): the
local maps of the proof of `embeds_of_decomp` go into a chain model `⊕_j Hom(V_j, V_j)` modulo a
fixed scalar subspace, or into `B` itself, so the target of each has at most
`|B| · |⊕_i Mat(n_i, K_i)|` elements. -/
theorem localEmbB_of_decomp (hp : p ≠ 2) (hF : ClProd.Stable Fs)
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
    (N P : AddSubgroup Hs.B) (hPN : P ≤ N) (hN : IsInv Hs.rep N) (hP : IsInv Hs.rep P) :
    ∀ x ∈ N, x ∉ P → LocalEmbB Hs N P x
      (Nat.card Hs.B * ∏ i, Nat.card (Fs i).K ^ ((Fs i).n * (Fs i).n)) := by
  classical
  -- the factors with `p ∣ n_i`
  set I : Finset (Fin t) := Finset.univ.filter fun i => p ∣ (Fs i).n with hIdef
  set ι : Fin I.card → Fin t := fun j => I.orderEmbOfFin rfl j with hιdef
  have hι : Function.Injective ι := fun a b h => (I.orderEmbOfFin rfl).injective h
  have hdivι : ∀ j, p ∣ (Fs (ι j)).n := fun j =>
    (Finset.mem_filter.1 (I.orderEmbOfFin_mem rfl j)).2
  have hI : ∀ i, p ∣ (Fs i).n → ∃ j, ι j = i := fun i hi => by
    have : i ∈ Set.range (I.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
    exact this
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
  intro x hxN hxP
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
    refine ⟨chainModel Fs ι e, f'.comp πX, fun y hy => ?_, fun g y _ => ?_, fun hx => ?_,
      (card_natHomSum_le ι hι).trans (Nat.le_mul_of_pos_left _ Nat.card_pos)⟩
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
    refine ⟨⟨Hs, ⊥, bot_le⟩, q.comp π, fun y hy => ?_, fun g y _ => ?_, fun hx => ?_,
      Nat.le_mul_of_pos_right _ (Finset.prod_pos fun i _ => pow_pos Nat.card_pos _)⟩
    · obtain ⟨a, ha, s, hs, h⟩ := hdec y
      have hπy : π y ∈ P' ⊓ So := ⟨hG hP'inv y (hPP' hy), (hπmem y).1⟩
      change q (π y) ∈ (⊥ : AddSubgroup Hs.B)
      rw [hqP _ hπy]
      exact zero_mem _
    · obtain ⟨a, ha, s, hs, h⟩ := hdec y
      change q (π (ρ g y)) - ρ g (q (π y)) ∈ (⊥ : AddSubgroup Hs.B)
      rw [hqπ y a ha s hs h, hπeq, h, map_add, map_add, hqY _ (hYinv g a ha),
        hqP _ (hPSinv g s hs), add_zero, sub_self]
      exact zero_mem _
    · obtain ⟨a, ha, s, hs, h⟩ := hdec x
      change q (π x) ∈ (⊥ : AddSubgroup Hs.B) at hx
      rw [hqπ x a ha s hs h, AddSubgroup.mem_bot] at hx
      subst hx
      rw [zero_add] at h
      exact hxS (h ▸ hs.1)

/-- **Subquotients of a decomposed `HomSum` embed in target models** (`family:chain-injectives`):
`embeds_of_local` applied to the local maps of `localEmbB_of_decomp`. -/
theorem embeds_of_decomp (hp : p ≠ 2) (hF : ClProd.Stable Fs)
    (hf : ∀ i, OddFactorFacts p (Fs i).form) (hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n))
    (hs : ∀ i, p ∣ (Fs i).n → SingleChainAlgebra (Fs i).form) (Hs : HomSum Fs)
    {κ : Type} [Fintype κ] (R : κ → AddSubgroup Hs.B) (ix : κ → Fin t)
    (fR : ∀ k, Hs.B →+ Matrix (Fin (Fs (ix k)).n) (Fin (Fs (ix k)).n) (Fs (ix k)).K)
    (hRinv : ∀ k, IsInv Hs.rep (R k)) (hdiv : ∀ k, p ∣ (Fs (ix k)).n)
    (hinj : ∀ k, ∀ x ∈ R k, fR k x = 0 → x = 0)
    (himg : ∀ k, (R k).map (fR k) = adjM (Fs (ix k)).form)
    (heq : ∀ k g, ∀ x ∈ R k, fR k (Hs.rep g x) = conjRep (Fs (ix k)).form (g (ix k)) (fR k x))
    (S : AddSubgroup Hs.B) (hSinv : IsInv Hs.rep S) (hSss : IsSemisimpleAdd Hs.rep S)
    (hSR : S ⊓ (⨆ k, R k) = ⊥) (hSR' : S ⊔ (⨆ k, R k) = ⊤)
    (N P : AddSubgroup Hs.B) (hPN : P ≤ N) (hN : IsInv Hs.rep N) (hP : IsInv Hs.rep P) :
    ∃ Mo : OddTargetModel Fs, EmbedsAdd Hs.rep N P Mo.rep ⊤ Mo.C :=
  embeds_of_local Hs fun x hxN hxP => (localEmbB_of_decomp hp hF hf hc hs Hs R ix fR hRinv hdiv
    hinj himg heq S hSinv hSss hSR hSR' N P hPN hN hP x hxN hxP).toLocalEmb

end GroupIso.Classical.W4OddR
