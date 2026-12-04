import GroupIso.Classical.W4OddR.Emb.HomDecomp
import GroupIso.Classical.F1ClMod.Greedy

/-!
# Polynomial auxiliary dimension in `family:chain-injectives` (wave F1, key `ClMod`)

`family:chain-injectives`: "every quotient `N/P` of invariant subspaces of the stated tensor sums of
degree 2 embeds in such a module, with polynomial auxiliary dimension." The proof of
`chain_injectives_embedding` (`W4OddR.embeds_of_local`) uses one copy of a local target model per
vector of `N \ P`. Here:

* `embeds_of_family`: maps into finitely many target models that jointly detect `N/P` give an
  embedding into their direct sum, whose ambient space has the product of their sizes;
* `embeds_of_localB`: by `F1ClMod.exists_small_detecting`, `k` local maps suffice, with
  `p^k |P| ≤ |N|`, i.e. `k ≤ dim_{F_p}(N/P)` (`family:chain-injectives`, `family:cogenerator`);
* `embeds_of_odd_image_dim`: with the local targets of `W4OddR.localEmbB_of_decomp` (a chain model
  `⊕_j Hom(V_j, V_j)` or `B` itself), the target model has at most
  `(|B| · |⊕_i Mat(n_i, K_i)|)^k` elements: its `F_p`-dimension is at most
  `dim_{F_p}(N/P) · (dim_{F_p} B + Σ_i [K_i : F_p] n_i²) ≤ dim(N/P) (dim B + d²)`.

All proved, from the cited facts passed as hypotheses.
-/

namespace GroupIso.F1ClMod

open GroupIso.Classical GroupIso.Classical.W4OddR Matrix

variable {p t : ℕ} [Fact p.Prime] {Fs : Fin t → ClFactor p}

/-- **Direct sums of finitely many target models.** Maps `f_x : B → B_x` into target models
`B_x/C_x`, sending `P` into `C_x`, equivariant on `N` modulo `C_x`, that jointly detect `N/P`
(`y ∈ N` with `f_x y ∈ C_x` for all `x` lies in `P`) give an embedding of `N/P` into the sum
`⊕_x B_x / ⊕_x C_x`, a target model with `|⊕_x B_x| = ∏_x |B_x|`. -/
theorem embeds_of_family (Hs : HomSum Fs) {N P : AddSubgroup Hs.B} {τ : Type} [Fintype τ]
    (Mo : τ → OddTargetModel Fs) (f : ∀ x, Hs.B →+ (Mo x).B)
    (hfP : ∀ x, ∀ y ∈ P, f x y ∈ (Mo x).C)
    (hfeq : ∀ x g, ∀ y ∈ N, f x (Hs.rep g y) - (Mo x).rep g (f x y) ∈ (Mo x).C)
    (hdet : ∀ y ∈ N, (∀ x, f x y ∈ (Mo x).C) → y ∈ P) :
    ∃ M : OddTargetModel Fs, EmbedsAdd Hs.rep N P M.rep ⊤ M.C ∧
      Nat.card M.B = ∏ x, Nat.card (Mo x).B := by
  classical
  let σ := Σ x : τ, Fin (Mo x).s
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  let Hs' : HomSum Fs :=
    { s := Fintype.card σ
      L := fun j => (Mo (e j).1).L (e j).2
      field := fun j => inferInstance
      fintype := fun j => inferInstance
      charP := fun j => inferInstance
      a := fun j => (Mo (e j).1).a (e j).2
      b := fun j => (Mo (e j).1).b (e j).2
      ρX := fun j => (Mo (e j).1).ρX (e j).2
      ρY := fun j => (Mo (e j).1).ρY (e j).2
      basicX := fun j => (Mo (e j).1).basicX (e j).2
      basicY := fun j => (Mo (e j).1).basicY (e j).2 }
  let Φ : (∀ x : τ, (Mo x).B) →+ Hs'.B :=
    { toFun := fun z j => z (e j).1 (e j).2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hΦinj : ∀ z, Φ z = 0 → z = 0 := by
    intro z hz
    have h0 : ∀ s : σ, z s.1 s.2 = 0 := fun s => by
      have : z (e (e.symm s)).1 (e (e.symm s)).2 = 0 := congrFun hz (e.symm s)
      rwa [show e (e.symm s) = s from e.apply_symm_apply s] at this
    funext x k
    exact h0 ⟨x, k⟩
  have hΦrep : ∀ g z, Hs'.rep g (Φ z) = Φ (fun x => (Mo x).rep g (z x)) := fun _ _ => rfl
  let C : AddSubgroup Hs'.B := (AddSubgroup.pi Set.univ fun x => (Mo x).C).map Φ
  have hC : C ≤ Hs'.sigma := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : ∀ x, z x ∈ (Mo x).toHomSum.sigma := fun x => (Mo x).C_le (hz x trivial)
    refine AddSubgroup.mem_inf.2 ⟨fun j _ => ?_, fun g => ?_⟩
    · exact (AddSubgroup.mem_inf.1 (hz' (e j).1)).1 (e j).2 trivial
    · rw [hΦrep]
      congr 1
      funext x
      exact (AddSubgroup.mem_inf.1 (hz' x)).2 g
  let F : Hs.B →+ Hs'.B := Φ.comp (AddMonoidHom.pi fun x => f x)
  have hF : ∀ y, F y = Φ (fun x => f x y) := fun _ => rfl
  have hmemC : ∀ y, (∀ x, f x y ∈ (Mo x).C) → F y ∈ C := fun y hy =>
    ⟨fun x => f x y, fun x _ => hy x, rfl⟩
  refine ⟨⟨Hs', C, hC⟩, ⟨F, fun _ _ => AddSubgroup.mem_top _, fun y hy hFy => ?_,
    fun y hy => hmemC y fun x => hfP x y hy, fun g y hy => ?_⟩, ?_⟩
  · obtain ⟨z, hz, hzF⟩ := hFy
    have hz' : z = fun x => f x y := by
      have := hΦinj (z - fun x => f x y) (by rw [map_sub, hzF, hF, sub_self])
      exact sub_eq_zero.1 this
    exact hdet y hy fun x => by
      have := hz x trivial
      rwa [hz'] at this
  · change Φ (fun x => f x (Hs.rep g y)) - Hs'.rep g (Φ fun x => f x y) ∈ C
    rw [hΦrep, ← map_sub]
    exact ⟨_, fun x _ => hfeq x g y hy, rfl⟩
  · change Nat.card (∀ j, Matrix (Fin (Hs'.a j)) (Fin (Hs'.b j)) (Hs'.L j)) = _
    rw [Nat.card_pi]
    rw [Fintype.prod_equiv e _ (fun s : σ => Nat.card (Matrix (Fin ((Mo s.1).a s.2))
      (Fin ((Mo s.1).b s.2)) ((Mo s.1).L s.2))) (fun _ => rfl)]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun x _ => ?_
    change _ = Nat.card (∀ k, Matrix (Fin ((Mo x).a k)) (Fin ((Mo x).b k)) ((Mo x).L k))
    rw [Nat.card_pi]

/-- **Few local maps suffice.** If every `x ∈ N \ P` is detected by a map into a target model
with at most `c` elements (`LocalEmbB`), then `N/P` embeds into one target model with at most
`c^k` elements, where `p^k |P| ≤ |N|` (so `k ≤ dim_{F_p}(N/P)`). -/
theorem embeds_of_localB (Hs : HomSum Fs) {N P : AddSubgroup Hs.B} (hPN : P ≤ N) (c : ℕ)
    (h : ∀ x ∈ N, x ∉ P → LocalEmbB Hs N P x c) :
    ∃ Mo : OddTargetModel Fs, EmbedsAdd Hs.rep N P Mo.rep ⊤ Mo.C ∧
      ∃ k : ℕ, p ^ k * Nat.card P ≤ Nat.card N ∧ Nat.card Mo.B ≤ c ^ k := by
  classical
  let T := {x : Hs.B // x ∈ N ∧ x ∉ P}
  choose Mo f hfP hfeq hfx hcard using fun x : T => h x.1 x.2.1 x.2.2
  let K : Hs.B → AddSubgroup Hs.B := fun y =>
    if hy : y ∈ N ∧ y ∉ P then (Mo ⟨y, hy⟩).C.comap (f ⟨y, hy⟩) else ⊤
  have hK : ∀ y ∈ N, y ∉ P → P ≤ K y ∧ y ∉ K y := by
    intro y hyN hyP
    have hy : y ∈ N ∧ y ∉ P := ⟨hyN, hyP⟩
    simp only [K, dite_eq_left hy]
    exact ⟨fun z hz => hfP _ z hz, hfx ⟨y, hy⟩⟩
  obtain ⟨S, hS, hSc, hSdet⟩ := exists_small_detecting (homSum_p Hs) N P hPN K hK
  let Mo' : S → OddTargetModel Fs := fun z => Mo ⟨z.1, hS z.1 z.2⟩
  obtain ⟨M, hM, hMc⟩ := embeds_of_family Hs Mo' (fun z => f ⟨z.1, hS z.1 z.2⟩)
    (fun z => hfP _) (fun z => hfeq _) (fun y hy hdet => hSdet y hy fun x hx => by
      have := hdet ⟨x, hx⟩
      simp only [K, dite_eq_left (hS x hx)]
      exact this)
  refine ⟨M, hM, S.card, hSc, ?_⟩
  rw [hMc]
  calc ∏ z : S, Nat.card (Mo' z).B ≤ c ^ (Finset.univ : Finset S).card :=
        Finset.prod_le_pow_card _ _ _ fun z _ => hcard _
    _ = c ^ S.card := by rw [Finset.card_univ, Fintype.card_coe]

/-- **Subquotients embed with polynomial auxiliary dimension** (`family:chain-injectives`).
Under the hypotheses of `W4OddR.embeds_of_odd_image`, every invariant subquotient `N/P` of a
`HomSum` `B` embeds equivariantly in an odd-characteristic target model `B'/C'` with
`|B'| ≤ (|B| · |⊕_i Mat(n_i, K_i)|)^k` and `p^k |P| ≤ |N|`. -/
theorem embeds_of_odd_image_dim (hp : p ≠ 2) (hF : ClProd.Stable Fs)
    (hf : ∀ i, OddFactorFacts p (Fs i).form) (hc : ∀ i, ChainProps (Fs i).form (p ∣ (Fs i).n))
    (hsame : ∀ i, SameFactorDecomp Fs i)
    (hs : ∀ i, p ∣ (Fs i).n → SingleChainAlgebra (Fs i).form) (Hs : HomSum Fs)
    (N P : AddSubgroup Hs.B) (hPN : P ≤ N) (hN : IsInv Hs.rep N) (hP : IsInv Hs.rep P) :
    ∃ Mo : OddTargetModel Fs, EmbedsAdd Hs.rep N P Mo.rep ⊤ Mo.C ∧
      ∃ k : ℕ, p ^ k * Nat.card P ≤ Nat.card N ∧
        Nat.card Mo.B ≤ (Nat.card Hs.B * ∏ i, Nat.card (Fs i).K ^ ((Fs i).n * (Fs i).n)) ^ k := by
  obtain ⟨κ, _, R, ix, fR, S, hR, hdiv, hinj, himg, heq, hS, hss, hSR, hSR'⟩ :=
    homSum_decomp Hs hp hF hsame
  exact embeds_of_localB Hs hPN _ (localEmbB_of_decomp hp hF hf hc hs Hs R ix fR hR hdiv hinj
    himg heq S hS hss hSR hSR' N P hPN hN hP)

end GroupIso.F1ClMod
