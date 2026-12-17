import GroupIso.Classical.CharTwo.BinaryImages
import GroupIso.Classical.F1ClMod.Greedy

/-!
# A size bound in `family:binary-images` (wave F1, key `ClMod`)

`family:binary-images`: "Its injective cogenerator has polynomial dimension". The Lean proof of
`family_binary_images` uses the dual `D(A)` of the joint enveloping algebra `A ≤ End_{F_2}(B)` as
cogenerator (`binary_injective_cogenerator`), realized on `m = dim_{F_2} B` copies of `B`, and one
copy of it per vector of `N \ P` (`binary_embed_of_cogenerator`). Here:

* `binary_injective_cogenerator_card`: the cogenerator has ambient space of size `|B|^m` with
  `2^m = |B|`, i.e. `F_2`-dimension `(dim B)²`;
* `binary_embed_of_cogenerator_card`: `k` copies suffice, with `2^k |P| ≤ |N|`
  (`F1ClMod.exists_small_detecting`);
* `family_binary_images_card`: every invariant subquotient `N/P` of a joint sum `B` embeds into an
  injective model of `F_2`-dimension at most `(dim B)² · dim(N/P) ≤ (dim B)³`.

This is polynomial in the input (the dimension of `B`), not in `d` alone as in the paper, whose
explicit models (Lemmas `family:gl-square`, `family:sp-square`, `family:su-square`,
`family:orthogonal-image`, `family:binary-adjoint`) have size `O(d²)` per module type and do not
depend on the multiplicities in `B`; see the docstring of `family_binary_images_card`.

All proved, without axioms beyond Lean's core (the stable range is not used).
-/

namespace GroupIso.Classical

open Matrix

/-- **The injective cogenerator in characteristic 2, with its size** (`family:binary-images`). As
`binary_injective_cogenerator`, and the ambient space of the model has `|B|^m` elements with
`2^m = |B|`: its `F_2`-dimension is `(dim_{F_2} B)²`. -/
theorem binary_injective_cogenerator_card {t : ℕ} (Fs : Fin t → ClFactor 2) (Hs : HomSum Fs) :
    ∃ X : BinaryInjModel Fs, IsAInjective Hs.rep X.ρI X.NI X.PI ∧
      (∀ N P : AddSubgroup Hs.B, P ≤ N → IsInv Hs.rep N → IsInv Hs.rep P → ∀ x ∈ N, x ∉ P →
        ∃ f : Hs.B →+ X.Mo.Amb × X.OAmb, (∀ y ∈ N, f y ∈ X.NI) ∧ (∀ y ∈ P, f y ∈ X.PI) ∧
          (∀ g, ∀ y ∈ N, f (Hs.rep g y) - X.ρI g (f y) ∈ X.PI) ∧ f x ∉ X.PI) ∧
      ∃ m : ℕ, 2 ^ m = Nat.card Hs.B ∧ Nat.card (X.Mo.Amb × X.OAmb) = Nat.card Hs.B ^ m := by
  classical
  have h2 : ∀ x : Hs.B, 2 • x = 0 := fun x => by
    funext j a b
    simp only [Pi.smul_apply, Matrix.smul_apply, Pi.zero_apply, Matrix.zero_apply, two_nsmul]
    exact CharTwo.add_self_eq_zero _
  let _inst : Module (ZMod 2) Hs.B := AddCommGroup.zmodModule h2
  obtain ⟨m, Cr, hm, hinj, hcog⟩ := P6bC2Img.exists_dualReg_model_finrank (p := 2) (ρ := Hs.rep)
  let X₀ := P6bC2Img.baseX Hs
  let T₀ : (Fin m → Hs.B) ≃+ (Fin m → X₀.Mo.Amb × X₀.OAmb) :=
    AddEquiv.piCongrRight fun _ => P6bC2Img.baseE Hs
  let R := Cr.comap T₀.symm.toAddMonoidHom
  let T := T₀.trans (P6bC2Img.powE X₀ m)
  have hR : ∀ y, (∀ i, y i ∈ P6bC2Img.baseDen X₀) → y ∈ R := by
    intro y hy
    have : y = 0 := funext fun i => P6bC2Img.eq_zero_of_mem_baseDen Hs (hy i)
    rw [this]
    exact R.zero_mem
  have hT : ∀ g y, T (P6bC2Img.piRep (Fin m) Hs.rep g y) =
      (P6bC2Img.powX X₀ m R).ρI g (T y) := by
    intro g y
    change P6bC2Img.powE X₀ m (T₀ _) = (P6bC2Img.powX X₀ m R).ρI g (P6bC2Img.powE X₀ m (T₀ y))
    rw [← P6bC2Img.powE_equivariant X₀ m R]
    congr 1
    funext i
    exact P6bC2Img.baseE_equivariant Hs g (y i)
  have hTN : ∀ y, T y ∈ (P6bC2Img.powX X₀ m R).NI := fun y =>
    (P6bC2Img.powE_mem_NI X₀ m R _).2 fun i => P6bC2Img.mem_baseX_NI Hs _
  have hTP : ∀ y, T y ∈ (P6bC2Img.powX X₀ m R).PI ↔ y ∈ Cr := by
    intro y
    rw [show T y = P6bC2Img.powE X₀ m (T₀ y) from rfl, P6bC2Img.powE_mem_PI X₀ m R hR]
    change T₀.symm (T₀ y) ∈ Cr ↔ _
    rw [AddEquiv.symm_apply_apply]
  refine ⟨P6bC2Img.powX X₀ m R, P6bC2Img.isAInjective_of_equiv Hs.rep _ _ ⊤ Cr _ _ T hT
    (fun y => ⟨fun _ => AddSubgroup.mem_top _, fun _ => hTN y⟩) hTP hinj, ?_, m, ?_, ?_⟩
  · intro N P _ _ hP x _ hxP
    obtain ⟨f, hfP, hfeq, hfx⟩ := hcog P hP x hxP
    refine ⟨T.toAddMonoidHom.comp f, fun y _ => hTN _, fun y hy => (hTP _).2 (hfP y hy),
      fun g y _ => ?_, fun h => hfx ((hTP _).1 h)⟩
    have := (hTP _).2 (hfeq g y)
    rwa [map_sub, hT] at this
  · rw [hm, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := Hs.B), Nat.card_zmod]
  · rw [← Nat.card_congr T.toEquiv, Nat.card_fun, Nat.card_fin]

/-- **Embedding into a small power of a cogenerator** (`family:binary-images`, with the count of
`family:cogenerator`). As `binary_embed_of_cogenerator`, with `k` copies of the cogenerator where
`2^k |P| ≤ |N|` (so `k ≤ dim_{F_2}(N/P)`): each new detecting map lowers the dimension of the
common kernel (`F1ClMod.exists_small_detecting`). -/
theorem binary_embed_of_cogenerator_card {t : ℕ} (Fs : Fin t → ClFactor 2) (Hs : HomSum Fs)
    (X : BinaryInjModel Fs) (hX : IsAInjective Hs.rep X.ρI X.NI X.PI)
    (hcog : ∀ N P : AddSubgroup Hs.B, P ≤ N → IsInv Hs.rep N → IsInv Hs.rep P → ∀ x ∈ N, x ∉ P →
        ∃ f : Hs.B →+ X.Mo.Amb × X.OAmb, (∀ y ∈ N, f y ∈ X.NI) ∧ (∀ y ∈ P, f y ∈ X.PI) ∧
          (∀ g, ∀ y ∈ N, f (Hs.rep g y) - X.ρI g (f y) ∈ X.PI) ∧ f x ∉ X.PI)
    (N P : AddSubgroup Hs.B) (hPN : P ≤ N) (hN : IsInv Hs.rep N) (hP : IsInv Hs.rep P) :
    ∃ Y : BinaryInjModel Fs, IsAInjective Hs.rep Y.ρI Y.NI Y.PI ∧
      EmbedsAdd Hs.rep N P Y.ρI Y.NI Y.PI ∧
      ∃ k : ℕ, 2 ^ k * Nat.card P ≤ Nat.card N ∧
        Nat.card (Y.Mo.Amb × Y.OAmb) = Nat.card (X.Mo.Amb × X.OAmb) ^ k := by
  classical
  have h2 : ∀ x : Hs.B, 2 • x = 0 := fun x => by
    funext j a b
    simp only [Pi.smul_apply, Matrix.smul_apply, Pi.zero_apply, Matrix.zero_apply, two_nsmul]
    exact CharTwo.add_self_eq_zero _
  have hf : ∀ b : Hs.B, ∃ f : Hs.B →+ X.Mo.Amb × X.OAmb, (∀ y ∈ N, f y ∈ X.NI) ∧
      (∀ y ∈ P, f y ∈ X.PI) ∧ (∀ g, ∀ y ∈ N, f (Hs.rep g y) - X.ρI g (f y) ∈ X.PI) ∧
      (b ∈ N → b ∉ P → f b ∉ X.PI) := by
    intro b
    by_cases hb : b ∈ N ∧ b ∉ P
    · obtain ⟨f, h1, h2, h3, h4⟩ := hcog N P hPN hN hP b hb.1 hb.2
      exact ⟨f, h1, h2, h3, fun _ _ => h4⟩
    · exact ⟨0, fun _ _ => X.NI.zero_mem, fun _ _ => X.PI.zero_mem,
        fun g y _ => by simp, fun h1 h2 => (hb ⟨h1, h2⟩).elim⟩
  choose F hF using hf
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨S, hS, hSc, hSdet⟩ := F1ClMod.exists_small_detecting (p := 2) h2 N P hPN
    (fun b => X.PI.comap (F b)) (fun b hbN hbP => ⟨fun y hy => (hF b).2.1 y hy,
      (hF b).2.2.2 hbN hbP⟩)
  let k := S.card
  let en : Fin k ≃ S := S.equivFin.symm
  let R : AddSubgroup (Fin k → X.Mo.Amb × X.OAmb) := AddSubgroup.pi Set.univ fun _ => X.PI
  have hR : ∀ y, (∀ i, y i ∈ P6bC2Img.baseDen X) → y ∈ R :=
    fun y hy i _ => P6bC2Img.baseDen_le_PI X (hy i)
  have hPI' : ∀ y, P6bC2Img.powE X k y ∈ (P6bC2Img.powX X k R).PI ↔ y ∈ R :=
    P6bC2Img.powE_mem_PI X k R hR
  have hPI : ∀ y, P6bC2Img.powE X k y ∈ (P6bC2Img.powX X k R).PI ↔ ∀ i, y i ∈ X.PI := by
    intro y
    rw [hPI']
    exact ⟨fun h i => h i trivial, fun h i _ => h i⟩
  refine ⟨P6bC2Img.powX X k R, P6bC2Img.isAInjective_of_equiv Hs.rep
    (P6bC2Img.piRep (Fin k) X.ρI) _ _ _ _ _ (P6bC2Img.powE X k)
    (fun g y => P6bC2Img.powE_equivariant X k R g y)
    (fun y => by rw [P6bC2Img.powE_mem_NI]; exact ⟨fun h i _ => h i, fun h i => h i trivial⟩)
    hPI' (P6bC2Img.isAInjective_pi Hs.rep X.ρI X.NI X.PI (Fin k) hX), ?_, k, hSc, ?_⟩
  · refine ⟨(P6bC2Img.powE X k).toAddMonoidHom.comp (AddMonoidHom.pi fun i => F (en i)),
      fun x hx => ?_, fun x hx hxP => ?_, fun x hx => ?_, fun g x hx => ?_⟩
    · exact (P6bC2Img.powE_mem_NI X k R _).2 fun i => (hF (en i)).1 x hx
    · refine hSdet x hx fun s hs => ?_
      have := (hPI _).1 hxP (en.symm ⟨s, hs⟩)
      simpa [en.apply_symm_apply] using this
    · exact (hPI _).2 fun i => (hF (en i)).2.1 x hx
    · exact (hPI (fun i => F (en i) (Hs.rep g x) - X.ρI g (F (en i) x))).2
        fun i => (hF (en i)).2.2.1 g x hx
  · rw [← Nat.card_congr (P6bC2Img.powE X k).toEquiv, Nat.card_fun, Nat.card_fin]

/-- **`family:binary-images`, with a size bound** (`family:binary-images`), `p = 2`. For a product
of classical groups in characteristic 2 and a joint sum `B` of tensor products of degree at most
two (a `HomSum`), every invariant subquotient `N/P` embeds equivariantly into an injective module
(over the joint enveloping algebra) of the `BinaryInjModel` shape of `family_binary_images`, whose
ambient space has `|B|^{m k}` elements, where `2^m = |B|` and `2^k |P| ≤ |N|`. In dimensions over
`F_2`: at most `(dim B)² · dim(N/P) ≤ (dim B)³`, polynomial in the input.

Relation to the paper. The paper's cogenerator is assembled from the explicit models of the cited
lemmas (squares, adjoints, orthogonal images), with the shared simple and scalar coordinates
identified; its dimension is polynomial in `d` and independent of the multiplicities in `B`. The
Lean cogenerator is the dual of the joint enveloping algebra (`binary_injective_cogenerator`), of
dimension `(dim B)²`; it has the same injectivity and cogeneration properties, but neither the
description of the joint enveloping algebra (clause (1) of the audit) nor the `poly(d)` bound is
formalized. For the algorithm of `family:representation-reduction` the bound in terms of `dim B`
suffices (its running time is polynomial in the input length). Implies `family_binary_images`
(the `let`-bound action and subgroups there are `BinaryInjModel.ρI`, `NI`, `PI`). Proved (wave
F1). -/
theorem family_binary_images_card {t : ℕ} (Fs : Fin t → ClFactor 2) (Hs : HomSum Fs)
    (N P : AddSubgroup Hs.B) (hPN : P ≤ N) (hN : IsInv Hs.rep N) (hP : IsInv Hs.rep P) :
    ∃ Y : BinaryInjModel Fs, IsAInjective Hs.rep Y.ρI Y.NI Y.PI ∧
      EmbedsAdd Hs.rep N P Y.ρI Y.NI Y.PI ∧
      ∃ m k : ℕ, 2 ^ m = Nat.card Hs.B ∧ 2 ^ k * Nat.card P ≤ Nat.card N ∧
        Nat.card (Y.Mo.Amb × Y.OAmb) = Nat.card Hs.B ^ (m * k) := by
  obtain ⟨X, hX, hcog, m, hm, hXc⟩ := binary_injective_cogenerator_card Fs Hs
  obtain ⟨Y, hY, hemb, k, hk, hYc⟩ := binary_embed_of_cogenerator_card Fs Hs X hX hcog N P hPN hN hP
  exact ⟨Y, hY, hemb, m, k, hm, hk, by rw [hYc, hXc, pow_mul]⟩

end GroupIso.Classical
