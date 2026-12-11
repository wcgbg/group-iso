import GroupIso.ThreeTensor.Alg3.W14Ax.Layers
import GroupIso.ThreeTensor.Alg3.W12Ax.MSub

/-!
# Witnesses for the symplectic cube in coordinates

`witness_sp`: let a representation `ρ` of a group `G` be, in coordinates `e`, the cube
`V ⊗ V ⊗ V` of matrices `φ(g)` running over all of `Sp_{2m}(K)` (`m ≥ 4`, characteristic
`p > 3`), and let `σ` be the natural module through `φ`. Then every simple subquotient of `ρ` that
is not of degree type (`Deg`, implied by an isomorphism with a simple subquotient of `σ`) has an
actual submodule witness for the socle argument of `cubic:socle-witness`.

Proof: the four position summands (`classify_four`) each carry the data of a `Half` (`MSub.lean`:
a contraction to `V`, an injective equivariant insertion of `V`, and a simple layer
`K_X / A_X`, `Layers.lean`); a simple subquotient not of degree type is isomorphic to one of the
layers `K_X / A_X`, and `K_X` is the witness (`witness_of_half`). This is the symplectic case of
`cubic:odd-pure-powers` ("The preceding socle argument now applies to these three actual
submodules"), with the standard summand split into two copies. All proved.
-/

namespace GroupIso.W14Ax

open GroupIso.Classical GroupIso.Classical.P6bDerTr GroupIso.W12Ax Matrix

/-! ## Splitting simple subquotients along idempotents -/

section Abstract

variable {k G W V : Type*} [Field k] [Group G] [AddCommGroup W] [Module k W] [AddCommGroup V]
  [Module k V]

theorem classify_idem {ρ : Representation k G W} (E : W →ₗ[k] W)
    (hE : ∀ g x, E (ρ g x) = ρ g (E x)) (hEE : ∀ x, E (E x) = E x) {M : Submodule k W}
    (hEM : ∀ x ∈ M, E x ∈ M) {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hN : N ≤ M) :
    ∃ N' P', IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N P ρ N' P' ∧
      (N' ≤ M ⊓ LinearMap.range E ∨ N' ≤ M ⊓ LinearMap.ker E) := by
  have hF : Inv ρ (LinearMap.range E) := fun g x hx => by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨ρ g y, hE g y⟩
  rcases sq_split hs hF with ⟨hs1, hi1⟩ | ⟨hs1, hi1⟩
  · exact ⟨_, _, hs1, hi1, Or.inl (le_inf (inf_le_left.trans hN) inf_le_right)⟩
  · let f : W →ₗ[k] W := LinearMap.id - E
    have hf : ∀ g, ∀ x ∈ N ⊔ LinearMap.range E, f (ρ g x) = ρ g (f x) := fun g x _ => by
      simp [f, hE]
    have hker : ∀ x ∈ N ⊔ LinearMap.range E, f x = 0 → x ∈ P ⊔ LinearMap.range E :=
      fun x _ h0 => Submodule.mem_sup_right ⟨x, by
        have : x - E x = 0 := h0
        rw [sub_eq_zero] at this; exact this.symm⟩
    obtain ⟨hs2, hi2⟩ := sq_map f hs1 hf hker
    refine ⟨_, _, hs2, subquotIso_trans hs.invN hs1.invN hi1 hi2, Or.inr ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn, y, ⟨z, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    have e : f (n + E z) = n - E n := by simp [f, hEE]
    rw [e]
    refine ⟨M.sub_mem (hN hn) (hEM n (hN hn)), ?_⟩
    change E (n - E n) = 0
    rw [map_sub, hEE, sub_self]

/-- **The four position summands**: a simple subquotient is isomorphic to one inside the image
of one of four orthogonal equivariant idempotents with sum one. -/
theorem classify_four {ρ : Representation k G W} (Es' Ea' E1' E2' : W →ₗ[k] W)
    (hs' : ∀ g x, Es' (ρ g x) = ρ g (Es' x)) (ha' : ∀ g x, Ea' (ρ g x) = ρ g (Ea' x))
    (h1' : ∀ g x, E1' (ρ g x) = ρ g (E1' x))
    (iS : ∀ x, Es' (Es' x) = Es' x) (iA : ∀ x, Ea' (Ea' x) = Ea' x)
    (i1 : ∀ x, E1' (E1' x) = E1' x)
    (oSA : ∀ x, Es' (Ea' x) = 0) (oS1 : ∀ x, Es' (E1' x) = 0) (oA1 : ∀ x, Ea' (E1' x) = 0)
    (hsum : ∀ x, Es' x + Ea' x + E1' x + E2' x = x)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) :
    ∃ N' P', IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N P ρ N' P' ∧
      (N' ≤ LinearMap.range Es' ∨ N' ≤ LinearMap.range Ea' ∨ N' ≤ LinearMap.range E1' ∨
        N' ≤ LinearMap.range E2') := by
  obtain ⟨N₁, P₁, hs₁, hi₁, h₁⟩ := classify_idem Es' hs' iS (M := ⊤) (fun _ _ => trivial) hs le_top
  rcases h₁ with h₁ | h₁
  · exact ⟨N₁, P₁, hs₁, hi₁, Or.inl (h₁.trans inf_le_right)⟩
  have hM₁ : ∀ x ∈ ⊤ ⊓ LinearMap.ker Es', Ea' x ∈ ⊤ ⊓ LinearMap.ker Es' :=
    fun x _ => ⟨trivial, oSA x⟩
  obtain ⟨N₂, P₂, hs₂, hi₂, h₂⟩ := classify_idem Ea' ha' iA hM₁ hs₁ h₁
  have hi₁₂ := subquotIso_trans hs.invN hs₁.invN hi₁ hi₂
  rcases h₂ with h₂ | h₂
  · exact ⟨N₂, P₂, hs₂, hi₁₂, Or.inr (Or.inl (h₂.trans inf_le_right))⟩
  have hM₂ : ∀ x ∈ (⊤ ⊓ LinearMap.ker Es') ⊓ LinearMap.ker Ea',
      E1' x ∈ (⊤ ⊓ LinearMap.ker Es') ⊓ LinearMap.ker Ea' :=
    fun x _ => ⟨⟨trivial, oS1 x⟩, oA1 x⟩
  obtain ⟨N₃, P₃, hs₃, hi₃, h₃⟩ := classify_idem E1' h1' i1 hM₂ hs₂ h₂
  have hi₁₃ := subquotIso_trans hs.invN hs₂.invN hi₁₂ hi₃
  rcases h₃ with h₃ | h₃
  · exact ⟨N₃, P₃, hs₃, hi₁₃, Or.inr (Or.inr (Or.inl (h₃.trans inf_le_right)))⟩
  · refine ⟨N₃, P₃, hs₃, hi₁₃, Or.inr (Or.inr (Or.inr fun x hx => ?_))⟩
    obtain ⟨⟨⟨-, hx₁⟩, hx₂⟩, hx₃⟩ := h₃ hx
    refine ⟨x, ?_⟩
    have := hsum x
    rw [show Es' x = 0 from hx₁, show Ea' x = 0 from hx₂, show E1' x = 0 from hx₃] at this
    simpa using this

/-- **The witness from a half** (the argument of `W12Ax.witness_two`): if a simple subquotient is
isomorphic to the layer `Kx / Ax` of a half, `Kx` is an actual submodule witness. -/
theorem witness_of_half {ρ : Representation k G W} {σ : Representation k G V} {c : W →ₗ[k] V}
    {ι : V →ₗ[k] W} {T Kx Ax : Submodule k W} (H : Half ρ σ c ι T Kx Ax)
    (hc : ∀ g x, c (ρ g x) = σ g (c x)) (Deg : Submodule k W → Submodule k W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    {N P : Submodule k W} (hs : IsSimpleSubquot ρ N P) (hi : SubquotIso ρ N P ρ Kx Ax) :
    ∃ Q : Submodule k W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have hsK : IsSimpleSubquot ρ Kx Ax := isSimpleSubquot_of_iso hs H.invK H.invA H.AK hi
  have hi' := subquotIso_symm hs.invN H.invK H.invA hi
  refine ⟨Kx, H.invK, ⟨Kx, Ax, le_rfl, hsK, hi'⟩, fun N' P' hN' hs' => ?_⟩
  rcases classify_half hc H hs' (hN'.trans H.KT) with h | h
  · exact Or.inl (hDeg N' P' hs' h)
  · exact Or.inr (subquotIso_trans hs'.invN H.invK h hi')

end Abstract

/-! ## Injectivity of the insertions -/

section Inj

variable {K : Type*} [Field K] {m : ℕ}

theorem inj_of_eval {ι : (Lt m → K) →ₗ[K] (I3 (Lt m) → K)}
    (h : ∀ v : Lt m → K, ι v = 0 → ∀ a, v a = 0) : Function.Injective ι := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  funext a
  exact h v hv a

theorem inj_alt (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hm : 4 ≤ m) :
    Function.Injective (Ea ∘ₗ ins12 : (Lt m → K) →ₗ[K] (I3 (Lt m) → K)) := by
  refine inj_of_eval fun v hv a => ?_
  obtain ⟨l, hl, -, -⟩ := exists_fin_ne3 hm a.1 a.1 a.1
  set b : Lt m := (l, false)
  have hb : b.1 ≠ a.1 := hl
  have e1 : pt b ≠ pt a := by rw [Ne, pt_inj]; exact ne_of_fst_ne hb
  have e2 : a ≠ pt b := ne_pt_of_fst_ne (Ne.symm hb)
  have e3 : b ≠ pt a := ne_pt_of_fst_ne hb
  have e4 : a ≠ b := ne_of_fst_ne (Ne.symm hb)
  have := congrFun hv (b, pt b, a)
  simp only [LinearMap.comp_apply, Ea_apply, ins12_apply, Pi.zero_apply, pt_pt, sg_pt] at this
  simp [e1, e2, e3, e4] at this
  rcases this with h | h
  · exact absurd h (six_ne_zero' h2 h3)
  · have h' : ((2 : K) * sg b) * v a = 0 := by linear_combination h
    exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero h2 (sg_ne_zero b))

theorem inj_E1 (h2 : (2 : K) ≠ 0) (hm : 4 ≤ m) :
    Function.Injective (E1 ∘ₗ ins13 : (Lt m → K) →ₗ[K] (I3 (Lt m) → K)) := by
  refine inj_of_eval fun v hv a => ?_
  obtain ⟨l, hl, -, -⟩ := exists_fin_ne3 hm a.1 a.1 a.1
  set b : Lt m := (l, false)
  have hb : b.1 ≠ a.1 := hl
  have e1 : pt b ≠ pt a := by rw [Ne, pt_inj]; exact ne_of_fst_ne hb
  have := congrFun hv (b, a, pt b)
  simp only [LinearMap.comp_apply, E1_apply, Es_ins13 h2, ins13_apply, Pi.zero_apply] at this
  simp [e1] at this
  rcases this with h | h | h
  · exact absurd h h2
  · exact absurd h (sg_ne_zero b)
  · exact h

theorem inj_E2 (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hm : 4 ≤ m) :
    Function.Injective (E2 ∘ₗ ins13 : (Lt m → K) →ₗ[K] (I3 (Lt m) → K)) := by
  refine inj_of_eval fun v hv a => ?_
  obtain ⟨l, hl, -, -⟩ := exists_fin_ne3 hm a.1 a.1 a.1
  set b : Lt m := (l, false)
  have hb : b.1 ≠ a.1 := hl
  have e1 : pt b ≠ pt a := by rw [Ne, pt_inj]; exact ne_of_fst_ne hb
  have e2 : a ≠ pt b := ne_pt_of_fst_ne (Ne.symm hb)
  have e3 : b ≠ pt a := ne_pt_of_fst_ne hb
  have e4 : a ≠ b := ne_of_fst_ne (Ne.symm hb)
  have := congrFun hv (b, a, pt b)
  simp only [LinearMap.comp_apply, E2_apply, Ea_apply, ins13_apply, Pi.zero_apply, pt_pt,
    sg_pt] at this
  simp [e1, e2, e3, e4] at this
  have h6 := six_ne_zero' h2 h3
  field_simp at this
  have h' : ((2 : K) * sg b) * v a = 0 := by linear_combination this
  exact (mul_eq_zero.1 h').resolve_left (mul_ne_zero h2 (sg_ne_zero b))

end Inj

/-! ## The halves in coordinates and the witness -/

section Coords

variable {K : Type*} [Field K] {m : ℕ} {G W : Type*} [Group G] [AddCommGroup W] [Module K W]
  {p : ℕ} [Fact p.Prime] [CharP K p]

/-- **A layer gives a half** of a representation that is the symplectic cube in coordinates. -/
theorem half_of_layer {E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)}
    {c : (I3 (Lt m) → K) →ₗ[K] (Lt m → K)} {ι : (Lt m → K) →ₗ[K] (I3 (Lt m) → K)}
    (L : Layer E c ι) (hinj : Function.Injective ι) (hp5 : 5 ≤ p) (h12 : (12 : K) ≠ 0)
    (hm : 4 ≤ m) {ρ : Representation K G W} {σ : Representation K G (Lt m → K)}
    (e : W ≃ₗ[K] (I3 (Lt m) → K)) (φ : G → Matrix (Lt m) (Lt m) K)
    (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x) (hsp : ∀ g, IsSp (φ g))
    (hsurj : ∀ h, IsSp h → ∃ g, φ g = h) (hσ : ∀ g v, σ g v = φ g *ᵥ v) :
    Half ρ σ (c ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)) ((e.symm : (I3 (Lt m) → K) →ₗ[K] W) ∘ₗ ι)
      ((LinearMap.range E).comap (e : W →ₗ[K] I3 (Lt m) → K))
      ((KX E c).comap (e : W →ₗ[K] I3 (Lt m) → K))
      ((AX E c ι).comap (e : W →ₗ[K] I3 (Lt m) → K)) where
  invK := fun g x hx => by
    change e (ρ g x) ∈ KX E c
    rw [he]; exact L.KX_inv _ (hsp g) _ hx
  invA := fun g x hx => by
    change e (ρ g x) ∈ AX E c ι
    rw [he]; exact L.AX_inv _ (hsp g) _ hx
  KT := Submodule.comap_mono inf_le_left
  AK := Submodule.comap_mono inf_le_left
  hc := fun x hx h0 => ⟨hx, h0⟩
  inj := e.symm.injective.comp hinj
  equiv := fun g v => by
    apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, LinearEquiv.apply_symm_apply, hσ,
      L.ι_kr _ (hsp g)]
  Arange := fun x hx => by
    obtain ⟨v, hv⟩ := hx.2
    exact ⟨v, by simp [hv]⟩
  simple := fun X hA hK hX => by
    set Y := X.map (e : W →ₗ[K] I3 (Lt m) → K) with hY
    have hYinv : SpInv Y := by
      intro h hh y hy
      obtain ⟨x, hx, rfl⟩ := hy
      obtain ⟨g, rfl⟩ := hsurj h hh
      exact ⟨ρ g x, hX g x hx, he g x⟩
    have hAY : AX E c ι ≤ Y := fun y hy => ⟨e.symm y, hA (by simpa using hy), by simp⟩
    have hYK : Y ≤ KX E c := by
      rintro _ ⟨x, hx, rfl⟩
      exact hK hx
    have hXY : X = Y.comap (e : W →ₗ[K] I3 (Lt m) → K) :=
      (Submodule.comap_map_eq_of_injective e.injective X).symm
    rcases L.simple hp5 h12 hm hYinv hAY hYK with h | h
    · left; rw [hXY, h]
    · right; rw [hXY, h]

theorem conj_comm {ρ : Representation K G W} (e : W ≃ₗ[K] (I3 (Lt m) → K))
    (φ : G → Matrix (Lt m) (Lt m) K) (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x)
    {E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)}
    (hE : ∀ (A : Matrix (Lt m) (Lt m) K) w, E (kr A A A *ᵥ w) = kr A A A *ᵥ E w) (g : G) (x : W) :
    ((e.symm : (I3 (Lt m) → K) →ₗ[K] W) ∘ₗ E ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)) (ρ g x) =
      ρ g (((e.symm : (I3 (Lt m) → K) →ₗ[K] W) ∘ₗ E ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)) x) := by
  apply e.injective
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, he, hE]

theorem range_conj {e : W ≃ₗ[K] (I3 (Lt m) → K)} {E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)} :
    LinearMap.range ((e.symm : (I3 (Lt m) → K) →ₗ[K] W) ∘ₗ E ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)) ≤
      (LinearMap.range E).comap (e : W →ₗ[K] I3 (Lt m) → K) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨e x, by simp⟩

/-- **Witnesses for the symplectic cube in coordinates** (`cubic:socle-witness`, `cubic:odd-pure-powers`,
symplectic case, `p > 3`). -/
theorem witness_sp (hp : 3 < p) (hm : 4 ≤ m) (ρ : Representation K G W)
    (σ : Representation K G (Lt m → K)) (e : W ≃ₗ[K] (I3 (Lt m) → K))
    (φ : G → Matrix (Lt m) (Lt m) K) (he : ∀ g x, e (ρ g x) = kr (φ g) (φ g) (φ g) *ᵥ e x)
    (hsp : ∀ g, IsSp (φ g)) (hsurj : ∀ h, IsSp h → ∃ g, φ g = h) (hσ : ∀ g v, σ g v = φ g *ᵥ v)
    (Deg : Submodule K W → Submodule K W → Prop)
    (hDeg : ∀ N P, IsSimpleSubquot ρ N P →
      (∃ N' P', IsSimpleSubquot σ N' P' ∧ SubquotIso ρ N P σ N' P') → Deg N P)
    {N P : Submodule K W} (hs : IsSimpleSubquot ρ N P) (hnd : ¬Deg N P) :
    ∃ Q : Submodule K W, Inv ρ Q ∧
      (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
      ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
  have hpr := (Fact.out : p.Prime)
  have hp5 : 5 ≤ p := by
    have h4 : p ≠ 4 := fun h => by subst h; exact absurd hpr (by decide)
    omega
  have hne : ∀ k : ℕ, 0 < k → k < p → (k : K) ≠ 0 := fun k hk hkp h => by
    have := (CharP.cast_eq_zero_iff K p k).1 h
    exact absurd (Nat.le_of_dvd hk this) (not_le.2 hkp)
  have h2 : (2 : K) ≠ 0 := by exact_mod_cast hne 2 (by norm_num) (by omega)
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast hne 3 (by norm_num) hp
  have h12 : (12 : K) ≠ 0 := by
    rw [show (12 : K) = 2 * 2 * 3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  let conj : ((I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)) → (W →ₗ[K] W) := fun E =>
    (e.symm : (I3 (Lt m) → K) →ₗ[K] W) ∘ₗ E ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)
  have hconj : ∀ (E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)) x, conj E x = e.symm (E (e x)) :=
    fun _ _ => rfl
  obtain ⟨N', P', hs', hi', hX⟩ := classify_four (conj Es) (conj Ea) (conj E1) (conj E2)
    (conj_comm e φ he Es_kr) (conj_comm e φ he Ea_kr) (conj_comm e φ he E1_kr)
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, Es_idem h2 h3])
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, Ea_idem h2 h3])
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, E1_idem h2 h3])
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, Es_Ea, map_zero])
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, Es_E1 h2 h3, map_zero])
    (fun x => by simp only [hconj, LinearEquiv.apply_symm_apply, Ea_E1 h2 h3, map_zero])
    (fun x => by
      simp only [hconj, ← map_add, E_sum h2 h3, LinearEquiv.symm_apply_apply]) hs
  have hc : ∀ {c : (I3 (Lt m) → K) →ₗ[K] (Lt m → K)},
      (∀ g, IsSp g → ∀ f, c (kr g g g *ᵥ f) = g *ᵥ c f) →
      ∀ g x, (c ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)) (ρ g x) =
        σ g ((c ∘ₗ (e : W →ₗ[K] I3 (Lt m) → K)) x) := fun hc g x => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hc _ (hsp g), hσ]
  have finish : ∀ {E : (I3 (Lt m) → K) →ₗ[K] (I3 (Lt m) → K)}
      {c : (I3 (Lt m) → K) →ₗ[K] (Lt m → K)} {ι : (Lt m → K) →ₗ[K] (I3 (Lt m) → K)},
      Layer E c ι → Function.Injective ι → N' ≤ LinearMap.range (conj E) →
      ∃ Q : Submodule K W, Inv ρ Q ∧
        (∃ N' P', N' ≤ Q ∧ IsSimpleSubquot ρ N' P' ∧ SubquotIso ρ N' P' ρ N P) ∧
        ∀ N' P', N' ≤ Q → IsSimpleSubquot ρ N' P' → Deg N' P' ∨ SubquotIso ρ N' P' ρ N P := by
    intro E c ι L hinj hN'
    have H := half_of_layer L hinj hp5 h12 hm e φ he hsp hsurj hσ (ρ := ρ) (σ := σ)
    rcases classify_half (hc L.c_kr) H hs' (hN'.trans range_conj) with h | h
    · obtain ⟨N'', P'', hs'', hi''⟩ := h
      exact absurd (hDeg N P hs ⟨N'', P'', hs'', subquotIso_trans hs.invN hs'.invN hi' hi''⟩) hnd
    · exact witness_of_half H (hc L.c_kr) Deg hDeg hs (subquotIso_trans hs.invN hs'.invN hi' h)
  rcases hX with hX | hX | hX | hX
  · exact finish (layer_sym h2 h3 h12 hm) (inj_alt h2 h3 hm) hX
  · exact finish (layer_alt h2 h3) (inj_alt h2 h3 hm) hX
  · exact finish (layer_E1 h2 h3 h12 hm) (inj_E1 h2 hm) hX
  · exact finish (layer_E2 h2 h3 h12 hm) (inj_E2 h2 h3 hm) hX

end Coords

end GroupIso.W14Ax
