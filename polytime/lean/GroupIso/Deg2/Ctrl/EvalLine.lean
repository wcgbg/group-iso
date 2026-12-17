import GroupIso.Deg2.Controlled

/-!
# The image of a semilinear line

`evaluation:semilinear-line` and `transport:joint-core`, `transport:alternating-dominance-inherited-control`: the image of `H` on a
semilinear line `L = K = F_{p^e}` lies in `K^× ⋊ Gal(K/F_p)`, of order at most `e (p^e - 1)`. In a
controlled catalogue the semilinear action is given on the generators of `H`
(`evaluation:controlled-catalogue`); every element of `H` then acts by a map
`a ↦ c a^{p^j}` (`semilinear_closure`), and there are at most `p^e e` such matrices
(`card_semilinear_le`), at most `p^{2e}`.
-/

namespace GroupIso.Deg2.W4Eval

open GroupIso.Deg2

variable {p e : ℕ} {K : Type*} [CommRing K] [Module (ZMod p) K]

/-- A matrix acts on the coordinates of `K` as `a ↦ c a^{p^j}`. -/
def IsSemi (b : Module.Basis (Fin e) (ZMod p) K) (M : Matrix (Fin e) (Fin e) (ZMod p)) : Prop :=
  ∃ c : K, ∃ j : ℕ, ∀ a, M.mulVec (b.equivFun a) = b.equivFun (c * a ^ p ^ j)

theorem isSemi_one (b : Module.Basis (Fin e) (ZMod p) K) : IsSemi b 1 :=
  ⟨1, 0, fun a => by simp⟩

theorem isSemi_mul {b : Module.Basis (Fin e) (ZMod p) K} {M N : Matrix (Fin e) (Fin e) (ZMod p)}
    (hM : IsSemi b M) (hN : IsSemi b N) : IsSemi b (M * N) := by
  obtain ⟨c₁, j₁, h₁⟩ := hM
  obtain ⟨c₂, j₂, h₂⟩ := hN
  refine ⟨c₁ * c₂ ^ p ^ j₁, j₂ + j₁, fun a => ?_⟩
  rw [← Matrix.mulVec_mulVec, h₂, h₁, mul_pow, ← pow_mul, ← pow_add, mul_assoc]

theorem isSemi_pow {b : Module.Basis (Fin e) (ZMod p) K} {M : Matrix (Fin e) (Fin e) (ZMod p)}
    (hM : IsSemi b M) : ∀ k : ℕ, IsSemi b (M ^ k)
  | 0 => by rw [pow_zero]; exact isSemi_one b
  | k + 1 => by rw [pow_succ]; exact isSemi_mul (isSemi_pow hM k) hM

/-- **Every element acts semilinearly** when the generators do. -/
theorem semilinear_closure {m : ℕ} {gens : List (List ℕ)} (b : Module.Basis (Fin e) (ZMod p) K)
    (ρ : genGroup m gens →* Matrix (Fin e) (Fin e) (ZMod p))
    (hgen : ∀ (g : ℕ) (hg : g < gens.length) (π : Equiv.Perm (Fin m)) (hπ : PermRep m gens[g] π),
      IsSemi b (ρ ⟨π, mem_genGroup_of_permRep (List.getElem_mem hg) hπ⟩))
    (h : genGroup m gens) : IsSemi b (ρ h) := by
  obtain ⟨x, hx⟩ := h
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨l, hl, hπ⟩ := hx
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hl
    exact hgen g hg x hπ
  | one => rw [show (⟨1, _⟩ : genGroup m gens) = 1 from rfl, map_one]; exact isSemi_one b
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : genGroup m gens) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
    exact isSemi_mul ihx ihy
  | inv x hx ih =>
    have hpow : (⟨x, hx⟩ : genGroup m gens)⁻¹ =
        (⟨x, hx⟩ : genGroup m gens) ^ (orderOf (⟨x, hx⟩ : genGroup m gens) - 1) := by
      rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ,
        Nat.sub_add_cancel (orderOf_pos _), pow_orderOf_eq_one]
    rw [show (⟨x⁻¹, _⟩ : genGroup m gens) = (⟨x, hx⟩ : genGroup m gens)⁻¹ from rfl, hpow, map_pow]
    exact isSemi_pow ih _

theorem pow_pow_mod {K : Type*} [CommRing K] {p e : ℕ} (hfrob : ∀ a : K, a ^ p ^ e = a) (a : K)
    (k : ℕ) : a ^ p ^ k = a ^ p ^ (k % e) := by
  have hq : ∀ q : ℕ, ∀ b : K, b ^ (p ^ e) ^ q = b := by
    intro q
    induction q with
    | zero => intro b; simp
    | succ q ih => intro b; rw [pow_succ, pow_mul, ih, hfrob]
  conv_lhs => rw [← Nat.div_add_mod k e]
  rw [pow_add, pow_mul, pow_mul, hq]

/-- **There are at most `p^e e` semilinear matrices.** -/
theorem card_semilinear_le [Finite K] (hK : Nat.card K = p ^ e) (he : 0 < e)
    (hfrob : ∀ a : K, a ^ p ^ e = a) (b : Module.Basis (Fin e) (ZMod p) K)
    (S : Set (Matrix (Fin e) (Fin e) (ZMod p))) (hS : ∀ M ∈ S, IsSemi b M) :
    Nat.card S ≤ p ^ e * e := by
  classical
  choose c j hcj using fun M : S => hS M.1 M.2
  let F : S → K × Fin e := fun M => (c M, ⟨j M % e, Nat.mod_lt _ he⟩)
  have hF : Function.Injective F := by
    intro M N hMN
    simp only [F, Prod.mk.injEq, Fin.mk.injEq] at hMN
    obtain ⟨hc, hj⟩ := hMN
    refine Subtype.ext (Matrix.toLin'.injective (LinearMap.ext fun v => ?_))
    obtain ⟨a, rfl⟩ := b.equivFun.surjective v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, hcj M, hcj N, hc, pow_pow_mod hfrob a (j M),
      pow_pow_mod hfrob a (j N), hj]
  calc Nat.card S ≤ Nat.card (K × Fin e) := Nat.card_le_card_of_injective F hF
    _ = p ^ e * e := by rw [Nat.card_prod, hK, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem pow_mul_le_pow_two_mul {p e : ℕ} (hp : 2 ≤ p) : p ^ e * e ≤ p ^ (2 * e) := by
  rw [two_mul, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le

end GroupIso.Deg2.W4Eval
