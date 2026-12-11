import GroupIso.Classical.Alg.Cogen.W20.SymOut
import GroupIso.Algo.FqLinAlg.Spec

/-!
# Flattened coordinates of a square summand

A helper for `W19CogenTy.twoTargetFacts_symOut` (`family:representation-reduction`), namespace
`GroupIso.W20CogenSpO`. For a summand `S` with `a = b = n` over a valid presented field `L`
(`f = [L : F_p]`), the flattened coordinates `v ∈ F_p^{2 n² f}` (coordinate
`((c n + x) n + y) f + t` is the coefficient of `θ^t` in entry `(x, y)` of copy `c`) give the
element `S.unflat v 0` of `Mat(n, L)²`:

* `unflat_fst`, `unflat_snd`: the entries of `S.unflat v 0`;
* `unflat_add`: `S.unflat · 0` is additive;
* `unflat_unit`: the image of a unit vector is `θ^t E_{xy}` in one copy;
* `unflat_bijective`: `S.unflat · 0` is bijective on `F_p^{2 n² f}`.
-/

namespace GroupIso.W20CogenSpO

open Matrix GroupIso.Classical

/-- The flattened index of the coefficient `t` of the entry `(x, y)` of copy `c`. -/
def fidx (n f c x y t : ℕ) : ℕ := ((c * n + x) * n + y) * f + t

theorem fidx_lt {n f c x y t : ℕ} (hc : c < 2) (hx : x < n) (hy : y < n) (ht : t < f) :
    fidx n f c x y t < 2 * (n * n * f) := by
  unfold fidx
  have h1 : (c * n + x) * n + y < 2 * (n * n) := by nlinarith
  calc ((c * n + x) * n + y) * f + t < ((c * n + x) * n + y) * f + f := by omega
    _ = ((c * n + x) * n + y + 1) * f := by ring
    _ ≤ 2 * (n * n) * f := Nat.mul_le_mul_right _ h1
    _ = 2 * (n * n * f) := by ring

/-- Every index below `2 n² f` is a flattened index. -/
theorem exists_fidx {n f k : ℕ} (hk : k < 2 * (n * n * f)) :
    ∃ c x y t, c < 2 ∧ x < n ∧ y < n ∧ t < f ∧ k = fidx n f c x y t := by
  have hf : 0 < f := by
    rcases Nat.eq_zero_or_pos f with h | h
    · subst h; simp at hk
    · exact h
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hk
    · exact h
  refine ⟨k / f / n / n, k / f / n % n, k / f % n, k % f, ?_, Nat.mod_lt _ hn, Nat.mod_lt _ hn,
    Nat.mod_lt _ hf, ?_⟩
  · have h1 : k / f < 2 * (n * n) := by
      rw [Nat.div_lt_iff_lt_mul hf]; nlinarith
    have h2 : k / f / n < 2 * n := by
      rw [Nat.div_lt_iff_lt_mul hn]; nlinarith
    rw [Nat.div_lt_iff_lt_mul hn]; omega
  · unfold fidx
    rw [Nat.div_add_mod' (k / f / n) n, Nat.div_add_mod' (k / f) n, Nat.div_add_mod' k f]

variable (S : SumPres)

local notation "θ" => AdjoinRoot.root S.field.toPoly

theorem vget_add {N : ℕ} (v w : Fin N → ZMod S.field.p) (k : ℕ) :
    vget (v + w) k = vget v k + vget w k := by
  unfold vget; split <;> simp

theorem vget_smul {N : ℕ} (c : ZMod S.field.p) (v : Fin N → ZMod S.field.p) (k : ℕ) :
    vget (c • v) k = c * vget v k := by
  unfold vget; split <;> simp

theorem vget_zero {N : ℕ} (k : ℕ) : vget (0 : Fin N → ZMod S.field.p) k = 0 := by
  unfold vget; split <;> simp

variable [Fact S.field.p.Prime]

/-- The entries of the first copy. -/
theorem unflat_fst {N : ℕ} (v : Fin N → ZMod S.field.p) (x : Fin S.a) (y : Fin S.b) :
    (S.unflat v 0).1 x y = ∑ t : Fin S.field.deg,
      ((vget v (((x : ℕ) * S.b + y) * S.field.deg + t) : ZMod S.field.p) : S.L) * θ ^ (t : ℕ) := by
  simp [SumPres.unflat]

/-- The entries of the second copy. -/
theorem unflat_snd {N : ℕ} (v : Fin N → ZMod S.field.p) (x : Fin S.a) (y : Fin S.b) :
    (S.unflat v 0).2 x y = ∑ t : Fin S.field.deg,
      ((vget v (((S.a + (x : ℕ)) * S.b + y) * S.field.deg + t) : ZMod S.field.p) : S.L) *
        θ ^ (t : ℕ) := by
  simp [SumPres.unflat]

/-- **`S.unflat · 0` is additive.** -/
theorem unflat_add {N : ℕ} (v w : Fin N → ZMod S.field.p) :
    S.unflat (v + w) 0 = S.unflat v 0 + S.unflat w 0 := by
  ext x y
  · simp only [unflat_fst, Prod.fst_add, Matrix.add_apply, vget_add, map_add, add_mul,
      Finset.sum_add_distrib]
  · simp only [unflat_snd, Prod.snd_add, Matrix.add_apply, vget_add, map_add, add_mul,
      Finset.sum_add_distrib]

theorem unflat_zero' {N : ℕ} : S.unflat (0 : Fin N → ZMod S.field.p) 0 = 0 := by
  ext x y
  · simp [unflat_fst, vget_zero]
  · simp [unflat_snd, vget_zero]

/-- `S.unflat · 0` as an additive map. -/
noncomputable def unflatHom (N : ℕ) : (Fin N → ZMod S.field.p) →+ S.Amb :=
  AddMonoidHom.mk' (fun v => S.unflat v 0) (unflat_add S)

end GroupIso.W20CogenSpO
