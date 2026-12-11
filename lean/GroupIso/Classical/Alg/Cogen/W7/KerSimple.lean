import GroupIso.Classical.Alg.ReprRed
import GroupIso.Deg2.W4Bridge.NatIrredRoot
import GroupIso.Classical.OddWhole.ExtBase

/-!
# The kernel presentation: the kernel types are simple

"The ambient degree-one module is semisimple, so `ker π` is a direct sum of the same simple
types. [...] Simplicity makes each new image disjoint from that sum" (`family:representation-reduction`): the
trivial line, the natural modules `V_i = F_p^{d_i}` and their duals are simple `F_p[D]`-modules
(`kerType_simple`). For the natural module this is `W4Bridge.natural_addIrred` (a classical group
in the stable range acts irreducibly on its natural module viewed over `F_p`), transported along
the identification `ψ_i` of a classical witness; for the dual, `W4Bridge.dual_addIrred` (the
annihilator under the trace pairing, here over `F_p` itself). Not a numbered environment; all
proved.
-/

namespace GroupIso.W7Cogen

open GroupIso.Classical Matrix

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- The trivial line `F_p` is simple. -/
theorem fin_one_simple {p : ℕ} [Fact p.Prime] (W : AddSubgroup (Fin 1 → ZMod p)) :
    W = ⊥ ∨ W = ⊤ := by
  rcases AddSubgroup.bot_or_exists_ne_zero W with h | ⟨w, hw, hw0⟩
  · exact Or.inl h
  · right
    have hw0' : w 0 ≠ 0 := by
      intro h0
      apply hw0
      funext i
      rw [Fin.fin_one_eq_zero i, h0]
      rfl
    rw [eq_top_iff]
    intro v _
    have : v = ((v 0 * (w 0)⁻¹).val) • (w : Fin 1 → ZMod p) := by
      funext i
      rw [Fin.fin_one_eq_zero i, Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc,
        inv_mul_cancel₀ hw0', mul_one]
    rw [this]
    exact AddSubgroup.nsmul_mem _ hw _

/-- **The natural module of a factor is simple over `F_p`.** -/
theorem nat_simple (hI : I.Valid) {i : ℕ} (hi : i < I.t) (W : AddSubgroup (Fin (I.d i) → ZMod I.p))
    (hW : ∀ g : I.grp, ∀ w ∈ W, ((I.natGL i g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  obtain ⟨Fs, Φ, hst, -, -, ψ, hψ⟩ := hI.classical
  set i' : Fin I.t := ⟨i, hi⟩
  have hnat : ∀ g : I.grp, I.natGL i g = (g : I.Amb) i' := by
    intro g
    simp only [ReprRedInst.natGL, hi, dite_true]
    rfl
  let W' : AddSubgroup (Fin (Fs i').n → (Fs i').K) := W.comap (ψ i').toAddMonoidHom
  have hW' : ∀ h ∈ (Fs i').form.derived, ∀ v ∈ W', (h : Matrix _ _ (Fs i').K) *ᵥ v ∈ W' := by
    intro h hh v hv
    classical
    let x : ClProd Fs := Pi.mulSingle i' ⟨h, hh⟩
    have hx : ClProd.nat Fs i' x = h := by
      simp [x, ClProd.nat]
    have := hψ x i' v
    rw [hx] at this
    show ψ i' ((h : Matrix _ _ (Fs i').K) *ᵥ v) ∈ W
    rw [← this]
    have h2 := hW (Φ x) _ hv
    rw [hnat] at h2
    exact h2
  rcases GroupIso.W4Bridge.natural_addIrred
      (P6Ext.isClassical_of_clForm _ (hst i').1 (hst i').2) W' hW' with h | h
  · left
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨v, rfl⟩ := (ψ i').surjective w
    have : v ∈ W' := hw
    rw [h, AddSubgroup.mem_bot] at this
    rw [this, map_zero]
    exact AddSubgroup.zero_mem _
  · right
    rw [eq_top_iff]
    intro w _
    obtain ⟨v, rfl⟩ := (ψ i').surjective w
    have : v ∈ W' := by rw [h]; trivial
    exact this

/-- **The dual of the natural module of a factor is simple over `F_p`.** -/
theorem dual_simple (hI : I.Valid) {i : ℕ} (hi : i < I.t) (W : AddSubgroup (Fin (I.d i) → ZMod I.p))
    (hW : ∀ g : I.grp, ∀ w ∈ W,
      ((dualHomR (I.d i) (I.natGL i g) : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  refine GroupIso.W4Bridge.dual_addIrred (T := (I.natGL i).range) (fun W' hW' => ?_) W ?_
  · exact nat_simple I hI hi W' fun g w hw => hW' _ ⟨g, rfl⟩ w hw
  · rintro _ ⟨g, rfl⟩ w hw
    have := hW g w hw
    simpa [GroupIso.Deg2.R2bIndex.natRep_apply, dualHomR] using this

/-- **The kernel types are simple** (`family:representation-reduction`): every additive subgroup of `U_τ`
invariant under `D` is `0` or `U_τ`, for the trivial line and the natural and dual modules of the
factors. -/
theorem kerType_simple (hI : I.Valid) (τ : Option (ℕ × Bool)) (hτ : ∀ u, τ = some u → u.1 < I.t)
    (W : AddSubgroup (Fin (I.udim τ) → ZMod I.p))
    (hW : ∀ g : I.grp, ∀ w ∈ W,
      ((I.kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ w ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  rcases τ with _ | ⟨i, _ | _⟩
  · exact fin_one_simple W
  · exact nat_simple I hI (hτ _ rfl) W fun g w hw => by
      simpa [ReprRedInst.kerTypeRep] using hW g w hw
  · exact dual_simple I hI (hτ _ rfl) W fun g w hw => by
      simpa [ReprRedInst.kerTypeRep] using hW g w hw

end GroupIso.W7Cogen
