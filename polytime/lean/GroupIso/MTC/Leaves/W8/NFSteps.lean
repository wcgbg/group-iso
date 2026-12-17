import GroupIso.MTC.Leaves.W8.NFMath

/-!
# Normal forms of `σt`-symmetric matrices: the reduction steps

For `GroupIso.W8MTC.form_normal` (`lem:semisimple-quotient`). Each step extends the invariant
`Inv N G k` (`NFMath.lean`) past one or two more basis vectors, in characteristic two:

* `caseD_inv`: split off a basis vector of nonzero norm, normalized by a square root (`lem:semisimple-quotient`);
* `caseH_norm`: in the Hermitian case, `e_k + t e_j` has norm `t d + (t d)^σ` when `e_k` and `e_j`
  have norm zero (`lem:semisimple-quotient`);
* `pair_block`: split off a hyperbolic pair (`σ = 1`; `lem:semisimple-quotient`);
* `absorb_inv`: replace a normalized `e` and a hyperbolic pair `u, v` by the orthonormal vectors
  `e + u, e + u + v, e + v` (`lem:semisimple-quotient`).
-/

namespace GroupIso.W8MTC

open Matrix

variable {K : Type*} [Field K] {r : ℕ} {σ : K →+* K}

theorem two_mul_eq_zero (h2 : (2 : K) = 0) (a : K) : a + a = 0 := by
  rw [← two_mul, h2, zero_mul]

/-- **A basis vector of nonzero norm** (`lem:semisimple-quotient`). If `G` has the normal
rows `1` below `k` and `G_{i₀ i₀} ≠ 0` for some `i₀ ≥ k`, then moving `e_{i₀}` to position `k`,
scaling it by `s` with `s^σ s G_{i₀ i₀} = 1` and projecting the later basis vectors along it gives
the normal rows below `k + 1`. -/
theorem caseD_inv (h2 : (2 : K) = 0) (hσ : ∀ a, σ (σ a) = a)
    {G G1 G2 G3 : Matrix (Fin r) (Fin r) K} (hG : conjT σ G = G) {k : ℕ} (hk : k < r)
    (hI : Inv 1 G k) {i0 : Fin r} (hi0 : k ≤ (i0 : ℕ)) (h1 : G1 = cg σ (swM ⟨k, hk⟩ i0) G)
    {s : K} (hs : σ s * s * G i0 i0 = 1) (h2' : G2 = cg σ (dgM ⟨k, hk⟩ s) G1)
    {v : Fin r → K} (hv : ∀ j, v j = if k < (j : ℕ) then G2 ⟨k, hk⟩ j else 0)
    (h3 : G3 = cg σ (elM ⟨k, hk⟩ v) G2) : Inv 1 G3 (k + 1) := by
  set kk : Fin r := ⟨k, hk⟩
  have hI1 : Inv 1 G1 k := h1 ▸ inv_cg_swM hI (blk_one k) (le_refl k) hi0
  have hI2 : Inv 1 G2 k := h2' ▸ inv_cg_dgM hI1 (blk_one k) (le_refl k) s
  have hI3 : Inv 1 G3 k := h3 ▸ inv_cg_elM hI2 (blk_one k) (le_refl k) (fun i hi => by
    rw [hv, ite_eq_right (by omega)])
  have hG3 : conjT σ G3 = G3 := by
    rw [h3, h2', h1]
    exact cg_symm σ hσ (cg_symm σ hσ (cg_symm σ hσ hG _) _) _
  have hkk : G2 kk kk = 1 := by
    rw [h2', cg_dgM_apply, h1, cg_swM_apply]
    simp only [dgV, kk, ite_true, Equiv.swap_apply_left]
    rw [← hs]
    ring
  refine inv_succ hI3 hk (fun j => ?_) hG3 (conjT_one σ)
  have hvk : v kk = 0 := by rw [hv, ite_eq_right (lt_irrefl k)]
  rw [h3, cg_elM_apply, hvk, map_zero]
  simp only [zero_mul, add_zero]
  rw [hkk, one_mul, hv j]
  by_cases hj : k < (j : ℕ)
  · rw [ite_eq_left hj, two_mul_eq_zero h2, Matrix.one_apply_ne (fun h => by
      rw [← h] at hj; exact lt_irrefl k hj)]
  · rw [ite_eq_right hj, add_zero]
    by_cases hjk : (j : ℕ) = k
    · have : j = kk := Fin.ext hjk
      rw [this, hkk, Matrix.one_apply_eq]
    · exact hI2 kk j (Or.inr (by omega))

/-- **The norm of `e_k + t e_j`** (`lem:semisimple-quotient`): if `e_k`, `e_j` have norm zero, then
`e_k + t e_j` has norm `t d + (t d)^σ`, `d = b(e_k, e_j)`. -/
theorem caseH_norm {G : Matrix (Fin r) (Fin r) K} (hG : conjT σ G = G) {k j : Fin r}
    (hkk : G k k = 0) (hjj : G j j = 0) (t : K) :
    cg σ (elM j (Pi.single k t)) G k k = G k j * t + σ (G k j * t) := by
  have hjk : G j k = σ (G k j) := by
    have := congrFun (congrFun hG j) k
    rw [conjT_apply] at this
    exact this.symm
  rw [cg_elM_apply, Pi.single_eq_same, hkk, hjj, hjk, map_mul]
  ring

/-- **A hyperbolic pair** (`σ = 1`; `lem:semisimple-quotient`). If `G` is symmetric with the rows of
`N` below `k`, `G_{kk} = G_{jj} = 0` and `G_{kj} ≠ 0` for some `j > k`, then moving `e_j` to
position `k + 1`, scaling it so that `b(e_k, e_{k+1}) = 1`, and projecting the later basis vectors
along the pair gives a hyperbolic plane at `k, k + 1` orthogonal to the later basis vectors. -/
theorem pair_block (h2 : (2 : K) = 0) {N G G1 G2 G3 G4 : Matrix (Fin r) (Fin r) K}
    (hG : conjT (RingHom.id K) G = G) {k : ℕ} (hk : k + 1 < r) (hI : Inv N G k) (hB : Blk N k)
    {j : Fin r} (hkj : k < (j : ℕ)) (hkk : G ⟨k, by omega⟩ ⟨k, by omega⟩ = 0) (hjj : G j j = 0)
    (h1 : G1 = cg (RingHom.id K) (swM ⟨k + 1, hk⟩ j) G) {c : K}
    (hc : G1 ⟨k, by omega⟩ ⟨k + 1, hk⟩ * c = 1)
    (h2' : G2 = cg (RingHom.id K) (dgM ⟨k + 1, hk⟩ c) G1)
    {v : Fin r → K} (hv : ∀ l, v l = if k + 1 < (l : ℕ) then G2 ⟨k, by omega⟩ l else 0)
    (h3 : G3 = cg (RingHom.id K) (elM ⟨k + 1, hk⟩ v) G2)
    {w : Fin r → K} (hw : ∀ l, w l = if k + 1 < (l : ℕ) then G3 ⟨k + 1, hk⟩ l else 0)
    (h4 : G4 = cg (RingHom.id K) (elM ⟨k, by omega⟩ w) G3) :
    Inv N G4 k ∧ conjT (RingHom.id K) G4 = G4 ∧ G4 ⟨k, by omega⟩ ⟨k, by omega⟩ = 0 ∧
      G4 ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 1 ∧ G4 ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ = 0 ∧
      ∀ l : Fin r, k + 1 < (l : ℕ) → G4 ⟨k, by omega⟩ l = 0 ∧ G4 ⟨k + 1, hk⟩ l = 0 := by
  set ka : Fin r := ⟨k, by omega⟩
  set kb : Fin r := ⟨k + 1, hk⟩
  have hid : ∀ a : K, (RingHom.id K) ((RingHom.id K) a) = a := fun a => rfl
  have hab : ka ≠ kb := fun h => by have := congrArg Fin.val h; simp [ka, kb] at this
  have haj : ka ≠ j := fun h => by rw [← h] at hkj; exact lt_irrefl k hkj
  -- invariants
  have hI1 : Inv N G1 k := h1 ▸ inv_cg_swM hI hB (by simp [kb]) hkj.le
  have hI2 : Inv N G2 k := h2' ▸ inv_cg_dgM hI1 hB (by simp [kb]) c
  have hI3 : Inv N G3 k := h3 ▸ inv_cg_elM hI2 hB (by simp [kb]) (fun i hi => by
    rw [hv, ite_eq_right (by omega)])
  have hI4 : Inv N G4 k := h4 ▸ inv_cg_elM hI3 hB (le_refl k) (fun i hi => by
    rw [hw, ite_eq_right (by omega)])
  have hS3 : conjT (RingHom.id K) G3 = G3 := by
    rw [h3, h2', h1]
    exact cg_symm _ hid (cg_symm _ hid (cg_symm _ hid hG _) _) _
  have hS4 : conjT (RingHom.id K) G4 = G4 := by rw [h4]; exact cg_symm _ hid hS3 _
  -- the entries of `G1`
  have hsw_a : Equiv.swap kb j ka = ka := Equiv.swap_apply_of_ne_of_ne hab haj
  have g1aa : G1 ka ka = 0 := by rw [h1, cg_swM_apply, hsw_a]; exact hkk
  have g1bb : G1 kb kb = 0 := by rw [h1, cg_swM_apply, Equiv.swap_apply_left]; exact hjj
  -- the entries of `G2`
  have hdb : dgV kb c kb = c := by simp [dgV]
  have hda : dgV kb c ka = 1 := by simp [dgV, hab]
  have g2aa : G2 ka ka = 0 := by rw [h2', cg_dgM_apply, g1aa]; simp
  have g2bb : G2 kb kb = 0 := by rw [h2', cg_dgM_apply, g1bb]; simp
  have g2ab : G2 ka kb = 1 := by
    rw [h2', cg_dgM_apply, hda, hdb, RingHom.id_apply, one_mul, hc]
  -- the entries of `G3`
  have hva : v ka = 0 := by rw [hv, ite_eq_right (by simp [ka])]
  have hvb : v kb = 0 := by rw [hv, ite_eq_right (by simp [kb])]
  have g3 : ∀ a b, G3 a b = G2 a b + v a * G2 kb b + G2 a kb * v b + v a * G2 kb kb * v b := by
    intro a b; rw [h3, cg_elM_apply]; rfl
  have g3aa : G3 ka ka = 0 := by rw [g3, hva, g2aa]; ring
  have g3ab : G3 ka kb = 1 := by rw [g3, hva, hvb, g2ab]; ring
  have g3bb : G3 kb kb = 0 := by rw [g3, hvb, g2bb]; ring
  have g3al : ∀ l : Fin r, k + 1 < (l : ℕ) → G3 ka l = 0 := by
    intro l hl
    rw [g3, hva, g2ab, hv l, ite_eq_left hl]
    simp only [zero_mul, add_zero, one_mul]
    exact two_mul_eq_zero h2 _
  have g3ba : G3 kb ka = 1 := by rw [← hS3, conjT_apply, g3ab]; rfl
  -- the entries of `G4`
  have hwa : w ka = 0 := by rw [hw, ite_eq_right (by simp [ka])]
  have hwb : w kb = 0 := by rw [hw, ite_eq_right (by simp [kb])]
  have g4 : ∀ a b, G4 a b = G3 a b + w a * G3 ka b + G3 a ka * w b + w a * G3 ka ka * w b := by
    intro a b; rw [h4, cg_elM_apply]; rfl
  refine ⟨hI4, hS4, ?_, ?_, ?_, fun l hl => ⟨?_, ?_⟩⟩
  · rw [g4, hwa, g3aa]; ring
  · rw [g4, hwa, hwb, g3ab]; ring
  · rw [g4, hwb, g3bb]; ring
  · rw [g4, hwa, g3aa, g3al l hl]; ring
  · rw [g4, hwb, g3ba, hw l, ite_eq_left hl]
    simp only [zero_mul, add_zero, one_mul]
    exact two_mul_eq_zero h2 _

/-- Elementary congruences inside a set `S` of basis vectors keep `S` orthogonal to the others. -/
theorem cg_elM_coupling {S : Fin r → Prop} {G : Matrix (Fin r) (Fin r) K}
    (hG : ∀ x b, S x → ¬ S b → G x b = 0) {a : Fin r} (ha : S a) {v : Fin r → K}
    (hv : ∀ b, ¬ S b → v b = 0) : ∀ x b, S x → ¬ S b → cg σ (elM a v) G x b = 0 := by
  intro x b hx hb
  rw [cg_elM_apply, hG x b hx hb, hG a b ha hb, hv b hb]
  ring

/-- The orthonormal basis `e + u, e + u + v, e + v`: the Gram matrix after the three transvections
of `absorb_inv` on `S = {e, u, v}`, `b(e, e) = 1`, `u, v` a hyperbolic pair orthogonal to `e`, and
`S` orthogonal to the other basis vectors. -/
theorem absorb_rows (h2 : (2 : K) = 0) {G4 G5 G6 G7 : Matrix (Fin r) (Fin r) K} {ke ka kb : Fin r}
    (ne_ea : ke ≠ ka) (ne_eb : ke ≠ kb) (ne_ab : ka ≠ kb)
    (g4ee : G4 ke ke = 1) (g4ea : G4 ke ka = 0) (g4eb : G4 ke kb = 0) (g4ae : G4 ka ke = 0)
    (g4aa : G4 ka ka = 0) (g4ab : G4 ka kb = 1) (g4be : G4 kb ke = 0) (g4ba : G4 kb ka = 1)
    (g4bb : G4 kb kb = 0)
    (hc4 : ∀ x b, (x = ke ∨ x = ka ∨ x = kb) → ¬ (b = ke ∨ b = ka ∨ b = kb) → G4 x b = 0)
    (h5 : G5 = cg (RingHom.id K) (elM ke (Pi.single kb 1)) G4)
    (h6 : G6 = cg (RingHom.id K) (elM ka (Pi.single ke 1)) G5)
    (h7 : G7 = cg (RingHom.id K) (elM kb (Pi.single ka 1)) G6) :
    ∀ x, (x = ke ∨ x = ka ∨ x = kb) → ∀ b, G7 x b = (1 : Matrix (Fin r) (Fin r) K) x b := by
  set S : Fin r → Prop := fun b => b = ke ∨ b = ka ∨ b = kb
  have hsv : ∀ y : Fin r, S y → ∀ b, ¬ S b → Pi.single (M := fun _ => K) y 1 b = 0 :=
    fun y hy b hb => Pi.single_eq_of_ne (fun h => hb (by rw [h]; exact hy)) 1
  have hc5 : ∀ x b, S x → ¬ S b → G5 x b = 0 := h5 ▸ cg_elM_coupling hc4 (Or.inl rfl)
    (hsv kb (Or.inr (Or.inr rfl)))
  have hc6 : ∀ x b, S x → ¬ S b → G6 x b = 0 := h6 ▸ cg_elM_coupling hc5 (Or.inr (Or.inl rfl))
    (hsv ke (Or.inl rfl))
  have hc7 : ∀ x b, S x → ¬ S b → G7 x b = 0 := h7 ▸ cg_elM_coupling hc6 (Or.inr (Or.inr rfl))
    (hsv ka (Or.inr (Or.inl rfl)))
  have g5 : ∀ x y, G5 x y = G4 x y + (Pi.single kb (1 : K) : Fin r → K) x * G4 ke y +
      G4 x ke * (Pi.single kb (1 : K) : Fin r → K) y +
      (Pi.single kb (1 : K) : Fin r → K) x * G4 ke ke * (Pi.single kb (1 : K) : Fin r → K) y := by
    intro x y; rw [h5, cg_elM_apply]; rfl
  have g6 : ∀ x y, G6 x y = G5 x y + (Pi.single ke (1 : K) : Fin r → K) x * G5 ka y +
      G5 x ka * (Pi.single ke (1 : K) : Fin r → K) y +
      (Pi.single ke (1 : K) : Fin r → K) x * G5 ka ka * (Pi.single ke (1 : K) : Fin r → K) y := by
    intro x y; rw [h6, cg_elM_apply]; rfl
  have g7 : ∀ x y, G7 x y = G6 x y + (Pi.single ka (1 : K) : Fin r → K) x * G6 kb y +
      G6 x kb * (Pi.single ka (1 : K) : Fin r → K) y +
      (Pi.single ka (1 : K) : Fin r → K) x * G6 kb kb * (Pi.single ka (1 : K) : Fin r → K) y := by
    intro x y; rw [h7, cg_elM_apply]; rfl
  have sbe : (Pi.single kb (1 : K) : Fin r → K) ke = 0 := Pi.single_eq_of_ne ne_eb 1
  have sba : (Pi.single kb (1 : K) : Fin r → K) ka = 0 := Pi.single_eq_of_ne ne_ab 1
  have sbb : (Pi.single kb (1 : K) : Fin r → K) kb = 1 := Pi.single_eq_same kb 1
  have see : (Pi.single ke (1 : K) : Fin r → K) ke = 1 := Pi.single_eq_same ke 1
  have sea : (Pi.single ke (1 : K) : Fin r → K) ka = 0 := Pi.single_eq_of_ne ne_ea.symm 1
  have seb : (Pi.single ke (1 : K) : Fin r → K) kb = 0 := Pi.single_eq_of_ne ne_eb.symm 1
  have sae : (Pi.single ka (1 : K) : Fin r → K) ke = 0 := Pi.single_eq_of_ne ne_ea 1
  have saa : (Pi.single ka (1 : K) : Fin r → K) ka = 1 := Pi.single_eq_same ka 1
  have sab : (Pi.single ka (1 : K) : Fin r → K) kb = 0 := Pi.single_eq_of_ne ne_ab.symm 1
  have g5ee : G5 ke ke = 1 := by rw [g5, sbe, g4ee]; ring
  have g5ea : G5 ke ka = 0 := by rw [g5, sbe, sba, g4ea]; ring
  have g5eb : G5 ke kb = 1 := by rw [g5, sbe, sbb, g4eb, g4ee]; ring
  have g5ae : G5 ka ke = 0 := by rw [g5, sba, sbe, g4ae]; ring
  have g5aa : G5 ka ka = 0 := by rw [g5, sba, g4aa]; ring
  have g5ab : G5 ka kb = 1 := by rw [g5, sba, sbb, g4ab, g4ae]; ring
  have g5be : G5 kb ke = 1 := by rw [g5, sbb, sbe, g4be, g4ee]; ring
  have g5ba : G5 kb ka = 1 := by rw [g5, sbb, sba, g4ba, g4ea]; ring
  have g5bb : G5 kb kb = 1 := by rw [g5, sbb, g4bb, g4eb, g4be, g4ee]; ring
  have g6ee : G6 ke ke = 1 := by rw [g6, see, g5ee, g5ae, g5ea, g5aa]; ring
  have g6ea : G6 ke ka = 0 := by rw [g6, see, sea, g5ea, g5aa]; ring
  have g6eb : G6 ke kb = 0 := by
    rw [g6, see, seb, g5eb, g5ab]; linear_combination h2
  have g6ae : G6 ka ke = 0 := by rw [g6, sea, see, g5ae, g5aa]; ring
  have g6aa : G6 ka ka = 0 := by rw [g6, sea, g5aa]; ring
  have g6ab : G6 ka kb = 1 := by rw [g6, sea, seb, g5ab]; ring
  have g6be : G6 kb ke = 0 := by
    rw [g6, seb, see, g5be, g5ba]; linear_combination h2
  have g6ba : G6 kb ka = 1 := by rw [g6, seb, sea, g5ba]; ring
  have g6bb : G6 kb kb = 1 := by rw [g6, seb, g5bb]; ring
  have g7ee : G7 ke ke = 1 := by rw [g7, sae, g6ee]; ring
  have g7ea : G7 ke ka = 0 := by rw [g7, sae, saa, g6ea, g6eb]; ring
  have g7eb : G7 ke kb = 0 := by rw [g7, sae, sab, g6eb]; ring
  have g7ae : G7 ka ke = 0 := by rw [g7, saa, sae, g6ae, g6be]; ring
  have g7aa : G7 ka ka = 1 := by
    rw [g7, saa, g6aa, g6ba, g6ab, g6bb]; linear_combination h2
  have g7ab : G7 ka kb = 0 := by
    rw [g7, saa, sab, g6ab, g6bb]; linear_combination h2
  have g7be : G7 kb ke = 0 := by rw [g7, sab, sae, g6be]; ring
  have g7ba : G7 kb ka = 0 := by
    rw [g7, sab, saa, g6ba, g6bb]; linear_combination h2
  have g7bb : G7 kb kb = 1 := by rw [g7, sab, g6bb]; ring
  intro x hx b
  by_cases hb : S b
  · rcases hx with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · rw [g7ee, Matrix.one_apply_eq]
    · rw [g7ea, Matrix.one_apply_ne ne_ea]
    · rw [g7eb, Matrix.one_apply_ne ne_eb]
    · rw [g7ae, Matrix.one_apply_ne ne_ea.symm]
    · rw [g7aa, Matrix.one_apply_eq]
    · rw [g7ab, Matrix.one_apply_ne ne_ab]
    · rw [g7be, Matrix.one_apply_ne ne_eb.symm]
    · rw [g7ba, Matrix.one_apply_ne ne_ab.symm]
    · rw [g7bb, Matrix.one_apply_eq]
  · rw [hc7 x b hx hb, Matrix.one_apply_ne]
    exact fun h => hb (h ▸ hx)

/-- **Absorbing a hyperbolic plane** (`σ = 1`, `lem:semisimple-quotient`). If `G` is symmetric with the
rows of `1` below `k ≥ 1` and a hyperbolic plane at `k, k + 1` orthogonal to the later basis
vectors, then the transvections `e_{k+1} ↦ e_{k+1} + e_{k-1}`, `e_{k-1} ↦ e_{k-1} + e_k`,
`e_k ↦ e_k + e_{k+1}` give the basis `e + u, e + u + v, e + v` (`e = e_{k-1}`, `u = e_k`,
`v = e_{k+1}`), which is orthonormal: the rows of `1` below `k + 2`. -/
theorem absorb_inv (h2 : (2 : K) = 0) {G4 G5 G6 G7 : Matrix (Fin r) (Fin r) K} {k : ℕ}
    (hk0 : 1 ≤ k) (hk : k + 1 < r) (hI : Inv 1 G4 k) (hS : conjT (RingHom.id K) G4 = G4)
    (b1 : G4 ⟨k, by omega⟩ ⟨k, by omega⟩ = 0) (b2 : G4 ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 1)
    (b3 : G4 ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ = 0)
    (b4 : ∀ l : Fin r, k + 1 < (l : ℕ) → G4 ⟨k, by omega⟩ l = 0 ∧ G4 ⟨k + 1, hk⟩ l = 0)
    (h5 : G5 = cg (RingHom.id K) (elM ⟨k - 1, by omega⟩ (Pi.single ⟨k + 1, hk⟩ 1)) G4)
    (h6 : G6 = cg (RingHom.id K) (elM ⟨k, by omega⟩ (Pi.single ⟨k - 1, by omega⟩ 1)) G5)
    (h7 : G7 = cg (RingHom.id K) (elM ⟨k + 1, hk⟩ (Pi.single ⟨k, by omega⟩ 1)) G6) :
    Inv 1 G7 (k + 2) := by
  set ke : Fin r := ⟨k - 1, by omega⟩
  set ka : Fin r := ⟨k, by omega⟩
  set kb : Fin r := ⟨k + 1, hk⟩
  have hid : ∀ a : K, (RingHom.id K) ((RingHom.id K) a) = a := fun a => rfl
  have ne_ea : ke ≠ ka := fun h => by
    have : (ke : ℕ) = ka := congrArg Fin.val h
    simp only [ke, ka] at this; omega
  have ne_eb : ke ≠ kb := fun h => by
    have : (ke : ℕ) = kb := congrArg Fin.val h
    simp only [ke, kb] at this; omega
  have ne_ab : ka ≠ kb := fun h => by
    have : (ka : ℕ) = kb := congrArg Fin.val h
    simp only [ka, kb] at this; omega
  have hke : (ke : ℕ) < k := by simp only [ke]; omega
  have g4ee : G4 ke ke = 1 := by rw [hI ke ke (Or.inl hke), Matrix.one_apply_eq]
  have g4ea : G4 ke ka = 0 := by rw [hI ke ka (Or.inl hke), Matrix.one_apply_ne ne_ea]
  have g4eb : G4 ke kb = 0 := by rw [hI ke kb (Or.inl hke), Matrix.one_apply_ne ne_eb]
  have g4ae : G4 ka ke = 0 := by rw [hI ka ke (Or.inr hke), Matrix.one_apply_ne ne_ea.symm]
  have g4be : G4 kb ke = 0 := by rw [hI kb ke (Or.inr hke), Matrix.one_apply_ne ne_eb.symm]
  have g4ba : G4 kb ka = 1 := by
    have := congrFun (congrFun hS kb) ka
    rw [conjT_apply, RingHom.id_apply] at this
    rw [← this, b2]
  have hc4 : ∀ x b, (x = ke ∨ x = ka ∨ x = kb) → ¬ (b = ke ∨ b = ka ∨ b = kb) → G4 x b = 0 := by
    intro x b hx hb
    simp only [not_or] at hb
    obtain ⟨hbe, hba, hbb⟩ := hb
    have h1 : (b : ℕ) ≠ k := fun h => hba (Fin.ext h)
    have h2 : (b : ℕ) ≠ k + 1 := fun h => hbb (Fin.ext h)
    rcases hx with rfl | rfl | rfl
    · rw [hI ke b (Or.inl hke), Matrix.one_apply_ne (Ne.symm hbe)]
    · by_cases hlt : (b : ℕ) < k
      · rw [hI ka b (Or.inr hlt), Matrix.one_apply_ne (Ne.symm hba)]
      · exact (b4 b (by omega)).1
    · by_cases hlt : (b : ℕ) < k
      · rw [hI kb b (Or.inr hlt), Matrix.one_apply_ne (Ne.symm hbb)]
      · exact (b4 b (by omega)).2
  have hrow := absorb_rows h2 ne_ea ne_eb ne_ab g4ee g4ea g4eb g4ae b1 b2 g4be g4ba b3 hc4 h5 h6 h7
  have hI7 : Inv 1 G7 (k - 1) := by
    have hB := blk_one (K := K) (r := r) (k - 1)
    have hI4 : Inv 1 G4 (k - 1) := hI.mono (Nat.sub_le k 1)
    have hv : ∀ y : Fin r, k - 1 ≤ (y : ℕ) → ∀ i : Fin r, (i : ℕ) < k - 1 →
        Pi.single (M := fun _ => K) y 1 i = 0 :=
      fun y hy i hi => Pi.single_eq_of_ne (fun h => by rw [h] at hi; omega) 1
    have hI5 : Inv 1 G5 (k - 1) :=
      h5 ▸ inv_cg_elM hI4 hB (le_refl _) (hv kb (show k - 1 ≤ k + 1 by omega))
    have hI6 : Inv 1 G6 (k - 1) :=
      h6 ▸ inv_cg_elM hI5 hB (show k - 1 ≤ k by omega) (hv ke (le_refl _))
    exact h7 ▸ inv_cg_elM hI6 hB (show k - 1 ≤ k + 1 by omega) (hv ka (show k - 1 ≤ k by omega))
  have hS7 : conjT (RingHom.id K) G7 = G7 := by
    rw [h7, h6, h5]
    exact cg_symm _ hid (cg_symm _ hid (cg_symm _ hid hS _) _) _
  have i1 : Inv 1 G7 (k - 1 + 1) :=
    inv_succ hI7 (by omega) (hrow ke (Or.inl rfl)) hS7 (conjT_one _)
  rw [Nat.sub_add_cancel hk0] at i1
  have i2 : Inv 1 G7 (k + 1) := inv_succ i1 (by omega) (hrow ka (Or.inr (Or.inl rfl))) hS7
    (conjT_one _)
  exact inv_succ i2 hk (hrow kb (Or.inr (Or.inr rfl))) hS7 (conjT_one _)

/-- **A hyperbolic pair in the alternating normal form**: after `pair_block` at an even `k`, the
rows of `hypMat r` hold below `k + 2`. -/
theorem hyp_step {G : Matrix (Fin r) (Fin r) K} {k : ℕ} (hk : k + 1 < r) (hev : Even k)
    (hI : Inv (hypMat r) G k) (hS : conjT (RingHom.id K) G = G)
    (b1 : G ⟨k, by omega⟩ ⟨k, by omega⟩ = 0) (b2 : G ⟨k, by omega⟩ ⟨k + 1, hk⟩ = 1)
    (b3 : G ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ = 0)
    (b4 : ∀ l : Fin r, k + 1 < (l : ℕ) → G ⟨k, by omega⟩ l = 0 ∧ G ⟨k + 1, hk⟩ l = 0) :
    Inv (hypMat r) G (k + 2) := by
  obtain ⟨m, rfl⟩ := hev
  have hlt : m + m < r := by omega
  have hN : conjT (RingHom.id K) (hypMat (K := K) r) = hypMat r := conjT_hyp
  have i1 : Inv (hypMat r) G (m + m + 1) := by
    refine inv_succ hI (by omega) (fun b => ?_) hS hN
    rw [hypMat_apply]
    by_cases hb : (b : ℕ) < m + m
    · rw [hI _ b (Or.inr hb), hypMat_apply]
    · by_cases h0 : (b : ℕ) = m + m
      · have : b = ⟨m + m, hlt⟩ := Fin.ext h0
        subst this
        rw [b1, ite_eq_right (fun h => h.2 rfl)]
      · by_cases h1 : (b : ℕ) = m + m + 1
        · have : b = ⟨m + m + 1, hk⟩ := Fin.ext h1
          subst this
          rw [b2, ite_eq_left ⟨by simp only; omega, fun h => by
            have := congrArg Fin.val h; simp at this⟩]
        · rw [(b4 b (by omega)).1, ite_eq_right (fun h => by
            have := h.1; simp only at this; omega)]
  refine inv_succ i1 hk (fun b => ?_) hS hN
  rw [hypMat_apply]
  by_cases hb : (b : ℕ) < m + m
  · rw [i1 _ b (Or.inr (by omega)), hypMat_apply]
  · by_cases h0 : (b : ℕ) = m + m
    · have : b = ⟨m + m, hlt⟩ := Fin.ext h0
      subst this
      have := congrFun (congrFun hS ⟨m + m + 1, hk⟩) ⟨m + m, hlt⟩
      rw [conjT_apply, RingHom.id_apply] at this
      rw [← this, b2, ite_eq_left ⟨by simp only; omega, fun h => by
        have := congrArg Fin.val h; simp at this⟩]
    · by_cases h1 : (b : ℕ) = m + m + 1
      · have : b = ⟨m + m + 1, hk⟩ := Fin.ext h1
        subst this
        rw [b3, ite_eq_right (fun h => h.2 rfl)]
      · rw [(b4 b (by omega)).2, ite_eq_right (fun h => by
          have := h.1; simp only at this; omega)]

end GroupIso.W8MTC
