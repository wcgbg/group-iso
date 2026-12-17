import GroupIso.Classical.C2BA.SpSymLevi

/-!
# The symplectic symmetric square in characteristic two: the radical

Helpers for the `T/A = Sym² V` part of `GroupIso.Classical.sp_square_h1` (`family:binary-acyclic`), namespace `GroupIso.Classical.P6bC2BA`.

* `sym_target_classify`: (4) of `family:parabolic-hom` (`parabolic_hom_sym_target`), whose proof
  does not use that the field `F` is algebraically closed; copied with its proof, without that
  hypothesis, to apply it with `F = K`;
* `sym_quot_addHom_eq`: additive `GL_m(K)`-maps `Γ²(E) → Sym²(E)` are `S ↦ κ [S]`, through the
  semilinear components (`P6Sym.exists_semilinear_decomp`);
* `vec_dual_zero`: additive `GL_m(K)`-maps `Γ²(E) → (E^*)^{[1]}` vanish (the stabilizers of
  `λ E_kk` and `λ (E_ij + E_ji)` contain transvections without fixed vectors);
* `radical_quot`: the radical grades of a cocycle modulo `altM` (`family:binary-acyclic`: the lower
  and middle values vanish, the top one is `B ↦ κ Σ B_ii e_i²`, the coboundary of
  `κ Σ e_i f_i`);
* `sp0_quot_h1₂`, `spG_quot_h1₂`: `H^1(Sp_{2m}(K), T/A) = 0` (odd-index restriction to the
  Siegel parabolic, and a symplectic basis).
-/

namespace GroupIso.Classical.P6bC2BA

open GroupIso.Classical Matrix

/-- (4) of `family:parabolic-hom` (`parabolic_hom_sym_target`, `family:parabolic-hom`)
without the hypothesis that `F` is algebraically closed, which its proof does not use: the
`G`-maps `Γ²(E^{[s]}) → Sym²(E^{[a]})` are the multiples of `δ` (the class of the diagonal part) if
`a = s`, and zero otherwise. Copied verbatim with its proof. -/
theorem sym_target_classify {K F : Type} [Field K] [Fintype K] [Field F] [Algebra K F]
    {p : ℕ} [Fact p.Prime] [CharP K p] [CharP F p] (m : ℕ) (hm : 10 ≤ m)
    (G : Subgroup (GL (Fin m) K)) (hG : slG K m ≤ G) (s a : ℕ)
    (hs : s < Nat.log p (Fintype.card K)) (ha : a < Nat.log p (Fintype.card K)) (hp : p = 2) :
    let M : ℕ → G → Matrix (Fin m) (Fin m) F := fun s g => glTwistF p m s (g : GL (Fin m) K)
    let alt : Submodule F (Matrix (Fin m) (Fin m) F) := antiSub m
    ∀ φ : gammaSq (F := F) m →ₗ[F] (Matrix (Fin m) (Fin m) F ⧸ alt),
      ((∀ g (X : gammaSq (F := F) m) (hX : M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ ∈
            gammaSq (F := F) m),
          φ ⟨M s g * (X : Matrix (Fin m) (Fin m) F) * (M s g)ᵀ, hX⟩ =
            (symSqRep (K := K) (F := F) p m a (g : GL (Fin m) K)) (φ X)) ↔
        (if a = s then ∃ c : F, ∀ X : gammaSq (F := F) m,
            φ X = c • Submodule.Quotient.mk (Matrix.diagonal fun i => (X : Matrix (Fin m) (Fin m) F) i i)
          else φ = 0)) := by
  classical
  intro M alt φ
  subst hp
  have hm0 : 0 < m := by omega
  have hm1 : 1 < m := by omega
  set e0 : Fin m := ⟨0, hm0⟩ with he0
  set e1 : Fin m := ⟨1, hm1⟩ with he1
  have he01 : e0 ≠ e1 := by simp [he0, he1, Fin.ext_iff]
  -- `[Y] = [diag Y]` for a symmetric `Y` (characteristic 2)
  have hdiag : ∀ Y : Matrix (Fin m) (Fin m) F, Yᵀ = Y →
      (Submodule.Quotient.mk Y : Matrix (Fin m) (Fin m) F ⧸ alt) =
        Submodule.Quotient.mk (Matrix.diagonal fun i => Y i i) := by
    intro Y hY
    rw [Submodule.Quotient.eq]
    refine mem_antiSub_of_diag_zero _ ?_ fun i => by simp
    rw [Matrix.transpose_sub, hY, Matrix.diagonal_transpose]
  have hsandw : ∀ (A : Matrix (Fin m) (Fin m) F) (v : Fin m → F),
      A * Matrix.vecMulVec v v * Aᵀ = Matrix.vecMulVec (A *ᵥ v) (A *ᵥ v) := by
    intro A v
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose]
  have hE : ∀ k : Fin m, Matrix.single k k (1 : F) =
      Matrix.vecMulVec (Pi.single k 1) (Pi.single k 1) := fun k =>
    Matrix.single_eq_single_vecMulVec_single k k
  have hsymm : ∀ v : Fin m → F, (Matrix.vecMulVec v v)ᵀ = Matrix.vecMulVec v v := fun v => by
    rw [Matrix.transpose_vecMulVec]
  -- the divided squares `D(v) = v vᵀ` in `Γ²`
  let D : (Fin m → F) → gammaSq (F := F) m := fun v => ⟨Matrix.vecMulVec v v, hsymm v⟩
  constructor
  · intro hφ
    have hφ' : ∀ g ∈ G, ∀ (v : Fin m → F) (Z : Matrix (Fin m) (Fin m) F),
        φ (D v) = Submodule.Quotient.mk Z →
        φ (D (glTwistF 2 m s g *ᵥ v)) =
          Submodule.Quotient.mk (glTwistF 2 m a g * Z * (glTwistF 2 m a g)ᵀ) := by
      intro g hg v Z hZ
      have hmem : glTwistF (K := K) (F := F) 2 m s g * Matrix.vecMulVec v v *
          (glTwistF 2 m s g)ᵀ ∈ gammaSq (F := F) m := by
        change (glTwistF (K := K) (F := F) 2 m s g * Matrix.vecMulVec v v *
          (glTwistF 2 m s g)ᵀ)ᵀ = _
        rw [hsandw]; exact hsymm _
      have h := hφ ⟨g, hg⟩ (D v) hmem
      rw [hZ] at h
      have hDv : D (glTwistF (K := K) (F := F) 2 m s g *ᵥ v) = ⟨_, hmem⟩ :=
        Subtype.ext (hsandw _ v).symm
      rw [hDv, h]
      rfl
    -- Step 1: `φ(E₀₀) = c [E₀₀]`
    obtain ⟨Z, hZ⟩ := Submodule.Quotient.mk_surjective alt (φ (D (Pi.single e0 1)))
    set c := Z e0 e0 with hc
    have hcoord : ∀ i j : Fin m, i ≠ e0 → j ≠ e0 → j ≠ i →
        Z - transvection j i (1 : F) * Z * (transvection j i (1 : F))ᵀ ∈ alt := by
      intro i j hi hj hji
      have hdet : (transvection j i (1 : ℤ)).det = 1 := det_transvection_of_ne _ _ hji 1
      have h1 := hφ' (slInt _ hdet) (hG (slInt_mem _ hdet)) (Pi.single e0 1) Z hZ.symm
      rw [glTwistF_slInt, glTwistF_slInt, transvection_map_int, Int.cast_one,
        transvection_mulVec_single, ite_eq_right (Ne.symm hi), add_zero, ← hZ] at h1
      exact (Submodule.Quotient.eq _).1 h1
    have hmix : ∀ i k : Fin m, i ≠ k → Z i k + Z k i = 0 := by
      have key : ∀ i k : Fin m, i ≠ e0 → i ≠ k → Z i k + Z k i = 0 := by
        intro i k hi hik
        have hcard : ({e0, i, k} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
          refine lt_of_le_of_lt (Finset.card_le_three) ?_
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have hkj : k ≠ j := Ne.symm hj.2.2
        have h := (coords_of_mem_antiSub (hcoord i j hi hj.1 hj.2.1)).2 j k
        simp only [Matrix.sub_apply, transvection_sandwich_apply, hkj,
          ite_true, ite_false, and_true, and_false, add_zero] at h
        linear_combination -h
      intro i k hik
      by_cases hi : i = e0
      · subst hi
        rw [add_comm]
        exact key k _ (Ne.symm hik) (Ne.symm hik)
      · exact key i k hi hik
    have hd : ∀ i : Fin m, i ≠ e0 → Z i i = 0 := by
      intro i hi
      have hcard : ({e0, i} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
        refine lt_of_le_of_lt (Finset.card_le_two) ?_
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      have h := (coords_of_mem_antiSub (hcoord i j hi hj.1 hj.2)).1 j
      simp only [Matrix.sub_apply, transvection_sandwich_apply, ↓reduceIte, and_self] at h
      have := hmix i j (Ne.symm hj.2)
      linear_combination -h - this
    have hφE : φ (D (Pi.single e0 1)) = c • Submodule.Quotient.mk (Matrix.single e0 e0 1) := by
      rw [← hZ, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      refine mem_antiSub_of_coords _ (fun i => ?_) (fun i j => ?_)
      · by_cases hi : i = e0
        · subst hi; simp [hc]
        · simp [hd i hi, Ne.symm hi]
      · by_cases hij : i = j
        · subst hij
          by_cases hi : i = e0
          · subst hi; simp [hc]
          · simp [hd i hi, Ne.symm hi]
        · have := hmix i j hij
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
          rw [ite_eq_right (fun h => hij (h.1.symm.trans h.2)),
            ite_eq_right (fun h => hij (h.2.symm.trans h.1))]
          linear_combination this
    -- Step 2: `φ(D(g e₀)) = c [D(g e₀)]` for integer matrices of determinant one
    have hint : ∀ (T : Matrix (Fin m) (Fin m) ℤ) (hT : T.det = 1),
        φ (D (T.map (Int.castRingHom F) *ᵥ Pi.single e0 1)) =
          c • Submodule.Quotient.mk (Matrix.vecMulVec (T.map (Int.castRingHom F) *ᵥ Pi.single e0 1)
            (T.map (Int.castRingHom F) *ᵥ Pi.single e0 1)) := by
      intro T hT
      have h := hφ' (slInt T hT) (hG (slInt_mem _ hT)) (Pi.single e0 1)
        (c • Matrix.single e0 e0 1) (by rw [hφE, Submodule.Quotient.mk_smul])
      rw [glTwistF_slInt, glTwistF_slInt] at h
      rw [h, Matrix.mul_smul, Matrix.smul_mul, Submodule.Quotient.mk_smul, hE, hsandw]
    have hbasic : ∀ k : Fin m, ∃ T : Matrix (Fin m) (Fin m) ℤ, T.det = 1 ∧
        T.map (Int.castRingHom F) *ᵥ Pi.single e0 1 = Pi.single k 1 := by
      intro k
      by_cases hk : k = e0
      · refine ⟨1, Matrix.det_one, ?_⟩
        rw [hk, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      · refine ⟨rotMat e0 k, rotMat_det (Ne.symm hk), ?_⟩
        rw [rotMat_map_int, rotMat_mulVec_single (Ne.symm hk), ite_eq_left rfl]
    set θ := φ - c • (alt.mkQ ∘ₗ (gammaSq (F := F) m).subtype) with hθ
    have hθD : ∀ (T : Matrix (Fin m) (Fin m) ℤ) (hT : T.det = 1),
        θ (D (T.map (Int.castRingHom F) *ᵥ Pi.single e0 1)) = 0 := by
      intro T hT
      rw [hθ, LinearMap.sub_apply, hint T hT]
      simp [D]
    have hθk : ∀ k : Fin m, θ (D (Pi.single k 1)) = 0 := by
      intro k
      obtain ⟨T, hT, hTk⟩ := hbasic k
      rw [← hTk]
      exact hθD T hT
    have hθkl : ∀ k l : Fin m, k ≠ l → θ (D (Pi.single k 1 + Pi.single l 1)) = 0 := by
      intro k l hkl
      obtain ⟨T, hT, hTk⟩ := hbasic k
      have hdet : (transvection l k (1 : ℤ) * T).det = 1 := by
        rw [Matrix.det_mul, det_transvection_of_ne _ _ (Ne.symm hkl), hT, one_mul]
      have := hθD _ hdet
      rwa [Matrix.map_mul, ← Matrix.mulVec_mulVec, hTk, transvection_map_int, Int.cast_one,
        transvection_mulVec_single, ite_eq_left rfl, one_smul] at this
    -- Step 3: `θ = 0`, by the decomposition `Y = (U - Uᵀ) + diag Y`
    have hle := antiSub_le_gammaSq (F := F) m
    have hθalt : θ ∘ₗ Submodule.inclusion hle ∘ₗ qAlt m = 0 := by
      refine LinearMap.ext fun X => ?_
      rw [LinearMap.zero_apply]
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      simp only [map_sum]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      rw [show Matrix.single k l (X k l) = X k l • Matrix.single k l (1 : F) by
        rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, LinearMap.comp_apply,
        LinearMap.comp_apply]
      by_cases hkl : k = l
      · subst hkl
        have : qAlt (F := F) m (Matrix.single k k 1) = 0 :=
          Subtype.ext (by simp [Matrix.transpose_single])
        rw [this, map_zero, map_zero, smul_zero]
      · have hsplit : Submodule.inclusion hle (qAlt m (Matrix.single k l (1 : F))) =
            D (Pi.single k 1 + Pi.single l 1) - D (Pi.single k 1) - D (Pi.single l 1) := by
          apply Subtype.ext
          simp only [Submodule.coe_inclusion, qAlt_coe, Submodule.coe_sub, D,
            Matrix.transpose_single]
          rw [Matrix.add_vecMulVec, Matrix.vecMulVec_add, Matrix.vecMulVec_add,
            ← hE, ← hE, ← Matrix.single_eq_single_vecMulVec_single,
            ← Matrix.single_eq_single_vecMulVec_single]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply]
          linear_combination (-(Matrix.single l k (1 : F) i j)) * (CharTwo.two_eq_zero : (2 : F) = 0)
        rw [hsplit, map_sub, map_sub, hθkl k l hkl, hθk, hθk, sub_zero, sub_zero, smul_zero]
    have hθ0 : θ = 0 := by
      refine LinearMap.ext fun Y => ?_
      set U : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => if i < j then
        (Y : Matrix (Fin m) (Fin m) F) i j else 0 with hU
      have hY : Y = Submodule.inclusion hle (qAlt m U) +
          ∑ k, (Y : Matrix (Fin m) (Fin m) F) k k • D (Pi.single k 1) := by
        apply Subtype.ext
        simp only [Submodule.coe_add, Submodule.coe_inclusion, qAlt_coe, Submodule.coe_sum,
          Submodule.coe_smul, D, ← hE]
        ext i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply, hU,
          Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        have hYs : ∀ a b, (Y : Matrix (Fin m) (Fin m) F) b a = (Y : Matrix (Fin m) (Fin m) F) a b :=
          fun a b => by rw [← Matrix.transpose_apply (Y : Matrix (Fin m) (Fin m) F) a b, Y.2]
        have hsum0 : ∀ i j : Fin m, i ≠ j →
            (∑ c, if c = i ∧ c = j then (Y : Matrix (Fin m) (Fin m) F) c c else 0) = 0 :=
          fun i j hij => Finset.sum_eq_zero fun c _ =>
            ite_eq_right fun h => hij (h.1.symm.trans h.2)
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h, not_lt_of_gt h, hsum0 i j h.ne]
        · simp
        · simp [h, not_lt_of_gt h, hYs, CharTwo.neg_eq, hsum0 i j h.ne']
      rw [hY, map_add, map_sum, LinearMap.zero_apply]
      have h1 := LinearMap.congr_fun hθalt U
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
      rw [h1, LinearMap.zero_apply, zero_add]
      exact Finset.sum_eq_zero fun k _ => by rw [map_smul, hθk, smul_zero]
    have hφc : ∀ Y : gammaSq (F := F) m,
        φ Y = c • Submodule.Quotient.mk (Y : Matrix (Fin m) (Fin m) F) := fun Y => by
      have := LinearMap.congr_fun hθ0 Y
      rw [LinearMap.zero_apply, hθ, LinearMap.sub_apply, sub_eq_zero] at this
      simpa using this
    -- Step 4: scaling `e₀` forces `a = s` when `c ≠ 0`
    have hcs : c ≠ 0 → a = s := by
      intro hc0
      have hfrob : ∀ x : K, x ^ 2 ^ s = x ^ 2 ^ a := by
        intro x
        rcases eq_or_ne x 0 with rfl | hx
        · rw [zero_pow (pow_pos two_pos _).ne', zero_pow (pow_pos two_pos _).ne']
        set d : Fin m → K := Function.update (Function.update 1 e0 x) e1 x⁻¹ with hdd
        have hdet : (Matrix.diagonal d).det = 1 := by
          rw [Matrix.det_diagonal, Fintype.prod_eq_mul e0 e1 he01 (fun z hz => by
            rw [hdd, Function.update_of_ne hz.2, Function.update_of_ne hz.1, Pi.one_apply]),
            hdd, Function.update_of_ne he01, Function.update_self, Function.update_self,
            mul_inv_cancel₀ hx]
        have htw : ∀ e : ℕ, glTwistF (K := K) (F := F) 2 m e (slOf _ hdet) *ᵥ Pi.single e0 1 =
            Pi.single e0 (algebraMap K F (x ^ 2 ^ e)) := by
          intro e
          ext z
          rw [Matrix.mulVec_single_one, Matrix.col_apply, glTwistF_apply, slOf_coe,
            Matrix.diagonal_apply, iterateFrobenius_def, Pi.single_apply]
          by_cases hz : z = e0
          · subst hz
            rw [ite_eq_left rfl, ite_eq_left rfl, hdd, Function.update_of_ne he01,
              Function.update_self]
          · rw [ite_eq_right hz, ite_eq_right hz, zero_pow (pow_pos two_pos _).ne', map_zero]
        have h := hφ' (slOf _ hdet) (hG (slOf_mem _ hdet)) (Pi.single e0 1)
          (c • Matrix.single e0 e0 1) (by rw [hφE, Submodule.Quotient.mk_smul])
        rw [htw, hφc, Matrix.mul_smul, Matrix.smul_mul, hE, hsandw, htw] at h
        simp only [D, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at h
        have h00 := (coords_of_mem_antiSub h).1 e0
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.single_eq_same,
          smul_eq_mul] at h00
        have h2 : (algebraMap K F (x ^ 2 ^ s)) ^ 2 = (algebraMap K F (x ^ 2 ^ a)) ^ 2 := by
          have := mul_left_cancel₀ hc0 (sub_eq_zero.1 h00)
          linear_combination this
        rw [← map_pow, ← map_pow] at h2
        exact frobenius_inj K 2 ((algebraMap K F).injective h2)
      have := mod_eq_of_frob_eq (p := 2) s a hfrob
      rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ha] at this
      exact this.symm
    split_ifs with has
    · exact ⟨c, fun X => by rw [hφc, hdiag _ X.2]⟩
    · have hc0 : c = 0 := by
        by_contra h
        exact has (hcs h)
      exact LinearMap.ext fun Y => by rw [hφc, hc0, zero_smul, LinearMap.zero_apply]
  · intro h g Y hY
    split_ifs at h with has
    · obtain ⟨c, hc⟩ := h
      subst has
      rw [hc, hc, map_smul]
      congr 1
      dsimp only [M]
      rw [← hdiag _ hY, ← hdiag _ Y.2]
      rfl
    · subst h
      simp


/-! ## Additive maps from `Γ²(E)` -/

section AddMaps

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- (4) of `family:parabolic-hom` for additive maps, `a = 0`: an additive map `φ : Γ²(E) → Sym²(E)`
intertwining `X ↦ g X gᵀ` on both sides is `X ↦ κ [X]`. Each semilinear component
(`P6Sym.exists_semilinear_decomp`) is a `K`-linear map from `Γ²(E^{[s]})`, classified by
`sym_target_classify`: `κ_s δ` for `s = 0`, zero otherwise; and `δ(X) = [X]` for symmetric `X`
in characteristic `2`. -/
theorem sym_quot_addHom_eq {m : ℕ} (hm : 10 ≤ m)
    (φ : gammaSq (F := K) m →+ (Matrix (Fin m) (Fin m) K ⧸ antiSub (F := K) m))
    (hφ : ∀ (g : GL (Fin m) K) (X : gammaSq (F := K) m),
      φ (P6Sym.symConj m (g : Matrix (Fin m) (Fin m) K) X) =
        symSqRep (K := K) (F := K) 2 m 0 g (φ X)) :
    ∃ κ : K, ∀ X : gammaSq (F := K) m,
      φ X = κ • Submodule.Quotient.mk (X : Matrix (Fin m) (Fin m) K) := by
  set e := Nat.log 2 (Fintype.card K) with he
  obtain ⟨χ, hsum, hsemi, heq⟩ := P6Sym.exists_semilinear_decomp (K := K) (p := 2) φ
  have heqg : ∀ (g : GL (Fin m) K) s X, χ s (P6Sym.symConj m (g : Matrix (Fin m) (Fin m) K) X) =
      symSqRep (K := K) (F := K) 2 m 0 g (χ s X) := fun g s X =>
    heq (P6Sym.symConj m (g : Matrix (Fin m) (Fin m) K)) (symSqRep (K := K) (F := K) 2 m 0 g)
      (fun X => hφ g X) s X
  have hlin : ∀ s, s ≤ e → ∀ (c : K) (X : gammaSq (F := K) m),
      χ s (P6Sym.symFrob (p := 2) m (e - s) (c • X)) =
        c • χ s (P6Sym.symFrob (p := 2) m (e - s) X) := by
    intro s hs c X
    rw [P6Sym.symFrob_smul, hsemi, ← pow_mul, ← pow_add, Nat.sub_add_cancel hs, P6Sym.pow_pow_log]
  let ψ : ℕ → gammaSq (F := K) m →ₗ[K] (Matrix (Fin m) (Fin m) K ⧸ antiSub (F := K) m) := fun s =>
    if hs : s ≤ e then
      { toFun := fun X => χ s (P6Sym.symFrob (p := 2) m (e - s) X)
        map_add' := fun X Y => by simp
        map_smul' := fun c X => hlin s hs c X }
    else 0
  have hψ : ∀ s, s ≤ e → ∀ X, ψ s X = χ s (P6Sym.symFrob (p := 2) m (e - s) X) := by
    intro s hs X
    simp only [ψ, hs, ↓reduceDIte]
    rfl
  have hψeq : ∀ s, s < e → ∀ (g : (⊤ : Subgroup (GL (Fin m) K))) (X : gammaSq (F := K) m)
      (hX : glTwistF (F := K) 2 m s (g : GL (Fin m) K) * (X : Matrix (Fin m) (Fin m) K) *
        (glTwistF (F := K) 2 m s (g : GL (Fin m) K))ᵀ ∈ gammaSq (F := K) m),
      ψ s ⟨_, hX⟩ = symSqRep (K := K) (F := K) 2 m 0 (g : GL (Fin m) K) (ψ s X) := by
    intro s hs g X hX
    have hX' : (⟨_, hX⟩ : gammaSq (F := K) m) =
        P6Sym.symConj m (glTwistF (F := K) 2 m s (g : GL (Fin m) K)) X := rfl
    rw [hX', hψ s hs.le, hψ s hs.le]
    have hse : s + (e - s) = e := Nat.add_sub_cancel' hs.le
    have hid : ∀ M : Matrix (Fin m) (Fin m) K,
        (M.map (iterateFrobenius K 2 s)).map (iterateFrobenius K 2 (e - s)) = M := by
      intro M
      ext k l
      simp only [Matrix.map_apply, P6Sym.iterateFrobenius_comp_apply, hse]
      exact P6Sym.iterateFrobenius_log _
    have : P6Sym.symFrob (p := 2) m (e - s)
        (P6Sym.symConj m (glTwistF (F := K) 2 m s (g : GL (Fin m) K)) X) =
        P6Sym.symConj m ((g : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
          (P6Sym.symFrob (p := 2) m (e - s) X) := by
      apply Subtype.ext
      simp only [P6Sym.symFrob_coe, P6Sym.symConj_coe, P6Sym.glTwistF_self, Matrix.map_mul]
      rw [Matrix.transpose_map, hid]
    rw [this, heqg]
  have he0 : 0 < e := P6Sym.log_card_pos (p := 2)
  have hc : ∀ s (hs : s < e), if 0 = s then ∃ c : K, ∀ X : gammaSq (F := K) m,
      ψ s X = c • Submodule.Quotient.mk
        (Matrix.diagonal fun i => (X : Matrix (Fin m) (Fin m) K) i i) else ψ s = 0 :=
    fun s hs => (sym_target_classify (K := K) (F := K) (p := 2) m hm ⊤ le_top s 0 hs he0 rfl
      (ψ s)).1 (hψeq s hs)
  have hχ : ∀ s ∈ Finset.range e, ∀ X, χ s X = ψ s (P6Sym.symFrob (p := 2) m s X) := by
    intro s hs X
    have hs' : s ≤ e := (Finset.mem_range.1 hs).le
    rw [hψ s hs', P6Sym.symFrob_symFrob, Nat.add_sub_cancel' hs', P6Sym.symFrob_log]
  have hc0 := hc 0 he0
  simp only [↓reduceIte] at hc0
  obtain ⟨κ, hκ⟩ := hc0
  refine ⟨κ, fun X => ?_⟩
  rw [hsum, Finset.sum_eq_single 0]
  · rw [hχ 0 (Finset.mem_range.2 he0), hκ]
    congr 1
    rw [Submodule.Quotient.eq]
    have hX0 : (P6Sym.symFrob (p := 2) m 0 X : Matrix (Fin m) (Fin m) K) = X := by
      ext i j
      simp
    rw [hX0]
    refine (mem_antiSub_iff _).2 ⟨?_, fun i => by simp⟩
    rw [Matrix.transpose_sub, Matrix.diagonal_transpose, show (X : Matrix (Fin m) (Fin m) K)ᵀ = X
      from X.2]
  · intro s hs hs0
    rw [hχ s hs]
    have := hc s (Finset.mem_range.1 hs)
    simp only [Ne.symm hs0, ↓reduceIte] at this
    rw [this, LinearMap.zero_apply]
  · intro h
    exact absurd (Finset.mem_range.2 he0) h

omit [Fintype K] [CharP K 2] in
/-- A transvection `e_i ↦ e_i + e_j` fixes `Y ↦ T Y Tᵀ` when row and column `i` of `Y` vanish. -/
theorem transvection_sandwich_eq {m : ℕ} (i j : Fin m) (Y : Matrix (Fin m) (Fin m) K)
    (hr : ∀ b, Y i b = 0) (hc : ∀ a, Y a i = 0) :
    transvection j i (1 : K) * Y * (transvection j i 1)ᵀ = Y := by
  ext a b
  rw [transvection_sandwich_apply, hr, hc, hr]
  simp

omit [Fintype K] [CharP K 2] in
/-- The entries of a transvection are `0` or `1`. -/
theorem transvection_apply_sq {m : ℕ} {i j : Fin m} (hij : i ≠ j) (a b : Fin m) :
    (transvection i j (1 : K)) a b ^ 2 = transvection i j (1 : K) a b := by
  simp only [transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs with h1 h2 <;> simp_all

omit [Fintype K] in
/-- **Additive `GL_m(K)`-maps `Γ²(E) → (E^*)^{[1]}` vanish** (`m ≥ 4`), for the equivariance under
transvections: `T = (e_i ↦ e_i + e_j)` acts on `(E^*)^{[1]}` by the opposite transvection, which
fixes only vectors with `w_j = 0`. The transvections with `i ∉ {k}` fix `λ E_kk`, those with
`i ∉ {a, b}` fix `λ (E_ab + E_ba)`, and these span `Γ²(E)` additively. -/
theorem vec_dual_zero {m : ℕ} (hm : 4 ≤ m) (d : gammaSq (F := K) m →+ (Fin m → K))
    (hd : ∀ (i j : Fin m), i ≠ j → ∀ X : gammaSq (F := K) m,
      d (P6Sym.symConj m (transvection j i (1 : K)) X) = transvection i j (1 : K) *ᵥ d X) :
    ∀ X, d X = 0 := by
  classical
  -- a fixed point of `T_{ij}` for all `i ∉ I`, `j ≠ i`, with `|I| ≤ 2`, is killed
  have hfix : ∀ (X : gammaSq (F := K) m) (a b : Fin m),
      (∀ i, i ≠ a → i ≠ b → (∀ c, (X : Matrix (Fin m) (Fin m) K) i c = 0) ∧
        ∀ c, (X : Matrix (Fin m) (Fin m) K) c i = 0) → d X = 0 := by
    intro X a b hX
    funext j
    have hcard : ({a, b, j} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
      refine lt_of_le_of_lt Finset.card_le_three ?_
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    obtain ⟨hia, hib, hij⟩ := hi
    have hT : P6Sym.symConj m (transvection j i (1 : K)) X = X := by
      apply Subtype.ext
      exact transvection_sandwich_eq i j _ (hX i hia hib).1 (hX i hia hib).2
    have h := congrFun (hd i j hij X) i
    rw [hT, transvection, Matrix.add_mulVec, Matrix.one_mulVec, Pi.add_apply, left_eq_add] at h
    simpa [Matrix.mulVec, dotProduct, Matrix.single_apply] using h
  -- the additive generators
  let d₁ : Matrix (Fin m) (Fin m) K →+ (Fin m → K) :=
    { toFun := fun Y => d ⟨Y + Yᵀ, by
        change (Y + Yᵀ)ᵀ = _
        rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩
      map_zero' := by
        rw [← map_zero d]
        congr 1
        ext i j
        simp
      map_add' := fun Y Z => by
        rw [← map_add]
        congr 1
        ext i j
        simp only [Matrix.transpose_add, Matrix.add_apply, Submodule.coe_add]
        abel }
  have hd₁ : ∀ Y, d₁ Y = 0 := by
    intro Y
    rw [Matrix.matrix_eq_sum_single Y, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    refine hfix _ a b fun i hia hib => ⟨fun c => ?_, fun c => ?_⟩
    · simp [Ne.symm hia, Ne.symm hib]
    · simp [Ne.symm hia, Ne.symm hib]
  let d₂ : (Fin m → K) →+ (Fin m → K) :=
    { toFun := fun v => d ⟨Matrix.diagonal v, Matrix.diagonal_transpose v⟩
      map_zero' := by
        rw [← map_zero d]
        congr 1
        ext i j
        simp
      map_add' := fun v w => by
        rw [← map_add]
        congr 1
        ext i j
        show (Matrix.diagonal (v + w)) i j = (Matrix.diagonal v + Matrix.diagonal w) i j
        rw [Matrix.diagonal_add]
        rfl }
  have hd₂ : ∀ v, d₂ v = 0 := by
    intro v
    rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    refine hfix _ k k fun i hik _ => ⟨fun c => ?_, fun c => ?_⟩
    · simp [Matrix.diagonal_apply, hik]
    · simp only [Matrix.diagonal_apply, Pi.single_apply]
      split_ifs with h1 h2
      · exact absurd (h1.symm.trans h2) hik
      · rfl
      · rfl
  intro X
  obtain ⟨U, hU⟩ := (mem_altM_iff_exists _).1 (show (X : Matrix (Fin m) (Fin m) K) -
    Matrix.diagonal (fun k => (X : Matrix (Fin m) (Fin m) K) k k) ∈ altM K (Fin m) from
      ⟨by rw [Matrix.transpose_sub, show (X : Matrix (Fin m) (Fin m) K)ᵀ = X from X.2,
        Matrix.diagonal_transpose], fun k => by simp⟩)
  have hX : X = ⟨U + Uᵀ, by
      change (U + Uᵀ)ᵀ = _
      rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩ +
      ⟨Matrix.diagonal (fun k => (X : Matrix (Fin m) (Fin m) K) k k),
        Matrix.diagonal_transpose _⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_add]
    rw [hU, sub_add_cancel]
  rw [hX, map_add]
  change d₁ U + d₂ _ = 0
  rw [hd₁, hd₂, add_zero]

end AddMaps

/-! ## The radical grades -/

section Radical

open GroupIso.Classical.P6Sym

variable {K : Type} [Field K] [Fintype K] [CharP K 2] (m : ℕ)

omit [Fintype K] in
/-- The trivial twist. -/
theorem map_frob_zero {ι : Type*} (M : Matrix ι ι K) : M.map (iterateFrobenius K 2 0) = M := by
  ext i j
  simp

omit [Fintype K] in
/-- `X ↦ g X gᵀ` preserves `altM`. -/
theorem pairRep_mem_altM (g : sp0 (K := K) m) {X : Matrix (Ix m) (Ix m) K}
    (hX : X ∈ altM K (Ix m)) : pairRep 2 m 0 0 g X ∈ altM K (Ix m) := by
  rw [pairRep_apply, map_frob_zero]
  exact sandwich_mem_altM _ hX

omit [Fintype K] in
/-- The radical on `T` (twist `0`). -/
theorem pairRep_u0 (S : gammaSq (F := K) m) (X : Matrix (Ix m) (Ix m) K) :
    pairRep 2 m 0 0 (uHom m (Multiplicative.ofAdd S)) X =
      fromBlocks (X.toBlocks₁₁ + (S : Matrix (Fin m) (Fin m) K) * X.toBlocks₂₁ +
          (X.toBlocks₁₂ + (S : Matrix (Fin m) (Fin m) K) * X.toBlocks₂₂) *
            (S : Matrix (Fin m) (Fin m) K))
        (X.toBlocks₁₂ + (S : Matrix (Fin m) (Fin m) K) * X.toBlocks₂₂)
        (X.toBlocks₂₁ + X.toBlocks₂₂ * (S : Matrix (Fin m) (Fin m) K)) X.toBlocks₂₂ := by
  rw [pairRep_u, map_frob_zero]

/-- **The radical step on `T/A`** (`family:binary-acyclic`). Let `C(S)` be the values on the radical
`u(S)` of a cocycle modulo `altM`, normalized on the Levi. Then: the bottom grade `Sym²(E^*)`
vanishes (first `1 + τ` of it, a map to `E^* ⊗ E^*`, by `sym_addHom_dual_zero₂`; then its
diagonal, a map to `(E^*)^{[1]}`, by `vec_dual_zero`); the middle grade `E ⊗ E^*` (the coordinate
`X₁₂ + X₂₁ᵀ`) vanishes by `sym_addHom_dual_zero₂`; the top grade is `S ↦ κ [S]`
(`sym_quot_addHom_eq`, the map `B ↦ Σ B_ii e_i²`), the coboundary of `κ r`,
`r = Σ e_i ⊗ f_i = [[0, 1], [0, 0]]`, which the Levi fixes. -/
theorem radical_quot (hm : 10 ≤ m) (C : gammaSq (F := K) m → Matrix (Ix m) (Ix m) K)
    (hadd : ∀ S T, C (S + T) - (C S + pairRep 2 m 0 0 (uHom m (Multiplicative.ofAdd S)) (C T)) ∈
      altM K (Ix m))
    (hequiv : ∀ (A : GL (Fin m) K) S, C (symConj m (A : Matrix (Fin m) (Fin m) K) S) -
      pairRep 2 m 0 0 (lev m A) (C S) ∈ altM K (Ix m)) :
    ∃ β₀ : Matrix (Ix m) (Ix m) K, (∀ A, pairRep 2 m 0 0 (lev m A) β₀ = β₀) ∧
      ∀ S, C S - (pairRep 2 m 0 0 (uHom m (Multiplicative.ofAdd S)) β₀ - β₀) ∈ altM K (Ix m) := by
  set S0 : Bool → GL (Fin m) K → Matrix (Fin m) (Fin m) K :=
    fun d A => ((twistDualHom 2 m 0 d A : GL (Fin m) K) : Matrix (Fin m) (Fin m) K) with hS0
  have hlev : ∀ A X, pairRep 2 m 0 0 (lev m A) X =
      fromBlocks (S0 false A * X.toBlocks₁₁ * (S0 false A)ᵀ)
        (S0 false A * X.toBlocks₁₂ * (S0 true A)ᵀ)
        (S0 true A * X.toBlocks₂₁ * (S0 false A)ᵀ) (S0 true A * X.toBlocks₂₂ * (S0 true A)ᵀ) :=
    fun A X => pairRep_lev' 2 m 0 0 A X
  have hSf : ∀ A, S0 false A = glTwistF (F := K) 2 m 0 A := fun A =>
    (twistDualHom_eq_glTwistF 2 m 0 A).1
  have hSt : ∀ A, S0 true A = ((glTwistF (F := K) 2 m 0 A)⁻¹)ᵀ := fun A =>
    (twistDualHom_eq_glTwistF 2 m 0 A).2
  have hT : ∀ (A : GL (Fin m) K) (X : Matrix (Fin m) (Fin m) K) d,
      (S0 d A * X * (S0 d A)ᵀ)ᵀ = S0 d A * Xᵀ * (S0 d A)ᵀ := fun A X d => by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  -- `C 0 ∈ altM`
  have h0 : C 0 ∈ altM K (Ix m) := by
    have := hadd 0 0
    rw [add_zero, ofAdd_zero, map_one, map_one, one_apply_eq_self, sub_add_cancel_left] at this
    simpa using (altM K (Ix m)).neg_mem this
  have h0b := (mem_altM_blocks _).1 h0
  -- the blocks of the defects
  have ha : ∀ S T, ((C (S + T)).toBlocks₁₁ - ((C S).toBlocks₁₁ + ((C T).toBlocks₁₁ +
      (S : Matrix (Fin m) (Fin m) K) * (C T).toBlocks₂₁ + ((C T).toBlocks₁₂ +
        (S : Matrix (Fin m) (Fin m) K) * (C T).toBlocks₂₂) * S)) ∈ altM K (Fin m)) ∧
      ((C (S + T)).toBlocks₂₂ - ((C S).toBlocks₂₂ + (C T).toBlocks₂₂) ∈ altM K (Fin m)) ∧
      (C (S + T)).toBlocks₂₁ - ((C S).toBlocks₂₁ + ((C T).toBlocks₂₁ + (C T).toBlocks₂₂ * S)) =
        ((C (S + T)).toBlocks₁₂ - ((C S).toBlocks₁₂ + ((C T).toBlocks₁₂ +
          (S : Matrix (Fin m) (Fin m) K) * (C T).toBlocks₂₂)))ᵀ := by
    intro S T
    have := (mem_altM_blocks _).1 (hadd S T)
    rw [pairRep_u0] at this
    exact this
  have he : ∀ (A : GL (Fin m) K) S,
      ((C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₁₁ -
        S0 false A * (C S).toBlocks₁₁ * (S0 false A)ᵀ ∈ altM K (Fin m)) ∧
      ((C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₂ -
        S0 true A * (C S).toBlocks₂₂ * (S0 true A)ᵀ ∈ altM K (Fin m)) ∧
      (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₁ -
        S0 true A * (C S).toBlocks₂₁ * (S0 false A)ᵀ =
      ((C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₁₂ -
        S0 false A * (C S).toBlocks₁₂ * (S0 true A)ᵀ)ᵀ := by
    intro A S
    have := (mem_altM_blocks _).1 (hequiv A S)
    rw [hlev] at this
    exact this
  -- the bottom grade: `1 + τ` of it vanishes
  let ψ : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K :=
    { toFun := fun S => (C S).toBlocks₂₂ + ((C S).toBlocks₂₂)ᵀ
      map_zero' := add_transpose_eq_zero h0b.2.1
      map_add' := fun S T => by
        have h := add_transpose_eq_zero (ha S T).2.1
        rw [← sub_eq_zero, ← h]
        simp only [Matrix.transpose_sub, Matrix.transpose_add]
        abel }
  have hψ := sym_addHom_dual_zero₂ (by omega) 0 0 _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) ψ
    fun A S => by
      have h := add_transpose_eq_zero (he A S).2.1
      show (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₂ +
        ((C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₂)ᵀ =
          ((glTwistF (F := K) 2 m 0 A)⁻¹)ᵀ * ((C S).toBlocks₂₂ + ((C S).toBlocks₂₂)ᵀ) *
            (((glTwistF (F := K) 2 m 0 A)⁻¹)ᵀ)ᵀ
      rw [← hSt, ← sub_eq_zero, ← h, Matrix.transpose_sub, hT]
      simp only [Matrix.mul_add, Matrix.add_mul]
      abel
  have hsym22 : ∀ S, ((C S).toBlocks₂₂)ᵀ = (C S).toBlocks₂₂ := fun S =>
    (eq_of_add_eq_zero₂ (K := K) (by rw [add_comm]; exact hψ S))
  -- the bottom grade: its diagonal vanishes
  let dd : gammaSq (F := K) m →+ (Fin m → K) :=
    { toFun := fun S i => (C S).toBlocks₂₂ i i
      map_zero' := funext fun i => h0b.2.1.2 i
      map_add' := fun S T => funext fun i => by
        have h := (ha S T).2.1.2 i
        rw [Matrix.sub_apply, Matrix.add_apply, sub_eq_zero] at h
        exact h }
  have hdd := vec_dual_zero (by omega) dd fun i j hij X => by
    funext k
    have h := (he (tvGL hij) X).2.1.2 k
    rw [Matrix.sub_apply, sub_eq_zero, diag_sandwich_sym _ _ (hsym22 X)] at h
    change (C (symConj m (transvection j i 1) X)).toBlocks₂₂ k k = _
    rw [show transvection j i (1 : K) = ((tvGL hij : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)
      from rfl, h, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show S0 true (tvGL hij) = transvection i j 1 from twistDualHom_tvGL_true hij 0,
      transvection_apply_sq hij]
    rfl
  have h22 : ∀ S, (C S).toBlocks₂₂ ∈ altM K (Fin m) := fun S =>
    ⟨hsym22 S, fun i => congrFun (hdd S) i⟩
  -- the middle grade
  let y : gammaSq (F := K) m →+ Matrix (Fin m) (Fin m) K :=
    { toFun := fun S => (C S).toBlocks₁₂ + ((C S).toBlocks₂₁)ᵀ
      map_zero' := by
        show (C 0).toBlocks₁₂ + ((C 0).toBlocks₂₁)ᵀ = 0
        rw [h0b.2.2, Matrix.transpose_transpose, ← two_smul K, CharTwo.two_eq_zero, zero_smul]
      map_add' := fun S T => by
        have h := (ha S T).2.2
        have h' := congrArg Matrix.transpose h
        rw [Matrix.transpose_transpose] at h'
        have hS : (S : Matrix (Fin m) (Fin m) K)ᵀ = S := S.2
        rw [← sub_eq_zero]
        have key : (C (S + T)).toBlocks₁₂ + ((C (S + T)).toBlocks₂₁)ᵀ -
            ((C S).toBlocks₁₂ + ((C S).toBlocks₂₁)ᵀ + ((C T).toBlocks₁₂ + ((C T).toBlocks₂₁)ᵀ)) =
            ((C (S + T)).toBlocks₂₁ - ((C S).toBlocks₂₁ + ((C T).toBlocks₂₁ +
              (C T).toBlocks₂₂ * (S : Matrix (Fin m) (Fin m) K))))ᵀ +
            ((C (S + T)).toBlocks₁₂ - ((C S).toBlocks₁₂ +
              ((C T).toBlocks₁₂ + (S : Matrix (Fin m) (Fin m) K) * (C T).toBlocks₂₂))) +
            ((S : Matrix (Fin m) (Fin m) K) * (C T).toBlocks₂₂ +
              ((C T).toBlocks₂₂ * (S : Matrix (Fin m) (Fin m) K))ᵀ) := by
          simp only [Matrix.transpose_sub, Matrix.transpose_add]
          abel
        rw [key, h', Matrix.transpose_mul, hS, hsym22, ← two_smul K, ← two_smul K,
          CharTwo.two_eq_zero, zero_smul, zero_smul, add_zero] }
  have hy := sym_addHom_dual_zero₂ (by omega) 0 0 _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) y
    fun A S => by
      have h := (he A S).2.2
      have h' := congrArg Matrix.transpose h
      rw [Matrix.transpose_transpose] at h'
      show (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₁₂ +
        ((C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₁)ᵀ =
          glTwistF (F := K) 2 m 0 A * ((C S).toBlocks₁₂ + ((C S).toBlocks₂₁)ᵀ) *
            (((glTwistF (F := K) 2 m 0 A)⁻¹)ᵀ)ᵀ
      rw [← hSt, ← hSf]
      rw [← sub_eq_zero]
      have key : (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₁₂ +
          ((C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₁)ᵀ -
          S0 false A * ((C S).toBlocks₁₂ + ((C S).toBlocks₂₁)ᵀ) * (S0 true A)ᵀ =
          ((C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₂₁ -
            S0 true A * (C S).toBlocks₂₁ * (S0 false A)ᵀ)ᵀ +
          ((C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₁₂ -
            S0 false A * (C S).toBlocks₁₂ * (S0 true A)ᵀ) := by
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        abel
      rw [key, h', ← two_smul K, CharTwo.two_eq_zero, zero_smul]
  have h21 : ∀ S, (C S).toBlocks₂₁ = ((C S).toBlocks₁₂)ᵀ := fun S => by
    have := eq_of_add_eq_zero₂ (K := K)
      (show (C S).toBlocks₁₂ + ((C S).toBlocks₂₁)ᵀ = 0 from hy S)
    rw [this, Matrix.transpose_transpose]
  -- the top grade
  let q : gammaSq (F := K) m →+ (Matrix (Fin m) (Fin m) K ⧸ antiSub (F := K) m) :=
    { toFun := fun S => Submodule.Quotient.mk (C S).toBlocks₁₁
      map_zero' := (Submodule.Quotient.mk_eq_zero _).2 ((mem_antiSub_iff _).2 h0b.1)
      map_add' := fun S T => by
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, mem_antiSub_iff]
        have hS : (S : Matrix (Fin m) (Fin m) K)ᵀ = S := S.2
        have h1 : (S : Matrix (Fin m) (Fin m) K) * (C T).toBlocks₂₁ +
            (C T).toBlocks₁₂ * S ∈ altM K (Fin m) := by
          rw [h21, add_comm]
          convert add_transpose_mem_altM ((C T).toBlocks₁₂ * (S : Matrix (Fin m) (Fin m) K))
            using 2
          rw [Matrix.transpose_mul, hS]
        have h2 : (S : Matrix (Fin m) (Fin m) K) * (C T).toBlocks₂₂ * S ∈ altM K (Fin m) := by
          have := sandwich_mem_altM (S : Matrix (Fin m) (Fin m) K) (h22 T)
          rwa [hS] at this
        convert (altM K (Fin m)).add_mem ((ha S T).1) ((altM K (Fin m)).add_mem h1 h2) using 1
        simp only [Matrix.add_mul]
        abel }
  obtain ⟨κ, hκ⟩ := sym_quot_addHom_eq hm q fun A S => by
    change Submodule.Quotient.mk (C (symConj m (A : Matrix (Fin m) (Fin m) K) S)).toBlocks₁₁ =
      Submodule.Quotient.mk (glTwistF (F := K) 2 m 0 A * (C S).toBlocks₁₁ *
        (glTwistF (F := K) 2 m 0 A)ᵀ)
    rw [Submodule.Quotient.eq, mem_antiSub_iff, ← hSf]
    exact (he A S).1
  have h11 : ∀ S, (C S).toBlocks₁₁ - κ • (S : Matrix (Fin m) (Fin m) K) ∈ altM K (Fin m) :=
    fun S => by
      have := hκ S
      change Submodule.Quotient.mk (C S).toBlocks₁₁ = _ at this
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, mem_antiSub_iff] at this
      exact this
  -- the primitive `κ r`
  have hA1 : ∀ A, S0 false A * (S0 true A)ᵀ = 1 := fun A => by
    rw [hS0]
    simp only
    rw [twistDualHom_false_coe, twistDualHom_true_coe, map_frob_zero, map_frob_zero,
      Matrix.transpose_transpose, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨fromBlocks 0 (κ • 1) 0 0, fun A => ?_, fun S => ?_⟩
  · rw [hlev]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hA1]
  · rw [pairRep_u0, mem_altM_blocks]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁,
      toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero, zero_add, Matrix.smul_mul,
      Matrix.one_mul, Matrix.zero_mul]
    refine ⟨?_, ?_, ?_⟩
    · change (C S).toBlocks₁₁ - (κ • (S : Matrix (Fin m) (Fin m) K) - 0) ∈ altM K (Fin m)
      rw [sub_zero]
      exact h11 S
    · change (C S).toBlocks₂₂ - (0 - 0) ∈ altM K (Fin m)
      rw [sub_self, sub_zero]
      exact h22 S
    · change (C S).toBlocks₂₁ - (0 - 0) = ((C S).toBlocks₁₂ - (κ • 1 - κ • 1))ᵀ
      simp only [sub_self, sub_zero]
      exact h21 S

end Radical

/-! ## `Sp(J0)` and `Sp(J)` -/

section Groups

open GroupIso.Classical.P6Sym

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- **`H^1(Sp(J0), T/A) = 0`** in characteristic `2`, given `hGL` (`family:binary-acyclic`, "For
`Sym²_K V` the same argument leaves only `B ↦ Σ_i B_ii e_i²`; it is the coboundary of
`Σ_i e_i f_i`"), as `sp0_pairRep_h1₂` for cocycles modulo `altM`: Levi normalization
(`levi_quot`), the radical grades (`radical_quot`), and the injectivity of restriction to the
odd-index Siegel parabolic (`P6Sym.affCoboundary_of_restrict` for the quotient representation,
`P6Sym.parP_index_isUnit`). -/
theorem sp0_quot_h1₂ (m : ℕ) (hm : 10 ≤ m)
    (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) :
    H1QuotZero (pairRep (K := K) 2 m 0 0) ⊤ (altM K (Ix m)).toAddSubgroup := by
  intro c _ hc
  have hc0 : ∀ g h, c (g * h) - (c g + pairRep 2 m 0 0 g (c h)) ∈ altM K (Ix m) := hc
  -- normalize on the Levi
  obtain ⟨β, hβ⟩ := levi_quot m (by omega) hGL (fun A => c (lev m A)) fun A B => by
    rw [map_mul]
    exact hc0 _ _
  set c' : sp0 (K := K) m → Matrix (Ix m) (Ix m) K :=
    fun g => c g - (pairRep 2 m 0 0 g β - β) with hc'def
  have hc' : ∀ g h, c' (g * h) - (c' g + pairRep 2 m 0 0 g (c' h)) ∈ altM K (Ix m) := by
    intro g h
    convert hc0 g h using 1
    simp only [hc'def, map_mul, mul_apply_eq_comp, map_sub]
    abel
  have hc'lev : ∀ A, c' (lev m A) ∈ altM K (Ix m) := hβ
  -- the radical
  set C : gammaSq (F := K) m → Matrix (Ix m) (Ix m) K :=
    fun S => c' (uHom m (Multiplicative.ofAdd S)) with hCdef
  have hadd : ∀ S T, C (S + T) - (C S + pairRep 2 m 0 0 (uHom m (Multiplicative.ofAdd S)) (C T)) ∈
      altM K (Ix m) := fun S T => by
    simp only [hCdef, ofAdd_add, map_mul]
    exact hc' _ _
  have hequiv : ∀ (A : GL (Fin m) K) S, C (symConj m (A : Matrix (Fin m) (Fin m) K) S) -
      pairRep 2 m 0 0 (lev m A) (C S) ∈ altM K (Ix m) := by
    intro A S
    have e1 := hc' (lev m A) (uHom m (Multiplicative.ofAdd S))
    have e2 := hc' (uHom m (Multiplicative.ofAdd (symConj m (A : Matrix (Fin m) (Fin m) K) S)))
      (lev m A)
    rw [← lev_mul_uHom] at e2
    have e3 := pairRep_mem_altM m (uHom m (Multiplicative.ofAdd
      (symConj m (A : Matrix (Fin m) (Fin m) K) S))) (hc'lev A)
    convert (altM K (Ix m)).add_mem ((altM K (Ix m)).sub_mem ((altM K (Ix m)).sub_mem e1 e2) e3)
      (hc'lev A) using 1
    simp only [hCdef]
    abel
  obtain ⟨β₀, hβ₀lev, hβ₀⟩ := radical_quot m hm C hadd hequiv
  -- a coboundary modulo `altM` on the parabolic
  have hP : ∀ x ∈ parP m, c' x - (pairRep 2 m 0 0 x β₀ - β₀) ∈ altM K (Ix m) := by
    intro x hx
    obtain ⟨A, S, rfl⟩ := parP_decomp m hx
    have e1 := hc' (lev m A) (uHom m (Multiplicative.ofAdd S))
    have e2 := pairRep_mem_altM m (lev m A) (hβ₀ S)
    convert (altM K (Ix m)).add_mem ((altM K (Ix m)).add_mem e1 (hc'lev A)) e2 using 1
    simp only [hCdef, map_sub, map_mul, mul_apply_eq_comp, hβ₀lev]
    abel
  -- the quotient representation and odd-index restriction
  have hinv : ∀ g, altM K (Ix m) ≤ (altM K (Ix m)).comap (pairRep 2 m 0 0 g) :=
    fun g X hX => pairRep_mem_altM m g hX
  set ρQ := (pairRep (K := K) 2 m 0 0).quotient (altM K (Ix m)) hinv with hρQ
  have hq : ∀ g X, ρQ g (Submodule.Quotient.mk X) = Submodule.Quotient.mk (pairRep 2 m 0 0 g X) :=
    fun _ _ => rfl
  have hcq : AffCocycle ρQ (fun g => Submodule.Quotient.mk (c' g)) := by
    intro g h
    rw [hq, ← Submodule.Quotient.mk_add, Submodule.Quotient.eq]
    exact hc' g h
  obtain ⟨bq, hbq⟩ := affCoboundary_of_restrict ρQ (parP m) (parP_index_isUnit m 2) hcq
    (Submodule.Quotient.mk β₀) fun x hx => by
      rw [hq, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq]
      exact hP x hx
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ bq
  refine ⟨b + β, AddSubgroup.mem_top _, fun g => ?_⟩
  have h := hbq g
  rw [hq, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq] at h
  change c g - (pairRep 2 m 0 0 g (b + β) - (b + β)) ∈ altM K (Ix m)
  convert h using 1
  simp only [hc'def, map_add]
  abel

/-- Transport of `H^1(G, W/P) = 0` along a group isomorphism and an equivariant additive isomorphism
carrying `P` onto `P'`. -/
theorem h1QuotZero_of_equiv {k k' G G' W W' : Type*} [CommRing k] [CommRing k'] [Group G]
    [Group G'] [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k' W']
    (ρ : Representation k G W) (ρ' : Representation k' G' W') (φ : G ≃* G') (e : W ≃+ W')
    (he : ∀ g x, e (ρ g x) = ρ' (φ g) (e x)) (P : AddSubgroup W) (P' : AddSubgroup W')
    (hP : ∀ x, x ∈ P ↔ e x ∈ P') (h : H1QuotZero ρ' ⊤ P') : H1QuotZero ρ ⊤ P := by
  intro c _ hc
  obtain ⟨b, -, hb⟩ := h (fun g' => e (c (φ.symm g'))) (fun _ => AddSubgroup.mem_top _)
    fun g' h' => by
      have := (hP _).1 (hc (φ.symm g') (φ.symm h'))
      rwa [map_sub, map_add, he, MulEquiv.apply_symm_apply, ← map_mul] at this
  refine ⟨e.symm b, AddSubgroup.mem_top _, fun g => ?_⟩
  rw [hP, map_sub, map_sub, he, e.apply_symm_apply]
  have := hb (φ g)
  rwa [MulEquiv.symm_apply_apply] at this

/-- **`H^1(Sp(J), T/A) = 0`** in characteristic `2`, given `hGL` (`family:binary-acyclic`): transport
`sp0_quot_h1₂` along a symplectic basis (`P6Sym.exists_sympl_change`, `P6Sym.spEquiv`) and
`X ↦ Q⁻¹ X Q⁻ᵀ`, which carries `A = altSub` onto `altM` (`mem_altSub_iff`,
`sandwich_mem_altM`). -/
theorem spG_quot_h1₂ {m : ℕ} (hm : 10 ≤ m) (J : Matrix (Fin (2 * m)) (Fin (2 * m)) K)
    (hV : (ClForm.symplectic J).Valid)
    (hGL : ∀ c : Component, 1 ≤ c.length → c.length ≤ 2 →
      H1Zero (glTensorRep (K := K) (F := K) 2 m [c])) :
    H1QuotZero (sqRep (spG J)) ⊤ (altSub (K := K) (n := 2 * m)).toAddSubgroup := by
  obtain ⟨hJt, hJd, hJu⟩ := hV
  obtain ⟨m', Q, Q', hmn, hQQ', hQ'Q, hQJ⟩ := exists_sympl_change J hJt hJd hJu
  obtain rfl : m' = m := by omega
  let E : Matrix (Fin (2 * m')) (Fin (2 * m')) K ≃+ Matrix (Ix m') (Ix m') K :=
    { toFun := fun X => Q' * X * Q'ᵀ
      invFun := fun Y => Q * Y * Qᵀ
      left_inv := fun X => by
        simp only [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hQQ', Matrix.transpose_one, Matrix.mul_one]
      right_inv := fun Y => by
        simp only [← Matrix.mul_assoc, hQ'Q, Matrix.one_mul]
        rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hQ'Q, Matrix.transpose_one, Matrix.mul_one]
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul] }
  refine h1QuotZero_of_equiv _ _ (spEquiv J Q Q' hQQ' hQ'Q hQJ) E (fun g X => ?_) _ _
    (fun X => ?_) (sp0_quot_h1₂ m' hm hGL)
  · change Q' * (((g : GL (Fin (2 * m')) K) : Matrix (Fin (2 * m')) (Fin (2 * m')) K) * X *
        ((g : GL (Fin (2 * m')) K) : Matrix (Fin (2 * m')) (Fin (2 * m')) K)ᵀ) * Q'ᵀ =
      pairRep 2 m' 0 0 (spEquiv J Q Q' hQQ' hQ'Q hQJ g) (Q' * X * Q'ᵀ)
    rw [pairRep_apply, map_frob_zero, spEquiv_coe]
    set G := ((g : GL (Fin (2 * m')) K) : Matrix (Fin (2 * m')) (Fin (2 * m')) K)
    calc Q' * (G * X * Gᵀ) * Q'ᵀ = Q' * G * (Q * Q') * X * (Q * Q')ᵀ * Gᵀ * Q'ᵀ := by
          rw [hQQ', Matrix.transpose_one]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  · change X ∈ (altSub : Submodule K _) ↔ Q' * X * Q'ᵀ ∈ altM K (Ix m')
    rw [mem_altSub_iff]
    refine ⟨fun h => sandwich_mem_altM Q' h, fun h => ?_⟩
    have := sandwich_mem_altM Q h
    rwa [show Q * (Q' * X * Q'ᵀ) * Qᵀ = X by
      simp only [← Matrix.mul_assoc, hQQ', Matrix.one_mul]
      rw [Matrix.mul_assoc, ← Matrix.transpose_mul, hQQ', Matrix.transpose_one,
        Matrix.mul_one]] at this

end Groups

end GroupIso.Classical.P6bC2BA
