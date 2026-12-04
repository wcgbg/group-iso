import GroupIso.ThreeTensor.Alg3.PairingDecode
import GroupIso.MTC.Instances

/-!
# Transport modulo pairing insertions: the presented prime field

`tensor:three-tensor` works over the presented field `F_p[X]/(X)` (`FieldPres.prime p`), whose
elements decode through `AdjoinRoot.of` (`GroupIso.MTC.primePres_dec`). This file transfers
matrices, arrays and the group `GL × GL × GL` from `ZMod p` to it along the injective ring map
`ιp` (`gamMap`, `gamMap_smul`).
-/

namespace GroupIso.ThreeTensor.Alg3

open Matrix

variable {p : ℕ}

/-- The presented prime field `F_p[X]/(X)`. -/
abbrev KP (p : ℕ) : Type := (FieldPres.prime p).K

/-- The embedding `F_p → F_p[X]/(X)`. -/
noncomputable abbrev ιp (p : ℕ) : ZMod p →+* KP p := AdjoinRoot.of (FieldPres.prime p).toPoly

theorem ιp_injective : Function.Injective (ιp p) := by
  refine Function.LeftInverse.injective (g := MTC.toFp p) fun a => ?_
  show MTC.toFp p (AdjoinRoot.of _ a) = a
  rw [MTC.toFp, AdjoinRoot.lift_of, RingHom.id_apply]

theorem dec_prime (e : FElt) : (FieldPres.prime p).dec e = ιp p (decFp p e) :=
  MTC.primePres_dec p e

theorem decMat_prime (n m : ℕ) (A : FMat) :
    decMat (FieldPres.prime p).dec n m A = (decMat (decFp p) n m A).map (ιp p) := by
  ext i j; simp [decMat, dec_prime]

theorem decArr3_prime (n₀ n₁ n₂ : ℕ) (A : List (List FVec)) :
    decArr3 (FieldPres.prime p).dec n₀ n₁ n₂ A =
      fun i j k => ιp p (decArr3 (decFp p) n₀ n₁ n₂ A i j k) := by
  funext i j k; simp [decArr3, dec_prime]

/-- The map `GL(n) × GL(m) × GL(l)` over `F_p` to the same over the presented field. -/
noncomputable def gamMap (n₀ n₁ n₂ : ℕ) : Gam (ZMod p) n₀ n₁ n₂ →* Gam (KP p) n₀ n₁ n₂ :=
  (Units.map (RingHom.mapMatrix (ιp p)).toMonoidHom).prodMap
    ((Units.map (RingHom.mapMatrix (ιp p)).toMonoidHom).prodMap
      (Units.map (RingHom.mapMatrix (ιp p)).toMonoidHom))

theorem gamMap_val (n₀ n₁ n₂ : ℕ) (g : Gam (ZMod p) n₀ n₁ n₂) :
    (gamMap n₀ n₁ n₂ g).1.val = g.1.val.map (ιp p) ∧
      (gamMap n₀ n₁ n₂ g).2.1.val = g.2.1.val.map (ιp p) ∧
      (gamMap n₀ n₁ n₂ g).2.2.val = g.2.2.val.map (ιp p) :=
  ⟨rfl, rfl, rfl⟩

theorem map_ιp_injective {n m : ℕ} :
    Function.Injective fun A : Matrix (Fin n) (Fin m) (ZMod p) => A.map (ιp p) := by
  intro A B h
  ext i j
  exact ιp_injective (congrFun (congrFun h i) j)

theorem gamMap_injective (n₀ n₁ n₂ : ℕ) : Function.Injective (gamMap (p := p) n₀ n₁ n₂) := by
  intro g g' h
  obtain ⟨h1, h2, h3⟩ := gamMap_val n₀ n₁ n₂ g
  obtain ⟨h1', h2', h3'⟩ := gamMap_val n₀ n₁ n₂ g'
  refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) (Units.ext ?_))
  · apply map_ιp_injective; show g.1.val.map (ιp p) = g'.1.val.map (ιp p); rw [← h1, ← h1', h]
  · apply map_ιp_injective; show g.2.1.val.map (ιp p) = g'.2.1.val.map (ιp p); rw [← h2, ← h2', h]
  · apply map_ιp_injective; show g.2.2.val.map (ιp p) = g'.2.2.val.map (ιp p); rw [← h3, ← h3', h]

theorem tensorAct_map {l m n : ℕ} (A₀ : Matrix (Fin l) (Fin l) (ZMod p))
    (A₁ : Matrix (Fin m) (Fin m) (ZMod p)) (A₂ : Matrix (Fin n) (Fin n) (ZMod p))
    (B : Arr3 (ZMod p) l m n) :
    tensorAct (A₀.map (ιp p)) (A₁.map (ιp p)) (A₂.map (ιp p)) (fun i j k => ιp p (B i j k)) =
      fun i j k => ιp p (tensorAct A₀ A₁ A₂ B i j k) := by
  funext i j k
  simp [tensorAct, map_sum, map_mul]

/-- **The action commutes with the transfer.** -/
theorem gamMap_smul (n₀ n₁ n₂ : ℕ) (g : Gam (ZMod p) n₀ n₁ n₂) (B : Arr3 (ZMod p) n₀ n₁ n₂) :
    gamMap n₀ n₁ n₂ g • (fun i j k => ιp p (B i j k)) = fun i j k => ιp p ((g • B) i j k) := by
  show tensorAct _ _ _ _ = _
  obtain ⟨h1, h2, h3⟩ := gamMap_val n₀ n₁ n₂ g
  rw [h1, h2, h3, tensorAct_map]
  rfl

theorem arr_map_injective {l m n : ℕ} :
    Function.Injective fun B : Arr3 (ZMod p) l m n => fun i j k => ιp p (B i j k) := by
  intro B B' h
  funext i j k
  exact ιp_injective (congrFun (congrFun (congrFun h i) j) k)

end GroupIso.ThreeTensor.Alg3
