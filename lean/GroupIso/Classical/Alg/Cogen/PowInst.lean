import GroupIso.Classical.Alg.Cogen.PowBlock

/-!
# Powers of presented subquotients

The power `powQ s Q` of a presented subquotient (`ReprRed.lean`) in block coordinates: its
numerator and denominator are the powers of those of `Q` (`numOf_powQ`, `denOf_powQ`), and the
block-diagonal representation `blkGL s Q.dim ∘ ρ` agrees with its listed generator matrices when
`ρ` agrees with those of `Q` (`presRep_powQ`). The block-diagonal map of a matrix acts blockwise
(`blkGet_matMap`).
-/

namespace GroupIso.Classical.W3Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg

variable (I : ReprRedInst) (s : ℕ)

theorem numOf_powQ (Q : QuotPres) :
    I.numOf (powQ s Q) = (blkPow s Q.dim).sub (I.numOf Q) :=
  spanVecs_pow s Q.dim Q.A

theorem denOf_powQ (Q : QuotPres) :
    I.denOf (powQ s Q) = (blkPow s Q.dim).sub (I.denOf Q) :=
  spanVecs_pow s Q.dim Q.B

theorem matMap_apply (m n : ℕ) (A : FMat) (v : Fin n → ZMod I.p) :
    I.matMap m n A v = decMat (decFp I.p) m n A *ᵥ v := rfl

theorem blkGet_matMap (r c : ℕ) (A : FMat) (v : Fin (s * c) → ZMod I.p) (k : Fin s) :
    blkGet s r k (I.matMap (s * r) (s * c) (blockDiagL s r c A) v) =
      I.matMap r c A (blkGet s c k v) := by
  rw [matMap_apply, matMap_apply, decMat_blockDiagL, blkGet_mulVec]

theorem matRepZ_apply {G : Type*} [Group G] {n : ℕ} (ρ : G →* GL (Fin n) (ZMod I.p)) (g : G)
    (v : Fin n → ZMod I.p) : matRepZ ρ g v = (ρ g : Matrix (Fin n) (Fin n) (ZMod I.p)) *ᵥ v :=
  rfl

/-- The block-diagonal representation acts blockwise. -/
theorem blkGL_isRep {G : Type*} [Group G] (n : ℕ) (ρ : G →* GL (Fin n) (ZMod I.p)) :
    (blkPow s n).IsRep (matRepZ ρ) (matRepZ ((blkGL s n).comp ρ)) := by
  intro g k v
  rw [blkPow_get, blkPow_get, matRepZ_apply, matRepZ_apply, MonoidHom.comp_apply, blkGL_val,
    blkGet_mulVec]

theorem decMat_nil (p m n : ℕ) : decMat (decFp p) m n ([] : FMat) = 0 := by
  ext i j
  simp [decMat, decFp_nil]

/-- The listed generator matrices of `powQ s Q` are the block-diagonal ones. -/
theorem decMat_powQ_act (Q : QuotPres) (j : ℕ) :
    decMat (decFp I.p) (s * Q.dim) (s * Q.dim) ((powQ s Q).act.getD j []) =
      blkMat s (decMat (decFp I.p) Q.dim Q.dim (Q.act.getD j [])) := by
  rw [← decMat_blockDiagL]
  by_cases hj : j < Q.act.length
  · simp only [powQ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
  · have h1 : (powQ s Q).act.getD j [] = [] := by
      simp only [powQ, List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_none (by omega)]
      rfl
    have h2 : Q.act.getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    rw [h1, h2, decMat_nil, decMat_blockDiagL, decMat_nil]
    ext x y
    simp [blkMat]

/-- `blkGL s Q.dim ∘ ρ` acts on `powQ s Q` by the listed generator matrices. -/
theorem presRep_powQ (Q : QuotPres) (ρ : I.grp →* GL (Fin Q.dim) (ZMod I.p))
    (h : I.PresRep Q ρ) : I.PresRep (powQ s Q) ((blkGL s Q.dim).comp ρ) := by
  intro j g hg hj
  change ((blkGL s Q.dim (ρ g) : GL _ _) : Matrix (Fin (s * Q.dim)) (Fin (s * Q.dim)) (ZMod I.p)) =
    decMat (decFp I.p) (s * Q.dim) (s * Q.dim) ((powQ s Q).act.getD j [])
  rw [blkGL_val, h j g hg hj]
  exact (decMat_powQ_act I s Q j).symm

end GroupIso.Classical.W3Cogen
