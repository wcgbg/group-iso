import GroupIso.MatrixGroup.AltDom.ActValid

/-!
# `thm:alternating-dominant-actions`, item 2: auxiliary facts for the block data

`thm:alternating-dominant-actions`.

* `realGens_getD_lift`, `realGens_getD_gen`: the positions of the matrices of the lifts of a
  block and of the generators from it in `realGens`.
* `getD_take_drop`: values read off a sublist.
* `deletedPresentation_transport`: a presentation in block coordinates gives a presentation of
  the block (`thm:alternating-dominant-actions`).
* `tensLin_ambMat`: the listed `ε_s` is the transported `ε_r`.
* `card_mrange_le`: a homomorphism trivial on `S` has image of order at most `[P : S]`.
* `isAltLocal_of_sameOrbit`: blocks of one orbit are alternating together.
* `phi_mem_Sg`: the local component of `r` maps into the group `S` of the realisation instance.
-/

namespace GroupIso.W4AltDom

open GroupIso.GroupIsoSec.ModAlg GroupIso.MatrixGroup GroupIso.MatrixGroup.W3Local
open LCLinks (IsLift)
open Matrix

/-! ### Lists -/

theorem getD_append_mid {α : Type*} (A C B : List α) (d : α) {i : ℕ} (hi : i < C.length) :
    (A ++ C ++ B).getD (A.length + i) d = C.getD i d := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hi,
    List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem getD_take_drop {α β : Type*} (l : List α) (f : α → β) (d : β) (off n j : ℕ)
    (hj : j < n) : (((l.drop off).take n).map f).getD j d = (l.map f).getD (off + j) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_take, hj, ↓reduceIte,
    List.getElem?_drop]

section Gens

variable (ba : LargeCompInst × ℕ → LC.BlockOut) (tr : PermGrp × ℕ × ℕ → TransOut × SLP)
  (J : AltDomInst)

theorem realGens_split {r s : ℕ} (hs : s < FlagOut.t J.base.flag) :
    ∃ B, realGens ba tr J r =
      ((List.range s).map (chunk ba tr J r)).flatten ++ chunk ba tr J r s ++ B := by
  unfold realGens
  obtain ⟨k, hk⟩ : ∃ k, FlagOut.t J.base.flag = (s + 1) + k := ⟨_, (Nat.add_sub_of_le hs).symm⟩
  rw [hk, List.range_add, List.range_succ, List.map_append, List.map_append, List.flatten_append,
    List.flatten_append]
  exact ⟨(((List.range k).map (fun x => s + 1 + x)).map (chunk ba tr J r)).flatten, by simp⟩

/-- The position of the matrix of the `j`-th lift of block `s` in `realGens r`. -/
theorem realGens_getD_lift {r s j : ℕ} (hs : s < FlagOut.t J.base.flag)
    (hrs : sameOrb tr J r s = true) (hj : j < (ba (J.base, s)).2.1.length) :
    chunkOff ba tr J r s + j < (realGens ba tr J r).length ∧
    (realGens ba tr J r).getD (chunkOff ba tr J r s + j) [] =
      blkMat2 J.base.base.p J.base.base.d (basOfR tr J r s) (basOfR tr J r s)
        (lSpanL J.base.flag s) ((ba (J.base, s)).2.1[j]) := by
  obtain ⟨B, hB⟩ := realGens_split ba tr J hs (r := r)
  have hc : chunk ba tr J r s = (ba (J.base, s)).2.1.map (fun M => blkMat2 J.base.base.p
      J.base.base.d (basOfR tr J r s) (basOfR tr J r s) (lSpanL J.base.flag s) M) ++
      J.base.base.gens.map (fun M => blkMat2 J.base.base.p J.base.base.d (basOfR tr J r s)
        (basOfR tr J r (imgB J M s)) (lSpanL J.base.flag (imgB J M s)) M) := by
    unfold chunk; simp only [hrs, ↓reduceIte]
  have hlt : j < (chunk ba tr J r s).length := by rw [hc]; simp; omega
  refine ⟨?_, ?_⟩
  · rw [hB]; simp only [List.length_append, chunkOff]; omega
  · rw [hB, chunkOff, getD_append_mid _ _ _ _ hlt, hc,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left (by simpa using hj)]
    simp

/-- The position of the matrix of the generator `j` from block `s` in `realGens r`. -/
theorem realGens_getD_gen {r s j : ℕ} (hs : s < FlagOut.t J.base.flag)
    (hrs : sameOrb tr J r s = true) (hj : j < J.base.base.gens.length) :
    cIdx ba tr J r s j < (realGens ba tr J r).length ∧
    (realGens ba tr J r).getD (cIdx ba tr J r s j) [] =
      blkMat2 J.base.base.p J.base.base.d (basOfR tr J r s)
        (basOfR tr J r (imgB J J.base.base.gens[j] s))
        (lSpanL J.base.flag (imgB J J.base.base.gens[j] s)) J.base.base.gens[j] := by
  obtain ⟨B, hB⟩ := realGens_split ba tr J hs (r := r)
  have hc : chunk ba tr J r s = (ba (J.base, s)).2.1.map (fun M => blkMat2 J.base.base.p
      J.base.base.d (basOfR tr J r s) (basOfR tr J r s) (lSpanL J.base.flag s) M) ++
      J.base.base.gens.map (fun M => blkMat2 J.base.base.p J.base.base.d (basOfR tr J r s)
        (basOfR tr J r (imgB J M s)) (lSpanL J.base.flag (imgB J M s)) M) := by
    unfold chunk; simp only [hrs, ↓reduceIte]
  have hlt : (ba (J.base, s)).2.1.length + j < (chunk ba tr J r s).length := by
    rw [hc]; simp; omega
  refine ⟨?_, ?_⟩
  · rw [hB]; simp only [List.length_append, cIdx, chunkOff]; omega
  · rw [hB, cIdx, chunkOff, Nat.add_assoc, getD_append_mid _ _ _ _ hlt, hc,
      List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by simp)]
    simp

end Gens

/-! ### Transport of presentations -/

section Transport

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

/-- **A presentation in block coordinates is a presentation of the block** (`thm:alternating-dominant-actions`): if `ε : A → F_p^n` presents `F_p^n` under `P`, `bas` is a basis of `U` modulo `L` and
`ψ : St → P` lists the action of `St` on `U/L` in these coordinates, then `lift ∘ ε` presents
`U/L` under `St` through `π ∘ ψ`, `μ ∘ ψ`. -/
theorem deletedPresentation_transport {L U : Submodule (ZMod p) (Vec p d)} {n : ℕ}
    {bas : Fin n → Vec p d} (hb : LC.BasOK L U bas) {P : Subgroup (GLin (ZMod p) (Vec p n))}
    {a m : ℕ} {E : Tens p a m →ₗ[ZMod p] Vec p n} {π : P →* Equiv.Perm (Fin a)}
    {μ : P →* Matrix (Fin m) (Fin m) (ZMod p)} (hD : DeletedPresentation ⊥ ⊤ P a m E π μ)
    {St : Subgroup (GLin (ZMod p) (Vec p d))} (ψ : St →* P)
    (hψ : ∀ (q : St) y, ((q : GLin (ZMod p) (Vec p d)) : Vec p d →ₗ[ZMod p] Vec p d)
      (LC.liftL bas y) - LC.liftL bas ((((ψ q : P) : GLin (ZMod p) (Vec p n)) :
        Vec p n →ₗ[ZMod p] Vec p n) y) ∈ L)
    {ε : Tens p a m →ₗ[ZMod p] Vec p d} (hε : ∀ Y, ε Y = LC.liftL bas (E Y)) :
    DeletedPresentation L U St a m ε (π.comp ψ) (μ.comp ψ) := by
  refine ⟨fun Y _ => by rw [hε]; exact hb.liftL_mem _, fun u hu => ?_, fun Y hY => ?_,
    fun q Y hY => ?_⟩
  · obtain ⟨y, hy⟩ := hb.exists_coord hu
    obtain ⟨Y, hY, hYy⟩ := hD.onto y Submodule.mem_top
    rw [Submodule.mem_bot, sub_eq_zero] at hYy
    exact ⟨Y, hY, by rw [hε, ← hYy]; exact hy⟩
  · rw [hε, ← hD.ker Y hY, Submodule.mem_bot]
    constructor
    · intro h; exact hb.indep _ h
    · intro h; rw [h, map_zero]; exact L.zero_mem
  · have h1 := hψ q (E Y)
    have h2 := hD.equiv (ψ q) Y hY
    rw [Submodule.mem_bot, sub_eq_zero] at h2
    rw [hε, hε]
    simp only [MonoidHom.coe_comp, Function.comp_apply]
    rw [← h2]
    exact h1

end Transport

/-! ### The listed presentation -/

section Amb

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

/-- **The listed `ε_s`** is the representative's `ε_r` followed by the transported lift. -/
theorem tensLin_ambMat {a m n : ℕ} {bas : List FVec} (hbas : bas.length = n) (E : FMat)
    (Y : Tens p a m) :
    tensLin p d a m (ambMat p d bas n (a * m) E) Y =
      LC.liftL (bv p d n bas) (tensLin p n a m E Y) := by
  funext i
  simp only [tensLin, LinearMap.coe_mk, AddHom.coe_mk, LC.liftL_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have hentry : ∀ q : Fin (a * m), decMat (decFp p) d (a * m) (ambMat p d bas n (a * m) E) i q =
      ∑ k : Fin n, decMat (decFp p) n (a * m) E k q * bv p d n bas k i := by
    intro q
    have h1 : decMat (decFp p) d (a * m) (ambMat p d bas n (a * m) E) i q =
        decVec (decFp p) d (combo p d ((List.range n).map fun k => [velt (E.getD k []) q]) bas) i := by
      simp only [decMat, ambMat, colsMatR]
      rw [FqLA.getD_map_range _ _ _ i.2, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
        List.getElem_map, List.getElem_range]
      rfl
    rw [h1, combo_dec]
    subst hbas
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · simp only [decVec, decMat, decFp]
      rw [FqLA.getD_map_range _ _ _ k.2]
      rfl
    · simp [bv]
  simp_rw [hentry, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun q _ => by ring

end Amb

/-! ### Orders of images -/

/-- A homomorphism trivial on `S ≤ P` has image of order at most `[P : S]`. -/
theorem card_mrange_le {P : Type*} [Group P] [Finite P] {R : Type*} [Monoid R]
    (μ : P →* R) (S : Subgroup P) (hS : ∀ s ∈ S, μ s = 1) :
    Nat.card (MonoidHom.mrange μ) ≤ S.index := by
  classical
  have hle : S ≤ μ.toHomUnits.ker := fun s hs => by
    rw [MonoidHom.mem_ker]; exact Units.ext (by simpa using hS s hs)
  let e : μ.toHomUnits.range → MonoidHom.mrange μ := fun x =>
    ⟨((x : Rˣ) : R), by obtain ⟨g, hg⟩ := x.2; exact ⟨g, by rw [← hg]; rfl⟩⟩
  have he : Function.Surjective e := by
    rintro ⟨_, g, rfl⟩
    exact ⟨⟨μ.toHomUnits g, g, rfl⟩, rfl⟩
  have : Finite μ.toHomUnits.range := Finite.of_surjective _ μ.toHomUnits.rangeRestrict_surjective
  calc Nat.card (MonoidHom.mrange μ) ≤ Nat.card μ.toHomUnits.range :=
        Nat.card_le_card_of_surjective e he
    _ = μ.toHomUnits.ker.index := (Subgroup.index_ker _).symm
    _ ≤ S.index := Subgroup.index_antitone hle

end GroupIso.W4AltDom
