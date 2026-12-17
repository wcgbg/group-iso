import GroupIso.Classical.Alg.Cogen.PowModelOK
import GroupIso.Classical.Alg.Cogen.PowModels
import GroupIso.Classical.Alg.Cogen.Odd

/-!
# The specification apart from `ι` passes to powers

`family:cogenerator` embeds `Q` into a power `C^s` of the cogenerator, so
step 2 of `family:representation-reduction` (`reprRed_embed_alg`) needs every power `powOut s o`
of the output `o` of step 1 to satisfy the specification apart from `ι`. This file proves that
this follows from the specification for `o` itself (`specCore_powOut`): every clause of
`ReprRedInst.CoreClauses` passes to the block-diagonal powers. The kernel presentation of the
power consists of the block copies of the summands of `o` (`kerSum_pow`, `kerSum_range_pow`).
-/

namespace GroupIso.Classical.W3Cogen

open Matrix GroupIso.Classical GroupIso.Classical.Alg

/-! ### Lists of blocks of equal length -/

section FlatMap

variable {α : Type*}

theorem length_flatMap_range (f : ℕ → List α) (L : ℕ) (hf : ∀ i, (f i).length = L) (s : ℕ) :
    ((List.range s).flatMap f).length = s * L := by
  induction s with
  | zero => simp
  | succ s ih => simp [List.range_succ, ih, hf, Nat.succ_mul]

theorem getElem_flatMap_range (f : ℕ → List α) (L : ℕ) (hf : ∀ i, (f i).length = L) (s k j : ℕ)
    (hk : k < s) (hj : j < L) (h : j + L * k < ((List.range s).flatMap f).length) :
    ((List.range s).flatMap f)[j + L * k] = (f k)[j]'(by rw [hf]; exact hj) := by
  induction s with
  | zero => exact absurd hk (Nat.not_lt_zero _)
  | succ s ih =>
    have e : (List.range (s + 1)).flatMap f = (List.range s).flatMap f ++ f s := by
      simp [List.range_succ]
    simp only [e] at h ⊢
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
    · have h' : j + L * k < ((List.range s).flatMap f).length := by
        rw [length_flatMap_range f L hf]
        calc j + L * k < L + L * k := Nat.add_lt_add_right hj _
          _ = L * (k + 1) := by ring
          _ ≤ L * s := Nat.mul_le_mul_left _ hk
          _ = s * L := Nat.mul_comm _ _
      rw [List.getElem_append_left h']
      exact ih hk h'
    · rw [List.getElem_append_right (by
        rw [length_flatMap_range f L hf, Nat.mul_comm]; exact Nat.le_add_left _ _)]
      congr 1
      rw [length_flatMap_range f L hf, Nat.mul_comm]
      simp

end FlatMap

variable (I : ReprRedInst)

/-! ### The kernel presentation as one map -/

section KerSum

/-- `xs ↦ Σ_e kerEmb e (xs e)`, the map from the listed degree-one summands into `I`. -/
noncomputable def kerSum (n : ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) :
    (∀ e : Fin ker.length, Fin (I.kerDim ker[e]) → ZMod I.p) →+ (Fin n → ZMod I.p) where
  toFun xs := ∑ e, I.kerEmb n ker[e] (xs e)
  map_zero' := by simp
  map_add' xs ys := by simp [Finset.sum_add_distrib]

theorem kerSum_apply (n : ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat))
    (xs : ∀ e : Fin ker.length, Fin (I.kerDim ker[e]) → ZMod I.p) :
    kerSum I n ker xs = ∑ e, I.kerEmb n ker[e] (xs e) := rfl

theorem kerSum_range (n : ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat)) :
    (kerSum I n ker).range = ⨆ e ∈ ker, (I.kerEmb n e).range := by
  refine le_antisymm ?_ (iSup₂_le fun e he => ?_)
  · rintro _ ⟨xs, rfl⟩
    rw [kerSum_apply]
    refine AddSubgroup.sum_mem _ fun e _ => ?_
    exact AddSubgroup.mem_iSup_of_mem ker[e] (AddSubgroup.mem_iSup_of_mem (List.getElem_mem _)
      ⟨xs e, rfl⟩)
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
    rintro _ ⟨x, rfl⟩
    refine ⟨Pi.single ⟨i, hi⟩ x, ?_⟩
    rw [kerSum_apply, Finset.sum_eq_single ⟨i, hi⟩ (fun e _ he => by
      rw [Pi.single_eq_of_ne he, map_zero]) (by simp), Pi.single_eq_same]
    rfl

theorem exists_kerSum_iff (n : ℕ) (ker : List (Option (ℕ × Bool) × ℕ × FMat))
    (P : AddSubgroup (Fin n → ZMod I.p)) (y : Fin n → ZMod I.p) :
    (∃ xs : ∀ e : Fin ker.length, Fin (I.kerDim ker[e]) → ZMod I.p,
      y - ∑ e, I.kerEmb n ker[e] (xs e) ∈ P) ↔ y ∈ (⨆ e ∈ ker, (I.kerEmb n e).range) ⊔ P := by
  rw [← kerSum_range]
  constructor
  · rintro ⟨xs, hxs⟩
    have : y = kerSum I n ker xs + (y - ∑ e, I.kerEmb n ker[e] (xs e)) := by
      rw [kerSum_apply]; abel
    rw [this]
    exact AddSubgroup.add_mem_sup ⟨xs, rfl⟩ hxs
  · intro hy
    obtain ⟨_, ⟨xs, rfl⟩, b, hb, hab⟩ := AddSubgroup.mem_sup.1 hy
    refine ⟨xs, ?_⟩
    rw [← hab, ← kerSum_apply, add_sub_cancel_left]
    exact hb

end KerSum

/-! ### The kernel presentation of a power -/

section KerPow

variable (s n : ℕ)

/-- The copy of a kernel summand in block `i`. -/
def gKer (i : ℕ) (e : Option (ℕ × Bool) × ℕ × FMat) : Option (ℕ × Bool) × ℕ × FMat :=
  (e.1, e.2.1, blockRowsL s n i e.2.2)

theorem kerEmb_gKer (i : ℕ) (hi : i < s) (e : Option (ℕ × Bool) × ℕ × FMat)
    (x : Fin (I.kerDim (gKer s n i e)) → ZMod I.p) :
    I.kerEmb (s * n) (gKer s n i e) x = blkPut s n ⟨i, hi⟩ (I.kerEmb n e x) :=
  decMat_blockRowsL s I.p n (I.kerDim e) ⟨i, hi⟩ e.2.2 x

theorem kerEmb_gKer_fin (i : Fin s) (e : Option (ℕ × Bool) × ℕ × FMat)
    (x : Fin (I.kerDim e) → ZMod I.p) :
    I.kerEmb (s * n) (gKer s n i e) x = blkPut s n i (I.kerEmb n e x) :=
  kerEmb_gKer I s n i i.2 e x

theorem kerEmb_cast (i : ℕ) (hi : i < s) (E e : Option (ℕ × Bool) × ℕ × FMat)
    (hE : E = gKer s n i e) (h : I.kerDim e = I.kerDim E) (w : Fin (I.kerDim E) → ZMod I.p) :
    I.kerEmb (s * n) E w = blkPut s n ⟨i, hi⟩ (I.kerEmb n e fun x => w (Fin.cast h x)) := by
  subst hE
  exact kerEmb_gKer I s n i hi e w

variable (ker : List (Option (ℕ × Bool) × ℕ × FMat))

/-- The kernel presentation of a power. -/
abbrev kerPow : List (Option (ℕ × Bool) × ℕ × FMat) :=
  (List.range s).flatMap fun i => ker.map (gKer s n i)

theorem length_kerPow : (kerPow s n ker).length = s * ker.length :=
  length_flatMap_range _ ker.length (fun _ => List.length_map _) s

/-- The index of the copy `k` of the summand `a`. -/
def kJ (k : Fin s) (a : Fin ker.length) : Fin (kerPow s n ker).length :=
  ⟨a + ker.length * k, by rw [length_kerPow]; exact (finProdFinEquiv (k, a)).2⟩

theorem getElem_kerPow (k : Fin s) (a : Fin ker.length) :
    (kerPow s n ker)[kJ s n ker k a] = gKer s n k ker[a] := by
  exact (getElem_flatMap_range (fun i => ker.map (gKer s n i)) ker.length
    (fun _ => List.length_map _) s k a k.2 a.2 (kJ s n ker k a).2).trans (List.getElem_map _)

theorem kJ_surj (e : Fin (kerPow s n ker).length) : ∃ k a, kJ s n ker k a = e := by
  have he := lt_of_lt_of_eq e.2 (length_kerPow s n ker)
  have hpos : 0 < ker.length := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.mul_zero] at he; exact Nat.not_lt_zero _ he
  refine ⟨⟨e / ker.length, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at he)⟩,
    ⟨e % ker.length, Nat.mod_lt _ hpos⟩, Fin.ext ?_⟩
  exact Nat.mod_add_div _ _

theorem kerDim_kJ (k : Fin s) (a : Fin ker.length) :
    I.kerDim ker[a] = I.kerDim (kerPow s n ker)[kJ s n ker k a] := by
  rw [getElem_kerPow]
  rfl

theorem mem_kerPow {e' : Option (ℕ × Bool) × ℕ × FMat} (h : e' ∈ kerPow s n ker) :
    ∃ i, ∃ _ : i < s, ∃ e ∈ ker, e' = gKer s n i e := by
  obtain ⟨i, hi, he⟩ := List.mem_flatMap.1 h
  obtain ⟨e, he', rfl⟩ := List.mem_map.1 he
  exact ⟨i, List.mem_range.1 hi, e, he', rfl⟩

/-- Block `k` of the kernel map of the power is the kernel map at the copy `k` of the
coefficients. -/
theorem kerSum_pow (xs : ∀ e : Fin (kerPow s n ker).length,
    Fin (I.kerDim (kerPow s n ker)[e]) → ZMod I.p) (k : Fin s) :
    blkGet s n k (kerSum I (s * n) (kerPow s n ker) xs) =
      kerSum I n ker (fun a x => xs (kJ s n ker k a) (Fin.cast (kerDim_kJ I s n ker k a) x)) := by
  rw [kerSum_apply, kerSum_apply]
  set T := fun e' : Fin (kerPow s n ker).length =>
    I.kerEmb (s * n) (kerPow s n ker)[e'] (xs e') with hT
  let eJ : Fin s × Fin ker.length ≃ Fin (kerPow s n ker).length :=
    finProdFinEquiv.trans (finCongr (length_kerPow s n ker).symm)
  have heJ : ∀ x : Fin s × Fin ker.length, kJ s n ker x.1 x.2 = eJ x := fun x =>
    Fin.ext (by simp [eJ, kJ])
  change blkGet s n k (∑ e', T e') = _
  rw [← Fintype.sum_equiv eJ (fun x => T (kJ s n ker x.1 x.2)) T (fun x => congrArg T (heJ x)),
    Fintype.sum_prod_type, map_sum]
  have hT' : ∀ k' a, T (kJ s n ker k' a) = blkPut s n k' (I.kerEmb n ker[a] fun x =>
      xs (kJ s n ker k' a) (Fin.cast (kerDim_kJ I s n ker k' a) x)) := fun k' a =>
    kerEmb_cast I s n k' k'.2 _ _ (getElem_kerPow s n ker k' a) _ _
  simp only [hT', map_sum, blkGet_blkPut]
  rw [Finset.sum_eq_single k (fun k' _ hk' => Finset.sum_eq_zero fun a _ => by
    simp [Ne.symm hk']) (by simp)]
  simp

theorem kerSum_range_pow :
    (⨆ e ∈ kerPow s n ker, (I.kerEmb (s * n) e).range) =
      (blkPow s n).sub (⨆ e ∈ ker, (I.kerEmb n e).range) := by
  refine le_antisymm (iSup₂_le fun e' he' => ?_) (fun y hy => ?_)
  · obtain ⟨i, hi, e, he, rfl⟩ := mem_kerPow s n ker he'
    rintro _ ⟨x, rfl⟩
    rw [kerEmb_gKer I s n i hi]
    exact PowData.put_mem_sub (P := blkPow s n) ⟨i, hi⟩
      (AddSubgroup.mem_iSup_of_mem e (AddSubgroup.mem_iSup_of_mem he ⟨x, rfl⟩))
  · have hput : ∀ k : Fin s, (⨆ e ∈ ker, (I.kerEmb n e).range) ≤
        (⨆ e ∈ kerPow s n ker, (I.kerEmb (s * n) e).range).comap (blkPut s n k).toAddMonoidHom := by
      intro k
      refine iSup₂_le fun e he => ?_
      rintro _ ⟨x, rfl⟩
      rw [AddSubgroup.mem_comap]
      change blkPut s n k (I.kerEmb n e x) ∈ _
      have hmem : gKer s n k e ∈ kerPow s n ker :=
        List.mem_flatMap.2 ⟨k, List.mem_range.2 k.2, List.mem_map.2 ⟨e, he, rfl⟩⟩
      have hx : I.kerEmb (s * n) (gKer s n k e) x ∈
          ⨆ e ∈ kerPow s n ker, (I.kerEmb (s * n) e).range :=
        AddSubgroup.mem_iSup_of_mem (gKer s n k e)
          (AddSubgroup.mem_iSup_of_mem hmem (AddMonoidHom.mem_range.2 ⟨x, rfl⟩))
      rwa [kerEmb_gKer_fin] at hx
    rw [← sum_blkPut_blkGet s n y]
    exact AddSubgroup.sum_mem _ fun k _ => hput k (PowData.mem_sub.1 hy k)

/-- Independence of the kernel summands passes to the power. -/
theorem kerPow_indep (D : AddSubgroup (Fin n → ZMod I.p))
    (h14 : ∀ xs : ∀ e : Fin ker.length, Fin (I.kerDim ker[e]) → ZMod I.p,
      ∑ e, I.kerEmb n ker[e] (xs e) ∈ D → ∀ e, xs e = 0)
    (xs' : ∀ e : Fin (kerPow s n ker).length, Fin (I.kerDim (kerPow s n ker)[e]) → ZMod I.p)
    (hxs' : ∑ e, I.kerEmb (s * n) (kerPow s n ker)[e] (xs' e) ∈ (blkPow s n).sub D)
    (e' : Fin (kerPow s n ker).length) : xs' e' = 0 := by
  obtain ⟨k, a, rfl⟩ := kJ_surj s n ker e'
  have hk : kerSum I n ker (fun a x => xs' (kJ s n ker k a) (Fin.cast (kerDim_kJ I s n ker k a) x))
      ∈ D := by
    rw [← kerSum_pow]
    exact PowData.mem_sub.1 hxs' k
  have h0 := h14 _ hk a
  funext x
  have := congrFun h0 (Fin.cast (kerDim_kJ I s n ker k a).symm x)
  simpa using this

end KerPow

/-! ### Assembly -/

theorem matMap_blockDiagL_blkPut (s r c : ℕ) (A : FMat) (i : Fin s) (x : Fin c → ZMod I.p) :
    I.matMap (s * r) (s * c) (blockDiagL s r c A) (blkPut s c i x) =
      blkPut s r i (I.matMap r c A x) := by
  rw [matMap_apply, matMap_apply, decMat_blockDiagL, blkMat_mulVec_blkPut]

section KerClauses

variable [Fact I.p.Prime] (s : ℕ) {o : ReprRedOut} (i : ℕ) (hi : i < s)
  (e : Option (ℕ × Bool) × ℕ × FMat)
include hi

theorem kerPow_mapsAdd (ρI : I.grp →* GL (Fin o.modI.dim) (ZMod I.p))
    (hmaps : MapsAdd (I.kerRep e) ⊤ ⊥ (matRepZ ρI) (I.numOf o.modI) (I.denOf o.modI)
      (I.kerEmb o.modI.dim e)) :
    MapsAdd (I.kerRep (gKer s o.modI.dim i e)) ⊤ ⊥ (matRepZ ((blkGL s o.modI.dim).comp ρI))
      ((blkPow s o.modI.dim).sub (I.numOf o.modI)) ((blkPow s o.modI.dim).sub (I.denOf o.modI))
      (I.kerEmb (s * o.modI.dim) (gKer s o.modI.dim i e)) := by
  refine ⟨fun x _ => ?_, fun x hx => ?_, fun g x _ => ?_⟩
  · rw [kerEmb_gKer I s _ i hi]
    exact PowData.put_mem_sub (P := blkPow s o.modI.dim) ⟨i, hi⟩ (hmaps.1 x trivial)
  · rw [AddSubgroup.mem_bot.1 hx, map_zero]
    exact zero_mem _
  · rw [kerEmb_gKer I s _ i hi, kerEmb_gKer I s _ i hi]
    have e1 := PowData.put_rep (blkGL_isRep I s o.modI.dim ρI) g ⟨i, hi⟩ (I.kerEmb o.modI.dim e x)
    rw [blkPow_put, blkPow_put] at e1
    rw [e1, ← map_sub]
    exact PowData.put_mem_sub (P := blkPow s o.modI.dim) ⟨i, hi⟩ (hmaps.2.2 g x trivial)

omit [Fact I.p.Prime] in
theorem kerPow_pi (hpe : ∀ x, I.matMap o.modE.dim o.modI.dim o.pi (I.kerEmb o.modI.dim e x) ∈
      I.denOf o.modE) (x : Fin (I.kerDim (gKer s o.modI.dim i e)) → ZMod I.p) :
    I.matMap (s * o.modE.dim) (s * o.modI.dim) (blockDiagL s o.modE.dim o.modI.dim o.pi)
      (I.kerEmb (s * o.modI.dim) (gKer s o.modI.dim i e) x) ∈
        (blkPow s o.modE.dim).sub (I.denOf o.modE) := by
  rw [kerEmb_gKer I s _ i hi, matMap_blockDiagL_blkPut]
  exact PowData.put_mem_sub (P := blkPow s o.modE.dim) ⟨i, hi⟩ (hpe x)

end KerClauses

theorem powQ_dim (s : ℕ) (Q : QuotPres) : (powQ s Q).dim = s * Q.dim := rfl

theorem blkMat_scalarRect {R : Type*} [CommRing R] (s a b : ℕ) (hab : a = b) :
    blkMat s (scalarRect (1 : R) : Matrix (Fin a) (Fin b) R) = scalarRect 1 := by
  subst hab
  rw [scalarRect_one, blkMat_one, scalarRect_one]

/-- **The specification apart from `ι` passes to powers.** If an answer `o` satisfies the clauses
of `family:representation-reduction` that do not involve `ι`, so does every power `powOut s o`:
block-diagonal actions and maps, the powers of the numerators and denominators, of the target
models (`isoAdd_oddTargetModel_pow`, `isoAdd_binaryTargetModel_pow`, `modelOK_pow`), of `H^1`
vanishing, and the block copies of the kernel presentation. -/
theorem specCore_powOut [Fact I.p.Prime] (o : ReprRedOut) (h : I.SpecCore o) (s : ℕ) :
    I.SpecCore (powOut s o) := by
  obtain ⟨ρI, ρE, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  have hRI := blkGL_isRep I s o.modI.dim ρI
  have hRE := blkGL_isRep I s o.modE.dim ρE
  have hf : ∀ k y, (blkPow s o.modE.dim).get k (I.matMap (s * o.modE.dim) (s * o.modI.dim)
      (blockDiagL s o.modE.dim o.modI.dim o.pi) y) =
      I.matMap o.modE.dim o.modI.dim o.pi ((blkPow s o.modI.dim).get k y) :=
    fun k y => blkGet_matMap I s _ _ _ y k
  refine ⟨(blkGL s o.modI.dim).comp ρI, (blkGL s o.modE.dim).comp ρE, ?_⟩
  dsimp only [ReprRedInst.CoreClauses, powOut, powQ_dim]
  rw [numOf_powQ, denOf_powQ, numOf_powQ, denOf_powQ]
  refine ⟨presRep_powQ I s _ ρI h1, presRep_powQ I s _ ρE h2, PowData.isInv hRI h3,
    PowData.isInv hRI h4, PowData.isInv hRE h5, PowData.isInv hRE h6,
    PowData.sub_mono _ h7, PowData.sub_mono _ h8, PowData.mapsAdd hRI hRE hf h9,
    PowData.h1 hRE h10, ⟨fun Fs Φ hw => ⟨fun hp => ?_, fun hp => ?_⟩,
      modelOK_pow I s o ρE h11.2⟩, fun e' he' => ?_, fun y hy hpy => ?_, fun xs' hxs' e' => ?_⟩
  · obtain ⟨hEI, hpi, Mo, hMo⟩ := (h11.1 Fs Φ hw).1 hp
    obtain ⟨Mo', hMo'⟩ := isoAdd_oddTargetModel_pow s Mo (blkPow s o.modI.dim)
      (ρ' := (matRepZ ((blkGL s o.modI.dim).comp ρI)).comp Φ) (fun g k y => hRI (Φ g) k y) hMo
    refine ⟨by rw [hEI], ?_, Mo', hMo'⟩
    exact (decMat_blockDiagL s I.p _ _ o.pi).trans (hpi ▸ blkMat_scalarRect s _ _
      (congrArg QuotPres.dim hEI))
  · obtain ⟨Mo, hV, hMo⟩ := (h11.1 Fs Φ hw).2 hp
    exact isoAdd_binaryTargetModel_pow s Mo hV (blkPow s o.modE.dim)
      (ρ' := (matRepZ ((blkGL s o.modE.dim).comp ρE)).comp Φ) (fun g k y => hRE (Φ g) k y) hMo
  · obtain ⟨i, hi, e, he, rfl⟩ := mem_kerPow s o.modI.dim o.ker he'
    obtain ⟨hu, hmaps, hpe⟩ := h12 e he
    exact ⟨hu, kerPow_mapsAdd I s i hi e ρI hmaps, kerPow_pi I s i hi e hpe⟩
  · refine (exists_kerSum_iff I (s * o.modI.dim) (kerPow s o.modI.dim o.ker) _ y).2 ?_
    rw [kerSum_range_pow, ← PowData.sub_sup]
    refine PowData.mem_sub.2 fun k => (exists_kerSum_iff I o.modI.dim o.ker _ _).1 ?_
    refine h13 _ (PowData.mem_sub.1 hy k) ?_
    rw [← hf]
    exact PowData.mem_sub.1 hpy k
  · exact kerPow_indep I s o.modI.dim o.ker _ h14 xs' hxs' e'

end GroupIso.Classical.W3Cogen
