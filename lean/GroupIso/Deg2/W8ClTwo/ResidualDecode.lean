import GroupIso.Deg2.W8ClTwo.ResidualAlg
import GroupIso.Deg2.W5Cl.FixedFinal

/-!
# The additive residual equations of one branch: decoding the lists

The lists of `W8ClTwo/ResidualAlg.lean` against the group `∏_i GL(V_i)`:

* `wB_bound`: for a valid instance the `p^w` vectors of `W⁺` number at most `p · budget²`;
* `ιW hb`: the faithful action of `∏_i GL(V_i)` on the numbered vectors of `W⁺`
  (`ιW_injective`), listed by `permOfL` (`permOfL_rep`) and read back by `matOfPermK`
  (`matOfPermK_decode`) and `W5Cl.prL` (`prL_Γw`);
* `tupMulL_rep`: products of tuples; `mulM_rep`, `powPermL_rep`, `prodLiftsL_rep`: products and
  powers of listed permutations.
-/

namespace GroupIso.W8ClTwo

open Matrix GroupIso.Classical GroupIso.Deg2 GroupIso.Deg2.Cl GroupIso.Deg2.W3Cl GroupIso.W5Cl
  GroupIso.Deg2.R4b GroupIso.GroupIsoSec GroupIso.GroupIsoSec.ModAlg Deg2.Alg Deg2.Alg2.FpA

noncomputable section

/-! ### Products of listed permutations -/

section Perm

variable {m : ℕ}

theorem mulM_rep {σl τl : List ℕ} {σ τ : Equiv.Perm (Fin m)} (hσ : PermRep m σl σ)
    (hτ : PermRep m τl τ) : PermRep m (mulM m σl τl) (σ * τ) := by
  have h := permRep_permMulL hσ hτ
  refine ⟨by simp [mulM, h.1], fun i => ?_⟩
  have hi : (i : ℕ) < (permMulL m σl τl).length := by rw [h.1]; exact i.2
  rw [mulM, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hi, h.2 i]
  exact Nat.mod_eq_of_lt ((σ * τ) i).2

theorem range_rep : PermRep m (List.range m) 1 :=
  ⟨by simp, fun i => by rw [List.getD_eq_getElem _ _ (by simp), List.getElem_range]; rfl⟩

theorem powPermL_rep {σl : List ℕ} {σ : Equiv.Perm (Fin m)} (hσ : PermRep m σl σ) (k : ℕ) :
    PermRep m (powPermL m σl k) (σ ^ k) := by
  induction k with
  | zero => exact range_rep
  | succ k ih =>
    rw [powPermL, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
    exact mulM_rep ih hσ

/-- The product `Π_{i < n} σ_i^{c_i}` in a group, in the order of `prodLiftsL`. -/
def prodLifts {G : Type*} [Group G] (σs : List G) (c : FVec) (n : ℕ) : G :=
  (List.range n).foldl (fun acc i => acc * σs.getD i 1 ^ vel c i) 1

theorem prodLifts_succ {G : Type*} [Group G] (σs : List G) (c : FVec) (n : ℕ) :
    prodLifts σs c (n + 1) = prodLifts σs c n * σs.getD n 1 ^ vel c n := by
  rw [prodLifts, prodLifts, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem map_prodLifts {G H : Type*} [Group G] [Group H] (f : G →* H) (σs : List G) (c : FVec)
    (n : ℕ) : f (prodLifts σs c n) = prodLifts (σs.map f) c n := by
  induction n with
  | zero => simp [prodLifts]
  | succ n ih =>
    rw [prodLifts_succ, prodLifts_succ, map_mul, map_pow, ih]
    congr 2
    by_cases hn : n < σs.length
    · rw [List.getD_eq_getElem _ _ hn, List.getD_eq_getElem _ _ (by simpa using hn),
        List.getElem_map]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simpa using hn),
        map_one]

theorem prodLiftsL_rep {hs : List (List ℕ)} {σs : List (Equiv.Perm (Fin m))}
    (h : List.Forall₂ (PermRep m) hs σs) (c : FVec) :
    PermRep m (prodLiftsL m hs c) (prodLifts σs c hs.length) := by
  have key : ∀ n ≤ hs.length,
      PermRep m ((List.range n).foldl (liftStep m hs c) (List.range m)) (prodLifts σs c n) := by
    intro n
    induction n with
    | zero => intro _; exact range_rep
    | succ n ih =>
      intro hn
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, prodLifts_succ]
      refine mulM_rep (ih (by omega)) (powPermL_rep ?_ _)
      have hlen := h.length_eq
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact h.get (by omega) (by omega)
  exact key _ le_rfl

end Perm

/-! ### The faithful action on the vectors of `W⁺` -/

section Action

variable {J : QTMTInst} [hR : Fact (toRR J).p.Prime]

local notation "R" => toRR J
local notation "M[" n ", " m "] " A => decMat (decFp J.field.p) n m A
local notation "WW" => wN (ReprRedInst.dims (toRR J))
local notation "BB" => wB (ReprRedInst.p (toRR J)) (ReprRedInst.budget (toRR J))

omit hR in
/-- For a valid instance, the vectors of `W⁺` number at most `p · budget²`. -/
theorem wB_bound (hRV : (toRR J).Valid) : (toRR J).p ^ WW ≤ BB := by
  have h := hRV.budget
  rw [wN, sumN_eq]
  calc (toRR J).p ^ (2 * (toRR J).dims.sum + 1) =
        (toRR J).p * ((toRR J).p ^ (toRR J).dims.sum * (toRR J).p ^ (toRR J).dims.sum) := by ring
    _ ≤ (toRR J).p * ((toRR J).budget * (toRR J).budget) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h h)
    _ = BB := by rw [wB]; ring

/-- `Γw` as a homomorphism to `GL(W⁺)`. -/
def ΓwH : (toRR J).Amb →* GL (Fin (WW)) (ZMod (toRR J).p) :=
  MonoidHom.toHomUnits ⟨⟨Γw R, Γw_one R⟩, Γw_mul R⟩

theorem ΓwH_val (g : (toRR J).Amb) : (ΓwH g : Matrix _ _ _) = Γw R g := rfl

variable (hb : (toRR J).p ^ wN (toRR J).dims ≤ wB (toRR J).p (toRR J).budget)

/-- **The action of `∏_i GL(V_i)` on the numbered vectors of `W⁺`.** -/
def ιW : (toRR J).Amb →* Equiv.Perm (Fin ((allVecs (toRR J).p (WW) (BB)).length + 0)) :=
  (pairHomK hb 0).comp ((MonoidHom.inl _ _).comp ΓwH)

theorem ιW_injective : Function.Injective (ιW hb) := by
  intro g h e
  have e1 := pairHomK_injective hb 0 e
  have e2 : ΓwH g = ΓwH h := congrArg Prod.fst e1
  exact Γw_injective (congrArg Units.val e2)

/-- `permOfL` lists the action of a tuple. -/
theorem permOfL_rep {s : (toRR J).Amb} {gk : List FMat} (hs : TupRep R gk s) :
    PermRep (nPts (toRR J).p (toRR J).dims (BB)) (permOfL (toRR J).p (toRR J).dims (BB) gk)
      (ιW hb s) :=
  pairPermK_rep hb (x := (ΓwH s, 1)) (gamL_decode R hs) ⟨rfl, fun i => i.elim0⟩

theorem unitL_digit (a c : ℕ) : IsDigitVec (toRR J).p a (unitL a c) := by
  refine ⟨by simp [unitL], fun e he => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
  have h2 := hR.out.two_le
  split_ifs
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨0, by omega, rfl⟩

theorem decVec_unitL {a c : ℕ} (hc : c < a) :
    decVec (decFp (toRR J).p) a (unitL a c) = Pi.single ⟨c, hc⟩ 1 := by
  funext i
  simp only [decVec, unitL]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
  by_cases h : (i : ℕ) = c
  · have : i = ⟨c, hc⟩ := Fin.ext h
    subst this
    simp
  · rw [ite_eq_right h, Pi.single_eq_of_ne (fun e => h (congrArg Fin.val e)), decFp_singleton,
      Nat.cast_zero]

/-- **`matOfPermK` reads the matrix off the permutation of a tuple.** -/
theorem matOfPermK_decode {h : (toRR J).Amb} {l : List ℕ}
    (hl : PermRep (nPts (toRR J).p (toRR J).dims (BB)) l (ιW hb h)) :
    (M[WW, WW] (matOfPermK (toRR J).p (WW) (BB) l)) = Γw R h := by
  ext r c
  have hmem : unitL (WW) c ∈ allVecs (toRR J).p (WW) (BB) :=
    (mem_allVecs_iffK hb _).2 (unitL_digit _ _)
  have hk : unitIdx (toRR J).p (WW) (BB) c <
      (allVecs (toRR J).p (WW) (BB)).length :=
    @List.idxOf_lt_length_of_mem _ _ instBEqOfDecidableEq _ _ hmem
  have hkv : (allVecs (toRR J).p (WW) (BB))[unitIdx (toRR J).p (WW)
      (BB) c]'hk = unitL (WW) c :=
    @List.getElem_idxOf _ instBEqOfDecidableEq _ _ _ hk
  set k : Fin (allVecs (toRR J).p (WW) (BB)).length := ⟨_, hk⟩ with hkdef
  have hvk : vecEquivK hb k = Pi.single c 1 := by
    rw [vecEquivK_apply]
    simp only [Fin.getElem_fin, hkdef]
    rw [hkv, decVec_unitL c.2]
  have h1 := hl.2 (Fin.castAdd 0 k)
  have h2 : ((ιW hb h (Fin.castAdd 0 k) : Fin _) : ℕ) =
      (vecEquivK hb).symm (glPermK (ΓwH h) (vecEquivK hb k)) := by
    show (pairHomK hb 0 (ΓwH h, 1) (Fin.castAdd 0 k) : ℕ) = _
    rw [pairHomK_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      finSumFinEquiv_apply_left]
    rfl
  set j := (vecEquivK hb).symm (glPermK (ΓwH h) (vecEquivK hb k)) with hjdef
  have hj : vecEquivK hb j = Γw R h *ᵥ Pi.single c 1 := by
    rw [hjdef, Equiv.apply_symm_apply, glPermK_apply, hvk, ΓwH_val]
  have hl' : l.getD (unitIdx (toRR J).p (WW) (BB) c) 0 = (j : ℕ) := by
    rw [← h2]; exact h1
  simp only [decMat, matOfPermK]
  rw [getD_map_range _ _ r.2, getD_map_range _ _ c.2, decFp_singleton, hl',
    List.getD_eq_getElem _ _ j.2]
  have := congrFun hj r
  rw [vecEquivK_apply, mulVec_single_one, Matrix.col_apply] at this
  exact this

/-- **`prL` reads the tuple off its action on `W⁺`.** -/
theorem prL_Γw {h : (toRR J).Amb} {Gl : FMat} (hG : (M[WW, WW] Gl) = Γw R h) :
    TupRep R (prL J.field.p J.dims Gl) h := by
  intro i
  ext a b
  have ha : (a : ℕ) < dN J.dims i := a.2
  have hb' : (b : ℕ) < dN J.dims i := b.2
  have eT : ((elt Gl (2 * sumN J.dims) (2 * sumN J.dims) : ℕ) : ZMod J.field.p) = 1 := by
    have := congrFun (congrFun hG (eWEquiv R (Sum.inr 0))) (eWEquiv R (Sum.inr 0))
    rw [Γw_T] at this
    simp only [decMat] at this
    exact this
  have eB : ((elt Gl (offV J.dims i + a) (offV J.dims i + b) : ℕ) : ZMod J.field.p) =
      (((h i : GL _ _) : Matrix _ _ (ZMod J.field.p))) a b := by
    have := congrFun (congrFun hG (eWEquiv R (Sum.inl ⟨i, Sum.inl a⟩)))
      (eWEquiv R (Sum.inl ⟨i, Sum.inl b⟩))
    have hpos := gamM_posL R h (some (i, false)) a b
    simp only [posL, blkL] at hpos
    rw [Γw, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hpos] at this
    simp only [decMat] at this
    exact this
  simp only [decMat, prL]
  rw [getD_map_range _ _ i.2, getD_map_range _ _ ha, getD_map_range _ _ hb', decFp_singleton,
    cast_md, Nat.cast_mul, eT, eB, one_mul]

/-- The product of tuples lists the product. -/
theorem tupMulL_rep {a c : (toRR J).Amb} {A C : List FMat} (ha : TupRep R A a) (hc : TupRep R C c) :
    TupRep R (tupMulL J.field.p J.dims A C) (a * c) := by
  intro i
  rw [tupMulL, List.getD_eq_getElem _ _ (by simp), List.getElem_map,
    List.getElem_range]
  have e := decMat_matMulP (p := J.field.p) (dN J.dims i) (A.getD i []) (C.getD i [])
  have e2 : (((a * c) i : GL (Fin ((toRR J).d i)) (ZMod (toRR J).p)) :
      Matrix (Fin ((toRR J).d i)) (Fin ((toRR J).d i)) (ZMod (toRR J).p)) =
      ((a i : GL _ _) : Matrix _ _ _) * ((c i : GL _ _) : Matrix _ _ _) := rfl
  rw [e2, ha i, hc i]
  exact e.symm

end Action

end

end GroupIso.W8ClTwo
