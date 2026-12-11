import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.KerG1
import GroupIso.ThreeTensor.TTI2.Deep.G5.Main

/-!
# The action through the original spaces: the children of Steps G4 and G5

Steps G4 and G5 of Algorithm `tensor:algorithm` (`tensor:group-reductions`): in each coset `u K` of the
stabilizer of the subspace `L`, the restricted comparison `(tensor:restricted-call)`
(`W5Deep.rCall`, a fibre instance with the same `N`) is split along `L`: its quotient call
`W5Deep.qCallG` is the layer comparison on `V_k/L`, and the fibre call `W5Deep.fCallG` the layer
comparison on `L` of the fibre instance after the quotient answer. All preserve the invariant
`KerI` (`kerOut_g4`, `kerOut_g5`).
-/

namespace GroupIso.W13Glue

open Matrix GroupIso.GroupIsoSec.CohomAlg GroupIso.Deg2.Alg3
open GroupIso.Deg2.Alg (CallSt Book grp tr pOf instM rep_unique permRep_permInvL)
open GroupIso.Deg2.Alg2 (fibInst MembOK' FibIn resRep_ok fibInst_valid)
open GroupIso.MatrixGroup.Alg (selB)
open GroupIso.GroupIsoSec.ModAlg (units)
open GroupIso.ThreeTensor.TTI (TRoot PostT TLoc TPlan FibIn plQ rootShape)
open GroupIso.ThreeTensor.TTI2
open GroupIso.W4Deep
open GroupIso.W5Deep
open GroupIso.W6Deep (g5A fib5A findK5 findK5_spec test5_dims test5_orbit subL5 orbit_spec5 gensKL5_spec gK5 orbL5 repsL5 stabD5 mem_stabD5 plan5)

variable {R : TRoot}

/-! ### The restricted comparison and the split along a listed subspace -/

/-- **The restricted comparison preserves the invariant.** -/
theorem kerI_rCall {f : CallSt} (hf : TInv R f) {u : List ℕ} {u' : Equiv.Perm (Fin f.1.m)}
    (hu : PermRep f.1.m u u') (huH : u' ∈ f.1.H) {gs : List (List ℕ)} (hgs : PermsOK f.1.m gs)
    (hgsH : ∀ l ∈ gs, ∀ σ, PermRep f.1.m l σ → σ ∈ f.1.H) (hk : KerI f) :
    KerI (rCall f u gs) := by
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  exact kerI_fibInst hf.ok.1.2.2 hf.ok.1.2.1 hf.shape membA_spec
    (fibIn_rCall hf hu huH hgs hgsH) hk f.2

section Split

variable {r : CallSt} {k : ℕ} {Ls : List FVec} (hs : GSplit R r k Ls)
include hs

/-- **The quotient call of a split along a listed subspace preserves the invariant.** -/
theorem kerI_qCallG (hk : KerI r) : KerI (qCallG r k Ls) := by
  have := hs.fact
  have hl := hs.hl
  have hbox : (r.1.d k - Ls.length) + Ls.length ≤ r.1.d k := by omega
  have hmode : Ls.length + (r.1.d k - Ls.length) = r.1.d k := by omega
  exact kerI_childInst (J := r.1) hs.par hs.k_lt hbox (mode_top hmode) hs.hinv hs.htri
    (fun ρ hρ g u _ => Phi_L_top rfl hs.par.shape hs.k_lt hbox hmode hs.hinv (hs.htri ρ hρ) g u)
    r.2 r.2 (kerI_frame rfl hk)

/-- **The fibre call of a split along a listed subspace preserves the invariant.** -/
theorem kerI_fCallG (hk : KerI r) {a : List ℕ} {gs : List (List ℕ)}
    (hpost : PostT R (qCallG r k Ls) (some (a, gs))) :
    KerI (fCallG membA (r, 0, (a, gs)) k Ls) := by
  have := hs.fact
  have hm : r.1.m = R.m := hs.tinv.ok.2
  obtain ⟨Rm, RL⟩ := R
  dsimp only at hm
  subst hm
  obtain ⟨hpost1, -⟩ := hpost
  have hF := hs.fibIn hpost1
  have hv := hs.tinv.ok.1.2.2
  have hfield : r.1.field = FieldPres.prime (pOf r) := hs.par.field
  set F := fibFG r.1 k Ls.length (biG r.1.field.p (r.1.d k) Ls)
  have hvJ : (fibInst membA r.1 F a gs).ValidOver (decFp (pOf r)) 3 :=
    fibInst_valid hv hfield membA_spec hF
  have hJ : ParOK (fibInst membA r.1 F a gs) (pOf r) :=
    ⟨hfield, hvJ, hs.par.shape, hs.par.P_nil, hs.par.mods⟩
  have hlenB := (colsG_spec (p := pOf r) hs.basis).2
  have htriJ : ∀ ρJ, (fibInst membA r.1 F a gs).RepOK (decFp (pOf r)) ρJ →
      TriK (fibInst membA r.1 F a gs) k (bG r.1.field.p (r.1.d k) Ls)
        (biG r.1.field.p (r.1.d k) Ls) hs.hinv ρJ Ls.length := by
    intro ρJ hρJ
    obtain ⟨ρ, hρ⟩ := hv.rep
    obtain rfl := rep_unique hρJ (resRep_ok hv hfield membA_spec hF hρ)
    exact triK_of (J := fibInst membA r.1 F a gs) Ls
      (selB r.1.field.p (r.1.d k) Ls (units (r.1.d k))) hlenB hs.hinv _
      (fun g u hu => hs.invar ρ hρ _ u hu)
  have hl0 : Ls.length + 0 ≤ r.1.d k := by have := hs.hl; omega
  have hN : ∀ u ∈ (fibInst membA r.1 F a gs).Nsp (decFp (pOf r)),
      Supp (childBox (J := fibInst membA r.1 F a gs) (B := bG r.1.field.p (r.1.d k) Ls)
        (Bi := biG r.1.field.p (r.1.d k) Ls) (off := 0) (mk := Ls.length) hs.k_lt hl0)
        (Tm (fibInst membA r.1 F a gs) k (biG r.1.field.p (r.1.d k) Ls) *ᵥ
          castL (D_root hJ.shape) u) := by
    intro u hu
    have hu' : u ∈ spanVecs (decFp (pOf r)) r.1.D F := hu
    rw [span_fibFG hs.par hs.k_lt hs.hl (bG r.1.field.p (r.1.d k) Ls)] at hu'
    exact supp_of_top (J := fibInst membA r.1 F a gs) hJ.shape hs.k_lt hs.hl u
      (LinearMap.mem_ker.1 hu'.2)
  have hkJ : KerI (fibInst membA r.1 F a gs, r.2) :=
    kerI_fibInst hv hfield hs.par.shape membA_spec hF hk r.2
  have : Fact (fibInst membA r.1 F a gs).field.p.Prime := hs.fact
  exact kerI_childInst (J := fibInst membA r.1 F a gs) hJ hs.k_lt hl0 mode_bot hs.hinv htriJ
    (fun ρ hρ g u hu => Phi_L_bot rfl hJ.shape hs.k_lt hl0 hs.hinv (htriJ ρ hρ) g u (hN u hu))
    r.2 r.2 hkJ

end Split

/-! ### Step G4 -/

/-- **The children of Step G4 carry the invariant** (`tensor:group-reductions`). -/
theorem kerOut_g4 {f : CallSt} (hf : TInv R f) (hi : Initialized f) (hz : ¬ ZeroN f)
    (hirr : ∀ k < 3, IrredArg f k) (hker : KerI f) {o : TLoc} (ho : g4A f = some o) :
    KerOut R fib4A f o := by
  cases hk4 : findK4 f.1 with
  | none => simp [g4A, hk4] at ho
  | some k =>
  simp only [g4A, hk4, Option.elim_some, Option.some.injEq] at ho
  subst ho
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  have hm : f.1.m = R.m := hf.ok.2
  have hk := k4_lt hk4
  have hs2 := k4_two hk4
  obtain ⟨hl0, hld, -, -, -⟩ := half_dims hf hk hz (hirr k hk) hs2
  obtain ⟨ρ, hρ⟩ := hv.rep
  obtain ⟨L', hL', -, -, -, -⟩ := orbit_spec hf hz hirr hk4 hρ
  obtain ⟨hKp, hKg, hKl, hKH⟩ := gensKL_spec hf hz hirr hk4 hρ
  set gK := gensKL f.1 k
  set Ls := subL f.1 k
  have hlenO : (orbL f.1 k).length = L'.length := hL'.length_eq
  have hrep : ∀ j < L'.length, PermRep f.1.m ((repsL f k).getD j []) (L'.getD j 1)⁻¹ ∧
      (L'.getD j 1)⁻¹ ∈ f.1.H := by
    intro j hj
    have h := (List.forall₂_iff_get.1 hL').2 j (hlenO ▸ hj) hj
    simp only [List.get_eq_getElem] at h
    rw [repsL, List.getD_eq_getElem _ _ (by simp [hlenO, hj]), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
    exact ⟨permRep_permInvL h.1, f.1.H.inv_mem h.2⟩
  have hgKlen : gK.length ≤ R.L * R.L := by
    calc gK.length ≤ f.1.m * f.1.m := hKl
      _ ≤ R.L * R.L := by rw [hm]; exact Nat.mul_le_mul hf.m_le hf.m_le
  set rC : ℕ → CallSt := fun j => rCall f ((repsL f k).getD j []) gK
  have hrT : ∀ j < L'.length, TInv R (rC j) := fun j hj =>
    tinv_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH hgKlen
  have hgs : ∀ j < L'.length, GSplit R (rC j) k Ls := by
    intro j hj
    have hF := fibIn_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH
    obtain ⟨hind, hwf⟩ := isBasisL_subL (f := f) (k := k)
    refine ⟨hrT j hj, hi, hk, hind, hwf, hl0, hld, fun ρr hρr g u hu => ?_⟩
    obtain rfl := GroupIso.Deg2.Alg.rep_unique hρr
      (GroupIso.Deg2.Alg2.resRep_ok hv hf.ok.1.2.1 membA_spec hF hρ)
    have hgK : g.1 ∈ stabD k ρ := by rw [← hKg]; exact g.2
    obtain ⟨hgH, hmap⟩ := (mem_stabD k ρ g.1).1 hgK
    have h2 : ρ k ⟨g.1, hgH⟩ *ᵥ u ∈ GroupIso.MatrixGroup.vecSpan (pOf f) (f.1.d k) (subL f.1 k) := by
      rw [← hmap]; exact ⟨u, hu, rfl⟩
    exact h2
  have hkr : ∀ j < L'.length, KerI (rC j) := fun j hj =>
    kerI_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH hker
  have hlenP : (plan4 f k).1.length = L'.length := by simp [plan4, repsL, hlenO]
  have hplQ : ∀ j < L'.length, plQ f (plan4 f k) j = qCallG (rC j) k Ls := by
    intro j hj
    simp only [plQ, plan4]
    rw [List.getD_eq_getElem _ _ (by simp [repsL, hlenO, hj]), List.getElem_map,
      ← List.getD_eq_getElem _ [] (by simp [repsL, hlenO, hj])]
  have hfib : ∀ j a gs, fib4A (f, j, (a, gs)) = fCallG membA (rC j, 0, (a, gs)) k Ls := by
    intro j a gs; simp only [fib4A, hk4, Option.elim_some]; rfl
  intro pl hpl
  obtain rfl : pl = plan4 f k := by simpa using hpl.symm
  refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
  · rw [hlenP] at hj
    have := (hgs j hj).fact
    rw [hplQ j hj]
    exact kerI_qCallG (hgs j hj) (hkr j hj)
  · rw [hlenP] at hj
    have := (hgs j hj).fact
    rw [hplQ j hj] at hpost
    rw [hfib]
    exact kerI_fCallG (hgs j hj) (hkr j hj) hpost

/-! ### Step G5 -/

/-- **The children of Step G5 carry the invariant** (`tensor:G5`). -/
theorem kerOut_g5 (C : ℕ) {f : CallSt} (hf : TInv R f) (hi : Initialized f) (hker : KerI f)
    {o : TLoc} (ho : g5A C f = some o) : KerOut R (fib5A C) f o := by
  cases hk5 : findK5 C f with
  | none => simp [g5A, hk5] at ho
  | some k =>
  simp only [g5A, hk5, Option.elim_some, Option.some.injEq] at ho
  subst ho
  have : Fact (pOf f).Prime := ⟨hf.ok.1.1⟩
  have hv := hf.ok.1.2.2
  have hm : f.1.m = R.m := hf.ok.2
  obtain ⟨hk, htest⟩ := findK5_spec hk5
  obtain ⟨hl0, hld, -, -, -⟩ := test5_dims htest
  have hN := test5_orbit htest
  obtain ⟨ρ, hρ⟩ := hv.rep
  set Ls := subL5 f.1 k
  obtain ⟨L', hL', -, -, -, -⟩ := orbit_spec5 hf k Ls hρ hN
  obtain ⟨hKp, hKg, hKl, hKH⟩ := gensKL5_spec hf k Ls hρ hN
  set gK := gK5 f.1 k
  replace hKp : PermsOK f.1.m gK := hKp
  replace hKg : genGroup f.1.m gK = stabD5 k Ls ρ := hKg
  replace hKl : gK.length ≤ f.1.m * f.1.m := hKl
  replace hKH : ∀ l ∈ gK, ∀ σ, PermRep f.1.m l σ → σ ∈ f.1.H := hKH
  have hlenO : (orbL5 f.1 k Ls).length = L'.length := hL'.length_eq
  have hrep : ∀ j < L'.length, PermRep f.1.m ((repsL5 f k).getD j []) (L'.getD j 1)⁻¹ ∧
      (L'.getD j 1)⁻¹ ∈ f.1.H := by
    intro j hj
    have h := (List.forall₂_iff_get.1 hL').2 j (hlenO ▸ hj) hj
    simp only [List.get_eq_getElem] at h
    rw [repsL5, List.getD_eq_getElem _ _ (by simp [Ls, hlenO, hj]), List.getElem_map,
      List.getD_eq_getElem _ _ hj]
    exact ⟨permRep_permInvL h.1, f.1.H.inv_mem h.2⟩
  have hgKlen : gK.length ≤ R.L * R.L := by
    calc gK.length ≤ f.1.m * f.1.m := hKl
      _ ≤ R.L * R.L := by rw [hm]; exact Nat.mul_le_mul hf.m_le hf.m_le
  set rC : ℕ → CallSt := fun j => rCall f ((repsL5 f k).getD j []) gK
  have hrT : ∀ j < L'.length, TInv R (rC j) := fun j hj =>
    tinv_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH hgKlen
  have hgs : ∀ j < L'.length, GSplit R (rC j) k Ls := by
    intro j hj
    have hF := fibIn_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH
    obtain ⟨hind, hwf⟩ : GroupIso.MatrixGroup.Alg.IsBasisL (p := pOf f) (f.1.d k) Ls :=
      ⟨FpLA.spanBasis_linearIndependent _ _, FpLA.spanBasis_wellFormed _ _⟩
    refine ⟨hrT j hj, hi, hk, hind, hwf, hl0, hld, fun ρr hρr g u hu => ?_⟩
    obtain rfl := GroupIso.Deg2.Alg.rep_unique hρr
      (GroupIso.Deg2.Alg2.resRep_ok hv hf.ok.1.2.1 membA_spec hF hρ)
    have hgK : g.1 ∈ stabD5 k Ls ρ := by rw [← hKg]; exact g.2
    obtain ⟨hgH, hmap⟩ := (mem_stabD5 k Ls ρ g.1).1 hgK
    have h2 : ρ k ⟨g.1, hgH⟩ *ᵥ u ∈ GroupIso.MatrixGroup.vecSpan (pOf f) (f.1.d k) Ls := by
      rw [← hmap]; exact ⟨u, hu, rfl⟩
    exact h2
  have hkr : ∀ j < L'.length, KerI (rC j) := fun j hj =>
    kerI_rCall hf (hrep j hj).1 (hrep j hj).2 hKp hKH hker
  have hlenP : (plan5 f k).1.length = L'.length := by simp [plan5, repsL5, Ls, hlenO]
  have hplQ : ∀ j < L'.length, plQ f (plan5 f k) j = qCallG (rC j) k Ls := by
    intro j hj
    simp only [plQ, plan5]
    rw [List.getD_eq_getElem _ _ (by simp [repsL5, Ls, hlenO, hj]), List.getElem_map,
      ← List.getD_eq_getElem _ [] (by simp [repsL5, Ls, hlenO, hj])]
  have hfib : ∀ j a gs, fib5A C (f, j, (a, gs)) = fCallG membA (rC j, 0, (a, gs)) k Ls := by
    intro j a gs; simp only [fib5A, hk5, Option.elim_some]; rfl
  intro pl hpl
  obtain rfl : pl = plan5 f k := by simpa using hpl.symm
  refine ⟨fun j hj => ?_, fun j hj a gs hpost => ?_⟩
  · rw [hlenP] at hj
    have := (hgs j hj).fact
    rw [hplQ j hj]
    exact kerI_qCallG (hgs j hj) (hkr j hj)
  · rw [hlenP] at hj
    have := (hgs j hj).fact
    rw [hplQ j hj] at hpost
    rw [hfib]
    exact kerI_fCallG (hgs j hj) (hkr j hj) hpost

end GroupIso.W13Glue
