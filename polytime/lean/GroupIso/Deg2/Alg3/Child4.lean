import GroupIso.Deg2.Alg3.Child3

/-!
# The children of step R3: the fibre child

`rewrite:step-split` (step R3(d)(2)–(3) of `rewrite:common-algorithm`) and `transport:r3-selected-summands-exact-fibers`
(`transport:reset`): after a complete answer `a ⟨gs⟩` of the quotient child, the fibre child
`fsAlg` is a valid call with group `⟨gs⟩` and transporter `{k ∈ ⟨gs⟩ : r a k ∈ Trans}`, of
dimension `dim Q - dim Q_A`, with `b' + |A| ≤ b` and `v' ≤ v` (`fib_ok`).
-/

namespace GroupIso.Deg2.Alg3

open GroupIso.Deg2.Alg GroupIso.Deg2.Alg2

theorem length_filter_not_add {α : Type*} (l : List α) (q : α → Bool) :
    (l.filter fun x => !q x).length + (l.filter q).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, List.length_cons]
    cases q a <;> simp <;> omega

theorem mem_sup_of_sub {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    {N P W : Submodule K V} (hPN : P ≤ N) {v q : V} (hv : v ∈ N) (hq : q ∈ P) (hvq : v - q ∈ W) :
    v ∈ N ⊓ W ⊔ P := by
  have h2 : (v - q) + q ∈ N ⊓ W ⊔ P :=
    Submodule.add_mem_sup ⟨Submodule.sub_mem _ hv (hPN hq), hvq⟩ hq
  rwa [sub_add_cancel] at h2

/-- A map injective on `U` keeps its dimension. -/
theorem finrank_map_inj {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] (pr : V →ₗ[K] W) {U : Submodule K V}
    (h : ∀ z ∈ U, pr z = 0 → z = 0) : Module.finrank K (U.map pr) = Module.finrank K U := by
  have h1 := rn_map pr U
  have h2 : U ⊓ LinearMap.ker pr = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    exact (Submodule.mem_bot K).2 (h z hz.1 hz.2)
  rw [h2, finrank_bot] at h1
  omega

variable {R : RootPar} {f : CallSt} {i : ℕ} {A : List (ℕ × ℕ)} {gA : List (List ℕ)}
  {memb : PermGrp × List ℕ → Option SLP}

/-- `|I_i \ A| + |A| = b_i`. -/
theorem compS_length (hA : ∀ l ∈ A, l ∈ lblSet f i) (hAnd : A.Nodup) :
    (compS f i A).length + A.length = bAt f i := by
  rw [← Stab.length_lbl f i, compS, ← length_filter_not_add (Stab.lbl f i) (memL A)]
  congr 1
  refine (List.Perm.length_eq ?_).symm
  refine (List.perm_ext_iff_of_nodup ((Stab.lbl_nodup f i).filter _) hAnd).2 fun l => ?_
  simp only [List.mem_filter, memL_iff]
  exact ⟨fun h => h.2, fun h => ⟨(Stab.mem_lbl f i l).2 (hA l h), h⟩⟩

/-- Every label of position `i` is in `A` or in `I_i \ A`. -/
theorem compS_cover (l : ℕ × ℕ) (hl : l ∈ lblSet f i) : memL A l = true ∨ memL (compS f i A) l = true := by
  by_cases h : memL A l = true
  · exact Or.inl h
  · refine Or.inr (memL_iff.2 ?_)
    simp only [compS, List.mem_filter]
    exact ⟨(Stab.mem_lbl f i l).2 hl, by simpa using h⟩

/-- **The fibre child** (`rewrite:step-split`). -/
theorem fib_ok (hmemb : MembOK' memb) (hB : R.Bounds) (hS : SelHyp R f i A gA) {rl : List ℕ}
    {r' : Equiv.Perm (Fin R.m)} (hrl : PermRep R.m rl r') (hr' : r' ∈ grp f R.m)
    {a : List ℕ} {gs : List (List ℕ)}
    (hpost : Post (qsAlg memb R.r (f, (i, A, gA), rl)) R (some (a, gs))) :
    Pre (fsAlg memb R.r (f, (i, A, gA), rl, (a, gs))) R ∧
      grp (fsAlg memb R.r (f, (i, A, gA), rl, (a, gs))) R.m = genGroup R.m gs ∧
      (∀ a', PermRep R.m a a' → tr (fsAlg memb R.r (f, (i, A, gA), rl, (a, gs))) R.m =
        {k | k ∈ genGroup R.m gs ∧ r' * a' * k ∈ tr f R.m}) ∧
      mOf (fsAlg memb R.r (f, (i, A, gA), rl, (a, gs))) +
        mOf (qsAlg memb R.r (f, (i, A, gA), rl)) = mOf f ∧
      bnum (fsAlg memb R.r (f, (i, A, gA), rl, (a, gs))) + A.length ≤ bnum f ∧
      vOf (fsAlg memb R.r (f, (i, A, gA), rl, (a, gs))) ≤ vOf f := by
  have hf := hS.pre
  have : Fact R.p.Prime := ⟨hf.prime⟩
  have hFH1 := fibHyp_g1 hf hrl hr' hS.gA_perm hS.gA_mem hS.gA_len
  obtain ⟨hFO1, hLH1⟩ := g1_ok hmemb hS hrl hr'
  have hpre1 := lblCall_pre hB hLH1
  have hle1 : (g1Of memb f gA rl).1.H ≤ f.1.H := genGroup_le_m hf.m_eq hS.gA_mem
  -- the subspace `(N ∩ ker pr_A) + P`
  set Kf := kerSub R.p f.1.D (srcAOf f i A) with hKf
  have hfa := faOf_spec (i := i) (A := A) hf
  have hK1 : LinearMap.ker (prLbl R (g1Of memb f gA rl) i A) = Kf := by
    rw [ker_prLbl hFO1.pre]
    show kerSub R.p f.1.D (srcAOf (fibCall memb (f, nbOf f, (rl, gA))) i A) = _
    rw [srcAOf_fibCall]
  have hN1 : (g1Of memb f gA rl).1.Nsp (decFp R.p) = f.1.Nsp (decFp R.p) := nbOf_span hf
  have hSub : SubOK R (g1Of memb f gA rl) (faOf f i A) := by
    refine ⟨fun v hv => hfa.2.1 v hv, hfa.2.2, ?_, ?_, fun ρ1 hρ1 h => ?_⟩
    · show f.1.Psp (decFp R.p) ≤ spanVecs (decFp R.p) f.1.D (faOf f i A)
      rw [hfa.1]; exact le_sup_right
    · show spanVecs (decFp R.p) f.1.D (faOf f i A) ≤ _
      rw [hfa.1, hN1]; exact sup_le inf_le_left hf.valid.P_le_N
    · show (spanVecs (decFp R.p) f.1.D (faOf f i A)).map _ ≤ spanVecs (decFp R.p) f.1.D (faOf f i A)
      have hNi := (hFO1.pre.valid.invariant ρ1 hρ1 h).1
      have hPi := (hFO1.pre.valid.invariant ρ1 hρ1 h).2
      have hKi := lbl_ker_inv hFO1.pre hLH1.stab hρ1 h
      rw [hK1] at hKi
      rw [hN1] at hNi
      rw [hfa.1]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hz
      erw [map_add]
      exact Submodule.add_mem_sup ⟨hNi ⟨u, hu.1, rfl⟩, hKi ⟨u, hu.2, rfl⟩⟩ (hPi ⟨w, hw, rfl⟩)
  have hNF : ∀ v ∈ (g1Of memb f gA rl).1.Nsp (decFp R.p),
      prLbl R (g1Of memb f gA rl) i A v ∈
        ((g1Of memb f gA rl).1.Psp (decFp R.p)).map (prLbl R (g1Of memb f gA rl) i A) →
      v ∈ spanVecs (decFp R.p) (g1Of memb f gA rl).1.D (faOf f i A) := by
    rintro v hv ⟨q, hq, hqv⟩
    show v ∈ spanVecs (decFp R.p) f.1.D (faOf f i A)
    rw [hfa.1]
    rw [hN1] at hv
    have hq' : q ∈ f.1.Psp (decFp R.p) := hq
    have hvqK : v - q ∈ LinearMap.ker (prLbl R (g1Of memb f gA rl) i A) := by
      show prLbl R (g1Of memb f gA rl) i A (v - q) = 0
      erw [map_sub, hqv, sub_self]
    rw [hK1] at hvqK
    exact mem_sup_of_sub hf.valid.P_le_N hv hq' hvqK
  have hFH2 := fibHyp_of_post_lbl hLH1 hpre1 hSub hNF hpost
  have hFO2 := fibCall_ok hmemb hFO1.pre hFH2
  -- the fibre call, as a restriction of `f`
  have hgsA : ∀ l ∈ gs, ∀ σ, PermRep R.m l σ → σ ∈ genGroup R.m gA := hFH2.gs_mem
  have hle2 : (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.H ≤ f.1.H :=
    (genGroup_le_m hf.m_eq hgsA).trans hle1
  have hG2 : ∀ h ∈ (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.H,
      h ∈ genGroup f.1.m gA := fun h hh => genGroup_le_m hf.m_eq hgsA hh
  have hblk2 : BlkStab R (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) i A := by
    refine blkStab_A (f := f) (hle := hle2) hS.A_sub hS.stab hG2 fun ρ2 hρ2 => ?_
    obtain ⟨ρ1, hρ1, he1⟩ := rep_fibCall hmemb hFO1.pre hFH2 hρ2
    obtain ⟨ρ, hρ, he⟩ := rep_fibCall hmemb hf hFH1 hρ1
    refine ⟨ρ, hρ, fun μ h => ?_⟩
    have hh1 : h.1 ∈ (g1Of memb f gA rl).1.H :=
      genGroup_le_m hf.m_eq hgsA (show h.1 ∈ genGroup f.1.m gs from h.2)
    exact (he1 μ h hh1).trans (he μ _ (hle1 hh1))
  have hsrc1 : srcAOf (g1Of memb f gA rl) i A = srcAOf f i A := srcAOf_fibCall _ _ _ _
  have hlt : ∀ s ∈ srcAOf f i A, s < (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.D :=
    lblInst_srcLt hf
  have hinv : ∀ ρ2, (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.RepOK (decFp R.p) ρ2 →
      ∀ h, (kerSub R.p (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.D
        (srcAOf f i A)).map (Matrix.toLin'
          ((fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.L ρ2 h)) ≤
        kerSub R.p (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.D (srcAOf f i A) := by
    intro ρ2 hρ2 h
    have := lbl_ker_inv hFO2.pre hblk2 hρ2 h
    rwa [ker_prLbl hFO2.pre, srcAOf_fibCall, hsrc1] at this
  have hcov : (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.Nsp (decFp R.p) ≤
      kerSub R.p (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.D (srcAOf f i A) ⊔
        (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.Psp (decFp R.p) := by
    show spanVecs (decFp R.p) f.1.D (faOf f i A) ≤ Kf ⊔ f.1.Psp (decFp R.p)
    rw [hfa.1]
    exact sup_le_sup_right inf_le_right _
  obtain ⟨hpre3, hgrp3, htr3, hN3, hP3, hb3, hv3⟩ := corrCall_ok hFO2.pre hlt hinv hcov
  -- the fibre child
  have hblk3 : BlkStab R (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A) := by
    refine blkStab_compl (f := f) (hle := hle2) hf hS.A_sub hS.stab hG2 fun ρ2 hρ2 => ?_
    obtain ⟨ρ1, hρ1, he1⟩ := rep_fibCall hmemb hFO1.pre hFH2 hρ2
    obtain ⟨ρ, hρ, he⟩ := rep_fibCall hmemb hf hFH1 hρ1
    refine ⟨ρ, hρ, fun μ h => ?_⟩
    have hh1 : h.1 ∈ (g1Of memb f gA rl).1.H :=
      genGroup_le_m hf.m_eq hgsA (show h.1 ∈ genGroup f.1.m gs from h.2)
    exact (he1 μ h hh1).trans (he μ _ (hle1 hh1))
  have hLH3 : LblHyp R (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A) :=
    ⟨hpre3, hS.i_lt, fun l hl => (Stab.mem_lbl f i l).1 (List.mem_of_mem_filter hl),
      (Stab.lbl_nodup f i).filter _, hblk3⟩
  have hpreF := lblCall_pre hB hLH3
  have hK3 : LinearMap.ker (prLbl R (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i A) = Kf := by
    rw [ker_prLbl hpre3, srcAOf_corrCall, srcAOf_fibCall, hsrc1]
    rfl
  have hzero : ∀ z, z ∈ Kf → prLbl R (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A) z = 0 → z = 0 := by
    intro z hz h2
    have hz' : z ∈ LinearMap.ker (prLbl R (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i A) := by rw [hK3]; exact hz
    exact lbl_ker_inf hpre3 (fun l hl => compS_cover l hl) (LinearMap.mem_ker.1 hz') h2
  have hinj : ∀ n ∈ (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)).1.Nsp (decFp R.p),
      prLbl R (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A) n ∈
        ((corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)).1.Psp (decFp R.p)).map (prLbl R (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A)) →
      n ∈ (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)).1.Psp (decFp R.p) := by
    rintro n hn ⟨q, hq, hqn⟩
    rw [hN3] at hn
    rw [hP3] at hq ⊢
    have hnq : n - q = 0 := hzero _ (Submodule.sub_mem _ hn.2 hq.2) (by erw [map_sub, hqn, sub_self])
    rw [sub_eq_zero] at hnq
    rw [hnq]; exact hq
  have htrF := (lblCall_tr hLH3 hpreF).2 hinj
  have hgsA' : genGroup R.m gs ≤ genGroup R.m gA := genGroup_le hgsA
  obtain ⟨a'', ha'', ha''A⟩ := hFH2.a_mem
  refine ⟨hpreF, ?_, fun a' ha' => ?_, ?_, ?_, ?_⟩
  · show grp (lblCall R.r (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A)) R.m = _
    rw [lblCall_grp, hgrp3]; exact hFO2.grp_eq
  · show tr (lblCall R.r (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A)) R.m = _
    rw [htrF, htr3, hFO2.tr_eq a' ha', hFO1.tr_eq r' hrl]
    obtain rfl : a'' = a' := ha''.unique ha'
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hk, -, h2⟩; exact ⟨hk, by rw [mul_assoc]; exact h2⟩
    · rintro ⟨hk, h2⟩
      exact ⟨hk, Subgroup.mul_mem _ ha''A (hgsA' hk), by rw [← mul_assoc]; exact h2⟩
  · show mOf (lblCall R.r (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A)) +
      mOf (qsAlg memb R.r (f, (i, A, gA), rl)) = mOf f
    rw [lblCall_mOf hpre3, mOf_qs hmemb hS hrl hr', mOf_eq' hf, hN3, hP3]
    have hNK : (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.Nsp (decFp R.p) ⊓ kerSub R.p (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))).1.D (srcAOf f i A) =
        f.1.Nsp (decFp R.p) ⊓ Kf := by
      show spanVecs (decFp R.p) f.1.D (faOf f i A) ⊓ Kf = _
      rw [hfa.1, sup_inf_assoc_of_le _ inf_le_right]
      exact sup_eq_left.2 (inf_le_inf_right _ hf.valid.P_le_N)
    rw [hNK]
    set prS := prLbl R (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A)
    set prA := prLbl R f i A
    have e1 : Module.finrank (ZMod R.p) ((f.1.Nsp (decFp R.p) ⊓ Kf).map prS) =
        Module.finrank (ZMod R.p) ↥(f.1.Nsp (decFp R.p) ⊓ Kf) :=
      finrank_map_inj prS fun z hz h => hzero z hz.2 h
    have e2 : Module.finrank (ZMod R.p) ((f.1.Psp (decFp R.p) ⊓ Kf).map prS) =
        Module.finrank (ZMod R.p) ↥(f.1.Psp (decFp R.p) ⊓ Kf) :=
      finrank_map_inj prS fun z hz h => hzero z hz.2 h
    have r1 := rn_map prA (f.1.Nsp (decFp R.p))
    have r2 := rn_map prA (f.1.Psp (decFp R.p))
    have hkA : LinearMap.ker prA = Kf := ker_prLbl hf
    rw [hkA] at r1 r2
    have m1 : Module.finrank (ZMod R.p) ↥(f.1.Psp (decFp R.p) ⊓ Kf) ≤
        Module.finrank (ZMod R.p) ↥(f.1.Nsp (decFp R.p) ⊓ Kf) :=
      Submodule.finrank_mono (inf_le_inf_right _ hf.valid.P_le_N)
    have m2 : Module.finrank (ZMod R.p) ((f.1.Psp (decFp R.p)).map prA) ≤
        Module.finrank (ZMod R.p) ((f.1.Nsp (decFp R.p)).map prA) :=
      Submodule.finrank_mono (Submodule.map_mono hf.valid.P_le_N)
    have m3 : Module.finrank (ZMod R.p) (f.1.Psp (decFp R.p)) ≤
        Module.finrank (ZMod R.p) (f.1.Nsp (decFp R.p)) := Submodule.finrank_mono hf.valid.P_le_N
    show Module.finrank (ZMod R.p) ((f.1.Nsp (decFp R.p) ⊓ Kf).map prS) -
        Module.finrank (ZMod R.p) ((f.1.Psp (decFp R.p) ⊓ Kf).map prS) +
        (Module.finrank (ZMod R.p) ((f.1.Nsp (decFp R.p)).map prA) -
          Module.finrank (ZMod R.p) ((f.1.Psp (decFp R.p)).map prA)) =
        Module.finrank (ZMod R.p) (f.1.Nsp (decFp R.p)) - Module.finrank (ZMod R.p) (f.1.Psp (decFp R.p))
    omega
  · show bnum (lblCall R.r (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A)) + A.length ≤ bnum f
    have h1 := lblCall_bnum hLH3
    have h2 := compS_length hS.A_sub hS.A_nodup
    have h3 : bAt (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i = bAt f i := rfl
    rw [hb3, hFO2.b_eq, hFO1.b_eq, h3] at h1
    omega
  · show vOf (lblCall R.r (corrCall (fibCall memb (g1Of memb f gA rl, faOf f i A, (a, gs))) (srcAOf f i A)) i (compS f i A)) ≤ vOf f
    have h1 := lblCall_vOf hLH3
    rw [hv3, hFO2.v_eq, hFO1.v_eq] at h1
    exact h1

end GroupIso.Deg2.Alg3
