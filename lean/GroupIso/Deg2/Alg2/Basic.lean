import GroupIso.Deg2.Alg.Correct

/-!
# Intermediate subspaces, the quotient call and the fibre hypothesis

`rewrite:step-flag` (step R1 of `rewrite:common-algorithm`), `transport:fiber` and
`transport:the-induced-flag` (the induced flag of `Q`). Shared definitions for the proofs of the steps R1 and R3:

* `SubOK f F`: the listed vectors `F` span an `H`-invariant subspace `P ≤ ⟨F⟩ ≤ N` of `Z`, so that
  `⟨F⟩/P` is an invariant subspace of `Q = N/P` (for the linear action);
* `MidOK f F`: moreover `0 < ⟨F⟩/P < Q`, a proper nonzero invariant subspace;
* `quotCall f F`: the call on `Q/(⟨F⟩/P) = N/⟨F⟩`, in the same presentation (`P := F`, `rewrite:step-flag`); `pre_quotCall`, `tr_subset_quotCall`, `mOf_quotCall`;
* `FibHyp f F a gs`: the hypotheses of the fibre call (`rewrite:step-flag`): `a ∈ H` sends `x` to `y`
  modulo `⟨F⟩`, and the listed `gs ⊆ H` fix `x` modulo `⟨F⟩`; `fibHyp_of_post_quotCall` derives
  them from a complete answer of the quotient call.
-/

namespace GroupIso.Deg2.Alg2

open GroupIso.Deg2.Alg Turing.MultiTapeTM

variable (R : RootPar)

/-- The span of listed vectors of `Z = F_p^D` of a call. -/
abbrev spanZ (f : CallSt) (F : List FVec) : Submodule (ZMod R.p) (Fin f.1.D → ZMod R.p) :=
  spanVecs (decFp R.p) f.1.D F

/-- **An invariant intermediate subspace**: the listed vectors `F` (at most `D`, well formed)
span an `H`-invariant subspace between `P` and `N`. -/
structure SubOK (f : CallSt) (F : List FVec) : Prop where
  wf : ∀ v ∈ F, WellFormedVec R.p 1 f.1.D v
  len : F.length ≤ f.1.D
  P_le : f.1.Psp (decFp R.p) ≤ spanZ R f F
  le_N : spanZ R f F ≤ f.1.Nsp (decFp R.p)
  inv : ∀ ρ, f.1.RepOK (decFp R.p) ρ → ∀ h,
    (spanZ R f F).map (Matrix.toLin' (f.1.L ρ h)) ≤ spanZ R f F

/-- **A proper nonzero invariant subspace of `Q`**: `SubOK` with `P < ⟨F⟩ < N` (by dimension). -/
structure MidOK (f : CallSt) (F : List FVec) : Prop extends SubOK R f F where
  lt_P : Module.finrank (ZMod R.p) (f.1.Psp (decFp R.p)) <
    Module.finrank (ZMod R.p) (spanZ R f F)
  lt_N : Module.finrank (ZMod R.p) (spanZ R f F) <
    Module.finrank (ZMod R.p) (f.1.Nsp (decFp R.p))

/-- **The quotient call** on `N/⟨F⟩`: the same presentation, group, translations and points, with
`P` replaced by `F` (`rewrite:step-flag`: the call on `Q/Q_{ℓ-1}` with source `x + Q_{ℓ-1}` and
target `y + Q_{ℓ-1}`). -/
def quotCall (f : CallSt) (F : List FVec) : CallSt := ({f.1 with P := F}, f.2)

/-- **The hypotheses of the fibre call** on `⟨F⟩/P` (`rewrite:step-flag`, `transport:fiber`):
`F` is an invariant intermediate subspace, the listed `a ∈ H` sends `x` to `y` modulo `⟨F⟩`,
and the listed `gs ⊆ H` (at most `L²` of them) fix `x` modulo `⟨F⟩`, for every consistent choice
of representations and translations. -/
structure FibHyp (f : CallSt) (F : List FVec) (a : List ℕ) (gs : List (List ℕ)) : Prop where
  sub : SubOK R f F
  a_mem : ∃ a', PermRep R.m a a' ∧ a' ∈ grp f R.m
  gs_perm : PermsOK R.m gs
  gs_mem : ∀ l ∈ gs, ∀ σ, PermRep R.m l σ → σ ∈ grp f R.m
  gs_len : gs.length ≤ R.L * R.L
  a_mod : ∀ ρ ch, (instM f R.m).RepOK (decFp (pOf f)) ρ →
    (instM f R.m).CocycleOK (decFp (pOf f)) ρ ch → ∀ h : (instM f R.m).H, PermRep R.m a h.1 →
      ((instM f R.m).L ρ h).mulVec (decVec (decFp (pOf f)) (instM f R.m).D f.1.x) + ch h -
        decVec (decFp (pOf f)) (instM f R.m).D f.1.y ∈ spanVecs (decFp (pOf f)) (instM f R.m).D F
  gs_mod : ∀ ρ ch, (instM f R.m).RepOK (decFp (pOf f)) ρ →
    (instM f R.m).CocycleOK (decFp (pOf f)) ρ ch → ∀ h : (instM f R.m).H, h.1 ∈ genGroup R.m gs →
      ((instM f R.m).L ρ h).mulVec (decVec (decFp (pOf f)) (instM f R.m).D f.1.x) + ch h -
        decVec (decFp (pOf f)) (instM f R.m).D f.1.x ∈ spanVecs (decFp (pOf f)) (instM f R.m).D F

variable {R}

/-! ### The quotient call -/

section Quot

variable {f : CallSt} {F : List FVec}

@[simp] theorem grp_quotCall (m : ℕ) : grp (quotCall f F) m = grp f m := rfl

@[simp] theorem bnum_quotCall : bnum (quotCall f F) = bnum f := rfl

@[simp] theorem origDim_quotCall : origDim (quotCall f F) = origDim f := rfl

@[simp] theorem vOf_quotCall : vOf (quotCall f F) = vOf f := rfl

theorem pre_quotCall (hf : Pre f R) (hF : SubOK R f F) : Pre (quotCall f F) R := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  obtain ⟨hprime, hfield, hm, hbud, hv, hbook, haux, hdim, hhered, hsize, hb, hd⟩ := hf
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hbook
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩ := hsize
  refine ⟨hprime, hfield, hm, hbud, ?_, ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, haux, hdim, hhered,
    ⟨s1, s2, s3, s4, s5, s6, hF.len.trans (Nat.le_add_right _ _), s8⟩, hb, hd⟩
  refine ⟨hv.perms, hv.reps_len, hv.reps_wf, hv.rep, hv.factors, hv.degree, ?_, hF.le_N,
    fun ρ hρ h => ⟨(hv.invariant ρ hρ h).1, hF.inv ρ hρ h⟩, ?_, hv.x_mem, hv.y_mem, hv.budget⟩
  · intro v hv'
    simp only [quotCall, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv'
    rcases hv' with ((hv' | hv') | hv') | hv'
    · exact hF.wf v hv'
    · exact hv.vecs_wf v (by simp [hv'])
    · exact hv.vecs_wf v (by simp [hv'])
    · exact hv.vecs_wf v (by simp [hv'])
  · intro ρ hρ
    obtain ⟨ch, hch⟩ := hv.cocycle ρ hρ
    exact ⟨ch, hch.1, fun g h => hF.P_le (hch.2.1 g h),
      fun j hj σ hσ => hF.P_le (hch.2.2 j hj σ hσ)⟩

theorem mOf_quotCall (hf : Pre f R) :
    mOf (quotCall f F) = Module.finrank (ZMod R.p) (f.1.Nsp (decFp R.p)) -
      Module.finrank (ZMod R.p) (spanZ R f F) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  rfl

/-- `SubOK` read in the coordinates of `tr` (`instM`, `pOf`). -/
theorem SubOK.P_le' (hf : Pre f R) (hF : SubOK R f F) :
    (instM f R.m).Psp (decFp (pOf f)) ≤ spanVecs (decFp (pOf f)) (instM f R.m).D F := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  exact hF.P_le

theorem SubOK.le_N' (hf : Pre f R) (hF : SubOK R f F) :
    spanVecs (decFp (pOf f)) (instM f R.m).D F ≤ (instM f R.m).Nsp (decFp (pOf f)) := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  exact hF.le_N

theorem SubOK.inv' (hf : Pre f R) (hF : SubOK R f F) (ρ) (hρ : (instM f R.m).RepOK (decFp (pOf f)) ρ)
    (h) : (spanVecs (decFp (pOf f)) (instM f R.m).D F).map (Matrix.toLin' ((instM f R.m).L ρ h)) ≤
      spanVecs (decFp (pOf f)) (instM f R.m).D F := by
  obtain ⟨⟨⟨p, poly⟩, m, gens, dims, reps, shape, P, N, c, x, y, bud⟩, bk⟩ := f
  have hfield := hf.field
  simp only [FieldPres.prime, FieldPres.mk.injEq] at hfield
  obtain ⟨rfl, rfl⟩ := hfield
  have hm := hf.m_eq
  dsimp only at hm
  subst hm
  exact hF.inv ρ hρ h

/-- Every element of the transporter of the parent lies in the transporter of the quotient call
(`rewrite:step-flag`: the quotient call returns all elements satisfying the projected equation). -/
theorem tr_subset_quotCall (hf : Pre f R) (hF : SubOK R f F) :
    tr f R.m ⊆ tr (quotCall f F) R.m := by
  have hq := pre_quotCall hf hF
  have hPF := hF.P_le' hf
  intro σ hσ
  obtain ⟨ρ, ch, hρ, hch⟩ := exists_pair hf
  have hchq : (instM (quotCall f F) R.m).CocycleOK (decFp (pOf (quotCall f F))) ρ ch :=
    ⟨hch.1, fun g h => hPF (hch.2.1 g h), fun j hj σ hσ => hPF (hch.2.2 j hj σ hσ)⟩
  rw [tr_eq_trans hq hρ hchq]
  obtain ⟨h, rfl, hh⟩ := hσ ρ ch hρ hch
  exact ⟨h, rfl, hPF hh⟩

end Quot

end GroupIso.Deg2.Alg2

namespace GroupIso.Deg2.Alg2

open GroupIso.Deg2.Alg Turing.MultiTapeTM

/-! ### Fixing a point modulo an invariant subspace -/

section FixMod

variable {I : QTMTInst} {p k : ℕ} [Fact p.Prime]

/-- If `u` and `u v` send `x` to `y` modulo an invariant `T ⊇ P`, then `v` fixes `x` modulo `T`
(the computation behind `transport:fiber`). -/
theorem fix_mod (hp : I.field.p = p)
    {ρ : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
    {ch : I.H → Fin I.D → ZMod p} (hch : I.CocycleOK (decFp p) ρ ch)
    {T : Submodule (ZMod p) (Fin I.D → ZMod p)} (hPT : I.Psp (decFp p) ≤ T)
    (hT : ∀ g, T.map (Matrix.toLin' (I.L ρ g)) ≤ T) {u v : I.H} {x y : Fin I.D → ZMod p}
    (hu : (I.L ρ u).mulVec x + ch u - y ∈ T)
    (huv : (I.L ρ (u * v)).mulVec x + ch (u * v) - y ∈ T) :
    (I.L ρ v).mulVec x + ch v - x ∈ T := by
  have e1 := hPT (hch.2.1 u v)
  have key : (I.L ρ u).mulVec ((I.L ρ v).mulVec x + ch v - x) =
      ((I.L ρ (u * v)).mulVec x + ch (u * v) - y) - ((I.L ρ u).mulVec x + ch u - y) -
        (ch (u * v) - (ch u + (I.L ρ u).mulVec (ch v))) := by
    rw [L_mul I ρ hp, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add]
    abel
  have h1 : (I.L ρ u).mulVec ((I.L ρ v).mulVec x + ch v - x) ∈ T := by
    rw [key]; exact T.sub_mem (T.sub_mem huv hu) e1
  have h2 := hT u⁻¹ (Submodule.mem_map_of_mem h1)
  rwa [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← L_mul I ρ hp, inv_mul_cancel, L_one I ρ hp,
    Matrix.one_mulVec] at h2

end FixMod

/-! ### The fibre hypotheses from a complete answer of the quotient call -/

section FibHyp

variable {R : RootPar} {f : CallSt} {F : List FVec}

theorem mem_of_forall₂ {m : ℕ} {gs : List (List ℕ)} {gs' : List (Equiv.Perm (Fin m))}
    (h : List.Forall₂ (PermRep m) gs gs') {l : List ℕ} (hl : l ∈ gs) {σ : Equiv.Perm (Fin m)}
    (hσ : PermRep m l σ) : σ ∈ gs' := by
  induction h with
  | nil => simp at hl
  | cons hab _ ih =>
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [hσ.unique hab]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hl)

/-- **The hypotheses of the fibre call hold after a complete answer `a ⟨gs⟩` of the quotient
call** (`rewrite:step-flag`): `a` sends `x` to `y` modulo `⟨F⟩`, and `⟨gs⟩` is the stabilizer of
`x + ⟨F⟩`. -/
theorem fibHyp_of_post_quotCall (hf : Pre f R) (hF : SubOK R f F) {a : List ℕ}
    {gs : List (List ℕ)} (hpost : Post (quotCall f F) R (some (a, gs))) : FibHyp R f F a gs := by
  obtain ⟨⟨a', ha, ha_mem, ha_tr, gs', hgs, hgs_mem, hcl⟩, hlen⟩ := hpost
  have hq := pre_quotCall hf hF
  have hPF := hF.P_le' hf
  have hinv := hF.inv' hf
  have : Fact (pOf f).Prime := fact_prime hf
  refine ⟨hF, ⟨a', ha, ha_mem⟩, permsOK_of_forall₂ hgs,
    fun l hl σ hσ => hgs_mem σ (mem_of_forall₂ hgs hl hσ), hlen a gs rfl, ?_, ?_⟩
  · intro ρ ch hρ hch h hh
    have hchq : (instM (quotCall f F) R.m).CocycleOK (decFp (pOf (quotCall f F))) ρ ch :=
      ⟨hch.1, fun g h => hPF (hch.2.1 g h), fun j hj σ hσ => hPF (hch.2.2 j hj σ hσ)⟩
    obtain ⟨h', hh', hmem⟩ := ha_tr ρ ch hρ hchq
    have : h = h' := Subtype.ext ((hh.unique ha).trans hh'.symm)
    subst this
    exact hmem
  · intro ρ ch hρ hch h hh
    have hchq : (instM (quotCall f F) R.m).CocycleOK (decFp (pOf (quotCall f F))) ρ ch :=
      ⟨hch.1, fun g h => hPF (hch.2.1 g h), fun j hj σ hσ => hPF (hch.2.2 j hj σ hσ)⟩
    rw [← closure_eq_genGroup hgs] at hh
    obtain ⟨-, hah⟩ := (hcl h.1).1 hh
    obtain ⟨u, hu, hmu⟩ : ∃ u : (instM f R.m).H, u.1 = a' ∧
        ((instM f R.m).L ρ u).mulVec (decVec (decFp (pOf f)) (instM f R.m).D (instM f R.m).x) +
          ch u - decVec (decFp (pOf f)) (instM f R.m).D (instM f R.m).y ∈
            spanVecs (decFp (pOf f)) (instM f R.m).D F := ha_tr ρ ch hρ hchq
    obtain ⟨w, hw, hmw⟩ : ∃ w : (instM f R.m).H, w.1 = a' * @id (Equiv.Perm (Fin R.m)) h.1 ∧
        ((instM f R.m).L ρ w).mulVec (decVec (decFp (pOf f)) (instM f R.m).D (instM f R.m).x) +
          ch w - decVec (decFp (pOf f)) (instM f R.m).D (instM f R.m).y ∈
            spanVecs (decFp (pOf f)) (instM f R.m).D F := hah ρ ch hρ hchq
    have hw' : w = u * h := Subtype.ext (by rw [hw, Subgroup.coe_mul, hu]; rfl)
    subst hw'
    exact fix_mod (I := instM f R.m) (p := pOf f) rfl hch hPF (fun g => hinv ρ hρ g) hmu hmw

end FibHyp

end GroupIso.Deg2.Alg2
