import GroupIso.ThreeTensor.TTI2.Deep.W18KerR.Flag
import GroupIso.ThreeTensor.TTI2.Deep.W17Ker.Kernel
import GroupIso.ThreeTensor.TTI2.Deep.W13Glue.KerChild

/-!
# The composition factors of the translations of `R` on a call

The composition-factor part of `struct:flag-translations` (proof of `struct:flag-translations`) on
the calls of a run, as used in "The restriction of `c` to `R`" in the proof of
`tensor:affine-normalization` (`tensor:restriction-c-r`): "The group `R` acts linearly as the
identity on `Z`, so `c|_R` is a homomorphism. Put `E := c(R)`. The cocycle identity shows that
`E` is invariant under `G = H/R`. Lemma `struct:flag-translations` says that every composition
factor of `E` occurs in a space `Hom_{F_p}(X_{a,j}, X_{a,i})` between the original flag
quotients".

* `OrigEnd f`: the algebra `∏_{a<3} End_{F_p}(U_a)` of the three modules carrying the original
  spaces (`origIdx f a`); `origSig f ρ`: the action of `H` on it; `origConj f ρ`: the conjugation
  module `h · x = ρ(h) x ρ(h)⁻¹`, whose composition factors are those of the spaces
  `Hom(X_{a,j}, X_{a,i})` between composition factors of the original spaces.
* `zRep f ρ`: the linear action of `H` on `Z` (`QTMTInst.L`).
* `jAlg_orig_nil`: the span `J` of the `ρ(r) - 1`, `r ∈ R` (`W17Ker.rSub`), is nilpotent: `R`
  acts trivially on the factors of a composition series of each original space (`struct:flag-translations`, `R ≤ 1 + I`).
* `kerR_span_inv`, `kerR_compFactors`: on a call with `P = 0`, irreducible arguments and the
  invariant `W13Glue.KerI`, the span `E` of the translations of `R` is `H`-invariant, and each of
  its composition factors is isomorphic to a composition factor of `origConj f ρ`.

Not a numbered environment; all proved.
-/

namespace GroupIso.W18KerR

open Matrix GroupIso.Classical
open GroupIso.Deg2.Alg (CallSt pOf)
open GroupIso.ThreeTensor.TTI (rootShape)
open GroupIso.ThreeTensor.TTI2

/-- **The algebra `∏_{a<3} End_{F_p}(U_a)`** of the modules carrying the original spaces. -/
abbrev OrigEnd (f : CallSt) : Type :=
  (a : Fin 3) → Matrix (Fin (f.1.d (origIdx f a))) (Fin (f.1.d (origIdx f a))) (ZMod (pOf f))

/-- The action of `H` on the original spaces, in `OrigEnd f`. -/
def origSig (f : CallSt)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))) :
    f.1.H →* OrigEnd f :=
  MonoidHom.pi fun a => ρ (origIdx f a)

theorem origSig_apply (f : CallSt)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))) (h : f.1.H)
    (a : Fin 3) : origSig f ρ h a = ρ (origIdx f a) h := rfl

/-- **The conjugation module `∏_a End_{F_p}(U_a)`** of the original spaces: its composition
factors are those of the spaces `Hom_{F_p}(X_{a,j}, X_{a,i})` (`struct:flag-translations`, `tensor:restriction-c-r`). -/
noncomputable def origConj (f : CallSt)
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))) :
    Representation (ZMod (pOf f)) f.1.H (OrigEnd f) :=
  conjRep (pOf f) (origSig f ρ)

/-- **The linear action of `H` on `Z`** (the matrices `QTMTInst.L`). -/
noncomputable def zRep (f : CallSt) [Fact f.1.field.p.Prime]
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))) :
    Representation (ZMod (pOf f)) f.1.H (Fin f.1.D → ZMod (pOf f)) :=
  GroupIso.Deg2.Alg.Lend f.1 ρ rfl

theorem zRep_apply (f : CallSt) [Fact f.1.field.p.Prime]
    (ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))) (h : f.1.H)
    (v : Fin f.1.D → ZMod (pOf f)) : zRep f ρ h v = f.1.L ρ h *ᵥ v := rfl

section Nil

variable {f : CallSt} [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}

/-- The elements of `J` lower an invariant subspace `W` of an original space into a maximal
invariant subspace `W'` of it. -/
theorem jAlg_lowers {a : Fin 3}
    {W' W : Submodule (ZMod (pOf f)) (Fin (f.1.d (origIdx f a)) → ZMod (pOf f))}
    (hW : GroupIso.W17Ker.IrrSub ρ (origIdx f a) W' W) {x : OrigEnd f}
    (hx : x ∈ jAlg (pOf f) (origSig f ρ) (GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f)))
    {w : Fin (f.1.d (origIdx f a)) → ZMod (pOf f)} (hw : w ∈ W) : x a *ᵥ w ∈ W' := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, hr, rfl⟩ := hy
    have := hr a a.2 W' W hW w hw
    change (origSig f ρ r - 1) a *ᵥ w ∈ W'
    rwa [Pi.sub_apply, origSig_apply, Pi.one_apply, sub_mulVec, one_mulVec]
  | zero => simp
  | add y z _ _ hy hz =>
    rw [Pi.add_apply, add_mulVec]; exact W'.add_mem hy hz
  | smul c y _ hy =>
    rw [Pi.smul_apply, smul_mulVec]; exact W'.smul_mem c hy

/-- `J^n` kills every invariant subspace of dimension `n` of an original space (induction along a
maximal invariant subspace). -/
theorem jPow_kills (a : Fin 3) :
    ∀ (n : ℕ) (W : Submodule (ZMod (pOf f)) (Fin (f.1.d (origIdx f a)) → ZMod (pOf f))),
      Module.finrank (ZMod (pOf f)) W = n → GroupIso.W17Ker.Inv ρ (origIdx f a) W →
      ∀ x ∈ jAlg (pOf f) (origSig f ρ) (GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f)) ^ n,
        ∀ w ∈ W, x a *ᵥ w = 0 := by
  have := Fact.out (p := f.1.field.p.Prime)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hn hW x hx
    by_cases hb : W = ⊥
    · intro w hw
      rw [hb, Submodule.mem_bot] at hw
      simp [hw]
    obtain ⟨W', hW'⟩ := GroupIso.W17Ker.exists_irrSub hW hb
    have hlt : Module.finrank (ZMod (pOf f)) W' < n :=
      hn ▸ Submodule.finrank_lt_finrank_of_lt hW'.2.2.1
    have hx' : x ∈ jAlg (pOf f) (origSig f ρ) (GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f)) ^
        (Module.finrank (ZMod (pOf f)) W' + 1) := jPow_anti (by omega) (by omega) hx
    rw [pow_succ] at hx'
    refine Submodule.mul_induction_on hx' ?_ ?_
    · intro y hy z hz w hw
      rw [Pi.mul_apply, ← mulVec_mulVec]
      exact ih _ hlt W' rfl hW'.1 y hy _ (jAlg_lowers hW' hz hw)
    · intro y z hy hz w hw
      rw [Pi.add_apply, add_mulVec, hy w hw, hz w hw, add_zero]

/-- **`J` is nilpotent**: `R` acts trivially on the composition factors of the original spaces
(`struct:flag-translations`: `R ≤ 1 + I` with `I` nilpotent). -/
theorem jAlg_orig_nil : ∃ m,
    jAlg (pOf f) (origSig f ρ) (GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f)) ^ m = ⊥ := by
  refine ⟨f.1.d (origIdx f 0) + f.1.d (origIdx f 1) + f.1.d (origIdx f 2) + 1, ?_⟩
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  funext a
  rcases Nat.eq_zero_or_pos (f.1.d (origIdx f a)) with h0 | hpos
  · exact Matrix.ext fun i => absurd i.2 (by omega)
  have hle : f.1.d (origIdx f a) ≤
      f.1.d (origIdx f 0) + f.1.d (origIdx f 1) + f.1.d (origIdx f 2) + 1 := by
    fin_cases a <;> simp <;> omega
  have hxa := jPow_kills (ρ := ρ) a _ ⊤ (by simp) (fun _ => le_top) x
    (jPow_anti hpos hle hx)
  ext i j
  have := congrFun (hxa (Pi.single j 1) Submodule.mem_top) i
  rw [mulVec_single_one] at this
  simpa using this

end Nil

section Trans

variable {f : CallSt} [Fact f.1.field.p.Prime]
  {ρ : (i : ℕ) → f.1.H →* Matrix (Fin (f.1.d i)) (Fin (f.1.d i)) (ZMod (pOf f))}
  {ch : f.1.H → Fin f.1.D → ZMod (pOf f)}

/-- The translations on `R`: additive, equivariant, and zero on the elements acting trivially on
the original spaces (`tensor:restriction-c-r` and `W13Glue.KerI`). -/
theorem kerR_tau (hs : f.1.shape = rootShape) (hP : f.1.Psp (decFp (pOf f)) = ⊥)
    (hk : GroupIso.W13Glue.KerI f) (hρ : f.1.RepOK (decFp (pOf f)) ρ)
    (hch : f.1.CocycleOK (decFp (pOf f)) ρ ch) (hirr : ∀ k < 3, IrredArg f k) :
    (∀ r ∈ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f),
      ∀ r' ∈ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f), ch (r * r') = ch r + ch r') ∧
    (∀ g, ∀ r ∈ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f),
      ch (g * r * g⁻¹) = zRep f ρ g (ch r)) ∧
    (∀ r ∈ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f), origSig f ρ r = 1 → ch r = 0) := by
  have hmul : ∀ g h, ch (g * h) = ch g + f.1.L ρ g *ᵥ ch h := by
    intro g h
    have := hch.2.1 g h
    rwa [hP, Submodule.mem_bot, sub_eq_zero] at this
  have hL : ∀ r ∈ GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f), f.1.L ρ r = 1 := fun r hr =>
    GroupIso.W13Glue.L_eq_one hs fun j hj =>
      GroupIso.W17Ker.rSub_trivial hk hρ hch hj (hirr j hj) hr
  have hL1 : f.1.L ρ 1 = 1 := GroupIso.Deg2.Alg.L_one f.1 ρ rfl
  have h1 : ch 1 = 0 := by
    have e := hmul 1 1
    rw [mul_one, hL1, one_mulVec] at e
    have : ch 1 + ch 1 - ch 1 = ch 1 - ch 1 := by rw [← e]
    simpa using this
  refine ⟨fun r hr r' _ => by rw [hmul, hL r hr, one_mulVec], fun g r hr => ?_,
    fun r hr hσ => ?_⟩
  · rw [zRep_apply, hmul (g * r), hmul g r, GroupIso.Deg2.Alg.L_mul f.1 ρ rfl, hL r hr,
      mul_one, add_right_comm, ← hmul, mul_inv_cancel, h1, zero_add]
  · have h := (hk ρ hρ ch hch r fun i hi => by
      have := congrFun hσ ⟨i, hi⟩
      rwa [origSig_apply] at this).2
    rwa [hP, Submodule.mem_bot] at h

/-- **The span of the translations of `R` is `H`-invariant** (`tensor:restriction-c-r`). -/
theorem kerR_span_inv (hs : f.1.shape = rootShape) (hP : f.1.Psp (decFp (pOf f)) = ⊥)
    (hk : GroupIso.W13Glue.KerI f) (hρ : f.1.RepOK (decFp (pOf f)) ρ)
    (hch : f.1.CocycleOK (decFp (pOf f)) ρ ch) (hirr : ∀ k < 3, IrredArg f k) (g : f.1.H) :
    ∀ x ∈ Submodule.span (ZMod (pOf f)) (ch '' (GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f))),
      zRep f ρ g x ∈
        Submodule.span (ZMod (pOf f)) (ch '' (GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f))) := by
  obtain ⟨-, hconj, -⟩ := kerR_tau hs hP hk hρ hch hirr
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨r, hr, rfl⟩ := hy
    rw [← hconj g r hr]
    exact Submodule.subset_span ⟨_, (GroupIso.W17Ker.rSub_normal _).conj_mem r hr g, rfl⟩
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

/-- **The composition factors of the translations of `R` occur in the spaces
`Hom_{F_p}(X_{a,j}, X_{a,i})`** (`struct:flag-translations`, as used at
`tensor:restriction-c-r`): on a call with `P = 0`, irreducible arguments and the invariant `W13Glue.KerI`,
every simple subquotient of the span `E` of the translations of `R` (`W17Ker.rSub`) is isomorphic
to a simple subquotient of the conjugation module `∏_a End_{F_p}(U_a)` of the original spaces. -/
theorem kerR_compFactors (hs : f.1.shape = rootShape) (hP : f.1.Psp (decFp (pOf f)) = ⊥)
    (hk : GroupIso.W13Glue.KerI f) (hρ : f.1.RepOK (decFp (pOf f)) ρ)
    (hch : f.1.CocycleOK (decFp (pOf f)) ρ ch) (hirr : ∀ k < 3, IrredArg f k)
    {N P : Submodule (ZMod (pOf f)) (Fin f.1.D → ZMod (pOf f))}
    (hN : N ≤ Submodule.span (ZMod (pOf f)) (ch '' (GroupIso.W17Ker.rSub (ρ := ρ) (origIdx f))))
    (hsq : IsSimpleSubquot (zRep f ρ) N P) :
    ∃ N' P' : Submodule (ZMod (pOf f)) (OrigEnd f), IsSimpleSubquot (origConj f ρ) N' P' ∧
      SubquotIso (k := ZMod (pOf f)) (W' := OrigEnd f) (zRep f ρ) N P (origConj f ρ) N' P' := by
  obtain ⟨hadd, hconj, hker⟩ := kerR_tau hs hP hk hρ hch hirr
  exact flag_translations (GroupIso.W17Ker.rSub_normal _) hadd hconj hker jAlg_orig_nil hsq hN

end Trans

end GroupIso.W18KerR
