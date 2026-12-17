import GroupIso.W4DMisc.AffOps
import GroupIso.GroupIsoSec.AddKer.Spec
import GroupIso.GroupIsoSec.AddKer.Alg

/-!
# Removing translations of a linear kernel: instances and the algorithm

`transport:translation-kernel`, restated in Appendix A, `transport:translation-kernel`, with
proof of `transport:translation-kernel`.

The setting of `app:preliminary-translation-kernel`: a group `G` acts on `W = F_p^d` by `α_h(w) = ρ̂_h(w) + c_h`
with `c` a 1-cocycle; `λ : G → J` is a surjective homomorphism onto a finite group `J` whose kernel
`K_lin` acts trivially on `W` (`ρ̂_u = 1`); `τ(u) = c_u` on `K_lin` and `E = τ(K_lin)`. "The
computational input consists of the actions and `λ` on generators, generators of `K_lin`, and lifts
in `G` of generators of `J`", and the complete transporter from `0 + E` to `y + E` in `J`.

`TKInst` models this input with permutation groups (`conventions.md`): `G = ⟨gens⟩ ≤ Sym(m)`,
`J = ⟨jgens⟩ ≤ Sym(mJ)`; `act[s] = (c_s, ρ̂_s)` on the generators of `G`, `lam[s] = λ(s)`;
`lifts[i] ∈ G` with `λ(lifts[i]) = jgens[i]`; `kgens` generate `K_lin`; the point `y`; and the
answer `qout` for the quotient transporter `Trans_J(0 + E, y + E)` in the `TransOut` format
(a witness and generators of the source stabilizer `Stab_J(0 + E)`).

The algorithm `tkAlg` follows the proof (`transport:translation-kernel`):

1. `cOf`: the translation `c_h` of an element `h ∈ G`, by a straight-line program from
   membership (`sims71_membership`) evaluated on the affine data (`W4DMisc.affEval`);
2. `kerInst`: the instance of `struct:additive-kernel` for `τ` on `K_lin = ⟨kgens⟩`, whose answer
   gives a basis `b_i` of `E`, lifts `h_i ∈ K_lin` with `τ(h_i) = b_i`, and generators of `ker τ`;
3. `liftJ`: a lift `h ∈ G` of an element of `J` (membership in `J`, the program evaluated on the
   lifts, `permEval`);
4. `corr z`: the element `u = Π h_i^{c_i} ∈ K_lin` with `τ(u) = z` for `z ∈ E` (coefficients by
   linear algebra);
5. the witness `g₀ = u₀ h₀` with `τ(u₀) = y - c_{h₀}`, and the generators `u_s h_s` with
   `τ(u_s) = -c_{h_s}` for the generators `s̄` of `Stab_J(0 + E)`, together with generators of
   `ker τ`.
-/

namespace GroupIso.F1Prelim

open GroupIso.Deg2 GroupIso.Deg2.Alg2 GroupIso.W4DMisc GroupIso.GroupIsoSec
  GroupIso.GroupIsoSec.AddKer Turing.MultiTapeTM

/-! ### The instance format -/

/-- An instance of the algorithmic part of `transport:translation-kernel`. -/
structure TKInst where
  /-- The degree of `G = ⟨gens⟩ ≤ Sym(m)`. -/
  m : ℕ
  gens : List (List ℕ)
  /-- `W = F_p^d`. -/
  p : ℕ
  d : ℕ
  /-- `act[s] = (c_s, ρ̂_s)`: the affine action on the generators. -/
  act : List AData
  /-- The degree of `J = ⟨jgens⟩ ≤ Sym(mJ)`. -/
  mJ : ℕ
  /-- `lam[s] = λ(s)` on the generators of `G`. -/
  lam : List (List ℕ)
  jgens : List (List ℕ)
  /-- `lifts[i] ∈ G` with `λ(lifts[i]) = jgens[i]`. -/
  lifts : List (List ℕ)
  /-- Generators of `K_lin = ker λ`. -/
  kgens : List (List ℕ)
  /-- The target point `y ∈ W`. -/
  y : FVec
  /-- The complete transporter from `0 + E` to `y + E` in `J`. -/
  qout : TransOut

namespace TKInst

/-- Instances as tuples. -/
abbrev Tuple : Type :=
  ℕ × List (List ℕ) × ℕ × ℕ × List AData × ℕ × List (List ℕ) × List (List ℕ) ×
    List (List ℕ) × List (List ℕ) × FVec × TransOut

/-- Instances as tuples. -/
def equivTuple : TKInst ≃ Tuple where
  toFun I := (I.m, I.gens, I.p, I.d, I.act, I.mJ, I.lam, I.jgens, I.lifts, I.kgens, I.y, I.qout)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2.2.1,
    t.2.2.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The tuple encoding. -/
abbrev encT : Tuple ↪ List Bool :=
  encPair encUnary (encPair encPermLs (encPair encUnary (encPair encUnary
    (encPair (encList encAData) (encPair encUnary (encPair encPermLs (encPair encPermLs
      (encPair encPermLs (encPair encPermLs (encPair encFVec QTMTInst.encOut))))))))))

/-- The encoding of instances. -/
noncomputable def enc : TKInst ↪ List Bool := encOfEquiv equivTuple encT

variable (I : TKInst)

/-- The group `G`. -/
abbrev G : Subgroup (Equiv.Perm (Fin I.m)) := genGroup I.m I.gens

/-- The group `J`. -/
abbrev J : Subgroup (Equiv.Perm (Fin I.mJ)) := genGroup I.mJ I.jgens

/-- The linear part `ρ̂` has the listed matrices on the generators. -/
def RepOK (ρ : I.G →* Matrix (Fin I.d) (Fin I.d) (ZMod I.p)) : Prop :=
  HomOnGens I.gens (I.act.map fun a => decMat (decFp I.p) I.d I.d a.2) ρ

/-- `c` is a 1-cocycle for `ρ̂` with the listed translations on the generators. -/
def CocOK (ρ : I.G →* Matrix (Fin I.d) (Fin I.d) (ZMod I.p)) (c : I.G → Fin I.d → ZMod I.p) :
    Prop :=
  (∀ g h, c (g * h) = c g + (ρ g).mulVec (c h)) ∧
    ∀ (j : ℕ) (hj : j < I.gens.length) (σ : Equiv.Perm (Fin I.m)) (hσ : PermRep I.m I.gens[j] σ),
      c ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hj) hσ⟩ =
        decVec (decFp I.p) I.d (I.act.getD j ([], [])).1

/-- `λ : G → J` has the listed values on the generators, is onto `J`, and maps the listed lifts
to the generators of `J`. -/
def LamOK (lam : I.G →* Equiv.Perm (Fin I.mJ)) : Prop :=
  HomOnGens I.gens (I.lam.map (decPerm I.mJ)) lam ∧ lam.range = I.J ∧
    ∀ (i : ℕ) (hi : i < I.lifts.length) (g : I.G), PermRep I.m I.lifts[i] g.1 →
      lam g = decPerm I.mJ (I.jgens.getD i [])

/-- The image `E = τ(K_lin)` of the translations of the linear kernel. -/
def E (c : I.G → Fin I.d → ZMod I.p) (lam : I.G →* Equiv.Perm (Fin I.mJ)) :
    Submodule (ZMod I.p) (Fin I.d → ZMod I.p) :=
  Submodule.span (ZMod I.p) {v | ∃ u : I.G, lam u = 1 ∧ c u = v}

/-- The quotient transporter `Trans_J(0 + E, y + E) = {λ(h) : c_h - y ∈ E}`. -/
def QT (c : I.G → Fin I.d → ZMod I.p) (lam : I.G →* Equiv.Perm (Fin I.mJ)) :
    Set (Equiv.Perm (Fin I.mJ)) :=
  {j | ∃ h : I.G, lam h = j ∧ c h - decVec (decFp I.p) I.d I.y ∈ I.E c lam}

/-- The hypotheses of the lemma on the data: `kgens` generate `K_lin = ker λ`, `K_lin` acts
trivially on `W`, and `qout` is the complete quotient transporter. -/
def Props (ρ : I.G →* Matrix (Fin I.d) (Fin I.d) (ZMod I.p)) (c : I.G → Fin I.d → ZMod I.p)
    (lam : I.G →* Equiv.Perm (Fin I.mJ)) : Prop :=
  (∀ g, g ∈ genGroup I.m I.kgens ↔ ∃ h : I.G, h.1 = g ∧ lam h = 1) ∧
    (∀ h : I.G, lam h = 1 → ρ h = 1) ∧ TransOutSpec I.J (I.QT c lam) I.qout

/-- Validity: well-formed data, an affine action and a homomorphism `λ` with the listed values
exist, and for every such data the hypotheses of the lemma hold. (The data are determined by
their values on the generators.) -/
def Valid : Prop :=
  I.p.Prime ∧ PermsOK I.m I.gens ∧ I.act.length = I.gens.length ∧
    (∀ a ∈ I.act, WellFormedVec I.p 1 I.d a.1 ∧ WellFormedMat I.p 1 I.d I.d a.2) ∧
    PermsOK I.mJ I.jgens ∧ I.lam.length = I.gens.length ∧ PermsOK I.mJ I.lam ∧
    I.lifts.length = I.jgens.length ∧ (∀ l ∈ I.lifts, ∃ σ, PermRep I.m l σ ∧ σ ∈ I.G) ∧
    (∀ l ∈ I.kgens, ∃ σ, PermRep I.m l σ ∧ σ ∈ I.G) ∧ WellFormedVec I.p 1 I.d I.y ∧
    (∃ ρ c lam, I.RepOK ρ ∧ I.CocOK ρ c ∧ I.LamOK lam) ∧
    ∀ ρ c lam, I.RepOK ρ → I.CocOK ρ c → I.LamOK lam → I.Props ρ c lam

/-- The affine transporter `Trans_{G,α}(0, y) = {h ∈ G : c_h = y}`. -/
def GT (c : I.G → Fin I.d → ZMod I.p) : Set (Equiv.Perm (Fin I.m)) :=
  {g | ∃ hg : g ∈ I.G, c ⟨g, hg⟩ = decVec (decFp I.p) I.d I.y}

/-- The specification: the complete transporter `Trans_{G,α}(0, y)`, with generators of its full
source stabilizer `Stab_{G,α}(0)`. -/
def Spec (out : TransOut) : Prop :=
  ∀ ρ c, I.RepOK ρ → I.CocOK ρ c → TransOutSpec I.G (I.GT c) out

end TKInst

/-! ### The algorithm -/

/-- The group `G` as a `PermGrp`. -/
def gGrp (I : TKInst) : PermGrp := ⟨I.m, I.gens⟩

/-- The group `J` as a `PermGrp`. -/
def jGrp (I : TKInst) : PermGrp := ⟨I.mJ, I.jgens⟩

/-- The membership program (empty when not a member). -/
def memSLP (memb : PermGrp × List ℕ → Option SLP) (P : PermGrp) (σ : List ℕ) : SLP :=
  (memb (P, σ)).getD ⟨[], []⟩

/-- The affine data `(c_h, ρ̂_h)` of a listed element `h ∈ G`. -/
def elemData (memb : PermGrp × List ℕ → Option SLP) (I : TKInst) (σ : List ℕ) : AData :=
  (affEval (I.p, I.d) I.act (memSLP memb (gGrp I) σ)).headD (affOne (I.p, I.d))

/-- The translation `c_h` of a listed element `h ∈ G`, in normal form. -/
def cOf (memb : PermGrp × List ℕ → Option SLP) (I : TKInst) (σ : List ℕ) : FVec :=
  FpA.normVecP I.p I.d (elemData memb I σ).1

/-- The instance of `struct:additive-kernel` for `τ(u) = c_u` on `K_lin = ⟨kgens⟩`. -/
def kerInst (memb : PermGrp × List ℕ → Option SLP) (I : TKInst) : AddKerInst :=
  ⟨I.m, I.kgens, I.p, I.d, I.kgens.map (cOf memb I)⟩

/-- Evaluation of a straight-line program on listed permutations. -/
def permEval (m : ℕ) (gens : List (List ℕ)) (P : SLP) : List (List ℕ) :=
  GroupIso.GroupIsoSec.CohomAlg2.slpEval (fun m : ℕ => List.range m) mulN invN m gens P

/-- A lift in `G` of a listed element of `J`. -/
def liftJ (memb : PermGrp × List ℕ → Option SLP) (I : TKInst) (a : List ℕ) : List ℕ :=
  (permEval I.m I.lifts (memSLP memb (jGrp I) a)).headD (List.range I.m)

/-- The correction `u = Π h_i^{c_i} ∈ K_lin` with `τ(u) = z`, from the answer `ao` of
`struct:additive-kernel`. -/
def corr (ao : AddKerInst.Out) (I : TKInst) (z : FVec) : List ℕ :=
  wordN I.m ao.2.1 (coefK I.p I.d ao.1 z)

/-- A stabilizer generator `u_s h_s`: the lift `h_s` of `s̄`, corrected by `τ(u_s) = -c_{h_s}`. -/
def fixS (memb : PermGrp × List ℕ → Option SLP) (ao : AddKerInst.Out) (I : TKInst)
    (s : List ℕ) : List ℕ :=
  mulN I.m (corr ao I (FpA.vecNegP I.p I.d (cOf memb I (liftJ memb I s)))) (liftJ memb I s)

/-- The witness `g₀ = u₀ h₀`: the lift `h₀` of `a`, corrected by `τ(u₀) = y - c_{h₀}`. -/
def fixW (memb : PermGrp × List ℕ → Option SLP) (ao : AddKerInst.Out) (I : TKInst)
    (a : List ℕ) : List ℕ :=
  mulN I.m (corr ao I (FpA.vecAddP I.p I.d I.y (FpA.vecNegP I.p I.d (cOf memb I (liftJ memb I a)))))
    (liftJ memb I a)

/-- **The algorithm of `transport:translation-kernel`**, from a membership algorithm `memb` and a
normal closure algorithm `nc`. -/
def tkAlg (memb : PermGrp × List ℕ → Option SLP) (nc : PermGrp × List (List ℕ) → ElemsOut)
    (I : TKInst) : TransOut :=
  I.qout.map fun ag =>
    (fixW memb (addKerAlg nc (kerInst memb I)) I ag.1,
      ag.2.map (fixS memb (addKerAlg nc (kerInst memb I)) I) ++
        (addKerAlg nc (kerInst memb I)).2.2)

end GroupIso.F1Prelim
