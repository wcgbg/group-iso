import GroupIso.Classical.Alg.Cogen.W17.FixOut
import GroupIso.Classical.Alg.Cogen.W5.UnivPoly
import GroupIso.GroupIsoSec.ModuleTransport.ListMat

/-!
# The symmetric-square model `T/A` of a symplectic factor in explicit coordinates

A helper for `W19CogenTy.factorEnvCover_spOmega` (`family:general-linear-symplectic-unitary-tensor-squares`, `family:representation-reduction`),
namespace `GroupIso.W20CogenSpO`. For a symplectic factor `Sp_{2m}(K)` in characteristic two the
injective `I_W = T/A = Sym²_K V` of `family:sp-injectives` cannot be mapped to the
degree-two part `M₂` modulo its fixed vectors with a kernel of natural or trivial modules: every
equivariant map `T/A → T/Kω` kills the class of `Σ_i e_i ⊗ f_i`, which spans a nonsplit extension
of the trivial module by `Γ/A ≅ V^{[1]}` (an invariant quadratic form would split it). So the
target model of a symplectic factor contains `T/A` itself, a square summand of kind `T/A` (allowed
for symplectic factors by the table of `family:binary-target-models`), in addition to `M₂/M₂^D`.

The answer `symOut I fd` presents `T/A` in the flattened coordinates of its model (so `toModel`
is the identity): the model has one summand `Mat(n, L)²` of kind `3` (`T/A`), over the presented
field `L` of the factor `a` of the block, with the natural coordinates `E` of the field data
(`W4Cogen.FieldDataOK`) on both sides. The module `E = I` is `F_p^N`, `N = 2 n² f`,
`f = [L : F_p]`, with

* the numerator spanned by the unit vectors of the first copy (`symNum`);
* the denominator spanned by the flattened `θ^t (E_{xy} + E_{yx})` (`symDen`), that is
  `A = im(1 + τ)` in the first copy;
* the action matrix of a generator `g` (`symAct`): with `R = E g E⁻¹` the matrix of `ρ(g)` in the
  power-basis coordinates (`rhoL`), the entry in row `(x, y, t)` and column `(u, v, s)` of each copy
  is `Σ_r R_{(x,t),(u,r)} R_{(y,r),(v,s)}`, the coefficient of `θ^t` in `ρ(g)_{xu} θ^s ρ(g)_{yv}`
  (the action `A ↦ ρ(g) A ρ(g)ᵀ`).

* `facOf`, `rhoL`, `symEntry`, `symAct`, `symNum`, `symSwap`, `symDen`, `symSum`, `symOut`.
* `symOut_polyTime`.
-/

namespace GroupIso.W20CogenSpO

open Matrix GroupIso.Classical GroupIso.Classical.Alg GroupIso.Classical.W5Cogen
  GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg2 Turing.MultiTapeTM ComputableInPolyTime

/-! ### The answer -/

/-- The factor of the first entry of the first component (the factor of the block). -/
def facOf (sh : List (List (ℕ × Bool × ℕ))) : ℕ := ((sh.getD 0 []).map fun f => f.1).getD 0 0

/-- The matrix `R = E G E⁻¹` (`d × d`) of the action in the power-basis coordinates. -/
def rhoL (p d : ℕ) (E G : FMat) : FMat := matMulF p d (matMulF p d E G) (invL p d E)

/-- The row `(R_{(x,t),(u,r)})_{r < f}` for row `i = (x n + y) f + t` and column
`k = (u n + v) f + s`. -/
def symRowL (p n f : ℕ) (R : FMat) (i k : ℕ) : FVec :=
  (List.range f).map fun r => [FpLA.entry p R (i / f / n * f + i % f) (k / f / n * f + r)]

/-- The column `(R_{(y,r),(v,s)})_{r < f}` for row `i = (x n + y) f + t` and column
`k = (u n + v) f + s`. -/
def symColL (p n f : ℕ) (R : FMat) (i k : ℕ) : FVec :=
  (List.range f).map fun r => [FpLA.entry p R (i / f % n * f + r) (k / f % n * f + k % f)]

/-- The entry `Σ_{r < f} R_{(x,t),(u,r)} R_{(y,r),(v,s)}` of one copy, in row
`i = (x n + y) f + t` and column `k = (u n + v) f + s`. -/
def symEntry (p n f : ℕ) (R : FMat) (i k : ℕ) : ℕ :=
  dotRow p [symRowL p n f R i k] 0 (symColL p n f R i k) f

/-- The entry of the action matrix on the two copies (`0` across copies). -/
def symActEntry (p n f : ℕ) (R : FMat) (i k : ℕ) : ℕ :=
  if i / (n * n * f) = k / (n * n * f) then symEntry p n f R (i % (n * n * f)) (k % (n * n * f))
  else 0

/-- The action matrix on the two copies of `Mat(n, L)`, flattened (`N = 2 n² f`). -/
def symAct (p n f : ℕ) (R : FMat) : FMat :=
  (List.range (2 * (n * n * f))).map fun i => (List.range (2 * (n * n * f))).map fun k =>
    [symActEntry p n f R i k]

/-- The numerator: the unit vectors of the first copy. -/
def symNum (n f : ℕ) : List FVec := (List.range (n * n * f)).map (unitVec (2 * (n * n * f)))

/-- The coordinate `(y, x, t)` of the coordinate `k = (x n + y) f + t`. -/
def symSwap (n f k : ℕ) : ℕ := (k / f % n * n + k / f / n) * f + k % f

/-- The entry `i` of the flattened `θ^t (E_{xy} + E_{yx})`, `k = (x n + y) f + t`. -/
def symDenEntry (n f k i : ℕ) : ℕ := (if i = k then 1 else 0) + (if i = symSwap n f k then 1 else 0)

/-- The denominator: the flattened `θ^t (E_{xy} + E_{yx})` in the first copy. -/
def symDen (n f : ℕ) : List FVec :=
  (List.range (n * n * f)).map fun k => (List.range (2 * (n * n * f))).map fun i =>
    [symDenEntry n f k i]

/-- The summand: `Mat(n, L)²` of kind `3` (`T/A`) over the field `L = F_p[X]/(poly)`, with the
natural coordinates `E` of the factor `a` on both sides. -/
abbrev symSum (p a : ℕ) (poly : List ℕ) (n : ℕ) (E : FMat) : SumPres :=
  ⟨⟨p, poly⟩, n, n, some (a, false), E, some (a, false), E, 3, []⟩

/-- **The answer**: the model `T/A` of the factor `a` of the block (the first factor of the first
component), in the flattened coordinates of its model: `E = I = F_p^N` with the numerator
`symNum`, the denominator `symDen` and the action matrices `symAct` of the generators, `π` and
`toModel` the identity, no kernel, and the model with the single summand `symSum`. -/
def symOut (I : ReprRedInst) (fd : W4Cogen.FieldData) : ReprRedOut :=
  let a := facOf (shapeT I.shape)
  let e := W4Cogen.fdAt fd a
  let f := e.1.length - 1
  let N := 2 * (e.2.1 * e.2.1 * f)
  let Q : QuotPres := ⟨N, I.gens.map fun r => symAct I.p e.2.1 f
    (rhoL I.p (I.dims.getD a 0) e.2.2.1 (r.getD a [])), symNum e.2.1 f, symDen e.2.1 f⟩
  ⟨Q, Q, [], idMatL N, [], ⟨[symSum I.p a e.1 e.2.1 e.2.2.1], []⟩, idMatL N⟩

/-! ### Polynomial time -/

section PolyTime

theorem facOf_polyTime : ComputableInPolyTime facOf (encList (encList encF3)) encUnary := by
  unfold facOf
  have h0 : ComputableInPolyTime (fun sh : List (List (ℕ × Bool × ℕ)) => sh)
      (encList (encList encF3)) (encList (encList encF3)) := ComputableInPolyTime.id'
  have hz : ComputableInPolyTime (fun _ : List (List (ℕ × Bool × ℕ)) => 0)
      (encList (encList encF3)) encUnary := ComputableInPolyTime.const _
  have h1 := listGetDWithInput h0 hz []
  have h2 : ComputableInPolyTime (fun sh : List (List (ℕ × Bool × ℕ)) =>
      (sh.getD 0 []).map fun f => f.1) (encList (encList encF3)) (encList encUnary) := by
    have h3 : ComputableInPolyTime (fun c : List (ℕ × Bool × ℕ) => c.map fun f => f.1)
        (encList encF3) (encList encUnary) := by polytime
    exact h3.comp h1
  exact listGetDWithInput h2 hz 0

section Compositional

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem facOf_polyTime' {sh : γ → List (List (ℕ × Bool × ℕ))}
    (h : ComputableInPolyTime sh enc (encList (encList encF3))) :
    ComputableInPolyTime (fun x => facOf (sh x)) enc encUnary := facOf_polyTime.comp h

theorem rhoL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × FMat × FMat =>
    rhoL x.1 x.2.1 x.2.2.1 x.2.2.2) (encPair encUnary (encPair encUnary (encPair encFMat encFMat)))
    encFMat := by
  unfold rhoL
  polytime

@[fun_prop]
theorem rhoL_polyTime' {p d : γ → ℕ} {E G : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (hE : ComputableInPolyTime E enc encFMat) (hG : ComputableInPolyTime G enc encFMat) :
    ComputableInPolyTime (fun x => rhoL (p x) (d x) (E x) (G x)) enc encFMat :=
  rhoL_polyTime.comp (g := fun x => (p x, d x, E x, G x)) (hp.prod (hd.prod (hE.prod hG)))

theorem symRowL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × FMat × ℕ × ℕ =>
    symRowL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      (encPair encUnary encUnary))))) encFVec := by
  unfold symRowL
  polytime

@[fun_prop]
theorem symRowL_polyTime' {p n f i k : γ → ℕ} {R : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hR : ComputableInPolyTime R enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => symRowL (p x) (n x) (f x) (R x) (i x) (k x)) enc encFVec :=
  symRowL_polyTime.comp (g := fun x => (p x, n x, f x, R x, i x, k x))
    (hp.prod (hn.prod (hf.prod (hR.prod (hi.prod hk)))))

theorem symColL_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × FMat × ℕ × ℕ =>
    symColL x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      (encPair encUnary encUnary))))) encFVec := by
  unfold symColL
  polytime

@[fun_prop]
theorem symColL_polyTime' {p n f i k : γ → ℕ} {R : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hR : ComputableInPolyTime R enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => symColL (p x) (n x) (f x) (R x) (i x) (k x)) enc encFVec :=
  symColL_polyTime.comp (g := fun x => (p x, n x, f x, R x, i x, k x))
    (hp.prod (hn.prod (hf.prod (hR.prod (hi.prod hk)))))

theorem symEntry_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × FMat × ℕ × ℕ =>
    symEntry x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      (encPair encUnary encUnary))))) encUnary := by
  unfold symEntry
  polytime

@[fun_prop]
theorem symEntry_polyTime' {p n f i k : γ → ℕ} {R : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hR : ComputableInPolyTime R enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => symEntry (p x) (n x) (f x) (R x) (i x) (k x)) enc encUnary :=
  symEntry_polyTime.comp (g := fun x => (p x, n x, f x, R x, i x, k x))
    (hp.prod (hn.prod (hf.prod (hR.prod (hi.prod hk)))))

theorem symActEntry_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × FMat × ℕ × ℕ =>
    symActEntry x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encPair encFMat
      (encPair encUnary encUnary))))) encUnary := by
  unfold symActEntry
  polytime

@[fun_prop]
theorem symActEntry_polyTime' {p n f i k : γ → ℕ} {R : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hR : ComputableInPolyTime R enc encFMat)
    (hi : ComputableInPolyTime i enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => symActEntry (p x) (n x) (f x) (R x) (i x) (k x)) enc
      encUnary :=
  symActEntry_polyTime.comp (g := fun x => (p x, n x, f x, R x, i x, k x))
    (hp.prod (hn.prod (hf.prod (hR.prod (hi.prod hk)))))

theorem symAct_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × FMat =>
    symAct x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encFMat))) encFMat := by
  unfold symAct
  polytime

@[fun_prop]
theorem symAct_polyTime' {p n f : γ → ℕ} {R : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hR : ComputableInPolyTime R enc encFMat) :
    ComputableInPolyTime (fun x => symAct (p x) (n x) (f x) (R x)) enc encFMat :=
  symAct_polyTime.comp (g := fun x => (p x, n x, f x, R x)) (hp.prod (hn.prod (hf.prod hR)))

theorem symNum_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => symNum x.1 x.2)
    (encPair encUnary encUnary) (encList encFVec) := by
  unfold symNum unitVec
  polytime

theorem symDenEntry_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × ℕ × ℕ =>
    symDenEntry x.1 x.2.1 x.2.2.1 x.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary encUnary))) encUnary := by
  unfold symDenEntry symSwap
  polytime

@[fun_prop]
theorem symDenEntry_polyTime' {n f k i : γ → ℕ} (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime f enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun x => symDenEntry (n x) (f x) (k x) (i x)) enc encUnary :=
  symDenEntry_polyTime.comp (g := fun x => (n x, f x, k x, i x)) (hn.prod (hf.prod (hk.prod hi)))

theorem symDen_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ => symDen x.1 x.2)
    (encPair encUnary encUnary) (encList encFVec) := by
  unfold symDen
  polytime

end Compositional

/-- `symOut` on tuples. -/
def symOutT (x : ReprRedInst.Tuple × W4Cogen.FieldData) : ReprRedOut.Tuple :=
  let a := facOf x.1.2.2.2.1
  let e := W4Cogen.fdAt x.2 a
  let f := e.1.length - 1
  let N := 2 * (e.2.1 * e.2.1 * f)
  let G := x.1.2.2.1.map fun r => symAct x.1.1 e.2.1 f
    (rhoL x.1.1 (x.1.2.1.getD a 0) e.2.2.1 (r.getD a []))
  (((N, G, symNum e.2.1 f, symDen e.2.1 f), (N, G, symNum e.2.1 f, symDen e.2.1 f)), [],
    idMatL N, [], ⟨[symSum x.1.1 a e.1 e.2.1 e.2.2.1], []⟩, idMatL N)

theorem equivTuple_symOut (I : ReprRedInst) (fd : W4Cogen.FieldData) :
    ReprRedOut.equivTuple (symOut I fd) = symOutT (ReprRedInst.equivTuple I, fd) := rfl

/-- The encoding of the input pair, on tuples. -/
noncomputable abbrev encTF : ReprRedInst.Tuple × W4Cogen.FieldData ↪ List Bool :=
  encPair encTI W4Cogen.encFD

/-- The summand on tuples. -/
theorem symSum_tuple (p a : ℕ) (poly : List ℕ) (n : ℕ) (E : FMat) :
    symSum p a poly n E = SumPres.equivTuple.symm ((p, poly), n, n, some (a, false), E,
      some (a, false), E, 3, []) := rfl

theorem symSum_polyTime : ComputableInPolyTime (fun x : ℕ × ℕ × List ℕ × ℕ × FMat =>
    symSum x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair (encList encUnary) (encPair encUnary encFMat))))
    SumPres.enc := by
  simp only [symSum_tuple]
  polytime

section Compositional2

variable {γ : Type} {enc : γ ↪ List Bool}

@[fun_prop]
theorem symSum_polyTime' {p a n : γ → ℕ} {poly : γ → List ℕ} {E : γ → FMat}
    (hp : ComputableInPolyTime p enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hP : ComputableInPolyTime poly enc (encList encUnary))
    (hn : ComputableInPolyTime n enc encUnary) (hE : ComputableInPolyTime E enc encFMat) :
    ComputableInPolyTime (fun x => symSum (p x) (a x) (poly x) (n x) (E x)) enc SumPres.enc :=
  symSum_polyTime.comp (g := fun x => (p x, a x, poly x, n x, E x))
    (hp.prod (ha.prod (hP.prod (hn.prod hE))))

end Compositional2

theorem symOutT_polyTime : ComputableInPolyTime symOutT encTF encTO := by
  unfold symOutT
  simp only [W4Cogen.fdAt]
  have he : ComputableInPolyTime (fun x : ReprRedInst.Tuple × W4Cogen.FieldData =>
      x.2.getD (facOf x.1.2.2.2.1) ([], 0, [], [])) encTF encFE := by
    have h1 : ComputableInPolyTime (fun x : ReprRedInst.Tuple × W4Cogen.FieldData => x.2) encTF
        W4Cogen.encFD := by polytime
    have h2 : ComputableInPolyTime (fun x : ReprRedInst.Tuple × W4Cogen.FieldData =>
        facOf x.1.2.2.2.1) encTF encUnary := by polytime
    exact listGetDWithInput h1 h2 _
  have hG : ComputableInPolyTime (fun x : ReprRedInst.Tuple × W4Cogen.FieldData =>
      x.1.2.2.1.map fun r => symAct x.1.1 (x.2.getD (facOf x.1.2.2.2.1) ([], 0, [], [])).2.1
        ((x.2.getD (facOf x.1.2.2.2.1) ([], 0, [], [])).1.length - 1)
        (rhoL x.1.1 (x.1.2.1.getD (facOf x.1.2.2.2.1) 0)
          (x.2.getD (facOf x.1.2.2.2.1) ([], 0, [], [])).2.2.1 (r.getD (facOf x.1.2.2.2.1) [])))
      encTF (encList encFMat) := by
    have hfst : ComputableInPolyTime (fun q : (ReprRedInst.Tuple × W4Cogen.FieldData) ×
        List FMat => q.1) (encPair encTF (encList encFMat)) encTF :=
      ComputableInPolyTime.fst _ _
    have he' := he.comp hfst
    have hR : ComputableInPolyTime (fun q : (ReprRedInst.Tuple × W4Cogen.FieldData) ×
        List FMat => q.2.getD (facOf q.1.1.2.2.2.1) []) (encPair encTF (encList encFMat))
        encFMat := by
      have h1 : ComputableInPolyTime (fun q : (ReprRedInst.Tuple × W4Cogen.FieldData) ×
          List FMat => q.2) (encPair encTF (encList encFMat)) (encList encFMat) :=
        ComputableInPolyTime.snd _ _
      have h2 : ComputableInPolyTime (fun q : (ReprRedInst.Tuple × W4Cogen.FieldData) ×
          List FMat => facOf q.1.1.2.2.2.1) (encPair encTF (encList encFMat)) encUnary := by
        polytime
      exact listGetDWithInput h1 h2 _
    have hstep : ComputableInPolyTime (fun q : (ReprRedInst.Tuple × W4Cogen.FieldData) ×
        List FMat => symAct q.1.1.1 (q.1.2.getD (facOf q.1.1.2.2.2.1) ([], 0, [], [])).2.1
          ((q.1.2.getD (facOf q.1.1.2.2.2.1) ([], 0, [], [])).1.length - 1)
          (rhoL q.1.1.1 (q.1.1.2.1.getD (facOf q.1.1.2.2.2.1) 0)
            (q.1.2.getD (facOf q.1.1.2.2.2.1) ([], 0, [], [])).2.2.1
            (q.2.getD (facOf q.1.1.2.2.2.1) [])))
        (encPair encTF (encList encFMat)) encFMat := by
      have hd : ComputableInPolyTime (fun q : (ReprRedInst.Tuple × W4Cogen.FieldData) ×
          List FMat => q.1.1.2.1.getD (facOf q.1.1.2.2.2.1) 0)
          (encPair encTF (encList encFMat)) encUnary := by
        have h1 : ComputableInPolyTime (fun q : (ReprRedInst.Tuple × W4Cogen.FieldData) ×
            List FMat => q.1.1.2.1) (encPair encTF (encList encFMat)) (encList encUnary) := by
          polytime
        have h2 : ComputableInPolyTime (fun q : (ReprRedInst.Tuple × W4Cogen.FieldData) ×
            List FMat => facOf q.1.1.2.2.2.1) (encPair encTF (encList encFMat)) encUnary := by
          polytime
        exact listGetDWithInput h1 h2 _
      have hp : ComputableInPolyTime (fun q : (ReprRedInst.Tuple × W4Cogen.FieldData) ×
          List FMat => q.1.1.1) (encPair encTF (encList encFMat)) encUnary := by polytime
      have hpoly := (ComputableInPolyTime.fst _ _).comp he'
      have hn := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp he')
      have hE := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.snd _ _).comp he'))
      have hf := (by polytime : ComputableInPolyTime (fun l : List ℕ => l.length - 1)
        (encList encUnary) encUnary).comp hpoly
      exact symAct_polyTime' hp hn hf (rhoL_polyTime' hp hd hE hR)
    exact ComputableInPolyTime.mapWith hstep ComputableInPolyTime.id' (by polytime)
  have hS : ComputableInPolyTime (fun x : ReprRedInst.Tuple × W4Cogen.FieldData =>
      [symSum x.1.1 (facOf x.1.2.2.2.1) (x.2.getD (facOf x.1.2.2.2.1) ([], 0, [], [])).1
        (x.2.getD (facOf x.1.2.2.2.1) ([], 0, [], [])).2.1
        (x.2.getD (facOf x.1.2.2.2.1) ([], 0, [], [])).2.2.1]) encTF (encList SumPres.enc) := by
    have hp : ComputableInPolyTime (fun x : ReprRedInst.Tuple × W4Cogen.FieldData => x.1.1)
        encTF encUnary := by polytime
    have ha : ComputableInPolyTime (fun x : ReprRedInst.Tuple × W4Cogen.FieldData =>
        facOf x.1.2.2.2.1) encTF encUnary := by polytime
    have hpoly := (ComputableInPolyTime.fst _ _).comp he
    have hn := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
    have hE := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp he))
    have h1 := symSum_polyTime' hp ha hpoly hn hE
    have h2 : ComputableInPolyTime (fun s : SumPres => [s]) SumPres.enc (encList SumPres.enc) := by
      polytime
    exact h2.comp h1
  have hM := modelMk_polyTime' hS (ComputableInPolyTime.const ([] : List FVec))
  have hpoly := (ComputableInPolyTime.fst _ _).comp he
  have hn := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp he)
  have hf := (by polytime : ComputableInPolyTime (fun l : List ℕ => l.length - 1)
    (encList encUnary) encUnary).comp hpoly
  have hN := (by polytime : ComputableInPolyTime (fun x : ℕ × ℕ => 2 * (x.1 * x.1 * x.2))
    (encPair encUnary encUnary) encUnary).comp (hn.prod hf)
  have hA := symNum_polyTime.comp (hn.prod hf)
  have hB := symDen_polyTime.comp (hn.prod hf)
  have hI := idMatL_polyTime.comp hN
  have hQ := hN.prod (hG.prod (hA.prod hB))
  exact (hQ.prod hQ).prod ((ComputableInPolyTime.const _).prod
    (hI.prod ((ComputableInPolyTime.const _).prod (hM.prod hI))))

end PolyTime

/-- **`symOut` is computed in polynomial time.** -/
theorem symOut_polyTime : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
    symOut x.1 x.2) (encPair ReprRedInst.enc W4Cogen.encFD) ReprRedOut.enc := by
  have hin : ComputableInPolyTime (fun x : ReprRedInst × W4Cogen.FieldData =>
      (ReprRedInst.equivTuple x.1, x.2)) (encPair ReprRedInst.enc W4Cogen.encFD) encTF :=
    ComputableInPolyTime.of_eq fun _ => by
      simp only [encPair_apply, ReprRedInst.enc, encOfEquiv_apply]
  have hout : ComputableInPolyTime ReprRedOut.equivTuple.symm encTO ReprRedOut.enc :=
    ComputableInPolyTime.of_eq fun _ => by
      rw [ReprRedOut.enc, encOfEquiv_apply, Equiv.apply_symm_apply]
  have heq : (fun x : ReprRedInst × W4Cogen.FieldData => symOut x.1 x.2) =
      fun x => ReprRedOut.equivTuple.symm (symOutT (ReprRedInst.equivTuple x.1, x.2)) := by
    funext x
    rw [← equivTuple_symOut, Equiv.symm_apply_apply]
  rw [heq]
  exact hout.comp (symOutT_polyTime.comp hin)

end GroupIso.W20CogenSpO
