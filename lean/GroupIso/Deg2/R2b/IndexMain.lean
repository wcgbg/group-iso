import GroupIso.Deg2.R2b.IndexIrred
import GroupIso.Deg2.R2b.IndexGroup
import GroupIso.Algo.FqLinAlg.Spec

/-!
# The index of a selected classical product

`selected_index_aux` is `GroupIso.Deg2.R2b.selected_index` (`lem:multiplicity-bound` with `κ = 1`,
`lem:multiplicity-bound`, proof of `lem:multiplicity-bound`, in the form used by `transport:joint-core`), with the natural action written as `natRep` (the action of
`GroupIso.Deg2.R2b.natMatB`). It is proved here from the cited axioms
`GroupIso.Cited.kleidmanLiebeck90_classical_quasisimple` and
`GroupIso.Cited.steinberg60_out_classical` (and the irreducibility of the natural modules,
`GroupIso.Deg2.R2bIndex.classical_natural_irreducible`, proved without citation).

Proof (`lem:multiplicity-bound`), with `C₁ = 1` and `c = c_Ste + 2`. Let `V = ⊕_{i ∈ act} F_p^{d_i}`
(`dim V ≤ d`), `G = A` and `D = π(∏_t T_t)`. Write `y_t = n_t f_t` for the `F_p`-dimension of the
natural module of `T_t`, `|K_t| = p^{f_t}`.

* `[A : D] ≤ r^r · ∏_t |Out(T_t/Z(T_t))| · |C_A(D)|`, the product over the `r` factors with
  nontrivial image (`index_range_le`; the `T_t` are quasisimple by
  `GroupIso.Cited.kleidmanLiebeck90_classical_quasisimple`).
* Every such factor has a natural or dual summand in some active block, and the summands of a
  block have total dimension `d_i` (through the additive isomorphism `e`), so `Σ_t y_t ≤ d`
  (`lem:multiplicity-bound`: "charged to distinct selected block supports").
* `p^{C_* d} < |T_t/Z(T_t)| ≤ |K_t|^{n_t²} ≤ p^{y_t²}`, so `d < y_t²`, hence `r < y_t` and
  `r^r ≤ 2^{Σ_t y_t} ≤ p^d` (`lem:multiplicity-bound`).
* `|Out(T_t/Z(T_t))| ≤ |K_t|^{c n_t} = p^{c y_t}` (`GroupIso.Cited.steinberg60_out_classical`), so
  the product is at most `p^{c d}` (`lem:multiplicity-bound`).
* `C_A(D)` embeds in the commutant of `D` on `V`, and `V` is spanned by simple `D`-submodules on
  each of which `D` takes more than `p^{dim V}` values (`summand_mem_sSup`), so `|C_A(D)| ≤ p^d`
  (`commutant_card_le`, `lem:multiplicity-bound`).
-/

namespace GroupIso.Deg2.R2bIndex

open Module GroupIso.MatrixGroup Matrix

/-- A valid presented field has `p^f` elements. -/
theorem natCard_fieldPres {F : FieldPres} (hF : F.Valid) : Nat.card F.K = F.p ^ F.deg := by
  have : Fact F.p.Prime := ⟨hF.prime⟩
  rw [Nat.card_congr (FqLA.coord hF).toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-! ### Block-diagonal matrices acting on the active blocks -/

section Blocks

variable {p m : ℕ} {dm : ℕ → ℕ} {act : ℕ → Prop}

/-- The active part `⊕_{i ∈ act} F_p^{d_i}`. -/
abbrev ActV (p m : ℕ) (dm : ℕ → ℕ) (act : ℕ → Prop) : Type :=
  (i : {i : Fin m // act i}) → Fin (dm i) → ZMod p

/-- The action of a block-diagonal matrix on the active blocks. -/
def blk (a : (i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ) :
    Module.End (ZMod p) (ActV p m dm act) where
  toFun v i := ((a i : Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))) *ᵥ v i
  map_add' _ _ := funext fun _ => mulVec_add _ _ _
  map_smul' c _ := funext fun _ => mulVec_smul _ c _

theorem blk_apply (a : (i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ)
    (v : ActV p m dm act) (i : {i : Fin m // act i}) :
    blk a v i = ((a i : Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))) *ᵥ v i := rfl

theorem blk_mul (a b : (i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ) :
    blk (act := act) (a * b) = blk a * blk b := by
  apply LinearMap.ext
  intro v
  funext i
  show ((a * b) i : Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p)) *ᵥ v i =
    (a i : Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p)) *ᵥ
      ((b i : Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p)) *ᵥ v i)
  rw [Pi.mul_apply, Units.val_mul, mulVec_mulVec]

open Classical in
/-- `dim V = Σ_{i ∈ act} d_i`. -/
theorem finrank_actV [Fact p.Prime] :
    finrank (ZMod p) (ActV p m dm act) = ∑ i : {i : Fin m // act i}, dm i := by
  simp [ActV, Module.finrank_pi_fintype]

open Classical in
theorem sum_active_eq : ∑ i : {i : Fin m // act i}, dm i =
    ∑ i ∈ (Finset.range m).filter (fun i => act i), dm i := by
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun i => if act i then dm i else 0),
    ← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun i => by simp) (fun i : Fin m => dm i)).symm

end Blocks

/-! ### The classical factors -/

section Factor

variable {F : FieldPres} (hF : F.Valid) {p : ℕ} (hFp : F.p = p)
include hF

theorem finite_fieldPres : Finite F.K :=
  Nat.finite_of_card_ne_zero (by rw [natCard_fieldPres hF]; exact pow_ne_zero _ hF.prime.ne_zero)

include hFp in
/-- **The dimension of a large classical factor** (`lem:multiplicity-bound`: `C_* d < f_j a_j²`): if
`p^N < |T/Z(T)|` for `T ≤ GL(a, K)`, `|K| = p^f`, then `N < (a f)²`, since
`|T/Z(T)| ≤ |GL(a, K)| ≤ p^{f a²}`. -/
theorem lt_dim_sq {a : ℕ} (T : Subgroup (GL (Fin a) F.K)) {N : ℕ}
    (hN : p ^ N < Nat.card (↥T ⧸ Subgroup.center ↥T)) : N < (a * F.deg) * (a * F.deg) := by
  have : Finite F.K := finite_fieldPres hF
  have : Finite (Matrix (Fin a) (Fin a) F.K) := inferInstanceAs (Finite (Fin a → Fin a → F.K))
  have : Finite (GL (Fin a) F.K) := Finite.of_injective _ Units.val_injective
  have h1 : Nat.card (↥T ⧸ Subgroup.center ↥T) ≤ Nat.card T :=
    Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective)
  have h2 : Nat.card T ≤ Nat.card (GL (Fin a) F.K) :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have h3 : Nat.card (GL (Fin a) F.K) ≤ Nat.card (Matrix (Fin a) (Fin a) F.K) :=
    Nat.card_le_card_of_injective _ Units.val_injective
  have h4 : Nat.card (Matrix (Fin a) (Fin a) F.K) = p ^ (F.deg * (a * a)) := by
    show Nat.card (Fin a → Fin a → F.K) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, natCard_fieldPres hF, hFp, ← pow_mul,
      ← pow_mul]
  have h5 := hN.trans_le (h1.trans (h2.trans (h3.trans h4.le)))
  have h6 : N < F.deg * (a * a) := (Nat.pow_lt_pow_iff_right hF.prime.one_lt).1 (hFp ▸ h5)
  have hd := hF.deg_pos
  calc N < F.deg * (a * a) := h6
    _ ≤ (a * F.deg) * (a * F.deg) := by nlinarith

/-- A classical factor in the stable range is quasisimple
(`GroupIso.Cited.kleidmanLiebeck90_classical_quasisimple`). -/
theorem quasisimple_factor {a : ℕ} {T : Subgroup (GL (Fin a) F.K)}
    (hT : IsClassicalMatrixGroup 64 32 T) : IsQuasisimple T := by
  have : Fact F.p.Prime := ⟨hF.prime⟩
  have : Fact (Irreducible F.toPoly) := ⟨hF.irreducible⟩
  have : Finite F.K := finite_fieldPres hF
  let _ : Fintype F.K := Fintype.ofFinite _
  exact GroupIso.Cited.kleidmanLiebeck90_classical_quasisimple F.K a T
    (isClassicalMatrixGroup_le (Nat.zero_le _) hT)

include hFp in
/-- **The outer automorphisms of a classical factor** (`lem:multiplicity-bound`,
`GroupIso.Cited.steinberg60_out_classical`): `|Out(T/Z(T))| ≤ |K|^{c a} = p^{c a f}`. -/
theorem outCard_factor_le {c : ℕ}
    (hc : ∀ (K : Type) [Field K] [Fintype K] (a : ℕ) (T : Subgroup (GL (Fin a) K)),
      IsClassicalMatrixGroup 64 0 T →
      (MulAut.conj : T ⧸ Subgroup.center T →* MulAut (T ⧸ Subgroup.center T)).range.index ≤
        Fintype.card K ^ (c * a))
    {a : ℕ} {T : Subgroup (GL (Fin a) F.K)} (hT : IsClassicalMatrixGroup 64 32 T) :
    outCard (↥T ⧸ Subgroup.center ↥T) ≤ p ^ (c * (a * F.deg)) := by
  have : Fact F.p.Prime := ⟨hF.prime⟩
  have : Fact (Irreducible F.toPoly) := ⟨hF.irreducible⟩
  have : Finite F.K := finite_fieldPres hF
  let _ : Fintype F.K := Fintype.ofFinite _
  have h := hc F.K a T (isClassicalMatrixGroup_le (Nat.zero_le _) hT)
  rw [Fintype.card_eq_nat_card, natCard_fieldPres hF] at h
  unfold outCard
  refine h.trans (le_of_eq ?_)
  rw [hFp, ← pow_mul]
  ring_nf

end Factor

/-! ### The summands and the centraliser -/

section Main

variable {p m : ℕ} {dm : ℕ → ℕ} {act : ℕ → Prop} {k : ℕ} {Fd : Fin k → FieldPres}
  {n : Fin k → ℕ} {T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K)}

/-- The hypothesis of `selected_index` on the active blocks: through an additive isomorphism `e`,
the image of `π` acts on the `i`-th block as a direct sum of natural or dual modules. -/
def NatSummands (p m : ℕ) (dm : ℕ → ℕ) (act : ℕ → Prop) (k : ℕ) (Fd : Fin k → FieldPres)
    (n : Fin k → ℕ) (T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K))
    (π : ((t : Fin k) → ↥(T t)) →* ((i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ)) :
    Prop :=
  ∀ i : Fin m, act i →
    ∃ (m' : ℕ) (fac : Fin m' → Fin k) (dual : Fin m' → Bool)
      (e : (Fin (dm i) → ZMod p) ≃+ ((s : Fin m') → Fin (n (fac s)) → (Fd (fac s)).K)),
      ∀ x v, e (((π x i : (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ) :
          Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p)).mulVec v) =
        fun s => (natRep (dual s) ((x (fac s) : GL (Fin (n (fac s))) (Fd (fac s)).K))).mulVec
          (e v s)

open Classical in
/-- **The selected factors are charged to distinct summands** (`lem:multiplicity-bound`): if every
factor `t ∈ S` acts nontrivially, then `Σ_{t ∈ S} n_t f_t ≤ Σ_{i ∈ act} d_i`. A factor acting
nontrivially acts on some active block (the image of `π` is trivial on the other blocks), where it
must have a summand; and the summands of the `i`-th block have dimensions adding up to `d_i`
(through `e`). -/
theorem sum_factor_dims_le [hp : Fact p.Prime]
    (A : Subgroup ((i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ))
    (hA : ∀ a ∈ A, ∀ i : Fin m, ¬ act i → a i = 1)
    (π : ((t : Fin k) → ↥(T t)) →* ((i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ))
    (hT : ∀ t, (Fd t).Valid ∧ (Fd t).p = p) (hle : π.range ≤ A)
    (hnat : NatSummands p m dm act k Fd n T π) (S : Finset (Fin k))
    (hS : ∀ t ∈ S, ∃ g : T t, π (Pi.mulSingle t g) ≠ 1) :
    ∑ t ∈ S, n t * (Fd t).deg ≤ ∑ i : {i : Fin m // act i}, dm i := by
  classical
  choose m' fac dual e he using hnat
  let U := Σ i : {i : Fin m // act i}, Fin (m' i.1 i.2)
  let facU : U → Fin k := fun u => fac u.1.1 u.1.2 u.2
  let y : Fin k → ℕ := fun t => n t * (Fd t).deg
  have hblock : ∀ i : {i : Fin m // act i}, ∑ s, y (fac i.1 i.2 s) = dm i := by
    intro i
    have h1 := Nat.card_congr (e i.1 i.2).toEquiv
    have h2 : ∀ s, Nat.card (Fin (n (fac i.1 i.2 s)) → (Fd (fac i.1 i.2 s)).K) =
        p ^ y (fac i.1 i.2 s) := by
      intro s
      rw [Nat.card_fun, Nat.card_fin, natCard_fieldPres (hT _).1, (hT _).2, ← pow_mul, mul_comm]
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin, Nat.card_pi] at h1
    simp only [h2, Finset.prod_pow_eq_pow_sum] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  have hsurj : ∀ t ∈ S, ∃ u : U, facU u = t := by
    intro t ht
    obtain ⟨g, hg⟩ := hS t ht
    set x : (t : Fin k) → ↥(T t) := Pi.mulSingle t g with hx
    obtain ⟨i, hi⟩ : ∃ i, π x i ≠ 1 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hg (funext h)
    have hact : act i := by
      by_contra hna
      exact hi (hA _ (hle ⟨x, rfl⟩) i hna)
    by_contra hno
    simp only [not_exists] at hno
    apply hi
    apply Units.ext
    apply Matrix.ext_iff_mulVec.2
    intro v
    apply (e i hact).injective
    rw [he i hact x v, Units.val_one, one_mulVec]
    funext s
    have hs : fac i hact s ≠ t := fun h => hno ⟨⟨i, hact⟩, s⟩ h
    have : x (fac i hact s) = 1 := by
      rw [hx]; exact Pi.mulSingle_eq_of_ne (M := fun t => ↥(T t)) hs g
    rw [this]
    simp
  calc ∑ t ∈ S, y t
      ≤ ∑ t ∈ S, ∑ u ∈ Finset.univ.filter (fun u => facU u = t), y (facU u) := by
        refine Finset.sum_le_sum fun t ht => ?_
        obtain ⟨u, hu⟩ := hsurj t ht
        have := Finset.single_le_sum (f := fun u => y (facU u))
          (s := Finset.univ.filter (fun u => facU u = t)) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)
        simpa [hu] using this
    _ ≤ ∑ t, ∑ u ∈ Finset.univ.filter (fun u => facU u = t), y (facU u) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ => Nat.zero_le _
    _ = ∑ u, y (facU u) := Finset.sum_fiberwise _ _ _
    _ = ∑ i : {i : Fin m // act i}, ∑ s, y (fac i.1 i.2 s) := Fintype.sum_sigma _
    _ = ∑ i : {i : Fin m // act i}, dm i := Finset.sum_congr rfl fun i _ => hblock i

/-- **The centraliser of the selected product** (`lem:multiplicity-bound`). `C_A(D)` embeds in the
commutant of `D` on the active blocks `V` (an element of `A` is determined by its active blocks),
and `V` is spanned by simple `D`-submodules on each of which `D` takes more than
`p^{dim V}` values: each natural or dual summand is spanned by such submodules
(`summand_mem_sSup`), as `p^{dim V} ≤ p^{C_* d} < |T_t/Z(T_t)|`. So `|C_A(D)| ≤ p^{dim V} ≤ p^d`
(`commutant_card_le`). -/
theorem centralizer_card_le [hp : Fact p.Prime] {d Cstar : ℕ} (hC : 1 ≤ Cstar)
    (hdimV : finrank (ZMod p) (ActV p m dm act) ≤ d)
    (A : Subgroup ((i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ))
    (hA : ∀ a ∈ A, ∀ i : Fin m, ¬ act i → a i = 1)
    (π : ((t : Fin k) → ↥(T t)) →* ((i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ))
    (hT : ∀ t, (Fd t).Valid ∧ (Fd t).p = p ∧ IsClassicalMatrixGroup 64 32 (T t) ∧
      p ^ (Cstar * d) < Nat.card (↥(T t) ⧸ Subgroup.center ↥(T t)))
    (hnat : NatSummands p m dm act k Fd n T π) :
    Nat.card {c : A // ∀ x, (c : (i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ) *
      π x = π x * c} ≤ p ^ d := by
  classical
  let Amb := (i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ
  let V := ActV p m dm act
  let Γ := (t : Fin k) → ↥(T t)
  let σ : Γ → Module.End (ZMod p) V := fun x => blk (π x)
  let 𝒮 : Set (Submodule (ZMod p) V) := {X | SimpleSub σ X ∧
    Nat.card (ZMod p) ^ finrank (ZMod p) V < Nat.card (Set.range fun γ => fun v : X => σ γ v)}
  have htop : sSup 𝒮 = ⊤ := by
    choose m' fac dual e he using hnat
    -- the summand embeddings
    let jmap : (i : {i : Fin m // act i}) → (s : Fin (m' i.1 i.2)) →
        ((Fin (n (fac i.1 i.2 s)) → (Fd (fac i.1 i.2 s)).K) →+ V) := fun i s =>
      ((AddMonoidHom.single (fun i : {i : Fin m // act i} => Fin (dm i) → ZMod p) i).comp
        (e i.1 i.2).symm.toAddMonoidHom).comp
        (AddMonoidHom.single (fun s => Fin (n (fac i.1 i.2 s)) → (Fd (fac i.1 i.2 s)).K) s)
    have hjmap : ∀ i s y, jmap i s y = Pi.single i ((e i.1 i.2).symm (Pi.single s y)) :=
      fun i s y => rfl
    have hmem : ∀ i s y, jmap i s y ∈ sSup 𝒮 := by
      intro i s
      set t := fac i.1 i.2 s
      intro y
      have hFt := (hT t).1
      have : Fact (Fd t).p.Prime := ⟨hFt.prime⟩
      have : Fact (Irreducible (Fd t).toPoly) := ⟨hFt.irreducible⟩
      have : Finite (Fd t).K := finite_fieldPres hFt
      let _ : Fintype (Fd t).K := Fintype.ofFinite _
      have hσj : ∀ (γ : Γ) (y : Fin (n t) → (Fd t).K),
          σ γ (jmap i s y) =
            jmap i s (natRep (dual i.1 i.2 s) (γ t : GL (Fin (n t)) (Fd t).K) *ᵥ y) := by
        intro γ y
        rw [hjmap, hjmap]
        have h1 : ((π γ i.1 : Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))) *ᵥ
            (e i.1 i.2).symm (Pi.single s y) =
            (e i.1 i.2).symm
              (Pi.single s (natRep (dual i.1 i.2 s) (γ t : GL (Fin (n t)) (Fd t).K) *ᵥ y)) := by
          apply (e i.1 i.2).injective
          rw [he i.1 i.2 γ, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
          funext s'
          exact Pi.apply_single (fun s' w => natRep (dual i.1 i.2 s')
            (γ (fac i.1 i.2 s') : GL (Fin (n (fac i.1 i.2 s'))) (Fd (fac i.1 i.2 s')).K) *ᵥ w)
            (fun _ => mulVec_zero _) s y s'
        rw [← h1]
        funext i'
        exact Pi.apply_single (fun (i' : {i : Fin m // act i}) (w : Fin (dm i') → ZMod p) =>
          ((π γ i'.1 : Matrix (Fin (dm i')) (Fin (dm i')) (ZMod p))) *ᵥ w)
          (fun _ => mulVec_zero _) i _ i'
      have hinj : Function.Injective (jmap i s) := by
        intro y y' h
        rw [hjmap, hjmap] at h
        exact Pi.single_injective _ ((e i.1 i.2).symm.injective (Pi.single_injective _ h))
      have hB : Nat.card (ZMod p) ^ finrank (ZMod p) V <
          Nat.card (↥(T t) ⧸ Subgroup.center ↥(T t)) := by
        rw [Nat.card_zmod]
        refine lt_of_le_of_lt (Nat.pow_le_pow_right hp.out.pos ?_) (hT t).2.2.2
        exact hdimV.trans (Nat.le_mul_of_pos_left _ hC)
      exact summand_mem_sSup (T := T t) (dual := dual i.1 i.2 s) (hT t).2.2.1
        (quasisimple_factor hFt (hT t).2.2.1) σ (fun γ : Γ => γ t)
        (fun g => ⟨Pi.mulSingle t g, by simp⟩) (jmap i s) hinj hσj _ hB y
    rw [eq_top_iff]
    intro v _
    rw [← Finset.univ_sum_single v]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hdec : Pi.single i (v i) = ∑ s, jmap i s (e i.1 i.2 (v i) s) := by
      let F : (((s : Fin (m' i.1 i.2)) → Fin (n (fac i.1 i.2 s)) → (Fd (fac i.1 i.2 s)).K)) →+ V :=
        (AddMonoidHom.single (fun i : {i : Fin m // act i} => Fin (dm i) → ZMod p) i).comp
          (e i.1 i.2).symm.toAddMonoidHom
      have hF : ∀ s y, jmap i s y = F (Pi.single s y) := fun s y => rfl
      simp only [hF]
      rw [← map_sum, Finset.univ_sum_single]
      simp [F]
    rw [hdec]
    exact Submodule.sum_mem _ fun s _ => hmem i s _
  have hcomm := commutant_card_le 𝒮 (fun X hX => hX.1) htop (fun X hX => hX.2)
  let Φ : {c : A // ∀ x, (c : Amb) * π x = π x * c} →
      {L : Module.End (ZMod p) V // ∀ γ v, L (σ γ v) = σ γ (L v)} := fun c =>
    ⟨blk (c.1 : Amb), fun γ v => by
      have h := congrArg (blk (act := act)) (c.2 γ)
      rw [blk_mul, blk_mul] at h
      exact LinearMap.congr_fun h v⟩
  have hΦ : Function.Injective Φ := by
    intro c c' h
    have hL : blk (act := act) (c.1 : Amb) = blk (c'.1 : Amb) := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    funext i
    by_cases hi : act i
    · apply Units.ext
      apply Matrix.ext_iff_mulVec.2
      intro w
      have := congrFun (LinearMap.congr_fun hL (Pi.single ⟨i, hi⟩ w)) ⟨i, hi⟩
      simpa [blk_apply] using this
    · rw [hA _ c.1.2 i hi, hA _ c'.1.2 i hi]
  calc _ ≤ Nat.card {L : Module.End (ZMod p) V // ∀ γ v, L (σ γ v) = σ γ (L v)} := by
        have : Finite (Module.End (ZMod p) V) := Module.finite_of_finite (ZMod p)
        exact Nat.card_le_card_of_injective Φ hΦ
    _ ≤ Nat.card (ZMod p) ^ finrank (ZMod p) V := hcomm
    _ ≤ p ^ d := by
        rw [Nat.card_zmod]
        exact Nat.pow_le_pow_right hp.out.pos hdimV

end Main

/-! ### The index bound -/

open Classical in
/-- **The index of a selected classical product** (`lem:multiplicity-bound` with `κ = 1`,
`lem:multiplicity-bound`, proof of `lem:multiplicity-bound`, in the form used by `transport:joint-core`): the statement of `GroupIso.Deg2.R2b.selected_index`, with the natural or dual action
written as `natRep`. See the module docstring for the proof. -/
theorem selected_index_aux : ∃ C₁ : ℕ, ∀ Cstar ≥ C₁, ∃ cst : ℕ,
    ∀ (p d : ℕ), p.Prime → ∀ (m : ℕ) (dm : ℕ → ℕ) (act : ℕ → Prop),
      ∑ i ∈ (Finset.range m).filter (fun i => act i), dm i ≤ d →
      ∀ A : Subgroup ((i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ),
      (∀ a ∈ A, ∀ i : Fin m, ¬ act i → a i = 1) →
      ∀ (k : ℕ) (Fd : Fin k → FieldPres) (n : Fin k → ℕ)
        (T : (t : Fin k) → Subgroup (GL (Fin (n t)) (Fd t).K))
        (π : ((t : Fin k) → ↥(T t)) →*
          ((i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ)),
      (∀ t, (Fd t).Valid ∧ (Fd t).p = p ∧ IsClassicalMatrixGroup 64 32 (T t) ∧
        p ^ (Cstar * d) < Nat.card (↥(T t) ⧸ Subgroup.center ↥(T t))) →
      π.range ≤ A →
      (∀ a ∈ A, ∀ x ∈ π.range, a * x * a⁻¹ ∈ π.range) →
      (∀ i : Fin m, act i →
        ∃ (m' : ℕ) (fac : Fin m' → Fin k) (dual : Fin m' → Bool)
          (e : (Fin (dm i) → ZMod p) ≃+ ((s : Fin m') → Fin (n (fac s)) → (Fd (fac s)).K)),
          ∀ x v, e (((π x i : (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ) :
              Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p)).mulVec v) =
            fun s => (natRep (dual s) ((x (fac s) : GL (Fin (n (fac s))) (Fd (fac s)).K))).mulVec
              (e v s)) →
      (π.range.subgroupOf A).index ≤ p ^ (cst * d) := by
  obtain ⟨c, hc⟩ := GroupIso.Cited.steinberg60_out_classical
  refine ⟨1, fun Cstar hC => ⟨c + 2, ?_⟩⟩
  intro p d hp m dm act hdim A hA k Fd n T π hT hle hnorm hnat
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 := hp.two_le
  let Amb := (i : Fin m) → (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ
  have hTq : ∀ t, IsQuasisimple ↥(T t) := fun t => quasisimple_factor (hT t).1 (hT t).2.2.1
  -- the finite group `G = A` and the corestriction of `π`
  have : ∀ i : Fin m, Finite (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p))ˣ := fun i => by
    have : Finite (Matrix (Fin (dm i)) (Fin (dm i)) (ZMod p)) :=
      inferInstanceAs (Finite (Fin (dm i) → Fin (dm i) → ZMod p))
    exact Finite.of_injective _ Units.val_injective
  have : Finite A := inferInstance
  let π' : ((t : Fin k) → ↥(T t)) →* A := π.codRestrict A (fun x => hle ⟨x, rfl⟩)
  have hrange : π.range.subgroupOf A = π'.range := by
    ext a
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
  have hnorm' : ∀ a : A, ∀ x ∈ π'.range, a * x * a⁻¹ ∈ π'.range := by
    rintro a _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hnorm a a.2 (π x) ⟨x, rfl⟩
    exact ⟨y, Subtype.ext hy⟩
  have hidx := index_range_le hTq π' hnorm'
  rw [hrange]
  set S := nontrivFactors π'
  let y : Fin k → ℕ := fun t => n t * (Fd t).deg
  have hdimV : finrank (ZMod p) (ActV p m dm act) ≤ d := by
    rw [finrank_actV, sum_active_eq]; exact hdim
  -- the factors with nontrivial image are charged to distinct summands
  have hSdim : ∑ t ∈ S, y t ≤ d := by
    refine (sum_factor_dims_le A hA π (fun t => ⟨(hT t).1, (hT t).2.1⟩) hle hnat S
      fun t ht => ?_).trans ((sum_active_eq).le.trans hdim)
    have hne := mem_nontrivFactors.1 ht
    unfold factorQ at hne
    rw [Ne, MonoidHom.range_eq_bot_iff] at hne
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hne
    refine ⟨g, fun h => hg ?_⟩
    exact Subtype.ext h
  -- the factors are large
  have hy2 : ∀ t, d < y t * y t := fun t =>
    lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hC) (lt_dim_sq (hT t).1 (hT t).2.1 (T t) (hT t).2.2.2)
  -- permutations of the factors
  have hr : S.card ^ S.card ≤ p ^ d := by
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0, pow_zero]; exact Nat.one_le_pow _ _ hp.pos
    obtain ⟨t₀, ht₀, hmin⟩ := S.exists_min_image y (Finset.card_pos.1 hpos)
    have hrt : S.card * y t₀ ≤ d := by
      have := Finset.card_nsmul_le_sum S y (y t₀) (fun t ht => hmin t ht)
      rw [smul_eq_mul] at this
      exact this.trans hSdim
    have hr_lt : S.card < y t₀ := by
      by_contra h
      rw [not_lt] at h
      have h1 := hy2 t₀
      have h2 : y t₀ * y t₀ ≤ S.card * y t₀ := Nat.mul_le_mul_right _ h
      omega
    calc S.card ^ S.card = ∏ _t ∈ S, S.card := (Finset.prod_const _).symm
      _ ≤ ∏ t ∈ S, 2 ^ y t := Finset.prod_le_prod fun t ht =>
          ((hr_lt.trans_le (hmin t ht)).trans Nat.lt_two_pow_self).le
      _ = 2 ^ ∑ t ∈ S, y t := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ p ^ d := (Nat.pow_le_pow_left hp2 _).trans (Nat.pow_le_pow_right hp.pos hSdim)
  -- outer automorphisms of the factors
  have hout : ∏ t ∈ S, outCard (↥(T t) ⧸ Subgroup.center ↥(T t)) ≤ p ^ (c * d) := by
    calc ∏ t ∈ S, outCard (↥(T t) ⧸ Subgroup.center ↥(T t)) ≤ ∏ t ∈ S, p ^ (c * y t) :=
          Finset.prod_le_prod fun t _ => outCard_factor_le (hT t).1 (hT t).2.1 hc (hT t).2.2.1
      _ = p ^ (c * ∑ t ∈ S, y t) := by rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      _ ≤ p ^ (c * d) := Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left _ hSdim)
  -- the centraliser
  have hcent : Nat.card {c : A // ∀ g ∈ π'.range, c * g = g * c} ≤ p ^ d := by
    refine le_trans ?_ (centralizer_card_le hC hdimV A hA π (fun t => hT t) hnat)
    refine Nat.card_le_card_of_injective
      (fun c => ⟨c.1, fun x => congrArg Subtype.val (c.2 (π' x) ⟨x, rfl⟩)⟩) ?_
    intro c c' h
    have h' := congrArg Subtype.val h
    exact Subtype.ext h'
  calc π'.range.index ≤ S.card ^ S.card *
        (∏ t ∈ S, outCard (↥(T t) ⧸ Subgroup.center ↥(T t))) *
        Nat.card {c : A // ∀ g ∈ π'.range, c * g = g * c} := hidx
    _ ≤ p ^ d * p ^ (c * d) * p ^ d := Nat.mul_le_mul (Nat.mul_le_mul hr hout) hcent
    _ = p ^ ((c + 2) * d) := by rw [← pow_add, ← pow_add]; ring_nf

end GroupIso.Deg2.R2bIndex
