import GroupIso.Deg2.Classical
import GroupIso.Deg2.Alg.Sem

/-!
# The classical instance of a core call: the transporter correspondence

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`: "The quotient passed to the
classical solver" and "If a surjection `λ : D̃ ↠ D` is used, pull the input affine action back
… `Trans_{D̃, α̃}(x', y') = λ⁻¹(Trans_{D, α_D}(x', y'))`"), for Step L2 of `quadratic:completion`
(`quadratic:step-classical`). Not a numbered environment.

Let `J` be the instance of a call (group `G`, linear action `L_J`, cocycle `ĉ`) and `I` a second
instance (group `H_I`, action `L_I`), with homomorphisms `θ : G → A`, `μ : H_I → A` such that
`L_J` factors through `θ`, the elements of `ker θ` translate into `P_J`, and `μ(H_I) ≤ θ(G)`.
Suppose a linear bijection `T : Z_J → Z_I` maps `N_J, P_J` onto `N_I, P_I`, the points `x_J, y_J`
to `x_I, y_I` modulo `P_I`, and, for every generator `g_k` of `H_I`, there is `u ∈ G` with
`θ(u) = μ(g_k)`, `L_I(g_k) T = T L_J(u)` and `c_I[k] ≡ T ĉ(u)` modulo `P_I` (the coordinates of
the expanded tensor module, and the translation of a lift). Then:

* `inter_all`: `L_I(h) T = T L_J(g)` whenever `θ(g) = μ(h)`;
* `invariant_I`, `cocycleOK_I`, `P_le_N_I`, `x_mem_I`, `y_mem_I`: `I` satisfies the promises of
  `def:QTMT` (invariance of `P ≤ N`, a cocycle, the points in `N`);
* `trans_iff`: `h ∈ Trans_I` exactly when `μ(h) = θ(g)` for some `g ∈ Trans_J` (the transporter
  of `I` is the full preimage of that of the call, `transport:quadratic-terminal`).

`ClassicalPre` lists the conditions of `ClassicalQTMTInst.Valid` other than these promises, and
`valid_of_pre` assembles them.
-/

namespace GroupIso.W4R4

open GroupIso.Deg2 GroupIso.Deg2.Alg Matrix

/-! ### The conditions of `ClassicalQTMTInst.Valid` other than the promises -/

/-- The conditions of `ClassicalQTMTInst.Valid` other than the five promises of `def:QTMT` that
`valid_of_pre` derives (`P ≤ N`, invariance, a cocycle, `x, y ∈ N`): well-formedness, a
representation, the degree, the budgets, the central product, the stable range, the cover and the
labels of the argument spaces. -/
structure ClassicalPre (I : ClassicalQTMTInst) : Prop where
  prime : I.qtmt.field.p.Prime
  field : I.qtmt.field = FieldPres.prime I.qtmt.field.p
  perms : PermsOK I.qtmt.m I.qtmt.gens
  reps_len : I.qtmt.reps.length = I.qtmt.gens.length
  reps_wf : ∀ r ∈ I.qtmt.reps, r.length = I.qtmt.dims.length ∧
    ∀ i < I.qtmt.dims.length,
      WellFormedMat I.qtmt.field.p I.qtmt.field.deg (I.qtmt.d i) (I.qtmt.d i) (r.getD i [])
  rep : ∃ ρ, I.qtmt.RepOK (decFp I.qtmt.field.p) ρ
  factors : ∀ c ∈ I.qtmt.shape, ∀ f ∈ c, f.idx < I.qtmt.dims.length
  degree : I.qtmt.shape.degree ≤ 2
  vecs_wf : ∀ v ∈ I.qtmt.P ++ I.qtmt.N ++ I.qtmt.c ++ [I.qtmt.x, I.qtmt.y],
    WellFormedVec I.qtmt.field.p I.qtmt.field.deg I.qtmt.D v
  qbudget : I.qtmt.field.p ^ (I.qtmt.field.deg * I.qtmt.dims.sum) ≤ I.qtmt.budget
  cp : I.cp.Valid I.qtmt.field.p
  stable : ∀ F ∈ I.cp.factors, F.Stable
  gens_len : I.qtmt.gens.length = (I.cp.factors.map fun F => F.gens.length).sum
  factorOf_len : I.factorOf.length = I.qtmt.dims.length
  factorOf_nodup : I.factorOf.Nodup
  cover : ∃ π : I.cp.Cover →* I.qtmt.H, Function.Surjective π ∧
    π.ker = I.cp.centreSubgroup ∧
    (∀ (j : I.cp.ι) (k : ℕ) (hk : k < (I.cp.factors[j]).gens.length)
        (g : ↥(I.cp.factors[j]).group),
      decMat (I.cp.factors[j]).field.dec (I.cp.factors[j]).n (I.cp.factors[j]).n
          ((I.cp.factors[j]).gens[k]) = g.1.1 →
        PermRep I.qtmt.m (I.qtmt.gens.getD (I.cp.genOffset j + k) [])
          ((π (Pi.mulSingle j g) : Equiv.Perm (Fin I.qtmt.m)))) ∧
    ∀ ρ, I.qtmt.RepOK (decFp I.qtmt.field.p) ρ → I.ActionOK π ρ
  budget : I.qtmt.field.p ^ I.cp.dim ≤ I.qtmt.budget

/-- **Validity from `ClassicalPre` and the promises of `def:QTMT`.** -/
theorem valid_of_pre {I : ClassicalQTMTInst} (h : ClassicalPre I)
    (hPN : I.qtmt.Psp (decFp I.qtmt.field.p) ≤ I.qtmt.Nsp (decFp I.qtmt.field.p))
    (hinv : ∀ ρ, I.qtmt.RepOK (decFp I.qtmt.field.p) ρ → ∀ g,
      (I.qtmt.Nsp (decFp I.qtmt.field.p)).map (Matrix.toLin' (I.qtmt.L ρ g)) ≤
          I.qtmt.Nsp (decFp I.qtmt.field.p) ∧
        (I.qtmt.Psp (decFp I.qtmt.field.p)).map (Matrix.toLin' (I.qtmt.L ρ g)) ≤
          I.qtmt.Psp (decFp I.qtmt.field.p))
    (hcoc : ∀ ρ, I.qtmt.RepOK (decFp I.qtmt.field.p) ρ →
      ∃ ch, I.qtmt.CocycleOK (decFp I.qtmt.field.p) ρ ch)
    (hx : decVec (decFp I.qtmt.field.p) I.qtmt.D I.qtmt.x ∈ I.qtmt.Nsp (decFp I.qtmt.field.p))
    (hy : decVec (decFp I.qtmt.field.p) I.qtmt.D I.qtmt.y ∈ I.qtmt.Nsp (decFp I.qtmt.field.p)) :
    I.Valid where
  qtmt := ⟨h.prime, h.field,
    { perms := h.perms
      reps_len := h.reps_len
      reps_wf := h.reps_wf
      rep := h.rep
      factors := h.factors
      degree := h.degree
      vecs_wf := h.vecs_wf
      P_le_N := hPN
      invariant := hinv
      cocycle := hcoc
      x_mem := hx
      y_mem := hy
      budget := h.qbudget }⟩
  cp := h.cp
  stable := h.stable
  gens_len := h.gens_len
  factorOf_len := h.factorOf_len
  factorOf_nodup := h.factorOf_nodup
  cover := h.cover
  budget := h.budget

/-! ### The correspondence -/

section Corr

variable {p : ℕ} [Fact p.Prime] {J I : QTMTInst} (hJ : J.field.p = p) (hI : I.field.p = p)
  {A : Type*} [Group A] (θ : J.H →* A) (μ : I.H →* A)
  {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)}
  {ρI : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
  (T : Matrix (Fin I.D) (Fin J.D) (ZMod p))

/-- An element of `θ(G)` with the image of `h`. -/
noncomputable def gOf (hμθ : μ.range ≤ θ.range) (h : I.H) : J.H :=
  Classical.choose (hμθ ⟨h, rfl⟩)

theorem gOf_spec (hμθ : μ.range ≤ θ.range) (h : I.H) : θ (gOf θ μ hμθ h) = μ h :=
  Classical.choose_spec (hμθ ⟨h, rfl⟩)

include hJ hI in
/-- **The coordinate change intertwines the two actions** whenever `θ(g) = μ(h)`: from the
generators of `H_I`, since `L_J` factors through `θ`. -/
theorem inter_all (hθL : ∀ g g' : J.H, θ g = θ g' → J.L ρ g = J.L ρ g')
    (hμθ : μ.range ≤ θ.range)
    (hgen : ∀ (k : ℕ) (hk : k < I.gens.length) (σ : Equiv.Perm (Fin I.m))
        (hσ : PermRep I.m I.gens[k] σ), ∃ g : J.H,
      θ g = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ ∧
        I.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ * T = T * J.L ρ g)
    (h : I.H) (g : J.H) (hg : θ g = μ h) : I.L ρI h * T = T * J.L ρ g := by
  obtain ⟨σ, hσ⟩ := h
  induction hσ using Subgroup.closure_induction generalizing g with
  | mem x hx =>
    obtain ⟨l, hl, hxl⟩ := hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hl
    obtain ⟨g0, hg0, hL⟩ := hgen k hk x hxl
    rw [hL, hθL g0 g (hg0.trans hg.symm)]
  | one =>
    have h1 : (⟨1, I.H.one_mem⟩ : I.H) = 1 := rfl
    rw [h1, map_one] at hg
    rw [h1, L_one I ρI hI, hθL g 1 (by rw [hg, map_one]), L_one J ρ hJ, Matrix.one_mul,
      Matrix.mul_one]
  | mul x y hx hy ihx ihy =>
    obtain ⟨g1, hg1⟩ := hμθ ⟨⟨x, hx⟩, rfl⟩
    have hg2 : θ (g1⁻¹ * g) = μ ⟨y, hy⟩ := by
      rw [map_mul, map_inv, hg1, hg, show (⟨x * y, I.H.mul_mem hx hy⟩ : I.H) =
        ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, inv_mul_cancel_left]
    have e : g = g1 * (g1⁻¹ * g) := by group
    rw [show (⟨x * y, I.H.mul_mem hx hy⟩ : I.H) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, L_mul I ρI hI,
      Matrix.mul_assoc, ihy _ hg2, ← Matrix.mul_assoc, ihx _ hg1, Matrix.mul_assoc,
      ← L_mul J ρ hJ, ← e]
  | inv x hx ih =>
    have hgi : θ g⁻¹ = μ ⟨x, hx⟩ := by
      rw [map_inv, hg, show (⟨x⁻¹, I.H.inv_mem hx⟩ : I.H) = (⟨x, hx⟩ : I.H)⁻¹ from rfl, map_inv,
        inv_inv]
    have h1 := ih _ hgi
    have hLI : I.L ρI ⟨x⁻¹, I.H.inv_mem hx⟩ * I.L ρI ⟨x, hx⟩ = 1 := by
      rw [← L_mul I ρI hI, show (⟨x⁻¹, I.H.inv_mem hx⟩ * ⟨x, hx⟩ : I.H) = 1 from
        Subtype.ext (inv_mul_cancel x), L_one I ρI hI]
    have hLJ : J.L ρ g⁻¹ * J.L ρ g = 1 := by
      rw [← L_mul J ρ hJ, inv_mul_cancel, L_one J ρ hJ]
    calc I.L ρI ⟨x⁻¹, I.H.inv_mem hx⟩ * T
        = I.L ρI ⟨x⁻¹, I.H.inv_mem hx⟩ * (T * (J.L ρ g⁻¹ * J.L ρ g)) := by
          rw [hLJ, Matrix.mul_one]
      _ = I.L ρI ⟨x⁻¹, I.H.inv_mem hx⟩ * (I.L ρI ⟨x, hx⟩ * T) * J.L ρ g := by
          rw [h1]; simp only [Matrix.mul_assoc]
      _ = T * J.L ρ g := by simp only [← Matrix.mul_assoc, hLI, Matrix.one_mul]

include hJ hI in
/-- The image under `T` of a subspace invariant under `L_J` is invariant under `L_I`. -/
theorem map_invariant (hθL : ∀ g g' : J.H, θ g = θ g' → J.L ρ g = J.L ρ g')
    (hμθ : μ.range ≤ θ.range)
    (hgen : ∀ (k : ℕ) (hk : k < I.gens.length) (σ : Equiv.Perm (Fin I.m))
        (hσ : PermRep I.m I.gens[k] σ), ∃ g : J.H,
      θ g = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ ∧
        I.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ * T = T * J.L ρ g)
    {S : Submodule (ZMod p) (Fin J.D → ZMod p)} (hS : ∀ g, ∀ v ∈ S, J.L ρ g *ᵥ v ∈ S) (h : I.H) :
    (S.map (Matrix.toLin' T)).map (Matrix.toLin' (I.L ρI h)) ≤ S.map (Matrix.toLin' T) := by
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  have e := inter_all hJ hI θ μ T hθL hμθ hgen h _ (gOf_spec θ μ hμθ h)
  refine ⟨J.L ρ (gOf θ μ hμθ h) *ᵥ v, hS _ _ hv, ?_⟩
  simp only [Matrix.toLin'_apply, Matrix.mulVec_mulVec, e]

omit [Fact p.Prime] in
/-- Two elements with the same image under `θ` have translations congruent modulo `P_J`, when
`ker θ` translates into `P_J`. -/
theorem ch_congr {ch : J.H → Fin J.D → ZMod p} (hch : J.CocycleOK (decFp p) ρ ch)
    (hJP : ∀ g, ∀ v ∈ J.Psp (decFp p), J.L ρ g *ᵥ v ∈ J.Psp (decFp p))
    (hθch : ∀ k, θ k = 1 → ch k ∈ J.Psp (decFp p)) {g g' : J.H} (he : θ g = θ g') :
    ch g' - ch g ∈ J.Psp (decFp p) := by
  have hk : θ (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, he, inv_mul_cancel]
  have h1 := hch.2.1 g (g⁻¹ * g')
  rw [mul_inv_cancel_left] at h1
  have e : ch g' - ch g = (ch g' - (ch g + J.L ρ g *ᵥ ch (g⁻¹ * g'))) +
      J.L ρ g *ᵥ ch (g⁻¹ * g') := by abel
  rw [e]
  exact (J.Psp (decFp p)).add_mem h1 (hJP g _ (hθch _ hk))

/-- The translation lift of `I` read off from that of the call: `ĉ_I(h) = T ĉ(g)` with
`θ(g) = μ(h)`. -/
noncomputable def chI (hμθ : μ.range ≤ θ.range) (ch : J.H → Fin J.D → ZMod p) (h : I.H) :
    Fin I.D → ZMod p :=
  T *ᵥ ch (gOf θ μ hμθ h)

include hJ hI in
/-- **`ĉ_I` is a translation lift of `I`** (`CocycleOK`). -/
theorem cocycleOK_I (hθL : ∀ g g' : J.H, θ g = θ g' → J.L ρ g = J.L ρ g')
    (hμθ : μ.range ≤ θ.range) {ch : J.H → Fin J.D → ZMod p} (hch : J.CocycleOK (decFp p) ρ ch)
    (hJP : ∀ g, ∀ v ∈ J.Psp (decFp p), J.L ρ g *ᵥ v ∈ J.Psp (decFp p))
    (hθch : ∀ k, θ k = 1 → ch k ∈ J.Psp (decFp p))
    (hN : I.Nsp (decFp p) = (J.Nsp (decFp p)).map (Matrix.toLin' T))
    (hP : I.Psp (decFp p) = (J.Psp (decFp p)).map (Matrix.toLin' T))
    (hgen : ∀ (k : ℕ) (hk : k < I.gens.length) (σ : Equiv.Perm (Fin I.m))
        (hσ : PermRep I.m I.gens[k] σ), ∃ g : J.H,
      θ g = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ ∧
        I.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ * T = T * J.L ρ g ∧
        decVec (decFp p) I.D (I.c.getD k []) - T *ᵥ ch g ∈ I.Psp (decFp p)) :
    I.CocycleOK (decFp p) ρI (chI θ μ T hμθ ch) := by
  have hgen' : ∀ (k : ℕ) (hk : k < I.gens.length) (σ : Equiv.Perm (Fin I.m))
      (hσ : PermRep I.m I.gens[k] σ), ∃ g : J.H,
        θ g = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ ∧
          I.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ * T = T * J.L ρ g :=
    fun k hk σ hσ => (hgen k hk σ hσ).imp fun _ h => ⟨h.1, h.2.1⟩
  have hTP : ∀ v ∈ J.Psp (decFp p), T *ᵥ v ∈ I.Psp (decFp p) := fun v hv => by
    rw [hP]; exact Submodule.mem_map.2 ⟨v, hv, by rw [Matrix.toLin'_apply]⟩
  refine ⟨fun h => ?_, fun g h => ?_, fun k hk σ hσ => ?_⟩
  · show T *ᵥ ch (gOf θ μ hμθ h) ∈ _
    rw [hN]; exact Submodule.mem_map.2 ⟨_, hch.1 _, by rw [Matrix.toLin'_apply]⟩
  · set g1 := gOf θ μ hμθ g
    set g2 := gOf θ μ hμθ h
    set g12 := gOf θ μ hμθ (g * h)
    have e1 : θ (g1 * g2) = θ g12 := by
      rw [map_mul, gOf_spec, gOf_spec, gOf_spec, map_mul]
    have hc := ch_congr θ hch hJP hθch e1
    have hint := inter_all hJ hI θ μ T hθL hμθ hgen' g g1 (gOf_spec θ μ hμθ g)
    have e : chI θ μ T hμθ ch (g * h) - (chI θ μ T hμθ ch g + I.L ρI g *ᵥ chI θ μ T hμθ ch h) =
        T *ᵥ ((ch g12 - ch (g1 * g2)) + (ch (g1 * g2) - (ch g1 + J.L ρ g1 *ᵥ ch g2))) := by
      simp only [chI, Matrix.mulVec_mulVec, hint, Matrix.mulVec_add, Matrix.mulVec_sub]
      rw [← Matrix.mulVec_mulVec]
      abel
    rw [e]
    exact hTP _ ((J.Psp (decFp p)).add_mem hc (hch.2.1 g1 g2))
  · obtain ⟨g0, hg0, -, hc0⟩ := hgen k hk σ hσ
    have he : θ g0 = θ (gOf θ μ hμθ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩) := by
      rw [hg0, gOf_spec]
    have hc := ch_congr θ hch hJP hθch he
    have e : chI θ μ T hμθ ch ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ -
        decVec (decFp p) I.D (I.c.getD k []) =
        T *ᵥ (ch (gOf θ μ hμθ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩) - ch g0) -
          (decVec (decFp p) I.D (I.c.getD k []) - T *ᵥ ch g0) := by
      simp only [chI, Matrix.mulVec_sub]; abel
    rw [e]
    exact (I.Psp (decFp p)).sub_mem (hTP _ hc) hc0

end Corr

/-! ### The transporters -/

section Trans

variable {p : ℕ} [Fact p.Prime] {J I : QTMTInst} (hJ : J.field.p = p) (hI : I.field.p = p)
  {A : Type*} [Group A] (θ : J.H →* A) (μ : I.H →* A)
  {ρ : (i : ℕ) → J.H →* Matrix (Fin (J.d i)) (Fin (J.d i)) (ZMod p)}
  {ρI : (i : ℕ) → I.H →* Matrix (Fin (I.d i)) (Fin (I.d i)) (ZMod p)}
  (T : Matrix (Fin I.D) (Fin J.D) (ZMod p))

omit [Fact p.Prime] in
/-- Membership in the transporter, for an element of the group. -/
theorem mem_trans_iff {K : QTMTInst} {ρK : (i : ℕ) → K.H →* Matrix (Fin (K.d i)) (Fin (K.d i))
    (ZMod p)} {chK : K.H → Fin K.D → ZMod p} (h : K.H) :
    h.1 ∈ K.Trans (decFp p) ρK chK ↔
      K.L ρK h *ᵥ decVec (decFp p) K.D K.x + chK h - decVec (decFp p) K.D K.y ∈
        K.Psp (decFp p) := by
  constructor
  · rintro ⟨h', hh', hm⟩
    obtain rfl : h' = h := Subtype.ext hh'
    exact hm
  · intro hm
    exact ⟨h, rfl, hm⟩

include hJ hI in
/-- **The transporter of `I` is the full preimage of that of the call** (`transport:quadratic-terminal`):
for any valid choice of representation and translation lift of `I`, `h ∈ Trans_I` exactly when
`μ(h) = θ(g)` for some `g` in the transporter of the call. -/
theorem trans_iff (hvI : I.ValidOver (decFp p) 2) (hρI : I.RepOK (decFp p) ρI)
    {chI' : I.H → Fin I.D → ZMod p} (hchI' : I.CocycleOK (decFp p) ρI chI')
    (hθL : ∀ g g' : J.H, θ g = θ g' → J.L ρ g = J.L ρ g')
    (hμθ : μ.range ≤ θ.range) {ch : J.H → Fin J.D → ZMod p} (hch : J.CocycleOK (decFp p) ρ ch)
    (hJP : ∀ g, ∀ v ∈ J.Psp (decFp p), J.L ρ g *ᵥ v ∈ J.Psp (decFp p))
    (hθch : ∀ k, θ k = 1 → ch k ∈ J.Psp (decFp p))
    (hT : Function.Injective T.mulVec)
    (hN : I.Nsp (decFp p) = (J.Nsp (decFp p)).map (Matrix.toLin' T))
    (hP : I.Psp (decFp p) = (J.Psp (decFp p)).map (Matrix.toLin' T))
    (hx : decVec (decFp p) I.D I.x - T *ᵥ decVec (decFp p) J.D J.x ∈ I.Psp (decFp p))
    (hy : decVec (decFp p) I.D I.y - T *ᵥ decVec (decFp p) J.D J.y ∈ I.Psp (decFp p))
    (hgen : ∀ (k : ℕ) (hk : k < I.gens.length) (σ : Equiv.Perm (Fin I.m))
        (hσ : PermRep I.m I.gens[k] σ), ∃ g : J.H,
      θ g = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ ∧
        I.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ * T = T * J.L ρ g ∧
        decVec (decFp p) I.D (I.c.getD k []) - T *ᵥ ch g ∈ I.Psp (decFp p))
    (h : I.H) :
    h.1 ∈ I.Trans (decFp p) ρI chI' ↔ ∃ g : J.H, g.1 ∈ J.Trans (decFp p) ρ ch ∧ θ g = μ h := by
  have hgen' : ∀ (k : ℕ) (hk : k < I.gens.length) (σ : Equiv.Perm (Fin I.m))
      (hσ : PermRep I.m I.gens[k] σ), ∃ g : J.H,
        θ g = μ ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ ∧
          I.L ρI ⟨σ, mem_genGroup_of_permRep (List.getElem_mem hk) hσ⟩ * T = T * J.L ρ g :=
    fun k hk σ hσ => (hgen k hk σ hσ).imp fun _ h => ⟨h.1, h.2.1⟩
  have hTP : ∀ v, T *ᵥ v ∈ I.Psp (decFp p) ↔ v ∈ J.Psp (decFp p) := fun v => by
    rw [hP]
    constructor
    · rintro ⟨u, hu, he⟩
      rw [Matrix.toLin'_apply] at he
      rwa [← hT he]
    · intro hv; exact Submodule.mem_map.2 ⟨v, hv, by rw [Matrix.toLin'_apply]⟩
  have hcoc := cocycleOK_I hJ hI θ μ T hθL hμθ hch hJP hθch hN hP hgen
  have hcu := cocycle_unique hvI hI hρI hchI' hcoc h
  have hIP : ∀ v ∈ I.Psp (decFp p), I.L ρI h *ᵥ v ∈ I.Psp (decFp p) := fun v hv =>
    (hvI.invariant ρI hρI h).2 (Submodule.mem_map.2 ⟨v, hv, by rw [Matrix.toLin'_apply]⟩)
  -- the defect of `h` is `T` of the defect of any `g` with `θ g = μ h`, modulo `P_I`
  have key : ∀ g : J.H, θ g = μ h →
      (h.1 ∈ I.Trans (decFp p) ρI chI' ↔ g.1 ∈ J.Trans (decFp p) ρ ch) := by
    intro g hg
    rw [mem_trans_iff, mem_trans_iff]
    have hint := inter_all hJ hI θ μ T hθL hμθ hgen' h g hg
    have hc := ch_congr θ hch hJP hθch (hg.trans (gOf_spec θ μ hμθ h).symm)
    set EI := I.L ρI h *ᵥ decVec (decFp p) I.D I.x + chI' h - decVec (decFp p) I.D I.y
    set EJ := J.L ρ g *ᵥ decVec (decFp p) J.D J.x + ch g - decVec (decFp p) J.D J.y
    have hd : EI - T *ᵥ EJ ∈ I.Psp (decFp p) := by
      have e : EI - T *ᵥ EJ =
          I.L ρI h *ᵥ (decVec (decFp p) I.D I.x - T *ᵥ decVec (decFp p) J.D J.x) +
            (chI' h - chI θ μ T hμθ ch h) + T *ᵥ (ch (gOf θ μ hμθ h) - ch g) -
            (decVec (decFp p) I.D I.y - T *ᵥ decVec (decFp p) J.D J.y) := by
        simp only [EI, EJ, chI, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec, hint]
        abel
      rw [e]
      exact (I.Psp (decFp p)).sub_mem ((I.Psp (decFp p)).add_mem
        ((I.Psp (decFp p)).add_mem (hIP _ hx) hcu) ((hTP _).2 hc)) hy
    constructor
    · intro hE
      refine (hTP _).1 ?_
      have e : T *ᵥ EJ = EI - (EI - T *ᵥ EJ) := by abel
      rw [e]; exact (I.Psp (decFp p)).sub_mem hE hd
    · intro hE
      have e : EI = (EI - T *ᵥ EJ) + T *ᵥ EJ := by abel
      rw [e]; exact (I.Psp (decFp p)).add_mem hd ((hTP _).2 hE)
  constructor
  · intro hh
    exact ⟨gOf θ μ hμθ h, (key _ (gOf_spec θ μ hμθ h)).1 hh, gOf_spec θ μ hμθ h⟩
  · rintro ⟨g, hg, he⟩
    exact (key g he).2 hg

end Trans

end GroupIso.W4R4
