import GroupIso.Classical.Alg.Cogen.W21O.Semi
import GroupIso.Classical.Alg.Cogen.W20SU.Semilin

/-!
# One orthogonal square component: the fixed vectors and the type images

A helper for `W19CogenTy.envCoverK_fqOut_omega` (`family:orthogonal-image`, `family:combined-characteristic-two-action`, `family:representation-reduction`), namespace `GroupIso.W21CogenO`. For the component `M = V ⊗ V` of an orthogonal
factor in characteristic two (`OmData`), with twisted-product coordinates `T_j` (`psiM`):

* `mem_fixM_iff'`: the fixed vectors `M^D` are the embedded line `K ω ⊆ T = T_0` (the twisted
  products `T_j`, `j ≠ 0`, are irreducible of dimension `n² > 1`, and `T^D = K ω`, `le_span_omega`);
* `om_hom_fix`: every additive map from the trivial line, the natural module of a factor or its
  dual to `M`, equivariant modulo `M^D`, has image in `M^D`; so `M/M^D` has no natural, dual or
  trivial submodule. For the factor itself this splits the map over `F_2` into its semilinear parts
  (`W20CogenSU.semi`): each part spans a `D`-invariant `L`-subspace of dimension at most `n`
  (plus the line `K ω` in `T`), which is zero in `T_j` (irreducible of dimension `n²`) and lies in
  `K ω` in `T` (`le_span_omega`). This replaces the paper's appeal to `Hom_G(W, T) = 0` and
  `Ext^1_G(W, K) = H^1(G, W^*) = 0` (`family:orthogonal-image`) by the structure of `𝓑` on `T`.

All proved; the cited inputs are those of `family_orthogonal_image` and `omTwisted_irred`.
-/

namespace GroupIso.W21CogenO

open GroupIso.Classical GroupIso.Classical.Alg GroupIso.W9Cogen GroupIso.W12Cogen Matrix
  GroupIso.W15Cogen GroupIso.W20CogenSL GroupIso.W20CogenSU

/-! ### The semilinear parts of a map from `K^n` -/

section SemiKill

variable {K : Type} [Field K] [Fintype K] [hK2 : CharP K 2] {n f : ℕ}

local notation "Mt" => Matrix (Fin n) (Fin n) K

omit [Fintype K] in
theorem semi_mem_span (SD : SemilinData 2 K f) (i : Fin f) (φ : (Fin n → K) →+ Mt)
    (y : Fin n → K) :
    semi SD i φ y ∈ Submodule.span K (Set.range fun k => semi SD i φ (Pi.single k 1)) := by
  have hy : y = ∑ k, y k • (Pi.single k 1 : Fin n → K) := by
    ext l; simp [Finset.sum_apply, Pi.single_apply]
  rw [hy, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [semi_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

omit [Fintype K] hK2 in
theorem finrank_span_range_le (v : Fin n → Mt) :
    Module.finrank K (Submodule.span K (Set.range v)) ≤ n := by
  have h := finrank_range_le_card (R := K) v
  rw [Fintype.card_fin] at h
  exact h

variable {G : Type*} [Group G] {Q : QuadraticForm K (Fin n → K)}

/-- **A twisted product has no image of a module of dimension `n`**: an additive map
`φ : K^n → Mat(n, K)` with `φ(A_g y) = ρ(g) φ(y) (ρ(g)^{[j]})ᵀ` (`0 < j < f`, `A_g` `K`-linear) is
zero. -/
theorem twisted_kill (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    (he : Fintype.card K = 2 ^ f) (ρ : G →* GL (Fin n) K) (hmem : ∀ g, ρ g ∈ omegaG Q)
    (hsurj : ∀ h ∈ omegaG Q, ∃ g, ρ g = h) {j : ℕ} (hj0 : 0 < j) (hjf : j < f)
    (A : G → (Fin n → K) →ₗ[K] (Fin n → K)) (φ : (Fin n → K) →+ Mt)
    (hφ : ∀ g y, φ (A g y) = ((ρ g : GL (Fin n) K) : Mt) * φ y *
      (((ρ g : GL (Fin n) K) : Mt).map fun z => z ^ 2 ^ j)ᵀ) : φ = 0 := by
  obtain ⟨SD⟩ := exists_semilinData (p := 2) (K := K) he
  have hn : 64 ≤ n := hS.1
  have hpart : ∀ i y, semi SD i φ y = 0 := by
    intro i y
    let B : G → Mt →ₗ[K] Mt := fun g =>
      { toFun := fun Y => ((ρ g : GL (Fin n) K) : Mt) * Y *
          (((ρ g : GL (Fin n) K) : Mt).map fun z => z ^ 2 ^ j)ᵀ
        map_add' := fun Y Y' => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c Y => by simp }
    set V := Submodule.span K (Set.range fun k => semi SD i φ (Pi.single k 1)) with hVdef
    have hcomm : ∀ g y, semi SD i φ (A g y) = B g (semi SD i φ y) := by
      intro g y
      have := semi_comm SD i φ (A g) (B g) ⊤ ⊥ (fun x _ => by
        rw [Submodule.mem_bot, sub_eq_zero]; exact hφ g x) y trivial
      rwa [Submodule.mem_bot, sub_eq_zero] at this
    have hinv : ∀ g, ∀ Y ∈ V, ((ρ g : GL (Fin n) K) : Mt) * Y *
        (((ρ g : GL (Fin n) K) : Mt).map fun z => z ^ 2 ^ j)ᵀ ∈ V := by
      intro g Y hY
      change B g Y ∈ V
      refine (Submodule.span_le.2 ?_ : V ≤ V.comap (B g)) hY
      rintro _ ⟨k, rfl⟩
      change B g (semi SD i φ (Pi.single k 1)) ∈ V
      rw [← hcomm]
      exact semi_mem_span SD i φ _
    rcases omTwisted_irred (hK2 := hK2) hV hS he ρ hmem hsurj hj0 hjf V hinv with h | h
    · have := semi_mem_span SD i φ y
      rw [← hVdef, h, Submodule.mem_bot] at this
      exact this
    · exfalso
      have h1 := finrank_span_range_le (fun k => semi SD i φ (Pi.single k 1))
      rw [← hVdef, h, finrank_top, Module.finrank_matrix, Module.finrank_self,
        Fintype.card_fin] at h1
      have : 64 * n ≤ n * n := Nat.mul_le_mul_right n hn
      omega
  refine AddMonoidHom.ext fun y => ?_
  rw [← sum_semi SD φ y, AddMonoidHom.zero_apply]
  exact Finset.sum_eq_zero fun i _ => hpart i y

omit [Group G] in
/-- **The untwisted square has no image of a module of dimension `n` modulo `K ω`**: an additive
map `φ : K^n → T` with `φ(A_g y) - g φ(y) gᵀ ∈ K ω` (`g` running over `Ω(Q)`) has image in
`K ω`. -/
theorem t0_kill (hV : (ClForm.orthogonal Q).Valid) (hS : (ClForm.orthogonal Q).Stable)
    (he : Fintype.card K = 2 ^ f) (σ : G → omegaG Q) (hσ : Function.Surjective σ)
    (A : G → (Fin n → K) →ₗ[K] (Fin n → K)) (φ : (Fin n → K) →+ Mt)
    (hφ : ∀ g y, φ (A g y) - sqRep (omegaG Q) (σ g) (φ y) ∈ K ∙ omegaMat (polarMat Q)) :
    ∀ y, φ y ∈ K ∙ omegaMat (polarMat Q) := by
  classical
  obtain ⟨SD⟩ := exists_semilinData (p := 2) (K := K) he
  have hn : 64 ≤ n := hS.1
  set ω := omegaMat (polarMat Q)
  have hpart : ∀ i y, semi SD i φ y ∈ K ∙ ω := by
    intro i y
    set v : Fin n → Mt := fun k => semi SD i φ (Pi.single k 1)
    set V := Submodule.span K (insert ω (Set.range v)) with hVdef
    have hrange : ∀ y, semi SD i φ y ∈ V := fun y =>
      Submodule.span_mono (Set.subset_insert _ _) (semi_mem_span SD i φ y)
    have hωV : ω ∈ V := Submodule.subset_span (Set.mem_insert _ _)
    have hcomm : ∀ g y, semi SD i φ (A g y) - sqRep (omegaG Q) (σ g) (semi SD i φ y) ∈ K ∙ ω :=
      fun g y => semi_comm SD i φ (A g) (sqRep (omegaG Q) (σ g)) ⊤ (K ∙ ω)
        (fun x _ => hφ g x) y trivial
    have hKω : (K ∙ ω) ≤ V := (Submodule.span_singleton_le_iff_mem _ _).2 hωV
    have hinv : ∀ h : omegaG Q, ∀ Y ∈ V, sqRep (omegaG Q) h Y ∈ V := by
      intro h Y hY
      obtain ⟨g, rfl⟩ := hσ h
      refine (Submodule.span_le.2 ?_ : V ≤ V.comap (sqRep (omegaG Q) (σ g))) hY
      rintro _ (rfl | ⟨k, rfl⟩)
      · change sqRep (omegaG Q) (σ g) ω ∈ V
        rw [sqRep_omega hV]
        exact hωV
      · change sqRep (omegaG Q) (σ g) (semi SD i φ (Pi.single k 1)) ∈ V
        have e := hcomm g (Pi.single k 1)
        have : sqRep (omegaG Q) (σ g) (semi SD i φ (Pi.single k 1)) =
            semi SD i φ (A g (Pi.single k 1)) -
              (semi SD i φ (A g (Pi.single k 1)) -
                sqRep (omegaG Q) (σ g) (semi SD i φ (Pi.single k 1))) := by abel
        rw [this]
        exact V.sub_mem (hrange _) (hKω e)
    have hdim : Module.finrank K V ≤ n + 1 := by
      have h1 := finrank_span_finset_le_card (R := K) (insert ω (Finset.univ.image v))
      have h2 : (insert ω (Finset.univ.image v)).card ≤ n + 1 :=
        (Finset.card_insert_le _ _).trans (by
          have := Finset.card_image_le (s := Finset.univ) (f := v)
          simp only [Finset.card_univ, Fintype.card_fin] at this
          omega)
      have e : ((insert ω (Finset.univ.image v) : Finset Mt) : Set Mt) =
          insert ω (Set.range v) := by
        simp [Set.image_univ]
      rw [e] at h1
      have e2 : Set.finrank K (insert ω (Set.range v)) = Module.finrank K V := rfl
      omega
    exact le_span_omega hV hS V hinv hdim (hrange y)
  intro y
  rw [← sum_semi SD φ y]
  exact Submodule.sum_mem _ fun i _ => hpart i y

end SemiKill

/-! ### The fixed vectors and the type images of the component -/

variable {I : ReprRedInst} [Fact I.p.Prime] {a : ℕ} {t₁ t₂ : ℕ}
  {L : Type} [Field L] [Fintype L] [hcI : CharP L I.p] [hcJ : CharP L (sqJ I a false t₁ t₂).p]

local notation "𝒥" => sqJ I a false t₁ t₂

variable (hp : I.p = 2) (S : OmData (sqJ I a false t₁ t₂) a L)

local notation "ρT" => sqRep (omegaG S.Q)
local notation "ω" => omegaMat (polarMat S.Q)
local notation "𝔢" => emb0 I a false t₁ t₂ S.hf S.hf1 (S.hU false)

omit hcI in
theorem psiM_emb0 (Y : Matrix (Fin S.n) (Fin S.n) L) : psiM S (𝔢 Y) = Pi.single ⟨0, S.hf1⟩ Y :=
  psiE_emb0 S.hf S.hf1 (S.hU false) Y

omit hcI in
theorem emb0_repM' (g : (𝒥).grp) (Y : Matrix (Fin S.n) (Fin S.n) L) :
    (𝒥).repM g (𝔢 Y) = 𝔢 (ρT (S.σ g) Y) := by
  apply psiM_injective S
  funext j
  rw [psiM_repM, psiM_emb0, psiM_emb0]
  by_cases hj : j = ⟨0, S.hf1⟩
  · subst hj
    rw [Pi.single_eq_same, Pi.single_eq_same, actT_zero_of]
  · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, actT_zeroY]

omit hcI in
theorem emb0_injective' : Function.Injective 𝔢 := by
  intro Y Y' h
  have := congrFun (congrArg (psiM S) h) ⟨0, S.hf1⟩
  rwa [psiM_emb0, psiM_emb0, Pi.single_eq_same, Pi.single_eq_same] at this

omit hcI in
theorem psiM_sub (v w : Fin (𝒥).D → ZMod I.p) : psiM S (v - w) = psiM S v - psiM S w := by
  have h0 := psiM_add S (v - w) w
  rw [sub_add_cancel] at h0
  rw [h0]; abel

omit hcI in
theorem emb0_omega_fixed (c : L) : 𝔢 (c • ω) ∈ fixM 𝒥 := by
  intro g
  rw [emb0_repM', map_smul, sqRep_omega S.hV]

include hp in
omit hcI in
/-- A matrix fixed by a twisted product `T_j`, `j ≠ 0`, is zero. -/
theorem twisted_fixed_zero {j : Fin S.f} (hj : (j : ℕ) ≠ 0) {Z : Matrix (Fin S.n) (Fin S.n) L}
    (hZ : ∀ g : (𝒥).grp, actT S.ρ false j (MonoidAlgebra.of _ _ g) Z = Z) : Z = 0 := by
  have he : Fintype.card L = 2 ^ S.f := by rw [S.hf, hp]
  have hn : 64 ≤ S.n := S.hn
  rcases omTwisted_irred (hK2 := charP_two_of hp) S.hV S.hS he S.ρ S.hmem S.hsurj
      (Nat.pos_of_ne_zero hj) j.2 (L ∙ Z) (fun g Y hY => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hY
        have := hZ g
        rw [actT_of] at this
        simp only [rhoM, Bool.false_eq_true, ↓reduceIte, hp] at this
        rw [Matrix.mul_smul, Matrix.smul_mul, this]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self Z)) with h | h
  · exact (Submodule.span_singleton_eq_bot.1 h)
  · exfalso
    have h1 := finrank_span_le_card (R := L) ({Z} : Set (Matrix (Fin S.n) (Fin S.n) L))
    rw [Set.toFinset_singleton, Finset.card_singleton] at h1
    change Module.finrank L (L ∙ Z) ≤ 1 at h1
    rw [h, finrank_top, Module.finrank_matrix, Module.finrank_self, Fintype.card_fin] at h1
    have : 64 * S.n ≤ S.n * S.n := Nat.mul_le_mul_right S.n hn
    omega

include hp in
omit hcI in
/-- **The fixed vectors of the component are the embedded line `K ω`.** -/
theorem mem_fixM_iff' (v : Fin (𝒥).D → ZMod I.p) : v ∈ fixM 𝒥 ↔ ∃ c : L, v = 𝔢 (c • ω) := by
  constructor
  · intro hv
    have hj : ∀ j : Fin S.f, ∀ g : (𝒥).grp,
        actT S.ρ false j (MonoidAlgebra.of _ _ g) (psiM S v j) = psiM S v j := by
      intro j g
      rw [← psiM_repM, hv g]
    have h0 : psiM S v ⟨0, S.hf1⟩ ∈ L ∙ ω := by
      refine mem_span_omega_of_fixed (hK2 := charP_two_of hp) S.hV S.hS fun h => ?_
      obtain ⟨g, rfl⟩ := S.σ_surj h
      have h1 := hj ⟨0, S.hf1⟩ g
      rw [show ((⟨0, S.hf1⟩ : Fin S.f) : ℕ) = 0 from rfl] at h1
      rw [← actT_zero_of, h1, sub_self]
      exact Submodule.zero_mem _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h0
    refine ⟨c, psiM_injective S ?_⟩
    rw [psiM_emb0]
    funext j
    by_cases hj0 : j = ⟨0, S.hf1⟩
    · subst hj0; rw [Pi.single_eq_same, hc]
    · rw [Pi.single_eq_of_ne hj0]
      exact twisted_fixed_zero hp S (fun h => hj0 (Fin.ext h)) (hj j)
  · rintro ⟨c, rfl⟩
    exact emb0_omega_fixed S c

include hp in
omit hcI in
theorem psiM_fixM {v : Fin (𝒥).D → ZMod I.p} (hv : v ∈ fixM 𝒥) (j : Fin S.f) :
    psiM S v j ∈ L ∙ (if (j : ℕ) = 0 then ω else 0) := by
  obtain ⟨c, rfl⟩ := (mem_fixM_iff' hp S v).1 hv
  rw [psiM_emb0]
  by_cases hj : j = ⟨0, S.hf1⟩
  · subst hj
    simp only [Pi.single_eq_same, ↓reduceIte]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Pi.single_eq_of_ne hj]
    exact Submodule.zero_mem _

/-- The coordinates `F_p^d ≅ L^n` of the natural module (`e = false`) or its dual. -/
noncomputable def coE (e : Bool) : (Fin (I.d a) → ZMod I.p) ≃+ (Fin S.n → L) :=
  { Equiv.ofBijective _ (S.hU e) with
    map_add' := fun x y => by
      change S.U e *ᵥ (fun l => cL (p := I.p) (L := L) ((x + y) l)) =
        S.U e *ᵥ (fun l => cL (x l)) + S.U e *ᵥ (fun l => cL (y l))
      simp only [Pi.add_apply, map_add]
      rw [show (fun l => cL (p := I.p) (L := L) (x l) + cL (y l)) =
        (fun l => cL (x l)) + (fun l => cL (y l)) from rfl, Matrix.mulVec_add] }

omit hcI in
theorem coE_apply (e : Bool) (x : Fin (I.d a) → ZMod I.p) :
    coE S e x = S.U e *ᵥ fun l => cL (p := I.p) (L := L) (x l) := rfl

omit hcI in
theorem coE_natMat (e : Bool) (g : (𝒥).grp) (x : Fin (I.d a) → ZMod I.p) :
    coE S e (natMat 𝒥 a e g *ᵥ x) = rhoM 𝒥 S.ρ e g *ᵥ coE S e x := by
  rw [coE_apply, coE_apply]
  change S.U e *ᵥ (fun l => cL (p := I.p) (L := L) ((natMat 𝒥 a e g *ᵥ x) l)) =
    rhoM 𝒥 S.ρ e g *ᵥ (S.U e *ᵥ fun l => cL (x l))
  have e1 : (fun l => cL (p := I.p) (L := L) ((natMat 𝒥 a e g *ᵥ x) l)) =
      (natMat 𝒥 a e g).map cL *ᵥ fun l => cL (x l) := by
    funext l
    simp [Matrix.mulVec, dotProduct, map_sum]
  rw [e1, Matrix.mulVec_mulVec, S.hint e g, ← Matrix.mulVec_mulVec]

include hp S in
omit hcI in
/-- **No natural, dual or trivial images in `M/M^D`**: every additive map from a type module to
`M`, equivariant modulo `M^D`, has image in `M^D`. -/
theorem om_hom_fix (hJ : (𝒥).Valid) (τ : Option (ℕ × Bool)) (hτ : ∀ u, τ = some u → u.1 < (𝒥).t)
    (Y : (Fin ((𝒥).udim τ) → ZMod I.p) →+ (Fin (𝒥).D → ZMod I.p))
    (hY : ∀ (g : (𝒥).grp) x, Y ((((𝒥).kerTypeRep τ g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) -
      (𝒥).repM g (Y x) ∈ fixM 𝒥) : ∀ x, Y x ∈ fixM 𝒥 := by
  have he : Fintype.card L = 2 ^ S.f := by rw [S.hf, hp]
  have hfix : ∀ v, v ∈ fixM 𝒥 → ∀ g, (𝒥).repM g v ∈ fixM 𝒥 := fun v hv g => repM_mem_fixM 𝒥 g hv
  rcases τ with _ | ⟨b, e⟩
  · -- the trivial line
    intro x
    have hv : ∀ g, (𝒥).repM g (Y x) - Y x ∈ fixM 𝒥 := by
      intro g
      have := (fixM 𝒥).neg_mem (hY g x)
      rwa [show ((((𝒥).kerTypeRep none g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ x) = x by
        change ((1 : GL (Fin 1) (ZMod I.p)) : Matrix _ _ (ZMod I.p)) *ᵥ x = x; simp,
        neg_sub] at this
    have hj : ∀ j : Fin S.f, ∀ g : (𝒥).grp,
        actT S.ρ false j (MonoidAlgebra.of _ _ g) (psiM S (Y x) j) - psiM S (Y x) j ∈
          L ∙ (if (j : ℕ) = 0 then ω else 0) := by
      intro j g
      have := psiM_fixM hp S (hv g) j
      rwa [psiM_sub, Pi.sub_apply, psiM_repM] at this
    have h0 : psiM S (Y x) ⟨0, S.hf1⟩ ∈ L ∙ ω := by
      refine mem_span_omega_of_fixed (hK2 := charP_two_of hp) S.hV S.hS fun h => ?_
      obtain ⟨g, rfl⟩ := S.σ_surj h
      have := hj ⟨0, S.hf1⟩ g
      rw [show ((⟨0, S.hf1⟩ : Fin S.f) : ℕ) = 0 from rfl, ite_eq_left rfl, actT_zero_of] at this
      exact this
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h0
    rw [mem_fixM_iff' hp S]
    refine ⟨c, psiM_injective S ?_⟩
    rw [psiM_emb0]
    funext j
    by_cases hj0 : j = ⟨0, S.hf1⟩
    · subst hj0; rw [Pi.single_eq_same, hc]
    · rw [Pi.single_eq_of_ne hj0]
      have hjn : (j : ℕ) ≠ 0 := fun h => hj0 (Fin.ext h)
      refine twisted_fixed_zero hp S hjn fun g => ?_
      have := hj j g
      simp only [hjn, ↓reduceIte, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot,
        sub_eq_zero] at this
      exact this
  by_cases hb : b = a
  · -- the factor itself
    have hb' : a = b := hb.symm
    subst hb'
    have hφ : ∀ (j : Fin S.f) (g : (𝒥).grp) (w : Fin S.n → L),
        psiM S (Y ((coE S e).symm (rhoM 𝒥 S.ρ e g *ᵥ w))) j -
          actT S.ρ false j (MonoidAlgebra.of _ _ g) (psiM S (Y ((coE S e).symm w)) j) ∈
            L ∙ (if (j : ℕ) = 0 then ω else 0) := by
      intro j g w
      obtain ⟨x, rfl⟩ := (coE S e).surjective w
      rw [AddEquiv.symm_apply_apply, ← coE_natMat, AddEquiv.symm_apply_apply,
        ← kerTypeRep_eq_natMat, ← psiM_repM]
      have := psiM_fixM hp S (hY g x) j
      rwa [psiM_sub] at this
    let A : (𝒥).grp → (Fin S.n → L) →ₗ[L] (Fin S.n → L) := fun g =>
      Matrix.toLin' (rhoM 𝒥 S.ρ e g)
    have h0 : ∀ w, psiM S (Y ((coE S e).symm w)) ⟨0, S.hf1⟩ ∈ L ∙ ω := by
      let φ : (Fin S.n → L) →+ Matrix (Fin S.n) (Fin S.n) L :=
        { toFun := fun w => psiM S (Y ((coE S e).symm w)) ⟨0, S.hf1⟩
          map_zero' := by simp [psiM]
          map_add' := fun w w' => by simp [psiM_add] }
      refine t0_kill (hK2 := charP_two_of hp) S.hV S.hS he S.σ S.σ_surj A φ (fun g w => ?_)
      have := hφ ⟨0, S.hf1⟩ g w
      rw [show ((⟨0, S.hf1⟩ : Fin S.f) : ℕ) = 0 from rfl, ite_eq_left rfl, actT_zero_of] at this
      exact this
    have hjz : ∀ (j : Fin S.f), (j : ℕ) ≠ 0 → ∀ w, psiM S (Y ((coE S e).symm w)) j = 0 := by
      intro j hj w
      let φ : (Fin S.n → L) →+ Matrix (Fin S.n) (Fin S.n) L :=
        { toFun := fun w => psiM S (Y ((coE S e).symm w)) j
          map_zero' := by simp [psiM]
          map_add' := fun w w' => by simp [psiM_add] }
      have := twisted_kill (hK2 := charP_two_of hp) S.hV S.hS he S.ρ S.hmem S.hsurj
        (Nat.pos_of_ne_zero hj) j.2 A φ (fun g w => by
          have h1 := hφ j g w
          simp only [hj, ↓reduceIte, Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot,
            sub_eq_zero] at h1
          change psiM S (Y ((coE S e).symm (rhoM 𝒥 S.ρ e g *ᵥ w))) j = _
          rw [h1, actT_of]
          simp only [rhoM, Bool.false_eq_true, ↓reduceIte, hp]
          rfl)
      exact congrArg (fun F => F w) this
    intro x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h0 (coE S e x))
    rw [AddEquiv.symm_apply_apply] at hc
    rw [mem_fixM_iff' hp S]
    refine ⟨c, psiM_injective S ?_⟩
    rw [psiM_emb0]
    funext j
    by_cases hj0 : j = ⟨0, S.hf1⟩
    · subst hj0; rw [Pi.single_eq_same, hc]
    · rw [Pi.single_eq_of_ne hj0]
      have := hjz j (fun h => hj0 (Fin.ext h)) (coE S e x)
      rwa [AddEquiv.symm_apply_apply] at this
  · -- another factor: the elements acting only through `b` act trivially on `M`
    have hbt : b < (𝒥).t := hτ _ rfl
    let X : AddSubgroup (Fin ((𝒥).udim (some (b, e))) → ZMod I.p) :=
      (fixM 𝒥).comap Y
    have hXinv : ∀ (g : (𝒥).grp) w, w ∈ X →
        (((𝒥).kerTypeRep (some (b, e)) g : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ w ∈ X := by
      intro g w hw
      change Y _ ∈ fixM 𝒥
      have := (fixM 𝒥).add_mem (hY g w) (hfix _ hw g)
      rwa [sub_add_cancel] at this
    rcases W7Cogen.kerType_simple (𝒥) hJ (some (b, e)) hτ X hXinv with h0 | h0
    · -- `X = 0`: then `D` acts trivially on `V_b`, a contradiction
      obtain ⟨g, v, hv⟩ := kerType_nontrivial hJ hbt e
      obtain ⟨g', hg', hgg'⟩ := exists_onlyB hJ b g
      rw [← kerTypeRep_congr e hgg'] at hv
      refine absurd ?_ hv
      have h1 : natMat 𝒥 a false g' = 1 := by
        have := hg' a (Ne.symm hb)
        simp [natMat, this]
      have hrep : ∀ w, (𝒥).repM g' w = w := by
        intro w
        obtain ⟨Z, rfl⟩ := (flatJ I a false t₁ t₂).surjective w
        rw [sqJ_repM, h1]
        simp
      have h2 : (((𝒥).kerTypeRep (some (b, e)) g' : GL _ _) : Matrix _ _ (ZMod I.p)) *ᵥ v - v ∈
          X := by
        change Y _ ∈ fixM 𝒥
        rw [map_sub]
        have := hY g' v
        rwa [hrep] at this
      rw [h0, AddSubgroup.mem_bot, sub_eq_zero] at h2
      exact h2
    · intro x
      have : x ∈ X := by rw [h0]; trivial
      exact this

end GroupIso.W21CogenO
