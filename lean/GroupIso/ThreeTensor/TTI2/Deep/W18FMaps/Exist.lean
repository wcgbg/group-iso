import GroupIso.ThreeTensor.TTI2.Deep.W17FMaps.Uniq

/-!
# Existence of compatible field-value systems

The existence part of `tensor:compatible-field-quotients` (`tensor:putting-field-values-one-field`) in the form used
by `tensor:ordinary-field-maps`: if every triple `S` of marks with a
nonzero entry passes the test of Step T2 (the algebra `𝓑_S` has a field quotient whose kernel
annihilates at least `c > n/2` dimensions), then there is a compatible field-value system.

* `exists_emb_omega`: the compatible embeddings of all the field quotients of the algebras
  `𝓑_I = ⟨𝔽, O(v) : v ∈ I⟩`, `|I| ≤ 3`, into one large finite field `Ω` (`tensor:compatible-field-quotients`), from
  the abstract gluing `ThreeTensor.exists_compatible_family` (the Frobenius corrections and the
  Chinese remainder theorem). The embeddings are the ring maps `𝓑_I → Ω` with a large
  annihilator; any two of them differ by a Frobenius power (`W17FMaps.ker_eq_of_large`,
  `W17FMaps.exists_frob_of_ker`).
* `exists_sys_field`: the system in a given finite field `K` with a given embedding
  `ε : 𝔽 → K`, as soon as `K` receives the field quotients of the singletons of a basis of `A₁`;
  the map `λ` is `F_p`-linear (`tensor:ordinary-field-maps`: "The identity `O(u+v)=O(u)+O(v)` in the
  triple algebra proves additivity upon taking its field quotient").

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Matrix Module GroupIso.W17FMaps
open GroupIso.W14T23 (annKer)

/-! ### Annihilators -/

section Ann

variable {p n : ℕ} [Fact p.Prime]

theorem annKer_le_comp {B B' : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
    (h : B ≤ B') {R : Type*} [Semiring R] (ψ : B' →+* R) :
    annKer B' ψ ≤ annKer B (ψ.comp (Subalgebra.inclusion h).toRingHom) :=
  fun _ hu _ hx => hu _ hx

theorem annKer_comp_inj {B : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
    {R R' : Type*} [Semiring R] [Semiring R'] (ψ : B →+* R) (g : R →+* R')
    (hg : Function.Injective g) : annKer B (g.comp ψ) = annKer B ψ := by
  ext u
  constructor
  · intro hu x hx
    exact hu x (by rw [RingHom.comp_apply, hx, map_zero])
  · intro hu x hx
    exact hu x (hg (by rw [map_zero]; exact hx))

theorem annKer_eq_top {B : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
    {R : Type*} [Semiring R] (ψ : B →+* R) (hψ : ∀ x, ψ x = 0 → x = 0) : annKer B ψ = ⊤ := by
  refine eq_top_iff.2 fun u _ x hx => ?_
  rw [hψ x hx]
  simp

end Ann

/-! ### Embedding a finite field quotient into a large field -/

section Embed

variable {p : ℕ} [Fact p.Prime]

/-- **A ring map from a finite ring to a field factors through a finite field**: it can be replaced
by a ring map into any finite field `Ω` whose degree is divisible by every positive integer up to a
bound for `[B : F_p]`, with the same kernel. -/
theorem exists_hom_same_ker {B : Type*} [Ring B] [Module (ZMod p) B] [Finite B] {N : ℕ}
    (hB : finrank (ZMod p) B ≤ N) {L : Type*} [Field L] (φ : B →+* L)
    {Ω : Type*} [Field Ω] [Finite Ω] [Algebra (ZMod p) Ω]
    (hdvd : ∀ k, 0 < k → k ≤ N → k ∣ finrank (ZMod p) Ω) :
    ∃ χ : B →+* Ω, ∀ b, χ b = 0 ↔ φ b = 0 := by
  classical
  let R := φ.range
  have hs : Function.Surjective φ.rangeRestrict := RingHom.rangeRestrict_surjective φ
  have : Finite R := Finite.of_surjective _ hs
  let _ : Field R := (Finite.isField_of_domain R).toField
  have hchar : CharP R p := by
    have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (ZMod p) Ω).injective p
    refine ⟨fun k => ?_⟩
    constructor
    · intro h
      have h1 : ((k : R) : L) = 0 := by rw [h]; rfl
      have h2 : (k : L) = 0 := by simpa using h1
      -- `L` has characteristic `p`: it receives `B`, an `F_p`-module
      have hpB : ∀ b : B, (p : B) * b = 0 := by
        intro b
        have : (p : ZMod p) • b = 0 := by rw [ZMod.natCast_self, zero_smul]
        rw [← this, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      have hpL : (p : L) = 0 := by
        have := congrArg φ (hpB 1)
        rwa [mul_one, map_natCast, map_zero] at this
      have : CharP L p := by
        have hp := (Fact.out : p.Prime)
        exact (CharP.charP_iff_prime_eq_zero hp).2 hpL
      exact (CharP.cast_eq_zero_iff L p k).1 h2
    · intro h
      obtain ⟨m, rfl⟩ := h
      apply Subtype.ext
      have hpB : ∀ b : B, (p : B) * b = 0 := by
        intro b
        have : (p : ZMod p) • b = 0 := by rw [ZMod.natCast_self, zero_smul]
        rw [← this, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
      have hpL : (p : L) = 0 := by
        have := congrArg φ (hpB 1)
        rwa [mul_one, map_natCast, map_zero] at this
      simp [hpL]
  let _ : Algebra (ZMod p) R := ZMod.algebra R p
  have : Fintype R := Fintype.ofFinite R
  have : Fintype B := Fintype.ofFinite B
  have hcard : Fintype.card R ≤ Fintype.card B := Fintype.card_le_of_surjective _ hs
  have hR : finrank (ZMod p) R ≤ finrank (ZMod p) B := by
    rw [← FiniteField.pow_finrank_eq_card p R, ← FiniteField.pow_finrank_eq_card p B] at hcard
    exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 hcard
  have hRpos : 0 < finrank (ZMod p) R := by
    have : Module.Finite (ZMod p) R := Module.Finite.of_finite
    exact Module.finrank_pos
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := R) (L := Ω)
    (hdvd _ hRpos (hR.trans hB))
  refine ⟨ι.toRingHom.comp φ.rangeRestrict, fun b => ?_⟩
  rw [RingHom.comp_apply, map_eq_zero_iff _ ι.toRingHom.injective, Subtype.ext_iff,
    RingHom.coe_rangeRestrict]
  rfl

end Embed

/-! ### The algebras of finite sets of marks and their compatible embeddings -/

section Glue

variable {p : ℕ} [Fact p.Prime] {n d0 : ℕ}
  (Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)))
  (O : (Fin d0 → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p))

/-- The algebra `𝓑_I = ⟨𝔽, O(v) : v ∈ I⟩` of a finite set `I` of marks. -/
def rAlg (I : Finset (Fin d0 → ZMod p)) : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p)) :=
  Algebra.adjoin (ZMod p)
    ((Fd : Set (Matrix (Fin n) (Fin n) (ZMod p))) ∪ O '' (I : Set (Fin d0 → ZMod p)))

/-- The ring maps `𝓑_I → Ω` whose kernel annihilates at least `c` dimensions. -/
def Emb (Ω : Type) [Ring Ω] (c : ℕ) (I : Finset (Fin d0 → ZMod p)) : Type :=
  {f : rAlg Fd O I →+* Ω // c ≤ finrank (ZMod p) (annKer (rAlg Fd O I) f)}

variable {Fd O}

theorem rAlg_mono {I J : Finset (Fin d0 → ZMod p)} (h : I ⊆ J) : rAlg Fd O I ≤ rAlg Fd O J :=
  Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))

theorem fd_le_rAlg (I : Finset (Fin d0 → ZMod p)) : Fd ≤ rAlg Fd O I :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem op_mem_rAlg {I : Finset (Fin d0 → ZMod p)} {v : Fin d0 → ZMod p} (hv : v ∈ I) :
    O v ∈ rAlg Fd O I :=
  Algebra.subset_adjoin (Or.inr ⟨v, hv, rfl⟩)

theorem finrank_sub_le (B : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))) :
    finrank (ZMod p) B ≤ n * n := by
  rw [← Subalgebra.finrank_toSubmodule]
  exact (Submodule.finrank_le _).trans (by rw [Module.finrank_matrix]; simp)

instance (Ω : Type) [Field Ω] [Algebra (ZMod p) Ω] (c : ℕ) (I : Finset (Fin d0 → ZMod p)) :
    MulAction (Ω ≃ₐ[ZMod p] Ω) (Emb Fd O Ω c I) where
  smul g f := ⟨g.toRingEquiv.toRingHom.comp f.1, by
    rw [annKer_comp_inj _ _ g.injective]; exact f.2⟩
  one_smul _ := Subtype.ext (RingHom.ext fun _ => rfl)
  mul_smul _ _ _ := Subtype.ext (RingHom.ext fun _ => rfl)

/-- **Compatible embeddings of the field quotients of all algebras `𝓑_I`, `|I| ≤ 3`, into one
finite field `Ω`** (`tensor:compatible-field-quotients`), when every triple passes the test of Step T2 and `Ω`
has degree divisible by every positive integer up to `n²`. -/
theorem exists_emb_omega {c : ℕ} (hc : n < 2 * c) (hcn : c ≤ n) (hFd : IsField Fd)
    (hO0 : O 0 = 0)
    (hpass : ∀ S : Fin 3 → Fin d0 → ZMod p, (∃ i, S i ≠ 0) → ∃ (L : Type) (_ : Field L)
      (φ : bAlg Fd O S →+* L), c ≤ finrank (ZMod p) (annKer (bAlg Fd O S) φ))
    {Ω : Type} [Field Ω] [Finite Ω] [Algebra (ZMod p) Ω]
    (hdvd : ∀ k, 0 < k → k ≤ n * n → k ∣ finrank (ZMod p) Ω) :
    ∃ ψ : ∀ I : Finset (Fin d0 → ZMod p), I ⊆ Finset.univ.filter (· ≠ 0) → I.card ≤ 3 →
        Emb Fd O Ω c I,
      ∀ I J (hIJ : I ⊆ J) (hJ : J ⊆ Finset.univ.filter (· ≠ 0)) (hJc : J.card ≤ 3) (b)
        (hb : b ∈ rAlg Fd O I) (hb' : b ∈ rAlg Fd O J),
        (ψ I (hIJ.trans hJ) ((Finset.card_le_card hIJ).trans hJc)).1 ⟨b, hb⟩ =
          (ψ J hJ hJc).1 ⟨b, hb'⟩ := by
  classical
  set τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) Ω
  let C : ∀ I J, Emb Fd O Ω c I → Emb Fd O Ω c J → Prop := fun I J f g =>
    ∀ b (hb : b ∈ rAlg Fd O I) (hb' : b ∈ rAlg Fd O J), f.1 ⟨b, hb⟩ = g.1 ⟨b, hb'⟩
  refine ThreeTensor.exists_compatible_family (Finset.univ.filter (· ≠ 0)) τ (Emb Fd O Ω c) C
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro I J f g z h b hb hb'
    show τ ^ z • f.1 ⟨b, hb⟩ = τ ^ z • g.1 ⟨b, hb'⟩
    rw [h b hb hb']
  · intro I J T f g h hIJ h1 h2 b hb hb'
    exact (h1 b hb (rAlg_mono hIJ hb)).trans (h2 b _ hb')
  · intro I J hIJ _ _ g
    refine ⟨⟨g.1.comp (Subalgebra.inclusion (rAlg_mono hIJ)).toRingHom,
      le_trans g.2 (Submodule.finrank_mono (annKer_le_comp _ _))⟩, fun b hb hb' => rfl⟩
  · intro I _ _ f g
    obtain ⟨a, ha⟩ := exists_frob_of_ker (p := p) f.1 g.1
      (fun b hb => ker_eq_of_large f.1 g.1 hc f.2 g.2 b hb)
    refine ⟨a, Subtype.ext (RingHom.ext fun b => ?_)⟩
    rw [ha b, zpow_natCast]
    rfl
  · intro I hI hIc
    rcases I.eq_empty_or_nonempty with rfl | ⟨v0, hv0⟩
    · have heq : rAlg Fd O ∅ = Fd := by
        rw [rAlg, Finset.coe_empty, Set.image_empty, Set.union_empty, Algebra.adjoin_eq]
      let _ : Field Fd := hFd.toField
      have hf : 0 < finrank (ZMod p) Fd := by
        have : Module.Finite (ZMod p) Fd := Module.Finite.of_finite
        exact Module.finrank_pos
      obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := Fd) (L := Ω)
        (hdvd _ hf (finrank_sub_le Fd))
      let f : rAlg Fd O ∅ →+* Ω :=
        ι.toRingHom.comp (Subalgebra.equivOfEq _ _ heq).toRingEquiv.toRingHom
      refine ⟨⟨f, ?_⟩⟩
      rw [annKer_eq_top f fun x hx => ?_, finrank_top, Module.finrank_fin_fun]
      · exact hcn
      · have h1 : (Subalgebra.equivOfEq _ _ heq) x = 0 :=
          (map_eq_zero_iff _ ι.toRingHom.injective).1 hx
        exact (map_eq_zero_iff _ (Subalgebra.equivOfEq _ _ heq).injective).1 h1
    · -- list the marks of `I` as a triple
      have hnz : ∀ v ∈ I, v ≠ 0 := fun v hv => (Finset.mem_filter.1 (hI hv)).2
      let S : Fin 3 → Fin d0 → ZMod p := fun i => I.toList.getD i 0
      have hlen : I.toList.length = I.card := Finset.length_toList I
      have hSI : ∀ i, S i ∈ I ∨ S i = 0 := by
        intro i
        by_cases hi : (i : ℕ) < I.toList.length
        · left
          show I.toList.getD i 0 ∈ I
          rw [List.getD_eq_getElem _ _ hi, ← Finset.mem_toList]
          exact List.getElem_mem _
        · right
          exact List.getD_eq_default _ _ (by omega)
      have hS : ∃ i, S i ≠ 0 := by
        have h0 : 0 < I.toList.length := by
          rw [hlen]; exact Finset.card_pos.2 ⟨v0, hv0⟩
        refine ⟨⟨0, by omega⟩, ?_⟩
        show I.toList.getD 0 0 ≠ 0
        rw [List.getD_eq_getElem _ _ h0]
        exact hnz _ (Finset.mem_toList.1 (List.getElem_mem _))
      have heq : bAlg Fd O S = rAlg Fd O I := by
        apply le_antisymm
        · refine Algebra.adjoin_le ?_
          rintro x (hx | ⟨i, rfl⟩)
          · exact fd_le_rAlg I hx
          · rcases hSI i with h | h
            · exact op_mem_rAlg h
            · show O (S i) ∈ rAlg Fd O I
              rw [h, hO0]; exact Subalgebra.zero_mem _
        · refine Algebra.adjoin_le ?_
          rintro x (hx | ⟨v, hv, rfl⟩)
          · exact fd_le_bAlg S hx
          · obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hv)
            have hk3 : k < 3 := by rw [hlen] at hk; omega
            have : S ⟨k, hk3⟩ = v := by
              show I.toList.getD k 0 = v
              rw [List.getD_eq_getElem _ _ hk, hkv]
            rw [← this]
            exact op_mem_bAlg S _
      obtain ⟨L, _, φ, hφ⟩ := hpass S hS
      let φ' : rAlg Fd O I →+* L := φ.comp (Subalgebra.equivOfEq _ _ heq.symm).toRingEquiv.toRingHom
      have hφ' : c ≤ finrank (ZMod p) (annKer (rAlg Fd O I) φ') :=
        le_trans hφ (Submodule.finrank_mono fun u hu x hx => hu ⟨x.1, by rw [heq]; exact x.2⟩ hx)
      obtain ⟨χ, hχ⟩ := exists_hom_same_ker (finrank_sub_le (rAlg Fd O I)) φ' hdvd
      have hann : annKer (rAlg Fd O I) φ' = annKer (rAlg Fd O I) χ := by
        ext u
        exact ⟨fun hu x hx => hu x ((hχ x).1 hx), fun hu x hx => hu x ((hχ x).2 hx)⟩
      exact ⟨⟨χ, hann ▸ hφ'⟩⟩
  · intro I J f f' g hIJ _ _ h h'
    exact Subtype.ext (RingHom.ext fun ⟨b, hb⟩ =>
      (h b hb (rAlg_mono hIJ hb)).trans (h' b hb _).symm)
  · intro I f b hb hb'
    rfl
  · intro I _ _ hIn h h' hloc
    obtain ⟨v0, hv0⟩ := hIn
    refine Subtype.ext (RingHom.ext fun ⟨b, hb⟩ => ?_)
    have hFd' : ∀ y (hy : y ∈ Fd) (hy' : y ∈ rAlg Fd O I), h.1 ⟨y, hy'⟩ = h'.1 ⟨y, hy'⟩ := by
      intro y hy hy'
      obtain ⟨x, hx1, hx2⟩ := hloc v0 hv0
      exact (hx1 y (fd_le_rAlg _ hy) hy').symm.trans (hx2 y (fd_le_rAlg _ hy) hy')
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨w, hw, rfl⟩
      · exact hFd' y hy _
      · obtain ⟨x, hx1, hx2⟩ := hloc w hw
        have hmem : O w ∈ rAlg Fd O {w} := op_mem_rAlg (Finset.mem_singleton_self w)
        exact (hx1 _ hmem _).symm.trans (hx2 _ hmem _)
    | algebraMap r => exact hFd' _ (Fd.algebraMap_mem r) _
    | add y z hy hz ihy ihz =>
      have e : (⟨y + z, Subalgebra.add_mem _ hy hz⟩ : rAlg Fd O I) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add, map_add, ihy, ihz]
    | mul y z hy hz ihy ihz =>
      have e : (⟨y * z, Subalgebra.mul_mem _ hy hz⟩ : rAlg Fd O I) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul, map_mul, ihy, ihz]

end Glue

/-! ### The compatible system of the triples -/

section Sys

variable {p : ℕ} [Fact p.Prime] {n d0 : ℕ}
  {Fd : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}
  {O : (Fin d0 → ZMod p) → Matrix (Fin n) (Fin n) (ZMod p)}

/-- A ring map between `F_p`-algebras commutes with `F_p`-multiples. -/
theorem ringHom_zsmul' {A B : Type*} [Ring A] [Ring B] [Module (ZMod p) A] [Module (ZMod p) B]
    (φ : A →+* B) (r : ZMod p) (x : A) : φ (r • x) = r • φ x := by
  rw [← ZMod.natCast_zmod_val r, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

/-- **A compatible field-value system with values in a finite field `Ω`** (`tensor:compatible-field-quotients`, `tensor:ordinary-field-maps`): an embedding `ε₀ : 𝔽 → Ω`, an `F_p`-linear map `λ`, and for every triple `S` with a
nonzero entry a ring map `ψ_S : 𝓑_S → Ω` extending `ε₀`, with `ψ_S(O(S i)) = λ(S i)` and a kernel
annihilating at least `c` dimensions. -/
theorem exists_sys_omega {c : ℕ} (hc : n < 2 * c) (hcn : c ≤ n) (hFd : IsField Fd)
    (hadd : ∀ u v, O (u + v) = O u + O v) (hsm : ∀ (a : ZMod p) v, O (a • v) = a • O v)
    (hpass : ∀ S : Fin 3 → Fin d0 → ZMod p, (∃ i, S i ≠ 0) → ∃ (L : Type) (_ : Field L)
      (φ : bAlg Fd O S →+* L), c ≤ finrank (ZMod p) (annKer (bAlg Fd O S) φ))
    {Ω : Type} [Field Ω] [Finite Ω] [Algebra (ZMod p) Ω]
    (hdvd : ∀ k, 0 < k → k ≤ n * n → k ∣ finrank (ZMod p) Ω) :
    ∃ (ε₀ : Fd →+* Ω) (lam : (Fin d0 → ZMod p) → Ω),
      (∀ u v, lam (u + v) = lam u + lam v) ∧ (∀ (a : ZMod p) v, lam (a • v) = a • lam v) ∧
      ∀ S : Fin 3 → Fin d0 → ZMod p, (∃ i, S i ≠ 0) → ∃ ψ : bAlg Fd O S →+* Ω,
        (∀ (x : bAlg Fd O S) (hx : (x : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Fd),
          ψ x = ε₀ ⟨x, hx⟩) ∧
        (∀ (x : bAlg Fd O S) (i : Fin 3), (x : Matrix (Fin n) (Fin n) (ZMod p)) = O (S i) →
          ψ x = lam (S i)) ∧
        c ≤ finrank (ZMod p) (annKer (bAlg Fd O S) ψ) := by
  classical
  have hO0 : O 0 = 0 := by simpa using hadd 0 0
  obtain ⟨ψ, hψ⟩ := exists_emb_omega hc hcn hFd hO0 hpass hdvd
  have he : (∅ : Finset (Fin d0 → ZMod p)) ⊆ Finset.univ.filter (· ≠ 0) := Finset.empty_subset _
  have hec : (∅ : Finset (Fin d0 → ZMod p)).card ≤ 3 := by simp
  have hs : ∀ {v : Fin d0 → ZMod p}, v ≠ 0 → ({v} : Finset _) ⊆ Finset.univ.filter (· ≠ 0) :=
    fun hv => Finset.singleton_subset_iff.2 (by simp [hv])
  have hsc : ∀ v : Fin d0 → ZMod p, ({v} : Finset _).card ≤ 3 := fun v => by simp
  let ε₀ : Fd →+* Ω := (ψ ∅ he hec).1.comp (Subalgebra.inclusion (fd_le_rAlg ∅)).toRingHom
  let lam : (Fin d0 → ZMod p) → Ω := fun v =>
    if hv : v = 0 then 0 else (ψ {v} (hs hv) (hsc v)).1 ⟨O v, op_mem_rAlg (Finset.mem_singleton_self v)⟩
  -- the finite set of the nonzero entries of a triple
  let IS : (Fin 3 → Fin d0 → ZMod p) → Finset (Fin d0 → ZMod p) := fun S =>
    (Finset.univ.image S).filter (· ≠ 0)
  have hIS : ∀ S, IS S ⊆ Finset.univ.filter (· ≠ 0) := fun S v hv => by
    simp only [IS, Finset.mem_filter] at hv
    simp [hv.2]
  have hISc : ∀ S, (IS S).card ≤ 3 := fun S =>
    (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
  have hle : ∀ S, bAlg Fd O S ≤ rAlg Fd O (IS S) := fun S => by
    refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨i, rfl⟩)
    · exact fd_le_rAlg _ hx
    · by_cases h0 : S i = 0
      · show O (S i) ∈ _
        rw [h0, hO0]; exact Subalgebra.zero_mem _
      · exact op_mem_rAlg (by simp [IS, h0])
  let Ψ : ∀ S, bAlg Fd O S →+* Ω := fun S =>
    (ψ (IS S) (hIS S) (hISc S)).1.comp (Subalgebra.inclusion (hle S)).toRingHom
  -- the properties of `Ψ`
  have hΨF : ∀ S (x : bAlg Fd O S) (hx : (x : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Fd),
      Ψ S x = ε₀ ⟨x, hx⟩ := fun S x hx =>
    (hψ ∅ (IS S) (Finset.empty_subset _) (hIS S) (hISc S) x.1 (fd_le_rAlg ∅ hx) (hle S x.2)).symm
  have hlam0 : lam 0 = 0 := by simp [lam]
  have hΨO : ∀ S (x : bAlg Fd O S) (i : Fin 3), (x : Matrix (Fin n) (Fin n) (ZMod p)) = O (S i) →
      Ψ S x = lam (S i) := by
    intro S x i hx
    by_cases h0 : S i = 0
    · have : x = 0 := Subtype.ext (by rw [hx, h0, hO0]; rfl)
      rw [this, map_zero, h0, hlam0]
    · have hsub : ({S i} : Finset _) ⊆ IS S := Finset.singleton_subset_iff.2 (by simp [IS, h0])
      obtain ⟨xv, hxv⟩ := x
      simp only at hx
      subst hx
      simp only [lam, h0, ↓reduceDIte]
      exact (hψ {S i} (IS S) hsub (hIS S) (hISc S) _
        (op_mem_rAlg (Finset.mem_singleton_self _)) (hle S hxv)).symm
  have hΨA : ∀ S, c ≤ finrank (ZMod p) (annKer (bAlg Fd O S) (Ψ S)) := fun S =>
    le_trans (ψ (IS S) (hIS S) (hISc S)).2 (Submodule.finrank_mono (annKer_le_comp _ _))
  refine ⟨ε₀, lam, fun u v => ?_, fun a v => ?_, fun S _ => ⟨Ψ S, hΨF S, hΨO S, hΨA S⟩⟩
  · by_cases hu : u = 0
    · rw [hu, zero_add, hlam0, zero_add]
    let S : Fin 3 → Fin d0 → ZMod p := ![u, v, u + v]
    have m0 : O u ∈ bAlg Fd O S := op_mem_bAlg (O := O) S 0
    have m1 : O v ∈ bAlg Fd O S := op_mem_bAlg (O := O) S 1
    have m2 : O (u + v) ∈ bAlg Fd O S := op_mem_bAlg (O := O) S 2
    have e : (⟨O (u + v), m2⟩ : bAlg Fd O S) = ⟨O u, m0⟩ + ⟨O v, m1⟩ := Subtype.ext (hadd u v)
    have h2 : Ψ S ⟨O (u + v), m2⟩ = lam (u + v) := hΨO S _ 2 rfl
    have h0 : Ψ S ⟨O u, m0⟩ = lam u := hΨO S _ 0 rfl
    have h1 : Ψ S ⟨O v, m1⟩ = lam v := hΨO S _ 1 rfl
    rw [← h2, e, map_add, h0, h1]
  · by_cases hv : v = 0
    · rw [hv, smul_zero, hlam0, smul_zero]
    let S : Fin 3 → Fin d0 → ZMod p := ![v, a • v, 0]
    have m0 : O v ∈ bAlg Fd O S := op_mem_bAlg (O := O) S 0
    have m1 : O (a • v) ∈ bAlg Fd O S := op_mem_bAlg (O := O) S 1
    have e : (⟨O (a • v), m1⟩ : bAlg Fd O S) = a • ⟨O v, m0⟩ := Subtype.ext (hsm a v)
    have h1 : Ψ S ⟨O (a • v), m1⟩ = lam (a • v) := hΨO S _ 1 rfl
    have h0 : Ψ S ⟨O v, m0⟩ = lam v := hΨO S _ 0 rfl
    rw [← h1, e, ringHom_zsmul', h0]

/-- A ring map from a field (given by `IsField`) to a nontrivial ring has trivial kernel. -/
theorem eq_zero_of_isField {F R : Type*} [Ring F] [Semiring R] [Nontrivial R] (hF : IsField F)
    (ψ : F →+* R) (x : F) (hx : ψ x = 0) : x = 0 := by
  by_contra h
  obtain ⟨y, hy⟩ := hF.mul_inv_cancel h
  have := congrArg ψ hy
  rw [map_mul, hx, zero_mul, map_one] at this
  exact zero_ne_one this

/-- **A compatible field-value system in a given finite field `K` over a given embedding
`ε : 𝔽 → K`** (`tensor:compatible-field-quotients`, `tensor:ordinary-field-maps`), when every triple passes the test of Step T2
and `K` receives the field quotients of the singletons of the unit vectors of `A₁`: the values of
the system of `exists_sys_omega` lie in the copy of `K` inside `Ω` (they are generated by `ε₀(𝔽)`
and the values on the unit vectors, by linearity), and a Frobenius power matches the embeddings
of `𝔽`. -/
theorem exists_sys_field {c : ℕ} (hc : n < 2 * c) (hcn : c ≤ n) (hFd : IsField Fd)
    (hadd : ∀ u v, O (u + v) = O u + O v) (hsm : ∀ (a : ZMod p) v, O (a • v) = a • O v)
    (hpass : ∀ S : Fin 3 → Fin d0 → ZMod p, (∃ i, S i ≠ 0) → ∃ (L : Type) (_ : Field L)
      (φ : bAlg Fd O S →+* L), c ≤ finrank (ZMod p) (annKer (bAlg Fd O S) φ))
    {K : Type} [Field K] [Finite K] [Algebra (ZMod p) K] (ε : Fd →+* K)
    (hsing : ∀ i : Fin d0, ∃ χ : bAlg Fd O (s1 (Pi.single i 1)) →+* K,
      c ≤ finrank (ZMod p) (annKer (bAlg Fd O (s1 (Pi.single i 1))) χ)) :
    ∃ lam : (Fin d0 → ZMod p) → K,
      (∀ u v, lam (u + v) = lam u + lam v) ∧ (∀ (a : ZMod p) v, lam (a • v) = a • lam v) ∧
      ∀ S : Fin 3 → Fin d0 → ZMod p, (∃ i, S i ≠ 0) → ∃ ψ : bAlg Fd O S →+* K,
        (∀ (x : bAlg Fd O S) (hx : (x : Matrix (Fin n) (Fin n) (ZMod p)) ∈ Fd),
          ψ x = ε ⟨x, hx⟩) ∧
        (∀ (x : bAlg Fd O S) (i : Fin 3), (x : Matrix (Fin n) (Fin n) (ZMod p)) = O (S i) →
          ψ x = lam (S i)) ∧
        c ≤ finrank (ZMod p) (annKer (bAlg Fd O S) ψ) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  set D := finrank (ZMod p) K with hDdef
  have hD : 0 < D := Module.finrank_pos
  have hN : D * (n * n).factorial ≠ 0 := Nat.mul_ne_zero hD.ne' (Nat.factorial_ne_zero _)
  let Ω := GaloisField p (D * (n * n).factorial)
  have : Fintype Ω := Fintype.ofFinite Ω
  have hΩ : finrank (ZMod p) Ω = D * (n * n).factorial := GaloisField.finrank p hN
  have hdvd : ∀ k, 0 < k → k ≤ n * n → k ∣ finrank (ZMod p) Ω := fun k hk hkn => by
    rw [hΩ]; exact Dvd.dvd.mul_left (Nat.dvd_factorial hk hkn) _
  obtain ⟨ε₀, lam₀, hadd₀, hsm₀, hsys₀⟩ := exists_sys_omega hc hcn hFd hadd hsm hpass hdvd
  choose Ψ hΨF hΨO hΨA using hsys₀
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := K) (L := Ω)
    (by rw [hΩ]; exact dvd_mul_right _ _)
  have hinj : Function.Injective ι := ι.toRingHom.injective
  -- the copy of `K` in `Ω`: the elements fixed by `y ↦ y^(p^D)`
  have hcardK : Fintype.card K = p ^ D := (FiniteField.pow_finrank_eq_card p K).symm
  have hfixK : ∀ z : K, z ^ (p ^ D) = z := fun z => by rw [← hcardK]; exact FiniteField.pow_card z
  have hp1 : 1 < p ^ D := Nat.one_lt_pow hD.ne' (Fact.out : p.Prime).one_lt
  have hrange : ∀ y : Ω, y ^ (p ^ D) = y → y ∈ ι.range := by
    intro y hy
    set T := Finset.univ.filter fun y : Ω => y ^ (p ^ D) = y
    have hpoly : (Polynomial.X ^ (p ^ D) - Polynomial.X : Polynomial Ω) ≠ 0 :=
      Polynomial.X_pow_sub_X_ne_zero hp1
    have hT : T ⊆ (Polynomial.X ^ (p ^ D) - Polynomial.X : Polynomial Ω).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly]
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp [Polynomial.IsRoot, hz]
    have hTc : T.card ≤ p ^ D := (Finset.card_le_card hT).trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_X_pow_sub_X hp1).le))
    have hsub : Finset.univ.image ι ⊆ T := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hz
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← map_pow, hfixK]
    have hcard : (Finset.univ.image ι).card = p ^ D := by
      rw [Finset.card_image_of_injective _ (show Function.Injective ι from ι.toRingHom.injective),
        Finset.card_univ, hcardK]
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hTc)
    have hyT : y ∈ T := by simp [T, hy]
    rw [← heq] at hyT
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 hyT
    exact ⟨w, hw⟩
  set τ := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) Ω
  have hτ : ∀ (a : ℕ) (y : Ω), y ∈ ι.range → (τ ^ a) y ∈ ι.range := by
    intro a y hy
    refine hrange _ ?_
    obtain ⟨w, rfl⟩ := hy
    rw [← map_pow, ← map_pow, hfixK]
  -- the values on `𝔽`
  have hε₀ : ∀ x : Fd, ε₀ x ∈ ι.range := by
    intro x
    obtain ⟨a, ha⟩ := exists_frob_of_ker (p := p) (ι.toRingHom.comp ε) ε₀ fun b hb => by
      rw [eq_zero_of_isField hFd _ b hb, map_zero]
    rw [ha x]
    exact hτ a _ ⟨ε x, rfl⟩
  -- the values on the unit vectors
  have hunit : ∀ i : Fin d0, lam₀ (Pi.single i 1) ∈ ι.range := by
    intro i
    have hS : ∃ j, s1 (Pi.single i 1 : Fin d0 → ZMod p) j ≠ 0 := ⟨0, by
      show (Pi.single i 1 : Fin d0 → ZMod p) ≠ 0
      intro h
      have := congrFun h i
      simp at this⟩
    obtain ⟨χ, hχ⟩ := hsing i
    have hχ' : c ≤ finrank (ZMod p) (annKer _ (ι.toRingHom.comp χ)) := by
      rw [annKer_comp_inj _ _ ι.injective]; exact hχ
    obtain ⟨a, ha⟩ := exists_frob_of_ker (p := p) (ι.toRingHom.comp χ) (Ψ _ hS)
      (ker_eq_of_large _ _ hc hχ' (hΨA _ hS))
    have hv := hΨO _ hS ⟨_, op_mem_bAlg (O := O) (Fd := Fd) (s1 (Pi.single i 1)) 0⟩ 0 rfl
    have e : lam₀ (Pi.single i 1) = Ψ _ hS ⟨_, op_mem_bAlg (O := O) (Fd := Fd)
      (s1 (Pi.single i 1)) 0⟩ := hv.symm
    rw [e, ha]
    exact hτ a _ ⟨_, rfl⟩
  -- the values of `λ`
  let lamA : (Fin d0 → ZMod p) →+ Ω := AddMonoidHom.mk' lam₀ hadd₀
  have hlam : ∀ v, lam₀ v ∈ ι.range := by
    intro v
    have hv : v = ∑ i, v i • (Pi.single i 1 : Fin d0 → ZMod p) := by
      conv_lhs => rw [← Finset.univ_sum_single v]
      refine Finset.sum_congr rfl fun i _ => ?_
      funext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [hv, show lam₀ (∑ i, v i • (Pi.single i 1 : Fin d0 → ZMod p)) =
      lamA (∑ i, v i • (Pi.single i 1 : Fin d0 → ZMod p)) from rfl, map_sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    show lam₀ (v i • Pi.single i 1) ∈ ι.range
    rw [hsm₀]
    exact Subalgebra.smul_mem _ (hunit i) _
  -- the values of the ring maps
  have hΨr : ∀ S (hS : ∃ i, S i ≠ 0) (b : bAlg Fd O S), Ψ S hS b ∈ ι.range := by
    intro S hS ⟨b, hb⟩
    induction hb using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨i, rfl⟩
      · rw [hΨF S hS _ hy]; exact hε₀ _
      · rw [hΨO S hS _ i rfl]; exact hlam _
    | algebraMap r =>
      rw [hΨF S hS _ (Fd.algebraMap_mem r)]; exact hε₀ _
    | add y z hy hz ihy ihz =>
      have e : (⟨y + z, Subalgebra.add_mem _ hy hz⟩ : bAlg Fd O S) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add]; exact Subalgebra.add_mem _ ihy ihz
    | mul y z hy hz ihy ihz =>
      have e : (⟨y * z, Subalgebra.mul_mem _ hy hz⟩ : bAlg Fd O S) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul]; exact Subalgebra.mul_mem _ ihy ihz
  -- pulling back to `K`
  let eι := AlgEquiv.ofInjective ι ι.injective
  have heι : ∀ w : ι.range, ι (eι.symm w) = w := fun w => by
    rw [← AlgEquiv.ofInjective_apply ι ι.injective, AlgEquiv.apply_symm_apply]
  let pull : ∀ S (hS : ∃ i, S i ≠ 0), bAlg Fd O S →+* K := fun S hS =>
    eι.symm.toRingEquiv.toRingHom.comp ((Ψ S hS).codRestrict ι.range (hΨr S hS))
  have hpullι : ∀ S hS b, ι (pull S hS b) = Ψ S hS b := fun S hS b => heι _
  let εK : Fd →+* K := eι.symm.toRingEquiv.toRingHom.comp (ε₀.codRestrict ι.range hε₀)
  have hεKι : ∀ x, ι (εK x) = ε₀ x := fun x => heι _
  let lamK : (Fin d0 → ZMod p) → K := fun v => eι.symm ⟨lam₀ v, hlam v⟩
  have hlamKι : ∀ v, ι (lamK v) = lam₀ v := fun v => heι _
  obtain ⟨a, ha⟩ := exists_frob_of_ker (p := p) ε εK fun b hb => by
    rw [eq_zero_of_isField hFd _ b hb, map_zero]
  let σ : K ≃ₐ[ZMod p] K := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K ^ a).symm
  refine ⟨fun v => σ (lamK v), fun u v => ?_, fun r v => ?_, fun S hS =>
    ⟨σ.toRingEquiv.toRingHom.comp (pull S hS), fun x hx => ?_, fun x i hx => ?_, ?_⟩⟩
  · have : lamK (u + v) = lamK u + lamK v :=
      hinj (by rw [map_add, hlamKι, hlamKι, hlamKι, hadd₀])
    show σ (lamK (u + v)) = σ (lamK u) + σ (lamK v)
    rw [this, map_add]
  · have : lamK (r • v) = r • lamK v :=
      hinj (by rw [map_smul, hlamKι, hlamKι, hsm₀])
    show σ (lamK (r • v)) = r • σ (lamK v)
    rw [this, map_smul]
  · have h1 : pull S hS x = εK ⟨x, hx⟩ :=
      hinj (by rw [hpullι, hεKι, hΨF S hS x hx])
    show σ (pull S hS x) = ε ⟨x, hx⟩
    rw [h1, ha]
    exact σ.apply_symm_apply _
  · have h1 : pull S hS x = lamK (S i) :=
      hinj (by rw [hpullι, hlamKι, hΨO S hS x i hx])
    show σ (pull S hS x) = σ (lamK (S i))
    rw [h1]
  · have hann : annKer (bAlg Fd O S) (σ.toRingEquiv.toRingHom.comp (pull S hS)) =
        annKer (bAlg Fd O S) (Ψ S hS) := by
      rw [annKer_comp_inj _ _ σ.injective]
      ext u
      constructor
      · intro hu x hx
        exact hu x (by
          apply hinj
          rw [hpullι, hx, map_zero])
      · intro hu x hx
        exact hu x (by rw [← hpullι, hx, map_zero])
    rw [hann]
    exact hΨA S hS

end Sys

end GroupIso.W18FMaps
