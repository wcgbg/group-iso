import GroupIso.ThreeTensor.TTI2.Deep.W18FMaps.Bound

/-!
# The field factors of a listed algebra as ring maps

For a unital matrix algebra `B ≤ Mat_m(F_p)` spanned by the basis of an `AlgInst` and an output of
`struct:algebra` (`AlgInst.QuotSpec`, `Cited.ron90_quotient`), a factor `j` of size one is a
surjective ring map `f_j : B → K_j = F_p[x]/(g_j)` (`exists_facH`): its value at a basis matrix is
the listed image, at a combination of basis matrices the combination of the listed images, and
the annihilator of its kernel is `W15T23.annC` (`struct:algebra`, `tensor:field-quotient-alternative`).

Not a numbered environment; all proved.
-/

namespace GroupIso.W18FMaps

open Matrix Module
open GroupIso.W15T23 (entL degL i0 eq_i0 factorHom bHom E_eq_span_range epsC_eq epsC mem_B_iff
  annC mem_E_iff zmod_smul_eq_nsmul)
open GroupIso.W14T23 (annKer)

section Fac

variable {I : AlgInst} [Fact I.p.Prime]
  {B : Subalgebra (ZMod I.p) (Matrix (Fin I.m) (Fin I.m) (ZMod I.p))}

/-- **A factor of size one is a surjective ring map with the listed images.** -/
theorem exists_facH (hB : Subalgebra.toSubmodule B = I.E) {out : AlgInst.QuotOut}
    (hQ : I.QuotSpec out) (j : Fin out.t) (h : out.a j = 1) :
    ∃ f : B →+* (out.field I.p j).K,
      (∀ (c : Fin I.basis.length → ZMod I.p) (x : B),
        (x : Matrix (Fin I.m) (Fin I.m) (ZMod I.p)) = ∑ i, c i • I.dec (I.basis.getD i []) →
          f x = ∑ i, (c i).val • (out.field I.p j).dec (entL out i j)) ∧
      Function.Surjective f ∧ annKer B f = annC I out j h := by
  obtain ⟨-, -, -, -, -, π, hπb, hπ1, hπmul, hπsurj, -⟩ := hQ
  let πB := bHom hB π hπ1 hπmul
  have hval : ∀ (c : Fin I.basis.length → ZMod I.p),
      π (∑ i, c i • I.dec (I.basis.getD i [])) j (i0 h) (i0 h) =
        ∑ i, (c i).val • epsC I out i j h := by
    intro c
    rw [map_sum, Finset.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zmod_smul_eq_nsmul, map_nsmul, hπb i i.2]
    rfl
  refine ⟨factorHom πB j h, fun c x hx => ?_, fun z => ?_, ?_⟩
  · show π x.1 j (i0 h) (i0 h) = _
    rw [hx, hval]
    rfl
  · obtain ⟨x, hx, hxz⟩ := hπsurj (Pi.single j (Matrix.of fun _ _ => z))
    refine ⟨⟨x, (mem_B_iff hB x).2 hx⟩, ?_⟩
    show π x j (i0 h) (i0 h) = z
    rw [hxz, Pi.single_eq_same]
    rfl
  · ext u
    constructor
    · intro hu cf hcf
      have hx : ∑ i, cf i • I.dec (I.basis.getD i []) ∈ B :=
        (mem_B_iff hB _).2 ((mem_E_iff _).2 ⟨cf, rfl⟩)
      exact hu ⟨_, hx⟩ (by show π _ j _ _ = 0; rw [hval]; exact hcf)
    · intro hu x hx
      obtain ⟨cf, hcf⟩ := (mem_E_iff _).1 ((mem_B_iff hB _).1 x.2)
      have := hu cf (by
        have e : factorHom πB j h x = π x.1 j (i0 h) (i0 h) := rfl
        rw [e, ← hcf, hval] at hx
        exact hx)
      rw [hcf] at this
      exact this

/-- The value of a factor map at a listed basis matrix. -/
theorem facH_basis {out : AlgInst.QuotOut} {j : Fin out.t}
    {f : B →+* (out.field I.p j).K}
    (hf : ∀ (c : Fin I.basis.length → ZMod I.p) (x : B),
        (x : Matrix (Fin I.m) (Fin I.m) (ZMod I.p)) = ∑ i, c i • I.dec (I.basis.getD i []) →
          f x = ∑ i, (c i).val • (out.field I.p j).dec (entL out i j))
    (i : Fin I.basis.length) (x : B) (hx : (x : Matrix (Fin I.m) (Fin I.m) (ZMod I.p)) =
      I.dec (I.basis.getD i [])) :
    f x = (out.field I.p j).dec (entL out i j) := by
  rw [hf (Pi.single i 1) x (by
    rw [hx, Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, one_smul]),
    Finset.sum_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ZMod.val_zero, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, ZMod.val_one, one_smul]

end Fac

/-! ### The field factors of a commutative algebra -/

section Comm

variable {I : AlgInst} [Fact I.p.Prime]

/-- **A nonzero unital algebra has a factor**, and **a commutative one has factors of size one**:
the first factor of the output of `struct:algebra` exists and has size one. -/
theorem first_factor {out : AlgInst.QuotOut} (hQ : I.QuotSpec out) (h1 : (1 : Matrix (Fin I.m) (Fin I.m) (ZMod I.p)) ∈ I.E)
    (hm : 0 < I.m) (hcomm : ∀ x ∈ I.E, ∀ y ∈ I.E, x * y = y * x) :
    ∃ ht : 0 < out.t, out.a ⟨0, ht⟩ = 1 := by
  obtain ⟨-, hpos, hval, -, -, π, -, hπ1, hπmul, hπsurj, hπker⟩ := hQ
  have ht : 0 < out.t := by
    by_contra h0
    have h00 : out.t = 0 := by omega
    have hz : π 1 = 0 := funext fun j => absurd j.2 (by omega)
    obtain ⟨-, hn⟩ := (hπker 1 h1).1 hz
    obtain ⟨k, hk⟩ := hn 1 h1
    rw [mul_one, one_pow] at hk
    have := congrFun (congrFun hk ⟨0, hm⟩) ⟨0, hm⟩
    simp at this
  refine ⟨ht, le_antisymm ?_ (hpos _)⟩
  by_contra h2
  push Not at h2
  set j : Fin out.t := ⟨0, ht⟩
  have : Fact (Irreducible (out.field I.p j).toPoly) := ⟨(hval j).irreducible⟩
  have : Fact (out.field I.p j).p.Prime := ⟨(hval j).prime⟩
  let _ : Field (out.field I.p j).K := AdjoinRoot.instField (f := (out.field I.p j).toPoly)
  let a0 : Fin (out.a j) := ⟨0, by omega⟩
  let a1 : Fin (out.a j) := ⟨1, by omega⟩
  obtain ⟨x, hx, hxX⟩ := hπsurj (Pi.single j (Matrix.single a0 a1 1))
  obtain ⟨y, hy, hyY⟩ := hπsurj (Pi.single j (Matrix.single a1 a0 1))
  have e := congrArg π (hcomm x hx y hy)
  rw [hπmul x hx y hy, hπmul y hy x hx, hxX, hyY] at e
  have e' := congrFun e j
  simp only [Pi.mul_apply, Pi.single_eq_same] at e'
  have := congrFun (congrFun e' a0) a0
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same] at this
  have h01 : a0 ≠ a1 := fun h => by simp [a0, a1, Fin.ext_iff] at h
  simp [Matrix.single_apply] at this
  exact h01 this.symm

end Comm

/-! ### The degree of a field quotient with a nonzero annihilator -/

section Deg

variable {p n : ℕ} [Fact p.Prime] {B : Subalgebra (ZMod p) (Matrix (Fin n) (Fin n) (ZMod p))}

/-- **A field quotient acting faithfully on a nonzero subspace of `F_p^n` has at most `p^n`
elements**, so its degree is at most `n` (`tensor:compatible-field-quotients`: "Since the field acts faithfully
on a nonzero `𝔽`-subspace of `A`, `e_v ≤ a`"). -/
theorem finrank_le_of_annKer {L : Type*} [Field L] [Algebra (ZMod p) L] [Finite L] (f : B →+* L)
    (hs : Function.Surjective f) (hann : annKer B f ≠ ⊥) : finrank (ZMod p) L ≤ n := by
  classical
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann
  choose sec hsec using hs
  let φ : L → (Fin n → ZMod p) := fun z => ((sec z : B) : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ u
  have hinj : Function.Injective φ := by
    intro z z' hzz
    by_contra hne
    have hd : f (sec z - sec z') ≠ 0 := by
      rw [map_sub, hsec, hsec]; exact sub_ne_zero.2 hne
    obtain ⟨y, hy⟩ := GroupIso.W17FMaps.exists_inv_image f _ hd
    have h1 : f (1 - y * (sec z - sec z')) = 0 := by rw [map_sub, map_one, hy, sub_self]
    have h2 := hu _ h1
    have h3 : ((sec z : B) : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ u -
        ((sec z' : B) : Matrix (Fin n) (Fin n) (ZMod p)) *ᵥ u = 0 := sub_eq_zero.2 hzz
    simp only [Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h2
    rw [h3, Matrix.mulVec_zero, sub_zero] at h2
    exact hu0 h2
  have : Fintype L := Fintype.ofFinite L
  have hc := Fintype.card_le_of_injective φ hinj
  rw [← FiniteField.pow_finrank_eq_card p L, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  exact (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).1 hc

end Deg

end GroupIso.W18FMaps
