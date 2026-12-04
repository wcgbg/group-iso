import GroupIso.MatrixGroup.CentralProduct

/-!
# `app:matrix-links`: the subdirect-product argument, explicitly

`app:matrix-links` (proof of `app:matrix-links`). In the abstract setting `LinksSetting O M Ls Ks`
of `GroupIso.MatrixGroup.CentralProduct` (a group of full preimages: `O` plays `O_p(H)`, `M` the
kernel `M_blk`, and `Ks s ≤ Ls s` the block kernel and the preimage of the local component of
block `s`), this file constructs the factors of `C = O·[M, M]` explicitly, in the form the
algorithm of `app:matrix-links` computes them:

* `jker hS P = {m ∈ M : m is central modulo Ks s in Ls s for every s with P s}`; in particular
  `J s = jker hS (· = s)` is the kernel of `M → S_s/Z(S_s)` (`app:matrix-links`) and
  `Z₀ = jker hS (fun _ => True)` (`app:matrix-links`);
* `NC s`: `M` is noncentral at block `s`;
* for a noncentral block `s`, its diagonal class is `{j : J j = J s}` (`app:matrix-links`),
  `R s = jker hS (fun j => J j ≠ J s)` and `Q s = O ⊔ [R s, R s]` (`app:matrix-links`).

Results (all proved, the paper's own argument): `J j = J s` as soon as `J s ≤ J j`
(`J_eq_of_le`, the kernels are maximal, `app:matrix-links`); `R s` maps onto `M/J s`
(`R_sup_J`, the commutator argument of `app:matrix-links`); `M = (⨆ R s)·Z₀` (`M_le_sup_R_Z0`); the
factor properties `Q_sup_K` (image), `Q_le_K` (support), `Q_quasisimpleMod`, `Q_commute`,
`sup_Q` (`O ⊔ ⨆ Q = O ⊔ [M, M]`) and `index_le` (`[M : O·[M, M]] ≤ ∏ |Z(S_s)|`).

The statements `links_subdirect_perfect`, `links_index` and `links_factors` moved here unchanged
from `GroupIso.MatrixGroup.CentralProduct` and are proved from these.
-/

namespace GroupIso.MatrixGroup

open Subgroup commutatorElement

namespace LCLinks

section General

variable {G : Type*} [Group G]

/-- `X ≤ M` is normalised by `M` (a normal subgroup of `M`, in the ambient group). -/
def NormIn (M X : Subgroup G) : Prop := X ≤ M ∧ ∀ m ∈ M, ∀ x ∈ X, m * x * m⁻¹ ∈ X

/-- The join with a subgroup normalised by `A` is the set of products. -/
theorem mem_sup_iff_of_normalizes {A N : Subgroup G} (h : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N)
    {x : G} : x ∈ A ⊔ N ↔ ∃ a ∈ A, ∃ n ∈ N, a * n = x := by
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right A N (le_normalizer_iff.2 h)]
  rfl

/-- Commutators modulo `N` ignore factors central modulo `N`. -/
theorem comm_mul_central {A N : Subgroup G} (hN : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N)
    {x y z w : G} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (hcz : CentralMod A N z) (hcw : CentralMod A N w) :
    ⁅x, y⁆⁻¹ * ⁅x * z, y * w⁆ ∈ N := by
  have hNn : (N.subgroupOf A).Normal := ⟨fun n hn a => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hN a a.2 n hn⟩
  have hz' := (centralMod_iff hNn hz).1 hcz
  have hw' := (centralMod_iff hNn hw).1 hcw
  have key : QuotientGroup.mk' (N.subgroupOf A) (⁅(⟨x, hx⟩ : A), ⟨y, hy⟩⁆ : A) =
      QuotientGroup.mk' (N.subgroupOf A) (⁅(⟨x, hx⟩ : A) * ⟨z, hz⟩, (⟨y, hy⟩ : A) * ⟨w, hw⟩⁆ : A) := by
    rw [map_commutatorElement, map_commutatorElement, map_mul, map_mul]
    simp only [QuotientGroup.mk'_apply]
    rw [commutator_mul_central_left hz', commutator_mul_central_right hw']
  simp only [QuotientGroup.mk'_apply] at key
  have h := (QuotientGroup.eq).1 key
  rw [Subgroup.mem_subgroupOf] at h
  simpa [commutatorElement_def] using h

/-- Elements of `N` are central modulo `N`. -/
theorem centralMod_of_mem' {A N : Subgroup G} (hN : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) {q : G}
    (hq : q ∈ N) : CentralMod A N q := centralMod_of_mem hN hq

/-- If every element of `S` (resp. `T`) is an element of `S₁` (resp. `T₁`) times an element
central modulo `N`, then `[S, T] ≤ [S₁, T₁]·N`. -/
theorem commutator_le_of_decomp {A N S T S₁ T₁ : Subgroup G}
    (hN : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) (hS₁ : S₁ ≤ A) (hT₁ : T₁ ≤ A)
    (hSd : ∀ x ∈ S, ∃ x₁ ∈ S₁, ∃ z ∈ A, CentralMod A N z ∧ x₁ * z = x)
    (hTd : ∀ y ∈ T, ∃ y₁ ∈ T₁, ∃ w ∈ A, CentralMod A N w ∧ y₁ * w = y) :
    ⁅S, T⁆ ≤ ⁅S₁, T₁⁆ ⊔ N := by
  rw [Subgroup.commutator_le]
  intro x hx y hy
  obtain ⟨x₁, hx₁, z, hz, hcz, rfl⟩ := hSd x hx
  obtain ⟨y₁, hy₁, w, hw, hcw, rfl⟩ := hTd y hy
  have h := comm_mul_central hN (hS₁ hx₁) (hT₁ hy₁) hz hw hcz hcw
  have e : ⁅x₁ * z, y₁ * w⁆ = ⁅x₁, y₁⁆ * (⁅x₁, y₁⁆⁻¹ * ⁅x₁ * z, y₁ * w⁆) := by group
  rw [e]
  exact Subgroup.mul_mem_sup (Subgroup.commutator_mem_commutator hx₁ hy₁) h

variable {M : Subgroup G}

/-- `[A ⊔ N, B ⊔ N] ≤ [A, B] ⊔ N` for `N` normal in `M ⊇ A, B`. -/
theorem sup_comm_le {N A B : Subgroup G} (hN : NormIn M N) (hA : A ≤ M) (hB : B ≤ M) :
    ⁅A ⊔ N, B ⊔ N⁆ ≤ ⁅A, B⁆ ⊔ N := by
  refine commutator_le_of_decomp (A := M) hN.2 hA hB ?_ ?_
  · intro x hx
    obtain ⟨a, ha, n, hn, rfl⟩ :=
      (mem_sup_iff_of_normalizes fun a ha n hn => hN.2 a (hA ha) n hn).1 hx
    exact ⟨a, ha, n, hN.1 hn, centralMod_of_mem hN.2 hn, rfl⟩
  · intro x hx
    obtain ⟨a, ha, n, hn, rfl⟩ :=
      (mem_sup_iff_of_normalizes fun a ha n hn => hN.2 a (hB ha) n hn).1 hx
    exact ⟨a, ha, n, hN.1 hn, centralMod_of_mem hN.2 hn, rfl⟩

/-- The modular law, for `B` normalised by `A`. -/
theorem sup_inf_le {A B C : Subgroup G} (hAC : A ≤ C)
    (hB : ∀ a ∈ A, ∀ b ∈ B, a * b * a⁻¹ ∈ B) : (A ⊔ B) ⊓ C ≤ A ⊔ (B ⊓ C) := by
  rintro x ⟨hx, hxC⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_sup_iff_of_normalizes hB).1 hx
  have hbC : b ∈ C := by
    have := C.mul_mem (C.inv_mem (hAC ha)) hxC
    rwa [inv_mul_cancel_left] at this
  exact Subgroup.mul_mem_sup ha ⟨hb, hbC⟩

/-- `[A, B] ≤ A ⊓ B` for subgroups normal in `M`. -/
theorem comm_le_inf {A B : Subgroup G} (hA : NormIn M A) (hB : NormIn M B) :
    ⁅A, B⁆ ≤ A ⊓ B := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  refine ⟨?_, ?_⟩
  · have := hA.2 b (hB.1 hb) a⁻¹ (A.inv_mem ha)
    rw [show a * b * a⁻¹ * b⁻¹ = a * (b * a⁻¹ * b⁻¹) by group]
    exact A.mul_mem ha this
  · exact B.mul_mem (hB.2 a (hA.1 ha) b hb) (B.inv_mem hb)

theorem NormIn.inf {A B : Subgroup G} (hA : NormIn M A) (hB : NormIn M B) : NormIn M (A ⊓ B) :=
  ⟨inf_le_left.trans hA.1, fun m hm x hx => ⟨hA.2 m hm x hx.1, hB.2 m hm x hx.2⟩⟩

theorem NormIn.sup {A B : Subgroup G} (hA : NormIn M A) (hB : NormIn M B) : NormIn M (A ⊔ B) := by
  refine ⟨sup_le hA.1 hB.1, fun m hm x hx => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    (mem_sup_iff_of_normalizes fun a ha n hn => hB.2 a (hA.1 ha) n hn).1 hx
  have e : m * (a * b) * m⁻¹ = (m * a * m⁻¹) * (m * b * m⁻¹) := by group
  rw [e]
  exact Subgroup.mul_mem_sup (hA.2 m hm a ha) (hB.2 m hm b hb)

theorem mem_inf_iInf {ι : Type*} {F : Finset ι} {N : ι → Subgroup G} {x : G} :
    x ∈ M ⊓ ⨅ j ∈ F, N j ↔ x ∈ M ∧ ∀ j ∈ F, x ∈ N j := by
  simp [Subgroup.mem_iInf]

/-- `M ⊓ ⨅_{j ∈ F} N j` is normal in `M`. -/
theorem normIn_inf_iInf {ι : Type*} (F : Finset ι) (N : ι → Subgroup G)
    (hN : ∀ j ∈ F, NormIn M (N j)) : NormIn M (M ⊓ ⨅ j ∈ F, N j) := by
  refine ⟨inf_le_left, fun m hm x hx => ?_⟩
  rw [mem_inf_iInf] at hx ⊢
  exact ⟨M.mul_mem (M.mul_mem hm hx.1) (M.inv_mem hm), fun j hj => (hN j hj).2 m hm x (hx.2 j hj)⟩

/-- **Surjectivity onto a simple coordinate** (`app:matrix-links`): if `M/N` is perfect and each
`N j` (`j ∈ F`) satisfies `N j · N = M`, then `(⋂_{j ∈ F} N j) · N = M`. The induction step is
the commutator argument: `[A, N j] ≤ A ∩ N j` maps onto `[M/N, M/N] = M/N`. -/
theorem le_iInf_sup {ι : Type*} [DecidableEq ι] {Ns : Subgroup G} (hNs : NormIn M Ns)
    (hperf : M ≤ ⁅M, M⁆ ⊔ Ns) (N : ι → Subgroup G) (F : Finset ι)
    (hN : ∀ j ∈ F, NormIn M (N j)) (hpair : ∀ j ∈ F, M ≤ N j ⊔ Ns) :
    M ≤ (M ⊓ ⨅ j ∈ F, N j) ⊔ Ns := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F haF ih =>
    have hNF : ∀ j ∈ F, NormIn M (N j) := fun j hj => hN j (Finset.mem_insert_of_mem hj)
    have hA := normIn_inf_iInf F N hNF
    have ihF := ih hNF fun j hj => hpair j (Finset.mem_insert_of_mem hj)
    have ha := hN a (Finset.mem_insert_self a F)
    have h1 : ⁅M, M⁆ ≤ ⁅(M ⊓ ⨅ j ∈ F, N j), N a⁆ ⊔ Ns :=
      (Subgroup.commutator_mono ihF (hpair a (Finset.mem_insert_self a F))).trans
        (sup_comm_le hNs hA.1 ha.1)
    have h2 : ⁅(M ⊓ ⨅ j ∈ F, N j), N a⁆ ≤ M ⊓ ⨅ j ∈ insert a F, N j := by
      refine (comm_le_inf hA ha).trans ?_
      intro x hx
      obtain ⟨hx1, hx2⟩ := Subgroup.mem_inf.1 hx
      rw [mem_inf_iInf] at hx1 ⊢
      refine ⟨hx1.1, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact hx2
      · exact hx1.2 j hj
    calc M ≤ ⁅M, M⁆ ⊔ Ns := hperf
      _ ≤ (⁅(M ⊓ ⨅ j ∈ F, N j), N a⁆ ⊔ Ns) ⊔ Ns := sup_le_sup_right h1 _
      _ ≤ (M ⊓ ⨅ j ∈ insert a F, N j) ⊔ Ns := by
          rw [sup_assoc, sup_idem]; exact sup_le_sup_right h2 _

theorem commutator_self_le (A : Subgroup G) : ⁅A, A⁆ ≤ A := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  rw [commutatorElement_def]
  exact A.mul_mem (A.mul_mem (A.mul_mem ha hb) (A.inv_mem ha)) (A.inv_mem hb)

/-- A perfect group mapping onto a quasisimple group with central kernel is quasisimple: the
preimage of the centre is the centre (the argument of `LC.card_center_quot_eq_of_surj`, which
uses only perfectness). -/
theorem isQuasisimple_of_surj {Γ Λ : Type*} [Group Γ] [Group Λ] (f : Γ →* Λ)
    (hf : Function.Surjective f) (hperf : commutator Γ = ⊤) (hΛ : IsQuasisimple Λ)
    (hker : f.ker ≤ Subgroup.center Γ) : IsQuasisimple Γ := by
  refine ⟨hperf, ?_⟩
  set ψ := (QuotientGroup.mk' (Subgroup.center Λ)).comp f with hψ
  have hψs : Function.Surjective ψ := (QuotientGroup.mk'_surjective _).comp hf
  have hkerψ : ψ.ker = Subgroup.center Γ := by
    apply le_antisymm
    · intro x hx
      have hx' : f x ∈ Subgroup.center Λ := by
        rw [MonoidHom.mem_ker, hψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff] at hx
        exact hx
      have hc : ∀ y, x * y * x⁻¹ * y⁻¹ ∈ Subgroup.center Γ := fun y => hker (by
        rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv,
          ← Subgroup.mem_center_iff.1 hx' (f y)]
        group)
      let c : Γ →* Subgroup.center Γ :=
        { toFun := fun y => ⟨x * y * x⁻¹ * y⁻¹, hc y⟩
          map_one' := by ext; simp
          map_mul' := fun y z => by
            ext
            have hw := Subgroup.mem_center_iff.1 (hc z) y⁻¹
            simp only [Subgroup.coe_mul]
            calc x * (y * z) * x⁻¹ * (y * z)⁻¹ =
                x * y * x⁻¹ * ((x * z * x⁻¹ * z⁻¹) * y⁻¹) := by group
              _ = x * y * x⁻¹ * (y⁻¹ * (x * z * x⁻¹ * z⁻¹)) := by rw [hw]
              _ = x * y * x⁻¹ * y⁻¹ * (x * z * x⁻¹ * z⁻¹) := by group }
      have hle : commutator Γ ≤ c.ker := Group.Abelianization.commutator_le_ker c
      rw [hperf] at hle
      rw [Subgroup.mem_center_iff]
      intro y
      have h1 : c y = 1 := hle (Subgroup.mem_top y)
      have h2 : x * y * x⁻¹ * y⁻¹ = 1 := congrArg Subtype.val h1
      have h3 : x * y = y * x := by
        calc x * y = x * y * x⁻¹ * y⁻¹ * (y * x) := by group
          _ = y * x := by rw [h2, one_mul]
      exact h3.symm
    · intro z hz
      rw [MonoidHom.mem_ker, hψ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      exact Subgroup.map_center_le_center hf ⟨z, hz, rfl⟩
  have e : Γ ⧸ Subgroup.center Γ ≃* Λ ⧸ Subgroup.center Λ :=
    (QuotientGroup.quotientMulEquivOfEq hkerψ.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψs)
  have := hΛ.2
  exact e.isSimpleGroup

end General

/-! ## The factors in the setting of `app:matrix-links` -/

section Setting

variable {G : Type*} [Group G] {ι : Type*} {O M : Subgroup G} {Ls Ks : ι → Subgroup G}
  (hS : LinksSetting O M Ls Ks)

include hS in
theorem cen_of_mem_K {s : ι} {x : G} (hx : x ∈ Ks s) : CentralMod (Ls s) (Ks s) x :=
  centralMod_of_mem (hS.K_normal s) hx

/-- `jker hS P`: the elements of `M` central modulo `Ks s` in `Ls s` for every block `s`
with `P s`. `J s = jker hS (· = s)` is the kernel of `M → S_s/Z(S_s)` (`app:matrix-links`),
and `jker hS (fun _ => True)` is `Z₀` (`app:matrix-links`). -/
def jker (P : ι → Prop) : Subgroup G :=
  M ⊓ ⨅ s, ⨅ (_ : P s), centralModSub (Ls s) (Ks s) (hS.K_normal s)

theorem mem_jker {P : ι → Prop} {x : G} :
    x ∈ jker hS P ↔ x ∈ M ∧ ∀ s, P s → CentralMod (Ls s) (Ks s) x := by
  simp only [jker, Subgroup.mem_inf, Subgroup.mem_iInf]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, fun s hs => (h s hs).2⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun s hs => ⟨hS.M_le_L s hx, h s hs⟩⟩

/-- The kernel `J s` of `M → S_s/Z(S_s)`. -/
abbrev J (s : ι) : Subgroup G := jker hS (· = s)

theorem mem_J {s : ι} {x : G} : x ∈ J hS s ↔ x ∈ M ∧ CentralMod (Ls s) (Ks s) x := by
  rw [mem_jker]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, h s rfl⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun j hj => hj ▸ h⟩

theorem jker_le {P : ι → Prop} : jker hS P ≤ M := inf_le_left

theorem O_le_jker {P : ι → Prop} : O ≤ jker hS P := fun _ hx =>
  (mem_jker hS).2 ⟨hS.O_le_M hx, fun s _ => cen_of_mem_K hS (hS.O_le_K s hx)⟩

theorem jker_anti {P P' : ι → Prop} (h : ∀ s, P s → P' s) : jker hS P' ≤ jker hS P :=
  fun _ hx => (mem_jker hS).2 ⟨((mem_jker hS).1 hx).1, fun s hs => ((mem_jker hS).1 hx).2 s (h s hs)⟩

include hS in
/-- Conjugating an element central at block `s` by an element of `Ls s` keeps it central. -/
theorem cen_conj {s : ι} {m x : G} (hm : m ∈ Ls s) (hc : CentralMod (Ls s) (Ks s) x) :
    CentralMod (Ls s) (Ks s) (m * x * m⁻¹) := by
  intro g hg
  have hg' : m⁻¹ * g * m ∈ Ls s :=
    (Ls s).mul_mem ((Ls s).mul_mem ((Ls s).inv_mem hm) hg) hm
  have h := hS.K_normal s m hm _ (hc _ hg')
  have e : m * x * m⁻¹ * g * (m * x * m⁻¹)⁻¹ * g⁻¹ =
      m * (x * (m⁻¹ * g * m) * x⁻¹ * (m⁻¹ * g * m)⁻¹) * m⁻¹ := by group
  rw [e]; exact h

theorem jker_normIn {P : ι → Prop} : LCLinks.NormIn M (jker hS P) := by
  refine ⟨jker_le hS, fun m hm x hx => ?_⟩
  obtain ⟨hxM, hc⟩ := (mem_jker hS).1 hx
  exact (mem_jker hS).2 ⟨M.mul_mem (M.mul_mem hm hxM) (M.inv_mem hm),
    fun s hs => cen_conj hS (hS.M_le_L s hm) (hc s hs)⟩

include hS in
/-- Two elements of `M`, one of which is central at each block, commute modulo `O` (the block
actions are faithful modulo `O`). -/
theorem comm_mem_O {x y : G} (hx : x ∈ M) (hy : y ∈ M)
    (h : ∀ s, CentralMod (Ls s) (Ks s) x ∨ CentralMod (Ls s) (Ks s) y) :
    x * y * x⁻¹ * y⁻¹ ∈ O := by
  refine hS.faithful _ (M.mul_mem (M.mul_mem (M.mul_mem hx hy) (M.inv_mem hx)) (M.inv_mem hy))
    fun s => ?_
  rcases h s with hc | hc
  · exact hc y (hS.M_le_L s hy)
  · have := (Ks s).inv_mem (hc x (hS.M_le_L s hx))
    rwa [show (y * x * y⁻¹ * x⁻¹)⁻¹ = x * y * x⁻¹ * y⁻¹ by group] at this

/-- Elements of `Z₀` are central modulo `O` in `M` (`app:matrix-links`). -/
theorem Z0_central {z : G} (hz : z ∈ jker hS (fun _ => True)) : CentralMod M O z :=
  fun _ hm => comm_mem_O hS (jker_le hS hz) hm fun s => Or.inl (((mem_jker hS).1 hz).2 s trivial)

/-- `M` is noncentral at block `s`: the image of `M` in `S_s` is not central. -/
def NC (_ : LinksSetting O M Ls Ks) (s : ι) : Prop := ∃ m ∈ M, ¬ CentralMod (Ls s) (Ks s) m

theorem J_eq_M_of_not_NC {s : ι} (h : ¬ NC hS s) : J hS s = M := by
  apply le_antisymm (jker_le hS)
  intro m hm
  refine (mem_J hS).2 ⟨hm, ?_⟩
  by_contra hc
  exact h ⟨m, hm, hc⟩

theorem NC_of_J_ne {s : ι} (h : J hS s ≠ M) : NC hS s := by
  by_contra h'; exact h (J_eq_M_of_not_NC hS h')

theorem J_ne_M {s : ι} (h : NC hS s) : J hS s ≠ M := by
  intro he
  obtain ⟨m, hm, hc⟩ := h
  have hm' : m ∈ J hS s := by rw [he]; exact hm
  exact hc ((mem_J hS).1 hm').2

theorem nc_quasisimple {s : ι} (h : NC hS s) : IsQuasisimpleMod (Ls s) (Ks s) := by
  rcases hS.local_dich s with he | hq
  · exfalso
    obtain ⟨m, hm, hnc⟩ := h
    exact hnc (cen_of_mem_K hS (he ▸ hS.M_le_L s hm))
  · exact hq

theorem nc_cover {s : ι} (h : NC hS s) : Ls s ≤ M ⊔ Ks s := by
  rcases links_dichotomy hS s (nc_quasisimple hS h) with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨m, hm, hnc⟩ := h
    exact hnc (h1 m hm)

/-- At a noncentral block, every element of `Ls s` is an element of `M` modulo `Ks s`. -/
theorem nc_surj {s : ι} (h : NC hS s) {l : G} (hl : l ∈ Ls s) : ∃ m ∈ M, m⁻¹ * l ∈ Ks s := by
  obtain ⟨m, hm, k, hk, rfl⟩ := (mem_sup_iff_of_normalizes fun m hm k hk =>
    hS.K_normal s m (hS.M_le_L s hm) k hk).1 (nc_cover hS h hl)
  exact ⟨m, hm, by simpa using hk⟩

/-- At a noncentral block, `S_s` is perfect and is the image of `M`, so every element of `Ls s`
is a product of commutators of `M` modulo `Ks s` (`app:matrix-links`). -/
theorem nc_perfect {s : ι} (h : NC hS s) {x : G} (hx : x ∈ Ls s) :
    ∃ c ∈ ⁅M, M⁆, c⁻¹ * x ∈ Ks s := by
  obtain ⟨hKL, hN, hqs⟩ := nc_quasisimple hS h
  set φ := QuotientGroup.mk' ((Ks s).subgroupOf (Ls s))
  set M' := M.subgroupOf (Ls s)
  have hMtop : M'.map φ = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    induction y using QuotientGroup.induction_on with
    | H l =>
      obtain ⟨m, hm, hk⟩ := nc_surj hS h l.2
      refine ⟨⟨m, hS.M_le_L s hm⟩, Subgroup.mem_subgroupOf.2 hm, ?_⟩
      show (QuotientGroup.mk _ : Ls s ⧸ (Ks s).subgroupOf (Ls s)) = QuotientGroup.mk l
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simpa using hk
  have hcomm : ⁅M', M'⁆.map φ = ⊤ := by
    rw [Subgroup.map_commutator, hMtop, ← commutator_def]; exact hqs.1
  have hxmem : φ ⟨x, hx⟩ ∈ ⁅M', M'⁆.map φ := hcomm ▸ Subgroup.mem_top _
  obtain ⟨c, hc, hcx⟩ := hxmem
  refine ⟨c, ?_, ?_⟩
  · have e : ⁅M', M'⁆.map (Ls s).subtype = ⁅M, M⁆ := by
      rw [Subgroup.map_commutator, Subgroup.subgroupOf_map_subtype,
        inf_eq_left.2 (hS.M_le_L s)]
    exact e ▸ ⟨c, hc, rfl⟩
  · have := (QuotientGroup.eq).1 hcx
    rw [Subgroup.mem_subgroupOf] at this
    simpa using this

/-- `M/J s` is perfect at a noncentral block. -/
theorem M_le_comm_sup_J {s : ι} (h : NC hS s) : M ≤ ⁅M, M⁆ ⊔ J hS s := by
  intro m hm
  obtain ⟨c, hc, hk⟩ := nc_perfect hS h (hS.M_le_L s hm)
  have hcM := commutator_self_le M hc
  have hJ : c⁻¹ * m ∈ J hS s :=
    (mem_J hS).2 ⟨M.mul_mem (M.inv_mem hcM) hm, cen_of_mem_K hS hk⟩
  have := Subgroup.mul_mem_sup hc hJ
  rwa [mul_inv_cancel_left] at this

/-- **The kernels are maximal** (`app:matrix-links`): at a noncentral block, a normal subgroup
of `M` containing `J s` is `J s` or `M`. -/
theorem jker_max {s : ι} (h : NC hS s) {X : Subgroup G} (hX : LCLinks.NormIn M X)
    (hJX : J hS s ≤ X) : X ≤ J hS s ∨ M ≤ X := by
  obtain ⟨hKL, hN, hqs⟩ := nc_quasisimple hS h
  set φ := QuotientGroup.mk' ((Ks s).subgroupOf (Ls s))
  set X' := (X.subgroupOf (Ls s)).map φ
  have hX'n : X'.Normal := ⟨fun y hy g => by
    induction g using QuotientGroup.induction_on with
    | H l =>
      obtain ⟨m, hm, hk⟩ := nc_surj hS h l.2
      have hmL := hS.M_le_L s hm
      have hg : (QuotientGroup.mk l : Ls s ⧸ (Ks s).subgroupOf (Ls s)) = φ ⟨m, hmL⟩ := by
        show _ = (QuotientGroup.mk _ : Ls s ⧸ (Ks s).subgroupOf (Ls s))
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        have := (Ks s).inv_mem hk
        simpa using this
      rw [hg]
      obtain ⟨x, hx, rfl⟩ := hy
      have hx' : (x : G) ∈ X := hx
      refine ⟨⟨m, hmL⟩ * x * ⟨m, hmL⟩⁻¹, ?_, by simp only [map_mul, map_inv]⟩
      show ((⟨m, hmL⟩ * x * ⟨m, hmL⟩⁻¹ : Ls s) : G) ∈ X
      simpa using hX.2 m hm x hx'⟩
  by_cases htop : X' = ⊤
  · right
    intro m hm
    have : φ ⟨m, hS.M_le_L s hm⟩ ∈ X' := htop ▸ Subgroup.mem_top _
    obtain ⟨x, hx, hxm⟩ := this
    have hk := (QuotientGroup.eq).1 hxm
    rw [Subgroup.mem_subgroupOf] at hk
    have hx : (x : G) ∈ X := hx
    have hxM : (x : G) ∈ M := hX.1 hx
    have hJ : (x : G)⁻¹ * m ∈ J hS s :=
      (mem_J hS).2 ⟨M.mul_mem (M.inv_mem hxM) hm, cen_of_mem_K hS (by simpa using hk)⟩
    have := X.mul_mem hx (hJX hJ)
    simpa using this
  · left
    have hc := hqs.le_center_of_normal hX'n htop
    intro x hx
    refine (mem_J hS).2 ⟨hX.1 hx, ?_⟩
    rw [centralMod_iff hN (hS.M_le_L s (hX.1 hx))]
    exact hc ⟨⟨x, hS.M_le_L s (hX.1 hx)⟩, Subgroup.mem_subgroupOf.2 hx, rfl⟩

/-- Comparable kernels at noncentral blocks are equal (`J_s ⊆ J_j` means `s` and `j` are in the
same diagonal class, `app:matrix-links`). -/
theorem J_eq_of_le {s j : ι} (hs : NC hS s) (hj : NC hS j) (hle : J hS s ≤ J hS j) :
    J hS j = J hS s := by
  rcases jker_max hS hs (jker_normIn hS) hle with h | h
  · exact le_antisymm h hle
  · exact absurd (le_antisymm (jker_le hS) h) (J_ne_M hS hj)

/-- Distinct kernels at a noncentral block generate `M`. -/
theorem M_le_J_sup {s j : ι} (hs : NC hS s) (hne : J hS j ≠ J hS s) : M ≤ J hS j ⊔ J hS s := by
  by_cases hj : NC hS j
  · rcases jker_max hS hs ((jker_normIn hS).sup (jker_normIn hS)) le_sup_right with h | h
    · exact absurd (J_eq_of_le hS hj hs (le_sup_left.trans h)).symm hne
    · exact h
  · rw [J_eq_M_of_not_NC hS hj]; exact le_sup_left

/-! ### The factors -/

/-- `Z₀ = M ∩ ⋂_s J_s` (`app:matrix-links`). -/
abbrev Z0 : Subgroup G := jker hS (fun _ => True)

/-- `R s = ⋂_{J j ≠ J s} J j`: the elements of `M` central at every block outside the diagonal
class `{j : J j = J s}` of `s` (`app:matrix-links`). -/
abbrev R (s : ι) : Subgroup G := jker hS (fun j => J hS j ≠ J hS s)

/-- `Q s = O·[R s, R s]`, the factor of the diagonal class of `s` (`app:matrix-links`). -/
abbrev Q (s : ι) : Subgroup G := O ⊔ ⁅R hS s, R hS s⁆

theorem R_cen {s j : ι} (hne : J hS j ≠ J hS s) {r : G} (hr : r ∈ R hS s) :
    CentralMod (Ls j) (Ks j) r := ((mem_jker hS).1 hr).2 j hne

theorem R_inf_J_le (s : ι) : R hS s ⊓ J hS s ≤ Z0 hS := by
  intro x hx
  obtain ⟨hxR, hxJ⟩ := Subgroup.mem_inf.1 hx
  refine (mem_jker hS).2 ⟨jker_le hS hxR, fun j _ => ?_⟩
  by_cases hj : J hS j = J hS s
  · have : x ∈ J hS j := by rw [hj]; exact hxJ
    exact ((mem_J hS).1 this).2
  · exact R_cen hS hj hxR

/-- **`R s` maps onto `M/J s`** (`app:matrix-links`): `M = R s · J s` at a noncentral block. -/
theorem R_sup_J [Fintype ι] {s : ι} (hs : NC hS s) : M ≤ R hS s ⊔ J hS s := by
  classical
  have h := le_iInf_sup (jker_normIn hS) (M_le_comm_sup_J hS hs) (fun j => J hS j)
    (Finset.univ.filter fun j => J hS j ≠ J hS s) (fun j _ => jker_normIn hS)
    (fun j hj => M_le_J_sup hS hs (Finset.mem_filter.1 hj).2)
  have e : M ⊓ ⨅ j ∈ (Finset.univ.filter fun j => J hS j ≠ J hS s), J hS j = R hS s := by
    ext x
    rw [mem_inf_iInf, mem_jker]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun j hj => ((mem_J hS).1 (h j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))).2⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, fun j hj => (mem_J hS).2 ⟨hx, h j (Finset.mem_filter.1 hj).2⟩⟩
  rwa [e] at h

/-- `R s / Z₀ ≅ M / J s` is perfect: `R s = [R s, R s]·Z₀` (`app:matrix-links`). -/
theorem R_le_comm_sup_Z0 [Fintype ι] {s : ι} (hs : NC hS s) :
    R hS s ≤ ⁅R hS s, R hS s⁆ ⊔ Z0 hS := by
  have hRM : R hS s ≤ M := jker_le hS
  have hJ : LCLinks.NormIn M (J hS s) := jker_normIn hS
  have h1 : M ≤ ⁅R hS s, R hS s⁆ ⊔ J hS s := by
    refine (M_le_comm_sup_J hS hs).trans (sup_le ?_ le_sup_right)
    exact (Subgroup.commutator_mono (R_sup_J hS hs) (R_sup_J hS hs)).trans
      (sup_comm_le hJ hRM hRM)
  intro x hx
  have hx' : x ∈ (⁅R hS s, R hS s⁆ ⊔ J hS s) ⊓ R hS s := ⟨h1 (hRM hx), hx⟩
  have h2 := sup_inf_le (commutator_self_le _)
    (fun a ha b hb => hJ.2 a (hRM (commutator_self_le _ ha)) b hb) hx'
  have h3 : ⁅R hS s, R hS s⁆ ⊔ (J hS s ⊓ R hS s) ≤ ⁅R hS s, R hS s⁆ ⊔ Z0 hS :=
    sup_le_sup_left (by rw [inf_comm]; exact R_inf_J_le hS s) _
  exact h3 h2

theorem inf_iInf_insert [DecidableEq ι] {a : ι} {S : Finset ι} :
    M ⊓ ⨅ j ∈ insert a S, J hS j = (M ⊓ ⨅ j ∈ S, J hS j) ⊓ J hS a := by
  ext x
  rw [mem_inf_iInf, Subgroup.mem_inf, mem_inf_iInf]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx, fun j hj => h j (Finset.mem_insert_of_mem hj)⟩, h a (Finset.mem_insert_self a S)⟩
  · rintro ⟨⟨hx, h⟩, ha⟩
    refine ⟨hx, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact ha
    · exact h j hj

theorem inf_iInf_univ [Fintype ι] : M ⊓ ⨅ j ∈ (Finset.univ : Finset ι), J hS j = Z0 hS := by
  ext x
  rw [mem_inf_iInf, mem_jker]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, fun j _ => ((mem_J hS).1 (h j (Finset.mem_univ j))).2⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, fun j _ => (mem_J hS).2 ⟨hx, h j trivial⟩⟩

/-- The induction step of `M_le_sup_R_Z0`: adding a block. -/
theorem crt_step [Fintype ι] {P B : Subgroup G} (hBM : B ≤ M) (a : ι) (hP : ∀ s, NC hS s → R hS s ≤ P) (hBJ : ∀ s, NC hS s → (∀ x ∈ B, x ∈ J hS s) ∨ R hS s ≤ B)
    (ih : M ≤ P ⊔ B) : M ≤ P ⊔ (B ⊓ J hS a) := by
  by_cases ha : NC hS a
  · rcases hBJ a ha with h | hRB
    · have : B ⊓ J hS a = B := inf_eq_left.2 fun x hx => h x hx
      rw [this]; exact ih
    · have hB' : B ≤ R hS a ⊔ (J hS a ⊓ B) := by
        intro x hx
        have hx' : x ∈ (R hS a ⊔ J hS a) ⊓ B := ⟨R_sup_J hS ha (hBM hx), hx⟩
        exact sup_inf_le hRB (fun r hr b hb => (jker_normIn hS).2 r (jker_le hS hr) b hb) hx'
      calc M ≤ P ⊔ B := ih
        _ ≤ P ⊔ (R hS a ⊔ (J hS a ⊓ B)) := sup_le_sup_left hB' _
        _ = P ⊔ (J hS a ⊓ B) := by rw [← sup_assoc, sup_eq_left.2 (hP a ha)]
        _ = P ⊔ (B ⊓ J hS a) := by rw [inf_comm]
  · have : B ⊓ J hS a = B := by rw [J_eq_M_of_not_NC hS ha]; exact inf_eq_left.2 hBM
    rw [this]; exact ih

/-- **The subdirect decomposition** (`app:matrix-links`): `M = (⨆_{noncentral s} R s)·Z₀`.
By induction on a set `S` of blocks, `M = (⨆ R s)·(M ∩ ⋂_{j ∈ S} J j)`: adding a block `a` whose
kernel differs from those already present, `R a ≤ ⋂_{j ∈ S} J j` and `M = R a · J a` (modular
law). -/
theorem M_le_sup_R_Z0 [Fintype ι] : M ≤ (⨆ s, ⨆ (_ : NC hS s), R hS s) ⊔ Z0 hS := by
  classical
  have hP : ∀ s, NC hS s → R hS s ≤ ⨆ s, ⨆ (_ : NC hS s), R hS s :=
    fun s hs => le_iSup₂_of_le s hs le_rfl
  have key : ∀ S : Finset ι, M ≤ (⨆ s, ⨆ (_ : NC hS s), R hS s) ⊔ (M ⊓ ⨅ j ∈ S, J hS j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S _ ih =>
      rw [inf_iInf_insert]
      refine crt_step hS inf_le_left a hP (fun s _ => ?_) ih
      by_cases hex : ∃ j ∈ S, J hS j = J hS s
      · obtain ⟨j, hj, hjs⟩ := hex
        left
        intro x hx
        rw [← hjs]; exact (mem_inf_iInf.1 hx).2 j hj
      · right
        push Not at hex
        exact fun x hx => mem_inf_iInf.2 ⟨jker_le hS hx, fun j hj =>
          (mem_J hS).2 ⟨jker_le hS hx, R_cen hS (hex j hj) hx⟩⟩
  have := key Finset.univ
  rwa [inf_iInf_univ] at this

/-- `M = (⨆_{noncentral s} [R s, R s])·Z₀`. -/
theorem M_le_sup_commR_Z0 [Fintype ι] :
    M ≤ (⨆ s, ⨆ (_ : NC hS s), ⁅R hS s, R hS s⁆) ⊔ Z0 hS := by
  refine (M_le_sup_R_Z0 hS).trans (sup_le ?_ le_sup_right)
  refine iSup₂_le fun s hs => (R_le_comm_sup_Z0 hS hs).trans ?_
  have h : ⁅R hS s, R hS s⁆ ≤ ⨆ s, ⨆ (_ : NC hS s), ⁅R hS s, R hS s⁆ :=
    le_iSup₂_of_le (f := fun s (_ : NC hS s) => ⁅R hS s, R hS s⁆) s hs le_rfl
  exact sup_le_sup_right h _

/-- **`M/Z₀` is perfect** (`app:matrix-links`): `M = [M, M]·Z₀`. -/
theorem M_le_comm_sup_Z0 [Fintype ι] : M ≤ ⁅M, M⁆ ⊔ Z0 hS := by
  refine (M_le_sup_commR_Z0 hS).trans (sup_le_sup_right ?_ _)
  exact iSup₂_le fun _ _ => Subgroup.commutator_mono (jker_le hS) (jker_le hS)

theorem Q_le_R (s : ι) : Q hS s ≤ R hS s := sup_le (O_le_jker hS) (commutator_self_le _)

theorem Q_le_M (s : ι) : Q hS s ≤ M := (Q_le_R hS s).trans (jker_le hS)

/-- **Support** (`app:matrix-links`): off the diagonal class of `s`, `Q s` acts trivially. -/
theorem Q_le_K {s j : ι} (hne : J hS j ≠ J hS s) : Q hS s ≤ Ks j := by
  refine sup_le (hS.O_le_K j) ?_
  rw [Subgroup.commutator_le]
  intro r hr r' hr'
  rw [commutatorElement_def]
  exact R_cen hS hne hr r' (hS.M_le_L j (jker_le hS hr'))

/-- **Image** (`app:matrix-links`): on the diagonal class of `s`, `Q s` maps onto `S_j`. -/
theorem Q_sup_K [Fintype ι] {s j : ι} (hs : NC hS s) (hj : J hS j = J hS s) :
    Q hS s ⊔ Ks j = Ls j := by
  have hjnc : NC hS j := NC_of_J_ne hS (hj ▸ J_ne_M hS hs)
  apply le_antisymm (sup_le ((Q_le_M hS s).trans (hS.M_le_L j)) (hS.K_le_L j))
  intro x hx
  obtain ⟨c, hc, hk⟩ := nc_perfect hS hjnc hx
  have hdec : ∀ m ∈ M, ∃ r ∈ R hS s, ∃ z ∈ Ls j, CentralMod (Ls j) (Ks j) z ∧ r * z = m := by
    intro m hm
    obtain ⟨r, hr, z, hz, rfl⟩ := (mem_sup_iff_of_normalizes (fun a ha b hb =>
      (jker_normIn hS).2 a (jker_le hS ha) b hb)).1 (R_sup_J hS hs hm)
    have hz' : z ∈ J hS j := by rw [hj]; exact hz
    exact ⟨r, hr, z, hS.M_le_L j (jker_le hS hz), ((mem_J hS).1 hz').2, rfl⟩
  have hRL : R hS s ≤ Ls j := (jker_le hS).trans (hS.M_le_L j)
  have hcomm : ⁅M, M⁆ ≤ ⁅R hS s, R hS s⁆ ⊔ Ks j :=
    commutator_le_of_decomp (A := Ls j) (hS.K_normal j) hRL hRL hdec hdec
  have hc' := hcomm hc
  have e : x = c * (c⁻¹ * x) := by group
  rw [e]
  exact Subgroup.mul_mem _ ((sup_le_sup_right (le_sup_right : ⁅R hS s, R hS s⁆ ≤ Q hS s) _) hc')
    (Subgroup.mem_sup_right hk)

/-- `Q s` is perfect modulo `O` (`app:matrix-links`). -/
theorem Q_le_comm_sup_O [Fintype ι] {s : ι} (hs : NC hS s) :
    Q hS s ≤ ⁅Q hS s, Q hS s⁆ ⊔ O := by
  have hcRM : ⁅R hS s, R hS s⁆ ≤ M := (commutator_self_le _).trans (jker_le hS)
  have hdec : ∀ r ∈ R hS s, ∃ c ∈ ⁅R hS s, R hS s⁆, ∃ z ∈ M, CentralMod M O z ∧ c * z = r := by
    intro r hr
    obtain ⟨c, hc, z, hz, rfl⟩ := (mem_sup_iff_of_normalizes (fun a ha b hb =>
      (jker_normIn hS).2 a (hcRM ha) b hb)).1 (R_le_comm_sup_Z0 hS hs hr)
    exact ⟨c, hc, z, jker_le hS hz, Z0_central hS hz, rfl⟩
  have hRR : ⁅R hS s, R hS s⁆ ≤ ⁅⁅R hS s, R hS s⁆, ⁅R hS s, R hS s⁆⁆ ⊔ O :=
    commutator_le_of_decomp (A := M) hS.O_normal hcRM hcRM hdec hdec
  exact sup_le le_sup_right (hRR.trans (sup_le_sup_right
    (Subgroup.commutator_mono le_sup_right le_sup_right) _))

/-- **`Q s` is quasisimple modulo `O`** (`app:matrix-links`): it is perfect modulo `O` and maps
onto the quasisimple `S_s` with kernel inside `Z₀`, which is central modulo `O`. -/
theorem Q_quasisimpleMod [Fintype ι] {s : ι} (hs : NC hS s) : IsQuasisimpleMod (Q hS s) O := by
  have hOQ : O ≤ Q hS s := le_sup_left
  have hQM := Q_le_M hS s
  have hON : (O.subgroupOf (Q hS s)).Normal := ⟨fun o ho q => by
    rw [Subgroup.mem_subgroupOf] at ho ⊢
    simpa using hS.O_normal q (hQM q.2) o ho⟩
  refine ⟨hOQ, hON, ?_⟩
  obtain ⟨hKL, hKN, hqs⟩ := nc_quasisimple hS hs
  have hQL : Q hS s ≤ Ls s := hQM.trans (hS.M_le_L s)
  let f : Q hS s ⧸ O.subgroupOf (Q hS s) →* Ls s ⧸ (Ks s).subgroupOf (Ls s) :=
    QuotientGroup.map _ _ (Subgroup.inclusion hQL) (fun x hx => by
      rw [Subgroup.mem_comap, Subgroup.mem_subgroupOf]
      exact hS.O_le_K s (Subgroup.mem_subgroupOf.1 hx))
  have hsurj : Function.Surjective f := by
    intro a
    induction a using QuotientGroup.induction_on with
    | H a =>
      have htop : (Q hS s).subgroupOf (Ls s) ⊔ (Ks s).subgroupOf (Ls s) = ⊤ := by
        rw [← Subgroup.subgroupOf_sup hQL hKL, Q_sup_K hS hs rfl, Subgroup.subgroupOf_self]
      have ha : a ∈ (Q hS s).subgroupOf (Ls s) ⊔ (Ks s).subgroupOf (Ls s) :=
        htop ▸ Subgroup.mem_top a
      obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 ha
      refine ⟨QuotientGroup.mk ⟨y, Subgroup.mem_subgroupOf.1 hy⟩, ?_⟩
      show QuotientGroup.mk (Subgroup.inclusion hQL ⟨y, _⟩) = _
      rw [QuotientGroup.eq]
      have : (Subgroup.inclusion hQL ⟨(y : G), Subgroup.mem_subgroupOf.1 hy⟩)⁻¹ * (y * z) = z := by
        apply Subtype.ext; simp
      rw [this]; exact hz
  have hperf : commutator (Q hS s ⧸ O.subgroupOf (Q hS s)) = ⊤ := by
    rw [eq_top_iff]
    rintro y -
    induction y using QuotientGroup.induction_on with
    | H q =>
      have hnorm : ∀ a ∈ ⁅Q hS s, Q hS s⁆, ∀ o ∈ O, a * o * a⁻¹ ∈ O := fun a ha o ho =>
        hS.O_normal a (hQM (commutator_self_le _ ha)) o ho
      obtain ⟨c, hc, o, ho, hco⟩ :=
        (mem_sup_iff_of_normalizes hnorm).1 (Q_le_comm_sup_O hS hs q.2)
      have hc' : c ∈ Subgroup.map (Q hS s).subtype
          ⁅(⊤ : Subgroup (Q hS s)), (⊤ : Subgroup (Q hS s))⁆ := by
        rw [Subgroup.map_commutator, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
        exact hc
      obtain ⟨c', hc'm, rfl⟩ := hc'
      have e : (QuotientGroup.mk q : Q hS s ⧸ O.subgroupOf (Q hS s)) = QuotientGroup.mk c' := by
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        have : ((q⁻¹ * c' : Q hS s) : G) = o⁻¹ := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← hco, Subgroup.coe_subtype]
          group
        rw [this]; exact O.inv_mem ho
      rw [e, commutator_def]
      have hmem : QuotientGroup.mk' (O.subgroupOf (Q hS s)) c' ∈
          Subgroup.map (QuotientGroup.mk' (O.subgroupOf (Q hS s)))
            ⁅(⊤ : Subgroup (Q hS s)), (⊤ : Subgroup (Q hS s))⁆ :=
        ⟨c', hc'm, rfl⟩
      rw [Subgroup.map_commutator] at hmem
      exact Subgroup.commutator_mono le_top le_top hmem
  have hker : f.ker ≤ Subgroup.center _ := by
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H q =>
      have h1 : f (QuotientGroup.mk q) = QuotientGroup.mk (Subgroup.inclusion hQL q) := rfl
      rw [MonoidHom.mem_ker, h1, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hx
      have hqZ : (q : G) ∈ Z0 hS := R_inf_J_le hS s ⟨Q_le_R hS s q.2,
        (mem_J hS).2 ⟨hQM q.2, cen_of_mem_K hS hx⟩⟩
      have hc : CentralMod (Q hS s) O q := fun g hg => Z0_central hS hqZ g (hQM hg)
      exact (centralMod_iff hON q.2).1 hc
  exact isQuasisimple_of_surj f hsurj hperf hqs hker

/-- **Distinct factors commute modulo `O`** (`app:matrix-links`). -/
theorem Q_commute {s s' : ι} (hne : J hS s ≠ J hS s') {q q' : G} (hq : q ∈ Q hS s)
    (hq' : q' ∈ Q hS s') : q * q' * q⁻¹ * q'⁻¹ ∈ O := by
  have hr := Q_le_R hS s hq
  have hr' := Q_le_R hS s' hq'
  refine comm_mem_O hS (jker_le hS hr) (jker_le hS hr') fun j => ?_
  by_cases hj : J hS j = J hS s
  · right; exact R_cen hS (hj ▸ hne) hr'
  · left; exact R_cen hS hj hr

/-- **The factors generate `C`** (`app:matrix-links`): `O·⨆ Q s = O·[M, M]`. -/
theorem sup_Q [Fintype ι] : O ⊔ (⨆ s, ⨆ (_ : NC hS s), Q hS s) = O ⊔ ⁅M, M⁆ := by
  apply le_antisymm
  · exact sup_le le_sup_left (iSup₂_le fun s _ => sup_le le_sup_left
      (le_sup_of_le_right (Subgroup.commutator_mono (jker_le hS) (jker_le hS))))
  · refine sup_le le_sup_left ?_
    set P := ⨆ s, ⨆ (_ : NC hS s), ⁅R hS s, R hS s⁆ with hPdef
    have hPM : P ≤ M := iSup₂_le fun s _ => (commutator_self_le _).trans (jker_le hS)
    have hdec : ∀ m ∈ M, ∃ c ∈ P, ∃ z ∈ M, CentralMod M O z ∧ c * z = m := by
      intro m hm
      obtain ⟨c, hc, z, hz, rfl⟩ := (mem_sup_iff_of_normalizes (fun a ha b hb =>
        (jker_normIn hS).2 a (hPM ha) b hb)).1 (M_le_sup_commR_Z0 hS hm)
      exact ⟨c, hc, z, jker_le hS hz, Z0_central hS hz, rfl⟩
    have h1 := commutator_le_of_decomp (A := M) hS.O_normal hPM hPM hdec hdec
    refine h1.trans (sup_le ?_ le_sup_left)
    refine (commutator_self_le P).trans (iSup₂_le fun s hs => ?_)
    exact le_sup_of_le_right (le_iSup₂_of_le s hs le_sup_right)

theorem R_congr {s s' : ι} (h : J hS s = J hS s') : R hS s = R hS s' := by
  show jker hS (fun j => J hS j ≠ J hS s) = jker hS (fun j => J hS j ≠ J hS s')
  rw [h]

theorem Q_congr {s s' : ι} (h : J hS s = J hS s') : Q hS s = Q hS s' := by
  show O ⊔ ⁅R hS s, R hS s⁆ = O ⊔ ⁅R hS s', R hS s'⁆
  rw [R_congr hS h]

/-- `[M, M]` is normal in `M`. -/
theorem comm_normIn : LCLinks.NormIn M ⁅M, M⁆ := by
  refine ⟨commutator_self_le M, fun m hm x hx => ?_⟩
  have h : M ≤ Subgroup.normalizer ((⁅M, M⁆ : Subgroup G) : Set G) :=
    (Subgroup.le_normalizer_iff_commutator_le_right).2
      (Subgroup.commutator_mono_right (commutator_self_le M))
  exact (Subgroup.le_normalizer_iff.1 h) m hm x hx

include hS in
/-- `[M : O·[M, M]] ≤ |Z₀/O| ≤ ∏_s |Z(S_s)|` (`app:matrix-links`): `M = [M, M]·Z₀`, and
`Z₀/O` embeds in the product of the centres of the local components. -/
theorem index_le [Finite G] [Fintype ι] :
    (O ⊔ ⁅M, M⁆).relIndex M ≤ ∏ s, centerCard (Ls s) (Ks s) := by
  classical
  have hN : ∀ s, ((Ks s).subgroupOf (Ls s)).Normal := fun s => ⟨fun k hk l => by
    rw [Subgroup.mem_subgroupOf] at hk ⊢
    simpa using hS.K_normal s l l.2 k hk⟩
  have hz : ∀ m : G, ∃ z : G, m ∈ M → z ∈ Z0 hS ∧ m * z⁻¹ ∈ ⁅M, M⁆ := by
    intro m
    by_cases hm : m ∈ M
    · obtain ⟨c, hc, z, hz, rfl⟩ := (mem_sup_iff_of_normalizes (fun a ha b hb =>
        (jker_normIn hS).2 a (commutator_self_le M ha) b hb)).1 (M_le_comm_sup_Z0 hS hm)
      exact ⟨z, fun _ => ⟨hz, by simpa using hc⟩⟩
    · exact ⟨1, fun h => absurd h hm⟩
  choose zf hzf using hz
  let Y := ∀ s, Subgroup.center (Ls s ⧸ (Ks s).subgroupOf (Ls s))
  let f : G → Y := fun m s =>
    if h : zf m ∈ Ls s ∧ CentralMod (Ls s) (Ks s) (zf m) then
      ⟨QuotientGroup.mk ⟨zf m, h.1⟩, (centralMod_iff (hN s) h.1).1 h.2⟩
    else 1
  have hY : Nat.card Y = ∏ s, centerCard (Ls s) (Ks s) := by
    rw [Nat.card_pi]
    refine Finset.prod_congr rfl fun s _ => ?_
    unfold centerCard
    rw [dite_eq_left_of_eq_true (eq_true (hN s))]
  rw [← hY]
  refine relIndex_le_of_fiber f fun x hx y hy hxy => ?_
  obtain ⟨hzx, hcx⟩ := hzf x hx
  obtain ⟨hzy, hcy⟩ := hzf y hy
  have hzxM := jker_le hS hzx
  have hzyM := jker_le hS hzy
  have hO : (zf x)⁻¹ * zf y ∈ O := by
    refine hS.faithful _ (M.mul_mem (M.inv_mem hzxM) hzyM) fun s => ?_
    have hcs : ∀ m, m ∈ Z0 hS → m ∈ Ls s ∧ CentralMod (Ls s) (Ks s) m := fun m hm =>
      ⟨hS.M_le_L s (jker_le hS hm), ((mem_jker hS).1 hm).2 s trivial⟩
    have h1 := congrFun hxy s
    simp only [f] at h1
    rw [dite_eq_left_of_eq_true (eq_true (hcs _ hzx)),
      dite_eq_left_of_eq_true (eq_true (hcs _ hzy))] at h1
    have h2 := congrArg Subtype.val h1
    have h3 := (QuotientGroup.eq).1 h2
    rw [Subgroup.mem_subgroupOf] at h3
    simpa using h3
  have hCn : LCLinks.NormIn M (O ⊔ ⁅M, M⁆) :=
    LCLinks.NormIn.sup ⟨hS.O_le_M, hS.O_normal⟩ comm_normIn
  have e : x⁻¹ * y = ((zf x)⁻¹ * ((x * (zf x)⁻¹)⁻¹ * (y * (zf y)⁻¹)) * ((zf x)⁻¹)⁻¹) *
      ((zf x)⁻¹ * zf y) := by group
  rw [e]
  refine Subgroup.mul_mem _ (hCn.2 _ (M.inv_mem hzxM) _ ?_) (Subgroup.mem_sup_left hO)
  exact Subgroup.mem_sup_right (Subgroup.mul_mem _ (Subgroup.inv_mem _ hcx) hcy)

end Setting

end LCLinks

/-! ## The statements of `GroupIso.MatrixGroup.CentralProduct`, proved -/

section Links

variable {G : Type*} [Group G] {ι : Type*}

open LCLinks in
/-- **`app:matrix-links`**, perfectness modulo the central part (`app:matrix-links`). Let
`Z₀ ≤ M` consist of the elements central modulo `Ks s` in every `Ls s`. Then `M/Z₀` is a
subdirect product of the nonabelian simple groups `S_s/Z(S_s)` onto which `M` maps, hence a
direct product of full diagonals, hence perfect: every `m ∈ M` is `c·z` with `c ∈ [M, M]` and
`z ∈ Z₀`.

Proof: `LCLinks.M_le_comm_sup_Z0` (the subdirect-product structure, proved by adjoining the
simple coordinates one at a time). -/
theorem links_subdirect_perfect [Finite ι] {O M : Subgroup G} {Ls Ks : ι → Subgroup G}
    (hS : LinksSetting O M Ls Ks) :
    ∀ m ∈ M, ∃ c ∈ ⁅M, M⁆, ∀ s, CentralMod (Ls s) (Ks s) (c⁻¹ * m) := by
  have := Fintype.ofFinite ι
  intro m hm
  obtain ⟨c, hc, z, hz, rfl⟩ := (mem_sup_iff_of_normalizes (fun a ha b hb =>
    (jker_normIn hS).2 a (commutator_self_le M ha) b hb)).1 (M_le_comm_sup_Z0 hS hm)
  refine ⟨c, hc, fun s => ?_⟩
  rw [inv_mul_cancel_left]
  exact ((mem_jker hS).1 hz).2 s trivial

/-- **`app:matrix-links`**, the index of `C = O·[M, M]` in `M` (`app:matrix-links`):
`[M : C] ≤ |Z₀/O| ≤ ∏_s |Z(Ls s / Ks s)|`, since `M = [M, M]·Z₀` and `Z₀/O` embeds in the
product of the centres of the local components.

Proof: `LCLinks.index_le`. -/
theorem links_index [Finite G] [Fintype ι] {O M : Subgroup G} {Ls Ks : ι → Subgroup G}
    (hS : LinksSetting O M Ls Ks) :
    (O ⊔ ⁅M, M⁆).relIndex M ≤ ∏ s, centerCard (Ls s) (Ks s) :=
  LCLinks.index_le hS

open LCLinks in
/-- **`app:matrix-links`**, the factors (`app:matrix-links`). The quasisimple blocks on which
`M` is noncentral fall into diagonal classes `I` (equal kernels `J_s` of `M → S_s/Z(S_s)`); for
each class, `Q_I = O·[R_I, R_I]` with `R_I = ⋂_{s ∉ I} J_s` is quasisimple modulo `O`, maps onto
`S_s` for `s ∈ I` and trivially for `s ∉ I`; distinct factors commute modulo `O`; and together
with `O` they generate `C = O·[M, M]`.

Proof: the explicit construction `LCLinks.Q` (`Q_quasisimpleMod`, `Q_le_K`, `Q_sup_K`,
`Q_commute`, `sup_Q`). -/
theorem links_factors [Finite G] [Fintype ι] [DecidableEq ι] {O M : Subgroup G}
    {Ls Ks : ι → Subgroup G} (hS : LinksSetting O M Ls Ks) :
    ∃ (F : Finset (Finset ι)) (Q : Finset ι → Subgroup G),
      (∀ I ∈ F, I.Nonempty) ∧
      (∀ I ∈ F, ∀ I' ∈ F, I ≠ I' → Disjoint I I') ∧
      (∀ I ∈ F, O ≤ Q I ∧ Q I ≤ M ∧ IsQuasisimpleMod (Q I) O) ∧
      (∀ I ∈ F, ∀ s, s ∈ I ↔ ¬ Q I ≤ Ks s) ∧
      (∀ I ∈ F, ∀ s ∈ I, Q I ⊔ Ks s = Ls s) ∧
      (∀ I ∈ F, ∀ I' ∈ F, I ≠ I' → ∀ q ∈ Q I, ∀ q' ∈ Q I', q * q' * q⁻¹ * q'⁻¹ ∈ O) ∧
      O ⊔ (⨆ I ∈ F, Q I) = O ⊔ ⁅M, M⁆ := by
  classical
  let cls : ι → Finset ι := fun s => Finset.univ.filter fun j => J hS j = J hS s
  have hcls : ∀ s j, j ∈ cls s ↔ J hS j = J hS s := fun s j => by simp [cls]
  let F : Finset (Finset ι) := (Finset.univ.filter fun s => NC hS s).image cls
  have hF : ∀ I, I ∈ F ↔ ∃ s, NC hS s ∧ cls s = I := fun I => by simp [F]
  let Qf : Finset ι → Subgroup G := fun I =>
    if h : I.Nonempty then LCLinks.Q hS h.choose else ⊥
  -- every factor is the factor of any of its blocks
  have hQf : ∀ s, NC hS s → Qf (cls s) = LCLinks.Q hS s := by
    intro s hs
    have hne : (cls s).Nonempty := ⟨s, (hcls s s).2 rfl⟩
    simp only [Qf, dite_eq_left_of_eq_true (eq_true hne)]
    exact Q_congr hS ((hcls s _).1 hne.choose_spec)
  have hcls_eq : ∀ s s', cls s = cls s' ↔ J hS s = J hS s' := by
    intro s s'
    constructor
    · intro h
      have := (hcls s' s).1 (h ▸ (hcls s s).2 rfl)
      exact this
    · intro h
      ext k
      rw [hcls, hcls, h]
  refine ⟨F, Qf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro I hI
    obtain ⟨s, -, rfl⟩ := (hF I).1 hI
    exact ⟨s, (hcls s s).2 rfl⟩
  · intro I hI I' hI' hne
    obtain ⟨s, -, rfl⟩ := (hF I).1 hI
    obtain ⟨s', -, rfl⟩ := (hF I').1 hI'
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact hne ((hcls_eq s s').2 (((hcls s j).1 hj).symm.trans ((hcls s' j).1 hj')))
  · intro I hI
    obtain ⟨s, hs, rfl⟩ := (hF I).1 hI
    rw [hQf s hs]
    exact ⟨le_sup_left, Q_le_M hS s, Q_quasisimpleMod hS hs⟩
  · intro I hI j
    obtain ⟨s, hs, rfl⟩ := (hF I).1 hI
    rw [hQf s hs, hcls]
    constructor
    · intro hj hle
      have hnc : NC hS j := NC_of_J_ne hS (hj ▸ J_ne_M hS hs)
      obtain ⟨m, hm, hc⟩ := hnc
      have hL := Q_sup_K hS hs hj
      rw [sup_eq_right.2 hle] at hL
      exact hc (cen_of_mem_K hS (hL ▸ hS.M_le_L j hm))
    · intro h
      by_contra hj
      exact h (Q_le_K hS hj)
  · intro I hI j hj
    obtain ⟨s, hs, rfl⟩ := (hF I).1 hI
    rw [hQf s hs]
    exact Q_sup_K hS hs ((hcls s j).1 hj)
  · intro I hI I' hI' hne q hq q' hq'
    obtain ⟨s, hs, rfl⟩ := (hF I).1 hI
    obtain ⟨s', hs', rfl⟩ := (hF I').1 hI'
    rw [hQf s hs] at hq
    rw [hQf s' hs'] at hq'
    exact Q_commute hS (fun he => hne ((hcls_eq s s').2 he)) hq hq'
  · rw [← sup_Q hS]
    congr 1
    apply le_antisymm
    · refine iSup₂_le fun I hI => ?_
      obtain ⟨s, hs, rfl⟩ := (hF I).1 hI
      rw [hQf s hs]
      exact le_iSup₂_of_le (f := fun s (_ : NC hS s) => LCLinks.Q hS s) s hs le_rfl
    · refine iSup₂_le fun s hs => ?_
      have hI : cls s ∈ F := (hF _).2 ⟨s, hs, rfl⟩
      refine le_iSup₂_of_le (f := fun I (_ : I ∈ F) => Qf I) (cls s) hI ?_
      rw [hQf s hs]

end Links

end GroupIso.MatrixGroup
