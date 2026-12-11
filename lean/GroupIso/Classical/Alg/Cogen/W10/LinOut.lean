import GroupIso.Classical.Alg.Cogen.W10.LinDual

/-!
# The degree-one case of the characteristic-two target model: the empty answer

A helper for `W9Cogen.twoEnvCover_alg` (`family:representation-reduction`), namespace `GroupIso.W10Cogen`.

For a degree-one module the whole cogenerator is `I_lin` and `π = π_lin = 0` (`family:representation-reduction`), so the target `E₀` is the zero module: the empty answer `emptyOut` is a
characteristic-two target model in explicit coordinates (`twoTargetFacts_emptyOut`), and its
empty family of maps covers `D(A_ρ)` (`envCover_emptyOut`, from
`W10Cogen.dualA_mem_closure_of_lin`).
-/

namespace GroupIso.W10Cogen

open GroupIso.Classical GroupIso.W8Cogen GroupIso.W9Cogen Matrix

/-- Every element of a trivial additive group lies in every subgroup. -/
theorem mem_of_subsingleton {T : Type*} [AddGroup T] [Subsingleton T] (S : AddSubgroup T) (x : T) :
    x ∈ S :=
  (Subsingleton.elim x 0) ▸ S.zero_mem

/-- The empty answer: `I = E = 0`, no kernel, the empty target model. -/
def emptyOut : ReprRedOut where
  modI := ⟨0, [], [], []⟩
  modE := ⟨0, [], [], []⟩
  iota := []
  pi := []
  ker := []
  model := ⟨[], []⟩
  toModel := []

instance {R : Type*} : Subsingleton (Fin emptyOut.modI.dim → R) :=
  inferInstanceAs (Subsingleton (Fin 0 → R))

instance {R : Type*} : Subsingleton (Fin emptyOut.modE.dim → R) :=
  inferInstanceAs (Subsingleton (Fin 0 → R))

/-- The empty characteristic-two target model. -/
def emptyBTM {t p : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) : BinaryTargetModel Fs where
  s₁ := 0
  sq := fun j => j.elim0
  s₂ := 0
  mat := fun j => j.elim0
  C := ⊥

instance {t p : ℕ} [Fact p.Prime] (Fs : Fin t → ClFactor p) :
    Subsingleton (emptyBTM Fs).Amb :=
  ⟨fun _ _ => Prod.ext (funext fun j => j.elim0) (funext fun j => j.elim0)⟩

variable (I : ReprRedInst) [Fact I.p.Prime]

/-- **The empty answer is a characteristic-two target model in explicit coordinates**: the zero
module, with `H^1 = 0`, the empty `BinaryTargetModel` for every classical witness and the empty
presented model. -/
theorem twoTargetFacts_emptyOut (hp : I.p = 2) : TwoTargetFacts I emptyOut := by
  refine ⟨rfl, funext fun i => i.elim0, rfl, 1, 1, ?_⟩
  refine ⟨fun _ _ _ _ => funext fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0,
    fun _ _ _ => mem_of_subsingleton _ _, fun _ _ _ => mem_of_subsingleton _ _,
    fun _ _ _ => mem_of_subsingleton _ _, fun _ _ _ => mem_of_subsingleton _ _,
    fun _ _ => mem_of_subsingleton _ _, fun _ _ => mem_of_subsingleton _ _,
    ⟨fun _ _ => mem_of_subsingleton _ _, fun _ _ => mem_of_subsingleton _ _,
      fun _ _ _ => mem_of_subsingleton _ _⟩,
    fun _ _ _ => ⟨0, mem_of_subsingleton _ _, fun _ => mem_of_subsingleton _ _⟩, ⟨?_, ?_⟩,
    fun e he => by simp [emptyOut] at he, fun _ _ _ => ⟨fun e => e.elim0, mem_of_subsingleton _ _⟩,
    fun _ _ e => e.elim0⟩
  · intro Fs Φ _
    refine ⟨fun h => (h hp).elim, fun _ => ⟨emptyBTM Fs, bot_le, 0,
      ⟨fun _ _ => mem_of_subsingleton _ _, fun _ _ => mem_of_subsingleton _ _,
        fun _ _ _ => mem_of_subsingleton _ _⟩, fun _ _ _ => mem_of_subsingleton _ _,
      fun _ _ => ⟨0, mem_of_subsingleton _ _, mem_of_subsingleton _ _⟩⟩⟩
  · refine ⟨fun S hS => by simp [emptyOut] at hS, ?_⟩
    intro _ _
    have hs : ∀ j : Fin emptyOut.model.s, False := fun j => j.elim0
    have : Subsingleton emptyOut.model.Amb := ⟨fun x y => funext fun j => (hs j).elim⟩
    refine ⟨fun j => (hs j).elim, fun j => (hs j).elim, fun j => (hs j).elim,
      fun j => (hs j).elim, fun j => (hs j).elim, fun h => (h hp).elim,
      fun _ _ _ => mem_of_subsingleton _ _,
      ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => mem_of_subsingleton _ _,
        fun _ _ => mem_of_subsingleton _ _, fun _ _ _ => mem_of_subsingleton _ _,
        fun _ _ _ => mem_of_subsingleton _ _,
        fun _ _ => ⟨0, mem_of_subsingleton _ _, mem_of_subsingleton _ _⟩⟩,
      fun _ _ _ j => (hs j).elim⟩

/-- **The empty answer covers `D(A_ρ)` for a degree-one module** (`EnvCover` with no maps): its
common kernel is all of `D(A_ρ)`, which lies in the span of the type images
(`dualA_mem_closure_of_lin`). -/
theorem envCover_emptyOut (hZ : ∀ c ∈ I.shape, c.length ≤ 1 ∧ ∀ f ∈ c, f.idx < I.t) :
    EnvCover I emptyOut :=
  ⟨0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
    fun w _ => dualA_mem_closure_of_lin I hZ w⟩

end GroupIso.W10Cogen
