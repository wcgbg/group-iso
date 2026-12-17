import GroupIso.Classical.Alg.Cogen.PowBase

/-!
# Powers of the abstract target models

Powers of the target models of Definitions `family:odd-target-models` and
`family:binary-target-models` are target models: take `s` copies of every
summand and the power of the relation subspace. Summand `j` of the power is the copy
`(finProdFinEquiv.symm j).1` of summand `(finProdFinEquiv.symm j).2` (`powFam`).

* `powFam`, `powProd`: the power structure of a product of a family, and of a pair.
* `isoAdd_oddTargetModel_pow`, `isoAdd_binaryTargetModel_pow`: an isomorphism with a target model
  gives an isomorphism of powers with a target model.
-/

namespace GroupIso.Classical.W3Cogen

open Matrix GroupIso.Classical

/-! ### Powers of products of families -/

section Fam

variable (s : ℕ) {m : ℕ} (P : Fin m → Type*) [∀ j, AddCommGroup (P j)]

/-- `(∀ x : Fin s × Fin m, P x.2) ≃ (∀ j : Fin (s m), P (copy index of j))`. -/
def famE : (∀ x : Fin s × Fin m, P x.2) ≃+ (∀ j : Fin (s * m), P (finProdFinEquiv.symm j).2) :=
  AddEquiv.mk' (Equiv.piCongrLeft' (fun x : Fin s × Fin m => P x.2) finProdFinEquiv)
    (fun _ _ => rfl)

theorem famE_apply (f : ∀ x : Fin s × Fin m, P x.2) (j : Fin (s * m)) :
    famE s P f j = f (finProdFinEquiv.symm j) := rfl

theorem famE_symm_apply (y : ∀ j : Fin (s * m), P (finProdFinEquiv.symm j).2) (j : Fin (s * m)) :
    (famE s P).symm y (finProdFinEquiv.symm j) = y j :=
  Equiv.piCongrLeft'_symm_apply_apply (fun x : Fin s × Fin m => P x.2) finProdFinEquiv y j

/-- The power of `∀ j, P j`: `s` copies of every component. -/
def powFam : PowData s (∀ j, P j) (∀ j : Fin (s * m), P (finProdFinEquiv.symm j).2) where
  get k :=
    { toFun := fun y j₁ => (famE s P).symm y (k, j₁)
      map_zero' := by funext j₁; simp
      map_add' := fun y y' => by funext j₁; simp }
  put k :=
    { toFun := fun x j => if (finProdFinEquiv.symm j).1 = k then x (finProdFinEquiv.symm j).2
        else 0
      map_zero' := by funext j; simp
      map_add' := fun x x' => by funext j; simp only [Pi.add_apply]; split_ifs <;> simp }
  get_put k l x := by
    funext j₁
    change (famE s P).symm (famE s P fun z => if z.1 = l then x z.2 else 0) (k, j₁) = _
    rw [AddEquiv.symm_apply_apply]
    split_ifs <;> rfl
  sum_put_get y := by
    set f := (famE s P).symm y
    have e : ∀ k : Fin s, (fun j : Fin (s * m) =>
        if (finProdFinEquiv.symm j).1 = k then f (k, (finProdFinEquiv.symm j).2) else 0) =
        famE s P (fun z => if z.1 = k then f (k, z.2) else 0) := fun _ => rfl
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_congr rfl fun k _ => e k, ← map_sum]
    have : (∑ k : Fin s, fun z : Fin s × Fin m => if z.1 = k then f (k, z.2) else 0) = f := by
      funext z
      simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single z.1 (fun k _ hk => ite_eq_right_iff.2 fun h => absurd h.symm hk)
        (by simp)]
      simp
    rw [this, AddEquiv.apply_symm_apply]

theorem powFam_get (k : Fin s) (y : ∀ j : Fin (s * m), P (finProdFinEquiv.symm j).2) (j₁ : Fin m) :
    (powFam s P).get k y j₁ = (famE s P).symm y (k, j₁) := rfl

theorem powFam_get_eq (y : ∀ j : Fin (s * m), P (finProdFinEquiv.symm j).2) (j : Fin (s * m)) :
    (powFam s P).get (finProdFinEquiv.symm j).1 y (finProdFinEquiv.symm j).2 = y j :=
  famE_symm_apply s P y j

/-- The power of a product of subgroups is the product of the copies. -/
theorem powFam_sub_pi (N : ∀ j, AddSubgroup (P j)) :
    (powFam s P).sub (AddSubgroup.pi Set.univ N) =
      AddSubgroup.pi Set.univ fun j => N (finProdFinEquiv.symm j).2 := by
  ext y
  simp only [PowData.mem_sub, AddSubgroup.mem_pi, Set.mem_univ, true_implies]
  constructor
  · intro h j
    rw [← powFam_get_eq s P y j]
    exact h _ _
  · intro h k j₁
    have : ∀ z : Fin s × Fin m, (famE s P).symm y z ∈ N z.2 := by
      intro z
      obtain ⟨j, rfl⟩ := finProdFinEquiv.symm.surjective z
      rw [famE_symm_apply]
      exact h j
    exact this (k, j₁)

/-- Componentwise maps commute with the projections of `powFam`. -/
theorem powFam_get_map (A : ∀ j, P j → P j) (y z : ∀ j : Fin (s * m), P (finProdFinEquiv.symm j).2)
    (hz : ∀ j, z j = A (finProdFinEquiv.symm j).2 (y j)) (k : Fin s) :
    (powFam s P).get k z = fun j₁ => A j₁ ((powFam s P).get k y j₁) := by
  funext j₁
  rw [powFam_get, powFam_get]
  have e : z = famE s P (fun w => A w.2 ((famE s P).symm y w)) := by
    funext j
    rw [hz, famE_apply, famE_symm_apply]
  rw [e, AddEquiv.symm_apply_apply]

variable {G : Type*} [Group G]

/-- A componentwise action and its copies are compatible with `powFam`. -/
theorem powFam_isRep (A : ∀ j, G → P j → P j) {ρ : Representation ℤ G (∀ j, P j)}
    {ρ' : Representation ℤ G (∀ j : Fin (s * m), P (finProdFinEquiv.symm j).2)}
    (hρ : ∀ g x j, ρ g x j = A j g (x j))
    (hρ' : ∀ g y j, ρ' g y j = A (finProdFinEquiv.symm j).2 g (y j)) :
    (powFam s P).IsRep ρ ρ' := by
  intro g k y
  rw [powFam_get_map s P (fun j => A j g) y _ (hρ' g y) k]
  funext j₁
  rw [hρ]

end Fam

/-! ### Powers of pairs -/

section Prod

variable {s : ℕ} {W₁ W₁' W₂ W₂' : Type*} [AddCommGroup W₁] [AddCommGroup W₁'] [AddCommGroup W₂]
  [AddCommGroup W₂'] (P₁ : PowData s W₁ W₁') (P₂ : PowData s W₂ W₂')

/-- The power of a pair. -/
def powProd : PowData s (W₁ × W₂) (W₁' × W₂') where
  get k := (P₁.get k).prodMap (P₂.get k)
  put k := (P₁.put k).prodMap (P₂.put k)
  get_put k l x := by
    ext <;> simp only [AddMonoidHom.coe_prodMap, Prod.map_fst, Prod.map_snd, P₁.get_put,
      P₂.get_put] <;> split_ifs <;> rfl
  sum_put_get y := by
    ext
    · simp only [Prod.fst_sum, AddMonoidHom.coe_prodMap, Prod.map_fst]
      exact P₁.sum_put_get y.1
    · simp only [Prod.snd_sum, AddMonoidHom.coe_prodMap, Prod.map_snd]
      exact P₂.sum_put_get y.2

theorem powProd_sub (N₁ : AddSubgroup W₁) (N₂ : AddSubgroup W₂) :
    (powProd P₁ P₂).sub (N₁.prod N₂) = (P₁.sub N₁).prod (P₂.sub N₂) := by
  ext y
  simp only [PowData.mem_sub, AddSubgroup.mem_prod]
  exact ⟨fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩, fun h k => ⟨h.1 k, h.2 k⟩⟩

theorem powData_sub_bot (P : PowData s W₁ W₁') : P.sub (⊥ : AddSubgroup W₁) = ⊥ := by
  refine eq_bot_iff.2 fun y hy => ?_
  rw [AddSubgroup.mem_bot]
  rw [← P.sum_put_get y]
  exact Finset.sum_eq_zero fun k _ => by
    rw [AddSubgroup.mem_bot.1 (PowData.mem_sub.1 hy k), map_zero]

end Prod

/-! ### Powers of the target models -/

section Models

variable {p t : ℕ} [Fact p.Prime] {Fs : Fin t → ClFactor p} (s : ℕ)

/-- The `s`-th power of a sum of spaces of linear maps between basic modules. -/
def homSumPow (Hs : HomSum Fs) : HomSum Fs where
  s := s * Hs.s
  L := fun j => Hs.L (finProdFinEquiv.symm j).2
  field := fun _ => Hs.field _
  fintype := fun _ => Hs.fintype _
  charP := fun _ => Hs.charP _
  a := fun j => Hs.a (finProdFinEquiv.symm j).2
  b := fun j => Hs.b (finProdFinEquiv.symm j).2
  ρX := fun j => Hs.ρX (finProdFinEquiv.symm j).2
  ρY := fun j => Hs.ρY (finProdFinEquiv.symm j).2
  basicX := fun _ => Hs.basicX _
  basicY := fun _ => Hs.basicY _

/-- The power structure of `(homSumPow s Hs).B` over `Hs.B`. -/
abbrev homSumPowData (Hs : HomSum Fs) : PowData s Hs.B (homSumPow s Hs).B :=
  powFam s fun j => Matrix (Fin (Hs.a j)) (Fin (Hs.b j)) (Hs.L j)

/-- The action of `g` on one summand `Hom(X_j, Y_j)`. -/
noncomputable def homAct (Hs : HomSum Fs) (g : ClProd Fs) (j : Fin Hs.s)
    (X : Matrix (Fin (Hs.a j)) (Fin (Hs.b j)) (Hs.L j)) :
    Matrix (Fin (Hs.a j)) (Fin (Hs.b j)) (Hs.L j) :=
  (Hs.ρY j g : Matrix (Fin (Hs.a j)) (Fin (Hs.a j)) (Hs.L j)) * X *
    ((dualHom (Hs.b j)).comp (Hs.ρX j) g : Matrix (Fin (Hs.b j)) (Fin (Hs.b j)) (Hs.L j))ᵀ

theorem homSumPow_isRep (Hs : HomSum Fs) :
    (homSumPowData s Hs).IsRep Hs.rep (homSumPow s Hs).rep :=
  powFam_isRep s _ (fun j g X => homAct Hs g j X) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- **Powers of odd-characteristic target models.** If `N/Q ≅ B/C` for a target model `B/C`, then
`N^s/Q^s ≅ B^s/C^s`, and `B^s/C^s` is a target model. -/
theorem isoAdd_oddTargetModel_pow (Mo : OddTargetModel Fs) {W W' : Type*} [AddCommGroup W]
    [AddCommGroup W'] (P : PowData s W W') {ρ : Representation ℤ (ClProd Fs) W}
    {ρ' : Representation ℤ (ClProd Fs) W'} (h : P.IsRep ρ ρ') {N Q : AddSubgroup W}
    (hi : IsoAdd ρ N Q Mo.rep ⊤ Mo.C) :
    ∃ Mo' : OddTargetModel Fs, IsoAdd ρ' (P.sub N) (P.sub Q) Mo'.rep ⊤ Mo'.C := by
  have hR := homSumPow_isRep s Mo.toHomSum
  refine ⟨{ toHomSum := homSumPow s Mo.toHomSum
            C := (homSumPowData s Mo.toHomSum).sub Mo.C
            C_le := ?_ }, ?_⟩
  · refine ((homSumPowData s Mo.toHomSum).sub_mono Mo.C_le).trans ?_
    rw [HomSum.sigma, PowData.sub_inf]
    refine inf_le_inf ?_ (PowData.sub_le_fixedSub hR)
    exact (powFam_sub_pi s _ (fun j => scalarSub (L := Mo.L j) (Mo.a j) (Mo.b j))).le
  · have := PowData.isoAdd h hR hi
    rwa [PowData.sub_top] at this

/-- The `s`-th power of a characteristic-two target model: `s` copies of every square and matrix
summand, and the power of the relations `C`. -/
def binPow (Mo : BinaryTargetModel Fs) : BinaryTargetModel Fs where
  s₁ := s * Mo.s₁
  sq := fun j => Mo.sq (finProdFinEquiv.symm j).2
  s₂ := s * Mo.s₂
  mat := fun j => Mo.mat (finProdFinEquiv.symm j).2
  C := (powProd (powFam s fun j => (Mo.sq j).Amb)
    (powFam s fun j => Matrix (Fin (Mo.mat j).a) (Fin (Mo.mat j).b) (Mo.mat j).L)).sub Mo.C

/-- The power structure of `(binPow s Mo).Amb` over `Mo.Amb`. -/
abbrev binPowData (Mo : BinaryTargetModel Fs) : PowData s Mo.Amb (binPow s Mo).Amb :=
  powProd (powFam s fun j => (Mo.sq j).Amb)
    (powFam s fun j => Matrix (Fin (Mo.mat j).a) (Fin (Mo.mat j).b) (Mo.mat j).L)

/-- The action of `g` on a square summand. -/
noncomputable def sqAct (S : SqSummand Fs) (g : ClProd Fs) (X : S.Amb) : S.Amb :=
  ((S.M g : Matrix (Fin (Fs S.i).n) (Fin (Fs S.i).n) (Fs S.i).K) * X.1 *
      (S.M g : Matrix (Fin (Fs S.i).n) (Fin (Fs S.i).n) (Fs S.i).K)ᵀ,
    (S.M g : Matrix (Fin (Fs S.i).n) (Fin (Fs S.i).n) (Fs S.i).K) * X.2 *
      (S.M g : Matrix (Fin (Fs S.i).n) (Fin (Fs S.i).n) (Fs S.i).K)ᵀ)

/-- The action of `g` on a matrix summand. -/
noncomputable def matAct (S : MatSummand Fs) (g : ClProd Fs) (X : Matrix (Fin S.a) (Fin S.b) S.L) :
    Matrix (Fin S.a) (Fin S.b) S.L :=
  ((S.ρ₁ g : GL (Fin S.a) S.L) : Matrix (Fin S.a) (Fin S.a) S.L) * X *
    ((S.ρ₂ g : GL (Fin S.b) S.L) : Matrix (Fin S.b) (Fin S.b) S.L)ᵀ

theorem binPow_isRep (Mo : BinaryTargetModel Fs) :
    (binPowData s Mo).IsRep Mo.rep (binPow s Mo).rep := by
  intro g k y
  refine Prod.ext ?_ ?_
  · exact powFam_get_map s (fun j => (Mo.sq j).Amb) (fun j X => sqAct (Mo.sq j) g X)
      y.1 _ (fun _ => rfl) k
  · exact powFam_get_map s
      (fun j => Matrix (Fin (Mo.mat j).a) (Fin (Mo.mat j).b) (Mo.mat j).L)
      (fun j X => matAct (Mo.mat j) g X) y.2 _ (fun _ => rfl) k

/-- **Powers of characteristic-two target models.** -/
theorem isoAdd_binaryTargetModel_pow (Mo : BinaryTargetModel Fs) (hV : Mo.Valid) {W W' : Type*}
    [AddCommGroup W] [AddCommGroup W'] (P : PowData s W W')
    {ρ : Representation ℤ (ClProd Fs) W} {ρ' : Representation ℤ (ClProd Fs) W'}
    (h : P.IsRep ρ ρ') {N Q : AddSubgroup W} (hi : IsoAdd ρ N Q Mo.rep Mo.num Mo.den) :
    ∃ Mo' : BinaryTargetModel Fs, Mo'.Valid ∧
      IsoAdd ρ' (P.sub N) (P.sub Q) Mo'.rep Mo'.num Mo'.den := by
  have hR := binPow_isRep s Mo
  have hnum : (binPowData s Mo).sub Mo.num = (binPow s Mo).num := by
    have := powProd_sub (powFam s fun j => (Mo.sq j).Amb)
      (powFam s fun j => Matrix (Fin (Mo.mat j).a) (Fin (Mo.mat j).b) (Mo.mat j).L)
      (AddSubgroup.pi Set.univ fun j => (Mo.sq j).num)
      (AddSubgroup.pi Set.univ fun j => (Mo.mat j).num)
    rw [powFam_sub_pi, powFam_sub_pi] at this
    exact this
  have hden : (binPowData s Mo).sub Mo.den = (binPow s Mo).den := by
    have := powProd_sub (powFam s fun j => (Mo.sq j).Amb)
      (powFam s fun j => Matrix (Fin (Mo.mat j).a) (Fin (Mo.mat j).b) (Mo.mat j).L)
      (AddSubgroup.pi Set.univ fun j => (Mo.sq j).den) ⊥
    rw [powFam_sub_pi, powData_sub_bot] at this
    rw [BinaryTargetModel.den, PowData.sub_sup]
    exact congrArg (· ⊔ _) this
  refine ⟨binPow s Mo, ?_, ?_⟩
  · change (binPowData s Mo).sub Mo.C ≤ _
    refine ((binPowData s Mo).sub_mono hV).trans ?_
    rw [PowData.sub_inf, hnum]
    exact inf_le_inf le_rfl (PowData.sub_le_fixedSub hR)
  · have := PowData.isoAdd h hR hi
    rwa [hnum, hden] at this

end Models

end GroupIso.Classical.W3Cogen
