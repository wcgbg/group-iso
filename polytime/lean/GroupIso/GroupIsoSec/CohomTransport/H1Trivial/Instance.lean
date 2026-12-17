import GroupIso.GroupIsoSec.CohomTransport.H1Trivial.Cochains

/-!
# Degree one with trivial coefficients: the degree-3 instance

`group:h1-transport`. The fields of `H1Triv.inst`, its dimensions, its representations, and the
semantic form `lamS` of the map `f ↦ (f(s_1), …, f(s_r))` into `Z_B ⊗ V_Q^*`.

* `rep'`: the representations of the degree-3 instance, built from those of the input (`α`)
  and from the action of `Γ` on `V_Q` (`repVHom`); `rep'_repOK`: they take the listed values.
* `lamS`: the map into `Z_B ⊗ V_Q^*`, whose slice `l` is `f(s_l)` (`slice_lamS`);
  `decVec_lamQ`: the algorithm computes it.
* `pbT`: the subspace `P_B ⊗ V_Q^*`, spanned by `pbTensor` (`spanVecs_pbTensor`).
-/

namespace GroupIso.GroupIsoSec.CohomAlg

open GroupIso.CayleyTable Matrix

namespace H1Triv

variable (I : CohomTransInst)

/-! ### Fields of the instance -/

theorem inst_gens : (inst I).gens = I.base.Γgens := rfl
theorem inst_dims : (inst I).dims = I.dims ++ [rk I.base.p I.base.Q] := rfl
theorem inst_reps : (inst I).reps = (List.range I.base.Γgens.length).map
    (repsAt I.base.p I.base.Q I.dims I.alphaΓ I.base.βgens) := rfl
theorem inst_P : (inst I).P = I.P.map (lamQ I.base.p I.base.Q (dimZ I.x)) ++
    pbTensor I.base.p (dimZ I.x) (rk I.base.p I.base.Q) I.PB := rfl
theorem inst_N : (inst I).N = I.N.map (lamQ I.base.p I.base.Q (dimZ I.x)) ++
    pbTensor I.base.p (dimZ I.x) (rk I.base.p I.base.Q) I.PB := rfl
theorem inst_c : (inst I).c = (List.range I.base.Γgens.length).map
    (fun g => lamQ I.base.p I.base.Q (dimZ I.x) (I.c.getD g [])) := rfl
theorem inst_x : (inst I).x = lamQ I.base.p I.base.Q (dimZ I.x) I.x := rfl
theorem inst_y : (inst I).y = lamQ I.base.p I.base.Q (dimZ I.x) I.y := rfl
theorem inst_budget : (inst I).budget = I.budget * I.base.Q.length := rfl

/-- The appended factor `V_Q^*`. -/
def f0 : Factor := ⟨I.dims.length, true, 0⟩

theorem inst_shape : (inst I).shape = I.shape.map (· ++ [f0 I]) := by
  simp only [inst, instT, appendShapeT, QTMTInst.equivTuple, CohomTransInst.equivTuple,
    Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, List.map_map, f0]
  refine List.map_congr_left fun c _ => ?_
  simp [Function.comp_def]

theorem inst_d_lt {k : ℕ} (hk : k < I.dims.length) : (inst I).d k = I.d k := by
  simp only [QTMTInst.d, inst_dims, CohomTransInst.d, List.getD_append _ _ _ _ hk]

theorem inst_d_s : (inst I).d I.dims.length = rk I.base.p I.base.Q := by
  simp [QTMTInst.d, inst_dims]

theorem inst_d_f0 : (inst I).d (f0 I).idx = rk I.base.p I.base.Q := inst_d_s I

/-! ### The representations -/

/-- A matrix representation reindexed along an equality of sizes. -/
def reindexHom {H K : Type*} [Group H] [CommRing K] {a b : ℕ} (h : a = b)
    (φ : H →* Matrix (Fin a) (Fin a) K) : H →* Matrix (Fin b) (Fin b) K where
  toFun g := reindex (finCongr h) (finCongr h) (φ g)
  map_one' := by subst h; simp
  map_mul' g g' := by subst h; simp

theorem reindexHom_apply {H K : Type*} [Group H] [CommRing K] {a b : ℕ} (h : a = b)
    (φ : H →* Matrix (Fin a) (Fin a) K) (g : H) :
    reindexHom h φ g = reindex (finCongr h) (finCongr h) (φ g) := rfl

theorem decMat_reindex {K : Type*} [Zero K] (dec : FElt → K) {a b : ℕ} (h : a = b) (A : FMat) :
    reindex (finCongr h) (finCongr h) (decMat dec a a A) = decMat dec b b A := by
  subst h; rfl

variable {I} (hQ : IsGroupTable I.base.Q) [Fact I.base.p.Prime]
  (α : (k : ℕ) → I.base.Γ →* Matrix (Fin (I.d k)) (Fin (I.d k)) (ZMod I.base.p))
  (β : I.base.Γ →* TableAut hQ)

/-- The representations of the degree-3 instance: `α_k` on the arguments of `Z_B`, and the
action of `Γ` on `V_Q` through `β`. -/
noncomputable def rep' (i : ℕ) :
    (inst I).H →* Matrix (Fin ((inst I).d i)) (Fin ((inst I).d i)) (ZMod I.base.p) :=
  if h : i < I.dims.length then reindexHom (inst_d_lt I h).symm (α i)
  else if h' : i = I.dims.length then
    reindexHom (by rw [h']; exact (inst_d_s I).symm) (repVHom (p := I.base.p) hQ β)
  else 1

theorem rep'_lt {i : ℕ} (h : i < I.dims.length) :
    rep' hQ α β i = reindexHom (inst_d_lt I h).symm (α i) := by
  simp only [rep', dite_eq_left h]
  rfl

theorem rep'_s : rep' hQ α β I.dims.length =
    reindexHom (inst_d_s I).symm (repVHom (p := I.base.p) hQ β) := by
  simp only [rep', lt_irrefl, dite_false]
  rfl

omit [Fact I.base.p.Prime] in
theorem getD_reps {j : ℕ} (hj : j < I.base.Γgens.length) {M : Type*} [One M] (F : List FMat → M) :
    ((inst I).reps.map F).getD j 1 =
      F (repsAt I.base.p I.base.Q I.dims I.alphaΓ I.base.βgens j) := by
  rw [inst_reps, List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

theorem decMat_normMat (p d : ℕ) [Fact p.Prime] (A : FMat) :
    decMat (decFp p) d d (normMat p d A) = decMat (decFp p) d d A := by
  ext x y
  simp only [decMat, normMat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range x.2, List.getElem?_range y.2, Option.map_some, Option.getD_some, decFp,
    List.headD_cons]
  rw [cast_entry, decFp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]

theorem decMat_idMat (p d : ℕ) : decMat (decFp p) d d (idMat d) = 1 := by
  ext x y
  simp only [decMat, idMat, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range x.2, List.getElem?_range y.2, Option.map_some, Option.getD_some, decFp,
    List.headD_cons, Matrix.one_apply, Fin.ext_iff]
  split_ifs <;> simp

/-- The representations take the listed values on the generators. -/
theorem rep'_repOK {ρ} (hA : I.ActionsOK hQ ρ α β) :
    (inst I).RepOK (decFp I.base.p) (rep' hQ α β) := by
  intro i hi j hj σ hσ
  rw [inst_gens] at hj
  rw [getD_reps hj]
  rw [inst_dims, List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_ge i I.dims.length with hlt | hge
  · rw [rep'_lt hQ α β hlt]
    erw [reindexHom_apply]
    have hα := hA.2.1 i hlt j hj σ hσ
    have e : (repsAt I.base.p I.base.Q I.dims I.alphaΓ I.base.βgens j).getD i [] =
        if j < I.alphaΓ.length then normMat I.base.p (I.dims.getD i 0) (matAt I.alphaΓ j i)
        else idMat (I.dims.getD i 0) := by
      rw [repsAt, List.getD_append _ _ _ _ (by simpa using hlt),
        List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_range]
    rw [e]
    have hd : I.dims.getD i 0 = I.d i := rfl
    rw [hd]
    split_ifs with hjα
    · erw [hα]
      rw [List.getD_eq_getElem _ _ (by simpa using hjα),
        List.getElem_map, ← decMat_reindex _ (inst_d_lt I hlt).symm, decMat_normMat, matAt,
        List.getD_eq_getElem _ _ hjα]
    · erw [hα]
      rw [List.getD_eq_default _ _ (by simpa using hjα),
        ← decMat_reindex _ (inst_d_lt I hlt).symm, decMat_idMat]
  · have his : i = I.dims.length := by omega
    subst his
    rw [rep'_s]
    erw [reindexHom_apply]
    have e : (repsAt I.base.p I.base.Q I.dims I.alphaΓ I.base.βgens j).getD I.dims.length [] =
        repV I.base.p (homBasis I.base.p I.base.Q)
          (dualElts I.base.p I.base.Q.length (homBasis I.base.p I.base.Q)) (I.base.βgens.getD j []) := by
      simp [repsAt]
    rw [e, ← decMat_reindex _ (inst_d_s I).symm, decMat_repV hQ (hA.2.2.1 j hj σ hσ)]
    rfl

end H1Triv

end GroupIso.GroupIsoSec.CohomAlg
