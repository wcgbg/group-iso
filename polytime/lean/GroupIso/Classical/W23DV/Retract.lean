import GroupIso.Classical.W23DV.Idem
import GroupIso.Classical.W23DV.Slice

/-!
# Moving a slot choice to three variables and to a product category (wave 23, key DV)

Proof of display (tensor:sp-functor), `tensor:sp-cubic-cohomology`, third part: for a choice `τ` of one
slot in each variable (`tensor:sp-cubic-cohomology`), the `τ`-part of a derivation on the nine-variable
category only sees the chosen slots. We move it

* to three variables (`G3 τ : (Fin 3 → 𝓔) ⥤ (Fin 3 → Fin 3 → 𝓔)`, variable `i` placed in the slot
  `(i, τ i)`, empty spaces elsewhere): `coh_proj_zero` says the `τ`-part is inner as soon as the
  restriction along `G3 τ` is inner (retract lemma);
* to a product category `𝓔 × (Fin 2 → 𝓔)` (`E σ`, the variable `σ.symm none` is the active one):
  `cob_of_restrE` (retract lemma again);

and identify the target there with the twisted tensor product `twO` in the variables
(`iso3`). Here `𝓔 = FinV K`.
-/

namespace GroupIso.W23DV

open CategoryTheory

variable {K : Type} [Field K]

section Gate

/-- The restriction of a matrix to the rows and columns satisfying a constant condition. -/
def gMat {α β : Type} (P : Prop) [Decidable P] (f : Matrix β α K) :
    Matrix {_x : β // P} {_x : α // P} K :=
  Matrix.of fun x y => f x.1 y.1

theorem gMat_one {α : Type} [DecidableEq α] (P : Prop) [Decidable P] :
    gMat P (1 : Matrix α α K) = 1 := by
  ext x y
  simp [gMat, Matrix.one_apply, Subtype.ext_iff]

theorem gMat_mul {α β γ : Type} [Fintype β] (P : Prop) [Decidable P] (g : Matrix γ β K)
    (f : Matrix β α K) : gMat P (g * f) = gMat P g * gMat P f := by
  ext x y
  simp only [gMat, Matrix.of_apply, Matrix.mul_apply]
  exact (Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => x.2)) _ _ (fun _ => rfl)).symm

end Gate

section G3

variable (τ : Fin 3 → Fin 3)

/-- Variable `i` in the slot `(i, τ i)`, empty spaces in the other slots. -/
abbrev G3 : (Fin 3 → FinV K) ⥤ (Fin 3 → Fin 3 → FinV K) where
  obj Z i s := ⟨{_x : (Z i).α // s = τ i}⟩
  map f i s := FinV.hom (gMat (s = τ i) (FinV.mat (f i)))
  map_id Z := by
    funext i s
    exact gMat_one _
  map_comp f g := by
    funext i s
    exact gMat_mul _ _ _

/-- The chosen slots. -/
abbrev P3 : (Fin 3 → Fin 3 → FinV K) ⥤ (Fin 3 → FinV K) where
  obj V i := V i (τ i)
  map f i := f i (τ i)

/-- The transport `V i s → V i (τ i)` when `s = τ i`. -/
def slotCast (V : Fin 3 → Fin 3 → FinV K) {i s : Fin 3} (h : s = τ i) (y : (V i s).α) :
    (V i (τ i)).α :=
  cast (congrArg (fun t => (V i t).α) h) y

/-- `V ⟶ G3 (P3 V)`: projection to the chosen slots. -/
def r3 (V : Fin 3 → Fin 3 → FinV K) : V ⟶ (G3 τ).obj ((P3 τ).obj V) := fun i s =>
  FinV.hom (Matrix.of fun (x : {_x : (V i (τ i)).α // s = τ i}) (y : (V i s).α) =>
    if slotCast τ V x.2 y = x.1 then (1 : K) else 0)

/-- `G3 (P3 V) ⟶ V`: inclusion of the chosen slots. -/
def q3 (V : Fin 3 → Fin 3 → FinV K) : (G3 τ).obj ((P3 τ).obj V) ⟶ V := fun i s =>
  FinV.hom (Matrix.of fun (y : (V i s).α) (x : {_x : (V i (τ i)).α // s = τ i}) =>
    if slotCast τ V x.2 y = x.1 then (1 : K) else 0)

theorem r3_apply (V : Fin 3 → Fin 3 → FinV K) (i s : Fin 3)
    (x : {_x : (V i (τ i)).α // s = τ i}) (y : (V i s).α) :
    FinV.mat (r3 τ V i s) x y = if slotCast τ V x.2 y = x.1 then 1 else 0 := rfl

theorem q3_apply (V : Fin 3 → Fin 3 → FinV K) (i s : Fin 3)
    (x : {_x : (V i (τ i)).α // s = τ i}) (y : (V i s).α) :
    FinV.mat (q3 τ V i s) y x = if slotCast τ V x.2 y = x.1 then 1 else 0 := rfl

omit [Field K] in
theorem slotCast_rfl (V : Fin 3 → Fin 3 → FinV K) (i : Fin 3) (y : (V i (τ i)).α) :
    slotCast τ V rfl y = y := rfl

theorem r3_natural (V V' : Fin 3 → Fin 3 → FinV K) (m : V ⟶ V') :
    m ≫ r3 τ V' = r3 τ V ≫ (G3 τ).map ((P3 τ).map m) := by
  funext i s
  show FinV.mat (r3 τ V' i s) * FinV.mat (m i s) =
    FinV.mat ((G3 τ).map ((P3 τ).map m) i s) * FinV.mat (r3 τ V i s)
  ext ⟨x, hx⟩ y
  subst hx
  refine (Matrix.mul_apply).trans (Eq.trans ?_ (Matrix.mul_apply).symm)
  refine (Finset.sum_eq_single x ?_ (fun h => absurd (Finset.mem_univ _) h)).trans (Eq.trans ?_
    (Finset.sum_eq_single (⟨y, rfl⟩ : {_x : (V i (τ i)).α // τ i = τ i}) ?_
      (fun h => absurd (Finset.mem_univ _) h)).symm)
  · intro b _ hb
    simp only [r3_apply, slotCast_rfl, hb, ite_false, zero_mul]
  · simp only [r3_apply, slotCast_rfl, ite_true, one_mul, mul_one]
    rfl
  · rintro ⟨b, hb⟩ _ h
    have : y ≠ b := fun e => h (Subtype.ext e.symm)
    simp only [r3_apply, slotCast_rfl, this, ite_false, mul_zero]

theorem q3_natural (V V' : Fin 3 → Fin 3 → FinV K) (m : V ⟶ V') :
    (G3 τ).map ((P3 τ).map m) ≫ q3 τ V' = q3 τ V ≫ m := by
  funext i s
  show FinV.mat (q3 τ V' i s) * FinV.mat ((G3 τ).map ((P3 τ).map m) i s) =
    FinV.mat (m i s) * FinV.mat (q3 τ V i s)
  ext y ⟨x, hx⟩
  subst hx
  refine (Matrix.mul_apply).trans (Eq.trans ?_ (Matrix.mul_apply).symm)
  refine (Finset.sum_eq_single (⟨y, rfl⟩ : {_x : (V' i (τ i)).α // τ i = τ i}) ?_
    (fun h => absurd (Finset.mem_univ _) h)).trans (Eq.trans ?_ (Finset.sum_eq_single x ?_
      (fun h => absurd (Finset.mem_univ _) h)).symm)
  · rintro ⟨b, hb⟩ _ h
    have : y ≠ b := fun e => h (Subtype.ext e.symm)
    simp only [q3_apply, slotCast_rfl, this, ite_false, zero_mul]
  · simp only [q3_apply, slotCast_rfl, ite_true, one_mul, mul_one]
    rfl
  · intro b _ hb
    simp only [q3_apply, slotCast_rfl, hb, ite_false, mul_zero]

theorem r3_q3 (V : Fin 3 → Fin 3 → FinV K) : r3 τ V ≫ q3 τ V = (scE (projW τ)).e V := by
  funext i s
  show FinV.mat (q3 τ V i s) * FinV.mat (r3 τ V i s) = _
  ext y y'
  refine (Matrix.mul_apply).trans ?_
  by_cases h : s = τ i
  · subst h
    refine (Finset.sum_eq_single (⟨y, rfl⟩ : {_x : (V i (τ i)).α // τ i = τ i}) ?_
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · rintro ⟨b, hb⟩ _ hne
      have : y ≠ b := fun e => hne (Subtype.ext e.symm)
      simp only [q3_apply, slotCast_rfl, this, ite_false, zero_mul]
    · simp only [q3_apply, r3_apply, slotCast_rfl, ite_true, one_mul]
      simp [scE, projW, FinV.hom, Matrix.one_apply, eq_comm]
  · have : IsEmpty ((G3 τ).obj ((P3 τ).obj V) i s).α := ⟨fun x => h x.2⟩
    refine (Finset.sum_of_isEmpty _).trans ?_
    simp [scE, projW, FinV.hom, h]

theorem scE_G3 (Z : Fin 3 → FinV K) : (scE (projW τ)).e ((G3 τ).obj Z) = 𝟙 _ := by
  funext i s
  refine FinV.hom_ext fun x y => ?_
  simp only [scE, projW, FinV.mat, FinV.hom, x.2, ite_true, one_smul]
  rfl

theorem scE_projW_idem (V : Fin 3 → Fin 3 → FinV K) :
    (scE (projW τ)).e V ≫ (scE (projW τ)).e V = (scE (K := K) (projW τ)).e V := by
  funext i s
  refine FinV.hom_ext fun x y => ?_
  rw [pi2_comp_apply, FinV.comp_apply]
  simp only [scE, projW, FinV.mat, FinV.hom]
  split_ifs <;> simp [Matrix.one_apply]

variable [CharP K 2] (tw : Fin 3 → ℕ)

/-- **The `τ`-part is inner if its restriction to the chosen slots is** (`tensor:sp-cubic-cohomology`). -/
theorem coh_proj_zero {c : Cochain (X9 K) (Y9 (K := K) tw)} (hc : c ∈ Der (X9 K) (Y9 tw))
    (hG : restr (G3 τ) (X9 K) (Y9 tw) c ∈
      LinearMap.range (cob ((X9 K).comp (G3 τ)) ((Y9 (K := K) tw).comp (G3 τ)))) :
    Coh (X9 K) (Y9 tw) (push (X9 K) ((Y9 tw).endo (scE (projW τ))) c) 0 := by
  set cτ := push (X9 K) ((Y9 tw).endo (scE (projW τ))) c
  set c' := pull ((X9 K).endo (scE (projW τ))) (Y9 tw) cτ
  have hcτ : cτ ∈ Der (X9 K) (Y9 tw) := push_der _ hc
  have hc' : c' ∈ Der (X9 K) (Y9 tw) := pull_der _ hcτ
  refine (coh_inv tw τ hc).trans (coh_zero_iff.2 ?_)
  refine cob_of_retract (G3 τ) (P3 τ) (r3 τ) (q3 τ) (r3_natural τ) (q3_natural τ) hc'
    (fun V V' m x => ?_) ?_
  · rw [r3_q3]
    show cτ V V' m ((X9 K).map ((scE (projW τ)).e V) ((X9 K).map ((scE (projW τ)).e V) x)) =
      cτ V V' m ((X9 K).map ((scE (projW τ)).e V) x)
    rw [← KFun.map_comp_apply, scE_projW_idem]
  · have e : restr (G3 τ) (X9 K) (Y9 tw) c' = restr (G3 τ) (X9 K) (Y9 tw) c := by
      funext d d' f
      refine LinearMap.ext fun x => ?_
      show (Y9 tw).map ((scE (projW τ)).e ((G3 τ).obj d'))
        (c _ _ _ ((X9 K).map ((scE (projW τ)).e ((G3 τ).obj d)) x)) = c _ _ _ x
      rw [scE_G3, scE_G3, KFun.map_id_apply, KFun.map_id_apply]
    rw [e]
    exact hG

end G3

section E

/-- The variables of the product category `𝓔 × (Fin 2 → 𝓔)` as a family over `Option (Fin 2)`. -/
abbrev Zof (U : FinV K) (W : Fin 2 → FinV K) (o : Option (Fin 2)) : FinV K :=
  Option.rec (motive := fun _ => FinV K) U W o

/-- The components of a morphism of `𝓔 × (Fin 2 → 𝓔)`. -/
abbrev Zmap {d d' : FinV K × (Fin 2 → FinV K)} (m : d ⟶ d') (o : Option (Fin 2)) :
    Zof d.1 d.2 o ⟶ Zof d'.1 d'.2 o :=
  Option.rec (motive := fun o => Zof d.1 d.2 o ⟶ Zof d'.1 d'.2 o) m.1 m.2 o

theorem Zmap_id (d : FinV K × (Fin 2 → FinV K)) (o : Option (Fin 2)) :
    Zmap (𝟙 d) o = 𝟙 _ := by
  cases o <;> rfl

theorem Zmap_comp {d d' d'' : FinV K × (Fin 2 → FinV K)} (m : d ⟶ d') (m' : d' ⟶ d'')
    (o : Option (Fin 2)) : Zmap (m ≫ m') o = Zmap m o ≫ Zmap m' o := by
  cases o <;> rfl

/-- `(U, W) ↦ Zof U W`. -/
abbrev E' : FinV K × (Fin 2 → FinV K) ⥤ (Option (Fin 2) → FinV K) where
  obj d := Zof d.1 d.2
  map m := Zmap m
  map_id d := funext (Zmap_id d)
  map_comp m m' := funext (Zmap_comp m m')

/-- Pulling a family back along `σ`. -/
abbrev pullF (σ : Fin 3 → Option (Fin 2)) : (Option (Fin 2) → FinV K) ⥤ (Fin 3 → FinV K) where
  obj Z i := Z (σ i)
  map f i := f (σ i)

variable (σ : Fin 3 ≃ Option (Fin 2))

/-- The product category inside the three-variable category: variable `i` is `Zof U W (σ i)`. -/
abbrev Ecp : FinV K × (Fin 2 → FinV K) ⥤ (Fin 3 → FinV K) where
  obj d i := Zof d.1 d.2 (σ i)
  map m i := Zmap m (σ i)
  map_id d := funext fun i => Zmap_id d (σ i)
  map_comp m m' := funext fun i => Zmap_comp m m' (σ i)

/-- The variables of a three-variable object, as an object of the product category. -/
abbrev Pcp : (Fin 3 → FinV K) ⥤ FinV K × (Fin 2 → FinV K) where
  obj Z := (Z (σ.symm none), fun k => Z (σ.symm (some k)))
  map f := (f (σ.symm none), fun k => f (σ.symm (some k)))

omit [Field K] in
theorem Ecp_Pcp_obj (Z : Fin 3 → FinV K) (i : Fin 3) :
    ∀ o, σ i = o → Z i = Zof (Z (σ.symm none)) (fun k => Z (σ.symm (some k))) o := by
  rintro (_ | k) h
  · rw [← Equiv.eq_symm_apply] at h
    rw [h]
  · rw [← Equiv.eq_symm_apply] at h
    rw [h]

theorem Ecp_Pcp_eq (Z : Fin 3 → FinV K) (i : Fin 3) :
    Z i = (Ecp σ).obj ((Pcp σ).obj Z) i :=
  Ecp_Pcp_obj σ Z i _ rfl

/-- `Z ⟶ E (P Z)`. -/
def rE (Z : Fin 3 → FinV K) : Z ⟶ (Ecp σ).obj ((Pcp σ).obj Z) := fun i =>
  eqToHom (Ecp_Pcp_eq σ Z i)

/-- `E (P Z) ⟶ Z`. -/
def qE (Z : Fin 3 → FinV K) : (Ecp σ).obj ((Pcp σ).obj Z) ⟶ Z := fun i =>
  eqToHom (Ecp_Pcp_eq σ Z i).symm

theorem rE_natural_aux {Z Z' : Fin 3 → FinV K} (m : Z ⟶ Z') (i : Fin 3) :
    ∀ (o : Option (Fin 2)) (_ : σ i = o)
      (H1 : Z i = Zof (Z (σ.symm none)) (fun k => Z (σ.symm (some k))) o)
      (H2 : Z' i = Zof (Z' (σ.symm none)) (fun k => Z' (σ.symm (some k))) o),
      m i ≫ eqToHom H2 = eqToHom H1 ≫ Zmap ((Pcp σ).map m) o := by
  rintro (_ | k) h H1 H2
  · rw [← Equiv.eq_symm_apply] at h
    subst h
    have e1 : eqToHom H1 = 𝟙 _ := eqToHom_refl _ _
    have e2 : eqToHom H2 = 𝟙 _ := eqToHom_refl _ _
    rw [e1, e2]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · rw [← Equiv.eq_symm_apply] at h
    subst h
    have e1 : eqToHom H1 = 𝟙 _ := eqToHom_refl _ _
    have e2 : eqToHom H2 = 𝟙 _ := eqToHom_refl _ _
    rw [e1, e2]
    exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem rE_natural (Z Z' : Fin 3 → FinV K) (m : Z ⟶ Z') :
    m ≫ rE σ Z' = rE σ Z ≫ (Ecp σ).map ((Pcp σ).map m) := by
  funext i
  exact rE_natural_aux σ m i _ rfl _ _

theorem rE_qE (Z : Fin 3 → FinV K) : rE σ Z ≫ qE σ Z = 𝟙 Z := by
  funext i
  show eqToHom _ ≫ eqToHom _ = 𝟙 (Z i)
  simp

theorem qE_rE (Z : Fin 3 → FinV K) : qE σ Z ≫ rE σ Z = 𝟙 ((Ecp σ).obj ((Pcp σ).obj Z)) := by
  funext i
  show eqToHom _ ≫ eqToHom _ = 𝟙 ((Ecp σ).obj ((Pcp σ).obj Z) i)
  simp

theorem qE_natural (Z Z' : Fin 3 → FinV K) (m : Z ⟶ Z') :
    (Ecp σ).map ((Pcp σ).map m) ≫ qE σ Z' = qE σ Z ≫ m := by
  calc (Ecp σ).map ((Pcp σ).map m) ≫ qE σ Z'
      = (qE σ Z ≫ rE σ Z) ≫ (Ecp σ).map ((Pcp σ).map m) ≫ qE σ Z' := by
        rw [qE_rE, Category.id_comp]
    _ = qE σ Z ≫ (m ≫ rE σ Z') ≫ qE σ Z' := by
        rw [rE_natural σ Z Z' m]; simp only [Category.assoc]
    _ = qE σ Z ≫ m := by rw [Category.assoc, rE_qE, Category.comp_id]

/-- **Restriction to the product category** detects inner derivations. -/
theorem cob_of_restrE {X Y : KFun K (Fin 3 → FinV K)} {c : Cochain X Y} (hc : c ∈ Der X Y)
    (hE : restr (Ecp σ) X Y c ∈ LinearMap.range (cob (X.comp (Ecp σ)) (Y.comp (Ecp σ)))) :
    c ∈ LinearMap.range (cob X Y) :=
  cob_of_retract (Ecp σ) (Pcp σ) (rE σ) (qE σ) (rE_natural σ) (qE_natural σ) hc
    (fun V V' m x => by rw [rE_qE, KFun.map_id_apply]) hE

end E

section Iso

variable [CharP K 2]

/-- The twisted tensor product `⊗_o I_{tw o}` in variables indexed by `ι`. -/
noncomputable def twO {ι : Type} [Fintype ι] [DecidableEq ι] (tw : ι → ℕ) :
    KFun K (ι → FinV K) where
  obj Z := (∀ o, (Z o).α) → K
  map f := Matrix.mulVecLin (twEntM tw fun o => FinV.mat (f o))
  map_id Z := by
    show Matrix.mulVecLin (twEntM tw fun o => (1 : Matrix (Z o).α (Z o).α K)) = _
    rw [twEntM_one]
    exact Matrix.mulVecLin_one
  map_comp f g := by
    show Matrix.mulVecLin (twEntM tw fun o => FinV.mat (g o) * FinV.mat (f o)) = _
    rw [twEntM_mul, Matrix.mulVecLin_mul]

theorem twO_map_apply {ι : Type} [Fintype ι] [DecidableEq ι] (tw : ι → ℕ) {Z Z' : ι → FinV K}
    (f : Z ⟶ Z') (v : (twO (K := K) tw).obj Z) (y : ∀ o, (Z' o).α) :
    (twO tw).map f v y = ∑ x, (∏ o, FinV.mat (f o) (y o) (x o) ^ 2 ^ tw o) * v x := rfl

/-- Restriction of a natural isomorphism along a functor. -/
def NatIso.comp {D : Type*} [Category D] {D' : Type*} [Category D'] {X X' : KFun K D}
    (e : NatIso X X') (F : D' ⥤ D) : NatIso (X.comp F) (X'.comp F) where
  hom := ⟨fun d => e.hom.app (F.obj d), fun f => e.hom.nat (F.map f)⟩
  inv := ⟨fun d => e.inv.app (F.obj d), fun f => e.inv.nat (F.map f)⟩
  hom_inv _ x := e.hom_inv _ x
  inv_hom _ x := e.inv_hom _ x

variable (τ : Fin 3 → Fin 3) (σ : Fin 3 ≃ Option (Fin 2)) (tw : Fin 3 → ℕ)

omit [Field K] [CharP K 2] in
theorem sigma_gate_eta {T : Type} {t : Fin 3} (w : Σ s : Fin 3, {_x : T // s = t}) :
    (⟨t, ⟨w.2.1, rfl⟩⟩ : Σ s : Fin 3, {_x : T // s = t}) = w := by
  obtain ⟨s, v, hv⟩ := w
  subst hv
  rfl

/-- Coordinates of `(Y9 ∘ G3 ∘ pullF σ)(Z)`: one chosen coordinate per position. -/
def eIdx (Z : Option (Fin 2) → FinV K) :
    (∀ o, (Z o).α) ≃ (∀ p : Fin 3, Σ s : Fin 3, {_x : (Z (σ p)).α // s = τ p}) where
  toFun y p := ⟨τ p, ⟨y (σ p), rfl⟩⟩
  invFun x := Equiv.piCongrLeft (fun o => (Z o).α) σ (fun p => (x p).2.1)
  left_inv y := by
    funext o
    obtain ⟨p, rfl⟩ := σ.surjective o
    exact Equiv.piCongrLeft_apply_apply (fun o => (Z o).α) σ _ p
  right_inv x := by
    funext p
    simp only [Equiv.piCongrLeft_apply_apply]
    exact sigma_gate_eta (x p)

omit [CharP K 2] in
theorem bd_gMat_apply {Z : Fin 3 → FinV K} {Z' : Fin 3 → FinV K} (f : Z ⟶ Z') (p : Fin 3)
    (a : (Z' p).α) (b : (Z p).α) :
    Matrix.blockDiagonal' (fun s => FinV.mat (((G3 τ).map f) p s)) ⟨τ p, ⟨a, rfl⟩⟩
      ⟨τ p, ⟨b, rfl⟩⟩ = FinV.mat (f p) a b := by
  rw [Matrix.blockDiagonal'_apply_eq]
  rfl

/-- A natural isomorphism from a natural transformation with pointwise inverses. -/
def NatIso.ofHom {D : Type*} [Category D] {X X' : KFun K D} (hom : NatT X X')
    (inv : ∀ d, X'.obj d →ₗ[K] X.obj d) (h1 : ∀ d x, inv d (hom.app d x) = x)
    (h2 : ∀ d x, hom.app d (inv d x) = x) : NatIso X X' where
  hom := hom
  inv := ⟨inv, fun {d d'} f => by
    refine LinearMap.ext fun x => ?_
    show X.map f (inv d x) = inv d' (X'.map f x)
    conv_rhs => rw [← h2 d x, hom.nat_apply]
    rw [h1]⟩
  hom_inv := h1
  inv_hom := h2

/-- **The target on the chosen slots** is the twisted tensor product in the variables. -/
noncomputable def iso3 :
    NatIso (((Y9 (K := K) tw).comp (G3 τ)).comp (pullF σ)) (twO (tw ∘ σ.symm)) :=
  NatIso.ofHom ⟨fun Z => (LinearEquiv.funCongrLeft K K (eIdx τ σ Z)).toLinearMap,
    fun {Z Z'} f => by
    refine LinearMap.ext fun v => funext fun y => ?_
    change (twO (tw ∘ σ.symm)).map f (fun x => v (eIdx τ σ Z x)) y =
      (((Y9 (K := K) tw).comp (G3 τ)).comp (pullF σ)).map f v (eIdx τ σ Z' y)
    refine (twO_map_apply _ _ _ _).trans ?_
    show _ = ∑ x, twEntM tw (fun p => Matrix.blockDiagonal' fun s =>
      FinV.mat (((G3 τ).map ((pullF σ).map f)) p s)) (eIdx τ σ Z' y) x * v x
    refine Eq.trans ?_ ((eIdx τ σ Z).sum_comp _)
    refine Finset.sum_congr rfl fun x _ => ?_
    congr 1
    show (∏ o, FinV.mat (f o) (y o) (x o) ^ 2 ^ tw (σ.symm o)) =
      ∏ p, (Matrix.blockDiagonal' fun s => FinV.mat (((G3 τ).map ((pullF σ).map f)) p s))
        ⟨τ p, ⟨y (σ p), rfl⟩⟩ ⟨τ p, ⟨x (σ p), rfl⟩⟩ ^ 2 ^ tw p
    refine (Fintype.prod_equiv σ _ _ (fun p => ?_)).symm
    exact (congrArg (· ^ 2 ^ tw p) (bd_gMat_apply τ ((pullF σ).map f) p (y (σ p)) (x (σ p)))).trans
      (congrArg (fun n => FinV.mat (f (σ p)) (y (σ p)) (x (σ p)) ^ 2 ^ tw n)
        (σ.symm_apply_apply p).symm)⟩
    (fun Z => (LinearEquiv.funCongrLeft K K (eIdx τ σ Z).symm).toLinearMap)
    (fun Z v => by
      funext x
      exact congrArg v ((eIdx τ σ Z).apply_symm_apply x))
    (fun Z v => by
      funext x
      exact congrArg v ((eIdx τ σ Z).symm_apply_apply x))

end Iso

end GroupIso.W23DV
