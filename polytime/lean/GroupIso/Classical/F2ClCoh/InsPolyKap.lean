import GroupIso.Classical.F2ClCoh.InsPolyBase

/-!
# Polynomial time of the maps `κ_{i,η} ∘ f` of `tensor:insertion-support` (iii)

Certificates for `kap1`, `kap2`, `kap3` and `kapAll` (`InsAlg.lean`).

Not a numbered environment; all proved.
-/

namespace GroupIso.F2ClCoh

open Turing.MultiTapeTM ComputableInPolyTime GroupIso.FqLA GroupIso.MTC.Alg

abbrev encKap : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec ↪ List Bool :=
  encPair encField (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair encFVec encFVec))

/-- Index helpers for `kap2`, `kap3`. -/
def ixA (n₂ n₃ r : ℕ) : ℕ := r % (n₂ * n₃) % n₃ + n₃ * (r / (n₂ * n₃))
/-- Index helper. -/
def ixB (n₂ n₃ r : ℕ) : ℕ := r % (n₂ * n₃) / n₃
/-- Index helper. -/
def ixC (n₂ n₃ r : ℕ) : ℕ := r % (n₂ * n₃) / n₃ + n₂ * (r / (n₂ * n₃))
/-- Index helper. -/
def ixD (n₂ n₃ r : ℕ) : ℕ := r % (n₂ * n₃) % n₃

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem ixA_polyTime' {a b c : α → ℕ} (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => ixA (a x) (b x) (c x)) encIn encUnary := by
  unfold ixA; polytime

@[fun_prop]
theorem ixB_polyTime' {a b c : α → ℕ} (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => ixB (a x) (b x) (c x)) encIn encUnary := by
  unfold ixB; polytime

@[fun_prop]
theorem ixC_polyTime' {a b c : α → ℕ} (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => ixC (a x) (b x) (c x)) encIn encUnary := by
  unfold ixC; polytime

@[fun_prop]
theorem ixD_polyTime' {a b c : α → ℕ} (_ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) (hc : ComputableInPolyTime c encIn encUnary) :
    ComputableInPolyTime (fun x => ixD (a x) (b x) (c x)) encIn encUnary := by
  unfold ixD; polytime

end Compositional

theorem range_kap : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec =>
      List.range (z.2.1.1 * (z.2.1.2.1 * z.2.1.2.2.1))) encKap (encList encUnary) := by
  show ComputableInPolyTime _ (encPair encField (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair encFVec encFVec))) _
  polytime

theorem kap1_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec =>
      kap1 ⟨z.1.1, z.1.2⟩ z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 z.2.1.2.2.2 z.2.2.1 z.2.2.2)
    encKap encFMat := by
  show ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec =>
      (List.range (z.2.1.1 * (z.2.1.2.1 * z.2.1.2.2.1))).map fun r =>
        (List.range z.2.1.2.2.2).map fun u =>
          mulE ⟨z.1.1, z.1.2⟩ (vget z.2.2.2 (u + z.2.1.2.2.2 * (r / (z.2.1.2.1 * z.2.1.2.2.1))))
            (vget z.2.2.1 (r % (z.2.1.2.1 * z.2.1.2.2.1)))) (encPair encField (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair encFVec encFVec))) encFMat
  refine mapWithInput (f := fun (z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec) (r : ℕ) =>
        (List.range z.2.1.2.2.2).map fun u =>
          mulE ⟨z.1.1, z.1.2⟩ (vget z.2.2.2 (u + z.2.1.2.2.2 * (r / (z.2.1.2.1 * z.2.1.2.2.1))))
            (vget z.2.2.1 (r % (z.2.1.2.1 * z.2.1.2.2.1)))) range_kap ?_
  polytime

theorem kap2_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec =>
      kap2 ⟨z.1.1, z.1.2⟩ z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 z.2.1.2.2.2 z.2.2.1 z.2.2.2)
    encKap encFMat := by
  show ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec =>
      (List.range (z.2.1.1 * (z.2.1.2.1 * z.2.1.2.2.1))).map fun r =>
        (List.range z.2.1.2.2.2).map fun u =>
          mulE ⟨z.1.1, z.1.2⟩ (vget z.2.2.1 (ixA z.2.1.2.1 z.2.1.2.2.1 r))
            (vget z.2.2.2 (u + z.2.1.2.2.2 * ixB z.2.1.2.1 z.2.1.2.2.1 r))) (encPair encField (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair encFVec encFVec))) encFMat
  refine mapWithInput (f := fun (z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec) (r : ℕ) =>
        (List.range z.2.1.2.2.2).map fun u =>
          mulE ⟨z.1.1, z.1.2⟩ (vget z.2.2.1 (ixA z.2.1.2.1 z.2.1.2.2.1 r))
            (vget z.2.2.2 (u + z.2.1.2.2.2 * ixB z.2.1.2.1 z.2.1.2.2.1 r))) range_kap ?_
  polytime

theorem kap3_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec =>
      kap3 ⟨z.1.1, z.1.2⟩ z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 z.2.1.2.2.2 z.2.2.1 z.2.2.2)
    encKap encFMat := by
  show ComputableInPolyTime (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec =>
      (List.range (z.2.1.1 * (z.2.1.2.1 * z.2.1.2.2.1))).map fun r =>
        (List.range z.2.1.2.2.2).map fun u =>
          mulE ⟨z.1.1, z.1.2⟩ (vget z.2.2.1 (ixC z.2.1.2.1 z.2.1.2.2.1 r))
            (vget z.2.2.2 (u + z.2.1.2.2.2 * ixD z.2.1.2.1 z.2.1.2.2.1 r))) (encPair encField (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
    (encPair encFVec encFVec))) encFMat
  refine mapWithInput (f := fun (z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × FVec × FVec) (r : ℕ) =>
        (List.range z.2.1.2.2.2).map fun u =>
          mulE ⟨z.1.1, z.1.2⟩ (vget z.2.2.1 (ixC z.2.1.2.1 z.2.1.2.2.1 r))
            (vget z.2.2.2 (u + z.2.1.2.2.2 * ixD z.2.1.2.1 z.2.1.2.2.1 r))) range_kap ?_
  polytime

section Compositional

variable {α : Type} {encIn : α ↪ List Bool}

@[fun_prop]
theorem kap1_polyTime' {p n₁ n₂ n₃ w : α → ℕ} {poly : α → List ℕ} {η f : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (h₁ : ComputableInPolyTime n₁ encIn encUnary) (h₂ : ComputableInPolyTime n₂ encIn encUnary)
    (h₃ : ComputableInPolyTime n₃ encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary)
    (hη : ComputableInPolyTime η encIn encFVec) (hf : ComputableInPolyTime f encIn encFVec) :
    ComputableInPolyTime (fun x => kap1 ⟨p x, poly x⟩ (n₁ x) (n₂ x) (n₃ x) (w x) (η x) (f x))
      encIn encFMat :=
  kap1_polyTime.comp (g := fun x => ((p x, poly x), (n₁ x, n₂ x, n₃ x, w x), η x, f x))
    ((hp.prod hpoly).prod ((h₁.prod (h₂.prod (h₃.prod hw))).prod (hη.prod hf)))

@[fun_prop]
theorem kap2_polyTime' {p n₁ n₂ n₃ w : α → ℕ} {poly : α → List ℕ} {η f : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (h₁ : ComputableInPolyTime n₁ encIn encUnary) (h₂ : ComputableInPolyTime n₂ encIn encUnary)
    (h₃ : ComputableInPolyTime n₃ encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary)
    (hη : ComputableInPolyTime η encIn encFVec) (hf : ComputableInPolyTime f encIn encFVec) :
    ComputableInPolyTime (fun x => kap2 ⟨p x, poly x⟩ (n₁ x) (n₂ x) (n₃ x) (w x) (η x) (f x))
      encIn encFMat :=
  kap2_polyTime.comp (g := fun x => ((p x, poly x), (n₁ x, n₂ x, n₃ x, w x), η x, f x))
    ((hp.prod hpoly).prod ((h₁.prod (h₂.prod (h₃.prod hw))).prod (hη.prod hf)))

@[fun_prop]
theorem kap3_polyTime' {p n₁ n₂ n₃ w : α → ℕ} {poly : α → List ℕ} {η f : α → FVec}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hpoly : ComputableInPolyTime poly encIn (encList encUnary))
    (h₁ : ComputableInPolyTime n₁ encIn encUnary) (h₂ : ComputableInPolyTime n₂ encIn encUnary)
    (h₃ : ComputableInPolyTime n₃ encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary)
    (hη : ComputableInPolyTime η encIn encFVec) (hf : ComputableInPolyTime f encIn encFVec) :
    ComputableInPolyTime (fun x => kap3 ⟨p x, poly x⟩ (n₁ x) (n₂ x) (n₃ x) (w x) (η x) (f x))
      encIn encFMat :=
  kap3_polyTime.comp (g := fun x => ((p x, poly x), (n₁ x, n₂ x, n₃ x, w x), η x, f x))
    ((hp.prod hpoly).prod ((h₁.prod (h₂.prod (h₃.prod hw))).prod (hη.prod hf)))

end Compositional

theorem kapAll_polyTime : ComputableInPolyTime
    (fun z : (ℕ × List ℕ) × (ℕ × ℕ × ℕ × ℕ) × (List FVec × List FVec × List FVec) ×
        (List FVec × List FVec × List FVec) =>
      kapAll ⟨z.1.1, z.1.2⟩ z.2.1.1 z.2.1.2.1 z.2.1.2.2.1 z.2.1.2.2.2 z.2.2.1.1 z.2.2.1.2.1
        z.2.2.1.2.2 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
    (encPair encField (encPair (encPair encUnary (encPair encUnary (encPair encUnary encUnary)))
      (encPair (encPair (encList encFVec) (encPair (encList encFVec) (encList encFVec)))
        (encPair (encList encFVec) (encPair (encList encFVec) (encList encFVec))))))
    (encList encFMat) := by
  unfold kapAll
  polytime

end GroupIso.F2ClCoh
