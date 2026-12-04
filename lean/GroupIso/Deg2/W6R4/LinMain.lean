import GroupIso.Deg2.W6R4.GensBD

/-!
# Step L2: the linear part of the specification, assembled

`transport:quadratic-terminal` (proof of `transport:quadratic-terminal`), `sec:deg2-classical`
(`def:explicit-classical-central-product`, `prop:deg2-classical`). In the setting of
`Deg2/W6R4/Setup.lean`, `lin_main` is the field `lin` of `W5R4.RecSpec` for the output of the
recognition algorithm and the representation `ρ` of the setting. Not a numbered environment; all
proved.
-/

namespace GroupIso.W6R4

open GroupIso.Deg2 GroupIso.Deg2.Alg GroupIso.Deg2.Alg2 GroupIso.Deg2.R4 GroupIso.Deg2.R4b
  GroupIso.Deg2.W3R4 GroupIso.Deg2.R2bIndex GroupIso.GroupIsoSec.ModAlg GroupIso.GroupIsoSec.CohomAlg
  GroupIso.MatrixGroup GroupIso.MatrixGroup.Alg GroupIso.W4Bridge GroupIso.W5R4 Matrix

namespace Setup

variable {memb : PermGrp × List ℕ → Option SLP} {R : RootPar} {φ : CallSt} {ordA : PermGrp → ℕ}
  (s : Setup memb ordA R φ)
include s

set_option maxHeartbeats 6000000 in
/-- **The field `lin` of `W5R4.RecSpec`** for the output of the recognition algorithm. -/
theorem lin_main : ∃ (π : (rcg ordA memb φ).cp.Cover →* ActTgt R φ)
      (lam : (a : ℕ) → (rcg ordA memb φ).cp.Cover →* Matrix (Fin (ldimOf (rcg ordA memb φ) a)) (Fin (ldimOf (rcg ordA memb φ) a)) (ZMod R.p)),
    Function.Injective π ∧ π.range = (actImage φ R s.ρ).range ∧
    (∀ (j : (rcg ordA memb φ).cp.ι) (k : ℕ) (hk : k < ((rcg ordA memb φ).cp.factors[j]).gens.length)
        (g : ↥((rcg ordA memb φ).cp.factors[j]).group),
      decMat ((rcg ordA memb φ).cp.factors[j]).field.dec ((rcg ordA memb φ).cp.factors[j]).n ((rcg ordA memb φ).cp.factors[j]).n
          (((rcg ordA memb φ).cp.factors[j]).gens[k]) = g.1.1 →
        decMat (decFp R.p) (dimSum φ.1.dims) (dimSum φ.1.dims)
            ((rcg ordA memb φ).Xs.getD ((rcg ordA memb φ).cp.genOffset j + k) []) =
          bdMat R.p φ.1 (actFam R φ (π (Pi.mulSingle j g))) ∧
        ∀ a < (rcg ordA memb φ).labs.length, decMat (decFp R.p) (ldimOf (rcg ordA memb φ) a) (ldimOf (rcg ordA memb φ) a)
            (((rcg ordA memb φ).Rg.getD ((rcg ordA memb φ).cp.genOffset j + k) []).getD a []) = lam a (Pi.mulSingle j g)) ∧
    (∀ a < (rcg ordA memb φ).labs.length, ∃ j : (rcg ordA memb φ).cp.ι, (labOf (rcg ordA memb φ) a).1 = j ∧
      Function.Bijective (((rcg ordA memb φ).cp.factors[j]).coordMap ((rcg ordA memb φ).lcoords.getD a []) :
        (Fin (ldimOf (rcg ordA memb φ) a) → ZMod R.p) → Fin ((rcg ordA memb φ).cp.factors[j]).n → ((rcg ordA memb φ).cp.factors[j]).K) ∧
      ∀ (x : (rcg ordA memb φ).cp.Cover) (v : Fin (ldimOf (rcg ordA memb φ) a) → ZMod R.p),
        ((rcg ordA memb φ).cp.factors[j]).coordMap ((rcg ordA memb φ).lcoords.getD a []) ((lam a x).mulVec v) =
          (natActD (rcg ordA memb φ).cp j (labOf (rcg ordA memb φ) a).2 x).mulVec
            (((rcg ordA memb φ).cp.factors[j]).coordMap ((rcg ordA memb φ).lcoords.getD a []) v)) ∧
    ∀ i < nmod φ, kindOf φ i = 0 → ∀ x : (rcg ordA memb φ).cp.Cover,
      BlockDiagMV (pieceSizes (rcg ordA memb φ) i)
        (decMat (decFp R.p) (φ.1.d i) (φ.1.d i) ((rcg ordA memb φ).E.getD i []) * actFam R φ (π x) i *
          decMat (decFp R.p) (φ.1.d i) (φ.1.d i) ((rcg ordA memb φ).Einv.getD i []))
        (fun t u v => mv (lam (((rcg ordA memb φ).bl.getD i []).getD t 0) x) u v) := by
  have := s.prime
  have hψex : ∀ j : (cpR memb ordA φ).ι, ∃ ψ : φ.1.H →* GL (Fin ((cpR memb ordA φ).factors[j]).n)
      ((cpR memb ordA φ).factors[j]).K, s.PsiOK _ (repJ ordA (xOf memb φ) j.val) ψ :=
    fun j => (s.cpR_fac j).2.2.2.2
  choose ψ hψ using hψex
  have hsurj := s.Psi_surj ψ hψ
  obtain ⟨π, hπ⟩ := exists_lift (PsiAll ψ fun j => (hψ j).1) hsurj (actImage φ R s.ρ)
    (s.ker_Psi_le ψ hψ)
  have hlabs : (rcg ordA memb φ).labs.length = (labBlks ordA (xOf memb φ)).length := by
    rw [rcg_labs, List.length_map]
  -- the actions on the argument spaces
  have hlam : ∀ a, ∃ L : (cpR memb ordA φ).Cover →* Matrix (Fin (ldimOf (rcg ordA memb φ) a)) (Fin (ldimOf (rcg ordA memb φ) a)) (ZMod R.p),
      a < (rcg ordA memb φ).labs.length →
        (∃ j : (cpR memb ordA φ).ι, (labOf (rcg ordA memb φ) a).1 = j ∧
          Function.Bijective (((cpR memb ordA φ).factors[j]).coordMap ((rcg ordA memb φ).lcoords.getD a []) :
            (Fin (ldimOf (rcg ordA memb φ) a) → ZMod R.p) → Fin ((cpR memb ordA φ).factors[j]).n → ((cpR memb ordA φ).factors[j]).K) ∧
          ∀ (x : (cpR memb ordA φ).Cover) (v : Fin (ldimOf (rcg ordA memb φ) a) → ZMod R.p),
            ((cpR memb ordA φ).factors[j]).coordMap ((rcg ordA memb φ).lcoords.getD a []) ((L x).mulVec v) =
              (natActD (cpR memb ordA φ) j (labOf (rcg ordA memb φ) a).2 x).mulVec
                (((cpR memb ordA φ).factors[j]).coordMap ((rcg ordA memb φ).lcoords.getD a []) v)) ∧
        ∀ h u v, mv (L (PsiAll ψ (fun j => (hψ j).1) h)) u v =
          mv (s.N ((labBlks ordA (xOf memb φ)).getD a 0) h) u v := by
    intro a
    by_cases ha : a < (rcg ordA memb φ).labs.length
    · have ha' : a < (labBlks ordA (xOf memb φ)).length := hlabs ▸ ha
      have hka := getD_labBlks_lt ordA (xOf memb φ) ha'
      have hlk := lbk_getD_labBlks ordA (xOf memb φ) ha'
      let B := s.bd (by omega)
      let j : (cpR memb ordA φ).ι := ⟨jOf ordA (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0),
        s.jIdx_lt B hka⟩
      obtain ⟨hFv, hFs, hFp, -, -⟩ := s.cpR_fac j
      have hF : facOf ordA (xOf memb φ) (jOf ordA (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0)) =
          (cpR memb ordA φ).factors[j] := cpR_get j
      have hψj : s.PsiOK ((cpR memb ordA φ).factors[j]) (repJ ordA (xOf memb φ)
          (jOf ordA (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0))) (ψ j) := hψ j
      obtain ⟨hbij, hint⟩ := s.lab_coords B hka hlk _ hF hFv hFs hFp (ψ j) hψj
      have hlab : labOf (rcg ordA memb φ) a = labB ordA (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0) := by
        rw [W5R4.labOf, rcg_labs]; exact getD_map_of_lt _ _ _ 0 ha'
      have hld : ldimOf (rcg ordA memb φ) a = ndk (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0) := by
        rw [ldimOf, rcg_ldims]; exact getD_map_of_lt _ _ _ 0 ha'
      have hlc : (rcg ordA memb φ).lcoords.getD a [] =
          lcoordOf ordA (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0) := by
        rw [rcg_lcoords]; exact getD_map_of_lt _ _ _ 0 ha'
      obtain ⟨hbij', L, hL1, hL2⟩ := lam_exists (PsiAll ψ fun j => (hψ j).1) hsurj _
        (natActDHom (cpR memb ordA φ) j (labB ordA (xOf memb φ) ((labBlks ordA (xOf memb φ)).getD a 0)).2)
        _ hld _ hbij (fun h v => by
          rw [hint]
          show _ = natActD (cpR memb ordA φ) j _ _ *ᵥ _
          rw [natActD_eq_natRep]
          rfl)
      refine ⟨L, fun _ => ⟨⟨j, by rw [hlab]; rfl, hlc ▸ hbij', fun x v => ?_⟩, hL2⟩⟩
      rw [hlc, hL1, hlab]
      rfl
    · exact ⟨1, fun h => absurd h ha⟩
  choose lam hlam using hlam
  refine ⟨π, lam, ?_, ?_, ?_, fun a ha => (hlam a ha).1, ?_⟩
  · exact lift_injective _ hsurj _ π hπ (s.ker_le_Psi ψ hψ)
  · exact lift_range _ hsurj _ π hπ
  · exact fun j k hk g hg => s.gens_clause ψ hψ π (PsiAll ψ fun j => (hψ j).1) (fun _ _ => rfl)
      hsurj hπ lam (fun a ha => (hlam a ha).2) j k hk g hg
  · exact fun i hi hk x => s.bd_clause ψ hψ π (PsiAll ψ fun j => (hψ j).1) (fun _ _ => rfl)
      hsurj hπ lam (fun a ha => (hlam a ha).2) i hi hk x

end Setup

end GroupIso.W6R4
