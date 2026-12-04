import GroupIso.ThreeTensor.Alg.Interface
import GroupIso.ThreeTensor.Problem
import GroupIso.ThreeTensor.Alg.PairingCore
import GroupIso.ThreeTensor.Alg3.PairingMain

/-!
# Transport modulo pairing insertions, from 3-tensor isomorphism

The proof of `cubic:pairing-transport` (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`): one call of `tensor:three-tensor`
(`GroupIso.ThreeTensor.tensor_three_tensor`, instances `TI3CosetInst`) on an augmented tensor,
between a polynomial-time construction and a polynomial-time recovery of the answer in `H`.

* `pairing_reduction`: the construction `build` of the augmented instance and the recovery `post`,
  with their correctness; proved in `ThreeTensor/Alg3/Pairing*.lean`
  (`Alg3.pairing_reduction_alg`).
* `pairing_alg_exists`: the composite `post (I, three (build I))` solves `cubic:pairing-transport`
  for any solver `three` of `tensor:three-tensor` (proved).
-/

namespace GroupIso.ThreeTensor.Alg

open Turing.MultiTapeTM GroupIso Matrix ComputableInPolyTime

/-- **The reduction of `cubic:pairing-transport` to `tensor:three-tensor`** (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`;
proved in `ThreeTensor/Alg3/` as `Alg3.pairing_reduction_alg`). For a valid `PairingInst` `I`
with group `H`, spaces `X₁, X₂, X₃`, forms `B_i ≤ Hom(X_j ⊗ X_k, F_p)`, `N ≤ im φ` and points
`t, t'`:

* `build I` is the instance of `tensor:three-tensor` over `F_p` on `U_i = X̃_i^*`,
  `X̃_i = X_i ⊕ B_i` (bases of `B_i` by `FpLinAlg.spanBasis`), with the tensors
  `t̃(x + β) = t(x) + Σ_i β_i(x_j, x_k)` and `t̃'`, and with `Γ_in` the contragredient image of
  `Ã = ⟨d_h, s_r⟩`: `d_h = h_{X_i} ⊕ h_{B_i}` for the generators `h` of `H`, and the shears
  `s_r(x_i, β_i) = (x_i, β_i + r_i(x_i))` for a basis `r` of `R = φ⁻¹(N)` (linear algebra over
  `F_p`). Its argument dimensions are `Σ_i (dim X_i + dim B_i)`, so the budget of `I` serves
  (`PairingInst.Valid.budget`).
* `post (I, out)` projects the witness and the stabilizer generators of `out` to the original
  coordinates (`π : Ã ↠ A`), lifts them through the joint action `θ : H ↠ A` and adjoins
  generators of `ker θ`, in the original encoding of `H`: each lift is one call of
  `GroupIso.MTC.prop_affine_transporter_flag` (`H` acting on `⊕_i Mat_{d_i}` by left
  multiplication, with the flag of the leading columns, so that each layer has at most
  `p^{Σ dim X_i} ≤ budget` points).

Correctness: `d_h · t̃ = (h·t)~`, `s_r · t̃ = (t - φ(r))~` and `d_h s_r d_h⁻¹ = s_{h·r}`, so
`Ã = R ⋊ A`, its transporter from `t̃` to `t̃'` is `{s_r d_h : h·t - t' = φ(r)}`, and since
`φ(R) = N` its image under `π` is the transporter of `t + N` to `t' + N` in `A`; the same with
`t' = t` gives the stabilizer. The linear action on `T/N` factors through `θ`, so the full
preimage is the complete answer in `H`. These identities are proved abstractly in
`PairingCore.lean` and, in coordinates, in `ThreeTensor/Alg3/PairingAbs.lean`. -/
theorem pairing_reduction : ∃ (build : PairingInst → TI3CosetInst)
    (post : PairingInst × TI3CosetInst.Out → TransOut),
    ComputableInPolyTime build PairingInst.enc TI3CosetInst.enc ∧
    ComputableInPolyTime post (encPair PairingInst.enc TI3CosetInst.encOut) QTMTInst.encOut ∧
    ∀ I : PairingInst, I.Valid →
      (build I).Valid ∧ ∀ out, (build I).Spec out → I.base.SpecFp (post (I, out)) :=
  Alg3.pairing_reduction_alg

/-- **`cubic:pairing-transport` from `tensor:three-tensor`** (`tensor:reduction-pairing-quotients-3-tensor-isomorphism`):
`post (I, three (build I))`. -/
theorem pairing_alg_exists (h3 : ∃ alg : TI3CosetInst → TI3CosetInst.Out,
    ComputableInPolyTime alg TI3CosetInst.enc TI3CosetInst.encOut ∧
      ∀ I : TI3CosetInst, I.Valid → I.Spec (alg I)) : PairingSolver := by
  obtain ⟨three, h3p, h3s⟩ := h3
  obtain ⟨build, post, hb, hp, hs⟩ := pairing_reduction
  refine ⟨fun I => post (I, three (build I)),
    hp.comp (g := fun I => (I, three (build I))) (id'.prod (h3p.comp hb)), fun I hI => ?_⟩
  obtain ⟨hv, hpost⟩ := hs I hI
  exact hpost _ (h3s _ hv)

end GroupIso.ThreeTensor.Alg
