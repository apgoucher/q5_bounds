import Q5Bounds.Q5.Lower.Frontend.CodeSetAssemblePrice
import Q5Bounds.Q5.Lower.Frontend.CodeSetLogic

/-! # Assembling the eleven fields of a verifier request

All components are open deductions in one environment. Each conjunction
inherits its rank allowance from the enclosing test.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open Line.Ground (inductionF invariantF premise readout)

structure Fields (Γ : List (HF.Formula 12)) (d : Nat) : Prop where
  a : Deriv Γ (rename (two 0 1) (.mem 0 1)) (2^256) d
  b : Deriv Γ (rename (three 2 0 0) (entry 0 1 2)) (2^256) d
  i : Deriv Γ (rename (two 8 3) (.mem 0 1)) (2^256) d
  j : Deriv Γ (rename (two 9 3) (.mem 0 1)) (2^256) d
  s : Deriv Γ (rename (two 10 3) (.mem 0 1)) (2^256) d
  ind : Deriv Γ (rename (Link.fixedFields Fin.castSucc)
    (Restricted.test atomic (inductionF (invariantF Line.acceptable)))) (2^256) d
  out : Deriv Γ (rename (Link.rowFields Fin.castSucc) (Restricted.test atomic readout)) (2^256) d
  refl : Deriv Γ (rename (two 1 2) Line.Ground.reflF) (2^256) d
  trans : Deriv Γ (rename (two 1 2) Leaf.transF) (2^256) d
  data : Deriv Γ Link.dataF (2^256) d
  check : Deriv Γ (rename (Link.rowFields Fin.castSucc)
    (Restricted.test atomic (premise Line.acceptable))) (2^256) d

variable {Γ : List (HF.Formula 12)} {d : Nat}

namespace Assembly

private def Part (Γ : List (HF.Formula 12)) (p : HF.Formula 12) (d m : Nat) :=
  price p ≤ 2^256 → Deriv Γ p (2^256) (d+m)

private theorem single {p : HF.Formula 12} (a : Deriv Γ p (2^256) d) : Part Γ p d 0 :=
  fun _ => a

private theorem pairProof {p q : HF.Formula 12} {m n : Nat}
    (a : Part Γ p d m) (b : Part Γ q d n) : Part Γ (andF p q) d (max m n + 24) := by
  intro room
  have bounds : price p ≤ 2^256 ∧ price q ≤ 2^256 := by
    simp only [price,GraphKit.depth_and] at room ⊢
    omega
  exact ((a bounds.1).andI (b bounds.2) room).enlarge le_rfl (by omega)

private theorem assemble {a b i j s ind out refl trans data check : HF.Formula 12}
    (ha : Deriv Γ a (2^256) d) (hb : Deriv Γ b (2^256) d)
    (hi : Deriv Γ i (2^256) d) (hj : Deriv Γ j (2^256) d) (hs : Deriv Γ s (2^256) d)
    (hind : Deriv Γ ind (2^256) d) (hout : Deriv Γ out (2^256) d)
    (hr : Deriv Γ refl (2^256) d) (ht : Deriv Γ trans (2^256) d)
    (hd : Deriv Γ data (2^256) d) (hc : Deriv Γ check (2^256) d) :
    Part Γ (Link.combine andF a b i j s ind out refl trans data check) d 240 := by
  have laws := pairProof (single hind) (pairProof (single hout)
    (pairProof (single hr) (pairProof (single ht) (single hd))))
  exact pairProof (single ha) (pairProof (single hb) (pairProof (single hi)
    (pairProof (single hj) (pairProof (single hs) (pairProof laws (single hc))))))

private theorem finish {P Q : HF.Formula 12} (h : Part Γ P d 240)
    (eq : P = Q) (room : price Q + 128 ≤ 2^256) : Deriv Γ Q (2^256) (d+240) := by
  subst Q
  exact h ((Nat.le_add_right _ 128).trans room)

end Assembly

theorem Fields.join (p : Fields Γ d) : Deriv Γ Link.testsF (2^256) (d+240) :=
  Assembly.finish (Assembly.assemble p.a p.b p.i p.j p.s p.ind p.out p.refl p.trans p.data p.check)
    rfl testsPrice

end Q5Bounds.Frontend.SetProof
end
