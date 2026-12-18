import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveRequest

/-! # Arithmetic data at the positive root comparison

The input X is s 1 and the proof code r is s 5. The two parse checks give
X = J(x,r), r = J(J(z,a),u). The comparison consumes truth of a on the
empty assignment ν. At this point the parser has imposed no test on z.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf K pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {X x r z a u t y p : Fin n}

open Row.MP (sat satMap)
variable {s : Fin 6 → Fin n} {G : HF.Formula 1} {ν : Fin n}

structure Input (Γ : List (HF.Formula n)) (G : HF.Formula 1) (s : Fin 6 → Fin n)
    (x z p u a ν : Fin n) : Prop where
  book : Tag.Book Γ G s
  nx : Pf Γ (number x) 0
  nz : Pf Γ (number z) 0
  np : Pf Γ (number p) 0
  nu : Pf Γ (number u) 0
  na : Pf Γ (number a) 0
  nν : Pf Γ (number ν) 0
  zero : Pf Γ (empty ν) 0
  request : Pf Γ (pairF x (s 5) (s 1)) 0
  lower : Pf Γ (pairF z a p) 0
  upper : Pf Γ (pairF p u (s 5)) 0
  sat : Pf Γ (sat (s 2) (s 3) a ν) 0

theorem Input.map {Δ : List (HF.Formula m)} {g : Fin n → Fin m}
    (v : Input Γ G s x z p u a ν) (j : Force.extend g Γ Δ) :
    Input Δ G (g ∘ s) (g x) (g z) (g p) (g u) (g a) (g ν) := by
  have h := carry j v.sat
  rw [satMap] at h
  exact ⟨v.book.map j, Row.MP.numMap j v.nx, Row.MP.numMap j v.nz, Row.MP.numMap j v.np,
    Row.MP.numMap j v.nu, Row.MP.numMap j v.na, Row.MP.numMap j v.nν, carry j v.zero,
    Row.MP.Tag.mapPair j v.request, Row.MP.Tag.mapPair j v.lower, Row.MP.Tag.mapPair j v.upper, h⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
