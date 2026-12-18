import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericEqHitBindCode
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericCases
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectGuards
import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedRead

/-! # Reading the two comparison trees

The same numeral can occur several times in an evaluated expression.
Align its occurrences by literal functionality before passing the
pairing equations to the finite table construction.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename three)
open Strong (Pf K pad carry ap get extra)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open GraphKit (depth depth_rename)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Row.Rejection.Trail (Fits done)
open private Line.rename_plus Line.rename_number Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W N H D A R U T p b c σ τ τ' h j' r' z' u' : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest
open Least (someIn)
open Row.MP (sat satMap satDepth)
open Row.MP.Witness.Reach (Base)
open Row.MP.Tag (mapPair mapLit)
open GraphKit (depth_and depth_ex)
open GuardRewrite (Bi)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {Q : HF.Formula n}

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open MatrixEval (E ltCode)
open Row.Rejection.Probe.Calc (shiftPair)
variable {η : Nat → Fin n} {α β : E}

private theorem sixBudget (d : Nat) :
    let c := 70000+2^220
    c+(c+(c+(c+(c+(c+d))))) ≤ d+2^225 := by
  dsimp only
  simp only [← Nat.add_assoc]
  rw [Nat.add_comm _ d]
  exact Nat.add_le_add_left (by decide) _

theorem withLessCode (A : Base Γ) (src : Index.Eval Γ η (ltCode α β) v)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      ∀ x y, Index.Eval Γ η α x → Index.Eval Γ η β y → LessCode Δ x y v → Pf Δ Q d) :
    Pf Γ Q (d+2^225) := by
  cases src with | @pair _ _ ten u _ a10 eu _ p13 =>
  cases eu with | @pair _ _ z t _ a0 et _ p12 =>
  cases et with | @pair _ _ three f _ a3 ef _ p11 =>
  cases ef with | @pair _ _ z1 r _ b0 er _ p10 =>
  cases er with | @pair _ _ q y _ eq ey _ p9 =>
  cases eq with | @pair _ _ two p _ a2 ep _ p8 =>
  cases ep with | @pair _ _ t1 l _ b2 el _ p7 =>
  cases el with | @pair _ _ x k _ ex ek _ p6 =>
  cases ek with | @pair _ _ j z2 _ ej c0 _ p5 =>
  cases ej with | @pair _ _ t2 i _ c2 ei _ p4 =>
  cases ei with | @pair _ _ o w _ a1 ew _ p3 =>
  cases ew with | @pair _ _ h z3 _ eh d0 _ p2 =>
  cases eh with | @pair _ _ z4 z5 _ e0 f0 _ p1 =>
  cases a10 with | lit _ _ a10 =>
  cases a0 with | lit _ _ a0 =>
  cases a3 with | lit _ _ a3 =>
  cases b0 with | lit _ _ b0 =>
  cases a2 with | lit _ _ a2 =>
  cases b2 with | lit _ _ b2 =>
  cases c0 with | lit _ _ c0 =>
  cases c2 with | lit _ _ c2 =>
  cases a1 with | lit _ _ a1 =>
  cases d0 with | lit _ _ d0 =>
  cases e0 with | lit _ _ e0 =>
  cases f0 with | lit _ _ f0 =>
  have e (x : Fin n) := Order.AtRank.refl (k:=K) (by decide) A.eq x
  have zEq {x : Fin n} (p : AddSeed.Pf Γ (numeralF x 0) 0) :=
    Policy.sameLit A (by decide) (raise0 p) (raise0 a0)
  have tEq {x : Fin n} (p : AddSeed.Pf Γ (numeralF x 2) 0) :=
    Policy.sameLit A (by decide) (raise0 p) (raise0 a2)
  have a := shiftPair A (raise0 p1) (zEq e0) (zEq f0)
  have b := shiftPair A (raise0 p2) (e h) (zEq d0)
  have c := shiftPair A (raise0 p4) (tEq c2) (e i)
  have d₀ := shiftPair A (raise0 p5) (e j) (zEq c0)
  have g := shiftPair A (raise0 p7) (tEq b2) (e l)
  have m₀ := shiftPair A (raise0 p10) (zEq b0) (e r)
  let L := [pairF z r f, pairF two l p, pairF j z k, pairF two i j, pairF h z w, pairF z z h]
  have ext : ∀ p ∈ Γ, p ∈ L ++ Γ := fun _ p => List.mem_append_right L p
  have keep : Force.extend id Γ (L ++ Γ) := by
    intro p hp
    rw [renameId]
    exact ext p hp
  have answer := go keep x y ex ey
    ⟨z,o,two,three,ten,h,w,i,j,k,l,p,q,r,f,t,u,
      (raise0 a0).weaken ext,
      (raise0 a1).weaken ext,
      (raise0 a2).weaken ext,
      (raise0 a3).weaken ext,
      (raise0 a10).weaken ext,
      get (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))),
      get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))),
      (raise0 p3).weaken ext,
      get (.tail _ (.tail _ (.tail _ List.mem_cons_self))),
      get (.tail _ (.tail _ List.mem_cons_self)),
      (raise0 p6).weaken ext,
      get (.tail _ List.mem_cons_self),
      (raise0 p8).weaken ext,
      (raise0 p9).weaken ext,
      get List.mem_cons_self,
      (raise0 p11).weaken ext,
      (raise0 p12).weaken ext,
      (raise0 p13).weaken ext⟩
  let P := pairF z z h
  let R := pairF h z w
  let S := pairF two i j
  let T := pairF j z k
  let V := pairF two l p
  have a₁ := answer.inlineProof (extra V (extra T (extra S (extra R (extra P m₀)))))
  have a₂ := a₁.inlineProof (extra T (extra S (extra R (extra P g))))
  have a₃ := a₂.inlineProof (extra S (extra R (extra P d₀)))
  have a₄ := a₃.inlineProof (extra R (extra P c))
  exact pad ((a₄.inlineProof (extra P b)).inlineProof a) (sixBudget d)

def boundTree (every : Bool) (x y : E) : E :=
  MatrixEval.quant (if every then 9 else 10)
    (MatrixEval.op (if every then 7 else 5) (ltCode (MatrixEval.bvar (.lit 1)) x) y)

theorem withBindCode (A : Base Γ) (every : Bool)
    (src : Index.Eval Γ η (boundTree every α β) v)
    (go : ∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      ∀ x y, Index.Eval Γ η α x → Index.Eval Γ η β y → BindCode Δ every x y v → Pf Δ Q d) :
    Pf Γ Q (d+2^225) := by
  cases src with | @pair _ _ t b _ tag eb _ e₅ =>
  cases eb with | @pair _ _ z q _ zero eq _ e₄ =>
  cases eq with | @pair _ _ k p _ gate ep _ e₃ =>
  cases ep with | @pair _ _ l y _ el ey _ e₂ =>
  cases tag with | lit _ _ tag =>
  cases zero with | lit _ _ zero =>
  cases gate with | lit _ _ gate =>
  refine withLessCode A el ?_
  intro Δ j r x er ex code
  cases er with | @pair _ _ z' o _ base one _ e₁ =>
  cases base with | lit _ _ base =>
  cases one with | lit _ _ one =>
  exact go j x y ex ey ⟨t,z,k,z',o,r,l,p,q,b,
    mapLit j (raise0 tag),mapLit j (raise0 zero),mapLit j (raise0 gate),
    mapLit j (raise0 base),mapLit j (raise0 one),mapPair j (raise0 e₁),code,
    mapPair j (raise0 e₂),mapPair j (raise0 e₃),mapPair j (raise0 e₄),mapPair j (raise0 e₅)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
