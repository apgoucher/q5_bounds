import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericGateChildHit

/-! # Both child entries justify a binary answer on the same table -/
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
open private Line.rename_num Line.rename_pair Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {g : Fin n → Fin m} {a u v w t i j x y z o r W : Fin n}
  {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}
attribute [local irreducible] combined Rest.rest

open private GateKind.rowBody from Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanBinary
open private Scan.resultMap from Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericJoined

theorem bitMap (gate : GateKind) (g : Fin n → Fin m) :
    rename g (gate.bit o u v i) = gate.bit (g o) (g u) (g v) (g i) := by
  simp only [GateKind.bit,Row.Propositional.law,Line.rename_and,GateKind.relMap,rename]

private theorem secondMap (gate : GateKind) (g : Fin n → Fin m) :
    rename g (gate.second W y w o u i) = gate.second (g W) (g y) (g w) (g o) (g u) (g i) := by
  simp only [GateKind.second,Line.rename_ex,Line.rename_and,entryMap,bitMap]
  rfl

theorem binaryResult (gate : GateKind) (bit : Pf Γ (gate.bit o u v i) d)
    (left : Pf Γ (entryF 1 W x w u) 3436) (right : Pf Γ (entryF 1 W y w v) 3436) :
    Pf Γ (gate.result W x y w o i) (d+3600) := by
  have h : Fits Γ (gate.second W y w o u i) (d+3500) := by
    unfold GateKind.second
    refine Fits.pad (Fits.some (d:=max 3436 d+24) v ?_) (by omega)
    rw [Line.rename_and,entryMap,bitMap]
    exact (done right).and (done bit)
  apply Fits.pad (d:=max 3436 (d+3500)+24+12) _ (by omega)
    ((gate.resultSize ..).trans (by decide))
  unfold GateKind.result
  apply Fits.some u
  rw [Line.rename_and,entryMap,secondMap]
  exact (done left).and h

theorem binaryOnTable (book : Tag.Supplied Γ G s Λ) (reg : Registered Λ)
    (add : adjoinF ∈ Λ) (gate : GateKind) (tag : Pf Γ (numeralF t gate.tag) 0)
    (link : Pf Γ (pairF x y r) 0) (pr : Pf Γ (pairF t r a) 0)
    (na : Pf Γ (number a) 0) (nw : Pf Γ (number w) 0) (no : Pf Γ (number o) 0)
    (one : Pf Γ (numeralF i 1) 0) (bit : Pf Γ (gate.bit o u v i) d)
    (fw : Pf Γ (finite W) 0) (ok : Pf Γ (accepts (combined Rest.rest) W) 0)
    (left : Pf Γ (entryF 1 W x w u) 3436) (right : Pf Γ (entryF 1 W y w v) 3436) :
    Pf Γ (CanHit (combined Rest.rest) 1 a w o) (d+3600+2^237) := by
  let ρ : Fin 9 → Fin n := Fin.cases i (Fin.cases o (Fin.cases w (Fin.cases a
    (Fin.cases r (Fin.cases y (three x t W))))))
  have input : Policy.Input (.gate gate) Γ ρ := by
    change Policy.assumptions Γ ρ 4 (GateKind.rowBody gate)
    simp only [GateKind.rowBody,Policy.assumptions,Line.rename_num,Line.rename_pair]
    exact ⟨one,tag,link,pr,trivial⟩
  have out : Pf Γ (rename ρ (Policy.gate gate).result) (d+3600) := by
    change Pf Γ (rename ρ (gate.result 8 6 5 2 1 0)) _
    rw [Scan.resultMap]
    exact binaryResult gate bit left right
  exact pad (input.hit book reg.union add (W:=W) rfl na.arithmetic nw.arithmetic no.arithmetic
    fw ok out) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth
end
