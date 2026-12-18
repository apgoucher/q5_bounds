import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericProjectInput

/-! # Variables sufficient to state each row conclusion

The seven positions are the table, two children, child assignment,
result, zero and one. A child's assignment can be the tail of a
stack or a freshly extended stack. Vacant slots use the result.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
open LaverWA0 CodeInduction

def roles {n : Nat} (W x y a b z o : Fin n) : Fin 7 → Fin n :=
  Fin.cases W <| Fin.cases x <| Fin.cases y <| Fin.cases a <|
    Fin.cases b <| Fin.cases z (fun _ => o)

def role : (p : Policy) → Fin 7 → Fin (1+p.width)
  | .head => roles 6 5 3 0 3 3 3
  | .zero => roles 5 0 0 1 0 4 0
  | .constant _ => roles 6 0 0 1 0 0 4
  | .tail => roles 10 4 0 2 0 0 0
  | .next => roles 9 5 0 1 0 0 7
  | .neg => roles 6 4 1 2 1 1 0
  | .gate _ => roles 8 6 5 2 1 1 0
  | .add => roles 10 9 8 7 6 6 6
  | .mul => roles 11 10 9 8 7 7 7
  | .eq => roles 10 9 8 7 6 6 4
  | .lt => roles 23 22 21 0 19 19 17
  | .some => roles 28 27 26 25 24 23 22
  | .all => roles 29 28 27 26 25 24 23

theorem table (p : Policy) : p.role 0 = shiftSlots 1 p.width 0 := by cases p <;> rfl

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Policy
end
