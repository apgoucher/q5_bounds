import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagScheme

/-! The binary relation filtered from the region for one Collection axiom.
The graph input is a coded ordered pair; the last two existentials
store the two actual stack extensions for evaluating the body. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}
variable {X R : Fin n}

def matrix (U D p X r y z a b : Fin n) :=
  andF (sat U D p b) (andF (ordered y z r) (andF (ordered y X a) (ordered z a b)))

def check (U D p X r : Fin n) :=
  ex (ex (ex (ex (matrix U.succ.succ.succ.succ D.succ.succ.succ.succ
    p.succ.succ.succ.succ X.succ.succ.succ.succ r.succ.succ.succ.succ 3 2 1 0))))

def H : HF.Formula 5 := check 1 2 3 4 0

theorem matrixMap (f : Fin n → Fin m) (U D p X r y z a b : Fin n) :
    rename f (matrix U D p X r y z a b) =
      matrix (f U) (f D) (f p) (f X) (f r) (f y) (f z) (f a) (f b) := by
  simp only [matrix,Line.rename_and,satMap,Order.renameOrdered]

theorem checkMap (f : Fin n → Fin m) (U D p X r : Fin n) :
    rename f (check U D p X r) = check (f U) (f D) (f p) (f X) (f r) := by
  simp only [check,Line.rename_ex,matrixMap]
  rfl

theorem matrixDepth (U D p X r y z a b : Fin n) : depth (matrix U D p X r y z a b) = 191 := by
  simp only [matrix,depth_and,satDepth,DecoderLookup.orderedDepth]
  rfl

theorem checkDepth (U D p X r : Fin n) : depth (check U D p X r) = 203 := by
  simp only [check,depth_ex,matrixDepth]

theorem Hdepth : depth H ≤ 210 := (checkDepth (1 : Fin 5) 2 3 4 0).le.trans (by decide)

theorem testH (U D p X r : Fin n) :
    Strong.test H (four U D p X) r = check U D p X r := by
  rw [Strong.test,H,checkMap]
  rfl

def Rows (Γ : List (HF.Formula n)) (U D p X R : Fin n) : Prop :=
  Pf Γ (Strong.law H U R (four U D p X)) 0

theorem Rows.map (h : Rows Γ U D p X R) (i : Force.extend f Γ Δ) :
    Rows Δ (f U) (f D) (f p) (f X) (f R) := by
  have a := carry i h
  rw [Strong.renameLaw,four_map] at a
  exact a

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
