import Q5Bounds.Q5.Lower.Frontend.CodeJointSymmetryBase
import Q5Bounds.Q5.Lower.Frontend.CodePathSeparate

/-! # Separating the image of an equality certificate

A triple is encoded as ⟨a,⟨u,v⟩⟩. Its condition moves along F and both
operands move along H. Only g, F and H are predicate parameters.
The bounding level B is supplied to Separation. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open Force (K Pf)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {B g F H G z : Fin n}

def row (g F H z a u v a' u' v' k : Fin n) :=
  andF (tripleF g a u v) (andF (entry F a a') (andF (entry H u u')
    (andF (entry H v v') (andF (VonNeumannArithmetic.ordered u' v' k)
      (VonNeumannArithmetic.ordered a' k z)))))

abbrev up (i : Fin n) := i.succ.succ.succ.succ.succ.succ.succ

def test (g F H z : Fin n) :=
  ex (ex (ex (ex (ex (ex (ex (row (up g) (up F) (up H) (up z) 6 5 4 3 2 1 0)))))))

/-- Slots are the candidate triple code, the source certificate, the
condition graph and the name graph. -/
def body : HF.Formula 4 := test 1 2 3 0

def law : HF.Formula 0 := PathSeparate.sepF body

theorem renRow (f : Fin n → Fin m) (a u v a' u' v' k : Fin n) :
    rename f (row g F H z a u v a' u' v' k) =
    row (f g) (f F) (f H) (f z) (f a) (f u) (f v) (f a') (f u') (f v') (f k) := by
  simp only [row,Line.rename_and]
  rfl

theorem renTest (f : Fin n → Fin m) :
    rename f (test g F H z) = test (f g) (f F) (f H) (f z) := by
  simp only [test,Line.rename_ex,renRow]
  rfl

theorem atSlots (g F H z : Fin n) :
    rename (Fin.cases z (three g F H)) body = test g F H z := by
  rw [body,renTest]
  rfl

theorem rowDepth (g F H z a u v a' u' v' k : Fin n) :
    depth (row g F H z a u v a' u' v' k) = 35 := rfl

theorem testDepth (g F H z : Fin n) : depth (test g F H z) = 56 := by
  simp only [test,depth_ex,rowDepth]

theorem bodyDepth : depth body ≤ 1000 := (testDepth 1 2 3 (0 : Fin 4)).le.trans (by decide)

theorem atSetup :
    Source.Deduction ForcedFinish.start (Line.read law Fin.elim0) 32768 27133 :=
  PathSeparate.sepAtSetup body (by decide) bodyDepth

theorem insert {Ω : List (HF.Formula 1)} (h : Background Ω) :
    Background (closedAtInput law :: Ω) :=
  h.consClosed atSetup (by decide) (by decide)

def describe (B g F H G : Fin n) : HF.Formula n :=
  .all (iffF (.mem 0 G.succ) (andF (.mem 0 B.succ) (test g.succ F.succ H.succ 0)))

theorem describeDepth (B g F H G : Fin n) : depth (describe B g F H G) = 64 := by
  simp only [describe,iffF,depth,depth_and,testDepth]
  rfl

theorem renDescribe (f : Fin n → Fin m) :
    rename f (describe B g F H G) = describe (f B) (f g) (f F) (f H) (f G) := by
  simp only [describe,iffF,rename,Line.rename_and,renTest]
  rfl

theorem schemaAt (B g F H : Fin n) :
    rename (Fin.cases B (three g F H)) (PathSeparate.schema body) =
      ex (describe B.succ g.succ F.succ H.succ 0) := by
  simp only [PathSeparate.schema,describe,iffF,Line.rename_ex,rename,
    Line.rename_and,Line.rename_comp]
  have s : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases B (three g F H))) : Fin 6 → Fin (n+2)) ∘
      PathSeparate.indices 3 = Fin.cases 0 (three g.succ.succ F.succ.succ H.succ.succ) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [s,atSlots]
  rfl

theorem reopen (h : Order.closed n law ∈ Γ) (B g F H : Fin n) :
    Pf Γ (ex (describe B.succ g.succ F.succ H.succ 0)) 8 := by
  rw [← schemaAt]
  exact PathSeparate.reopen body (by decide) bodyDepth B (three g F H) h

theorem atCode (h : Pf Γ (describe B g F H G) d) (z : Fin n) :
    Pf Γ (iffF (.mem z G) (andF (.mem z B) (test g F H z))) (d+2) := by
  have cap : price (describe B g F H G) ≤ K := by rw [price,describeDepth]; decide
  have k := (h.allE z).enlarge (max_le le_rfl cap) le_rfl
  simp only [iffF,Line.rename_and,rename,renTest] at k
  exact k

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
