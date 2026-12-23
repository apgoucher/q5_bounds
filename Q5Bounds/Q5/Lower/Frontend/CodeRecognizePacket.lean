import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeBlock
import Q5Bounds.Q5.Lower.Frontend.CodeRecognizeInitial

/-! # Opening the unpaired fields and using the screening hypothesis -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing
open CodeInduction
open Source.Forcing Source.Forcing.Arithmetic.Test
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open private Line.rename_and Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {s : Fin 6 → Fin n}
namespace Row.Recognize
open Quantified (ax ap push room)
open Children (D cap answer lift up bindSlots)
open GraphKit (depth_ex)
variable {j e h : Nat} {p q r : HF.Formula n}

open Quantified (separate)

def triple (a b c : HF.Formula n) := andF a (andF b c)

def fields : HF.Formula 17 :=
  triple
    (triple (VonNeumannArithmetic.number 6) (VonNeumannArithmetic.number 5)
      (VonNeumannArithmetic.number 4))
    (triple (shape 11 6 5 4) (numeralF 3 28) (successor 3 2))
    (triple (successor 2 1) (successor 1 0) (VonNeumannArithmetic.number 0))

def packet : HF.Formula 10 := bindSlots 7 fields
def whereAt (Ξ : List (HF.Formula 5)) := inside (opened Ξ) 7 fields
def site : Fin 6 → Fin 17 := up 7 ∘ placement

theorem fieldsDepth : depth fields ≤ 950 := by decide +kernel

private theorem project {a b c : HF.Formula n}
    (z : D Γ (triple a b c) d) (low : depth (triple a b c) ≤ 950) :
    D Γ a (d+48) ∧ D Γ b (d+48) ∧ D Γ c (d+48) := by
  obtain ⟨u,v,i⟩ := separate z low
  obtain ⟨x,y,_⟩ := separate v i
  exact ⟨u.enlarge le_rfl (by omega),x,y⟩

private theorem sizes {a b c : HF.Formula n} (low : depth (triple a b c) ≤ 950) :
    depth a ≤ 950 ∧ depth b ≤ 950 ∧ depth c ≤ 950 := by
  simp only [triple,depth_and] at low
  omega

structure Numbers (Δ : List (HF.Formula 17)) : Prop where
  header : D Δ (VonNeumannArithmetic.number 6) 96
  tag : D Δ (VonNeumannArithmetic.number 5) 96
  payload : D Δ (VonNeumannArithmetic.number 4) 96
  node : D Δ (shape 11 6 5 4) 96
  base : D Δ (numeralF 3 28) 96
  ab : D Δ (successor 3 2) 96
  bc : D Δ (successor 2 1) 96
  cu : D Δ (successor 1 0) 96
  last : D Δ (VonNeumannArithmetic.number 0) 96

theorem numbers (Ξ : List (HF.Formula 5)) : Numbers (whereAt Ξ) := by
  have h := topField (opened Ξ) 7 fields
  obtain ⟨a,b,c⟩ := project h fieldsDepth
  obtain ⟨ha,hb,hc⟩ := sizes fieldsDepth
  obtain ⟨u,v,w⟩ := project a ha
  obtain ⟨i,j,k⟩ := project b hb
  obtain ⟨l,m,t⟩ := project c hc
  exact ⟨u,v,w,i,j,k,l,m,t⟩

theorem Numbers.bound {Δ : List (HF.Formula 17)} (a : Numbers Δ) :
    D Δ (numeralF 0 31) 204 := by
  have x := nextNumeral (by decide) a.base a.ab
  have y := nextNumeral (by decide) x (a.bc.enlarge le_rfl (by decide))
  exact nextNumeral (k:=30) (by decide) y (a.cu.enlarge le_rfl (by decide))

theorem anchor (Ξ : List (HF.Formula 5)) : Anchor (whereAt Ξ) site 9 8 7 96 := by
  have a := Row.details Ξ
  have b : Anchor (opened Ξ) placement 2 1 0 96 := ⟨a.table,a.key,a.assigned⟩
  exact b.map (into (opened Ξ) 7 fields)

def rejectAt (i : Fin n) := rename (fun _ => i) (Line.searchF MatrixEval.reject)

private theorem denyClause (i : Fin n) (u v : HF.Formula 1)
    (a : D Γ (rename (fun _ => i) (andF u (.imp v .bot))) 0)
    (b : depth (andF u (.imp v .bot)) ≤ 2^245) :
    D Γ ((rename (fun _ => i) v).imp .bot) 24 := by
  have small : price (rename (fun _ => i) (andF u (.imp v .bot))) ≤ cap := by
    rw [price,depth_rename,cap]
    omega
  rw [Line.rename_and] at a small
  exact a.right small

private theorem deny (a : Children.Frame Γ s) : D Γ ((rejectAt (s 1)).imp .bot) 24 :=
  denyClause (s 1) (VonNeumannArithmetic.number 0) (Line.searchF MatrixEval.reject)
    a.checked Line.acceptable_depth245

theorem noReject (Ξ : List (HF.Formula 5)) :
    D (whereAt Ξ) ((rejectAt 12).imp .bot) 24 := by
  have f : Children.Frame (whereAt Ξ) site := (Row.frame Ξ).map (into (opened Ξ) 7 fields)
  have t := deny f
  rw [show site 1 = 12 from rfl] at t
  exact t

def overflow : HF.Formula 17 :=
  (numeralF 0 31).imp ((HF.Formula.mem 0 5).imp (rejectAt 12))

theorem notLarge {Ξ : List (HF.Formula 5)} (h : D (whereAt Ξ) overflow d) :
    D (.mem 0 5 :: whereAt Ξ) .bot (max d 204 + 3) := by
  have f := ap h (numbers Ξ).bound
  have t := ap (Quantified.push (.mem 0 5) f) (ax List.mem_cons_self)
  exact (ap (Quantified.push (.mem 0 5) (noReject Ξ)) t).enlarge le_rfl (by omega)

end Row.Recognize
end Q5Bounds.Frontend.SetProof
end
