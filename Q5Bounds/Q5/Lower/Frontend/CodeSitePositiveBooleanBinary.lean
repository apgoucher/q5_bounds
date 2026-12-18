import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanRead
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveBooleanChild

/-! # One local row law for the four binary truth functions -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open CodeInduction Row.Rejection
open Strong (Pf K pad fit carry ap extra get)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Probe.Logic.Special.Alignment (Address index indexMap indexSize)
open Probe.Logic.Special
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Row.MP.Witness.Reach (Base)
open Trail (Stage Fits Small done)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open MatrixEval (E P)
open MatrixEval.Coding (pair)
open DecoderArithmetic.Values (num)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num Line.rename_pair
  Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m o d e k j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula o)}
    {g : Fin n → Fin o} {C : SortContext sig} {t : Stage C m} {f : Fin m → Fin n}
    {good : HF.Formula 1} {W L l M v c a b x y z h r w i : Fin n}
    {α β γ : E} {p q : P}

open Prepared.Tag.Scheme (labelAt pairAt litTree)
open SetArithmetic (three)

open GuardRewrite (Bi)
open Row.Propositional (law)
variable {U V : HF.Formula n} {u a' b' c' : Fin n}

inductive GateKind where
  | both | either | arrow | iff

namespace GateKind

def tag : GateKind → Nat
  | .both => 5 | .either => 6 | .arrow => 7 | .iff => 8

theorem small (s : GateKind) : s.tag ≤ 31 := by cases s <;> decide

def expr (s : GateKind) (P Q : MatrixEval.P) : MatrixEval.P :=
  match s with
  | .both => .both P Q
  | .either => .either P Q
  | .arrow => .imp P Q
  | .iff => .iff P Q

def rel (s : GateKind) (P Q : HF.Formula n) : HF.Formula n :=
  match s with
  | .both => andF P Q
  | .either => orF P Q
  | .arrow => P.imp Q
  | .iff => law P Q

theorem relMap (s : GateKind) (g : Fin n → Fin o) :
    rename g (s.rel U V) = s.rel (rename g U) (rename g V) := by cases s <;> rfl

theorem read (s : GateKind) (l : Reads Γ U (t.view f p) d)
    (r : Reads Γ V (t.view f q) d) :
    Reads Γ (s.rel U V) (t.view f (s.expr p q)) (d+26) := by
  cases s with
  | both => exact (l.both r).pad (by omega)
  | either => exact (l.either r).pad (by omega)
  | arrow => exact (l.arrow r).pad (by omega)
  | iff => exact (l.iff r).pad (by omega)

def bit (s : GateKind) (b u v w : Fin n) :=
  law (.eq b w) (s.rel (.eq u w) (.eq v w))

theorem bitSmall (s : GateKind) (b u v w : Fin n) :
    depth (s.bit b u v w) ≤ 30 := by cases s <;> exact of_decide_eq_true rfl

def second (s : GateKind) (W y a b u w : Fin n) :=
  ex (andF (entryF 1 W.succ y.succ a.succ 0) (s.bit b.succ u.succ 0 w.succ))

def result (s : GateKind) (W x y a b w : Fin n) :=
  ex (andF (entryF 1 W.succ x.succ a.succ 0)
    (s.second W.succ y.succ a.succ b.succ 0 w.succ))

theorem secondSize (s : GateKind) (W y a b u w : Fin n) :
    depth (s.second W y a b u w) ≤ 200 := by
  rw [second,depth_ex,depth_and]
  have u := s.bitSmall b.succ u.succ 0 w.succ
  have v := entrySize (k:=1) (by decide) W.succ y.succ a.succ 0
  omega

theorem resultSize (s : GateKind) (W x y a b w : Fin n) :
    depth (s.result W x y a b w) ≤ 210 := by
  rw [result,depth_ex,depth_and]
  have u := s.secondSize W.succ y.succ a.succ b.succ 0 w.succ
  have v := entrySize (k:=1) (by decide) W.succ x.succ a.succ 0
  omega

private def rowBody (s : GateKind) : HF.Formula 9 :=
  .imp (numeralF 0 1) (.imp (numeralF 7 s.tag) (.imp (pairF 6 5 4)
    (.imp (pairF 7 4 3) (.imp (entryF 1 8 3 2 1) (s.result 8 6 5 2 1 0)))))

def rowLaw (s : GateKind) := universals 1 8 s.rowBody

theorem rowSize (s : GateKind) : depth s.rowLaw ≤ 230 := by
  have l := entrySize (k:=1) (by decide) (8 : Fin 9) 3 2 1
  have r := s.resultSize (8 : Fin 9) 6 5 2 1 0
  have n₁ : depth (numeralF (0 : Fin 9) 1) ≤ 20 := by decide +kernel
  have n₂ : depth (numeralF (7 : Fin 9) s.tag) ≤ 170 := by cases s <;> decide +kernel
  rw [rowLaw,universalsDepth,rowBody,depth,depth,depth,depth,depth,
    Row.MP.Tag.size,Row.MP.Tag.size]
  omega

theorem useRow (s : GateKind) (h : Pf Γ (accepts s.rowLaw W) 2048)
    (one : AddSeed.Pf Γ (numeralF w 1) 0) (tag : AddSeed.Pf Γ (numeralF z s.tag) 0)
    (link : AddSeed.Pf Γ (pairF x y r) 0) (code : AddSeed.Pf Γ (pairF z r i) 0)
    (src : Pf Γ (entryF 1 W i a b) 0) :
    Pf Γ (s.result W x y a b w) 2069 := by
  let ρ : Fin 9 → Fin n := Fin.cases w (Fin.cases b (Fin.cases a (Fin.cases i
    (Fin.cases r (Fin.cases y (three x z W))))))
  have t := Deriv.specialiseBlock (n:=1) (m:=8) (ρ:=fun _ => W) (p:=s.rowBody)
    h ρ (Fin.cases rfl fun i => i.elim0) (by
      have sm := s.rowSize
      rw [rowLaw,universalsDepth] at sm
      unfold price K
      omega)
  simp only [rowBody,rename,Line.rename_num,Line.rename_pair,entryMap,result,
    second,Line.rename_ex,Line.rename_and,bit,law,relMap] at t
  exact ap (ap (ap (ap (ap t (one.enlarge (by decide) le_rfl)) (tag.enlarge (by decide) le_rfl))
    (link.enlarge (by decide) le_rfl)) (code.enlarge (by decide) le_rfl)) src

end GateKind
end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof
end
