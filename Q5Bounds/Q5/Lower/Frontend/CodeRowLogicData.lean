import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicTree
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicRegisters
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicPair

/-! # Registers and addresses for reading a logical pattern

At a repeated variable, use the original register address, with
a proof that the freshly evaluated value is equal to it. At a
constructor, use the address assigned to that constructor. Both
choices persist through later openings on the other side of a pair.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open YesMetaZFC.Logic FirstOrder
open CodeInduction
open Source.Forcing.Arithmetic.Test (numeralF)
open MatrixEval (P E)
open MatrixEval.RejectPath (Pattern)
open MP.Witness.Reach (Base)
open Strong (Pf get extra carry pad ap)
open Trail (Fits Stage)
open SetArithmetic (rename)
open GraphKit (depth depth_and)
open Item1SchemaChallenge (sig)
open private Line.rename_num from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e i j : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig}
    {s : Stage B m} {f : Fin m → Fin n} {U k : Fin n}
    {p q : HF.Formula n}

open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (Slots)
open MatrixEval (Arg)
open MatrixEval.Limited (wks)
open Unread (Reg Output)
open private Line.rename_pair from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {S : Slots B [] m} {ρ : Nat → Arg B} {X Y Z W a r : Fin n}
    {l t : Pattern} {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'}

theorem Read.map (h : Read Γ X Y Z W t a) (e : Force.extend g Γ Δ) :
    Read Δ (g X) (g Y) (g Z) (g W) t (g a) := by
  induction h with
  | x => exact .x
  | y => exact .y
  | z => exact .z
  | w => exact .w
  | lit k =>
    have z := carry e k
    rw [Line.rename_num] at z
    exact .lit z
  | pair nx ny eq _ _ ih jh =>
    have z := carry e eq
    rw [Line.rename_pair] at z
    exact .pair (MP.numMap e nx) (MP.numMap e ny) z ih jh

structure Args (Γ : List (HF.Formula n)) (S : Slots B [] m) (f : Fin m → Fin n)
    (ρ : Nat → Arg B) (X Y Z W : Fin n) : Prop where
  x : Reg S f ρ 11 X
  y : Reg S f ρ 12 Y
  z : Reg S f ρ 13 Z
  w : Reg S f ρ 14 W
  nx : Pf Γ (number X) 0
  ny : Pf Γ (number Y) 0
  nz : Pf Γ (number Z) 0
  nw : Pf Γ (number W) 0

theorem Args.map (h : Args Γ S f ρ X Y Z W) (e : Force.extend g Γ Δ) :
    Args Δ S (g ∘ f) ρ (g X) (g Y) (g Z) (g W) :=
  ⟨h.x.map g,h.y.map g,h.z.map g,h.w.map g,MP.numMap e h.nx,
    MP.numMap e h.ny,MP.numMap e h.nz,MP.numMap e h.nw⟩

theorem Args.push (h : Args Γ S f ρ X Y Z W) (v : Fin n) :
    Args Γ S.bind (Fin.cases v f) (wks ρ) X Y Z W :=
  ⟨h.x.push v,h.y.push v,h.z.push v,h.w.push v,h.nx,h.ny,h.nz,h.nw⟩

def expr (p : Pattern) : E := p.read (E.var 11) (.var 12) (.var 13) (.var 14)

def cost : Pattern → Nat
  | .node a b => cost a + cost b + 2
  | .lit _ => 1
  | _ => 0

def valid : Pattern → Bool
  | .node a b => valid a && valid b
  | .lit i => decide (i ≤ 31)
  | _ => true

def compound : Pattern → Bool
  | .node .. | .lit .. => true
  | _ => false

theorem schemaSmall : ∀ j : Fin 27, valid (Pattern.logical j) = true ∧
    compound (Pattern.logical j) = true ∧ cost (Pattern.logical j) ≤ 128 := by
  decide +kernel

def Visit (Γ : List (HF.Formula n)) (X Y Z W : Fin n) (t : Pattern) (r a : Fin n) (d : Nat) :=
  ∀ {n' : Nat} {Δ : List (HF.Formula n')} {g : Fin n → Fin n'},
    Force.extend g Γ Δ → ∀ b, Pf Δ (number b) 0 → Pf Δ (.eq (g r) b) (2^225) →
    Read Δ (g X) (g Y) (g Z) (g W) t b → (compound t = true → b = g a) →
    Pf Δ .bot d

def Decode (t : Pattern) :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {B : SortContext sig} {m : Nat}
    {S : Slots B [] m} {f : Fin m → Fin n} {ρ : Nat → Arg B} {X Y Z W r a : Fin n} {d : Nat},
    Base Γ → Args Γ S f ρ X Y Z W → Pf Γ (number a) 0 → Pf Γ (.eq r a) (2^225) →
    Pf Γ (Output S f ρ (expr t) r) 0 → depth (Output S f ρ (expr t) r) ≤ 2^245 →
    Visit Γ X Y Z W t r a d → Pf Γ .bot (d + 2^226 * cost t)

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Logic
end
