import Q5Bounds.Q5.Lower.Frontend.CodeChecks
import Q5Bounds.Q5.Lower.Frontend.CodeChild
import Q5Bounds.Q5.Lower.Frontend.CodeForceMP
import Q5Bounds.Q5.Lower.Frontend.CodeRootTerms
import Q5Bounds.Q5.Lower.Frontend.CodeSafeRow
import Q5Bounds.Q5.Lower.Frontend.CodeTuple

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.ForcedFinish
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)
open Source.Forcing.Realize.Critical

open Uniform (inputScope)
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (two three)
open VonNeumannArithmetic (entry)
open ScopeTransfer (slots slot)
open Line (read)
open Line.Ground (premise response rowCost)

abbrev base : Ctx := [.num,.num] ++ inputScope
def head : Form base :=
  Root.pair (number (.there .here)) (number .here) (number (.there (.there .here)))
def start := head :: Telescope.extend CodeChecks.opened [.num,.num]

abbrev fields := slots 11
abbrev Env := fields ++ base
abbrev params := fields ++ [Kind.num,Kind.num]

def z : Variable Env Kind.num := GraphKit.after fields (.there (.there .here))

def field (i : Fin 11) : Raw Env := .fvar (GraphKit.before base (slot 11 i))

def η : Fin 12 → Raw Env :=
  Fin.cases (field 0) (Fin.cases (field 1) (Fin.cases (field 2)
    (Fin.cases (field 3) (Fin.cases (field 8) (fun i => field i.succ.succ.succ.succ)))))

def condition : Form Env :=
  (guard (η 0)).conj ((read (.mem 0 1) (two (η 0) (η 1))).conj
    (read (entry 0 1 2) (three (η 2) (η 0) (η 0))))

variable (B : HF.Formula 1) (law : Form Env)

def check := read (Restricted.test atomic (premise B)) η
def sound := read (Restricted.test atomic (.imp (premise B) response)) η
def target := read (Restricted.test atomic response) η
def packet := condition.conj (law.conj (check B))
def request := Telescope.witnesses base fields (packet B law)
def localΓ := check B :: law :: condition :: packet B law :: Telescope.extend start fields
def given := target :: localΓ B law

variable {k b : Nat}

private theorem condRank : formulaRank condition ≤ 512 := by
  have r := Line.read_rank (.mem 0 1) (two (η 0) (η 1))
  have s := Line.read_rank (entry 0 1 2) (three (η 2) (η 0) (η 0))
  exact max_le (show 11 ≤ 512 by decide)
    (max_le (r.trans (by decide)) (s.trans (by decide +kernel)))

private theorem floor (room : rowCost b ≤ k) : 3000 ≤ k := by
  apply le_trans (by decide : 3000 ≤ rowCost 0)
  apply le_trans _ room
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 4
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.zero_le b) 970)) 86)) 18

theorem accepted (depth : GraphKit.depth B ≤ b) (room : rowCost b ≤ k)
    (verify : Deduction (localΓ B law) (sound B) k k) :
    Deduction (localΓ B law) target (k+1) (k+5) := by
  have c : Deduction (localΓ B law) condition 0 0 := .hyp (.there (.there .here))
  have lo := floor room
  have cr := condRank
  simp only [condition,formulaRank] at cr
  have hit := Line.Ground.forceMPAt (premise B) response η verify
    ((Deduction.hyp .here).enlarge (by omega) (by omega))
    (c.left.enlarge (by simp only [formulaRank]; omega) (by omega))
    (c.right.left.enlarge (by simp only [formulaRank]; omega) (by omega))
    (c.right.right.enlarge (by simp only [formulaRank]; omega) (by omega))
  have r := (Line.Ground.ranks8 depth η).2.1.trans room
  exact hit.enlarge (max_le (by omega) (Nat.succ_le_succ r)) le_rfl

private theorem splice {F : Ctx} {Γ : Assumptions F} {a q : Form F} {j : Nat}
    (room : 3000 ≤ k) (small : j ≤ 100) (ra : formulaRank a ≤ k) (rq : formulaRank q ≤ 28)
    (left : Deduction Γ a (k+1) (k+5))
    (right : Deduction (a :: Γ) q (k+4) (max (k+2) (j+585)+12)) :
    Deduction Γ q (k+8) (k+16) := by
  apply (left.cut right).enlarge
  · rw [formulaRank]; omega
  · omega

end Q5Bounds.Frontend.CodeInduction.ForcedFinish
end
