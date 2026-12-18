import Q5Bounds.Q5.Lower.Frontend.CodeCheckUnique
import Q5Bounds.Q5.Lower.Frontend.CodeNumeralGround
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationTotal
import Q5Bounds.Q5.Lower.Frontend.CodeCheckRealise
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinExists

/-! # Common ground laws for constructing the check of the number set -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Q5Bounds.Choice.SetForcing
open Superhuge.GroundTransfer
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open Force

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {p x t y a U z q b X : Fin n} {f : Fin n → Fin m}

open CheckSeparation
open private Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {W L D : Fin n}

namespace Family
attribute [local irreducible] checkAt

structure Laws (Γ : List (HF.Formula n)) : Prop where
  nums : GroundNaturals Γ
  sep : NumberCases.Separate Γ
  pair : Order.pairLaw n ∈ Γ
  unions : Atoms.Equation.Unions Γ
  allChecks : Pf Γ (.all (CheckUnique.claim 0)) (2^243 + 19)

theorem Laws.map (k : Laws Γ) (i : Force.extend f Γ Δ) : Laws Δ := by
  have c := carry i k.allChecks
  rw [rename,CheckUnique.renClaim] at c
  exact ⟨k.nums.map i, NumberCases.Separate.map k.sep i, Graph.carryPair i k.pair, k.unions.map i,c⟩

theorem Laws.agree (k : Laws Γ) (x : Fin n) : Pf Γ (uniqueAt x) (2^243+21) := by
  have c := CheckUnique.claimDepth (0 : Fin (n+1))
  have m : price (HF.Formula.all (CheckUnique.claim 0) : HF.Formula n) ≤ K := by
    rw [price,depth]; unfold K; omega
  have t := (k.allChecks.allE x).enlarge (max_le le_rfl m) le_rfl
  rw [CheckUnique.renClaim] at t
  exact t

theorem Laws.below (k : Laws Γ) (x : Fin n) : Pf Γ (uniqueBelow x) (2^243+27) := by
  let p := HF.Formula.mem 0 x.succ
  have l := k.map (Atoms.Mem.bind (a:=p))
  have u := l.agree 0
  apply u.impI.allI.enlarge _ le_rfl
  have m : depth (uniqueAt (0 : Fin (n+1))) ≤ 434 := CheckUnique.claimDepth _
  simp only [price,p,depth,K]; omega

theorem Laws.transitive (k : Laws Γ) (h : Pf Γ (numbers W) 48)
    (v : Pf Γ (number x) 512) : Pf Γ (included x W) 1400 := by
  let p := HF.Formula.mem 0 x.succ
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=p)
  have l := k.map i
  have t := carry i v
  rw [Line.rename_number] at t
  have n := NumberCases.memberNumber l.nums.eq l.sep t (b:=0) (get List.mem_cons_self)
  have g := ap (testNumber (carryNumbers i h) 0).2 n
  exact g.impI.allI.enlarge
    (max_le (max_le le_rfl (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem Laws.member (k : Laws Γ) (h : Pf Γ (numbers W) 48)
    (v : Pf Γ (number x) 512) (c : Pf Γ (hasCheck L x) (2^220))
    (u : Pf Γ (describe .domain W W L D) 0) :
    Pf Γ (.mem x D) (2^243+200) := by
  have t := domainDepth W L x
  simp only [domain,depth_and] at t
  have p := k.transitive h v
  have r := (k.agree x).andI (k.below x) (by rw [price,depth_and]; unfold K; omega)
  have s := c.andI r (by rw [price,depth_and,depth_and]; unfold K; omega)
  have a : Pf Γ (domain W L x) (2^243+99) :=
    p.andI s (by rw [price,depth_and,depth_and,depth_and]; unfold K; omega)
  exact pad (CheckSeparation.put u (ap (testNumber h x).2 v) a) (by decide)

end Family

end Q5Bounds.Frontend.SetProof.Decide
end
