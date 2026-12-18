import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverseSteps
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericReverseFunctional
import Q5Bounds.Q5.Lower.Frontend.CodeSiteNumericNatural

/-! # A live iteration witnesses the ambient arithmetic graph

The three witnesses (graph, zero and starting value) are kept intact.
No correctness or numerical restriction on the graph is assumed beyond
the clauses printed in the relativized formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic CodeInduction
open SetArithmetic (rename)
open Strong (Pf K pad carry ap get extra fit room)
open GraphKit (depth depth_rename depth_and depth_ex)
open HistoryAgreement.Graph (Ground)
open Q5Bounds.Choice.Relativize (rel)
variable {n d e : Nat} {Γ : List (HF.Formula n)}
    {x y z w U R i j a b : Fin n} {P Q : HF.Formula n} {A : HF.Formula (n+1)}
namespace Reverse

open Source.Forcing.Arithmetic (prodF)

private theorem readFunctional (G : Ground Γ U) (lR : Pf Γ (.mem R U) 0) :
    Read Γ U (functional R) 65002 := by
  intro s
  let L := rel (functional R) U id
  have sz := relSize (functional R) U
  have t := reverseFunctional (G.map (Force.addContext Γ L)) (extra L lR)
    (get List.mem_cons_self)
  exact t.impI.enlarge (max_le le_rfl (fit (by simp only [L,depth]; omega))) le_rfl

private theorem state (G : Ground Γ U) (lR : Pf Γ (.mem R U) 0)
    (ly : Pf Γ (.mem y U) 0) (lz : Pf Γ (.mem z U) 0)
    (la : Pf Γ (.mem a U) 0) (lb : Pf Γ (.mem b U) 0)
    (start : Read Γ U P d) (steps : Read Γ U Q e) :
    Read Γ U (andF (empty a) (andF P (andF (entry R a b)
      (andF (entry R y z) (andF (functional R) Q))))) (max (max d e) 65002 + 300) := by
  have h := (readFunctional G lR).and steps
  have u := (graphEntry G lR la lb).and ((graphEntry G lR ly lz).and h)
  exact ((Read.ofBi (emptyRead G la)).and (start.and u)).pad (by omega)

private theorem guards (G : Ground Γ U) (x y z : Fin n) (h : Read Γ U P d) :
    Read Γ U (andF (number x) (andF (number y) (andF (number z) P))) (max 2100 d + 180) := by
  have num (i : Fin n) := Read.ofBi (numberRead G i)
  exact ((num x).and ((num y).and ((num z).and h))).pad (by omega)

theorem addition (G : Ground Γ U) (_lx : Pf Γ (.mem x U) 0)
    (ly : Pf Γ (.mem y U) 0) (lz : Pf Γ (.mem z U) 0) : Read Γ U (plus x y z) 66000 := by
  have run : Read Γ U (AddAdvance.run x y z) 65392 := by
    refine Read.triple (T:=AddAdvance.state 2 (shift x) (shift y) (shift z) 1 0)
      (d:=65302) ?_
    intro Δ e lR la lb
    have start : Read Δ (shift U) (.eq (shift x) 0) 2 :=
      Read.ofBi (GuardRewrite.Bi.refl _)
    have t : Pf Δ (.mem (shift y) (shift U)) 0 := carry e ly
    have u : Pf Δ (.mem (shift z) (shift U)) 0 := carry e lz
    exact state (G.map e) lR t u la lb start (plusSteps (G.map e) lR t)
  exact (guards G x y z run).pad (by decide)

theorem product (G : Ground Γ U) (lx : Pf Γ (.mem x U) 0)
    (ly : Pf Γ (.mem y U) 0) (lz : Pf Γ (.mem z U) 0) : Read Γ U (prodF x y z) 68000 := by
  have run : Read Γ U (MulAdvance.run x y z) 66850 := by
    refine Read.triple (T:=MulAdvance.state 2 (shift x) (shift y) (shift z) 1 0)
      (d:=66760) ?_
    intro Δ e lR la lb
    have start := Read.ofBi (emptyRead (G.map e) lb)
    have r : Pf Δ (.mem (shift x) (shift U)) 0 := carry e lx
    have t : Pf Δ (.mem (shift y) (shift U)) 0 := carry e ly
    have u : Pf Δ (.mem (shift z) (shift U)) 0 := carry e lz
    exact state (G.map e) lR t u la lb start (prodSteps (G.map e) lR r t addition)
  exact (guards G x y z run).pad (by decide)

end Reverse

variable {G : HF.Formula 1} {s : Fin 6 → Fin n} {Λ : List (HF.Formula 0)}

theorem readOp (B : Tag.Supplied Γ G s Λ) (mul : Bool) (lx : Pf Γ (.mem x (s 2)) 0)
    (ly : Pf Γ (.mem y (s 2)) 0) (lz : Pf Γ (.mem z (s 2)) 0)
    (v : Pf Γ (rel (op mul x y z) (s 2) id) 0) : Pf Γ (op mul x y z) (2^235) := by
  have h : Reverse.Read Γ (s 2) (op mul x y z) 68000 := by
    cases mul
    · exact (Reverse.addition B.ground lx ly lz).pad (by decide)
    · exact Reverse.product B.ground lx ly lz
  exact pad (ap (h ((opSmall ..).trans (by decide))) v) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Scan.Truth.Arithmetic
end
