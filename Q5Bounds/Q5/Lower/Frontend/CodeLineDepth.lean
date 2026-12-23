import Q5Bounds.Q5.Lower.GraphWitness
import Q5Bounds.Q5.Lower.Frontend.CodeLineInvariant

/-! # A uniform rank bound for the decoder book -/
namespace Q5Bounds.Frontend.CodeInduction.Line
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing
open Source.Forcing.Arithmetic.Test
open GraphKit (depth depth_and depth_rename depth_ex)
open SetArithmetic (two three)
open MoveLive (formulaRank)

private theorem renamed {n k} {p : HF.Formula n} (σ : Fin n → Fin k) {d : Nat}
    (h : depth p ≤ d) : depth (SetArithmetic.rename σ p) ≤ d := by
  rw [depth_rename]
  exact h

private theorem leaves {p q r : HF.Formula 5}
    (a : depth p ≤ 800) (b : depth q ≤ 800) (c : depth r ≤ 800) :
    depth (.all (.all (.all (.imp p (.imp q r))))) ≤ 900 := by
  simp only [depth]
  omega

theorem replayDepth : depth replay.line ≤ 800 := by
    simp only [replay,depth_and,depth_ex,depth]
    decide +kernel
theorem satDepth : depth satF ≤ 800 := by
    simp only [satF,SyntaxStep.satF,SyntaxStep.historyF,Decoder.recursion,
      depth_and,depth_ex,depth]
    decide +kernel

private theorem theory_depth : depth theoryF ≤ 900 := by
  have j := replayDepth
  have s := satDepth
  have t : depth (theoryNode.compile (fun _ => (2 : Fin 5))) ≤ 800 := by decide +kernel
  unfold theoryF
  exact leaves (renamed (Decoder.four 4 2 1 0) j) t (renamed (Decoder.four 3 4 1 0) s)

open private both from Q5Bounds.Q5.Lower.Frontend.CodeLineInvariant
open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms
  from Q5Bounds.Q5.Lower.Frontend.SatisfactionAtoms
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)

private theorem diagram_bound {p q : HF.Formula 5}
    (a : depth p ≤ 850) (b : depth q ≤ 850) :
    depth (.all (.imp (.mem 0 1) (.all (.imp (VonNeumannArithmetic.number 0)
      (both p q))))) ≤ 900 := by
  have s : depth (VonNeumannArithmetic.number (0 : Fin 5)) ≤ 850 := by decide +kernel
  simp only [both,depth_and,depth]
  omega

private theorem diagram_depth : depth diagramF ≤ 900 := by
  have p : depth (entry 3 0 1 : HF.Formula 5) ≤ 850 := by decide +kernel
  have q : depth Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.atoms ≤ 850 := by decide +kernel
  unfold diagramF
  exact diagram_bound p (renamed (three 1 0 4) q)

private theorem terms_bound {p q : HF.Formula 5}
    (a : depth p ≤ 850) (b : depth q ≤ 850) :
    depth (.all (.imp (.mem 0 1) (.all (.imp (VonNeumannArithmetic.number 0)
      (.all (both p q)))))) ≤ 900 := by
  have s : depth (VonNeumannArithmetic.number (0 : Fin 4)) ≤ 850 := by decide +kernel
  simp only [both,depth_and,depth]
  omega

open private Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextF
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.onlyF
  Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.stepF
  from Q5Bounds.Q5.Lower.Frontend.TermRead

private theorem entry_depth {n} (a b c : Fin n) : depth (entry a b c) = 24 := rfl
private theorem empty_depth {n} (a : Fin n) : depth (empty a) = 2 := rfl
private theorem or_depth {n} (p q : HF.Formula n) :
    depth (orF p q) = max (depth p + 1) (depth q) + 1 := by
  change depth (.imp (.imp p .bot) q) = _
  simp only [depth,Nat.max_zero]

private theorem step_depth {n} (B : HF.Formula 3) (d : depth B ≤ 700)
    (u s g a x : Fin n) :
    depth (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.stepF B u s g a x) ≤ 780 := by
  have t : depth (Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.nextF
    (0 : Fin 2) 1) ≤ 700 := by decide +kernel
  simp only [Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.stepF,
    Q5Bounds.Frontend.Source.Forcing.Arithmetic.Test.Terms.onlyF,
    depth_and,depth_ex,depth_rename,entry_depth,
    empty_depth,or_depth,depth,Nat.max_zero,Nat.zero_max]
  omega

private theorem sat_depth {m : Unit → Unit → Prop} (S : SyntaxStep m)
    (h : ∀ {n} (u s g a x : Fin n), depth (S.formula u s g a x) ≤ 780) :
    depth (S.satF (3 : Fin 5) 2 1 0) ≤ 850 := by
  have a := h (3 : Fin 5).succ (2 : Fin 5).succ 0 (1 : Fin 5).succ (0 : Fin 5).succ
  have b := h (3 : Fin 5).succ.succ.succ (2 : Fin 5).succ.succ.succ
    (0 : Fin 6).succ.succ 1 0
  simp only [SyntaxStep.satF,SyntaxStep.historyF,depth_and,depth_ex,entry_depth,depth,
    Nat.zero_max]
  omega

private theorem terms_depth : depth termsF ≤ 900 := by
  have p : depth (tripleF 4 1 2 0 : HF.Formula 5) ≤ 850 := by decide +kernel
  have v : depth Terms.lookup ≤ 700 := by decide +kernel
  have q := sat_depth (Terms.recursion Terms.lookup (fun _ _ : Unit => False))
    (fun u s g a x => step_depth Terms.lookup v u s g a x)
  unfold termsF
  exact terms_bound p q

private theorem bound {p q r u v w y : HF.Formula 5}
    (a : depth p ≤ 900) (b : depth q ≤ 900) (c : depth r ≤ 900) (d : depth u ≤ 900)
    (e : depth v ≤ 900) (f : depth w ≤ 900) (g : depth y ≤ 900) :
    depth (andF p (andF q (andF r (andF u (andF v (andF w y)))))) ≤ 950 := by
  simp only [depth_and]
  omega

private theorem book_depth : depth bookF ≤ 950 := by
  have h : depth headerF ≤ 900 := by decide +kernel
  have g : depth (VonNeumannArithmetic.number (4 : Fin 5)) ≤ 900 := by decide +kernel
  have r : depth (Definable.pairAt requestRoot (0 : Fin 5) 4) ≤ 900 := by decide +kernel
  have z : depth closedF ≤ 900 := by decide +kernel
  unfold bookF
  exact bound g r (renamed (three 1 2 4) h) (renamed (two 1 3) terms_depth)
    (renamed (three 1 2 3) diagram_depth) (renamed (fun _ => 1) z)
    (renamed (two 1 2) theory_depth)

end Q5Bounds.Frontend.CodeInduction.Line
