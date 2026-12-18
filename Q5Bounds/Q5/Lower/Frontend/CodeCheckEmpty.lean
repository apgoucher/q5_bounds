import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoin
import Q5Bounds.Q5.Lower.Frontend.CodeEquationUnion
import Q5Bounds.Q5.Lower.Frontend.CodeCheckSeparationData

/-! # A witness graph for the empty check

For an empty set a use Pairing to form p = ⟨a,a⟩ and the singleton
graph g = {p}. The two clauses for the row (a,a) are vacuous because
both start with membership in a. Any entry (x,y) of g has a pair code
t ∈ g. Hence t = p. The ordinary equality rules transport that code
and identify x and y with the respective coordinates of p. Transport
the two row clauses along these equalities. This proves goodness of g,
and its entry (a,a) gives the required check.

The proof uses the graph transport lemmas for adjoining a row. Starting
with an empty proof of height d, budget d+48 for the two clauses,
d+1800 for goodness and d+2048 for the check including both choices.
 -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.CheckEmpty
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K checkAt pad get ap carry comp)
open Order.Compose (Hit Goal done)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {a g p x y z D L W : Fin n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}

open Atoms.Equation (makeSet openOne)

theorem vacuous {t : HF.Formula (n+1)} (h : Pf Γ (empty a) d) :
    Goal Γ (.all (.imp (.mem 0 a.succ) t)) (d+19) := by
  intro size
  let Δ := HF.Formula.mem 0 a.succ :: Γ.map (rename Fin.succ)
  have neg : Pf (Γ.map (rename Fin.succ)) (.imp (.mem 0 a.succ) .bot) (d+2) :=
    h.fresh.enlarge (max_le le_rfl (of_decide_eq_true rfl)) le_rfl
  have bad : Pf Δ .bot (d+3) := ap (Order.extra _ neg) (get (d:=0) List.mem_cons_self)
  apply (Order.extra (t.imp .bot) bad).impI.classical.impI.allI.enlarge _ (by omega)
  simp only [price,depth,K] at size ⊢
  omega

theorem emptyRows (g : Fin n) (h : Pf Γ (empty a) d) :
    Pf Γ (Graph.rows g a a) (d+48) := by
  have l : Goal Γ (Graph.firstRow g a a) (d+19) := vacuous h
  have r : Goal Γ (Graph.secondRow g a a) (d+19) := vacuous h
  exact pad (l.leftRight r (Graph.rowsDepth ..)) (by omega)

theorem singletonRows (E : Order.EqEnv Γ) (pair : Pf Γ (ordered a a p) 0)
    (s : Pf Γ (doubleton p p g) 0) (row : Pf Γ (Graph.rows g a a) d)
    (u : Pf Γ (entry g x y) 0) :
    Pf Γ (Graph.rows g x y) (d+1700) := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 g.succ)
  let Δ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have ent := Hit.mk u ((Graph.entDepth ..).trans (by decide))
  have l := carry i pair
  have r := carry i row
  rw [Graph.orderedEq] at l
  rw [Graph.rowsMap] at r
  have b : Pf Δ (doubleton p.succ p.succ g.succ) 48 := pad (carry i s) (by decide)
  have eq := Order.singletonOut b ent.opened.right.pf
  let Q := HF.Formula.eq 0 p.succ
  have v := Graph.changePair ((E.map i).push Q) (Order.extra Q ent.opened.left.pf)
    (get List.mem_cons_self)
  have w : Pf Δ (ordered x.succ y.succ p.succ) 403 := by
    apply (v.impI.mp eq).enlarge _ (by decide)
    have bound := Graph.ordDepth x.succ y.succ p.succ
    simp only [price,K,depth,Q]
    omega
  have z := Graph.relabelRows (E.map i) l w r
  apply pad (d:=max 0 (d+1652)+48) _ (by omega)
  refine ent.elim (e:=d+1652) ?_ (Graph.rowsDepth ..)
  rw [Graph.rowsMap]
  exact done (pad z (by omega))

theorem singletonCheck (E : Order.EqEnv Γ) (h : Pf Γ (empty a) d)
    (pair : Pf Γ (ordered a a p) 0) (s : Pf Γ (doubleton p p g) 0) :
    Pf Γ (checkAt a a) (d+1850) := by
  have good : Pf Γ (Graph.good g) (d+1748+10) := by
    apply Graph.goodOf
    intro m Δ f i x y u
    have l := carry i pair
    rw [Graph.orderedEq] at l
    have r : Pf Δ (empty (f a)) d := carry i h
    exact singletonRows (E.map i) l (carry i s) (emptyRows (f g) r) u
  have entry := Graph.entryIntro pair (E.leftMem (pad s (by decide)))
  exact pad (Graph.checkOfGood good entry) (by omega)

/-- Pairing suffices for the check at an empty set. -/
theorem check (E : Order.EqEnv Γ) (P : Order.pairLaw n ∈ Γ) (h : Pf Γ (empty a) d) :
    Pf Γ (checkAt a a) (d+2048) := by
  have cost := Graph.ordDepth a.succ a.succ 0
  have b : depth (Order.pairs a a) ≤ 256 := by rw [Order.pairs, depth_ex]; omega
  refine pad (openOne (q:=checkAt a a) (e:=d+1900) (Order.makePairs P a a) b
    ((CheckSeparation.checkHeight ..).le.trans (by decide)) ?_) (by omega)
  intro Δ i pair
  rw [renCheck]
  refine pad (openOne (q:=checkAt a.succ a.succ) (e:=d+1850) (makeSet (i _ P) 0 0)
    (of_decide_eq_true rfl) ((CheckSeparation.checkHeight ..).le.trans (by decide)) ?_) (by omega)
  intro Λ j s
  rw [renCheck]
  have o := carry j pair
  rw [Graph.orderedEq] at o
  exact singletonCheck (g:=0) (E.map (comp i j)) (carry (comp i j) h) o s

end Q5Bounds.Frontend.SetProof.Decide.CheckEmpty
end
