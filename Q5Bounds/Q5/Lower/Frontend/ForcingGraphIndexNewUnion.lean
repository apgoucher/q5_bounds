import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewExtension

/-! # Combining the collected child graphs -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.Compute
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex computation)
open Force (Pf K pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose (Hit Goal done sub small iffF)
open Decide.Graph (orderedEq entryEq ordDepth entDepth entryMono carrySub entryIntro
  adjoin mapAdjoin atAdjoin subsetOfAdjoin changePair casesOr adjoinExists adjoinEntry)
open Atoms.Equation (join joinIntro Unions openOne forEach allIn)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e j : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {S C U B g h p x a b t y z v u : Fin n}
    {k : Operation}

open FirstHead.CheckLow.Build (includeGraph inSource covers renCovers)
def child (k : Operation) (g y : Fin n) := andF (good k g) (ex (entry g.succ y.succ 0))

def collected (k : Operation) (x C : Fin n) := forEach x C (child k 0 1)

def filter (k : Operation) (C S : Fin n) := HF.Formula.all
  (iffF (.mem 0 S.succ) (andF (.mem 0 C.succ) (good k 0)))

theorem renFilter (f : Fin n → Fin m) (C S : Fin n) :
    rename f (filter k C S) = filter k (f C) (f S) := by
  simp only [filter,iffF,Line.rename_and,rename,goodMap]
  rfl

theorem filterDepth (k : Operation) (C S : Fin n) : depth (filter k C S) ≤ 100 := by
  have a := goodDepth k (0 : Fin (n+1))
  simp only [filter,iffF,depth_and,depth]
  omega

theorem atFilter (f : Pf Γ (filter k C S) 0) (g : Fin n) :
    Hit Γ (iffF (.mem g S) (andF (.mem g C) (good k g))) 2 := by
  have a := (Hit.mk f (small (filterDepth ..))).atSlot g
  simp only [iffF,Line.rename_and,rename,goodMap] at a
  exact a

theorem unionRows (f : Pf Γ (filter k C S) 0) (un : Pf Γ (join S U) 0)
    (e : Pf Γ (entry U x y) 0) : Pf Γ (rows k U x y) 583 := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 U.succ)
  let Q := andF (.mem 0 S.succ.succ) (.mem 1 0)
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have ext := comp i j
  have r := Hit.mk e (small (entDepth ..))
  have a := r.opened
  have m := inSource (S:=S.succ) (U:=U.succ) (p:=0) (carry i un) a.right.pf
  have b := Hit.mk m (of_decide_eq_true rfl)
  have q := b.opened
  have z := carry ext f
  rw [renFilter] at z
  have h := ((atFilter z 0).left.ap q.left.pf).right
  have w := includeGraph (g:=0) (S:=S.succ.succ) (U:=U.succ.succ) (carry ext un) q.left.pf
  have t := entryIntro (x:=x.succ.succ) (y:=y.succ.succ) (t:=1) (h:=0)
    (carry j a.left.pf) q.right.pf
  have u := rowsMono w (rowsAt h.pf t)
  refine r.elim (e:=535) ?_ (small (rowsDepth ..))
  rw [rowsMap]
  refine b.elim (e:=487) ?_
  rw [rowsMap]
  exact done u

theorem unionGood (f : Pf Γ (filter k C S) 0) (un : Pf Γ (join S U) 0) :
    Pf Γ (good k U) 593 := by
  refine goodOf k U ?_
  intro m Δ σ i x y e
  have a := carry i f
  rw [renFilter] at a
  exact unionRows a (carry i un) e

theorem renCollected (f : Fin n → Fin m) (x C : Fin n) :
    rename f (collected k x C) = collected k (f x) (f C) := by
  simp only [collected,forEach,allIn,child,rename,Line.rename_ex,Line.rename_and,
    goodMap,entryEq]
  rfl

theorem childDepth (k : Operation) (g y : Fin n) : depth (child k g y) ≤ 46 := by
  have a := depth_rename (two g y) (child k 0 1)
  simp only [child,Line.rename_and,Line.rename_ex,goodMap,entryEq] at a
  exact a.le.trans (by cases k <;> decide +kernel)

theorem collectedDepth (k : Operation) (x C : Fin n) : depth (collected k x C) ≤ 100 := by
  have a := childDepth k (0 : Fin (n+2)) 1
  simp only [collected,forEach,allIn,depth,depth_ex,depth_and]
  omega

private theorem copied (a : Pf Γ (.mem g C) 24) (b : Pf Γ (child k g y) 24)
    (h : Pf Γ (filter k C S) 0) (j : Pf Γ (join S U) 0) :
    Pf Γ (ex (entry U.succ y.succ 0)) 296 := by
  have r := Hit.mk b (small (childDepth ..))
  have gs := (atFilter h g).right.ap ((done a).leftRight (done r.left.pf)
    (by rw [depth_and,depth]; have := goodDepth k g; omega))
  have subU : Pf Γ (sub g U) 116 := by
    have i := Order.added (.mem 0 g.succ) Γ
    have u : Pf _ (join S.succ U.succ) 0 := carry i j
    have v := joinIntro (x:=g.succ) (z:=0) u (carry i gs.pf) (get (d:=0) List.mem_cons_self)
    exact (done v).imp.all (of_decide_eq_true rfl)
  have e := r.right
  have m := entryMono (carrySub (Order.added _ Γ) subU) e.opened.pf
  refine e.elim (e:=248) ?_ (by rw [depth_ex]; have := entDepth U.succ y.succ 0; omega)
  rw [Line.rename_ex,entryEq]
  refine Goal.witness 0 ?_
  rw [entryEq]
  exact done m

theorem coversAt (a : Pf Γ (collected k x C) 0) (h : Pf Γ (filter k C S) 0)
    (j : Pf Γ (join S U) 0) : Pf Γ (covers U x) 370 := by
  have w := (Hit.mk a (small (collectedDepth ..))).fresh.start
  let P := HF.Formula.mem 0 x.succ
  let Q := andF (.mem 0 C.succ.succ) (child k 0 1)
  have i := comp (Order.added P Γ) (Order.added Q (P :: Γ.map (rename Fin.succ)))
  have f := carry i h
  rw [renFilter] at f
  have t := copied (U:=U.succ.succ) w.opened.left.pf w.opened.right.pf f (carry i j)
  have target : Goal Γ (covers U x) 350 := by
    refine Goal.all (Goal.imp (w.elim (e:=296) ?_))
    rw [Line.rename_ex,entryEq]
    exact done t
  exact target.raise (by decide) (by
    have := entDepth U.succ.succ 1 0
    simp only [covers,allIn,depth,depth_ex]
    omega)

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
