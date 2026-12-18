import Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphBound
import Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoin
import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs

/-! # Entries of the separated graph of checks

For an entry (x,y) open its pair p. The filter on p supplies u in W,
v in L, a check of u by v and another ordered decomposition of p.
Injectivity identifies both coordinates. Transport each membership
and substitute once in the check predicate. The three existential
eliminations add 144 to the local proof, within the 2048 allowance.

In the reverse direction Pairing gives p. Its rank bound puts p in M.
The coordinates themselves witness the filter, so p belongs to the
graph and witnesses the required entry. No functionality of arbitrary
graphs is required. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and)
open Force CheckSeparation
open Order.Compose (Hit Goal done)
open private Line.rename_and from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {M W L G x y p u v : Fin n}

def facts (W L x y : Fin n) := andF (.mem x W) (andF (.mem y L) (checkAt y x))

theorem renFacts (f : Fin n → Fin m) (W L x y : Fin n) :
    rename f (facts W L x y) = facts (f W) (f L) (f x) (f y) := by
  rw [facts,Line.rename_and,Line.rename_and,renCheck]
  rfl

theorem factsDepth (W L x y : Fin n) : depth (facts W L x y) ≤ 430 := by
  rw [facts,depth_and,depth_and,checkHeight,depth,depth]
  decide

attribute [local irreducible] checkAt

private theorem agreeSlots (E : Order.EqEnv Γ)
    (l : Pf Γ (ordered u v p) 48) (r : Pf Γ (ordered x y p) 24) :
    Pf Γ (.eq u x) 512 ∧ Pf Γ (.eq v y) 512 := by
  let D := ordered x y p :: ordered u v p :: Γ
  have H : Order.EqEnv D := (E.push (ordered u v p)).push (ordered x y p)
  have a := H.components (x:=u) (y:=v) (u:=x) (v:=y) (w:=p)
    (.tail _ List.mem_cons_self) List.mem_cons_self
  have k : Pf Γ (andF (.eq u x) (.eq v y)) 488 := by
    refine ((a.impI.impI.mp l).mp r).enlarge ?_ (by decide)
    simp only [price,depth,orderedHeight,depth_and,K]
    omega
  exact ⟨k.left (of_decide_eq_true rfl),k.right (of_decide_eq_true rfl)⟩

private theorem unpack (E : Order.EqEnv Γ) (r : Pf Γ (ordered x y p) 24)
    (uw : Pf Γ (.mem u W) 24) (vl : Pf Γ (.mem v L) 24)
    (chk : Pf Γ (checkAt v u) 48) (l : Pf Γ (ordered u v p) 48) :
    Pf Γ (facts W L x y) 1400 := by
  obtain ⟨ux,vy⟩ := agreeSlots E l r
  have xw := ap (E.mem ux (E.refl W)) uw
  have yl := ap (E.mem vy (E.refl L)) vl
  have k : ∀ i, Pf Γ (.eq (two v u i) (two y x i)) 512 :=
    Fin.cases vy (Fin.cases ux (fun i => i.elim0))
  have cost := checkHeight (0 : Fin 2) 1
  have q := E.substitute (checkAt (0 : Fin 2) 1) (by rw [cost]; decide)
    (two v u) (two y x) k
  rw [renCheck,renCheck,cost] at q
  have out := (done xw).leftRight ((done yl).leftRight (done (ap q chk)))
  exact pad (out (factsDepth ..)) (by decide)

private theorem fromPairAt (E : Order.EqEnv Γ) (r : Pf Γ (ordered x y p) 24)
    (uw : Pf Γ (.mem u W) 24) (a : Hit Γ (pairAt L u p) 24) :
    Pf Γ (facts W L x y) 1448 := by
  let P := andF (.mem 0 L.succ) (andF (checkAt 0 u.succ) (ordered u.succ 0 p.succ))
  have i := Order.added P Γ
  have r' := carry i r
  rw [Graph.orderedEq] at r'
  have h := a.opened
  have out := unpack (E.map i) r' (carry i uw) h.left.pf h.right.left.pf h.right.right.pf
  refine a.elim (e:=1400) ?_ (factsDepth ..)
  rw [renFacts]
  exact done out

private theorem fromGraph (E : Order.EqEnv Γ) (r : Pf Γ (ordered x y p) 24)
    (t : Pf Γ (graph W L p) d) : Pf Γ (facts W L x y) (max d 1448 + 48) := by
  let P := andF (.mem 0 W.succ) (pairAt L.succ 0 p.succ)
  have i := Order.added P Γ
  have r' := carry i r
  rw [Graph.orderedEq] at r'
  have a := Hit.mk t ((graphDepth ..).le.trans (by decide))
  have h := a.opened
  refine a.elim (e:=1448) ?_ (factsDepth ..)
  rw [renFacts]
  exact done (fromPairAt (E.map i) r' h.left.pf h.right)

theorem lookup (E : Order.EqEnv Γ) (desc : Pf Γ (describe .graph M W L G) d)
    (row : Pf Γ (entry G x y) e) : Pf Γ (facts W L x y) (max d e + 2048) := by
  let P := andF (ordered x.succ y.succ 0) (.mem 0 G.succ)
  have i := Order.added P Γ
  have a := Hit.mk row ((Graph.entDepth ..).trans (by decide))
  have h := a.opened
  have t := takeTest (carryDescription i desc) h.right.pf
  have out := fromGraph (E.map i) h.left.pf t
  apply pad (d:=max e (max (max (d+26) 24 + 25) 1448 + 48) + 48) _ (by omega)
  refine a.elim ?_ (factsDepth ..)
  rw [renFacts]
  exact done out

private theorem graphIntro (xw : Pf Γ (.mem x W) d) (yl : Pf Γ (.mem y L) d)
    (chk : Pf Γ (checkAt y x) d) (ord : Pf Γ (ordered x y p) 0) :
    Pf Γ (graph W L p) (d+96) := by
  have a : Goal Γ (pairAt L x p) (max d (max d 0+24)+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,Line.rename_and,renCheck,Graph.orderedEq,rename]
    exact (done yl).leftRight ((done chk).leftRight (done ord))
  have b : Goal Γ (graph W L p) (max d (max d (max d 0+24)+36)+36) := by
    refine Goal.witness x ?_
    rw [Line.rename_and,renPairAt,rename]
    exact (done xw).leftRight a
  exact pad (b ((graphDepth ..).le.trans (by decide))) (by omega)

theorem insert (pair : Order.pairLaw n ∈ Γ) (bound : PairBound Γ M W L)
    (desc : Pf Γ (describe .graph M W L G) 0) (xw : Pf Γ (.mem x W) d)
    (yl : Pf Γ (.mem y L) d) (chk : Pf Γ (checkAt y x) d) :
    Pf Γ (entry G x y) (max d (2^220)+256) := by
  let P := ordered x.succ y.succ 0
  let Θ := P :: Γ.map (rename Fin.succ)
  have i := Order.added P Γ
  have o : Pf Θ P 0 := get List.mem_cons_self
  have m := ap (ap (ap (PairBound.atPair (bound.map i) x.succ y.succ 0)
    (carry i xw)) (carry i yl)) o
  have g := graphIntro (carry i xw) (carry i yl) (carryCheck i chk) o
  have v := put (carryDescription i desc) m g
  have row := Graph.entryIntro o v
  have exPair := Order.makePairs pair x y
  have r := exPair.exE (q:=entry G x y) row (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad r (by omega)

end Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
end
