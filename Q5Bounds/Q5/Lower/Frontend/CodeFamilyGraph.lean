import Q5Bounds.Q5.Lower.Frontend.CodeFamilyGraphCoverage

/-! # The separated graph of checks is good

For each (x,y) in G, lookup supplies x in W and a check of x by y.
Open its good witness g. Both equations at (x,y) only require entries
in g at children b of x. The child lemma puts precisely those entries
in G, preserving the chosen child output. The first equation retains
the tag of that output and the second retains the implication for
every tag. No containment of the whole witness graph in G is used.

The proof of a child entry costs C+512. Preserving an output adds 88
at most, and preserving the full reason adds another 100. The final
existential elimination, row introductions and abstraction of the
coordinates fit C+1024. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Force
open CheckSeparation (describe covered)
open Order.Compose (Hit Goal done)
open private Graph.sameWitness from Q5Bounds.Q5.Lower.Frontend.CodeCheckAdjoinMono
variable {n d : Nat} {Γ : List (HF.Formula n)} {M W L G x y b g t : Fin n}

private theorem transferOutput {P : HF.Formula (n+1)} (a : Data Γ M W L G)
    (xw : Pf Γ (.mem x W) 2100) (bx : Pf Γ (.mem b x) 24) (o : Pf Γ (Graph.good g) 24)
    (r : Hit Γ (ex (andF (entry g.succ b.succ 0) P)) d) :
    Goal Γ (ex (andF (entry G.succ b.succ 0) P)) (max d C+600) := by
  apply Goal.raise (Graph.sameWitness (e:=C+536) r ?_) (by omega)
  intro Δ i l
  have k := carry i o
  rw [Graph.goodMap] at k
  have h := (a.map i).child (carry i xw) (carry i bx) k l.left.pf
  exact Goal.raise ((done h).leftRight (done l.right.pf)) (by decide)

private theorem transferReason (a : Data Γ M W L G)
    (xw : Pf Γ (.mem x W) 2100) (o : Pf Γ (Graph.good g) 24)
    (r : Hit Γ (Graph.reason g x t) d) : Goal Γ (Graph.reason G x t) (max d C+700) := by
  apply Goal.raise (Graph.sameWitness (e:=C+624) r ?_) (by omega)
  intro Δ i l
  have k := carry i o
  rw [Graph.goodMap] at k
  have h := transferOutput (b:=0) (a.map i) (carry i xw) l.left.pf k l.right
  exact Goal.raise ((done l.left.pf).leftRight h) (by decide)

private theorem transferRows (a : Data Γ M W L G) (xw : Pf Γ (.mem x W) 2100)
    (o : Pf Γ (Graph.good g) 24) (row : Pf Γ (entry g x y) 24) :
    Pf Γ (Graph.rows G x y) (C+800) := by
  have r := Hit.mk (Graph.rowsAt o row) (Graph.rowsDepth ..)
  have one : Goal Γ (Graph.firstRow G x y) (C+730) := by
    have i := Order.added (.mem 0 y.succ) Γ
    have k := carry i o
    rw [Graph.goodMap] at k
    have h := transferReason (x:=x.succ) (t:=0) (a.map i) (carry i xw) k r.left.fresh.start
    exact Goal.raise h.imp.all (by decide)
  have two : Goal Γ (Graph.secondRow G x y) (C+730) := by
    have i := Order.added (.mem 0 x.succ) Γ
    have k := carry i o
    rw [Graph.goodMap] at k
    have h := transferOutput (x:=x.succ) (b:=0) (a.map i) (carry i xw)
      (get List.mem_cons_self) k r.right.fresh.start
    exact Goal.raise h.imp.all (by decide)
  exact pad (one.leftRight two (Graph.rowsDepth ..)) (by decide)

theorem Data.row (a : Data Γ M W L G) (r : Pf Γ (entry G x y) 0) :
    Pf Γ (Graph.rows G x y) (C+848) := by
  have h := Hit.mk (lookup a.eq a.desc r) (factsDepth ..)
  have chk := h.right.right
  rw [Graph.checkEq] at chk
  let P := andF (Graph.good 0) (entry 0 x.succ y.succ)
  have i := Order.added P Γ
  have xw : Pf Γ (.mem x W) 2100 := pad h.left.pf (by decide)
  have out := transferRows (a.map i) (carry i xw) chk.opened.left.pf chk.opened.right.pf
  apply pad (d:=max 2096 (C+800)+48) _ (by decide)
  refine chk.elim (e:=C+800) ?_ (Graph.rowsDepth ..)
  rw [Graph.rowsMap]
  exact done out

theorem build (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (bound : PairBound Γ M W L) (desc : Pf Γ (describe .graph M W L G) 0)
    (nums : Pf Γ (numbers W) 512) (cov : Pf Γ (covered W L) (2^243+2^225)) :
    Pf Γ (Graph.good G) (2^243+2^226) := by
  have a : Data Γ M W L G := ⟨E,pair,bound,desc,nums,cov⟩
  exact pad (Graph.goodOf (d:=C+848) G (fun i _ _ r => (a.map i).row r)) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.FamilyGraph
end
