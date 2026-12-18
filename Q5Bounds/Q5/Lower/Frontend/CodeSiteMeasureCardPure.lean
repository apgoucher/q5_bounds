import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureCardTest
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureComparePure

/-! # Excluding a bijection to the critical ordinal

The new graph must attain κ. At that input it agrees with the original
graph, which only takes values strictly below κ.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Q5Bounds.Theory (ordinalFormula)
open CodeInduction
open Superhuge (bijective mapOn)
open SetArithmetic (rename)
open Measure (Pr ap pad move take specialize)
open Measure.Seed.Support.Pick.Comparison (Logic)
open GraphKit (depth depth_rename depth_and depth_ex)
open Measure.Seed (entDepth ordDepth)

local macro "card_cost" : tactic =>
  `(tactic| (simp only [price, Measure.R, moves, unchanged, lifted, bijective, mapOn,
    functional, ordinalFormula, Q5Bounds.Theory.transitiveFormula,
    entDepth, ordDepth, depth_rename, depth_ex, depth_and, depth] <;> decide +kernel))
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {a g k l G i y : Fin n}

private structure Claim (Γ : List (HF.Formula n)) (a g k l : Fin n) : Prop where
  logic : Logic Γ
  avoid : Pr Γ (.imp (.mem k k) .bot) 310
  ord : Pr Γ (ordinalFormula k) 0
  edge : Pr Γ (.mem k l) 0
  small : Pr Γ (.mem a k) 0
  old : Pr Γ (bijective g a k) 0

private theorem Claim.map (h : Claim Γ a g k l) (e : Force.extend f Γ Δ) :
    Claim Δ (f a) (f g) (f k) (f l) :=
  ⟨h.logic.map e,move e h.avoid,move e h.ord,move e h.edge,move e h.small,move e h.old⟩

private theorem impossible (h : Claim Γ a g k l)
    (fn : Pr Γ (functional G) 72) (rows : Pr Γ (unchanged g G k) 24)
    (ia : Pr Γ (.mem i a) 24) (hit : Pr Γ (entry G i k) 24)
    (yk : Pr Γ (.mem y k) 24) (val : Pr Γ (entry g i y) 24) :
    Pr Γ .bot 320 := by
  have t := specialize (h.ord.left (by card_cost)) a (by card_cost)
  have ik : Pr Γ (.mem i k) 30 :=
    ap (specialize (ap t h.small) i (by card_cost)) ia
  have keep : Pr Γ (.imp (.mem i k) (.imp (.mem y k)
      (.imp (entry g i y) (entry G i y)))) 28 :=
    specialize (specialize rows i (by card_cost)) y (by card_cost)
  have v := ap (ap (ap keep ik) yk) val
  have alone : Pr Γ (.imp (entry G i y) (.imp (entry G i k) (.eq y k))) 78 :=
    specialize (specialize (specialize fn i (by card_cost)) y
      (by card_cost)) k (by card_cost)
  have eq := ap (ap alone v) hit
  have refl := Order.AtRank.refl (k:=Measure.R) (by decide) h.logic.eqs k
  have own := ap (Order.AtRank.mem (by decide) h.logic.eqs eq refl) yk
  exact pad (ap h.avoid own) (by decide)

private theorem oldValue (h : Claim Γ a g k l)
    (fn : Pr Γ (functional G) 72) (rows : Pr Γ (unchanged g G k) 24)
    (ia : Pr Γ (.mem i a) 24) (hit : Pr Γ (entry G i k) 24) :
    Pr Γ .bot 370 := by
  have total : Pr Γ (.all (.imp (.mem 0 a.succ)
      (ex (andF (.mem 0 k.succ.succ) (entry g.succ.succ 1 0))))) 72 :=
    ((h.old.left (by card_cost)).right (by card_cost)).left
      (by card_cost)
  let P := andF (.mem 0 k.succ) (entry g.succ i.succ 0)
  have exY : Pr Γ (ex P) 75 := ap (specialize total i (by card_cost)) ia
  have e := Order.added P Γ
  have found : Pr (P :: Γ.map (rename Fin.succ)) P 0 := take List.mem_cons_self
  have bad := impossible (i:=i.succ) (G:=G.succ) (y:=0) (h.map e)
    (move e fn) (move e rows) (move e ia) (move e hit)
    (found.left (by card_cost)) (found.right (by card_cost))
  exact pad (exY.exE (q:=.bot) bad (by unfold P; card_cost) (by card_cost)) (by decide)

private theorem newIndex (h : Claim Γ a g k l)
    (image : Pr Γ (andF (bijective G a l) (unchanged g G k)) 0) :
    Pr Γ .bot 420 := by
  have bij := image.left (by card_cost)
  have fn : Pr Γ (functional G) 72 :=
    (bij.left (by card_cost)).left (by card_cost)
  have onto : Pr Γ (.all (.imp (.mem 0 l.succ)
      (ex (andF (.mem 0 a.succ.succ) (entry G.succ.succ 0 1))))) 72 :=
    (bij.right (by card_cost)).left (by card_cost)
  let P := andF (.mem 0 a.succ) (entry G.succ 0 k.succ)
  have exI : Pr Γ (ex P) 75 := ap (specialize onto k (by card_cost)) h.edge
  have e := Order.added P Γ
  have found : Pr (P :: Γ.map (rename Fin.succ)) P 0 := take List.mem_cons_self
  have bad := oldValue (i:=0) (G:=G.succ) (h.map e)
    (move e fn) (move e (image.right (by card_cost)))
    (found.left (by card_cost)) (found.right (by card_cost))
  exact pad (exI.exE (q:=.bot) bad (by unfold P; card_cost) (by card_cost)) (by decide)

private theorem refute (h : Claim Γ a g k l) (lift : Pr Γ (moves k l) 0) :
    Pr Γ .bot 470 := by
  have image : Pr Γ (lifted a g k l) 6 :=
    ap (specialize (ap (specialize lift a (by card_cost)) h.small) g
      (by card_cost)) h.old
  let P := andF (bijective 0 a.succ l.succ) (unchanged g.succ 0 k.succ)
  have e := Order.added P Γ
  have found : Pr (P :: Γ.map (rename Fin.succ)) P 0 := take List.mem_cons_self
  have bad := newIndex (G:=0) (h.map e) found
  exact pad (image.exE (q:=.bot) bad (by card_cost) (by card_cost)) (by decide)

def initial (k : Fin n) : HF.Formula n :=
  .all (.imp (.mem 0 k.succ) (.imp (ex (bijective 0 1 k.succ.succ)) .bot))

theorem noBijection (A : Logic Γ) (ord : Pr Γ (ordinalFormula k) 0)
    (irr : Pr Γ (.imp (.mem k k) .bot) 310) (edge : Pr Γ (.mem k l) 0)
    (lift : Pr Γ (moves k l) 0) : Pr Γ (initial k) 530 := by
  let P := HF.Formula.mem 0 k.succ
  let B := P :: Γ.map (rename Fin.succ)
  let q := ex (bijective 0 1 k.succ.succ)
  let D := q :: B
  let r := bijective 0 1 k.succ.succ
  have z := Order.added r D
  have j := Force.comp (Order.added P Γ) (Force.addContext B q)
  have i := Force.comp j z
  have old : Pr (r :: D.map (rename Fin.succ)) r 0 := take List.mem_cons_self
  have m : Pr D P 0 := take (.tail _ List.mem_cons_self)
  have h : Claim (r :: D.map (rename Fin.succ)) 1 0 k.succ.succ l.succ.succ :=
    ⟨A.map i,move i irr,move i ord,move i edge,move z m,old⟩
  have bad := refute h (move i lift)
  have some : Pr D q 0 := take List.mem_cons_self
  have no := some.exE (q:=.bot) bad (by card_cost) (by card_cost)
  exact no.impI.impI.allI.enlarge (by unfold q P; card_cost) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Checked.Card
end
