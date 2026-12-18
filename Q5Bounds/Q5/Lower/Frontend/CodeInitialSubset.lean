import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexUpper
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphRankTransfer
import Q5Bounds.Embeddings.Certificate

/-! # Domain access for subsets of an indexed level

Starting with an image for the index γ, first use the registered singleton
function and then the registered level function. This puts the level at
{γ} in the domain. The level equation and γ ∈ {γ} put every subset of the
original level in that larger level, so downward closure gives its image.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit
open GraphKit.Premise (atIndex)
open Force (Pf ap pad carry comp)
open Measure.Pinned (image)
open Order.Compose (Hit done level renLevel)
open Order.Compose.Enclose (Upper)
open Q5Bounds.DoughertyJech.Embeddings
open private Order.make from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderPairs
variable {n : Nat} {Γ : List (HF.Formula n)} {E U L A γ V : Fin n}

private theorem belowImage (down : Pf Γ (atIndex Premise.downward E) 0)
    (dom : Pf Γ (image E V) 1200) (mem : Pf Γ (.mem A V) 488) :
    Pf Γ (image E A) 1248 := by
  refine openImage dom (h:=500) (of_decide_eq_true rfl) ?_
  intro m Δ f i Y row
  have law := carry i down
  rw [renIndex,atIndex,Premise.downward] at law
  have b := law.specialise (f V) (of_decide_eq_true rfl)
  have c := b.specialise Y (of_decide_eq_true rfl)
  have t : Pf Δ ((entry (f E) (f V) Y).imp
      (.all (.imp (.mem 0 (f V).succ) (image (f E).succ 0)))) 4 := c
  have k : Pf Δ ((HF.Formula.mem (f A) (f V)).imp (image (f E) (f A))) 7 :=
    ((ap t row).allE (f A)).enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (ap k (carry i mem)) (by decide)

theorem subsetImage (a : Upper Γ L)
    (levels : FunctionAt Γ E levelFormula) (singles : FunctionAt Γ E singleFormula)
    (down : Pf Γ (atIndex Premise.downward E) 0) (dom : Pf Γ (image E γ) 0)
    (lev : Pf Γ (level γ U) 0) (sub : Pf Γ (Relations.subF U A) 0) :
    Pf Γ (image E A) 2000 := by
  have sing := Hit.mk (Order.make a.pairs γ γ) (of_decide_eq_true rfl)
  let P := doubleton γ.succ γ.succ 0
  let Q := level (Fin.succ (0 : Fin (n+1))) 0
  have i := Order.added P Γ
  have j := Order.added Q (P :: Γ.map (rename Fin.succ))
  have b := a.map i
  have l := b.total 0
  have d := (singles.map i).close (x:=γ.succ) (u:=0) (carry i dom) sing.opened.pf
  have tx := b.eq.leftMem (x:=γ.succ) (y:=γ.succ) (z:=0) (pad sing.opened.pf (by decide))
  have v := (levels.map (comp i j)).close (x:=1) (u:=0) (carry j d) l.opened.pf
  have h := carry (comp i j) lev
  rw [renLevel] at h
  have m := (b.map j).send (x:=A.succ.succ) (s:=1) (t:=γ.succ.succ) (v:=0)
    (carry j tx) (pad h (by decide)) (pad (carry (comp i j) sub) (by decide)) l.opened.pf
  have lower := carry (comp i j) down
  rw [renIndex] at lower
  have k := belowImage (A:=A.succ.succ) (V:=0) lower v m
  refine pad (sing.elim (p:=image E A) (e:=1296) ?_ (of_decide_eq_true rfl)) (by decide)
  exact l.elim (e:=1248) (done k)

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Initial
end
