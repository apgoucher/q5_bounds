import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexNewUnion

/-! # Obtaining an output from a set of all contributions -/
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

open FirstHead.CheckLow.Build (covers renCovers)
theorem reasonIntro (m : Pf Γ (.mem x a) d) (r : Pf Γ (entry h x y) e)
    (w : Pf Γ (tag k y t) j) : Pf Γ (reason k h a t) (max d (max e j+36)+36) := by
  have u : Goal Γ (value k h x t) (max e j+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,entryEq,tagMap]
    exact (done r).leftRight (done w)
  have goal : Goal Γ (reason k h a t) (max d (max e j+36)+36) := by
    refine Goal.witness x ?_
    rw [Line.rename_and,valueMap]
    exact (done m).leftRight u
  exact goal (small (reasonDepth ..))

theorem providedIntro (v : Pf Γ (entry h b y) d) (w : Pf Γ (contributes k y z) e) :
    Pf Γ (provided k h b z) (max d e+36) := by
  have u : Goal Γ (provided k h b z) (max d e+36) := by
    refine Goal.witness y ?_
    rw [Line.rename_and,entryEq,contributesMap]
    exact (done v).leftRight (done w)
  exact u (by
    have := entDepth h.succ b.succ 0
    have := contributesDepth k 0 z.succ
    rw [provided,depth_ex,depth_and]
    omega)

def tags (k : Operation) (U x t : Fin n) :=
  HF.Formula.all (iffF (.mem 0 t.succ) (reason k U.succ x.succ 0))

theorem renTags (f : Fin n → Fin m) (U x t : Fin n) :
    rename f (tags k U x t) = tags k (f U) (f x) (f t) := by
  simp only [tags,iffF,rename,Line.rename_and,reasonMap]
  rfl

theorem tagsDepth (k : Operation) (U x t : Fin n) : depth (tags k U x t) ≤ 100 := by
  have a := reasonDepth k U.succ x.succ 0
  simp only [tags,iffF,depth,depth_and]
  omega

private theorem contributesOf (h : Pf Γ (tags k U x t) 0) (m : Pf Γ (.mem y x) 0)
    (e : Pf Γ (entry U y v) 0) : Pf Γ (contributes k v t) 79 := by
  have i := Order.added (tag k v.succ 0) Γ
  have r := carry i e
  rw [entryEq] at r
  have q := reasonIntro (k:=k) (t:=0) (a:=x.succ) (x:=y.succ) (d:=0)
    (carry i m) r (get (d:=0) List.mem_cons_self)
  have p := (Hit.mk h (small (tagsDepth ..))).fresh.right
  have k := ap (Order.extra _ p.pf) q
  exact (done k).imp.all (small (contributesDepth ..))

theorem rowsOf (c : Pf Γ (covers U x) 370) (h : Pf Γ (tags k U x t) 0) :
    Pf Γ (rows k U x t) 451 := by
  have a : Goal Γ (firstRow k U x t) 30 :=
    (done (Hit.mk h (small (tagsDepth ..))).fresh.left.pf).all
  have u := entDepth U.succ.succ 1 0
  have p := (Hit.mk c (by simp only [covers,allIn,depth,depth_ex]; omega)).fresh.start
  let P := HF.Formula.mem 0 x.succ
  let Q := entry U.succ.succ 1 0
  have i := comp (Order.added P Γ) (Order.added Q (P :: Γ.map (rename Fin.succ)))
  have b := carry i h
  rw [renTags] at b
  have e : Pf (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ)) (.mem 1 x.succ.succ) 0 :=
    get (.tail _ (List.mem_map_of_mem (f:=rename Fin.succ) (show P ∈ P :: _ from List.mem_cons_self)))
  have point := providedIntro p.opened.pf (contributesOf b e p.opened.pf)
  have r : Goal Γ (secondRow k U x t) 427 := by
    change Goal Γ (.all (.imp P (provided k U.succ 0 t.succ))) 427
    refine Goal.all (Goal.imp (p.elim (e:=115) ?_))
    rw [providedMap]
    exact done point
  exact a.leftRight r (small (rowsDepth ..))

theorem fromTags (E : Order.EqEnv Γ) (pair : Order.pairLaw n ∈ Γ)
    (un : Unions Γ) (f : Pf Γ (filter k C S) 0) (j : Pf Γ (join S U) 0)
    (a : Pf Γ (collected k x C) 0) (w : Pf Γ (ex (tags k U.succ x.succ 0)) 1134) :
    Pf Γ (available k x) 5159 := by
  refine openOne (e:=5111) w (by rw [depth_ex]; have := tagsDepth k U.succ x.succ 0; omega)
    ((availableDepth ..).trans (by decide)) ?_
  intro Δ i h
  have g := carry i (unionGood f j)
  have c := carry i (coversAt a f j)
  rw [goodMap] at g
  rw [renCovers] at c
  have k := extend (E.map i) (i _ pair) (un.map i) g (rowsOf (t:=0) c h)
  rw [availableMap]
  refine Goal.witness 0 ?_ (small (availableDepth ..))
  rw [resultMap]
  exact done k

end Q5Bounds.Frontend.SetProof.Hierarchy.Compute
end
