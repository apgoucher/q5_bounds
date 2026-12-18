import Q5Bounds.Q5.Lower.Frontend.CodeTotalStage
import Q5Bounds.Q5.Lower.Frontend.CodeTotalSeparate

/-! # Inserting the separated image into the graph at the original stage

The lower bound on x supplies hypotheses for each of its members.
The image Y is separated at that bound and therefore belongs to the
same stage as x. Pair closure is used only at the enclosing level M.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf get pad carry comp)
open SetArithmetic (rename)
open GraphKit (depth)
open GraphKit.Orders (inLevelF dep_in)
open Q5Bounds.Frontend.SetProof.Order (extra)
open Order.Compose (Hit Goal done bounded boundedDepth renBounded lowerOfBound
  levelDepth fromLower renIn)
open Order.Compose.Rank (carryIn)
open Decide
open private Line.rename_and Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n : Nat} {Γ : List (HF.Formula n)} {G T M x y b α ν : Fin n} {t : Target}

private theorem codeAt (a : Pf Γ (graph t G M T) 0) (p : Pf Γ (Reverse.pairClosure M) 0)
    (pairs : Order.pairLaw n ∈ Γ) (l : Pf Γ (.mem x M) 13248)
    (r : Pf Γ (.mem y M) 13248) (c : Pf Γ (covers t G T x y) (2^231)) :
    Pf Γ (entry G x y) (2^231+346) := by
  have u : Pf Γ (report t G M T x y) (2^231+48) :=
    (done l).leftRight ((done r).leftRight (done c)) ((reportSmall ..).trans (by decide))
  refine openAt (Q:=entry G x y) (e:=2^231+298) (Order.makePairs pairs x y) (of_decide_eq_true rfl)
    (of_decide_eq_true rfl) ?_
  intro Θ i h
  have w := carry i u
  rw [renReport] at w
  have z := Reverse.pairClosureAt (M:=M.succ) (carry i p) h (carry i l) (carry i r)
  exact insertEntry (carryGraph i a) (pad h (by decide)) z w

private theorem codeIn (a : Pf Γ (graph t G M T) 0) (p : Pf Γ (Reverse.pairClosure M) 0)
    (pairs : Order.pairLaw n ∈ Γ) (l : Pf Γ (.mem x M) (2^233))
    (r : Pf Γ (.mem y M) (2^233)) (c : Pf Γ (covers t G T x y) (2^231)) :
    Pf Γ (entry G x y) (2^233+6) := by
  let L := HF.Formula.mem x M
  let R := HF.Formula.mem y M
  have z : Pf (R :: L :: Γ) (entry G x y) (2^231+346) :=
    codeAt (extra R (extra L a)) (extra R (extra L p)) (.tail _ (.tail _ pairs))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self) (extra R (extra L c))
  exact cite l (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (cite (extra L r) (of_decide_eq_true rfl) (of_decide_eq_true rfl) z)

private theorem atImage (s : Stage Γ b M α) (a : Pf Γ (graph t G M T) 0)
    (p : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (xα : Pf Γ (inLevelF x α) 0) (vα : Pf Γ (.mem ν α) 24)
    (bd : Pf Γ (bounded y ν) (2^231)) (c : Pf Γ (covers t G T x y) (2^231)) :
    Pf Γ (value G α x) (2^233+42) := by
  have k := s.layer
  have h : Pf Γ (inLevelF y α) (2^232) :=
    pad (fromLower k.ground k.ordinal k.existsLevel (lowerOfBound vα bd)) (by decide)
  have l := s.inside (Force.sameContext Γ) x (pad xα (by decide))
  have r := s.inside (Force.sameContext Γ) y h
  have e := codeIn a p pairs l r c
  refine Goal.witness y ?_ ((valueSize ..).trans (by decide))
  rw [Line.rename_and,renIn,Graph.entryEq]
  exact (done h).leftRight (done e)

private theorem byLevel (s : Stage Γ b M α) (a : Pf Γ (graph t G M T) 0)
    (p : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (sep : Order.closed n (PathSeparate.sepF (imagePredicate t)) ∈ Γ)
    (xα : Pf Γ (inLevelF x α) 0) (vα : Pf Γ (.mem ν α) 24)
    (vb : Pf Γ (.mem ν b) 24) (bd : Pf Γ (bounded x ν) 0)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (inLevelF v (f ν)) 24 → Pf Δ (image t (f G) (f T) (f ν) v) (2^230)) :
    Pf Γ (value G α x) (2^233+590) := by
  have k := s.high.below vb
  refine openAt (e:=2^233+542) k.existsLevel.pf ((levelDepth ..).trans (by decide))
    ((valueSize ..).trans (by decide)) ?_
  intro Θ i l
  have law := i _ sep
  rw [Order.closed,Line.rename_comp,show (Fin.succ : Fin n → Fin (n+1)) ∘
    (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from funext fun j => j.elim0] at law
  rw [renValue]
  have k' := k.map i
  refine bySeparation (d:=2^233+42) (G:=G.succ) (T:=T.succ) (U:=0) (x:=x.succ)
    k'.ground k'.ordinal (pad l (by decide)) law ?_ ((valueSize ..).trans (by decide)) ?_
  · intro m Δ f j v h
    have z := carry (comp i j) bd
    rw [renBounded] at z
    have w := (Hit.mk z ((boundedDepth ..).trans (by decide))).atSlot v
    rw [rename,renIn] at w
    exact go (comp i j) v (pad (w.ap h).pf (by decide))
  · intro m Δ f j y bnd c
    rw [renValue]
    have u := comp i j
    have h := atImage (ν:=(f ∘ Fin.succ) ν) (s.map u) (carryGraph u a)
      (carry u p) (Graph.carryPair u pairs) (carryIn u xα) (carry u vα) bnd c
    exact h

/-- Use the pointwise action on the lower level without any uniform
    choice of the individual matches. -/
theorem build (s : Stage Γ b M α) (a : Pf Γ (graph t G M T) 0)
    (p : Pf Γ (Reverse.pairClosure M) 0) (pairs : Order.pairLaw n ∈ Γ)
    (sep : Order.closed n (PathSeparate.sepF (imagePredicate t)) ∈ Γ)
    (xα : Pf Γ (inLevelF x α) 0) (vα : Pf Γ (.mem ν α) 24)
    (vb : Pf Γ (.mem ν b) 24) (bd : Pf Γ (bounded x ν) 24)
    (go : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ v, Pf Δ (inLevelF v (f ν)) 24 → Pf Δ (image t (f G) (f T) (f ν) v) (2^230)) :
    Pf Γ (value G α x) (2^234) := by
  let H := bounded x ν
  have i := Force.addContext Γ H
  have z := byLevel (s.map i) (extra H a) (extra H p) (.tail _ pairs) (.tail _ sep)
    (extra H xα) (extra H vα) (extra H vb) (get List.mem_cons_self) (fun j => go (comp i j))
  exact pad (cite bd ((boundedDepth ..).trans (by decide)) ((valueSize ..).trans (by decide)) z)
    (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Total
end
