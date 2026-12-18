import Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextBranches

/-! # Unpairing the successor of any represented code

The argument does not assume the current index belongs to the number
domain. Opening the two witnesses of the pairing supplies both number
tests. The final sum in each branch supplies the output number test.
The same proof applies under the extra variables of a row. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap)
open AddAdvance (successorTest sameSucc congrFull)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u : Fin n}

open private plusDepth prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro

private def twoOpen (Γ : List (HF.Formula n)) (p : HF.Formula (n+2)) :=
  p :: (ex p :: Γ.map (rename Fin.succ)).map (rename Fin.succ)

private theorem underTwo (Γ : List (HF.Formula n)) (p : HF.Formula (n+2)) :
    Force.extend (Fin.succ ∘ Fin.succ) Γ (twoOpen Γ p) :=
  Force.comp (bind Γ (ex p)) (bind _ p)

private theorem closeTwo {v : HF.Formula (n+2)} (h : Pf Γ (ex (ex v)) 24)
    (sm : depth v ≤ 200) (a : Pf (twoOpen Γ v) (hit w.succ.succ) d) :
    Pf Γ (hit w) (max 24 (max 0 d+48)+48) := by
  let Δ := ex v :: Γ.map (rename Fin.succ)
  have b : Pf Δ (ex v) 0 := get List.mem_cons_self
  have l := b.exE (q:=hit w.succ) (e:=d) (by rw [renameHit]; exact a)
    (room (by rw [depth_ex]; omega)) (room (by rw [hitDepth]; decide))
  exact h.exE (q:=hit w) (e:=max 0 d+48) (by rw [renameHit]; exact l)
    (room (by rw [depth_ex,depth_ex]; omega)) (room (by rw [hitDepth]; decide))

private theorem lowerAt (A : Data Γ) (C : Comparisons Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (lower x y z) 0) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) 4436 := by
  let p := andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)
  have r : price (lower x y z) ≤ K := by rw [price,lowerDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,depth_and,prodDepth,plusDepth]; decide
  have a : Pf (p :: Γ.map (rename Fin.succ)) p 0 := get List.mem_cons_self
  have b := bind Γ p
  have l := lowerNext (A.map b) (C.map b) (num b nx) (num b ny)
    (carry b (h.left r)) (pad (a.left (fit (d.trans (by decide)))) (by decide))
    (pad (a.right (fit (d.trans (by decide)))) (by decide)) (succMap b s)
  exact (h.right r).exE (p:=p) (q:=hit w) (e:=4388) (by rw [renameHit]; exact l)
    (room (by rw [depth_ex]; omega)) (room (by rw [hitDepth]; decide))

private theorem upperAt (A : Data Γ) (C : Comparisons Γ) (L : Left Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (upper x y z) 0) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) (2^218+4442) := by
  let q := andF (plus (1 : Fin (n+2)) x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)
  let p := andF (prodF x.succ.succ x.succ.succ 1) q
  have r : price (upper x y z) ≤ K := by rw [price,upperDepth]; decide
  have d : depth p ≤ 200 := by simp only [p,q,depth_and,prodDepth,plusDepth]; decide
  have a : Pf (twoOpen Γ p) p 0 := get List.mem_cons_self
  have rp := fit (d.trans (by decide))
  have rq : price q ≤ K := by simp only [q,price,depth_and,plusDepth]; decide
  have b := underTwo Γ p
  have vs := succMap b s
  have l := upperNext (A.map b) (C.map b) (L.map b) (num b nx) (num b ny)
    (carry b (h.left r)) (pad (a.left rp) (by decide)) (pad ((a.right rp).left rq) (by decide))
    (pad ((a.right rp).right rq) (by decide)) vs
  exact pad (closeTwo (v:=p) (w:=w) (h.right r) d l) (by decide)

private theorem atPair (A : Data Γ) (C : Comparisons Γ) (L : Left Γ)
    (h : Pf Γ (components x y z) 0) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) (2^218+4466) := by
  have l : depth (pairF x y z) = 141 := by
    change depth (.imp (.imp (lower x y z) .bot) (upper x y z)) = 141
    simp only [depth,lowerDepth,upperDepth]
    rfl
  have r : price (components x y z) ≤ K := by
    simp only [price,components,depth_and,AddAdvance.numDepth,l]
    decide
  have q : price (andF (number y) (pairF x y z)) ≤ K := by
    rw [price,depth_and,AddAdvance.numDepth,l]
    decide
  have a := h.left r
  have v := h.right r
  have b := v.left q
  have p : Pf Γ (orF (lower x y z) (upper x y z)) 48 :=
    v.right q
  let l := lower x y z
  let u := upper x y z
  have i := Force.addContext Γ l
  have j := Force.addContext Γ u
  have left := lowerAt (A.map i) (C.map i) (pad (extra l a) (by decide))
    (pad (extra l b) (by decide)) (z:=z) (get List.mem_cons_self) (extra l s)
  have right := upperAt (A.map j) (C.map j) (L.map j) (pad (extra u a) (by decide))
    (pad (extra u b) (by decide)) (z:=z) (get List.mem_cons_self) (extra u s)
  exact pad (splitAt p left right (by rw [lowerDepth]; decide)
    (by rw [upperDepth]; decide) (by rw [hitDepth]; decide)) (by decide)

theorem advance (A : Data Γ) (C : Comparisons Γ) (L : Left Γ)
    (h : Pf Γ (hit z) 24) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) (2^218+4562) := by
  let p := components 1 0 z.succ.succ
  have b := underTwo Γ p
  have vs := succMap b s
  have t := atPair (x:=1) (y:=0) (z:=z.succ.succ) (A.map b) (C.map b) (L.map b)
    (get List.mem_cons_self) vs
  have sm : depth p ≤ 200 := by
    have a := hitDepth z
    change depth (ex (ex p)) = 153 at a
    rw [depth_ex,depth_ex] at a
    omega
  exact pad (closeTwo (v:=p) (w:=w) h sm t) (by decide)

theorem next (A : Data Γ) (C : Comparisons Γ) (L : Left Γ) :
    Pf Γ (Order.closed n nextF) (2^224) := by
  let p := successor (1 : Fin (n+2)) 0
  let q := hit (1 : Fin (n+2))
  let Ξ := q :: p :: (Γ.map (rename Fin.succ)).map (rename Fin.succ)
  have ext : Force.extend (Fin.succ ∘ Fin.succ) Γ Ξ := by
    intro u hu
    rw [← Line.rename_comp]
    exact .tail _ (.tail _ (List.mem_map_of_mem (List.mem_map_of_mem hu)))
  have b := advance (z:=1) (w:=0) (A.map ext) (C.map ext) (L.map ext)
    (get List.mem_cons_self) (get (.tail _ List.mem_cons_self))
  rw [Order.closed,nextF,rename,rename,rename,rename,renameHit,renameHit]
  apply b.impI.impI.allI.allI.enlarge _ (by decide)
  simp only [p,q,price,depth,hitDepth,AddAdvance.succDepth,K,GroundMatrix.Terms.Addition.cap]
  decide

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
