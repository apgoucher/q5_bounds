import Q5Bounds.Q5.Lower.Frontend.CodeDecoderNextRows

/-! # Advancing an exhibited pair by one

Continue along the same branch when the incremented argument passes
the branch test. At the lower boundary use the old square with a
fresh empty second argument. At the upper boundary form the new
square by the two successor rules for multiplication. -/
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

theorem splitAt {r : HF.Formula n} {k : Nat} (t : Pf Γ (orF p q) k)
    (a : Pf (p :: Γ) r d) (b : Pf (q :: Γ) r e)
    (hp : depth p ≤ 200) (hq : depth q ≤ 200) (hr : depth r ≤ 200) :
    Pf Γ r (max k (max d e)+24) := by
  let neg := r.imp .bot
  have h : Pf (neg :: Γ) neg 0 := get List.mem_cons_self
  have u : Pf (p :: neg :: Γ) r d := a.weaken (by
    intro v i
    rcases List.mem_cons.mp i with rfl | j
    · exact List.mem_cons_self
    exact .tail _ (.tail _ j))
  have nq := (ap (extra p h) u).impI
  have out := (extra neg t).mp nq
  have bad := h.mp ((b.impI.weaken (Θ:=neg :: Γ) (fun _ i => .tail _ i)).mp out)
  apply bad.impI.classical.enlarge
  · simp only [neg,price,depth,K,GroundMatrix.Terms.Addition.cap]
    omega
  omega

private theorem lowerEdge (A : Data Γ) (ny : Pf Γ (number y) 512) (e : Pf Γ (.eq a y) 512)
    (m : Pf Γ (prodF y y t) 96) (s : Pf Γ (plus t a w) 1320) :
    Pf Γ (hit w) 4316 := by
  have v := shiftPlus A.basis.env e s
  have nw := plusNumber v
  apply Values.pickZero (e:=4268) A (by rw [hitDepth]; decide)
  intro k Δ f i o no eo
  rw [renameHit]
  have neg : Pf Δ (.imp (.mem (f y) o) .bot) 26 :=
    (eo.allE (f y)).enlarge (of_decide_eq_true rfl) le_rfl
  have g := sumZero (A.map i).basis.env (pad (num i nw) (by decide)) eo
  exact fromUpper (d:=4098) (pad (num i ny) (by decide)) (pad no (by decide))
    (pad neg (by decide)) (pad (prodMap i m) (by decide)) (pad (plusMap i v) (by decide)) g

theorem lowerNext (A : Data Γ) (C : Comparisons Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (l : Pf Γ (.mem x y) 24) (m : Pf Γ (prodF y y t) 96)
    (h : Pf Γ (plus t x z) 96) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) 4388 := by
  apply Values.pickSucc (e:=4340) A nx (by rw [hitDepth]; decide)
  intro k Δ f i a na g
  rw [renameHit]
  have b := A.map i
  have n := num i ny
  have v := successorBelow b (C.map i) g n (carry i l)
  have u := advanceSum b (plusMap i h) g (succMap i s)
  have m' := prodMap i m
  let p := HF.Formula.mem a (f y)
  let q := HF.Formula.eq a (f y)
  have left : Pf (p :: Δ) (hit (f w)) 1465 :=
    fromLower (d:=1320) (pad (extra _ na) (by decide)) (pad (extra _ n) (by decide))
      (get List.mem_cons_self) (pad (extra _ m') (by decide)) (extra _ u)
  have right : Pf (q :: Δ) (hit (f w)) 4316 :=
    lowerEdge (b.map (Force.addContext _ _)) (extra _ n) (get List.mem_cons_self)
      (extra _ m') (extra _ u)
  exact splitAt v left right (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [hitDepth]; decide)

private theorem upperEdge (A : Data Γ) (C : Comparisons Γ) (L : Left Γ)
    (ny : Pf Γ (number y) 512) (nb : Pf Γ (number b) 24)
    (g : Pf Γ (successor y b) 24) (neg : Pf Γ (.imp (.mem x y) .bot) 24)
    (inside : Pf Γ (.mem x b) 0) (m : Pf Γ (prodF x x t) 96)
    (h : Pf Γ (plus t x u) 96) (s : Pf Γ (plus u b w) 1320) :
    Pf Γ (hit w) (2^218+4274) := by
  have eq : Pf Γ (.eq x y) 284 := ap (ap (successorTest (pad g (by decide)) x).1 inside) neg
  have v := shiftSucc A.basis.env (pad (A.basis.env.symm eq) (by decide)) g
  have sq := advanceProduct A (L.atRow v m h) v s
  have nw := plusNumber s
  refine pad (Values.pickZero (p:=hit w) (e:=2^218+4226) A (by rw [hitDepth]; decide) ?_) (by decide)
  intro k Δ f i o no eo
  rw [renameHit]
  have l := emptyBelow (A.map i) (C.map i) eo (num i ny) (succMap i g)
  have t := sumZero (A.map i).basis.env (pad (num i nw) (by decide)) eo
  exact fromLower (d:=2^218+4081) (pad no (by decide)) (pad (num i nb) (by decide))
    (pad l (by decide)) (prodMap i sq) (pad t (by decide))

theorem upperNext (A : Data Γ) (C : Comparisons Γ) (L : Left Γ)
    (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (neg : Pf Γ (.imp (.mem x y) .bot) 24)
    (m : Pf Γ (prodF x x t) 96) (h : Pf Γ (plus t x u) 96)
    (r : Pf Γ (plus u y z) 96) (s : Pf Γ (successor z w) 24) :
    Pf Γ (hit w) (2^218+4346) := by
  refine pad (Values.pickSucc (p:=hit w) (e:=2^218+4298) A ny (by rw [hitDepth]; decide) ?_) (by decide)
  intro k Δ f i b nb g
  rw [renameHit]
  have m' := prodMap i m
  have h' := plusMap i h
  have v := advanceSum (A.map i) (plusMap i r) g (succMap i s)
  let p := HF.Formula.mem (f x) b
  let q := p.imp .bot
  have left : Pf (p :: Δ) (hit (f w)) (2^218+4274) :=
    upperEdge ((A.map i).map (Force.addContext _ _)) ((C.map i).map (Force.addContext _ _))
      ((L.map i).map (Force.addContext _ _)) (extra _ (num i ny)) (extra _ nb) (extra _ g)
      (extra _ (carry i neg)) (get List.mem_cons_self) (extra _ m') (extra _ h') (extra _ v)
  have right : Pf (q :: Δ) (hit (f w)) 1490 :=
    fromUpper (d:=1320) (pad (extra _ (num i nx)) (by decide)) (pad (extra _ nb) (by decide))
      (get List.mem_cons_self) (pad (extra _ m') (by decide)) (pad (extra _ h') (by decide))
      (extra _ v)
  have alt : Pf Δ (orF p q) 2 :=
    (get (Γ:=q :: Δ) (p:=q) (d:=0) List.mem_cons_self).impI.enlarge (of_decide_eq_true rfl) le_rfl
  exact splitAt alt left right (of_decide_eq_true rfl) (of_decide_eq_true rfl)
    (by rw [hitDepth]; decide)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
