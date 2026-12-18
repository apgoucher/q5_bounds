import Q5Bounds.Q5.Lower.Frontend.CodeDecoderMonotoneRows

/-! # Simultaneous monotonicity of addition and multiplication

The sum output advances by a successor. For a product the update
adds the first factor. This proof keeps a small height by using the
strict transitivity rule in one branch of the weak-order split.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_plus
  Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open Values (Data carry closedMap bind room fit num succMap rel relMap renRel)
open Unpair (before plusMap prodMap splitAt left right)
open Commutative (Facts)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z w a b i j t u v k : Fin n} {R : HF.Formula 3}

open AddAdvance (successorTest)
open Commutative (transfer firstSum)
open Unpair.LeftProof (sameAdd sameMul)

private theorem strictStep (F : Facts Γ) (nw : Pf Γ (number w) 512)
    (nz : Pf Γ (number z) 512) (a : Pf Γ (before u w) 1024) (b : Pf Γ (.mem w z) 0) :
    Pf Γ (before u z) 65600 := by
  let p := HF.Formula.mem u w
  let q := HF.Formula.eq u w
  have h := F.map (Force.addContext Γ p)
  have c := Difference.trans (x:=u) h.data h.difference (extra p nw) (extra p nz)
    (get List.mem_cons_self) (extra p (pad b (by decide)))
  have E := F.data.basis.env.push q
  have t : Pf (q :: Γ) q 0 := get List.mem_cons_self
  have l := ap (E.mem (E.symm t) (E.refl z)) (extra q b)
  exact pad (splitAt a (left (q:=.eq u z) c (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (left (q:=.eq u z) l (of_decide_eq_true rfl) (of_decide_eq_true rfl))
    (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

theorem chain (F : Facts Γ) (nw : Pf Γ (number w) 512)
    (nz : Pf Γ (number z) 512) (a : Pf Γ (before u w) 1024) (b : Pf Γ (before w z) 22150) :
    Pf Γ (before u z) 66000 := by
  let p := HF.Formula.mem w z
  let q := HF.Formula.eq w z
  have l := strictStep (F.map (Force.addContext Γ p)) (extra p nw) (extra p nz)
    (extra p a) (get List.mem_cons_self)
  have r := transfer (F.data.basis.env.push q) (extra q a)
    (show Pf (q :: Γ) q 0 from get List.mem_cons_self)
  exact pad (splitAt b l r (of_decide_eq_true rfl) (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

private theorem sumFinish (F : Facts Γ) (s : Pf Γ (successor i k) 24)
    (r : Pf Γ (plus x k v) 48) (g : Pf Γ (plus x i w) 24)
    (p : Pf Γ (before u w) 1024) (t : Pf Γ (successor w z) 24) :
    Pf Γ (before u v) 23000 := by
  have a := ap (successorTest (pad t (by decide)) u).2 p
  have b := Unpair.advanceSum F.data (pad g (by decide)) s t
  have e := sameAdd F.data F.compare (pad b (by decide)) r
  have l := left (q:=.eq u z) a (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact pad (transfer F.data.basis.env l e) (by decide)

theorem sumStep (F : Facts Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i k) 24)
    (h : Pf Γ (point x i) 51) (le : Pf Γ (before j i) 512)
    (l : Pf Γ (plus x j u) 48) (r : Pf Γ (plus x k v) 48) :
    Pf Γ (before u v) 23096 := by
  have g := F.data.sum nx (index h)
  refine Values.pick (p:=before u v) (e:=23048) Values.addSize g (of_decide_eq_true rfl) ?_
  intro m Δ f e w nw old
  have p := applyAt (pointCarry e h) (j:=f j) (carry e le) (f u) w
  have old' : Pf Δ (plus (f x) (f i) w) 24 := old
  have a := sumAt p (plusMap e l) (pad old' (by decide))
  refine Values.pickSucc (p:=before (f u) (f v)) (e:=23000) (F.map e).data
    (pad nw (by decide)) (of_decide_eq_true rfl) ?_
  intro n Θ g b z _ t
  exact sumFinish (u:=g (f u)) ((F.map e).map b) (succMap b (succMap e s))
    (plusMap b (plusMap e r)) (plusMap b (x:=f x) (y:=f i) (z:=w) old')
    (pad (carry b a) (by decide)) t

private theorem productNext (A : Data Γ) (g : Pf Γ (prodF x i w) 24)
    (s : Pf Γ (successor i k) 24) (p : Pf Γ (plus w x z) 24) :
    Pf Γ (prodF x k z) 1696 := by
  let a := MulAdvance.product x i w
  let b := AddAdvance.graph w x z
  have h := MulAdvance.nextProduct (x:=x) (y:=i) (c:=w) (v:=k) (w:=z)
    ((A.basis.push a).push b) (get (.tail _ List.mem_cons_self))
    (extra _ (extra _ s)) (get List.mem_cons_self)
  exact (h.inlineProof (extra _ p)).inlineProof g

private theorem productFinish (F : Facts Γ) (s : Pf Γ (successor i k) 24)
    (r : Pf Γ (prodF x k v) 48) (g : Pf Γ (prodF x i w) 24)
    (p : Pf Γ (before u w) 1024) (t : Pf Γ (plus w x z) 24) :
    Pf Γ (before u v) 67000 := by
  have a := firstSum F.data F.compare F.difference (pad t (by decide))
  have b := chain F (Commutative.mulNumber g) (pad (Unpair.plusNumber t) (by decide)) p a
  let q := prodF x k z
  have H := F.map (Force.addContext Γ q)
  have e := sameMul (u:=z) H.data H.compare (get List.mem_cons_self) (extra q r)
  have h := e.inlineProof (productNext F.data g s t)
  exact pad (transfer F.data.basis.env b h) (by decide)

theorem productStep (F : Facts Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i k) 24)
    (h : Pf Γ (point x i) 51) (le : Pf Γ (before j i) 512)
    (l : Pf Γ (prodF x j u) 48) (r : Pf Γ (prodF x k v) 48) :
    Pf Γ (before u v) 67096 := by
  have g := F.data.mulAt nx (index h)
  refine Values.pick (p:=before u v) (e:=67048) Values.mulSize g (of_decide_eq_true rfl) ?_
  intro m Δ f e w nw old
  have p := applyAt (pointCarry e h) (j:=f j) (carry e le) (f u) w
  have old' : Pf Δ (prodF (f x) (f i) w) 24 := old
  have a := productAt p (prodMap e l) (pad old' (by decide))
  have b := (F.map e).data.sum (pad nw (by decide)) (num e nx)
  refine Values.pick (p:=before (f u) (f v)) (e:=67000) Values.addSize b
    (of_decide_eq_true rfl) ?_
  intro n Θ g c z _ t
  have t' : Pf Θ (plus (g w) (g (f x)) z) 24 := t
  exact productFinish (u:=g (f u)) ((F.map e).map c) (succMap c (succMap e s))
    (prodMap c (prodMap e r)) (prodMap c (x:=f x) (y:=f i) (z:=w) old')
    (pad (carry c a) (by decide)) t'

/-! ## Simultaneous induction and guarded universal closure -/

private theorem below (F : Facts Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i k) 24)
    (h : Pf Γ (point x i) 51) (m : Pf Γ (.mem j k) 0) (u v : Fin n) :
    Pf Γ (both x k j u v) 68028 := by
  have le : Pf Γ (before j i) 512 :=
    pad (ap (AddAdvance.successorTest (pad s (by decide)) j).1 m) (by decide)
  refine pairRules (d:=68000) ?_ ?_
  · have b := underTwo Γ (plus x j u) (plus x k v)
    exact pad (sumStep (x:=x) (i:=i) (k:=k) (u:=u) (v:=v) (j:=j)
      (F.map b) (num b nx) (succMap b s) (pointCarry b h) (carry b le)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)) (by decide)
  · have b := underTwo Γ (prodF x j u) (prodF x k v)
    exact pad (productStep (x:=x) (i:=i) (k:=k) (u:=u) (v:=v) (j:=j)
      (F.map b) (num b nx) (succMap b s) (pointCarry b h) (carry b le)
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)) (by decide)

theorem stepAt (F : Facts Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i k) 24)
    (h : Pf Γ (point x i) 51) (b : Pf Γ (before j k) 0) (u v : Fin n) :
    Pf Γ (both x k j u v) 68052 := by
  let p := HF.Formula.mem j k
  let q := HF.Formula.eq j k
  have a := below (j:=j) (F.map (Force.addContext Γ p)) (extra p nx) (extra p s)
    (extra p h) (get List.mem_cons_self) u v
  have r := equal (j:=j) (i:=k) (F.map (Force.addContext Γ q)) x u v (get List.mem_cons_self)
  exact splitAt b a r (of_decide_eq_true rfl) (of_decide_eq_true rfl) (by rw [bothDepth]; decide)

theorem step (F : Facts Γ) (nx : Pf Γ (number x) 512) (s : Pf Γ (successor i k) 24)
    (h : Pf Γ (point x i) 51) : Pf Γ (point x k) 68090 := by
  have e := into Γ k
  have a : Pf Γ (rows x k) (68052+14) :=
    allRows (stepAt (F.map e) (num e nx) (succMap e s) (pointCarry e h) (j:=2)
      (get List.mem_cons_self) 1 0)
  have n := AddAdvance.isSuccNumber F.data.basis.env (index h) s
  exact n.andI a (show price (point x k) ≤ K by rw [price,pointDepth]; decide)

theorem induct (F : Facts Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512) :
    Pf Γ (point x i) (2^18+696) := by
  have c : Values.Cases Γ (point 1 0) x (2^18) := by
    refine ⟨by rw [pointDepth]; decide,?_,?_⟩
    · intro m Δ f t j h
      rw [testAt]
      exact pad (start (F.map t) (f x) h) (by decide)
    intro m Δ f t i j s h
    rw [testAt] at h ⊢
    exact pad (step (F.map t) (num t nx) s h) (by decide)
  rw [← testAt]
  exact c.induct F.data.seed I ni

theorem sum (F : Facts Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512)
    (le : Pf Γ (before j i) 48) (a : Pf Γ (plus x j u) 48) (b : Pf Γ (plus x i v) 48) :
    Pf Γ (before u v) (2^19) :=
  pad (sumAt (applyAt (induct F I nx ni) le u v) a b) (by decide)

theorem product (F : Facts Γ) (I : Ind Γ) (nx : Pf Γ (number x) 512) (ni : Pf Γ (number i) 512)
    (le : Pf Γ (before j i) 48) (a : Pf Γ (prodF x j u) 48) (b : Pf Γ (prodF x i v) 48) :
    Pf Γ (before u v) (2^19) :=
  pad (productAt (applyAt (induct F I nx ni) le u v) a b) (by decide)

theorem add (F : Facts Γ) (I : Ind Γ) (le : Pf Γ (before j i) 48)
    (a : Pf Γ (plus x j u) 48) (b : Pf Γ (plus x i v) 48) :
    Pf Γ (before u v) (2^19) :=
  sum F I (Difference.guards b).1 (Difference.guards b).2 le a b

theorem mul (F : Facts Γ) (I : Ind Γ) (le : Pf Γ (before j i) 48)
    (a : Pf Γ (prodF x j u) 48) (b : Pf Γ (prodF x i v) 48) :
    Pf Γ (before u v) (2^19) := by
  have m : Pf Γ (MulAdvance.product x i v) 48 := b
  have r : price (MulAdvance.product x i v) ≤ K := by rw [price,MulAdvance.productDepth]; decide
  have t := (m.right r).left
    (by simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth]; decide)
  exact product F I (pad (m.left r) (by decide)) (pad t (by decide)) le a b

/-- Both arithmetic comparisons under two numerical guards. -/
def statement : HF.Formula 0 :=
  .all (.imp (number 0) (.all (.imp (number 0) (point 1 0))))

theorem statementDepth : depth statement = 145 := by
  simp only [statement,depth,AddAdvance.numDepth,pointDepth]
  rfl

theorem closed (F : Facts Γ) (I : Ind Γ) :
    Pf Γ (Order.closed n statement) (2^18+708) := by
  let p := number (0 : Fin (n+1))
  let q := number (0 : Fin (n+2))
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  have a := bind Γ p
  have b := bind Δ q
  have nx : Pf Δ (number 0) 512 := get List.mem_cons_self
  have ni : Pf Θ (number 0) 512 := get List.mem_cons_self
  have h := induct ((F.map a).map b) (closedMap b (closedMap a I)) (num b nx) ni
  rw [Order.closed,statement,rename,rename,Line.rename_number,rename,rename,
    Line.rename_number,pointMap]
  apply h.impI.allI.impI.allI.enlarge _ le_rfl
  simp only [p,q,price,depth,pointDepth,AddAdvance.numDepth]
  decide

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Monotone
end
