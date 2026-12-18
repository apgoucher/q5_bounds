import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrierRow
import Q5Bounds.Q5.Lower.Frontend.CodePermutationCarrier
import Q5Bounds.Q5.Lower.Frontend.CodeComposeFire
import Q5Bounds.Q5.Lower.Frontend.CodeJointReverseRows

/-! # Transferring a consistency test at one coordinate

Choose one inverse test witness in the old history. For each new
index j choose its partner i, retaining both orientations of the
swap. Two firings of the new left endpoint at j give two firings
of the old left endpoint at i, hence equal values. A firing of the
new right endpoint at j gives one at i for the old right endpoint.
The old comparison gives a firing on the old left endpoint. Move
this last firing forward with the reversed swap.

This argument uses the very same earlier history on both sides and
the same inverse index for all the values tested at j.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get pad ap carry comp T)
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open GraphKit.Orders (stepF coordinateF dep_step dep_fire dep_con dep_triple)
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)
open Order.Compose (Hit Goal done test depthTest renTest renCons renFire small up)
open Q5Bounds.Choice.SetForcing.Term (consistentF hasF rowF)
open Q5Bounds.Choice.SetForcing.Certificate (tripleF)
open private Q5Bounds.Choice.SetForcing.Term.fireF from Q5Bounds.Choice.TermTest
local notation "fires" => Q5Bounds.Choice.SetForcing.Term.fireF
open private Line.rename_and Line.rename_comp Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {b F M S g x x' y y' t r r' i j u a a' : Fin n}
    {Q : HF.Formula n}

/-- Comparison transport at the earlier stage, in the current history. -/
def Earlier (Γ : List (HF.Formula n)) (F g t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x x' y y', Pf Δ (entry (f F) x x') 512 → Pf Δ (entry (f F) y y') 512 →
      Pf Δ (tripleF (f g) (f t) x y) 24 → Pf Δ (tripleF (f g) (f t) x' y') (26*T)

/-- The same chosen index is used for both endpoints of the comparison. -/
def Fire (Γ : List (HF.Formula n)) (F S g t : Fin n) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ x x' r r' i j u, Pf Δ (entry (f F) x x') 512 → Pf Δ (entry (f F) r r') 512 →
      Pf Δ (swap (f S) (f t) i j) (2^200) → Pf Δ (fires (f g) x (f t) r i u) 0 →
      Pf Δ (fires (f g) x' (f t) r' j u) (28*T)

theorem Fire.map (z : Fire Γ F S g t) (c : Force.extend f Γ Δ) :
    Fire Δ (f F) (f S) (f g) (f t) := by
  intro k Λ σ i
  exact z (comp c i)

def point (g x y t r i u : Fin n) :=
  andF ((fires g x t r i u).imp
    (.all ((fires g.succ x.succ t.succ r.succ i.succ 0).imp (.eq u.succ 0))))
    ((fires g y t r i u).imp (fires g x t r i u))

theorem pointSmall (g x y t r i u : Fin n) : depth (point g x y t r i u) ≤ 430 := by
  have h := dep_fire g x t r i u
  have k := dep_fire g y t r i u
  have l := dep_fire g.succ x.succ t.succ r.succ i.succ 0
  simp only [point,depth_and,depth]
  omega

private theorem pointAt (h : Pf Γ (consistentF g x y t r) 104) (i u : Fin n) :
    Hit Γ (point g x y t r i u) 108 := by
  have z := (Hit.mk h (Order.Compose.small (dep_con ..))).atSlot i
  rw [rename] at z
  have w := z.atSlot u
  simp only [Line.rename_and,rename,renFire] at w
  exact w

theorem backEntry (h : Pf Γ (Reverse.symmetric F) 0) (e : Pf Γ (entry F x x') d)
    (s : d ≤ 500 := by decide) : Pf Γ (entry F x' x) 512 := by
  have sz : price (Reverse.symmetric F) ≤ K := by
    simp only [price,Reverse.symmetric,Reverse.reverseAt,depth,entryDepth]; decide
  have u : Pf Γ (Reverse.reverseAt F x) 2 :=
    (h.allE x).enlarge (max_le le_rfl sz) le_rfl
  exact pad (Reverse.reverseUse u e) (by omega)

private theorem liftPoint (s : Swaps Γ S) (back : Pf Γ (Reverse.symmetric F) 0)
    (move : Fire Γ F S g t) (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (v : Pf Γ (entry F r' r) 24)
    (h : Pf Γ (consistentF g x y t r) 104) (swapJI : Pf Γ (swap S t j i) 0)
    (u : Fin n) : Pf Γ (point g x' y' t r' j u) (28*T+48) := by
  have a := pointAt h i u
  have left := backEntry back l
  have right := backEntry back k
  have vr := backEntry back v
  have ij := s.reverse (τ:=t) (i:=j) (j:=i) (pad swapJI (by decide))
  have ji := pad swapJI (show 0 ≤ 2^200 by decide)
  let A := fires g x' t r' j u
  let B := fires g.succ x'.succ t.succ r'.succ j.succ 0
  let C := fires g y' t r' j u
  let D := fires g x t r i u
  have z := plusHyp Γ A
  have q := comp z (Order.added B (A :: Γ))
  have first := move z x' x r' r j i u (extra A left) (pad (extra A v) (by decide))
    (extra A ji) (get List.mem_cons_self)
  have second := move q x'.succ x.succ r'.succ r.succ j.succ i.succ 0
    (carry q left) (pad (carry q v) (by decide)) (carry q ji) (get List.mem_cons_self)
  have eq := ((((a.left.under A).ap first).fresh.under B).ap second)
  have old := move (plusHyp Γ C) y' y r' r j i u (extra C right)
    (pad (extra C v) (by decide)) (extra C ji) (get List.mem_cons_self)
  have src := (a.right.under C).ap old
  have target := move (comp (plusHyp Γ C) (plusHyp (C :: Γ) D)) x x' r r' i j u
    (pad (extra D (extra C l)) (by decide)) (extra D (extra C vr))
    (extra D (extra C ij)) (get List.mem_cons_self)
  have result := cite src.pf (src.size.trans (by decide))
    ((dep_fire ..).trans (by decide)) target
  exact pad (((done eq.pf).imp.all.imp.leftRight (done result).imp) (pointSmall ..))
    (by decide)

private theorem movePoint (s : Swaps Γ S) (back : Pf Γ (Reverse.symmetric F) 0)
    (move : Fire Γ F S g t) (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (v : Pf Γ (entry F r' r) 24)
    (h : Pf Γ (consistentF g x y t r) 104) (j u : Fin n) :
    Pf Γ (point g x' y' t r' j u) (28*T+96) := by
  refine openAt (Q:=point g x' y' t r' j u) (e:=28*T+48) (s.total t j)
    ((Switch.swapSmall ..).trans (by decide)) ((pointSmall ..).trans (by decide)) ?_
  intro Θ c i
  have old := carry c h
  rw [renCons] at old
  simp only [point,Line.rename_and,rename,renFire]
  exact liftPoint (F:=F.succ) (s.map c) (carry c back) (Fire.map move c)
    (x:=x.succ) (x':=x'.succ) (y:=y.succ) (y':=y'.succ) (r':=r'.succ) (r:=r.succ)
    (carry c l) (carry c k) (carry c v) old (j:=j.succ) (i:=0) i u.succ

theorem liftCons (s : Swaps Γ S) (back : Pf Γ (Reverse.symmetric F) 0)
    (move : Fire Γ F S g t) (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (v : Pf Γ (entry F r' r) 24) (h : Pf Γ (consistentF g x y t r) 104) :
    Pf Γ (consistentF g x' y' t r') (28*T+104) := by
  have c := comp (up Γ) (up _)
  have old := carry c h
  rw [renCons] at old
  have z := movePoint (F:=F.succ.succ) (s.map c) (carry c back) (Fire.map move c)
    (x:=x.succ.succ) (x':=x'.succ.succ) (y:=y.succ.succ) (y':=y'.succ.succ)
    (r':=r'.succ.succ) (r:=r.succ.succ) (carry c l) (carry c k) (carry c v) old 1 0
  exact (done z).all.all (Order.Compose.small (dep_con ..))
/-! # Firing the mapped row

A firing supplies an earlier comparison and a row. Open the match
of that row in the output. Its index agrees with the chosen swap by
functionality, and its guard is an image of the original guard. The
comparison at t therefore moves by the earlier-stage hypothesis.
-/

theorem Earlier.map (z : Earlier Γ F g t) (c : Force.extend f Γ Δ) :
    Earlier Δ (f F) (f g) (f t) := by
  intro k Λ σ i
  exact z (comp c i)

variable {w v : Fin n}

private theorem fireIntro (m : Pf Γ (.mem v x) 0) (h : Pf Γ (rowF v t i u a) 0)
    (r0 : Pf Γ (tripleF g t r a) (26*T)) : Pf Γ (fires g x t r i u) (26*T+36) := by
  have h₁ : Goal Γ (hasF x t i u a) 36 := by
    unfold hasF
    refine Goal.witness v (d:=24) ?_
    exact (done m).leftRight (done h)
  have w : Goal Γ (fires g x t r i u) (26*T+36) := by
    refine Goal.witness (P:=andF (hasF x.succ t.succ i.succ u.succ 0)
      (tripleF g.succ t.succ r.succ 0)) a (d:=26*T+24) ?_
    rw [Line.rename_and,Order.Compose.renHas,Order.Compose.renTriple]
    exact h₁.leftRight (done r0)
  exact w (Order.Compose.small (dep_fire ..))

private theorem adjusted (s : Swaps Γ S) (m : Pf Γ (.mem v x') 0)
    (h : Pf Γ (rowF v t w u a') 0)
    (j₀ : Pf Γ (swap S t i j) (2^200)) (w₀ : Pf Γ (swap S t i w) 0)
    (r0 : Pf Γ (tripleF g t r' a') (26*T)) : Pf Γ (fires g x' t r' j u) (26*T+12236) := by
  have eq : Pf Γ (.eq w j) (2^200+3) := by
    refine cite (Q:=.eq w j) (e:=2^200) j₀ (by rw [Switch.swapDepth]; decide) (of_decide_eq_true rfl) ?_
    exact (s.map (plusHyp Γ (swap S t i j))).unique (τ:=t) (i:=i) (j:=w) (k:=j)
      (pad (extra _ w₀) (by decide)) (get List.mem_cons_self)
  have k := fireIntro m h r0
  have z := changeFirst (e:=26*T+36) s.eq (fires (1 : Fin 6) 2 3 4 0 5)
    ((dep_fire ..).trans (by decide))
    (Fin.cases g (Fin.cases x' (SetArithmetic.three t r' u))) eq
  rw [renFire,renFire] at z
  exact z k

private theorem moveFiring (s : Swaps Γ S) (h : Pf Γ (graph .condition F M S) 0)
    (ih : Earlier Γ F g t) (l : Pf Γ (entry F x x') 512) (v : Pf Γ (entry F r r') 512)
    (sw : Pf Γ (swap S t i j) (2^200)) (p : Pf Γ (hasF x t i u a) 24)
    (o : Pf Γ (tripleF g t r a) 24) : Pf Γ (fires g x' t r' j u) (26*T+14000) := by
  have src := Hit.mk p (show depth (hasF x t i u a) ≤ 430 from by
    simp only [hasF,depth_ex,depth_and,depth,rowDepth]; decide)
  let A := andF (.mem 0 x.succ) (rowF 0 t.succ i.succ u.succ a.succ)
  have k := Order.added A Γ
  refine pad (src.elim (p:=fires g x' t r' j u) (e:=26*T+13236)
    ?_ (Order.Compose.small (dep_fire ..))) (by decide)
  rw [renFire]
  intro sz
  refine pad (byRow (Q:=fires g.succ x'.succ t.succ r'.succ j.succ u.succ) (s.eq.map k) (carryGraph k h) (q:=x.succ) (p:=x'.succ)
    (τ:=t.succ) (i:=i.succ) (y:=u.succ) (a:=a.succ) (w:=0)
    (carry k l) src.opened.left.pf src.opened.right.pf (sz.trans (by decide))
    (d:=26*T+12236) ?_) (by decide)
  intro m Δ f z y idx c my row swapI guard
  rw [renFire]
  have kz := comp k z
  have r1 := ih kz (f r.succ) (f r'.succ) (f a.succ) c (carry kz v)
    (pad guard (by decide)) (carry kz o)
  exact adjusted (s.map kz) my row (i:=f i.succ) (w:=idx) (j:=f j.succ) (carry kz sw) swapI r1

theorem fire (s : Swaps Γ S) (h : Pf Γ (graph .condition F M S) 0)
    (ih : Earlier Γ F g t) : Fire Γ F S g t := by
  intro m Δ f c x x' r r' i j u l v sw o
  let A := andF (hasF x.succ (f t).succ i.succ u.succ 0)
    (tripleF (f g).succ (f t).succ r.succ 0)
  have z := Order.added A Δ
  have k := comp c z
  have p := Hit.mk o (Order.Compose.small (dep_fire ..))
  refine pad (p.elim (p:=fires (f g) x' (f t) r' j u) (e:=26*T+14000)
    ?_ (Order.Compose.small (dep_fire ..))) (by decide)
  rw [renFire]
  exact done (moveFiring (s.map k) (carryGraph k h) (Earlier.map ih k)
    (x:=x.succ) (x':=x'.succ) (r:=r.succ) (r':=r'.succ)
    (i:=i.succ) (j:=j.succ) (u:=u.succ) (a:=0)
    (carry z l) (carry z v) (carry z sw) p.opened.left.pf p.opened.right.pf)

def pullTest (g F x t r' : Fin n) :=
  ex (andF (entry F.succ r'.succ 0) (test g.succ x.succ t.succ 0))

theorem pullSize (g F x t r' : Fin n) : depth (pullTest g F x t r') ≤ 90 := by
  have h := depthTest g.succ x.succ t.succ 0
  simp only [pullTest,depth_ex,depth_and,entryDepth]
  omega

theorem renPull (f : Fin n → Fin m) : rename f (pullTest g F x t r') =
    pullTest (f g) (f F) (f x) (f t) (f r') := by
  simp only [pullTest,Line.rename_ex,Line.rename_and,Decide.Graph.entryEq,renTest]
  rfl

theorem orderRecord (h : Pf Γ (Order.record g b x y) 0) :
    Hit Γ (andF (Order.history g b) (stepF g b x y)) 0 := by
  have u := Order.Compose.histDepth g b
  have v := dep_step g b x y
  exact ⟨h,by rw [depth_and]; omega⟩

theorem consistent (s : Swaps Γ S) (back : Pf Γ (Reverse.symmetric F) 0)
    (h : Pf Γ (graph .condition F M S) 0) (ih : Earlier Γ F g t)
    (orig : Pf Γ (Order.record g b x y) 0)
    (l : Pf Γ (entry F x x') 0) (k : Pf Γ (entry F y y') 0)
    (m : Pf Γ (.mem t b) 0) (ct : Pf Γ (coordinateF t) 0)
    (r0 : Pf Γ (pullTest g F x t r') (29*T)) :
    Pf Γ (consistentF g x' y' t r') (30*T) := by
  let P := andF (entry F.succ r'.succ 0) (test g.succ x.succ t.succ 0)
  have z := Order.added P Γ
  have p : Hit Γ (ex P) (29*T) := ⟨r0,(pullSize ..).trans (by decide)⟩
  have st := Order.Compose.stepCarry z (orderRecord orig).right.pf
  have u := carry z ct
  rw [Order.Compose.renCoord] at u
  have prev := Order.Compose.evalAt st (carry z m) u p.opened.right.pf
  have b0 : Pf (P :: Γ.map (rename Fin.succ)) (Reverse.symmetric F.succ) 0 := carry z back
  have v := liftCons (s.map z) b0 (Fire.map (fire s h ih) z)
    (x:=x.succ) (x':=x'.succ) (y:=y.succ) (y':=y'.succ) (r':=r'.succ) (r:=0)
    (carry z l) (carry z k) p.opened.left.pf prev
  refine pad (p.elim (p:=consistentF g x' y' t r') (e:=28*T+104)
    ?_ (Order.Compose.small (dep_con ..))) (by decide)
  rw [renCons]
  exact done v

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Carrier
end
