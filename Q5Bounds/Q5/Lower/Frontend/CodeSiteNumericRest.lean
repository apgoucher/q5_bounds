import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveProofRows

/-! # The six remaining laws of the numerical answer table

Each guard describes a numeral or the output of one arithmetic pairing.
The caller supplies a single representative of each literal in a code tree.
All rows share W, the sole free parameter of the resulting formula.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth depth_and depth_ex)
open Source.Forcing.Arithmetic.Test (pairF numeralF)
open Source.Forcing.Arithmetic (prodF)
open Row.Propositional (law)
open private DecoderArithmetic.Unpair.plusDepth DecoderArithmetic.Unpair.prodDepth
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n : Nat}

inductive Guard (n : Nat) where
  | lit (i : Fin n) (j : Fin 11)
  | pair (x y z : Fin n)

def Guard.test : Guard n → HF.Formula n
  | .lit i j => numeralF i j.val
  | .pair x y z => pairF x y z

theorem Guard.size (g : Guard n) : depth g.test ≤ 148 := by
  cases g with
  | lit i j =>
    have h := Row.Rejection.Probe.literalSizeAll i j.val
    rw [test]
    omega
  | pair x y z => rw [test,Row.MP.Tag.size]; decide

def guard (gs : List (Guard n)) (p : HF.Formula n) :=
  gs.foldr (fun g q => g.test.imp q) p

theorem guardSize (gs : List (Guard n)) {p : HF.Formula n} (h : depth p ≤ 228) :
    depth (guard gs p) ≤ 228 + gs.length := by
  induction gs with
  | nil => exact h
  | cons a l ih =>
    change depth (a.test.imp (guard l p)) ≤ _
    rw [depth,List.length_cons]
    have := a.size
    omega

inductive Kind where
  | add | mul | eq | lt

def Kind.relation (k : Kind) (b u v o : Fin n) : HF.Formula n :=
  match k with
  | .add => plus u v b
  | .mul => prodF u v b
  | .eq => law (.eq b o) (.eq u v)
  | .lt => law (.eq b o) (.mem u v)

theorem Kind.relationSize (k : Kind) (b u v o : Fin n) :
    depth (k.relation b u v o) ≤ 129 := by
  cases k with
  | add => rw [relation,DecoderArithmetic.Unpair.plusDepth]; decide
  | mul => rw [relation,DecoderArithmetic.Unpair.prodDepth]
  | eq | lt => exact of_decide_eq_true rfl

def Kind.second (k : Kind) (W y s b u o : Fin n) :=
  ex (andF (entryF 0 W.succ y.succ s.succ 0) (k.relation b.succ u.succ 0 o.succ))

def Kind.two (k : Kind) (W x y s b o : Fin n) :=
  ex (andF (entryF 0 W.succ x.succ s.succ 0)
    (k.second W.succ y.succ s.succ b.succ 0 o.succ))

theorem Kind.secondSize (k : Kind) (W y s b u o : Fin n) :
    depth (k.second W y s b u o) ≤ 196 := by
  have h := entrySize (k:=0) (by decide) W.succ y.succ s.succ 0
  have z := k.relationSize b.succ u.succ 0 o.succ
  rw [second,depth_ex,depth_and]
  omega

theorem Kind.twoSize (k : Kind) (W x y s b o : Fin n) :
    depth (k.two W x y s b o) ≤ 202 := by
  have h := entrySize (k:=0) (by decide) W.succ x.succ s.succ 0
  have z := k.secondSize W.succ y.succ s.succ b.succ 0 o.succ
  rw [two,depth_ex,depth_and]
  omega

def child (W y a i e : Fin n) :=
  ex (andF (pairF i.succ a.succ 0) (entryF 1 W.succ y.succ 0 e.succ))

def children (every : Bool) (W y a u e : Fin n) : HF.Formula n :=
  if every then
    .all (.imp (number 0) (.imp (.mem 0 u.succ) (child W.succ y.succ a.succ 0 e.succ)))
  else
    ex (andF (number 0) (andF (.mem 0 u.succ) (child W.succ y.succ a.succ 0 e.succ)))

def signs (every : Bool) (W y a b z o u : Fin n) :=
  andF ((HF.Formula.eq b o).imp (children every W y a u o))
    (((HF.Formula.eq b o).imp .bot).imp (children (!every) W y a u z))

def bindResult (every : Bool) (W x y a b z o : Fin n) :=
  let f := fun i : Fin n => i.succ.succ.succ
  ex (ex (ex (andF (pairF (f z) (f a) 2) (andF (pairF (f z) 2 1)
    (andF (entryF 0 (f W) (f x) 1 0) (signs every (f W) (f y) (f a) (f b) (f z) (f o) 0))))))

theorem childSize (W y a i e : Fin n) : depth (child W y a i e) ≤ 196 := by
  have h := entrySize (k:=1) (by decide) W.succ y.succ 0 e.succ
  rw [child,depth_ex,depth_and,Row.MP.Tag.size]
  omega

theorem childrenSize (every : Bool) (W y a u e : Fin n) :
    depth (children every W y a u e) ≤ 205 := by
  have h := childSize W.succ y.succ a.succ 0 e.succ
  have t : depth (number (0 : Fin (n+1))) = 19 := rfl
  unfold children
  split
  · rw [depth,depth,t,depth,depth]; omega
  · rw [depth_ex,depth_and,t,depth_and,depth]; omega

theorem signsSize (every : Bool) (W y a b z o u : Fin n) :
    depth (signs every W y a b z o u) ≤ 209 := by
  have h := childrenSize every W y a u o
  have g := childrenSize (!every) W y a u z
  rw [signs,depth_and,depth,depth,depth,depth,depth,depth]
  omega

theorem bindSize (every : Bool) (W x y a b z o : Fin n) :
    depth (bindResult every W x y a b z o) ≤ 227 := by
  let f := fun i : Fin n => i.succ.succ.succ
  have h := entrySize (k:=0) (by decide) (f W) (f x) 1 0
  have g := signsSize every (f W) (f y) (f a) (f b) (f z) (f o) 0
  simp only [bindResult,depth_ex,depth_and,Row.MP.Tag.size]
  unfold f at h g
  omega

/-- Pair nodes are listed in postorder. The sort component of the equality
and of the quantifier in the order test is always zero. -/
def orderTree (x y z o two three ten h i j k l m p q r s t u v : Fin n) : List (Guard n) :=
  [.pair z z h, .pair h z i, .pair o i j, .pair two j k,
   .pair k z l, .pair x l m, .pair two m p, .pair two p q,
   .pair q y r, .pair z r s, .pair three s t, .pair z t u, .pair ten u v]

def addBody : HF.Formula 11 :=
  guard [.lit 5 0, .lit 4 2, .pair 8 5 3, .pair 9 3 2, .pair 4 2 1, .pair 4 1 0]
    ((entryF 0 10 0 7 6).imp (Kind.add.two 10 9 8 7 6 5))

def mulBody : HF.Formula 12 :=
  guard [.lit 6 0, .lit 5 2, .lit 4 3, .pair 9 6 3, .pair 10 3 2, .pair 4 2 1, .pair 5 1 0]
    ((entryF 0 11 0 8 7).imp (Kind.mul.two 11 10 9 8 7 6))

def eqBody : HF.Formula 11 :=
  guard [.lit 5 0, .lit 4 1, .lit 3 3, .pair 9 8 2, .pair 5 2 1, .pair 3 1 0]
    ((entryF 1 10 0 7 6).imp (Kind.eq.two 10 9 8 7 6 4))

def ltBody : HF.Formula 24 :=
  guard ([.lit 18 0, .lit 17 1, .lit 16 2, .lit 15 3, .lit 14 10] ++
    orderTree 22 21 18 17 16 15 14 13 12 11 10 9 8 7 6 5 4 3 2 1 ++ [.pair 18 20 0])
    ((entryF 1 23 1 20 19).imp (Kind.lt.two 23 22 21 0 19 17))

def someBody : HF.Formula 29 :=
  guard ([.lit 23 0, .lit 22 1, .lit 21 2, .lit 20 3, .lit 19 5, .lit 18 10, .pair 23 22 17] ++
    orderTree 17 27 23 22 21 20 18 16 15 14 13 12 11 10 9 8 7 6 5 4 ++
    [.pair 4 26 3, .pair 19 3 2, .pair 23 2 1, .pair 18 1 0])
    ((entryF 1 28 0 25 24).imp (bindResult false 28 27 26 25 24 23 22))

def allBody : HF.Formula 30 :=
  guard ([.lit 24 0, .lit 23 1, .lit 22 2, .lit 21 3, .lit 20 7, .lit 19 9, .lit 18 10,
    .pair 24 23 17] ++ orderTree 17 28 24 23 22 21 18 16 15 14 13 12 11 10 9 8 7 6 5 4 ++
    [.pair 4 27 3, .pair 20 3 2, .pair 24 2 1, .pair 19 1 0])
    ((entryF 1 29 0 26 25).imp (bindResult true 29 28 27 26 25 24 23))

def addLaw := universals 1 10 addBody
def mulLaw := universals 1 11 mulBody
def eqLaw := universals 1 10 eqBody
def ltLaw := universals 1 23 ltBody
def someLaw := universals 1 28 someBody
def allLaw := universals 1 29 allBody

def laws : List (HF.Formula 1) := [addLaw,mulLaw,eqLaw,ltLaw,someLaw,allLaw]
def rest := bundle laws (.imp .bot .bot)

private theorem sized {k m : Nat} (g : List (Guard (1+m))) (W c a b : Fin (1+m))
    (r : HF.Formula (1+m)) (hk : k ≤ 1) (sm : depth r ≤ 227) (count : g.length + m ≤ 54) :
    depth (universals 1 m (guard g ((entryF k W c a b).imp r))) ≤ 282 := by
  have h := entrySize hk W c a b
  have q := guardSize g (p:=(entryF k W c a b).imp r) (by rw [depth];omega)
  rw [universalsDepth]
  omega

theorem addSize : depth addLaw ≤ 282 :=
  sized (k:=0) (m:=10) _ _ _ _ _ _ (by decide) ((Kind.add.twoSize ..).trans (by decide)) (by decide)
theorem mulSize : depth mulLaw ≤ 282 :=
  sized (k:=0) (m:=11) _ _ _ _ _ _ (by decide) ((Kind.mul.twoSize ..).trans (by decide)) (by decide)
theorem eqSize : depth eqLaw ≤ 282 :=
  sized (k:=1) (m:=10) _ _ _ _ _ _ (by decide) ((Kind.eq.twoSize ..).trans (by decide)) (by decide)
theorem ltSize : depth ltLaw ≤ 282 :=
  sized (k:=1) (m:=23) _ _ _ _ _ _ (by decide) ((Kind.lt.twoSize ..).trans (by decide)) (by decide)
theorem someSize : depth someLaw ≤ 282 :=
  sized (k:=1) (m:=28) _ _ _ _ _ _ (by decide) (bindSize ..) (by decide)
theorem allSize : depth allLaw ≤ 282 :=
  sized (k:=1) (m:=29) _ _ _ _ _ _ (by decide) (bindSize ..) (by decide)

theorem small : depth rest ≤ 300 := by
  have each : ∀ p ∈ laws, depth p ≤ 282 := by
    intro p h
    simp only [laws,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl
    · exact addSize
    · exact mulSize
    · exact eqSize
    · exact ltSize
    · exact someSize
    · exact allSize
  exact (bundleSize each (last:=(show depth (HF.Formula.imp (.bot : HF.Formula 1) .bot) ≤ 282 from
    of_decide_eq_true rfl))).trans (by decide)

theorem clause {p : HF.Formula 1} (h : p ∈ laws) : Clause (combined rest) p := by
  have e : bundle (rows ++ laws) (.imp .bot .bot) = bundle rows rest := by
    rw [bundle,List.foldr_append]
    rfl
  have k : depth (bundle (rows ++ laws) (.imp .bot .bot)) ≤ 996 := by
    rw [e]
    exact rowsSize (small.trans (by decide))
  intro n Γ W v
  unfold combined at v
  rw [← e] at v
  exact registered k (by decide) (List.mem_append_right _ h) v

end Q5Bounds.Frontend.SetProof.Prepared.Comparison.Root.Proof.Rest
end
