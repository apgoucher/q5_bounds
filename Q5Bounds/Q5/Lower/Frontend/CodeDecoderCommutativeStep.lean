import Q5Bounds.Q5.Lower.Frontend.CodeDecoderCommutativeSetup

/-! # Zero equations and common outputs at a successor

At a successor index advance both graphs to the same proposed
result using the corresponding left successor law. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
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
    {x y z w a b i j t u v r s c : Fin n}
open private Unpair.plusDepth Unpair.prodDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Unpair (before plusMap plusNumber left right splitAt)

open Unpair (prodMap sumZero advanceSum)
open Unpair.LeftProof (Compare AddInd)
open Values (rel renRel relMap)

open private Unpair.LeftProof.initial from Q5Bounds.Q5.Lower.Frontend.CodeDecoderLeftStep

theorem productSeed (E : Env Γ) (nx : Pf Γ (number x) 512) (e : Pf Γ (empty i) 24) :
    Pf Γ (prodF x i i) 826 := Unpair.LeftProof.initial E (pad nx (by decide)) e

theorem moveAdd (E : Env Γ) (l : Pf Γ (.eq u v) 24000) (g : Pf Γ (plus x i u) d) :
    Pf Γ (plus x i v) (d+26000) := by
  let p := plus x i u
  have a := Unpair.LeftProof.moveOutput (i:=x) (j:=i) (E.push p) (extra p l)
    (get List.mem_cons_self)
  exact a.inlineProof g

theorem moveMul (E : Env Γ) (l : Pf Γ (.eq u v) 22002) (g : Pf Γ (prodF x i u) d) :
    Pf Γ (prodF x i v) (d+26000) := by
  let p := prodF x i u
  have a := Unpair.LeftProof.moveProduct (b:=x) (i:=i) (E.push p) (extra p l)
    (get List.mem_cons_self)
  exact a.inlineProof g

theorem initialZero (E : Env Γ) (nx : Pf Γ (number x) 512) (e : Pf Γ (empty i) 24) :
    Pf Γ (ifZero x i) 30124 := by
  let p := empty x
  have eq := (E.push p).emptyEq (x:=x) (get List.mem_cons_self) (extra p e)
  have a := moveAdd (E.push p) (pad eq (by decide))
    (extra p (sumZero E (pad nx (by decide)) e))
  have b := moveMul (E.push p) (pad ((E.push p).symm eq) (by decide))
    (extra p (productSeed E nx e))
  have h := a.andI b (by change price (zero x i) ≤ K;rw [price,zeroDepth];decide)
  apply h.impI.enlarge _ le_rfl
  change max K (price (ifZero x i)) ≤ K
  rw [price,ifZero,depth,AddAdvance.emptyDepth,zeroDepth]
  decide

private theorem plusNext (A : Data Γ) (h : Pf Γ (plus x i i) 124)
    (s : Pf Γ (successor i j) 24) : Pf Γ (plus x j j) 1444 := by
  let p := plus x i i
  have v := advanceSum (x:=x) (A.map (Force.addContext Γ p)) (get List.mem_cons_self)
    (extra p s) (extra p s)
  exact v.inlineProof h

private theorem timesNext (A : Data Γ) (h : Pf Γ (prodF x i x) 124)
    (s : Pf Γ (successor i j) 24) (g : Pf Γ (plus x x x) 4098) :
    Pf Γ (prodF x j x) 5918 := by
  let p := prodF x i x
  have v := Unpair.LeftProof.move (x:=x) (t:=x) (A.map (Force.addContext Γ p))
    (get List.mem_cons_self) (extra p s) (extra p g)
  exact v.inlineProof h

theorem stepZero (A : Data Γ) (nx : Pf Γ (number x) 512)
    (h : Pf Γ (ifZero x i) 99) (s : Pf Γ (successor i j) 24) :
    Pf Γ (ifZero x j) 5944 := by
  let p := empty x
  have k := Force.addContext Γ p
  have m : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have old := ap (extra p h) m
  have r : price (zero x i) ≤ K := by rw [price,zeroDepth];decide
  have g := sumZero (A.map k).basis.env (pad (extra p nx) (by decide)) (pad m (by decide))
  have a := plusNext (A.map k) (old.left r) (extra p s)
  have b := timesNext (A.map k) (old.right r) (extra p s) g
  have v := a.andI b (by change price (zero x j) ≤ K;rw [price,zeroDepth];decide)
  apply v.impI.enlarge _ le_rfl
  change max K (price (ifZero x j)) ≤ K
  rw [price,ifZero,depth,AddAdvance.emptyDepth,zeroDepth]
  decide

theorem emptyNumber (E : Env Γ) (h : Pf Γ (empty i) 24) : Pf Γ (number i) 184 :=
  ((E.push (empty i)).zero (get List.mem_cons_self)).inlineProof h

theorem stageZero (E : Env Γ) (h : Pf Γ (empty i) 24) : Pf Γ (stage i) 208 := by
  have b : Pf Γ (casesF i) 37 :=
    left h (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (emptyNumber E h).andI b (fit ((stageSize ..).trans (by decide)))

theorem stageNext (E : Env Γ) (h : Pf Γ (stage i) 75) (s : Pf Γ (successor i j) 24) :
    Pf Γ (stage j) 624 := by
  have ni := h.left (fit ((stageSize ..).trans (by decide)))
  have nj := AddAdvance.isSuccNumber E (pad ni (by decide)) s
  have v : Pf Γ (pred j) 135 :=
    Deriv.exI i (ni.andI s (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  have b : Pf Γ (casesF j) 137 :=
    right v (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact nj.andI b (fit ((stageSize ..).trans (by decide)))

variable {F : HF.Formula 3}

theorem emit (sm : depth F ≤ 140) (a : Pf Γ (rel F x i t) d) (b : Pf Γ (rel F i x t) d) :
    Pf Γ (both F x i) (d+36) := by
  have v : Build Γ (both F x i) K (d+36) := by
    apply Build.one (d:=d+24) t
    rw [Line.rename_and,renRel,renRel]
    exact fun h => ((done a).and (done b) h).enlarge le_rfl (by omega)
  exact v (fit (by rw [bothDepth]; omega))

theorem take (sm : depth F ≤ 140) (a : Pf Γ (both F x i) d) (s : depth p ≤ 200)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {t : Fin m}, Pf Δ (rel F (f x) (f i) t) 24 →
        Pf Δ (rel F (f i) (f x) t) 24 → Pf Δ (rename f p) e) :
    Pf Γ p (max d e+48) := by
  let v := andF (rel F x.succ i.succ 0) (rel F i.succ x.succ 0)
  have b : Pf (v :: Γ.map (rename Fin.succ)) v 0 := get List.mem_cons_self
  have t := bothDepth F x i
  change depth (ex v) = _ at t
  rw [depth_ex] at t
  have r : price v ≤ K := fit (by omega)
  exact a.exE (use (bind Γ v) (b.left r) (b.right r))
    (room (by change depth (both F x i) ≤ 4000; rw [bothDepth]; omega)) (room (s.trans (by decide)))

theorem addSize : depth symbols.add ≤ 140 := by rw [sumDepth]; decide
theorem mulSize : depth symbols.mul ≤ 140 := by rw [productDepth]; decide

theorem initialReady (E : Env Γ) (nx : Pf Γ (number x) 512) (e : Pf Γ (empty i) 24) :
    Pf Γ (ifReady x i) 4160 := by
  let p := starts x
  have h : Pf (p :: Γ) (starts x) 0 := get List.mem_cons_self
  have t := (h.allE i).enlarge (max_le le_rfl (show price (starts x) ≤ K by
    rw [price,startsDepth];decide)) le_rfl
  rw [rename,zeroMap] at t
  have q : Pf (p :: Γ) (zero i x) 25 := ap t (extra p e)
  have f : price (zero i x) ≤ K := by rw [price,zeroDepth];decide
  have l := emit (x:=x) (i:=i) (t:=x) (d:=4098) addSize
    (extra p (sumZero E (pad nx (by decide)) e)) (pad (q.left f) (by decide))
  have r := emit (x:=x) (i:=i) (t:=i) (d:=826) mulSize
    (extra p (productSeed E nx e)) (pad (q.right f) (by decide))
  have a := l.andI r (by change price (agree x i) ≤ K;rw [price,agreeDepth];decide)
  apply a.impI.enlarge _ le_rfl
  change max K (price (ifReady x i)) ≤ K
  rw [price,ifReady,depth,startsDepth,agreeDepth];decide

private theorem addNext (A : Data Γ) (C : Compare Γ) (I : AddInd Γ)
    (s : Pf Γ (successor i j) 24) (old : Pf Γ (both symbols.add x i) 124) :
    Pf Γ (both symbols.add x j) 26228 := by
  refine take (p:=both symbols.add x j) (e:=26180) addSize old
    (by rw [bothDepth,sumDepth]; decide) ?_
  intro m Δ f k t l r
  rw [bothMap]
  have nt := plusNumber (x:=f x) (y:=f i) (z:=t) l
  refine Values.pickSucc (p:=both symbols.add (f x) (f j)) (e:=26132) (A.map k)
    (pad nt (by decide)) (by rw [bothDepth,sumDepth]; decide) ?_
  intro u Θ g y v nv sv
  rw [bothMap]
  have b := Force.comp k y
  have w := succMap b s
  have l' : Pf Θ (plus (g (f x)) (g (f i)) (g t)) 24 := relMap y l
  have r' : Pf Θ (plus (g (f i)) (g (f x)) (g t)) 24 := relMap y r
  have a := advanceSum (A.map b) (pad l' (by decide)) w sv
  have c := Unpair.LeftProof.leftAddSmall (i:=g (f x)) (A.map b)
    (closedMap b C) (closedMap b I) w sv (pad r' (by decide))
  exact emit (x:=g (f x)) (i:=g (f j)) (t:=v) (d:=26096) addSize (pad a (by decide)) c

theorem mulNumber (p : Pf Γ (prodF x i z) 24) : Pf Γ (number z) 512 := by
  have h : Pf Γ (MulAdvance.product x i z) 24 := p
  have t := h.right (show price (MulAdvance.product x i z) ≤ K by rw [price,MulAdvance.productDepth];decide)
  have u := t.right (by simp only [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth];decide)
  exact pad (u.left (by rw [price,depth_and,AddAdvance.numDepth,MulAdvance.runDepth];decide)) (by decide)

private theorem mulNext (A : Data Γ) (L : Unpair.Left Γ) (nx : Pf Γ (number x) 512)
    (s : Pf Γ (successor i j) 24) (old : Pf Γ (both symbols.mul x i) 124) :
    Pf Γ (both symbols.mul x j) (2^218+145) := by
  refine pad (take (p:=both symbols.mul x j) (e:=2^218+97) mulSize old
    (by rw [bothDepth,productDepth];decide) ?_) (by decide)
  intro m Δ f k t l r
  rw [bothMap]
  have nt := mulNumber (x:=f x) (i:=f i) (z:=t) l
  have a := (A.map k).sum nt (num k nx)
  refine pad (Values.pick (p:=both symbols.mul (f x) (f j)) (e:=2^218+49)
    Values.addSize a (by rw [bothDepth,productDepth];decide) ?_) (by decide)
  intro u Θ g y v nv h
  rw [bothMap]
  have b := Force.comp k y
  have w := succMap b s
  have l' : Pf Θ (prodF (g (f x)) (g (f i)) (g t)) 24 := relMap y l
  have r' : Pf Θ (prodF (g (f i)) (g (f x)) (g t)) 24 := relMap y r
  have h' : Pf Θ (plus (g t) (g (f x)) v) 24 := h
  have u := Unpair.LeftProof.move (A.map b) (pad l' (by decide)) w h'
  have z := (L.map b).atRow (pad w (by decide)) (pad r' (by decide)) (pad h' (by decide))
  exact emit (x:=g (f x)) (i:=g (f j)) (t:=v) (d:=2^218+13) mulSize (pad u (by decide)) z

theorem stepReady (A : Data Γ) (C : Compare Γ) (L : Unpair.Left Γ) (I : AddInd Γ)
    (nx : Pf Γ (number x) 512) (h : Pf Γ (ifReady x i) 99) (s : Pf Γ (successor i j) 24) :
    Pf Γ (ifReady x j) (2^218+171) := by
  let p := starts x
  have k := Force.addContext Γ p
  have t : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have z := ap (extra p h) t
  have r : price (agree x i) ≤ K := by rw [price,agreeDepth];decide
  have a := addNext (A.map k) (closedMap k C) (closedMap k I) (extra p s) (z.left r)
  have b := mulNext (A.map k) (L.map k) (extra p nx) (extra p s) (z.right r)
  have v := a.andI b (by change price (agree x j) ≤ K;rw [price,agreeDepth];decide)
  apply v.impI.enlarge _ (by decide)
  change max K (price (ifReady x j)) ≤ K
  rw [price,ifReady,depth,startsDepth,agreeDepth];decide

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Commutative
end
