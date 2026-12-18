import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnitTotal

/-! # Totality of the numerical pair code

Use a classical split on membership. A square and one sum suffice
on the lower side. On the upper side use the other square and two
successive sums. The final sum in each branch supplies the numerical
guard of the resulting code. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (numeralF pairF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename depth_ex)
open private Line.rename_ex Line.rename_and Line.rename_number Line.rename_num
  Line.rename_plus Line.rename_prod Line.rename_pair Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {p q : HF.Formula n}
    {Δ : List (HF.Formula m)} {f : Fin n → Fin m}
    {x y z i j X B u v w : Fin n} {P : HF.Formula 2}

def pair : HF.Formula 3 := pairF 0 1 2

theorem asPair (x y z : Fin n) : rel pair x y z = pairF x y z := by
  rw [rel,pair,Line.rename_pair]
  rfl

theorem pairSize : depth pair ≤ 200 := by decide +kernel

private theorem lower (h : Pf Γ (.mem x y) 0)
    (m : Pf Γ (rel symbols.mul y y u) 24) (s : Pf Γ (rel symbols.add u x z) 24) :
    Pf Γ (rel pair x y z) 97 := by
  have w : Build Γ (ex (andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ))) K 60 := by
    refine Build.one (d:=48) u ?_
    rw [Line.rename_and,Line.rename_prod,Line.rename_plus]
    exact (done m).and (done s)
  have a : Build Γ (Unpair.lower x y z) K 84 := (done h).and w
  rw [asPair]
  exact Unpair.left (p:=Unpair.lower x y z) (q:=Unpair.upper x y z)
    (a (by rw [price,Unpair.lowerDepth]; decide))
    (by rw [Unpair.lowerDepth]; decide) (by rw [Unpair.upperDepth]; decide)

private theorem upper (h : Pf Γ (.imp (.mem x y) .bot) 0)
    (m : Pf Γ (rel symbols.mul x x u) 24) (s : Pf Γ (rel symbols.add u x v) 24)
    (t : Pf Γ (rel symbols.add v y z) 24) : Pf Γ (rel pair x y z) 122 := by
  have w : Build Γ (ex (ex (andF (prodF x.succ.succ x.succ.succ 1)
      (andF (plus 1 x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ))))) K 96 := by
    refine Build.two (d:=72) u v ?_
    rw [Line.rename_and,Line.rename_prod,Line.rename_and,Line.rename_plus,Line.rename_plus]
    exact (done m).and ((done s).and (done t))
  have a : Build Γ (Unpair.upper x y z) K 120 := (done h).and w
  rw [asPair]
  exact Unpair.right (p:=Unpair.lower x y z) (q:=Unpair.upper x y z)
    (a (by rw [price,Unpair.upperDepth]; decide))
    (by rw [Unpair.lowerDepth]; decide) (by rw [Unpair.upperDepth]; decide)

private theorem low (a : Data Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (.mem x y) 0) : Pf Γ (value pair x y) 2916 := by
  apply pick (e:=2310) mulSize (a.mulAt ny ny) (valueRoom pairSize _ _)
  intro m Δ f g u nu square
  rw [renValue]
  have t := (a.map g).sum (pad nu (by decide)) (num g nx)
  apply pick (e:=2262) addSize t (valueRoom pairSize _ _)
  intro l Θ k i z nz sum
  rw [renValue]
  have b : Pf Θ (.mem (k (f x)) (k (f y))) 0 := carry (Force.comp g i) h
  exact pad (emit pairSize nz (lower b (relMap i square) sum)) (by decide)

private theorem high (a : Data Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512)
    (h : Pf Γ (.imp (.mem x y) .bot) 0) : Pf Γ (value pair x y) 2916 := by
  apply pick (e:=2400) mulSize (a.mulAt nx nx) (valueRoom pairSize _ _)
  intro m Δ f g u nu square
  rw [renValue]
  have t := (a.map g).sum (pad nu (by decide)) (num g nx)
  apply pick (e:=2352) addSize t (valueRoom pairSize _ _)
  intro l Θ k i v nv first
  rw [renValue]
  have j := Force.comp g i
  have s := (a.map j).sum (pad nv (by decide)) (num j ny)
  apply pick (e:=2304) addSize s (valueRoom pairSize _ _)
  intro b Ξ t h' z nz second
  rw [renValue]
  have r : Pf Ξ (.imp (.mem (t (k (f x))) (t (k (f y)))) .bot) 0 := carry (Force.comp j h') h
  have sq := relMap (Force.comp i h') square
  have fw := relMap h' first
  exact pad (emit pairSize nz (upper r sq fw second)) (by decide)

private theorem byCases (u : Pf (p :: Γ) q 2916) (v : Pf (p.imp .bot :: Γ) q 2916)
    (a : depth p ≤ 100) (b : depth q ≤ 220) : Pf Γ q 3000 := by
  let t := q.imp .bot
  have k : Pf (t :: Γ) t 0 := get List.mem_cons_self
  have n := ((extra p k).mp (u.weaken (Θ:=p :: t :: Γ) (by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    exact .tail _ (.tail _ hr)))).impI
  have bad := k.mp ((v.impI.weaken (Θ:=t :: Γ) (fun _ i => .tail _ i)).mp n)
  apply bad.impI.classical.enlarge _ (by decide)
  simp only [t,price,depth,K,GroundMatrix.Terms.Addition.cap]
  omega

theorem Data.pairAt (a : Data Γ) (nx : Pf Γ (number x) 512) (ny : Pf Γ (number y) 512) :
    Pf Γ (value pair x y) 3000 :=
  byCases (p:=.mem x y)
    (low (a.map (Force.addContext _ _)) (extra _ nx) (extra _ ny) (get List.mem_cons_self))
    (high (a.map (Force.addContext _ _)) (extra _ nx) (extra _ ny) (get List.mem_cons_self))
    (by rw [depth]; decide) (valueSize pairSize x y)

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Values
end
