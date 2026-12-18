import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedSquare

/-! # The two arithmetic branches of the bounded pair test -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open AddSeed (Pf get ap pad extra)
open Values (carry room fit)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex)
open MP.Witness.Reach.Pure (openTwo)
open private Line.rename_ex Line.rename_and Line.rename_prod Line.rename_plus
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.prodDepth Unpair.plusDepth from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z a b c i j t u v k l : Fin n}

def deep (x y z : Fin n) := ex (ex (andF (prodF x.succ.succ x.succ.succ 1)
  (andF (plus 1 x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ))))

theorem deepMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (deep x y z) = deep (f x) (f y) (f z) := by
  rw [deep,Line.rename_ex,Line.rename_ex,Line.rename_and,Line.rename_prod,
    Line.rename_and,Line.rename_plus,Line.rename_plus]; rfl

theorem deepSize (x y z : Fin n) : depth (deep x y z) ≤ 200 := by
  simp only [deep,depth_ex,depth_and,Unpair.prodDepth,Unpair.plusDepth];decide

theorem deepMake (m : Pf Γ (simple x x i) 3300) (a : Pf Γ (plus i y z) 3000) :
    Pf Γ (deep x y z) 3600 := by
  have s := simpleSize x x i
  unfold simple at m s
  refine pad (read (T:=deep x y z) (e:=3100) m (s.trans (by decide))
    ((deepSize ..).trans (by decide)) ?_) (by decide)
  intro Δ f p q
  rw [deepMap]
  have v : Build Δ (deep x.succ y.succ z.succ) AddSeed.K 3072 := by
    apply Build.two (d:=3048) 0 i.succ
    rw [Line.rename_and,Line.rename_prod,Line.rename_and,Line.rename_plus,Line.rename_plus]
    exact (done p).and ((done q).and (done (Unpair.plusMap f a)))
  exact pad (v (fit ((deepSize ..).trans (by decide)))) (by decide)

theorem twiceTo (A : Commutative.Facts Γ) (p : Pf Γ (incTwice x y j) 24)
    (e : Pf Γ (.eq j z) 24) : Pf Γ (deep x y z) 3800 := by
  unfold incTwice at p
  refine pad (openTwo (T:=deep x y z) (e:=3600) p (by
    simp only [incSq,sq,depth_ex,depth_and,depth,Unpair.prodDepth,Unpair.plusDepth];decide)
    ((deepSize ..).trans (by decide)) ?_) (by decide)
  intro Δ f h a b
  rw [deepMap]
  have F := A.map f
  have E := F.data.basis.env
  have k := sumTo (z:=z.succ.succ) E a (carry f e) b
  exact deepMake (incTo F h (pad (E.refl 1) (by decide))) k

theorem lhsTo (A : Commutative.Facts Γ) (l : Pf Γ (lhs x y z) d) :
    Pf Γ (simple y x z) (max d 3300 + 48) := by
  have s := lhsSize x y z
  unfold lhs at l s
  refine read (T:=simple y x z) (e:=3300) l (s.trans (by decide))
    ((simpleSize ..).trans (by decide)) ?_
  intro Δ f h k
  rw [simpleMap]
  exact incTo (A.map f) h k

theorem rhsTo (A : Commutative.Facts Γ) (l : Pf Γ (rhsPair x y z) d) :
    Pf Γ (deep x y z) (max d 3800 + 48) := by
  have s := rhsSize x y z
  unfold rhsPair at l s
  refine read (T:=deep x y z) (e:=3800) l (s.trans (by decide))
    ((deepSize ..).trans (by decide)) ?_
  intro Δ f h k
  rw [deepMap]
  exact twiceTo (A.map f) h k

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
