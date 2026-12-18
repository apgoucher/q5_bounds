import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedPairFrom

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

private theorem moveFirst (E : AddSeed.Env Γ) (a : Pf Γ (.eq i x) 24)
    (b : Pf Γ (.eq j y) 48) (z : Fin n) :
    AddAdvance.Agree Γ (three i j z) (three x y z) 60 := by
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun t => t.elim0))
  · exact ⟨pad a (by decide),pad (E.symm a) (by decide)⟩
  · exact ⟨pad b (by decide),pad (E.symm b) (by decide)⟩
  exact ⟨pad (E.refl z) (by decide),pad (E.refl z) (by decide)⟩

theorem sqTo (A : Commutative.Facts Γ) (p : Pf Γ (sq x z) 24) :
    Pf Γ (prodF x x z) 3000 := by
  unfold sq at p
  refine pad (openTwo (T:=prodF x x z) (e:=2800) p
    (by simp only [depth_ex,depth_and,depth,Unpair.prodDepth];decide)
    (by rw [Unpair.prodDepth];decide) ?_) (by decide)
  intro Δ f l r s
  rw [Line.rename_prod]
  have e := (A.map f).data.basis.env
  have a := moveFirst e l r z.succ.succ
  have k := AddAdvance.congrFull e (prodF 0 1 2) (by rw [Unpair.prodDepth];decide) _ _ a (by decide)
  rw [Line.rename_prod,Line.rename_prod,Unpair.prodDepth] at k
  exact pad (ap k s) (by decide)

theorem sumTo (E : AddSeed.Env Γ) (a : Pf Γ (.eq i y) 48)
    (b : Pf Γ (.eq j z) 24) (p : Pf Γ (plus x i j) 48) : Pf Γ (plus x y z) 3000 := by
  have h : AddAdvance.Agree Γ (three x i j) (three x y z) 60 := by
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun t => t.elim0))
    · exact ⟨pad (E.refl x) (by decide),pad (E.refl x) (by decide)⟩
    · exact ⟨pad a (by decide),pad (E.symm a) (by decide)⟩
    exact ⟨pad b (by decide),pad (E.symm b) (by decide)⟩
  have k := AddAdvance.congrFull E (plus 0 1 2) (by rw [Unpair.plusDepth];decide) _ _ h (by decide)
  rw [Line.rename_plus,Line.rename_plus,Unpair.plusDepth] at k
  exact pad (ap k p) (by decide)

def simple (x y z : Fin n) := ex (andF (prodF x.succ x.succ 0) (plus 0 y.succ z.succ))

theorem simpleMap (f : Fin n → Fin m) (x y z : Fin n) :
    rename f (simple x y z) = simple (f x) (f y) (f z) := by
  rw [simple,Line.rename_ex,Line.rename_and,Line.rename_prod,Line.rename_plus]; rfl

theorem simpleSize (x y z : Fin n) : depth (simple x y z) ≤ 200 := by
  rw [simple,depth_ex,depth_and,Unpair.prodDepth,Unpair.plusDepth];decide

theorem incTo (A : Commutative.Facts Γ) (p : Pf Γ (incSq x y j) 24)
    (e : Pf Γ (.eq j z) 24) : Pf Γ (simple x y z) 3300 := by
  unfold incSq at p
  refine pad (openTwo (T:=simple x y z) (e:=3036) p (by
    simp only [sq,depth_ex,depth_and,depth,Unpair.prodDepth,Unpair.plusDepth];decide)
    ((simpleSize ..).trans (by decide)) ?_) (by decide)
  intro Δ f s a b
  rw [simpleMap]
  have F := A.map f
  have sq' := sqTo F s
  have h := sumTo (z:=z.succ.succ) F.data.basis.env a (carry f e) b
  have v : Build Δ (simple x.succ.succ y.succ.succ z.succ.succ) AddSeed.K 3036 := by
    apply Build.one (d:=3024) 1
    rw [Line.rename_and,Line.rename_prod,Line.rename_plus]
    exact (done sq').and (done h)
  exact v (fit ((simpleSize ..).trans (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe
end
