import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvancePatch

/-! # The three witnesses of addition

The following strata are definitionally the existential body of the
von Neumann addition formula. At an updated graph the two initial
witnesses can be reused unchanged.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

variable {o : Fin n}

def state (g x y c o b : Fin n) := andF (empty o) (andF (.eq x b)
  (andF (entry g o b) (andF (entry g y c) (andF (functional g) (steps g y)))))

def atBase (g x y c o : Fin n) :=
  ex (state g.succ x.succ y.succ c.succ o.succ 0)

def fromZero (g x y c : Fin n) :=
  ex (atBase g.succ x.succ y.succ c.succ 0)

def run (x y c : Fin n) := ex (fromZero 0 x.succ y.succ c.succ)

theorem emptyDepth (x : Fin n) : depth (empty x) = 2 := rfl
theorem eqDepth (x b : Fin n) : depth (.eq x b) = 0 := rfl
theorem numDepth (x : Fin n) : depth (number x) = 19 := rfl

theorem stateDepth (g x y c o b : Fin n) : depth (state g x y c o b) = 59 := by
  simp only [state, depth_and, emptyDepth, eqDepth, entryDepth, functionalDepth, stepsDepth]
  rfl

theorem baseDepth (g x y c o : Fin n) : depth (atBase g x y c o) = 62 := by
  rw [atBase,depth_ex,stateDepth]

theorem zeroDepth (g x y c : Fin n) : depth (fromZero g x y c) = 65 := by
  rw [fromZero,depth_ex,baseDepth]

theorem runDepth (x y c : Fin n) : depth (run x y c) = 68 := by
  rw [run,depth_ex,zeroDepth]

structure Record (Γ : List (HF.Formula n)) (g x y c o b : Fin n) : Prop where
  zero : Pf Γ (empty o) 24
  base : Pf Γ (.eq x b) 48
  first : Pf Γ (entry g o b) 72
  last : Pf Γ (entry g y c) 96
  func : Pf Γ (functional g) 120
  all : Pf Γ (steps g y) 120

theorem unpack (s : Pf Γ (state g x y c o b) 0) : Record Γ g x y c o b := by
  have p : price (state g x y c o b) ≤ K := by rw [price,stateDepth]; decide
  have q : price (andF (.eq x b) (andF (entry g o b)
      (andF (entry g y c) (andF (functional g) (steps g y))))) ≤ K := by
    simp only [price,depth_and,eqDepth,entryDepth,functionalDepth,stepsDepth]
    decide
  have r : price (andF (entry g o b)
      (andF (entry g y c) (andF (functional g) (steps g y)))) ≤ K := by
    simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]
    decide
  have t : price (andF (entry g y c) (andF (functional g) (steps g y))) ≤ K := by
    simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]
    decide
  have u : price (andF (functional g) (steps g y)) ≤ K := by
    rw [price,depth_and,functionalDepth,stepsDepth]
    decide
  have v := s.right p
  have w := v.right q
  have a := w.right r
  have d := a.right t
  exact ⟨s.left p,v.left q,w.left r,a.left t,d.left u,d.right u⟩

theorem Record.next (r : Record Γ g x y c o b) (p : HF.Formula (n+1)) :
    Record (p :: Γ.map (rename Fin.succ)) g.succ x.succ y.succ c.succ o.succ b.succ :=
  ⟨AddSeed.raise p r.zero, AddSeed.raise p r.base, AddSeed.raise p r.first,
    AddSeed.raise p r.last, AddSeed.raise p r.func, AddSeed.raise p r.all⟩

theorem Record.update (r : Record Γ g x y c o b) (s : Pf Γ (successor y v) 256)
    (t : Pf Γ (successor c w) 256) (p : Parts Γ g h y v w) :
    Pf Γ (state h x v w o b) 924 := by
  have first := p.keep.initial r.zero (pad r.first (by decide))
  have all := p.keep.extend s t r.all (pad r.last (by decide)) (pad p.last (by decide))
  have f := p.func.andI all (by rw [price,depth_and,functionalDepth,stepsDepth]; decide)
  have m := p.last.andI f (by
    simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]
    decide)
  have l := first.andI m (by
    simp only [price,depth_and,entryDepth,functionalDepth,stepsDepth]
    decide)
  have q := r.base.andI l (by
    simp only [price,depth_and,eqDepth,entryDepth,functionalDepth,stepsDepth]
    decide)
  exact r.zero.andI q (by change price (state h x v w o b) ≤ K; rw [price,stateDepth]; decide)

theorem put (r : Pf Γ (state g x y c o b) 924) : Pf Γ (run x y c) 960 := by
  have a : Pf Γ (atBase g x y c o) 936 :=
    Deriv.exI b r (by rw [price,depth_ex,stateDepth]; decide)
  have p : Pf Γ (fromZero g x y c) 948 :=
    Deriv.exI o a (by rw [price,depth_ex,baseDepth]; decide)
  exact Deriv.exI g p (by rw [price,depth_ex,zeroDepth]; decide)

end Q5Bounds.Frontend.SetProof.AddAdvance
end
