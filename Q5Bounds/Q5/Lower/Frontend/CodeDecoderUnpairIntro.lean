import Q5Bounds.Q5.Lower.Frontend.CodeDecoderArithmeticBase
import Q5Bounds.Q5.Lower.Frontend.CodeAddSeedMul
import Q5Bounds.Q5.Lower.Frontend.CodeArithmeticAgreement

/-! # Introducing the two branches of the numerical pairing relation

The first branch uses the square of the second operand. The other
uses the square of the first operand, then adds both operands in order.
At most 170 levels above the supplied rows suffice for a decomposition.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open CodeInduction
open private Line.rename_and Line.rename_pair Line.rename_prod Line.rename_plus Line.rename_number
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open AddSeed
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {i j x y z t u X B : Fin n} {p q : HF.Formula n}

def hit (z : Fin n) := ex (ex (components 1 0 z.succ.succ))

def lower (x y z : Fin n) := andF (.mem x y)
  (ex (andF (prodF y.succ y.succ 0) (plus 0 x.succ z.succ)))

def upper (x y z : Fin n) := andF (.imp (.mem x y) .bot)
  (ex (ex (andF (prodF x.succ.succ x.succ.succ 1)
    (andF (plus 1 x.succ.succ 0) (plus 0 y.succ.succ z.succ.succ)))))

private theorem prodDepth (x y z : Fin n) : depth (prodF x y z) = 129 := by
  rw [prodF,depth_rename]
  decide +kernel

private theorem plusDepth (x y z : Fin n) : depth (plus x y z) = 77 := by
  have h := depth_rename (three x y z) (plus (0 : Fin 3) 1 2)
  rw [Line.rename_plus] at h
  exact h.trans (by decide +kernel)

theorem lowerDepth (x y z : Fin n) : depth (lower x y z) = 137 := by
  simp only [lower,depth_and,depth,depth_ex,prodDepth,plusDepth]
  rfl

theorem upperDepth (x y z : Fin n) : depth (upper x y z) = 140 := by
  simp only [upper,depth_and,depth,depth_ex,prodDepth,plusDepth]
  rfl

theorem hitDepth (z : Fin n) : depth (hit z) = 153 := by
  have h : ∀ x y z : Fin (n+2), depth (pairF x y z) = 141 := by
    intro x y z
    change depth (.imp (.imp (lower x y z) .bot) (upper x y z)) = 141
    simp only [depth,lowerDepth,upperDepth]
    rfl
  have u : ∀ x : Fin (n+2), depth (number x) = 19 := fun _ => rfl
  simp only [hit,depth_ex,components,depth_and,h,u]
  rfl

theorem cover (nx : Pf Γ (number x) d) (ny : Pf Γ (number y) d)
    (p : Pf Γ (pairF x y z) d) : Pf Γ (hit z) (d+72) := by
  have b : Build Γ (hit z) K (d+72) := by
    refine Build.two (P:=components 1 0 z.succ.succ) (d:=d+48) x y ?_
    rw [components,Line.rename_and,Line.rename_number,Line.rename_and,
      Line.rename_number,Line.rename_pair]
    exact fun sm => ((done nx).and ((done ny).and (done p)) sm).enlarge le_rfl (by omega)
  exact b (by rw [price,hitDepth]; decide)

theorem left (h : Pf Γ p d) (a : depth p ≤ 200) (b : depth q ≤ 200) :
    Pf Γ (orF p q) (d+13) := by
  let no := p.imp .bot
  have l : Pf (no :: Γ) no 0 := get List.mem_cons_self
  have t := extra (q.imp .bot) (ap l (extra no h))
  apply t.impI.classical.impI.enlarge _ (by omega)
  simp only [no,price,depth,K,GroundMatrix.Terms.Addition.cap]
  omega

theorem right (h : Pf Γ q d) (a : depth p ≤ 200) (b : depth q ≤ 200) :
    Pf Γ (orF p q) (d+2) := by
  apply (extra (p.imp .bot) h).impI.enlarge _ le_rfl
  simp only [price,depth,K,GroundMatrix.Terms.Addition.cap]
  omega

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
