import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollRows
import Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack

/-! If the body holds of h at the stack extending y, its ordered
pair with y gives an entry in the filtered relation. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row Row.Rejection
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K fit pad carry get extra ap)
open SetArithmetic (rename)
open Row.MP (sat satMap satDepth)
open Source.Forcing.Arithmetic.Test (pairF numeralF tagged)
open Source.Forcing.Decoder (four four_map)
open MP.Witness.Reach (Base)
open Probe.Logic.Special.Alignment (bound boundMap boundSize same sameMap sameSize
  payload payloadMap payloadSize tagSmall index indexMap indexSize Address)
open private Line.rename_and Line.rename_ex Line.rename_number Line.rename_pair
  Line.rename_num Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n}
    {U D T s t i j h x y a b z r w p q u v l M : Fin n} {k form : Bool}
variable {X R : Fin n}

open DecoderArithmetic (Build done)
open HistoryAgreement.Graph (Ground)
open private Row.Rejection.chooseStack from Q5Bounds.Q5.Lower.Frontend.CodeRowDecoderStack

theorem writeCheck (g : Pf Γ (ordered y z r) 24)
    (j : Pf Γ (ordered y X a) 0) (k : Pf Γ (ordered z a b) 0)
    (m : Pf Γ (sat U D p b) 0) : Pf Γ (check U D p X r) 120 := by
  have goal : Build Γ (check U D p X r) Strong.K 120 := by
    unfold check
    refine Build.two y z ?_
    rw [Line.rename_ex,Line.rename_ex]
    refine Build.two a b ?_
    rw [matrixMap,matrixMap]
    exact (done m).and ((done g).and ((done j).and (done k)))
  exact goal (fit (by rw [checkDepth];decide))

private theorem issue (s : Rows Γ U D p X R) (inU : Pf Γ (.mem r U) 24)
    (g : Pf Γ (ordered y z r) 24)
    (j : Pf Γ (ordered y X a) 0) (k : Pf Γ (ordered z a b) 0)
    (m : Pf Γ (sat U D p b) 0) : Pf Γ (entry R y z) 256 := by
  have h := writeCheck g j k m
  have i := ap (s.atPair r).2 (inU.andI h (fit (by rw [depth_and,depth,checkDepth];decide)))
  have w := g.andI i (of_decide_eq_true rfl)
  exact pad (Deriv.exI (p:=andF (ordered y.succ z.succ 0) (.mem 0 R.succ)) r w
    (of_decide_eq_true rfl)) (by decide)

theorem Rows.enter (s : Rows Γ U D p X R) (G : Ground Γ U)
    (ly : Pf Γ (.mem y U) 0) (lz : Pf Γ (.mem z U) 0)
    (j : Pf Γ (ordered y X a) 0) (k : Pf Γ (ordered z a b) 0)
    (m : Pf Γ (sat U D p b) 0) : Pf Γ (entry R y z) 20000 := by
  let P := andF (.mem 0 U.succ) (ordered y.succ z.succ 0)
  let Δ := P :: Γ.map (rename Fin.succ)
  have v := Strong.bind Γ P
  have t := carry v m
  rw [satMap] at t
  have u : Pf Δ P 0 := get List.mem_cons_self
  have w := issue (s.map v) (r:=0) (a:=a.succ) (b:=b.succ) (y:=y.succ) (z:=z.succ)
    (u.left (of_decide_eq_true rfl)) (u.right (of_decide_eq_true rfl))
    (carry v j) (carry v k) t
  have g : Pf Δ (rename Fin.succ (entry R y z)) 256 := by
    rw [Order.renameEntry]
    exact w
  exact pad ((Row.Rejection.chooseStack G (pad lz (by decide)) ly).exE (p:=P) g
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by decide)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme.Coll
end
