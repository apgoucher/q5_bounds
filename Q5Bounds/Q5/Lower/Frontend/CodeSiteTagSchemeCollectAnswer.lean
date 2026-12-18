import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollectLine
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeCollLaw

/-! # Returning the witness from the covering set at the right stack -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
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
variable {X R Y W Z σ : Fin n} {G : HF.Formula 1} {S : Fin 6 → Fin n}
  {Λ : List (HF.Formula 0)} {l : Nat} {ρ : Fin l → Fin n}
open GuardRewrite (Bi)
open Row.Propositional (law combine)
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open MatrixEval (op)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
attribute [local instance] instCodingPattern

namespace Coll

theorem answerOn (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (M : Mark Γ true S z p q) (rows : Rows Γ (S 2) (S 3) p X R)
    (u : Query Γ (S 2) X b t y v)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q (someAt (markedBody true)) a)
    (mb : Pf Γ (.mem h b) 0) (src : Pf Γ (entry R y h) 0) (lh : Pf Γ (.mem h (S 2)) 0) :
    Pf Γ (sat (S 2) (S 3) a v) (2^237+40200) := by
  refine pad (underSome (d:=2^237+200) B u.lv na read lh ?_) (by decide)
  intro m Δ f i w a' rw' lw na' read'
  have W := u.map i
  have N := M.map i
  have stack := stackThree W.lX W.lb W.rt W.lt W.ly W.ry W.lv (carry i lh) rw'
  have e := carry i src
  rw [Order.renameEntry] at e
  have step := (rows.map i).leave (B.map i) paid N.nz N.zero N.step
    W.lX W.lb W.ly (carry i lh) W.rt W.ry rw' e
  exact pad (atCollLine (B.map i) paid lw stack na' read' (carry i mb) step) (by decide)

theorem answer (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (M : Mark Γ true S z p q) (rows : Rows Γ (S 2) (S 3) p X R)
    (u : Query Γ (S 2) X b t y v)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q (someAt (markedBody true)) a)
    (m : Pf Γ (.mem y x) 0) (cover : Pf Γ (collectOn R x b) 0) :
    Pf Γ (sat (S 2) (S 3) a v) (2^237+41000) := by
  refine pad (withMember (d:=2^237+40350) cover m (by rw [satDepth]; decide) ?_) (by decide)
  intro l Δ f i h mb e
  rw [satMap]
  let j := Force.addContext Δ (.mem h (f (S 2)))
  let k := Force.comp i j
  refine (u.map i).expose (B.map i).ground mb ?_
  exact answerOn (B.map k) paid (M.map k) (rows.map k) (u.map k)
    (MP.numMap k na) (read.map k) (extra _ mb) (extra _ e) (get List.mem_cons_self)

end Coll

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
