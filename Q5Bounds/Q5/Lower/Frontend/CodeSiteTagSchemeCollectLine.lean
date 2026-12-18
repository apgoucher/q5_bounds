import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeLive
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeAntecedent

/-! # Binding the input and output of the covering relation -/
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

theorem Rows.sub (h : Rows Γ U D p X R) : Pf Γ (Superhuge.subset R U) 300 := by
  have t := (h.map (Strong.bind Γ (.mem 0 R.succ))).contained (r:=0) (get List.mem_cons_self)
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

def line := op 7 (memAt (.lit 0) (.lit 2)) (someAt (markedBody true))

theorem lineIntro (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (live : Pf Γ (.mem v (S 2)) 0) (stk : Stack Γ (S 2) v (threeSlots y b x))
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q line a)
    (go : ∀ c, Pf Γ (number c) 0 → Read Γ p q p q (someAt (markedBody true)) c →
      Pf ((HF.Formula.mem y x)::Γ) (sat (S 2) (S 3) c v) d) :
    Pf Γ (sat (S 2) (S 3) a v) (max d (2^235)+200) := by
  unfold line at read
  obtain ⟨i,c,ni,nc,left,right,h⟩ := literalOp B live na read
  have eq := literalMember B paid live stk 0 2 ni left
  have step : Pf Γ ((HF.Formula.mem y x).imp (sat (S 2) (S 3) c v)) (d+2) :=
    (go c nc right).impI.enlarge (max_le le_rfl (fit (by rw [depth,depth,satDepth];decide))) le_rfl
  have g := (eq.imp (Bi.refl (sat (S 2) (S 3) c v))).symm.use step
    (fit (by simp only [depth,satDepth];decide))
  exact pad (h.symm.use g (fit (by simp only [combine,depth,satDepth];decide))) (by omega)

structure Query (Γ : List (HF.Formula n)) (U X b t y v : Fin n) : Prop where
  lX : Pf Γ (.mem X U) 0
  lb : Pf Γ (.mem b U) 0
  rt : Pf Γ (ordered b X t) 0
  lt : Pf Γ (.mem t U) 0
  ly : Pf Γ (.mem y U) 0
  ry : Pf Γ (ordered y t v) 0
  lv : Pf Γ (.mem v U) 0

theorem Query.map (w : Query Γ U X b t y v) (i : Force.extend f Γ Δ) :
    Query Δ (f U) (f X) (f b) (f t) (f y) (f v) := by
  have r := carry i w.rt
  have s := carry i w.ry
  rw [Order.renameOrdered] at r s
  exact ⟨carry i w.lX,carry i w.lb,r,carry i w.lt,carry i w.ly,s,carry i w.lv⟩

theorem Query.expose (w : Query Γ U X b t y v) (A : HistoryAgreement.Graph.Ground Γ U)
    (z : Pf Γ (.mem h b) 0)
    (go : Pf ((HF.Formula.mem h U)::Γ) Q d) :
    Pf Γ Q (d+150) := by
  exact pad (go.inlineProof (Unary.Lookup.lower A (pad w.lb (by decide)) z)) (by omega)

end Coll

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
