import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeLiteral
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmitBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowLogicDistributionRead

/-! # The fixed membership tests in the two schema conclusions -/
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

def markedBody (k : Bool) : Pattern :=
  op 5 (memAt (.lit 0) (.lit 2)) (if k then .y else .x)

theorem bodyAnd (k : Bool) (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (S 2)) 0) {r : Fin 3 → Fin n} (w : Stack Γ (S 2) σ r)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q (markedBody k) a) :
    Bi Γ (sat (S 2) (S 3) a σ)
      (andF (.mem (r 0) (r 2)) (sat (S 2) (S 3) (if k then q else p) σ)) Strong.K (2^235+100) := by
  unfold markedBody at read
  obtain ⟨b,c,nb,_,rb,rc,h⟩ := literalOp B live na read
  have eq : c = if k then q else p := by
    cases k
    · exact Read.xEq rc
    · exact Read.yEq rc
  subst c
  have v := literalMember B paid live w 0 2 nb rb
  have u := v.and (Bi.refl (sat (S 2) (S 3) (if k then q else p) σ))
  exact (bridge h u (by rw [satDepth];decide)
    ((Gate.satCombineSize ..).trans (by decide)) (by rw [depth_and,depth,satDepth]; decide)).pad
    (by decide)

def sepLine : Pattern := op 8 (memAt (.lit 0) (.lit 1)) (markedBody false)

theorem atSepLine (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (S 2)) 0) {r : Fin 3 → Fin n} (w : Stack Γ (S 2) σ r)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q sepLine a)
    (step : Pf Γ (law (.mem (r 0) (r 1))
      (andF (.mem (r 0) (r 2)) (sat (S 2) (S 3) p σ))) d) :
    Pf Γ (sat (S 2) (S 3) a σ) (max d (2^235)+200) := by
  unfold sepLine at read
  obtain ⟨b,c,nb,nc,rb,rc,h⟩ := literalOp B live na read
  have v := literalMember B paid live w 0 1 nb rb
  have u := bodyAnd false B paid live w nc rc
  have y := (v.iff u).symm.use step (fit (by
    simp only [depth,depth_and,satDepth]
    decide))
  exact pad (h.symm.use y (fit (by
    have := Gate.satCombineSize 8 (S 2) (S 3) b c σ
    rw [depth,satDepth]; omega))) (by omega)

theorem atCollLine (B : Supplied Γ G S Λ) (paid : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (S 2)) 0) {r : Fin 3 → Fin n} (w : Stack Γ (S 2) σ r)
    (na : Pf Γ (number a) 0) (read : Read Γ p q p q (markedBody true) a)
    (member : Pf Γ (.mem (r 0) (r 2)) 0)
    (step : Pf Γ (sat (S 2) (S 3) q σ) d) :
    Pf Γ (sat (S 2) (S 3) a σ) (max d (2^235)+200) := by
  have v := bodyAnd true B paid live w na read
  have t := member.andI step (fit (by rw [depth_and,depth,satDepth]; decide))
  exact pad (v.symm.use t (fit (by simp only [depth,depth_and,satDepth]; decide))) (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
