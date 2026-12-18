import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeShell
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeQuantified
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeEmit

/-! # Carrying the test of the body through the outer binders -/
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

structure Mark (Γ : List (HF.Formula n)) (k : Bool) (S : Fin 6 → Fin n)
    (z p q : Fin n) : Prop where
  nz : Pf Γ (number z) 0
  zero : Pf Γ (empty z) 0
  step : Pf Γ (body k (S 2) (S 4) (S 3) z p (if k then q else p)) 120

theorem Mark.map (h : Mark Γ k S z p q) (i : Force.extend f Γ Δ) :
    Mark Δ k (f ∘ S) (f z) (f p) (f q) := by
  have a := carry i h.step
  rw [bodyMap,apply_ite f] at a
  exact ⟨MP.numMap i h.nz,carry i h.zero,a⟩

def outer (k : Bool) : Pattern :=
  if k then op 7
    (allAt (op 7 (memAt (.lit 0) (.lit 1)) (someAt .x)))
    (someAt (allAt (op 7 (memAt (.lit 0) (.lit 2)) (someAt (markedBody true)))))
  else someAt (allAt sepLine)

theorem semanticOfOuter
    (go : ∀ {n} {Γ : List (HF.Formula n)} {S : Fin 6 → Fin n} {z p q s x X a : Fin n},
      Supplied Γ G S Λ → Mark Γ k S z p q → Pf Γ (.mem s (S 2)) 0 →
      Pf Γ (.mem x (S 2)) 0 → Pf Γ (ordered x s X) 0 → Pf Γ (.mem X (S 2)) 0 →
      Pf Γ (number a) 0 → Read Γ p q p q (outer k) a → Pf Γ (sat (S 2) (S 3) a X) (2^238)) :
    Semantic G Λ k := by
  intro n Γ S z p q a B nz zero _ _ na read step
  rw [numeralF] at zero
  have M : Mark Γ k S z p q := ⟨nz,zero,step⟩
  rw [show wrapped k = allAt (outer k) by cases k <;> rfl] at read
  refine pad (validIntro (d:=2^238+40000) ?_) (by decide)
  intro m Δ f i s ls
  refine pad (underAll (d:=2^238) (B.map i) ls (MP.numMap i na) (read.map i) ?_) (by decide)
  intro r Θ g j x X b lx o lX nb rb
  exact go ((B.map i).map j) ((M.map i).map j) (carry j ls) lx o lX nb rb

def threeSlots (a b c : Fin n) (i : Fin 3) := if i = 0 then a else if i = 1 then b else c

theorem stackThree (ls : Pf Γ (.mem s U) 0)
    (lx : Pf Γ (.mem x U) 0) (rx : Pf Γ (ordered x s t) 0) (lt : Pf Γ (.mem t U) 0)
    (ly : Pf Γ (.mem y U) 0) (ry : Pf Γ (ordered y t v) 0) (lv : Pf Γ (.mem v U) 0)
    (lz : Pf Γ (.mem z U) 0) (rz : Pf Γ (ordered z v w) 0) :
    Stack Γ U w (threeSlots z y x) := by
  simp only [Stack]
  exact ⟨v,lv,lz,rz,t,lt,ly,ry,s,ls,lx,rx,trivial⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
