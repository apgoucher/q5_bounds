import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagLeaf
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagAtom
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemePatternBase
import Q5Bounds.Q5.Lower.Frontend.CodeRowGateUnarySome

/-! # Truth equations for the fixed parts of scheme instances

The registers may denote arbitrary internal formula codes. Only the
constructors of the surrounding pattern and its membership tests are read.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction Row.Rejection
open MatrixEval.RejectPath (Pattern)
open MatrixEval.RejectPath.TheoryCode (memAt allAt someAt)
open Strong (Pf K pad)
open GuardRewrite (Bi)
open Row.Propositional (combine)
open Row.MP (sat satDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
open Probe.Logic (Read)
local instance : MatrixEval.Coding Pattern := ⟨.lit, .node⟩

variable {n k op : Nat} {Γ : List (HF.Formula n)}
  {s : Fin 6 → Fin n} {G : HF.Formula 1} {ρ : Fin k → Fin n}
  {a X Y Z W σ : Fin n} {Λ : List (HF.Formula 0)} {p q : Pattern}

theorem literalMember (B : Supplied Γ G s Λ) (paid : adjoinF ∈ Λ)
    (live : Pf Γ (.mem σ (s 2)) 0) (w : Stack Γ (s 2) σ ρ)
    (i j : Fin k) (na : Pf Γ (number a) 0)
    (read : Read Γ X Y Z W (memAt (.lit i.val) (.lit j.val)) a)
    (hi : i.val ≤ 31 := by decide) (hj : j.val ≤ 31 := by decide) :
    Bi Γ (sat (s 2) (s 3) a σ) (.mem (ρ i) (ρ j)) K (2^235+24) := by
  have atomic : AtomicStep := fun b l hk a x y u v => atom b l hk a x y u v
  exact atMember atomic B paid live w i j (by simp [Tag.code,Tag.literal,Tag.index,hi,hj]) na read

theorem literalAll (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (allAt p) a) :
    ∃ b, Pf Γ (number b) 0 ∧ Read Γ X Y Z W p b ∧
      Bi Γ (sat (s 2) (s 3) a σ) (onStacks (s 2) (s 3) b σ) K (2^233) := by
  change Read _ _ _ _ _ (.node (.lit 9) p) _ at read
  cases read with
  | @pair t b _ _ _ nt nb link first body =>
    cases first with
    | lit tag =>
      have h := Gate.universalShort (D:=s 3) B.basis B.ground (pad live (by decide))
        (pad na (by decide)) (pad nt (by decide)) (pad nb (by decide)) tag link
      exact ⟨b,nb,body,(toBi h (by rw [satDepth];decide)
        ((onStacksSize ..).trans (by decide))).pad (by decide)⟩

theorem literalSome (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (someAt p) a) :
    ∃ b, Pf Γ (number b) 0 ∧ Read Γ X Y Z W p b ∧
      Bi Γ (sat (s 2) (s 3) a σ) (Gate.atSomeStack (s 2) (s 3) b σ) K (2^233) := by
  change Read _ _ _ _ _ (.node (.lit 10) p) _ at read
  cases read with
  | @pair t b _ _ _ nt nb link first body =>
    cases first with
    | lit tag =>
      have h := Gate.existentialShort (D:=s 3) B.basis B.ground (pad live (by decide))
        (pad na (by decide)) (pad nt (by decide)) (pad nb (by decide)) tag link
      exact ⟨b,nb,body,(toBi h (by rw [satDepth];decide)
        ((Gate.atSomeStackSize ..).trans (by decide))).pad (by decide)⟩

theorem literalOp (B : Supplied Γ G s Λ) (live : Pf Γ (.mem σ (s 2)) 0)
    (na : Pf Γ (number a) 0) (read : Read Γ X Y Z W (MatrixEval.op op p q) a)
    (hop : op ∈ [5,6,7,8] := by decide) :
    ∃ b c, Pf Γ (number b) 0 ∧ Pf Γ (number c) 0 ∧
      Read Γ X Y Z W p b ∧ Read Γ X Y Z W q c ∧
      Bi Γ (sat (s 2) (s 3) a σ)
        (combine op (sat (s 2) (s 3) b σ) (sat (s 2) (s 3) c σ)) K (2^233) := by
  change Read _ _ _ _ _ (.node (.lit op) (.node p q)) _ at read
  cases read with
  | pair _ _ outer first rest =>
    cases first with
    | lit tag =>
      cases rest with
      | @pair b c _ _ _ nb nc inner left right =>
        have h := Gate.binaryShort (D:=s 3) op hop B.basis B.ground (pad live (by decide))
          (pad na (by decide)) (pad nb (by decide)) (pad nc (by decide)) tag outer inner
        exact ⟨b,c,nb,nc,left,right,(toBi h (by rw [satDepth];decide)
          ((Gate.satCombineSize ..).trans (by decide))).pad (by decide)⟩

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
