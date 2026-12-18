import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveInput
import Q5Bounds.Q5.Lower.Frontend.CodeSitePositiveHeader
import Q5Bounds.Q5.Lower.Frontend.CodeSiteComparisonPositive

/-! # Reducing the prepared comparison to its current scanner input

Use the original matrix argument and the designated root. The terminal
answer supplies satisfaction of the root formula at the assigned empty
stack. Both existential openings extend the context in which that answer
already holds. Keeping the full context map makes every paid test
available to the comparison at its destination.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Comparison
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic.Test (pairF)
open Source.Forcing.Arithmetic.Test.Definable (pairAt head)
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf K pad get carry extra fit)
open Row.MP.Witness.Reach (Base)
open Row.Rejection.Trail
open DecoderArithmetic.Path (guard)
open private Line.rename_comp Line.rename_ex Line.rename_and Line.rename_number Line.rename_pair
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Q : HF.Formula n}
  {X x r z a u t y p : Fin n}

open HistoryAgreement (background)
open Row.MP (sat satMap satAt)
open private Prepared.Field Prepared.Field.left Prepared.Field.right Prepared.Field.pf
  Prepared.numbersAt from Q5Bounds.Q5.Lower.Frontend.CodePreparedInside

variable {Ω : List (HF.Formula 1)} {G : HF.Formula 1} {ν : Fin n}
  {s : Fin 6 → Fin n}

def Read (Ω : List (HF.Formula 1)) (G : HF.Formula 1) : Prop :=
  ∀ {n : Nat} {Γ : List (HF.Formula n)} {ρ : Fin 7 → Fin n} {x z p u a ν : Fin n},
    Force.extend ρ (history (background Ω) G) Γ →
    Input Γ G (ρ ∘ slots) x z p u a ν → Pf Γ (positive (ρ 6)) (2^244+2^243)

private theorem onHeader {ρ : Fin 7 → Fin n}
    (run : Read Ω G) (ext : Force.extend ρ (history (background Ω) G) Γ)
    (B : Tag.Book Γ G (ρ ∘ slots))
    (nx : Pf Γ (number x) 0) (req : Pf Γ (pairF x (ρ 3) (ρ 6)) 0)
    (na : Pf Γ (number a) 0) (nν : Pf Γ (number ν) 0)
    (zero : Pf Γ (empty ν) 0) (res : Pf Γ (sat (ρ 0) (ρ 1) a ν) 0)
    (hdr : Pf Γ (pairAt head (ρ 3) a) 144) :
    Pf Γ (positive (ρ 6)) (2^244+2^243+2^226) := by
  refine withHeader (Q:=positive (ρ 6)) (d:=2^244+2^243) (r:=ρ 3) (a:=a) B.basis hdr (positiveDepth (ρ 6)) ?_
  intro m Δ l e z p u nz np nu lft rgt
  have w := carry e res
  rw [satMap] at w
  rw [positiveMap]
  have i := Row.MP.Tag.mapPair e req
  have j := B.map e
  have b : Input Δ G ((l ∘ ρ) ∘ slots) (l x) z p u (l a) (l ν) :=
    ⟨j,Row.MP.numMap e nx,nz,np,nu,Row.MP.numMap e na,Row.MP.numMap e nν,
      carry e zero,i,lft,rgt,w⟩
  exact run (ρ:=l ∘ ρ) (x:=l x) (z:=z) (p:=p) (u:=u) (a:=l a) (ν:=l ν) (Force.comp ext e) b

theorem onRoot {ρ : Fin 7 → Fin n}
    (run : Read Ω G) (ext : Force.extend ρ (history (background Ω) G) Γ)
    (B : Tag.Book Γ G (ρ ∘ slots))
    (na : Pf Γ (number a) 0) (nν : Pf Γ (number ν) 0)
    (zero : Pf Γ (empty ν) 0) (res : Pf Γ (sat (ρ 0) (ρ 1) a ν) 0)
    (hdr : Pf Γ (pairAt head (ρ 3) a) 144) :
    Pf Γ (positive (ρ 6)) (2^244+2^243+2^226+2^226) := by
  have q : Pf Γ (pairAt Line.requestRoot (ρ 6) (ρ 3)) 144 := B.request
  refine withRequest (Q:=positive (ρ 6)) (d:=2^244+2^243+2^226) (r:=ρ 3) (X:=ρ 6) B.basis q (positiveDepth (ρ 6)) ?_
  intro m Δ l e x nx req
  have v := carry e hdr
  rw [Children.renamePairAt] at v
  have w := carry e res
  rw [satMap] at w
  rw [positiveMap]
  have i := Row.MP.numMap e na
  have j := Row.MP.numMap e nν
  exact onHeader (ρ:=l ∘ ρ) (x:=x) (a:=l a) (ν:=l ν) run (Force.comp ext e) (B.map e) nx req i j
    (carry e zero) w v

end Q5Bounds.Frontend.SetProof.Prepared.Comparison
end
