import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeUnder
import Q5Bounds.Q5.Lower.Frontend.CodeSiteTagSchemeShift
/-! # From a quantified premise to its two universally closed codes -/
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

open YesMetaZFC.Logic FirstOrder
open Item1SchemaChallenge (sig)
open MatrixEval (E)
open Trail (Fits Stage)
open Probe.Calc (Tree avoids)
open Row.Rejection.Flag (Register)
open Probe.Logic.Special.Counter (Input Output Issue)
variable {G : HF.Formula 1} {Λ : List (HF.Formula 0)} {S : Fin 6 → Fin n}
    {L R c : Fin n} {C : SortContext sig} {st : Stage C m} {ρ : Fin m → Fin n}
    {α β γ : E}

open Probe.Logic.Special.Counter (chooseLabel)
open MatrixEval (E)
open MatrixEval.Coding (pair)
variable {goal : MatrixEval.P} {j : Nat} {o : Nat} {Θ : List (HF.Formula o)} {g : Fin n → Fin o}

open Probe.Logic.Special.Counter (Known)
open DecoderArithmetic.Values (num)
open MatrixEval (op)

open MatrixEval.RejectPath.TheoryCode (allAt)
open DecoderArithmetic.Values (succMap)
open Search.Reflection.Operation.Forward.Joint (adjoinF)
variable {x₁ y₁ x₂ y₂ i' h' w' t' z' : Fin n}

def emitAll (k : Bool) := writeBody (if k then 1 else 0) (allAt (.var 17 : E)) (allAt (.var 18 : E))

private theorem Placed.quantOutput (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : adjoinF ∈ Λ)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (nu : AddSeed.Pf Γ (number u) 0) (step : AddSeed.Pf Γ (successor y u) 0)
    (child : Pf Γ (body k (S 2) (S 4) (S 3) u x₁ y₁) 120)
    (nj : AddSeed.Pf Γ (number h') 0) (tag : AddSeed.Pf Γ (numeralF h' 9) 0)
    (na : AddSeed.Pf Γ (number x₂) 0) (first : AddSeed.Pf Γ (pairF h' x₁ x₂) 0)
    (nb : AddSeed.Pf Γ (number y₂) 0) (second : AddSeed.Pf Γ (pairF h' y₁ y₂) 0) :
    Fits Γ (st.view ρ (emitAll k)) (2^238) := by
  have g := stepQuant run.book paid
    (nu.enlarge (by decide) le_rfl) (step.enlarge (by decide) le_rfl)
    (na.enlarge (by decide) (by decide)) (nj.enlarge (by decide) (by decide))
    (a₁.numeric.enlarge (by decide) le_rfl) (tag.enlarge (by decide) le_rfl)
    (first.enlarge (by decide) le_rfl) (nb.enlarge (by decide) (by decide))
    (b₁.numeric.enlarge (by decide) le_rfl) (second.enlarge (by decide) le_rfl) child
  have left : Tree Γ st.slots ρ st.reg (allAt (.var 17 : E)) x₂ 16 :=
    .node (AddSeed.pad na (by decide)) (AddSeed.pad first (by decide))
      (litTree nj tag (by decide)) (a₁.raise (by decide))
  have right : Tree Γ st.slots ρ st.reg (allAt (.var 18 : E)) y₂ 16 :=
    .node (AddSeed.pad nb (by decide)) (AddSeed.pad second (by decide))
      (litTree nj tag (by decide)) (b₁.raise (by decide))
  exact (run.transfer p pos dep left right
    ⟨trivial,show (17:Nat) ≠ 11 by decide⟩ ⟨trivial,show (18:Nat) ≠ 11 by decide⟩ g).pad (by decide)

theorem Placed.quantPieces (run : Placed Γ G Λ S st ρ L r R l M c v)
    (paid : adjoinF ∈ Λ)
    (p : Stamp Γ k x y i h w t z)
    (pos : Tree Γ st.slots ρ st.reg (.var 15) x 3)
    (dep : Tree Γ st.slots ρ st.reg (.var 16) y 3)
    (a₁ : Tree Γ st.slots ρ st.reg (.var 17) x₁ 3)
    (b₁ : Tree Γ st.slots ρ st.reg (.var 18) y₁ 3)
    (nu : AddSeed.Pf Γ (number u) 0) (step : AddSeed.Pf Γ (successor y u) 0)
    (child : Pf Γ (body k (S 2) (S 4) (S 3) u x₁ y₁) 120) :
    Fits Γ (st.view ρ (emitAll k)) (2^239) := by
  refine (labelAt (d:=2^238+6800) run.book.basis (j:=9) (by decide) ?_).pad (by decide)
  intro o₁ Θ₁ g₁ e₁ j nj tag
  refine pairAt (d:=2^238+3400) (run.book.basis.map e₁) (AddSeed.pad nj (by decide))
    (num e₁ a₁.numeric) ?_
  intro o₂ Θ₂ g₂ e₂ a na first
  let q := Force.comp e₁ e₂
  refine pairAt (d:=2^238) (run.book.basis.map q) (AddSeed.pad (num e₂ nj) (by decide))
    (num q b₁.numeric) ?_
  intro o₃ Θ₃ g₃ e₃ b nb second
  let a₂ := Force.comp e₂ e₃
  let m := Force.comp e₁ a₂
  have lab := DecoderArithmetic.Values.carry a₂ tag
  have lft := DecoderArithmetic.Values.carry e₃ first
  have c := carry m child
  rw [Line.rename_num] at lab
  rw [Line.rename_pair] at lft
  rw [bodyMap] at c
  exact (run.map m).quantOutput paid (p.map m) (pos.map m) (dep.map m)
    (a₁.map m) (b₁.map m) (num m nu) (succMap m step) c (num a₂ nj) lab (num e₃ na) lft nb second

end Q5Bounds.Frontend.SetProof.Prepared.Tag.Scheme
end
