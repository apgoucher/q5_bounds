import Q5Bounds.Q5.Lower.Frontend.CodeForceImpIntro
import Q5Bounds.Q5.Lower.Frontend.CodeLineGen

noncomputable section
namespace Q5Bounds.Frontend.CodeInduction.Line

namespace Ground
open Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

open SetArithmetic (rename two two_map)

open VonNeumannArithmetic (entry)

open Source.Forcing.Realize.Critical.Local (substAmbient)
open private Line.Gen.wk from Q5Bounds.Q5.Lower.Frontend.CodeLineGen

def reflF : HF.Formula 2 := .all (.imp (.mem 0 1) (entry 2 0 0))

variable {F : Ctx} {r k d : Nat} {Γ : Assumptions F}

def orderAt (v : Fin (r+4) → Raw F) := read reflF (two (v 1) (v 2))

private theorem shiftRead {n : Nat} (p : HF.Formula n) (ρ : Fin n → Raw F) :
    (read p ρ).weakenFree Kind.raw = read p (old ∘ ρ) := by
  rw [read_ambient,read_ambient,Line.Gen.wk,substAmbient]
  apply congrArg (GraphKit.ambient _)
  funext i
  exact Term.substituteMapped_of_renaming (sourceFree := F) (targetFree := Kind.raw :: F)
    (VariableRenaming.weaken Kind.raw) (ρ i)

end Ground
end Q5Bounds.Frontend.CodeInduction.Line
end
