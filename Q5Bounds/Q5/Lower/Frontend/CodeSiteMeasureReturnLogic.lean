import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnHigh

/-! Implication and quantification retain the upper listing in the suspended state. -/
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Order.Compose.Joint.Ordinals
open Force (Pf T tr N)
open Measure.Pinned (targetSite sourceSite)

variable {n m d h k r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {Ω : List (HF.Formula 1)} {α : Fin 19 → Fin n}
  {W L M S D x y z p c q u t b : Fin n} {A B : HF.Formula r} {σ : Fin r → Fin n}
attribute [local irreducible] tr

namespace Cross.High

private def view : StateFamily := ⟨@State, fun s => s.toState, fun s i => s.map i⟩

theorem Up.take (a : Up A d) (sz : depth A ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (sourceSite α D S) c σ A) h) :
    Pf Γ (tr (targetSite α) p σ A) (max d h+3) := StateFamily.Up.take view a sz s pt hσ yes

theorem Down.take (a : Down A d) (sz : depth A ≤ 1000)
    (s : State Γ α D S) (pt : Literal.Point Γ α p c) (hσ : Names Γ S σ)
    (yes : Pf Γ (tr (targetSite α) p σ A) h) :
    Pf Γ (tr (sourceSite α D S) c σ A) (max d h+3) := StateFamily.Down.take view a sz s pt hσ yes

theorem upBot : Up (.bot : HF.Formula r) 512 := liftUp Cross.upBot
theorem downBot : Down (.bot : HF.Formula r) 512 := liftDown Cross.downBot
theorem upMem (i j : Fin r) : Up (.mem i j) (3*T) := liftUp (Cross.upMem i j)
theorem downMem (i j : Fin r) : Down (.mem i j) (3*T) := liftDown (Cross.downMem i j)

theorem upImp (a : Down A d) (b : Up B h) (sm : depth (A.imp B) ≤ 1000) :
    Up (A.imp B) (max (max d h) (3*T)+200) := StateFamily.upImp view a b sm

theorem downImp (a : Up A d) (b' : Down B h) (sm : depth (A.imp B) ≤ 1000) :
    Down (A.imp B) (max (max d h) (8*T)+82000) := StateFamily.downImp view a b' sm

theorem downAll {A : HF.Formula (r+1)} (a : Down A d) (sz : depth (.all A) ≤ 1000) :
    Down (.all A) (max d (5*T) + 12) := StateFamily.downAll view a sz

theorem Up.raise (a : Up A d) (l : d ≤ h) : Up A h := StateFamily.Up.raise view a l

theorem Down.raise (a : Down A d) (l : d ≤ h) : Down A h := StateFamily.Down.raise view a l

theorem upNot (a : Down A d) (sm : depth (N A) ≤ 1000) :
    Up (N A) (max d (3*T)+200) := StateFamily.upNot view a sm

theorem downNot (a : Up A d) (sm : depth (N A) ≤ 1000) :
    Down (N A) (max d (8*T)+82000) := StateFamily.downNot view a sm

theorem upAnd (a : Up A d) (b : Up B h) (sm : depth (andF A B) ≤ 1000) :
    Up (andF A B) (max (max d h) (8*T)+165000) := StateFamily.upAnd view a b sm

theorem downAnd (a : Down A d) (b : Down B h) (sm : depth (andF A B) ≤ 1000) :
    Down (andF A B) (max (max d h) (8*T)+165000) := StateFamily.downAnd view a b sm

theorem upEx {A : HF.Formula (r+1)} (a : Up A d) (sm : depth (ex A) ≤ 1000) :
    Up (ex A) (max d (8*T)+83000) := StateFamily.upEx view a sm

end Cross.High

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
