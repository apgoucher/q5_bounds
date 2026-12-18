import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeMap
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeCard
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeDomain
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeNormal
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnOrder
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnFilter
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnNormal

/-! # Upward preservation of the complete huge-cardinal assertion

Each of the two existential witnesses can be retained literally. The
universal tests for arbitrary ambient subsets and functions use the
old representatives provided by the common bound and upper powers. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross.High
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (T)
variable {r d h : Nat} {A B : HF.Formula r} {G : HF.Formula (r+1)}

private def SmallUp (A : HF.Formula r) (d : Nat) := depth A ≤ 1000 → Up A d

private theorem ready (a : Up A d) : SmallUp A d := by
  intro _ n Γ α D S p c σ s pt ns yes
  exact a s pt ns yes

private theorem join (a : SmallUp A d) (b : SmallUp B h) :
    SmallUp (andF A B) (max (max d h) (8*T)+165000) := by
  intro sm n Γ α D S p c σ s pt ns yes
  have sz := sm
  rw [GraphKit.depth_and] at sz
  exact upAnd (a (by omega)) (b (by omega)) sm s pt ns yes

private theorem witness (g : SmallUp G d) : SmallUp (ex G) (max d (8*T)+83000) := by
  intro sm n Γ α D S p c σ s pt ns yes
  have sz := sm
  rw [GraphKit.depth_ex] at sz
  exact upEx (g (by omega)) sm s pt ns yes

theorem upHuge (i j : Fin r) : Up (Superhuge.hugeAt i j) (239*T) := by
  have sm : depth (Superhuge.hugeAt i j) ≤ 1000 := by
    change depth (SetArithmetic.rename (SetArithmetic.two i j) (Superhuge.hugeAt 0 1)) ≤ 1000
    rw [GraphKit.depth_rename]
    decide +kernel
  have dom : Up (Superhuge.domain 1 i.succ.succ j.succ.succ) (210*T) :=
    upDomain 1 i.succ.succ j.succ.succ (fun x y => downOrderType x y guardOrder)
  have measure := join (ready dom)
    (join (ready (upUltra (0 : Fin (r+2)) 1))
      (join (ready (upFine 0 j.succ.succ))
        (join (ready (upComplete 0 i.succ.succ guardMap downMap))
          (ready (upNormal 0 j.succ.succ guardMap downMap)))))
  intro n Γ α D S p c σ s pt ns yes
  exact Force.pad (join (ready (upMem i j))
    (join (ready (upCard i guardBijection))
      (join (ready (upCard j guardBijection)) (witness (witness measure))))
    sm s pt ns yes) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection.Cross.High
end
