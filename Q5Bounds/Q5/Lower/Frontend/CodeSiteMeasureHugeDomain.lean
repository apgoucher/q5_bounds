import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureHugeSubset
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureReturnRules
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrder
import Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureResidueDomain

/-! The two directions of the domain equivalence have different bounds
on the quantified argument. A member of the domain is old, and so is
any subset of the upper cardinal, up to equality at a refinement. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open GraphKit (depth)
open Force (T pad)
open Superhuge (subset orderType)

namespace Cross.High
open private Cross.split Cross.merge from Q5Bounds.Q5.Lower.Frontend.CodeSiteRankCollectionPair
open private Cross.entrySize from Q5Bounds.Q5.Lower.Frontend.CodeSiteMeasureGraphOrder
variable {r : Nat}

private theorem upEquivalence {G H : HF.Formula (r+1)}
    (sm : depth (.all (Superhuge.both G H)) ≤ 1000)
    (g : Guard G) (h : Guard H) (a : Up G (160*T)) (b : Up H (160*T))
    (c : Down G (190*T)) (d : Down H (190*T)) :
    Up (.all (Superhuge.both G H)) (210*T) := by
  intro n Γ α D S p z σ s pt ns yes
  obtain ⟨left,right⟩ := Cross.split (G:=G.imp H) (H:=H.imp G) s.old (s.valid pt) sm yes
  have size := sm
  rw [depth,Superhuge.both,GraphKit.depth_and] at size
  have sz₁ : depth (.all (G.imp H)) ≤ 1000 := by rw [depth]; omega
  have sz₂ : depth (.all (H.imp G)) ≤ 1000 := by rw [depth]; omega
  have t := Up.take (upGuard g c b sz₁) sz₁ s pt ns left
  have u := Up.take (upGuard h d a sz₂) sz₂ s pt ns right
  exact pad (Cross.merge (G:=G.imp H) (H:=H.imp G) s.last.order pt.live sm t u) (by decide)

private theorem smallDomain (i j l : Fin r) :
    depth (Superhuge.domain i j l) ≤ 1000 := by
  have bound := bijectiveSize 0 j.succ.succ (0 : Fin (r+1)).succ
  simp only [Superhuge.domain,Superhuge.both,subset,orderType,GraphKit.depth_and,
    GraphKit.depth_ex,Cross.entrySize,depth]
  omega

private theorem downSubset (i j : Fin r) : Down (subset i j) (12*T) :=
  Down.raise (downAll (downImp (upMem 0 i.succ) (downMem 0 j.succ)
    (of_decide_eq_true rfl)) (of_decide_eq_true rfl)) (by decide)

theorem upDomain (i j l : Fin r)
    (downOrd : ∀ {m} (x y : Fin m), Down (orderType x y) (180*T)) :
    Up (Superhuge.domain i j l) (210*T) := by
  have sm := smallDomain i j l
  have h : depth (andF (subset 0 l.succ) (orderType 0 j.succ)) ≤ 1000 := by
    unfold Superhuge.domain Superhuge.both at sm
    rw [depth,GraphKit.depth_and,depth] at sm
    omega
  have sz : depth (orderType 0 j.succ) ≤ 1000 := by rw [GraphKit.depth_and] at h; omega
  intro n Γ α D S p c σ s pt ns yes
  exact upEquivalence sm (liftGuard (guardMem i)) (guardSubsetAnd l sz)
    (Up.raise (upMem 0 i.succ) (by decide))
    (Up.raise (upAnd (liftUp (SeedTests.upSubset 0 l.succ))
      (liftUp (upOrderType 0 j.succ)) h) (by decide))
    (Down.raise (downMem 0 i.succ) (by decide))
    (Down.raise (downAnd (downSubset 0 l.succ) (downOrd 0 j.succ) h) (by decide)) s pt ns yes

end Cross.High
end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing.Collection
end
