import Q5Bounds.Q5.Lower.Frontend.CodeFamilySiteData
import Q5Bounds.Q5.Lower.Frontend.CodeNameLevel

/-! # Reading the two levels and the numbers from the last-height graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilySite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open GraphKit.Orders (regularF carrierF)
open Force (Pf K Site get ap pad carry comp progressSite)
open Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_comp Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {κ L W t M : Fin n} {q : HF.Formula n}

open Q5Bounds.Frontend.SetProof.Order
open Q5Bounds.Theory (ordinalFormula)
open private Given Given.mk Given.pf Given.size Given.left Given.right Given.split
  from Q5Bounds.Q5.Lower.Frontend.CodeOrderRegular

structure Head (Γ : List (HF.Formula n)) (w : Site n) (t : Fin n) : Prop where
  ground : Ground Γ
  height : Pf Γ (atHeight t) 24
  carrier : Pf Γ (describes carrierF w.carrier t) 72
  names : Pf Γ (rename (two w.names t) GraphKit.NameTests.nameSet) 96

theorem Head.map (h : Head Γ w t) (i : Force.extend f Γ Δ) :
    Head Δ (w.map f) (f t) := by
  have j := carry i h.height
  have c := carry i h.carrier
  have b := carry i h.names
  rw [atHeight,Line.rename_comp] at j
  rw [describes,Line.rename_comp,SetArithmetic.two_map] at c
  rw [Line.rename_comp,SetArithmetic.two_map] at b
  exact ⟨h.ground.map i,j,c,b⟩

def graph := GraphKit.Premise.data GraphKit.Orders.both
  (GraphKit.Clause.laws Source.Forcing.Realize.tests.clauses)

def link (a : Fin 8 → Fin n) (t : Fin n) :=
  andF (.eq (a 6) t) (rename a graph)

private theorem omegaField (a : Fin 8 → Fin n) :
    rename a (GraphKit.Premise.atIndex GraphKit.Premise.aboveOmega 1) = above (a 1) := by
  rw [GraphKit.Premise.atIndex,Line.rename_comp]
  rfl

/-- The equality at the front of the graph moves the last link alone.
The site carrier and name set stay at t. -/
theorem Head.fromGraph {a : Fin 8 → Fin n} (h : Head Γ w t)
    (r : Pf Γ (link a t) 0) (size : depth (link a t) ≤ 710)
    (sm : price q + 64 ≤ K) (body : Use Γ w q d) : Pf Γ q (8192+d+96) := by
  have root := Given.mk r size
  have eq : Pf Γ (.eq (a 6) t) 24 := Given.pf (Given.left root)
  have g := Given.right root
  have k := Given.left (Given.split (Given.left (Given.split g)))
  rw [GraphKit.Premise.atIndex,Line.rename_comp] at k
  have st : Pf Γ (rename (fun _ => a 1) GraphKit.stage) 5000 :=
    pad (Given.pf (Given.left (Given.split k))) (by decide)
  have reg : Pf Γ (regularF (a 1)) 8192 :=
    pad (Given.pf (Given.left (Given.split (Given.right (Given.split k))))) (by decide)
  have hi := ap (h.ground.equality.lastRegular t) h.height
  have shown := Hit.mk hi (Order.Compose.small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at shown
  have ord : Pf Γ (ordinalFormula t) 4507 := shown.left.pf
  have tail := Given.right (Given.split g)
  have c := Given.left (Given.split tail)
  have c₂ := Given.right (Given.split c)
  have c₃ := Given.right (Given.split c₂)
  have c₄ := Given.right (Given.split c₃)
  have tr {x y : Fin 8} {i j : Nat} (q : Pf Γ (.mem (a y) t) i)
      (l : Given Γ (rename a (.mem x y)) j) := trans ord q (Given.pf l)
  have vb : Pf Γ (.mem (a 5) (a 6)) 168 := Given.pf (Given.right (Given.split c₄))
  have v₅ := ap (h.ground.equality.mem (h.ground.equality.refl (a 5)) eq) vb
  have v₄ := tr (y:=5) v₅ (Given.left (Given.split c₄))
  have v₃ := tr v₄ (Given.left (Given.split c₃))
  have v₂ := tr v₃ (Given.left (Given.split c₂))
  have v₁ := tr v₂ (Given.left (Given.split c))
  have upper := NameLevel.ofStage st (pad ord (by decide)) (pad v₁ (by decide))
  have fixed := Given.right (Given.split (Given.right (Given.split tail)))
  have lev := Given.pf (Given.left (Given.split (Given.left (Given.split fixed))))
  rw [Line.rename_comp,SetArithmetic.two_map] at lev
  have nums := Given.pf (Given.left (Given.split (Given.right (Given.split fixed))))
  rw [omegaField] at nums
  have b : Basis Γ w (a 1) (a 7) t :=
    ⟨h.ground,reg,pad lev (by decide),pad hi (by decide),pad v₁ (by decide),
      pad h.carrier (by decide),pad h.names (by decide)⟩
  exact b.withSets (pad nums (by decide)) (pad upper.pf (by decide)) sm body

end Q5Bounds.Frontend.SetProof.Decide.FamilySite
end
