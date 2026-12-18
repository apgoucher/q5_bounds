import Q5Bounds.Q5.Lower.Frontend.CodeGroundList
import Q5Bounds.Q5.Lower.Frontend.CodeJointLookup
import Q5Bounds.Q5.Lower.Frontend.CodeJointFreeze
import Q5Bounds.Q5.Lower.Frontend.ForcingJointOrdinal

/-! # Ground rules at the reflection sites

The image law is already installed by the lookup construction. Extend
a family by that rule at the site without paying for a second copy.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GroundRules
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Search.Reflection.Operation Search.Reflection.Operation.Forward
open Joint
open Force (Pf)
open SetArithmetic (rename three)

variable {n d : Nat} {Γ : List (HF.Formula n)} {X : HF.Formula n}
  {rs : List Rule} {Ω : List (HF.Formula 1)}

def image : Rule := Rule.separate Symmetry.Image.body (by decide) Symmetry.Image.bodyDepth

theorem lookupAt (i : ∀ r ∈ rs, closedAtInput r.sentence ∈ Ω) :
    Ready (atSite (Lookup.target Ω)) (image :: rs) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | j
  · exact Symmetry.Image.retained _
  · have a : closedAtInput r.sentence ∈ Joint.augment (Lookup.baseList Ω) :=
      .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ (i r j)))))
    exact extraAt (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_append_right _ (.tail _ a)))))))

theorem lookup (rs : List Rule) (Ω : List (HF.Formula 1)) :
    Ready (atSite (Lookup.target (install rs Ω))) (image :: rs) :=
  lookupAt (fun _ hr => installed hr Ω)

theorem atCondition (rs : List Rule) (Ω : List (HF.Formula 1)) (R : HF.Formula 6) :
    Ready (Prepared.localAt (Lookup.target (install rs Ω)) R) (image :: rs) :=
  (lookup rs Ω).map (Select.localExtension _ R)

theorem atHead (rs : List Rule) (Ω : List (HF.Formula 1)) :
    Ready (Prepared.Bearing.HeadSite.expanded (Lookup.target (install rs Ω))) (image :: rs) :=
  (lookup rs Ω).map (Select.headExtension _)

open Order.Compose.Joint.Ordinals (outer inner claimDepth)
open Line.Ground (inductionF)

def left : Rule := Rule.induct outer (by decide) ((claimDepth 0).trans (by decide))
def right : Rule := Rule.induct inner (by decide) (by decide)

/-- The existing ordinal comparison input is a two-rule registration. -/
theorem comparison (Ω : List (HF.Formula 1)) :
    install [left,right] Ω = Order.Compose.Joint.Ordinals.insert Ω := rfl

theorem comparisonAtHead (Ω : List (HF.Formula 1)) :
    Ready (Prepared.Bearing.HeadSite.expanded
      (Lookup.target (Order.Compose.Joint.Ordinals.insert Ω))) [image,left,right] :=
  atHead [left,right] Ω

/-- The three openings cost 8, 0 and 2 respectively. The graph and
comparison arguments can be chosen after extending the 19-slot site. -/
theorem Ready.withImageComparison (h : Ready Γ [image,left,right])
    (B g F H x : Fin n) (a : Pf
      (ex (Symmetry.Image.describe B.succ g.succ F.succ H.succ 0) ::
       rename Fin.elim0 (inductionF outer) ::
       rename (Fin.cases x Fin.elim0) (inductionF inner) :: Γ) X d) :
    Pf Γ X (8+d) := by
  rw [← Symmetry.Image.schemaAt] at a
  let i : Use [image,left,right] n := ⟨image,.head _,Fin.cases B (three g F H)⟩
  let j : Use [image,left,right] n := ⟨left,.tail _ (.head _),Fin.elim0⟩
  let l : Use [image,left,right] n := ⟨right,.tail _ (.tail _ (.head _)),Fin.cases x Fin.elim0⟩
  apply h.dischargeAt [i,j,l] _ a
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact le_rfl
  rcases List.mem_cons.mp hu with rfl | hu
  · exact Nat.zero_le _
  obtain rfl := List.mem_singleton.mp hu
  exact (by decide : 2*1 ≤ 8)

end Q5Bounds.Frontend.SetProof.GroundRules
end
