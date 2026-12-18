import Q5Bounds.Q5.Lower.Frontend.CodeGroundSite

/-! # Supplying extra Separation rules to the final proof row

Ground registrations are available to the site and graph arguments.
Each additional five-slot test of the decoder also needs the forcing
proof of its Separation instance. The lookup inputs stay in place.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0
open GraphKit (depth)
open CodeInduction

variable {ps : List (HF.Formula 5)} {Ω : List (HF.Formula 1)}

def rows (ps : List (HF.Formula 5)) := ps.map RawSeparate.sepF ++ Mono.laws

theorem openedRows (ps : List (HF.Formula 5)) :
    Row.Rejection.rowOf (rows ps) = Mono.Extra.row (ps ++ [Mono.test]) := by
  rw [Row.Rejection.rowOf,rows,Mono.Extra.row,List.map_append,List.map_append,
    List.map_map,List.append_assoc]
  rfl

theorem retainTests (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :
    ∀ p ∈ ps ++ [Mono.test], closedAtInput (Filter.law p) ∈ baseList (Mono.Extra.install ps Ω) := by
  intro p hp
  rcases List.mem_append.mp hp with i | i
  · exact .tail _ (.tail _ (List.mem_append_right _ (Mono.Extra.contains ps Ω _ i)))
  · obtain rfl := List.mem_singleton.mp i
    exact .tail _ List.mem_cons_self

theorem withTests (s : ∀ p ∈ ps, depth p ≤ 210)
    (i : Nonempty (Plan (Mono.Extra.install ps Ω)))
    (o : Orders (Joint.augment (baseList (Mono.Extra.install ps Ω))))
    (tests : Row.Rejection.TestsFor (rows ps)) :
    SetupProofs (withCollection (base (full (Joint.augment
      (baseList (Mono.Extra.install ps Ω)))))) (Mono.Extra.row (ps ++ [Mono.test])) := by
  obtain ⟨p⟩ := i
  have t := tests.remaining
  rw [openedRows] at t
  refine Mono.Extra.assemble ?_ (retainTests ps Ω) (p.complete o) o t
  intro u hu
  rcases List.mem_append.mp hu with j | j
  · exact s _ j
  · obtain rfl := List.mem_singleton.mp j
    exact DecoderArithmetic.Monotone.small

/-- Both types of registration in one input. -/
def register (rs : List GroundRules.Rule) (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :=
  Mono.Extra.install ps (GroundRules.install rs Ω)

theorem registered (rs : List GroundRules.Rule) (s : ∀ p ∈ ps, depth p ≤ 210)
    (b : Background Ω) : Background (register rs ps Ω) :=
  Mono.Extra.background (fun p i => (s p i).trans (by decide)) (GroundRules.background rs b)

theorem available (rs : List GroundRules.Rule) (ps : List (HF.Formula 5)) (Ω : List (HF.Formula 1)) :
    GroundRules.Ready (atSite (target (register rs ps Ω))) (GroundRules.image :: rs) :=
  GroundRules.lookupAt (fun _ i => List.mem_append_right _ (GroundRules.installed i Ω))

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup
end
