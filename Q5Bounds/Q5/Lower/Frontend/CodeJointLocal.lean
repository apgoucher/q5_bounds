import Q5Bounds.Q5.Lower.Frontend.CodeJointExtra
import Q5Bounds.Q5.Lower.Frontend.CodeJointMonotoneExtra

/-! # Using a ground filter at the chosen condition before height padding -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth_rename depth_ex)
open GraphKit (depth)
open SetArithmetic (rename)

open private Prepared.point Prepared.fiveFields from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private Prepared.bearingSize from Q5Bounds.Q5.Lower.Frontend.CodePreparedForce
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Force.trRename from Q5Bounds.Q5.Lower.Frontend.CodeSetForceProof

variable {Ω : List (HF.Formula 1)} {R : HF.Formula 6} {P : HF.Formula 5}

theorem Select.localExtension (Λ : List (HF.Formula 1)) (R : HF.Formula 6) :
    Force.extend Prepared.point (SetProof.atSite Λ) (Prepared.localAt Λ R) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      have e : Prepared.point ∘ (fun _ : Fin 1 => Fin.last 11) = Prepared.shiftSlots 1 5 :=
        funext (Fin.cases rfl fun i => i.elim0)
      rw [Line.rename_comp,e]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ ha)))

theorem Orders.separateLocal (r : Orders Ω) (s : depth P ≤ 9000)
    (h : closedAtInput (Filter.law P) ∈ Ω) (small : depth R ≤ 2^252) :
    Pf (Prepared.localAt (Operation.theory (full Ω)) R)
      (tr Prepared.location 0 Prepared.checkSlots (closedAtInput (RawSeparate.sepF P)))
      (60*T) := by
  let Λ := Operation.theory (full Ω)
  have h' := Prepared.fiveFields (Γ:=Prepared.localAt Λ R)
    (Prepared.bearingSize small) (.tail _ List.mem_cons_self)
  have a : AtEach (site (full Ω)) progressSite (RawSeparate.sepF P) (60*T) :=
    Select.Offers.separate (r.extraOffers s h)
      (checks (full Ω)).data (setupNumbers (checks (full Ω))).closed (s.trans (by decide))
  rw [closedAtInput,Force.trRename,
    show Prepared.checkSlots ∘ Fin.elim0 = Fin.elim0 from funext fun z => z.elim0]
  exact a (Select.localExtension Λ R) (p:=0) h'.2.2.1

def localLaws (ps : List (HF.Formula 5)) :=
  ps.map (fun p => closedAtInput (RawSeparate.sepF p))

theorem Orders.localFacts {ps : List (HF.Formula 5)} (r : Orders Ω)
    (s : ∀ p ∈ ps, depth p ≤ 9000)
    (h : ∀ p ∈ ps, closedAtInput (Filter.law p) ∈ Ω)
    (small : depth R ≤ 2^252) :
    ∀ u ∈ localLaws ps, depth u ≤ 2^246 ∧
      Pf (Prepared.localAt (Operation.theory (full Ω)) R)
        (tr Prepared.location 0 Prepared.checkSlots u) floorHeight := by
  intro u hu
  obtain ⟨p,i,rfl⟩ := List.mem_map.mp hu
  refine ⟨?_,pad (r.separateLocal (s p i) (h p i) small) (by decide)⟩
  have e := Mono.Extra.depthSeparation p
  rw [Order.closed,depth_rename] at e
  rw [closedAtInput,depth_rename,e]
  have t := s p i
  omega

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint
end
