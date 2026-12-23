import Q5Bounds.Q5.Lower.Frontend.ForcingRetainedTables

/-! # Combining the two pins with the ten table witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two)
open GraphKit
open Force
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open Pin (P)
open Order.Compose (Ground)
open GraphKit.Orders (cutF)

namespace Five
variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}
  {f : Fin 19 → Fin n} {d q N z : Fin n}

/-- Deductions obtained from the four witnesses returned by the allocation. -/
structure Remaining (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (d q N z : Fin n) :
    Prop where
  middle : Pf Γ (Pin.test (f 8) (f 2) (f 3) (f 10) d) P
  last : Pf Γ (Pin.test (f 4) (f 0) (f 1) (f 10) q) P
  vq : Pf Γ (.mem q (f 0)) P
  qd : Pf Γ (cutF q (f 15) d) P
  names : Pf Γ (rename (two N (f 16)) NameTests.nameSet) (P-48)
  check : Pf Γ (inputAt z (f 18)) P
  live : Pf Γ (.mem z N) P

def graphMap (f : Fin 19 → Fin n) := f ∘ shiftSlots 9 10 ∘ Fin.castSucc

theorem graphFacts (i : Force.extend f (context Ω) Γ) :
    Pf Γ (rename (graphMap f) anchor) 0 ∧ Pf Γ (rename (graphMap f) matrix) 0 := by
  have j := Force.comp (extension Ω) i
  have h : Pf Γ (rename ((f ∘ shiftSlots 9 10) ∘ Fin.castSucc) anchor) 0 := by
    rw [← Line.rename_comp]
    exact get (j _ (.tail _ List.mem_cons_self))
  have k : Pf Γ (rename ((f ∘ shiftSlots 9 10) ∘ Fin.castSucc) matrix) 0 := by
    rw [← Line.rename_comp]
    exact get (j _ List.mem_cons_self)
  exact ⟨h,k⟩

theorem complete (i : Force.extend f (context Ω) Γ)
    (g : Ground Γ) (r : Remaining Γ f d q N z) :
    Pf Γ (rename (fun _ => f 18) (chosen R)) (P+974) := by
  let w := slots f d q N z
  obtain ⟨a,b⟩ := graphFacts i
  change Pf Γ (rename (f ∘ shiftSlots 9 10 ∘ Fin.castSucc) anchor) 0 at a
  change Pf Γ (rename (f ∘ shiftSlots 9 10 ∘ Fin.castSucc) matrix) 0 at b
  rw [← graphSlots f d q N z] at a b
  have t := tables i
  have s : Pin.Steps Γ w :=
    ⟨g,a,r.middle,r.last,r.vq,r.qd⟩
  have u : Pin.Witnesses Γ w :=
    ⟨s,t.pins,t.lastSets r.names,r.check,r.live⟩
  exact pad (pack (g:=w) (fun _ h => h) u b) (by decide)

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
