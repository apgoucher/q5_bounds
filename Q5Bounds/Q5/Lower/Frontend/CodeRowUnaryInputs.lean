import Q5Bounds.Q5.Lower.Frontend.CodeRowBinderAlignAssignment
import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftWeaken

/-! # Installing the row tests with the actual decoder laws

The choice of a head is made after the scanner is installed. The marked
graph is obtained in that extension, on the same satisfaction and term
tables that occur in the parsed proof.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary
open Q5Bounds.Q5.Lower
open LaverWA0
open MP.Witness (fork into)
open Recognize (site)
open Row.Rejection (funding additional tableOf registered)
open Rejection.Probe (Tester)
open Rejection.Probe.Logic (Paid)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

theorem start (i : Fin 17) : Force.extend id (tableOf registered) (initial i) := by
  intro p hp
  rw [renameId]
  exact .tail _ (.tail _ hp)

theorem seed (i : Fin 17) : Force.extend id Rejection.seeded (initial i) := by
  intro p hp
  rw [renameId]
  rcases List.mem_cons.mp hp with rfl|h
  · exact List.mem_cons_self
  exact .tail _ (.tail _ (Rejection.keepTable p h))

namespace Generalization
open private toRow from Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryGeneralize

theorem fees : Paid parsed additional := by
  have e := Force.comp (Force.comp (start 2) (into (initial 2) 4))
    (into (fork (initial 2) 4) 1)
  have i := Force.comp e (Force.addContext (opened (initial 2) 4) (atAll loc 0))
  exact funding.map (Force.comp i (into hypotheses (loc 10)))

def Rows : Prop :=
  ∀ Δ, Force.extend id parsed Δ → Force.extend packet Rejection.seeded Δ → Paid Δ additional →
    Tester MatrixEval.RejectPath.Unary.bad Δ packet →
    Alignment.AtZero Δ (packet (site 2)) (packet (site 4)) (packet (site 3)) 3 2 0

theorem Rows.checked (p : Rows) : UnderTest := by
  intro Δ e test
  have i : Force.extend packet Rejection.seeded parsed := Force.comp toRow (into hypotheses (loc 10))
  have v := Force.comp i e
  have b := fees.map e
  intro m Θ g ex
  exact Alignment.fromParsed e (Alignment.reindex
    (b.tests _ List.mem_cons_self) (b.tests _ (.tail _ List.mem_cons_self)) b.adjoin)
    (p Δ e v b test) ex

end Generalization
end Q5Bounds.Frontend.SetProof.Row.Unary
end
