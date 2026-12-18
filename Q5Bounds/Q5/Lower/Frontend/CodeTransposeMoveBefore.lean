import Q5Bounds.Q5.Lower.Frontend.CodeTransposeRead

/-! # A missing key cannot precede an existing key or itself

These contradictions exclude the new row when reading the earlier
outputs after adjoining a pair to the candidate graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf N ap get pad)
open Q5Bounds.Frontend.SetProof.Order (EqEnv)
open Order.Compose (Hit)
variable {n : Nat} {Γ : List (HF.Formula n)} {G τ β i x u a : Fin n}

theorem notEarlier (E : EqEnv Γ) (g : Pf Γ (Table.admissible G τ β) 0)
    (absent : Pf Γ (N (ex (entry G.succ i.succ 0))) 0)
    (h : Pf Γ (entry G x u) 0) (p : Pf Γ (.mem a x) 0) (q : Pf Γ (.eq a i) 24) :
    Pf Γ .bot 20000 := by
  have ix := ap (E.mem q (E.refl x)) p
  have graph := Hit.mk g ((Table.depGraph ..).le.trans (by decide))
  have row : Hit Γ (andF (.mem x τ) (andF (.mem u τ)
      (andF (Table.initial G x) (Table.value G β x u)))) 5 :=
    ((graph.atSlot x).atSlot u).ap h
  have found : Hit Γ (ex (entry G.succ i.succ 0)) 80 :=
    (row.right.right.left.atSlot i).ap ix
  exact pad (ap absent found.pf) (by decide)

theorem notSelf (E : EqEnv Γ) (irr : Order.closed n Table.noSelf ∈ Γ)
    (p : Pf Γ (.mem a i) 0) (q : Pf Γ (.eq a i) 24) : Pf Γ .bot 20000 := by
  have ii := ap (E.mem q (E.refl i)) p
  have law : Hit Γ (.all (N (.mem 0 0))) 0 := ⟨get irr,of_decide_eq_true rfl⟩
  exact pad (ap (law.atSlot i).pf ii) (by decide)

end Q5Bounds.Frontend.SetProof.Greatest.Permutation.Mixed
end
