import Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
import Q5Bounds.Q5.Lower.Frontend.CodeComposeLogic

/-! # Introducing and specializing the pin test inside a set proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (cutF dep_cut)
open Force (Pf K get ap pad carry)
open Order.Compose (Hit Goal done)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d k : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {A B C D S W e c q p t y : Fin n}

def test (B D W e q : Fin n) : HF.Formula n :=
  rename (Atomic.five B D W e q) pinnedF

theorem tiny (B D W e q : Fin n) : depth (test B D W e q) ≤ 430 :=
  (depth_rename ..).le.trans (pinnedDepth.trans (by decide))

theorem move (h : Pf Γ (test B D W e q) d) (i : Force.extend f Γ Δ) :
    Pf Δ (test (f B) (f D) (f W) (f e) (f q)) d := by
  have l := carry i h
  rw [test,Line.rename_comp,Atomic.mapFive] at l
  exact l

private theorem normal (B D W e q : Fin n) :
    test B D W e q =
      .all (.imp (.mem 0 B.succ) (.all (.imp (.mem 0 D.succ.succ)
        (.imp (entry W.succ.succ 0 q.succ.succ) (.imp (entry W.succ.succ 0 1)
          (.all (.imp (entry e.succ.succ.succ 2 0) (entry W.succ.succ.succ 1 0)))))))) :=
  rfl

/-- A pointwise proof under the five assumptions suffices. -/
theorem close (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
    Force.extend f Γ Δ → ∀ p t y, HF.Formula.mem p (f B) ∈ Δ →
    HF.Formula.mem t (f D) ∈ Δ → entry (f W) t (f q) ∈ Δ →
    entry (f W) t p ∈ Δ → entry (f e) p y ∈ Δ → Pf Δ (entry (f W) t y) d) :
    Pf Γ (test B D W e q) (d+22) := by
  suffices a : Goal Γ (test B D W e q) (d+22) from a (tiny ..)
  rw [normal]
  apply Goal.all
  apply Goal.imp
  apply Goal.all
  apply Goal.imp
  apply Goal.imp
  apply Goal.imp
  apply Goal.all
  apply Goal.imp
  apply done
  apply body (f := Fin.succ ∘ Fin.succ ∘ Fin.succ) _ 2 1 0
  · exact .tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))
  · exact .tail _ (.tail _ (.tail _ List.mem_cons_self))
  · exact .tail _ (.tail _ List.mem_cons_self)
  · exact .tail _ List.mem_cons_self
  · exact List.mem_cons_self
  · intro u hu
    rw [←Line.rename_comp,←Line.rename_comp]
    exact .tail _ (List.mem_map_of_mem (.tail _ (.tail _ (.tail _
      (List.mem_map_of_mem (.tail _ (List.mem_map_of_mem hu)))))))

theorem applyAt (h : Pf Γ (test B D W e q) d) (vp : Pf Γ (.mem p B) k)
    (vt : Pf Γ (.mem t D) k) (tq : Pf Γ (entry W t q) k)
    (tp : Pf Γ (entry W t p) k) (ep : Pf Γ (entry e p y) k) :
    Pf Γ (entry W t y) (max d k + 11) := by
  have a := Hit.mk h (tiny ..)
  rw [normal] at a
  have b : Hit Γ (.imp (.mem p B) (.all (.imp (.mem 0 D.succ)
        (.imp (entry W.succ 0 q.succ) (.imp (entry W.succ 0 p.succ)
          (.all (.imp (entry e.succ.succ p.succ.succ 0) (entry W.succ.succ 1 0)))))))) (d+2) :=
    a.atSlot p
  have x : Hit Γ (.imp (.mem t D) (.imp (entry W t q) (.imp (entry W t p)
      (.all (.imp (entry e.succ p.succ 0) (entry W.succ t.succ 0))))))
      (max (d+2) k + 1 + 2) := (b.ap vp).atSlot t
  have z := (((x.ap vt).ap tq).ap tp).atSlot y
  rw [rename,Order.renameEntry,Order.renameEntry] at z
  exact pad (z.ap ep).pf (by omega)

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.Pin
end
