import Q5Bounds.Q5.Lower.Frontend.ForcingRetainedTables

/-! # Discharging the first projection and all ten table witnesses -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private chosenRoom from Q5Bounds.Q5.Lower.Frontend.ForcingBearingGraph
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
open Pin (P)
open Order.Compose (Ground renCut)
open GraphKit.Orders (cutF dep_cut)

namespace Five
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n} {c d q N z : Fin n}

/-- Remaining construction fields. The earlier cut c of d is locally
bound and does not have to be included in the allocation. -/
structure Remaining (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) (d q N z : Fin n) :
    Prop where
  middle : Pin.Rules Γ (f 17) (f 8) (f 6) (f 2) (f 7) (f 3) (f 10) d (f 11) (f 13)
  last : Pin.Rules Γ (f 8) (f 4) (f 2) (f 0) (f 3) (f 1) (f 10) q (f 12) (f 15)
  vd : Pf Γ (.mem d (f 2)) P
  vq : Pf Γ (.mem q (f 0)) P
  qd : Pf Γ (cutF q (f 15) d) P
  names : Pf Γ (rename (two N (f 16)) NameTests.nameSet) (P-48)
  check : Pf Γ (inputAt z (f 18)) P
  live : Pf Γ (.mem z N) P

theorem Remaining.map {g : Fin n → Fin m} (r : Remaining Γ f d q N z)
    (i : Force.extend g Γ Δ) :
    Remaining Δ (g ∘ f) (g d) (g q) (g N) (g z) := by
  have h := carry i r.qd
  rw [renCut] at h
  have a := carry i r.names
  rw [Line.rename_comp,SetArithmetic.two_map] at a
  have b := carry i r.check
  rw [inputAt,Line.rename_comp,SetArithmetic.three_map] at b
  exact ⟨fun j => r.middle (Force.comp i j),fun j => r.last (Force.comp i j),
    carry i r.vd,carry i r.vq,h,a,b,carry i r.live⟩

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

private theorem packAt (i : Force.extend f (context Ω) Γ)
    (g : Ground Γ) (r : Remaining Γ f d q N z) (dc : Pf Γ (cutF d (f 13) c) P) :
    Pf Γ (rename (fun _ => f 18) (chosen R)) (P+926) := by
  let w := slots f d q N z
  obtain ⟨a,b⟩ := graphFacts i
  change Pf Γ (rename (f ∘ shiftSlots 9 10 ∘ Fin.castSucc) anchor) 0 at a
  change Pf Γ (rename (f ∘ shiftSlots 9 10 ∘ Fin.castSucc) matrix) 0 at b
  rw [← graphSlots f d q N z] at a b
  have t := tables i
  have s : Pin.Steps Γ w (f 6) (f 7) c :=
    ⟨g,a,r.middle,r.last,r.vd,dc,r.vq,r.qd⟩
  have u : Pin.Witnesses Γ w (f 6) (f 7) c :=
    ⟨s,t.pins,t.lastSets r.names,r.check,r.live⟩
  exact pack (g:=w) (fun _ h => h) u b

private theorem closeProjection {x y : Fin n} {v : HF.Formula 1}
    (h : Pf Γ (ex (cutF d.succ x.succ 0)) P)
    (b : Pf (cutF d.succ x.succ 0 :: Γ.map (rename Fin.succ))
      (rename (fun _ => y.succ) v) (P+926))
    (sm : price v + 64 ≤ K) : Pf Γ (rename (fun _ => y) v) (P+974) := by
  have a : depth (ex (cutF d.succ x.succ 0)) ≤ 430 := by
    have i := dep_cut d.succ x.succ 0
    rw [depth_ex]
    omega
  have cap : price (rename (fun _ => y) v) + 64 ≤ K := by
    rw [price,depth_rename]
    exact sm
  exact h.exE (e := P+926) (by rw [Line.rename_comp]; exact b)
    (SetProof.Order.room a) cap

theorem complete (i : Force.extend f (context Ω) Γ)
    (g : Ground Γ) (r : Remaining Γ f d q N z) :
    Pf Γ (rename (fun _ => f 18) (chosen R)) (P+974) := by
  have hi : Pin.Cuts Γ (f 13) := (Pin.four g (graphFacts i).1).2.2.1
  have same : Force.extend id Γ Γ := by
    intro u h
    rw [renameId]
    exact h
  have exCut : Pf Γ (ex (cutF d.succ (f 13).succ 0)) P := hi same d
  let Δ := cutF d.succ (f 13).succ 0 :: Γ.map (rename Fin.succ)
  have j : Force.extend Fin.succ Γ Δ := fun _ a => .tail _ (List.mem_map_of_mem a)
  have k : Pf Δ (cutF d.succ (f 13).succ 0) P := get List.mem_cons_self
  have v := packAt (Force.comp i j) (g.map j) (r.map j) k
  exact closeProjection (d:=d) (x:=f 13) (y:=f 18) (v:=chosen R)
    exCut v (chosenRoom small)

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
