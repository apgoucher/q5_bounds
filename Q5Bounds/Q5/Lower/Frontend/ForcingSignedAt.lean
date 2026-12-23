import Q5Bounds.Q5.Lower.Frontend.ForcingSignedOperation

/-! Using the defining membership law at an actual point. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
open Q5Bounds.DoughertyJech.Embeddings.Relations (formula resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open Order.Compose (Hit Goal done)
open GroundRules (Rule Ready)
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {P Q : HF.Formula n} {e H U V A B R A' B' R' x y z : Fin n}
    {i : Basic}

namespace Calc
open Q5Bounds.Frontend.SetProof.Order (added extra)
open private compose from Q5Bounds.Q5.Lower.Frontend.ForcingSignedPair

structure Reads (Γ : List (HF.Formula n)) (A x y : Fin n) (k : Nat) : Prop where
  hit : Pf Γ (entry A x y) k
  unique : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ t, Pf Δ (entry (f A) (f x) t) 144 → Pf Δ (.eq t (f y)) k

theorem Reads.map (a : Reads Γ A x y k) (j : Force.extend f Γ Δ) :
    Reads Δ (f A) (f x) (f y) k :=
  ⟨carry j a.hit,fun i => a.unique (Force.comp j i)⟩

theorem chain {Z : HF.Formula n} {a b : Nat}
    (l : Reading Γ P Q a k) (r : Reading Γ Q Z b d) (s : a ≤ 2^240) (t : b ≤ 2^240) :
    Reading Γ P Z (max a b) (max k d+4) :=
  ⟨l.left.trans (Nat.le_max_left _ _), r.right.trans (Nat.le_max_right _ _),
    compose (l.left.trans s) (r.right.trans t) l.read r.read,
    Force.pad (compose (r.right.trans t) (l.left.trans s) r.write l.write) (by omega)⟩

theorem atValue (law : Pf Γ (output i U A B R) 0) (lo : Pf Γ (.mem x U) k) :
    Reading Γ (payload (formula i) x U A B) (.mem x R) 128 (k+120) := by
  let F := payload (formula i) x U A B
  have sm : depth F ≤ 128 := (depth_rename ..).le.trans ((formulaSize i).trans (by decide))
  have b := outputAt law x
  have low := ((b.left.under (.mem x R)).ap (get (d:=0) List.mem_cons_self)).right
  have z := (b.right.under F).ap
    (((done (extra F lo)).leftRight (done (get (d:=0) List.mem_cons_self))) b.right.assume.size)
  refine ⟨sm,of_decide_eq_true rfl,?_,?_⟩
  · exact Force.pad ((done z.pf).imp (by simp only [depth]; omega)) (by omega)
  · have q : depth ((HF.Formula.mem x R).imp F) ≤ 430 := by simp only [depth]; omega
    exact Force.pad ((done low.pf).imp q) (by omega)

end Calc

theorem Scope.grow (s : Scope Γ e H U V h) (hd : h ≤ d) : Scope Γ e H U V d := by
  obtain ⟨a,b⟩ := s.tags.witness
  refine ⟨⟨s.tags.graph,s.tags.box.grow hd,s.tags.paid.trans hd,s.tags.pair,
    ⟨a,Force.pad b hd⟩,Force.pad s.tags.down hd,?_⟩,s.left.grow hd,s.right.grow hd,
    Force.pad s.linked hd,Force.pad s.small hd,s.paid.trans hd,s.sep,fun j x sub => Force.pad (s.subs j x sub) hd⟩
  intro i
  obtain ⟨x,y,z,t,u,v⟩ := s.tags.bits i
  exact ⟨x,y,Force.pad z hd,Force.pad t hd,Force.pad u hd,Force.pad v hd⟩

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
