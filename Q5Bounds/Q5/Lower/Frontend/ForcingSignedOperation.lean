import Q5Bounds.Q5.Lower.Frontend.ForcingSignedScope

/-! Separation, the enclosing graph, and a tagged elementary operation introduce one linked pair of sets with their exact defining equations. -/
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

open Source.Forcing.Realize (op)
open Q5Bounds.Frontend.SetProof.Order (added)
open GraphKit (NameTests)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

def output (i : Basic) (U A B R : Fin n) : HF.Formula n :=
  .all (value (.mem 0 R.succ) (andF (.mem 0 U.succ)
    (payload (formula i) 0 U.succ A.succ B.succ)))

theorem outputMap (f : Fin n → Fin m) : rename f (output i U A B R) =
    output i (f U) (f A) (f B) (f R) := by
  simp only [output,value,Line.rename_and,rename,renPayload]
  rfl

theorem payloadOp : payload (op i) U A B R = output i U A B R :=
  outputMap (i:=i) (U:=0) (A:=1) (B:=2) (R:=3) (NameTests.four U A B R)

theorem outputSize (i : Basic) (U A B R : Fin n) : depth (output i U A B R) ≤ 128 := by
  have a := formulaSize i
  simp only [output,value,payload,depth_and,depth,depth_rename]
  omega

theorem outputAt (law : Pf Γ (output i U A B R) 0) (x : Fin n) :
    Hit Γ (value (.mem x R) (andF (.mem x U) (payload (formula i) x U A B))) 2 := by
  have h := Hit.mk law ((outputSize ..).trans (by decide))
  unfold output at h
  have t := h.atSlot x
  simp only [value,Line.rename_and,rename,renPayload] at t
  exact t

theorem lower (law : Pf Γ (output i U A B R) 0) : Pf Γ (subF U R) 96 := by
  let P := HF.Formula.mem 0 R.succ
  let j := added P Γ
  have l := carry j law
  rw [outputMap] at l
  have h := (outputAt l 0).left.ap (get (d:=0) List.mem_cons_self)
  exact Force.pad ((done h.left.pf).imp.all (of_decide_eq_true rfl)) (by decide)

theorem separate (a : GroundRules.Ready Γ Collection.rules) (i : Basic) (U A B : Fin n) :
    Pf Γ (ex (output i U.succ A.succ B.succ 0)) 8 := by
  have h := a.separate (P:=formula i) (a:=by decide) (s:=Collection.Paid.opSmall i)
    (ruleIn i) U (three U A B)
  simp only [PathSeparate.schema,Line.rename_ex,Line.rename_and,rename,Line.rename_comp] at h
  have eq : Fin.cases (0:Fin (n+2)) (Fin.succ ∘
      Fin.cases 0 (Fin.succ ∘ Fin.cases U (three U A B))) ∘ PathSeparate.indices 3 =
      NameTests.four 0 U.succ.succ A.succ.succ B.succ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [eq] at h
  exact h

theorem copy (a : Scope Γ e H U V h) (aa : Pf Γ (entry e A A') h)
    (bb : Pf Γ (entry e B B') h) (ref : Pf Γ (entry e R R') 0)
    (law : Pf Γ (output i U A B R) 0) :
    Pf Γ (output i V A' B' R') (h+(122+3*2^16)) := by
  have keep : Force.extend id Γ Γ := fun p u => by rwa [renameId]
  rw [←payloadOp]
  rw [←payloadOp] at law
  exact a.tags.operation i keep (x:=U) (x':=V) (y:=A) (y':=A') (z:=B) (z':=B')
    (w:=R) (w':=R') le_rfl a.small a.linked aa bb (Force.pad ref (Nat.zero_le _))
      (Force.pad law (Nat.zero_le _))

theorem withSet (a : Scope Γ e H U V h)
    (i : Basic) (aa : Pf Γ (entry e A A') h) (bb : Pf Γ (entry e B B') h)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ R R', Pf Δ (entry (f e) R R') h →
        Pf Δ (output i (f U) (f A) (f B) R) 0 →
        Pf Δ (output i (f V) (f A') (f B') R') 0 → Pf Δ .bot d) :
    Pf Γ .bot (max h d+2^20) := by
  let P := output i U.succ A.succ B.succ 0
  let Θ := P :: Γ.map (rename Fin.succ)
  have j := added P Γ
  have l : Pf Θ P 0 := get List.mem_cons_self
  have r := a.subs j 0 (lower l)
  obtain ⟨D,x⟩ := a.tags.witness
  have src := belowImage (H:=H.succ) (H':=D.succ) (x:=0) (e:=e.succ)
    (carry j a.tags.down) (carry j x) r
  let S := entry e.succ.succ 1 0
  let Ξ := S :: Θ.map (rename Fin.succ)
  have k := added S Θ
  have jk := Force.comp j k
  have edge : Pf Ξ S 0 := get List.mem_cons_self
  have ll := carry k l
  unfold P at ll
  rw [outputMap] at ll
  have rr := copy (a.map jk) (A:=A.succ.succ) (A':=A'.succ.succ)
    (B:=B.succ.succ) (B':=B'.succ.succ) (R:=1) (R':=0) (carry jk aa) (carry jk bb) edge ll
  let D' := output i V.succ.succ A'.succ.succ B'.succ.succ 0
  let lift := Force.addContext Ξ D'
  have out := body (Force.comp jk lift) 1 0 (get (.tail _ List.mem_cons_self))
    (Order.extra D' ll) (get List.mem_cons_self)
  have rr' : Pf Ξ D' (h+(122+3*2^16)) := rr
  have rev := (rr'.cut out).enlarge (r:=K) (by
    have c : depth D' ≤ 128 := outputSize ..
    simp only [price,depth,K]; omega) le_rfl
  have done := src.exE (q:=.bot) rev (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have b : depth (ex P) ≤ 256 := by
    have c : depth P ≤ 128 := outputSize ..
    rw [depth_ex]; omega
  exact Force.pad ((separate a.sep i U A B).exE (q:=.bot) done (Order.room (b.trans (by decide)))
    (of_decide_eq_true rfl)) (by omega)

end Calc

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
