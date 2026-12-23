import Q5Bounds.Q5.Lower.Frontend.ForcingSignedTags
import Q5Bounds.Q5.Lower.Frontend.RealizeCost
import Q5Bounds.Q5.Lower.Frontend.ForcingMeasurePinGraph

/-! # Reading all twelve tagged tests from the actual registry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open GraphKit (depth depth_rename depth_and depth_ex)
open Force (Pf K get ap pad carry T Site valid named tr edge)
open SetArithmetic (rename two three)
open Q5Bounds.Choice.Relativize (rel)
variable {n m d k h r : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {u v a b : HF.Formula n} {E : Site n} {U p X Y : Fin n}

open GraphKit (Clause NameTests)
open Source.Forcing.Realize (tests)
open Q5Bounds.DoughertyJech.Embeddings.Relations (resultF Basic subF)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {e x y z w x' y' z' w' H H' V : Fin n}

open Source.Forcing.Realize (branch operations tables op checkTest)
open private Source.Forcing.Realize.operations_depth Source.Forcing.Realize.tables_depth
  from Q5Bounds.Q5.Lower.Frontend.RealizeCost
open private LaverWA0.VonNeumannArithmetic.neg from Q5Bounds.Theory.VonNeumannArithmetic
open Q5Bounds.Choice.SetForcing (atomic)
open GraphKit (closedF)
variable {P Q : HF.Formula 4}

private def Tagged (Γ : List (HF.Formula n)) (e H : Fin n) (P : HF.Formula 4) (h k : Nat) :=
  depth P ≤ 470 ∧ Sends Γ e H P h k

private theorem splitTest (b : Tags Γ e H h) (t : Tagged Γ e H (Source.Forcing.Realize.branch P Q) h k) :
    Tagged Γ e H P h (k+2^16) ∧ Tagged Γ e H Q h (k+2^16) := by
  have d := t.1
  simp only [Source.Forcing.Realize.branch,depth_ex,depth_and,orF,
    LaverWA0.VonNeumannArithmetic.neg,depth,depth_rename] at d
  have l : depth P ≤ 470 := by omega
  have r : depth Q ≤ 470 := by omega
  exact ⟨⟨l,fun i => Sends.step (k:=k) (P:=P) (Q:=Q) (fun j => t.2 j) b l r false i⟩,
    ⟨r,fun i => Sends.step (k:=k) (P:=P) (Q:=Q) (fun j => t.2 j) b l r true i⟩⟩

theorem Tags.operation (b : Tags Γ e H h) (i : Basic) :
    Sends Γ e H (op i) h (122 + 3*2^16) := by
  have a : Clause.move operations ∈ tests.additional :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
  have k : Tagged Γ e H operations h 122 :=
    ⟨Source.Forcing.Realize.operations_depth,fun i => b.sends (List.mem_append_right _ a)
      Source.Forcing.Realize.operations_depth i⟩
  unfold operations at k
  obtain ⟨l,r⟩ := splitTest b k
  obtain ⟨ll,lr⟩ := splitTest b l
  obtain ⟨rl,rr⟩ := splitTest b r
  cases i
  · exact fun {_ _ _} i => (splitTest b ll).1.2 i
  · exact fun {_ _ _} i => (splitTest b ll).2.2 i
  · exact fun {_ _ _} i => (splitTest b lr).1.2 i
  · exact fun {_ _ _} i => (splitTest b lr).2.2 i
  · exact fun {_ _ _} i => (splitTest b rl).1.2 i
  · exact fun {_ _ _} i => (splitTest b rl).2.2 i
  · exact fun {_ _ _} i => (splitTest b rr).1.2 i
  · exact fun {_ _ _} i => (splitTest b rr).2.2 i

theorem Tags.tableTests (b : Tags Γ e H h) :
    Sends Γ e H (GraphKit.Table.specF atomic.equal) h (122 + 2*2^16) ∧
    Sends Γ e H (GraphKit.Table.specF atomic.member) h (122 + 2*2^16) ∧
    Sends Γ e H (closedF 0) h (122 + 2*2^16) ∧
    Sends Γ e H checkTest h (122 + 2*2^16) := by
  have a : Clause.move Source.Forcing.Realize.tables ∈ tests.additional :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  have k : Tagged Γ e H Source.Forcing.Realize.tables h 122 :=
    ⟨Source.Forcing.Realize.tables_depth,fun i => b.sends (List.mem_append_right _ a)
      Source.Forcing.Realize.tables_depth i⟩
  unfold Source.Forcing.Realize.tables at k
  obtain ⟨l,r⟩ := splitTest b k
  obtain ⟨ll,lr⟩ := splitTest b l
  obtain ⟨rl,rr⟩ := splitTest b r
  exact ⟨fun i => ll.2 i, fun i => lr.2 i, fun i => rl.2 i, fun i => rr.2 i⟩

open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

/-- The five memberships, closure and two specifications are needed only on the
source side. Both rooms use the original linked slots, including the tables. -/
theorem Tags.rooms {F : Site n} {Z W : Fin n}
    (b : Tags Γ e H h) (pay : T+709 ≤ h)
    (uh : Pf Γ (.mem U H) h) (uv : Pf Γ (entry e U V) h)
    (cc : Pf Γ (entry e E.carrier F.carrier) h)
    (dd : Pf Γ (entry e E.order F.order) h)
    (ss : Pf Γ (entry e E.names F.names) h)
    (xz : Pf Γ (entry e X Z) h) (yw : Pf Γ (entry e Y W) h)
    (cl : Pf Γ (closedF U) h)
    (c : Pf Γ (.mem E.carrier U) h) (d : Pf Γ (.mem E.order U) h)
    (s : Pf Γ (.mem E.names U) h) (l : Pf Γ (.mem X U) h) (r : Pf Γ (.mem Y U) h)
    (eq : Pf Γ (spec atomic.equal E X) h) (mem : Pf Γ (spec atomic.member E Y) h) :
    Room Γ E U X Y (h+30+(122+2*2^16)+747) ∧ Room Γ F V Z W (h+30+(122+2*2^16)+747) := by
  have box : Absolute.Box Γ U h := ⟨b.box.eqs,cl,b.box.paid⟩
  have widen : h ≤ h+30+(122+2*2^16) := by omega
  refine ⟨fun i => Absolute.roomOfBox (box.grow widen) (pay.trans widen)
    (Force.pad c widen) (Force.pad d widen) (Force.pad s widen) (Force.pad l widen) (Force.pad r widen)
    (Force.pad eq widen) (Force.pad mem widen) i,?_⟩
  have i : Force.extend id Γ Γ := by intro v hv; rwa [renameId]
  obtain ⟨ae,am,ac,_⟩ := b.tableTests
  have tv : Pf Γ (closedF V) (h+30+(122+2*2^16)) :=
    ac i (d:=h+30) (x:=U) (x':=V) (y:=U) (y':=V) (z:=U) (z':=V) (w:=U) (w':=V)
      (by omega) (Force.pad uh (by omega)) (Force.pad uv (by omega)) (Force.pad uv (by omega))
      (Force.pad uv (by omega)) (Force.pad uv (by omega)) (Force.pad cl (by omega))
  have vb : Absolute.Box Γ V (h+30+(122+2*2^16)) := ⟨b.box.eqs,tv,by have := b.paid; omega⟩
  have pass {x x' : Fin n} (j : Pf Γ (entry e x x') h) (m : Pf Γ (.mem x U) h) :
      Pf Γ (.mem x' V) (h+30+(122+2*2^16)) := Force.pad (b.graph.member j uv m) (by omega)
  have xe : Pf Γ (spec atomic.equal F Z) (h+30+(122+2*2^16)) :=
    ae i (d:=h+30) (x:=X) (x':=Z) (y:=E.carrier) (y':=F.carrier)
      (z:=E.order) (z':=F.order) (w:=E.names) (w':=F.names) (by omega)
      (b.box.below uh l) (Force.pad xz (by omega)) (Force.pad cc (by omega))
      (Force.pad dd (by omega)) (Force.pad ss (by omega)) (Force.pad eq (by omega))
  have ym : Pf Γ (spec atomic.member F W) (h+30+(122+2*2^16)) :=
    am i (d:=h+30) (x:=Y) (x':=W) (y:=E.carrier) (y':=F.carrier)
      (z:=E.order) (z':=F.order) (w:=E.names) (w':=F.names) (by omega)
      (b.box.below uh r) (Force.pad yw (by omega)) (Force.pad cc (by omega))
      (Force.pad dd (by omega)) (Force.pad ss (by omega)) (Force.pad mem (by omega))
  exact fun {_ _ _} i => Absolute.roomOfBox vb (by omega) (pass cc c) (pass dd d) (pass ss s)
    (pass xz l) (pass yw r) xe ym i

end Q5Bounds.Frontend.SetProof.Measure.Pinned.Signed
end
