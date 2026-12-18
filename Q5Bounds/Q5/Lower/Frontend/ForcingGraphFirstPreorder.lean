import Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstGraph
import Q5Bounds.Q5.Lower.Frontend.ForcingSignedPreorder
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLower

/-! # The actual preorder at the first DC check

The two descriptions and regularity are supplied by the frame.
For chaining decoded history entries we pay only for intersection,
three inductions, pairing and the equality laws.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open Force (K Pf get pad ap carry comp)
open GraphKit (depth depth_rename depth_and depth_ex)
open Hierarchy.FirstHead (renameAtomic fits room)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.Ground.renameEntry from Q5Bounds.Q5.Lower.Frontend.CodeForceMP

variable {n m r d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {C D p q u : Fin n} {a b : HF.Formula r} {σ : Fin r → Fin n}

open _root_.Q5Bounds.Frontend.SetProof.Order Order.Compose Order.Compose.Joint.Ordinals
open GraphKit.Orders (carrierF edgeF regularF)
open private Order.Compose.Joint.Ordinals.chainAt from Q5Bounds.Q5.Lower.Frontend.ForcingSignedPreorder
open private Order.Compose.Joint.Ordinals.readEntry from Q5Bounds.Q5.Lower.Frontend.ForcingJointEarly
open private Order.Compose.Joint.Simple.limit from Q5Bounds.Q5.Lower.Frontend.ForcingGraphOrdinalLower
open private liftFrame from Q5Bounds.Q5.Lower.Frontend.ForcingGraphFirstExpansion

def ordList : List (HF.Formula 0) := intersection :: Change.law ::
  Foundation.close (Line.Ground.inductionF Order.Compose.Q) ::
  Foundation.close (Line.Ground.inductionF Order.Compose.C) ::
  PureZFCore.sentence .pairing :: RawSeparate.laws

theorem ordPaid : Grounded ordList := by
  intro p h
  simp only [ordList,List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|h
  · exact RawMeet.ground.enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Change.condition (by decide)
      (Change.conditionDepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Order.Compose.Q (by decide)
      (Qdepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact (GroundRules.inductionAt Order.Compose.C (by decide)
      (Cdepth.trans (by decide))).enlarge (by decide) (by decide)
  · exact Pairing.ground.enlarge (by decide) (by decide)
  · exact (RawSeparate.startLaws _ h).enlarge (by decide) (by decide)

def ordLaws := ordList.map closedAtInput

private theorem base : Order.Compose.Inputs ordLaws := by
  constructor
  · constructor
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
  · exact .head _
  · exact .tail _ (.tail _ (.head _))
  · exact .tail _ (.tail _ (.tail _ (.head _)))

private theorem steps : Order.Steps ordLaws :=
  fromOrdinary (.tail _ (.head _)) (Order.Compose.derive base)

private theorem atWorld : Order.Inputs ordLaws (world ordList) 0 := by
  intro p h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  have a : Order.closed 3 q ∈ failureFrame ordList :=
    .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (List.mem_append_left _ (List.mem_map_of_mem hq)))))))
  have g := liftFrame _ a
  rw [Order.closed,Line.rename_comp,show (Fin.succ ∘ Fin.succ : Fin 3 → Fin 5) ∘
      (Fin.elim0 : Fin 0 → Fin 3) = Fin.elim0 from funext fun i => i.elim0] at g
  rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => (0 : Fin 5)) ∘
      (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun i => i.elim0]
  exact g

private theorem orderAt {v s C R : Fin n} (i : Order.Inputs ordLaws Γ v)
    (car : Pf Γ (Order.describes carrierF C s) 0)
    (desc : Pf Γ (Order.describes edgeF R s) 0)
    (reg : Pf Γ (regularF s) 48) (S : Fin n) : Force.OrderAt Γ ⟨C,R,S⟩ := by
  have pair : Order.pairLaw n ∈ Γ := by
    have j := i (closedAtInput (PureZFCore.sentence .pairing)) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    rw [closedAtInput,Line.rename_comp,show (fun _ : Fin 1 => v) ∘
      (Fin.elim0 : Fin 0 → Fin 1) = Fin.elim0 from funext fun i => i.elim0] at j
    exact j
  constructor
  · intro p
    let P := HF.Formula.mem p C
    have d := diagonalAt (p:=p) (extra P car) (get List.mem_cons_self)
    exact (writeAt (extra P desc) (.tail _ pair) d d).impI.enlarge
      (of_decide_eq_true rfl) (by decide)
  · intro p q u
    let Ξ := entry R q p :: entry R u q :: .mem u C :: .mem q C :: .mem p C :: Γ
    have keep : ∀ X ∈ Γ, X ∈ Ξ := fun _ k => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ k))))
    have w : Order.Inputs ordLaws Ξ v := fun _ t => keep _ (i _ t)
    have h := steps.rules base.equality
    have y := desc.weaken keep
    have d := car.weaken keep
    have uq := Order.Compose.Joint.Ordinals.readEntry (d:=u) (c:=q) h w y (get (.tail _ List.mem_cons_self))
    have qp := Order.Compose.Joint.Ordinals.readEntry (d:=q) (c:=p) h w y (get List.mem_cons_self)
    have qq := diagonalAt (p:=q) d (get (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
    have pp := diagonalAt (p:=p) d (get (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
    have reg := reg.weaken keep
    have up := Order.Compose.Joint.Ordinals.chainAt steps w (pad reg (by decide)) uq qq qp
    have z := writeAt y (keep _ pair) up (pad pp (by decide))
    apply z.impI.impI.impI.impI.impI.enlarge _ (by decide)
    have e (x y : Fin n) : depth (entry R x y) = 24 := rfl
    simp only [price,K,depth,e]
    decide

private theorem later {f : Fin 5 → Fin n} (e : Force.extend f (world ordList) Γ) :
    Force.OrderAt Γ (site.map f) := by
  have a : Order.Inputs ordLaws Γ (f 0) := by
    intro p hp
    have z := e _ (atWorld p hp)
    rw [Line.rename_comp] at z
    exact z
  have j := Force.comp (liftFrame (Ω:=ordList)) e
  have g := j Hierarchy.FirstHead.carrier (.head _)
  have h := j Hierarchy.FirstHead.relation (.tail _ (.head _))
  have z := j (allAt 2) (.tail _ (.tail _ (.head _)))
  rw [Hierarchy.FirstHead.carrier,Line.rename_comp,SetArithmetic.two_map] at g
  rw [Hierarchy.FirstHead.relation,Line.rename_comp,SetArithmetic.two_map] at h
  rw [allAt,Line.rename_comp] at z
  have k := Order.Compose.Joint.Simple.limit (x:=f 4) (Γ:=Γ) (get z)
  rw [GraphKit.Orders.limitStage,Line.rename_and] at k
  exact orderAt (C:=f 2) (R:=f 3) (s:=f 4) a (get g) (get h) k.left.pf (f 0)

theorem preorder : Force.Preorder (world ordList) site :=
  ⟨later (f:=id) (Atoms.EqLogic.keep (fun _ h => h)), fun i => later i⟩

theorem locate (a : FundedOrder) :
    Stored.D tables (GraphKit.ambient Hierarchy.FirstHead.locate positioned) ceiling :=
  locateOfOrder a ordPaid preorder

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.First
end

