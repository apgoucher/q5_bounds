import Q5Bounds.Q5.Lower.Frontend.CodeJointGraphDomain
import Q5Bounds.Q5.Lower.Frontend.CodeJointReverseRows
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeMatch
import Q5Bounds.Q5.Lower.Frontend.CodeTransposeSingle
import Q5Bounds.Q5.Lower.Frontend.CodeJointRegistration

/-! # Giving uniqueness and reversal for both graphs to the open tests -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force Decide
open GraphKit (depth depth_rename depth_and depth_ex)
open SetArithmetic (rename)
open Order.Compose (Hit Goal done)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {w : Site n} {p q t z b c L M F H S : Fin n}

open Greatest.Permutation (graph Swaps Ext uniqueAx functionalBoth cite carryGraph)
open Greatest.Permutation.Table (defines noSelf Agreement swaps equalAx)
variable {W κ U : Fin n} {Ω : List (HF.Formula 1)}

open Greatest.Permutation.Reverse (conditionCase nameCase symmetric symmetricIf reverseAx)

def reversed (Γ : List (HF.Formula n)) (F H : Fin n) :=
  symmetric H :: symmetric F :: Γ

theorem witnessDepth (w : Site n) (M L p t : Fin n) :
    depth (witnesses w M L p t) ≤ 1000 := by
  let l := Prepared.shiftSlots n 4
  have z := factsSize (w.map l) (l M) (l L) (l p) (l t) 3 2 1 0
  unfold l at z
  simp only [witnesses,Prepared.telescopeDepth]
  omega

/-- An auxiliary deduction may be cut into the scope once, before all
five laws are used. Its conclusion may only use the old slots. -/
def WithChecks (Γ : List (HF.Formula n)) (w : Site n) (p t F H : Fin n) : Prop :=
  ∀ {Q : HF.Formula n}, depth Q ≤ 1000 →
    (∀ {Δ : List (HF.Formula n)}, Force.extend id Γ Δ →
      GraphChecks Δ w p t F H → Pf Δ Q (35*T+307)) → Pf Γ Q (35*T+310)

private theorem useReversals (sw : Swaps Γ S)
    (v : WithChecks (reversed Γ F H) w p t F H)
    (levels : Pf Γ (Greatest.Permutation.Total.conclusion F H b) (2^234+102))
    (data : FamilySite.Data Γ w W κ U b M) (ord : Order.Frame Γ b w.carrier w.order)
    (law : Order.closed n reverseAx ∈ Γ)
    (pair : Order.pairLaw n ∈ Γ) (e : Pf Γ (ex (empty 0)) 512)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (fixed : Pf Γ (fixes H L) (35*T)) (vp : Pf Γ (Force.valid w p) 512) : Pf Γ (witnesses w M L p t) (35*T+316) := by
  have u := data.high
  have rf := symmetricIf u.ground.equality a (conditionCase sw) law u pair e
  let i := addContext Γ (symmetric F)
  have rh := symmetricIf (u.ground.equality.map i) (Order.extra _ h)
    (nameCase (u.ground.equality.map i) (get List.mem_cons_self)) (.tail _ law) (u.map i) (.tail _ pair) (Order.extra _ e)
  have j := comp i (addContext _ (symmetric H))
  have cap := witnessDepth w M L p t
  have result : Pf (reversed Γ F H) (witnesses w M L p t) (35*T+310) := by
    refine v cap ?_
    intro Δ k checks
    have l := comp j k
    have rf' : Pf Δ (symmetric F) 0 := carry k
      (get (Γ:=reversed Γ F H) (u:=symmetric F) (.tail _ List.mem_cons_self))
    have rh' : Pf Δ (symmetric H) 0 := carry k
      (get (Γ:=reversed Γ F H) (u:=symmetric H) List.mem_cons_self)
    have fact := checks.facts (data.map l) (ord.map l) (carryGraph l a) (carryGraph l h)
      (Greatest.Permutation.Total.carryConclusion l levels) rf' rh' (L:=L) (carry l fixed)
    exact fact.finish (carryValid l vp)
  exact pad (cite rf (of_decide_eq_true rfl) cap
    (cite rh (of_decide_eq_true rfl) cap result)) (by decide)

def withInduction (Ω : List (HF.Formula 1)) :=
  closedAtInput reverseAx :: closedAtInput uniqueAx :: closedAtInput noSelf :: closedAtInput equalAx :: Ω

theorem funded (h : Background Ω) : Background (withInduction Ω) :=
  Greatest.Permutation.Reverse.register
    (Greatest.Permutation.register (Greatest.Permutation.Table.noSelfInput (Greatest.Permutation.Table.insertEqual h)))

theorem registeredAt {P : HF.Formula 0} (i : closedAtInput P ∈ Ω) :
    Order.closed 12 P ∈ atSite (Lookup.target Ω) := by
  have a : closedAtInput P ∈ Joint.augment (Lookup.baseList Ω) :=
    .tail _ (.tail _ (.tail _ (.tail _ (List.mem_append_right _ i))))
  exact extraAt (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
    (List.mem_append_right _ (.tail _ a)))))))

def checked (Γ : List (HF.Formula n)) (F H : Fin n) :=
  functional H :: functional F :: Γ

def VerifyAt (Γ : List (HF.Formula n)) (w : Site n)
    (p t S F H : Fin n) : Prop :=
  Swaps Γ S → WithChecks (reversed (checked Γ F H) F H) w p t F H

theorem VerifyAt.finish (v : VerifyAt Γ w p t S F H)
    (paid : GroundRules.Ready Γ Greatest.Permutation.Total.rules)
    (data : FamilySite.Data Γ w W κ U b M) (ord : Order.Frame Γ b w.carrier w.order)
    (ext : Ext Γ) (law : Order.closed n uniqueAx ∈ Γ) (ns : Order.closed n noSelf ∈ Γ)
    (agreement : Agreement Γ p t)
    (rev : Order.closed n reverseAx ∈ Γ) (pair : Order.pairLaw n ∈ Γ)
    (e : Pf Γ (ex (empty 0)) 512)
    (s : Pf Γ (defines S M b c p t) 0)
    (a : Pf Γ (graph .condition F M S) 0) (h : Pf Γ (graph .name H M F) 0)
    (fixed : Pf Γ (fixes H L) (35*T)) (vp : Pf Γ (Force.valid w p) 512) :
    Pf Γ (witnesses w M L p t) (35*T+322) := by
  have u := swaps data.high.ground.equality ns s agreement
  have levels := Greatest.Permutation.Total.both data.high pair e u a h paid
  obtain ⟨ff,fh⟩ := functionalBoth u ext law a h
  have i := comp (addContext Γ (functional F)) (addContext _ (functional H))
  have result := useReversals (u.map i) (v u) (Greatest.Permutation.Total.carryConclusion i levels)
    (data.map i) (ord.map i) (.tail _ (.tail _ rev))
    (.tail _ (.tail _ pair)) (Order.extra _ (Order.extra _ e))
    (Order.extra _ (Order.extra _ a)) (Order.extra _ (Order.extra _ h))
    (Order.extra _ (Order.extra _ fixed)) (Order.extra _ (Order.extra _ vp))
  have cap := witnessDepth w M L p t
  exact pad (cite ff (of_decide_eq_true rfl) cap
    (cite (Order.extra _ fh) (of_decide_eq_true rfl) cap result)) (by decide)

theorem lawsAt (rs : List GroundRules.Rule) (ps : List (HF.Formula 5))
    (Ω : List (HF.Formula 1)) :
    let Λ := Lookup.register rs ps (withInduction Ω)
    let Δ := atSite (Lookup.target Λ)
    Ext Δ ∧ Order.closed 12 reverseAx ∈ Δ ∧ Order.closed 12 uniqueAx ∈ Δ ∧
      Order.closed 12 noSelf ∈ Δ ∧ Order.closed 12 equalAx ∈ Δ := by
  let Λ := Lookup.register rs ps (withInduction Ω)
  have ext := setupExt (withCollection (base (full (inputs (Lookup.inserted Λ)))))
  exact ⟨.tail _ (Order.Compose.source (k:=11) ext),
    registeredAt (Ω:=Λ) (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)),
    registeredAt (Ω:=Λ) (List.mem_append_right _ (List.mem_append_right _
      (.tail _ List.mem_cons_self))),
    registeredAt (Ω:=Λ) (List.mem_append_right _ (List.mem_append_right _
      (.tail _ (.tail _ List.mem_cons_self)))),
    registeredAt (Ω:=Λ) (List.mem_append_right _ (List.mem_append_right _
      (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))⟩

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Symmetry.Image
end
