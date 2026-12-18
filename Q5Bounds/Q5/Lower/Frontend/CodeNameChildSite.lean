import Q5Bounds.Q5.Lower.Frontend.CodeNameChild
import Q5Bounds.Q5.Lower.Frontend.CodeVerifierSite
import Q5Bounds.Q5.Lower.Frontend.CodePreparedForce

/-! # Name closure at the verifier and the prepared condition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two three)
open GraphKit (depth depth_rename depth_ex)
open GraphKit.Orders (carrierF edgeF regularF)
open Q5Bounds.Theory (ordinalFormula)
open Q5Bounds.Frontend.SetProof.Order.Compose
open Force (Pf Site named pad get ap progressSite)
open private Line.rename_comp Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Order.split from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderSite
open private Prepare.siteDepth from Q5Bounds.Q5.Lower.Frontend.CodeSetPrepareData
open private Prepared.point from Q5Bounds.Q5.Lower.Frontend.CodePrepared

variable {n d : Nat} {Γ : List (HF.Formula n)} {w : Site n} {p x y : Fin n}
    {Ω : List (HF.Formula 1)}

namespace NameChild

private def stage (w : Site n) : HF.Formula (n+1) :=
  andF (Order.atHeight 0) (andF (rename (fun _ => 0) Source.Forcing.Realize.cofinalHeads)
    (andF (Order.describes carrierF w.carrier.succ 0)
      (andF (Order.describes edgeF w.order.succ 0)
        (rename (two w.names.succ 0) GraphKit.NameTests.nameSet))))

private theorem shape (w : Site n) : Prepared.siteAt w = ex (stage w) := by
  simp only [Prepared.siteAt,Link.orderF,Line.rename_ex,Line.rename_and,
    GraphKit.Premise.atIndex,Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem stageDepth (w : Site n) : depth (ex (stage w)) ≤ 760 := by
  have r := Prepare.siteDepth
  rw [Prepare.site,depth_rename] at r
  rw [←shape,Prepared.siteAt,depth_rename]
  exact r

private theorem fields (w : Site n) (k : Ground (stage w :: Γ.map (rename Fin.succ))) :
    let Δ := stage w :: Γ.map (rename Fin.succ)
    Pf Δ (ordinalFormula 0) 4507 ∧
      Pf Δ (rename (two w.names.succ 0) GraphKit.NameTests.nameSet) 96 := by
  have r := stageDepth w
  rw [depth_ex] at r
  have prf : Pf (stage w :: Γ.map (rename Fin.succ)) (stage w) 0 := get List.mem_cons_self
  obtain ⟨height,u,cap⟩ := Order.split prf ((Nat.le_add_right _ 3).trans r)
  obtain ⟨_,u,cap⟩ := Order.split u cap
  obtain ⟨_,u,cap⟩ := Order.split u cap
  obtain ⟨_,names,_⟩ := Order.split u cap
  have reg := Hit.mk (ap (k.equality.lastRegular 0) height) (small (regDepth ..))
  rw [regularF,GraphKit.Orders.regular,Line.rename_and] at reg
  exact ⟨reg.left.pf,names⟩

private theorem activeAt (k : Ground Γ) (h : Pf Γ (Prepared.siteAt w) d)
    (i : Pf Γ (named w x) 512) (j : Pf Γ (Atoms.EqLogic.active w p y x) 512) :
    Pf Γ (named w y) (max d (2^101)+48) := by
  rw [shape] at h
  have f := Order.added (stage w) Γ
  have u := k.next (stage w)
  obtain ⟨ord,names⟩ := fields w u
  have a := ofActive (w:=w.map Fin.succ) (x:=x.succ) (y:=y.succ) u ord names
    (Force.carry f i) (Atoms.EqLogic.carryActive f j)
  have cap : price (ex (stage w)) + 64 ≤ Force.K :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (stageDepth w)) 24) 64).trans
      (by decide)
  exact h.exE (q:=named w y) (pad (e:=2^101) a (by decide)) cap (of_decide_eq_true rfl)

end NameChild

/-- Open the common height and its name set only for the duration of the child proof. -/
theorem NameClosure.ofOrder (k : Ground Γ) (h : Pf Γ (Prepared.siteAt w) d)
    (cap : d+48 ≤ H := by decide) : NameClosure Γ w := by
  intro m Δ f a p x y _ i j
  have u := Force.carry a h
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at u
  exact pad (NameChild.activeAt (k.map a) u i j) (by unfold H at cap ⊢; omega)

theorem NameClosure.atSite (h : Inputs Ω) :
    NameClosure (SetProof.atSite Ω) progressSite := by
  have k : Ground (Order.base 11 Ω) :=
    ⟨h.equality.atBase 11,source h.meet,levelsOf (source h.levels)⟩
  have i : Pf (SetProof.atSite Ω) Prepare.site 0 := get List.mem_cons_self
  intro m Δ f a
  exact NameClosure.ofOrder (Γ:=SetProof.atSite Ω) (w:=progressSite) (d:=0)
    (k.push Prepare.site) i (by decide) a

theorem NameClosure.ofInputs (h : Inputs Ω) : NameClosure (Atoms.context Ω) Atoms.site := by
  have i : Force.extend Atoms.old (SetProof.atSite Ω) (Atoms.context Ω) :=
    fun _ a => List.mem_map_of_mem a
  intro m Δ f a
  exact NameClosure.atSite h (Force.comp i a)

theorem NameClosure.atLocal (h : Inputs Ω) (R : HF.Formula 6) :
    NameClosure (Prepared.localAt Ω R) Prepared.location := by
  have i : Force.extend Prepared.point (SetProof.atSite Ω) (Prepared.localAt Ω R) := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · rw [Prepare.site,Line.rename_comp,SetArithmetic.three_map]
      exact List.mem_cons_self
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
      have eq : Prepared.point ∘ (fun _ : Fin 1 => Fin.last 11) = Prepared.shiftSlots 1 5 :=
        funext (Fin.cases rfl fun i => i.elim0)
      rw [Line.rename_comp,eq]
      exact .tail _ (.tail _ (List.mem_map_of_mem (.tail _ ha)))
  intro m Δ f a
  exact NameClosure.atSite h (Force.comp i a)

end Q5Bounds.Frontend.SetProof.Decide
end
