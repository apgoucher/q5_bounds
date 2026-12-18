import Q5Bounds.Q5.Lower.Frontend.ForcingGraphCollectOpen
import Q5Bounds.Q5.Lower.Frontend.CodeOrderDecode

/-! # Reading ordered pair proofs in the hereditary quotient -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Stored
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Source.Forcing.Realize.Critical
open CodeInduction CodeInduction.Quot
open RawAccessibleNames (guard)
open Proof
open RawUnion (Idx)
open Graph (C up litRank)
open Compose (atRaw rConj rIff rImp rEp)
open GraphKit (ambient depth)
open ForcedFinish.Link.Accept.Natural (ambientCost)
open ForcedFinish.Link (both quantified)
open VonNeumannArithmetic (ordered entry)
open SetArithmetic (three)
open Force (K Pf)
variable {F : Ctx} {Γ : Assumptions F} {G : Ctx} {k d e n : Nat}
  {x y z u v w t p a b : Idx F} {g : C F}

abbrev D (Γ : Assumptions F) (p : Form F) (d : Nat) := Deduction Γ p K d
abbrev H (Γ : Assumptions F) (x : Idx F) (d : Nat) := D Γ (guard (nm x)) d

theorem readEq (σ : Fin n → Idx F) (i j : Fin n) :
    Line.read (.eq i j) (nm ∘ σ) = ep (σ i) (σ j) := by
  rw [Line.read_ambient]
  exact Quot.Move.eqAt _ _

theorem readOrd (σ : Fin n → Idx F) (i j k : Fin n) :
    Line.read (ordered i j k) (nm ∘ σ) = orderedAt (σ i) (σ j) (σ k) := by
  have q : ordered i j k = SetArithmetic.rename (three i j k) (ordered 0 1 2) :=
    (Order.renameOrdered (three i j k) 0 1 2).symm
  rw [q,Line.read_rename,Line.read_ambient]
  exact congrArg (ambient (ordered 0 1 2)) (funext
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun l => l.elim0))))

def theory (n : Nat) := RawSeparate.laws.map (Order.closed n)

theorem env (n : Nat) : Order.EqEnv (theory n) :=
  ⟨.head _,.tail _ (.head _),.tail _ (.tail _ (.head _)),
    .tail _ (.tail _ (.tail _ (.head _)))⟩

abbrev S (Γ : Assumptions F) (σ : Fin n → Idx F) (Δ : List (HF.Formula n)) (d : Nat) :=
  Supply Γ (nm ∘ σ) Δ K d

theorem init (l : RawSeparate.Laws Γ e) (ed : e ≤ d) (σ : Fin n → Idx F)
    (h : ∀ i, H Γ (σ i) d) : S Γ σ (theory n) d := by
  refine ⟨h,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  rw [Order.closed,Line.read_rename,Line.read_ambient,
    show (nm ∘ σ) ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 from
      funext fun i => i.elim0]
  exact (l _ hq).enlarge (by decide) ed

variable {σ : Fin n → Idx F} {Δ : List (HF.Formula n)}

theorem giveEq (s : S Γ σ Δ d) (i j : Fin n) (h : D Γ (ep (σ i) (σ j)) d) :
    S Γ σ (.eq i j :: Δ) d := by
  refine ⟨s.live, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [readEq]; exact h
  · exact s.facts _ hp

theorem giveOrd (s : S Γ σ Δ d) (i j k : Fin n)
    (h : D Γ (orderedAt (σ i) (σ j) (σ k)) d) : S Γ σ (ordered i j k :: Δ) d := by
  refine ⟨s.live, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl|hp
  · rw [readOrd]; exact h
  · exact s.facts _ hp

def six (x y z u v w : Idx F) : Fin 6 → Idx F :=
  Fin.cases x (Fin.cases y (Fin.cases z (three u v w)))

theorem sixSupply (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hy : H Γ y d) (hz : H Γ z d)
    (hu : H Γ u d) (hv : H Γ v d) (hw : H Γ w d) :
    S Γ (six x y z u v w) (theory 6) d :=
  init l ed _ (Fin.cases hx (Fin.cases hy (Fin.cases hz
    (Fin.cases hu (Fin.cases hv (Fin.cases hw fun j => j.elim0))))))

theorem reflexive (l : RawSeparate.Laws Γ e) (ed : e ≤ d) (hx : H Γ x d) :
    D Γ (ep x x) (d+2) := by
  have s := init l ed (fun _ : Fin 1 => x) (fun _ => hx)
  have q := ((env 1).refl 0).transport le_rfl s
  rw [readEq] at q
  exact q

theorem replaceOrd (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hy : H Γ y d) (hz : H Γ z d)
    (hu : H Γ u d) (hv : H Γ v d) (hw : H Γ w d)
    (xx : D Γ (ep x u) d) (yy : D Γ (ep y v) d) (zz : D Γ (ep z w) d)
    (ord : D Γ (orderedAt x y z) d) : D Γ (orderedAt u v w) (d+512) := by
  have s := giveEq (giveEq (giveEq (sixSupply l ed hx hy hz hu hv hw)
    0 3 xx) 1 4 yy) 2 5 zz
  let Δ := HF.Formula.eq 2 5 :: .eq 1 4 :: .eq 0 3 :: theory 6
  have a : Order.EqEnv Δ := (((env 6).push _).push _).push _
  have m : ∀ i, Pf Δ (.eq (three 0 1 2 i) (three 3 4 5 i)) 0 :=
    Fin.cases (Force.get (.tail _ (.tail _ (.head _))))
      (Fin.cases (Force.get (.tail _ (.head _)))
        (Fin.cases (Force.get (.head _)) fun j => j.elim0))
  have f := a.substitute (ordered 0 1 2) (by decide) (three 0 1 2) (three 3 4 5) m
  rw [Order.renameOrdered,Order.renameOrdered] at f
  have q := (Force.pad f (show _ ≤ 510 by decide)).transport le_rfl s
  have r : D Γ ((orderedAt x y z).imp (orderedAt u v w)) (d+510) := by
    change D Γ ((Line.read (ordered 0 1 2) (nm ∘ six x y z u v w)).imp
      (Line.read (ordered 3 4 5) (nm ∘ six x y z u v w))) _ at q
    rw [readOrd,readOrd] at q
    exact q
  exact (r.mp ord).enlarge (by simp) (by omega)

theorem decode (l : RawSeparate.Laws Γ e) (ed : e ≤ d)
    (hx : H Γ x d) (hy : H Γ y d) (hu : H Γ u d) (hv : H Γ v d) (hp : H Γ p d)
    (i : D Γ (orderedAt x y p) d) (j : D Γ (orderedAt u v p) d) :
    D Γ (ep x u) (d+496) ∧ D Γ (ep y v) (d+496) := by
  have s := giveOrd (giveOrd (sixSupply l ed hx hy hp hu hv hp) 0 1 2 i) 3 4 2 j
  have h := ((env 6).push (ordered 0 1 2)).push (ordered 3 4 2)
  obtain ⟨f,g⟩ := h.injective (.tail _ (.head _)) (.head _)
  have a := f.transport le_rfl s
  have b := g.transport le_rfl s
  rw [readEq] at a b
  exact ⟨a,b⟩

end Q5Bounds.Frontend.SetProof.GraphCollect.Stored
end
