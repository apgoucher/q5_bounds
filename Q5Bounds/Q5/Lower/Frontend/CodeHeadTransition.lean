import Q5Bounds.Q5.Lower.Frontend.CodeHeadTransitionRows

/-! # Activating and redeeming an actual tagged transition -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.HeadForcing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Force (Pf K Site get pad ap carry comp edge carryEdge carryValid)
open Order.Compose (Hit Goal done)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open GraphCollect.Assemble.Gap.Early.Index.DC.First
open Search.Reflection.Operation.Forward.Joint
open Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open BoundedName (Table)
open Hierarchy.FirstHead (renameAtomic)
namespace Dependent.Transition
variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {κ X U B T t R H p q b c r a y : Fin n}
  {Q : HF.Formula n}
local notation "op" => VonNeumannArithmetic.ordered

open Atoms.EqLogic (memAt)
variable {z : Fin n}

theorem carryForces (i : Force.extend f Γ Δ) (h : Pf Γ (forces w p a y b κ X U B T t) d) :
    Pf Δ (forces (w.map f) (f p) (f a) (f y) (f b)
      (f κ) (f X) (f U) (f B) (f T) (f t)) d := by
  rw [←forcesMap]
  exact carry i h

/-- The association of the two values to the code b persists below its tag. -/
theorem below (o : Force.Preorder Γ w)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239)) (h : Pf Γ (forces w p a y b κ X U B T t) d) :
    Pf Γ (forces w q a y b κ X U B T t) (max d (2^239)+638) := by
  have s := descend (a:=accepts) (σ:=arguments a y b κ X U B T t)
    o .arrow (acceptSize.le.trans (by decide)) vp vq qp h
  rw [acceptSize] at s
  exact pad s (by omega)

private theorem movePair (E : Order.EqEnv Γ)
    (i : Pf Γ (.eq z b) 600) (law : Pf Γ (forces w p a y z κ X U B T t) 24) :
    Pf Γ (forces w p a y b κ X U B T t) 5000 := by
  let P := forces (w.map Fin.succ) p.succ a.succ y.succ 0
    κ.succ X.succ U.succ B.succ T.succ t.succ
  let s : Fin (n+1) → Fin n := Fin.cases z id
  let r : Fin (n+1) → Fin n := Fin.cases b id
  have sz : depth P ≤ 330 := forcesSize ..
  have c : ∀ x, Pf Γ (.eq (s x) (r x)) 600 := Fin.cases i fun j => pad (E.refl j) (by decide)
  have m := E.substitute P (sz.trans (by decide)) s r c
  unfold P at m
  rw [forcesMap,forcesMap] at m
  have k : Pf Γ ((forces w p a y z κ X U B T t).imp
      (forces w p a y b κ X U B T t)) (600+69+12*depth P) := m
  exact pad (ap k law) (by omega)

/-- The observed row may have been put into the table at an earlier condition.
Its actual singleton label supplies the comparison needed to descend. -/
theorem decode (h : Table Γ test (params w κ X U B T t) H R)
    (E : Order.EqEnv Γ) (O : Force.Preorder Γ w)
    (vq : Pf Γ (Force.valid w q) 512) (a₀ : Pf Γ (Atoms.EqLogic.active w q b R) e)
    (sz : depth Q ≤ 430)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ a y, Pf Δ (forces (w.map f) (f q) a y (f b)
        (f κ) (f X) (f U) (f B) (f T) (f t)) (2^240) →
      Pf Δ (rename f Q) d) :
    Pf Γ Q (max d e+610) := by
  refine pad (h.readAt (d:=d+512) a₀ sz ?_) (by omega)
  intro m Δ f i tag r o mark _ row
  rw [paramsMap] at row
  have room := Order.room ((depth_rename f Q).le.trans sz)
  refine read (d:=d) row room ?_
  intro j Ξ g k z c p a y ord label v law
  have u := comp i k
  obtain ⟨l,r'⟩ := Union.Read.matchRow (E.map u) ord (carry k o)
  have e := Union.Read.below (w:=w.map (g ∘ f)) (t:=g (f q)) (E.map u)
    (carry k mark) label r'
  have t' := movePair (E.map u) l law
  have down := below (O.map u) (pad v (by decide)) (carryValid u vq) (pad e (by decide)) t'
  rw [Line.rename_comp]
  exact body u a y (pad down (by decide))

/-- Insertion produces an active child at any refinement of the chosen tag. -/
theorem activate (h : Table Γ test (params w κ X U B T t) H R)
    (l : Pf Γ (.mem r H) d) (o : Pf Γ (op b c r) 0)
    (tag : Pf Γ (doubleton p p c) 0) (vp : Pf Γ (Force.valid w p) 512)
    (vq : Pf Γ (Force.valid w q) 512) (qp : Pf Γ (edge w q p) (2^239))
    (law : Pf Γ (forces w p a y b κ X U B T t) e) :
    Pf Γ (Atoms.EqLogic.active w q b R) (max (max d e) (2^240)+256) := by
  let u := max (max d e) (2^240)
  have z := put (d:=u) h (pad l (by unfold u; omega))
    (pad o (Nat.zero_le _)) (pad tag (Nat.zero_le _)) (pad vp (by unfold u; omega))
    (pad law (by unfold u; omega))
  have x := Decide.Graph.entryIntro o z
  exact pad (Filter.activateAt vq vp qp tag x (by unfold u; omega)) (by unfold u; omega)

theorem mapTable (h : Table Γ test (params w κ X U B T t) H R) (i : Force.extend f Γ Δ) :
    Table Δ test (params (w.map f) (f κ) (f X) (f U) (f B) (f T) (f t)) (f H) (f R) := by
  rw [← paramsMap]
  exact h.map i

/-- Construct the actual tagged row and force membership of its pair name.
Only this row has to be shown to lie in the chosen ambient set. -/
theorem write (h : Table Γ test (params w κ X U B T t) H R)
    (A : Foundation.Data Γ w) (pair : Order.pairLaw n ∈ Γ)
    (vp : Pf Γ (Force.valid w p) 512) (vq : Pf Γ (Force.valid w q) 512)
    (qp : Pf Γ (edge w q p) (2^239))
    (law : Pf Γ (forces w p a y b κ X U B T t) d)
    (room : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ c r, Pf Δ (doubleton (f p) (f p) c) 0 → Pf Δ (op (f b) c r) 0 →
        Pf Δ (.mem r (f H)) e) :
    Pf Γ (memAt w q b R) (max (max d e) (2^244)+512) := by
  let C := doubleton p.succ p.succ 0
  let P := op b.succ.succ 1 0
  let Δ := C :: Γ.map (rename Fin.succ)
  let Ξ := P :: Δ.map (rename Fin.succ)
  have i := Order.added C Γ
  have j := Order.added P Δ
  have g := comp i j
  have c : Pf Ξ (doubleton p.succ.succ p.succ.succ 1) 0 :=
    carry j (get (u:=C) List.mem_cons_self)
  have o : Pf Ξ P 0 := get List.mem_cons_self
  have r := activate (mapTable h g) (room g 1 0 c o) o c
    (carryValid g vp) (carryValid g vq) (carryEdge g qp) (carryForces g law)
  let l := max (max d e) (2^240)
  have sz := (Atoms.EqLogic.activeDepth w q b R).trans (by decide : _ ≤ 430)
  have ac := (Order.makePairs (Decide.Graph.carryPair i pair) b.succ 0).exE
    (q:=rename Fin.succ (Atoms.EqLogic.active w q b R)) (e:=l+256)
    (by rw [Line.rename_comp]; exact pad r (by unfold l; omega))
    (of_decide_eq_true rfl) (Order.room (by rw [depth_rename]; exact sz))
  have act := (Atoms.Equation.makeSet pair p p).exE (q:=Atoms.EqLogic.active w q b R) ac
    (of_decide_eq_true rfl) (Order.room sz)
  exact pad (Decide.childMember A vq act) (by unfold l Force.T; omega)

end Dependent.Transition
end Q5Bounds.Frontend.SetProof.HeadForcing
end
