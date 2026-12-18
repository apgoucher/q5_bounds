import Q5Bounds.Q5.Lower.Frontend.CodeSiteRankBoundary

/-! # Pairing in the listed universe — literal rows

The two tags have a common empty guard. They are active at every
condition. Reading an arbitrary active row recovers one of the two
literal names. Neither step uses a restriction on the condition's rank.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename two)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (Hit Goal done level)
open Force (Pf K T Site named get ap pad carry comp)
open Decide
open Decide.CheckSeparation (describe takeTest useFilter carryDescription)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d h : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {f : Fin n → Fin m} {Ω : List (HF.Formula 1)}
  {W κ L b M U x y c p : Fin n} {q : HF.Formula n}
open Measure.Pinned (targetSite)
open Prepared.Bearing.HeadSite (expanded)
open Atoms.EqLogic (memAt active)
variable {α : Fin 19 → Fin n} {s r t z u v a j : Fin n}

open private Graph.activatePair from Q5Bounds.Q5.Lower.Frontend.CodeCheckRealiseTag
open private Order.orLeft Order.orRight from Q5Bounds.Q5.Lower.Frontend.CodeOrderDoubleton
open SetArithmetic (three)

def PairRows (Γ : List (HF.Formula n)) (x y z : Fin n) : Prop :=
  ∃ c a b, Pf Γ (empty c) 0 ∧ Pf Γ (VonNeumannArithmetic.ordered x c a) 0 ∧ Pf Γ (VonNeumannArithmetic.ordered y c b) 0 ∧
    Pf Γ (doubleton a b z) 48

namespace PairRows
theorem map (h : PairRows Γ x y z) (i : Force.extend f Γ Δ) : PairRows Δ (f x) (f y) (f z) := by
  obtain ⟨c,a,b,e,l,r,p⟩ := h
  exact ⟨f c,f a,f b,carry i e,carry i l,carry i r,carry i p⟩

theorem both (h : PairRows Γ x y z) (E : Order.EqEnv Γ) (w : Site n) (p : Fin n) :
    Pf Γ (Atoms.EqLogic.active w p x z) 512 ∧ Pf Γ (Atoms.EqLogic.active w p y z) 512 := by
  obtain ⟨c,a,b,e,l,r,k⟩ := h
  exact ⟨pad (Graph.activatePair w p e l (E.leftMem k)) (by decide),
    pad (Graph.activatePair w p e r (E.rightMem k)) (by decide)⟩

private theorem retag (E : Order.EqEnv Γ) (v₀ : Pf Γ (VonNeumannArithmetic.ordered u v t) 24)
    (h : Pf Γ (.eq t a) 0) : Pf Γ (VonNeumannArithmetic.ordered u v a) 512 := by
  have k : ∀ i, Pf Γ (.eq (three u v t i) (three u v a i)) 2 :=
    Fin.cases (E.refl u) (Fin.cases (E.refl v)
      (Fin.cases (pad h (by decide)) (fun i => i.elim0)))
  have q := E.substitute (VonNeumannArithmetic.ordered (0 : Fin 3) 1 2) (of_decide_eq_true rfl)
    (three u v t) (three u v a) k
  rw [Graph.orderedEq,Graph.orderedEq] at q
  exact pad (ap q v₀) (by decide)

private theorem same (E : Order.EqEnv Γ) (v₀ : Pf Γ (VonNeumannArithmetic.ordered u v t) 24)
    (l : Pf Γ (VonNeumannArithmetic.ordered x c a) 0) (h : Pf Γ (.eq t a) 0) :
    Pf Γ (.eq u x) 1008 ∧ Pf Γ (.eq v c) 1008 := by
  let P := VonNeumannArithmetic.ordered x c a
  let Q := VonNeumannArithmetic.ordered u v a
  have k := (E.push P).push Q
  obtain ⟨s,t⟩ := k.injective (x:=u) (y:=v) (u:=x) (v:=c) (w:=a)
    List.mem_cons_self (.tail _ List.mem_cons_self)
  have w := Order.extra P (retag E v₀ h)
  exact ⟨(s.inlineProof w).inlineProof l,(t.inlineProof w).inlineProof l⟩

private theorem options (E : Order.EqEnv Γ) (h : PairRows Γ x y z)
    (o : Pf Γ (VonNeumannArithmetic.ordered u v t) 24) (m : Pf Γ (.mem t z) 24) :
    Pf Γ (orF (.eq u x) (.eq u y)) 1044 := by
  obtain ⟨c,a,b,e,l,r,k⟩ := h
  have w := Hit.mk (Order.doubletonOut k m) (of_decide_eq_true rfl)
  refine Graph.casesOr (e:=1024) (j:=1024) w (of_decide_eq_true rfl) ?_ ?_
  · exact Order.orLeft (same (E.push _) (Order.extra _ o) (Order.extra _ l)
      (get List.mem_cons_self)).1 (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  · exact Order.orRight (same (E.push _) (Order.extra _ o) (Order.extra _ r)
      (get List.mem_cons_self)).1 (of_decide_eq_true rfl) (of_decide_eq_true rfl)

private theorem opening {P : HF.Formula (n+1)} (_ : Hit Γ (ex P) d) :
    Force.extend Fin.succ Γ (P :: Γ.map (rename Fin.succ)) := Order.added P Γ

theorem either (h : PairRows Γ x y z) (E : Order.EqEnv Γ)
    (a : Pf Γ (Atoms.EqLogic.active w p u z) 512) : Pf Γ (orF (.eq u x) (.eq u y)) 1140 := by
  have k := Hit.mk a (Order.Compose.small (Atoms.EqLogic.activeDepth ..))
  have j := k.opened.left
  have h₁ := h.map (opening k)
  have l := options ((E.map (opening k)).map (opening j))
    (h₁.map (opening j)) j.opened.left.pf j.opened.right.pf
  have s := j.elim (p:=orF (.eq u.succ x.succ) (.eq u.succ y.succ))
    (e:=1044) (done l) (of_decide_eq_true rfl)
  exact k.elim (e:=1092) (done s) (of_decide_eq_true rfl)

end PairRows

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward.Joint.Lookup.Listing
end
