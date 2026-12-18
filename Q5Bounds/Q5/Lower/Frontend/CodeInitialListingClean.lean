import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathDense
import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionPathMember
import Q5Bounds.Q5.Lower.Frontend.CodeInitialListingRow

/-! # No stray members of the checked path name

A member of T need not itself be a stored pair. At each refinement,
read its literal representative, inspect that row, then transport
the representation to the original member before closing the two
existentials.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename three)
open Force (Pf Site pad get ap carry comp checkAt edge carryEdge carryValid)
open DC.First
open GraphKit (depth)
open HeadForcing.Dependent.Transition
open Atoms.EqLogic (memAt eqAt)
local notation "row" => HeadForcing.Normal.row
open HeadForcing.Normal (noStrays)
variable {n m : Nat} {Γ : List (HF.Formula n)}
  {w : Site n} {p q η Y B F S T t x : Fin n}

private theorem readMem {σ : Fin 4 → Fin n}
    (h : Pf Γ (tr p w.carrier w.order σ (.mem 0 1)) 0) :
    Pf Γ (memAt w p (σ 0) (σ 1)) 0 := h

attribute [local irreducible] Q5Bounds.Choice.SetForcing.Atomic.translate

private theorem coded (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w)
    (parent : Pf Γ (checkAt t η) 512) (mem : Pf Γ (memAt w p x T) 0) :
    Pf Γ (tr p w.carrier w.order (Fin.cases x (three T t Y)) (ex (ex row))) (2^248) := by
  let σ : Fin 4 → Fin n := Fin.cases x (three T t Y)
  refine pad (regularEx (P:=ex row) (σ:=σ) (d:=2^247+6200) (e:=2^247+9000)
    C.O (by decide +kernel) ?_) (by decide)
  intro m Δ f j u vu up take
  refine pad (Foundation.witness (k:=2^247+8700) (Foundation.carryMem j mem)
    vu (pad up (by decide)) ?_) (by decide)
  intro l Ξ g k v z vv vu' act eq
  have a := comp j k
  refine pad ((tab.map a).inspect (d:=2^247+7200) (Q:=.bot)
    (C.E.map a) (C.O.map a) vv act (of_decide_eq_true rfl) ?_) (by decide)
  intro r Λ h l' d i b lt ck pr mv
  have all := comp a l'
  have back := comp k l'
  have live := carryValid l' vv
  have range := nextMember (C.A.map all) (C.O.map all) live mv
  have eq' := Atoms.EqLogic.carryEq l' eq
  have c := closeRow (C.map all) live (Decide.carryCheck all parent) lt ck
    (pad range (by decide)) eq' pr (h (g (f T)))
  refine pad (take back (h v) live (pad (carryEdge l' vu') (by decide)) ?_) (by decide)
  have arg : ((h ∘ g) ∘ f) ∘ σ = Fin.cases (h (g (f x)))
      (three (h (g (f T))) (h (g (f t))) (h (g (f Y)))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [arg]
  exact c

theorem Allocated.noStray (tab : Allocated Γ w t η q Y B F S T)
    (C : Short.Rules Γ w) (parent : Pf Γ (checkAt t η) 512) (p : Fin n) :
    Pf Γ (tr p w.carrier w.order (three T t Y) noStrays) (2^248+14) := by
  refine introEvery (φ:=.imp (.mem 0 1) (ex (ex row))) (d:=2^248+10) (by decide +kernel) ?_
  intro m Δ f j x
  rw [SetArithmetic.three_map]
  let σ : Fin 4 → Fin m := Fin.cases x (three (f T) (f t) (f Y))
  refine introAt (σ:=σ) (a:=.mem 0 1) (b:=ex (ex row)) (d:=2^248) (f p)
    (by decide +kernel) ?_
  intro b Θ g k v _ _ h
  have a := comp j k
  have mem := readMem (w:=w.map (g ∘ f)) (σ:=g ∘ σ) h
  have arg : g ∘ σ = Fin.cases (g x) (three (g (f T)) (g (f t)) (g (f Y))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [arg]
  exact coded (p:=v) (x:=g x) (tab.map a) (C.map a)
    (Decide.carryCheck a parent) mem

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion.PathName
end
