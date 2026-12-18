import Q5Bounds.Q5.Lower.Frontend.CodeSetOrderSyntax

/-! # Kuratowski pairs for the forcing relation

Use Pairing successively for the singleton, the doubleton, and
the doubleton of those two sets. No uniqueness is needed to put
an entry into the edge set.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Order
open LaverWA0 VonNeumannArithmetic
open SetArithmetic (rename)
open Force (Pf K get)
variable {n : Nat} {Γ : List (HF.Formula n)} {Ω : List (HF.Formula 1)}

def pairLaw (n : Nat) : HF.Formula n := rename Fin.elim0 (PureZFCore.sentence .pairing)

def pairs (x y : Fin n) : HF.Formula n := ex (ordered x.succ y.succ 0)

theorem pairIn (h : closedAtInput (PureZFCore.sentence .pairing) ∈ Ω) :
    pairLaw 16 ∈ Atoms.context Ω := by
  have a : last (closedAtInput (PureZFCore.sentence .pairing)) ∈ raised Ω := List.mem_map_of_mem h
  exact List.mem_map_of_mem (List.mem_cons_of_mem Prepare.site a)

private theorem make (h : pairLaw n ∈ Γ) (x y : Fin n) :
    Pf Γ (ex (doubleton x.succ y.succ 0)) 4 := by
  have g : Deriv Γ (.all (.all (ex (doubleton 2 1 0)))) 0 0 := .hyp h
  exact ((g.allE x).allE y).enlarge (of_decide_eq_true rfl) le_rfl

private theorem step {p : HF.Formula (n+1)} (h : pairLaw n ∈ Γ) :
    pairLaw (n+1) ∈ p :: Γ.map (rename Fin.succ) :=
  .tail _ (List.mem_map_of_mem (f:=rename Fin.succ) h)

private theorem introduce (x y u v w : Fin n) (a : doubleton x x u ∈ Γ)
    (b : doubleton x y v ∈ Γ) (c : doubleton u v w ∈ Γ) :
    Pf Γ (ordered x y w) 72 := by
  have x₀ : Pf Γ (doubleton x x u) 0 := get a
  have x₁ : Pf Γ (doubleton x y v) 0 := get b
  have x₂ : Pf Γ (doubleton u v w) 0 := get c
  have t := x₀.andI (x₁.andI x₂ (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  unfold ordered
  refine Deriv.exI u ?_ (of_decide_eq_true rfl)
  change Pf Γ (ex (andF (doubleton x.succ x.succ u.succ)
    (andF (doubleton x.succ y.succ 0) (doubleton u.succ 0 w.succ)))) 60
  exact Deriv.exI v t (of_decide_eq_true rfl)

theorem makePairs (h : pairLaw n ∈ Γ) (x y : Fin n) :
    Pf Γ (pairs x y) 228 := by
  let a := doubleton x.succ x.succ 0
  let Δ := a :: Γ.map (rename Fin.succ)
  let b := doubleton x.succ.succ y.succ.succ 0
  let Ξ := b :: Δ.map (rename Fin.succ)
  let c : HF.Formula (n+3) := doubleton 2 1 0
  let Θ := c :: Ξ.map (rename Fin.succ)
  have h' : pairLaw (n+1) ∈ Δ := step h
  have h'' : pairLaw (n+2) ∈ Ξ := step h'
  have t : Pf Θ (ordered x.succ.succ.succ y.succ.succ.succ 0) 72 :=
    introduce _ _ 2 1 0 (.tail _ (.tail _ List.mem_cons_self)) (.tail _ List.mem_cons_self)
      List.mem_cons_self
  have k : Pf Ξ (pairs x.succ.succ y.succ.succ) 132 :=
    (make h'' 1 0).exE (q:=pairs x.succ.succ y.succ.succ) (t.exFresh (of_decide_eq_true rfl))
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  have j : Pf Δ (pairs x.succ y.succ) 180 :=
    (make h' x.succ y.succ).exE (q:=pairs x.succ y.succ) k
      (of_decide_eq_true rfl) (of_decide_eq_true rfl)
  exact (make h x x).exE (q:=pairs x y) j (of_decide_eq_true rfl) (of_decide_eq_true rfl)

end Q5Bounds.Frontend.SetProof.Order
end
