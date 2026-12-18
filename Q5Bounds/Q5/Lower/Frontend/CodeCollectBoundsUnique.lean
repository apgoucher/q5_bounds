import Q5Bounds.Q5.Lower.Frontend.CodeCollectBoundsBase

/-! # Uniqueness of the least witness in the collected graph

Two entries with the same key cannot be strictly ordered, because each
one satisfies the property excluded by the other's minimality clause.
The ordinal comparison theorem then identifies their values.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.CollectBounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth)
open Force (Pf K get carry pad ap)
open Q5Bounds.Frontend.SetProof.Order
open Order.Compose
open GraphKit.Orders (regularF)
variable {n k : Nat} {Γ : List (HF.Formula n)}
    {θ g x i j : Fin n} {R : HF.Formula (k+2)} {σ : Fin k → Fin n}

private theorem excludes (a : Hit Γ (least R σ θ x i) 0)
    (b : Hit Γ (least R σ θ x j) 0) : Pf Γ ((HF.Formula.mem j i).imp .bot) 54 := by
  have h := a.right.right.atSlot j
  rw [rename,rename,rename,renPair] at h
  have v : Hit Γ ((HF.Formula.mem j i).imp ((atPair R σ x j).imp .bot)) 50 := h
  have no := v.start.ap (extra _ b.right.left.pf)
  exact (done no.pf).imp (of_decide_eq_true rfl)

private theorem uniqueValues (laws : Order.Compose.Joint.Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF θ) 24) (size : depth R ≤ 300)
    (l : Pf Γ (least R σ θ x i) 0) (r : Pf Γ (least R σ θ x j) 0) :
    Pf Γ (.eq i j) (2^110+56) := by
  have a := Hit.mk l (small (leastSize size σ θ x i))
  have b := Hit.mk r (small (leastSize size σ θ x j))
  have o := ordOfReg reg
  have h := laws.compare (pad (ordinalDown o a.left.pf) (by decide))
    (pad (ordinalDown o b.left.pf) (by decide))
  exact ap (ap h (excludes b a)) (excludes a b)

theorem functionalOf (laws : Order.Compose.Joint.Ordinals.Inputs Γ)
    (reg : Pf Γ (regularF θ) 24) (size : depth R ≤ 300)
    (read : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ x i, Pf Δ (entry (f g) x i) 0 → Pf Δ (least R (f ∘ σ) (f θ) x i) 16000) :
    Pf Γ (functional g) (2^211) := by
  let P := entry g.succ.succ.succ 2 1
  let Q := entry g.succ.succ.succ 2 0
  let Δ := Q :: P :: ((Γ.map (rename Fin.succ)).map (rename Fin.succ)).map (rename Fin.succ)
  have r : Force.extend Fin.succ ((Γ.map (rename Fin.succ)).map (rename Fin.succ)) Δ :=
    fun _ h => .tail _ (.tail _ (List.mem_map_of_mem h))
  have e := Force.comp (up Γ) (Force.comp (up _) r)
  have l := read e 2 1 (get (.tail _ List.mem_cons_self))
  have u := read e 2 0 (get List.mem_cons_self)
  let ρ := (Fin.succ ∘ Fin.succ ∘ Fin.succ) ∘ σ
  let A := least R ρ θ.succ.succ.succ 2 1
  let B := least R ρ θ.succ.succ.succ 2 0
  have t := carry e reg
  rw [renReg] at t
  have w := Force.comp (Joint.push Δ A) (Joint.push (A :: Δ) B)
  have h := uniqueValues (σ:=ρ) (i:=1) (j:=0) (x:=2) (laws.map (Force.comp e w))
    (extra B (extra A t)) size (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have c := (h.inlineProof (extra A u)).inlineProof l
  apply c.impI.impI.allI.allI.allI.enlarge _ (by decide)
  simp only [price,P,Q,depth,AddSeed.entryDepth,K]
  exact of_decide_eq_true rfl

end Q5Bounds.Frontend.SetProof.CollectBounds
end
