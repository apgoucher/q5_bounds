import Q5Bounds.Q5.Lower.Frontend.CodeAddSeedPair

/-! # A functional graph containing the specified entry -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddSeed
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact seedF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}

def single (x y : Fin n) : HF.Formula n :=
  ex (andF (entry 0 x.succ y.succ) (functional 0))

theorem entryDepth (a b c : Fin n) : depth (entry a b c) = 24 := rfl

theorem functionalDepth (g : Fin n) : depth (functional g) = 29 := by
  simp only [functional,depth,entryDepth]
  rfl

theorem fullDepth (a b c : Fin n) : depth (andF (entry a b c) (functional a)) = 32 := by
  rw [depth_and, entryDepth, functionalDepth]
  rfl

private theorem singleRoom (x y : Fin n) : price (single x y) + 64 ≤ K := by
  rw [price,single,depth_ex,fullDepth]
  decide

private theorem Env.put {g : Fin n} (h : Env Γ)
    (u : Pf Γ (ordered x y w) 0) (i : Pf Γ (doubleton w w g) 48) :
    Pf Γ (andF (entry g x y) (functional g)) 568 := by
  have hit := h.rightMem i
  have data : Pf Γ (entry g x y) 116 := by
    unfold entry
    exact Deriv.exI w (u.andI hit (of_decide_eq_true rfl)) (of_decide_eq_true rfl)
  exact data.andI (h.singleFunctional i) (by rw [price, fullDepth]; decide)

private theorem Env.pack (h : Env Γ) (u : Pf Γ (ordered x y w) 0) :
    Pf Γ (single x y) 628 := by
  let q := doubleton w.succ w.succ 0
  let Θ := q :: Γ.map (rename Fin.succ)
  have i : Pf Θ q 48 := get List.mem_cons_self
  have j : Pf Θ (ordered x.succ y.succ w.succ) 0 := raise q u
  have full := (h.next q).put j i
  have room : price (single x y) ≤ K := (Nat.le_add_right _ _).trans (singleRoom x y)
  exact (make h.pair w w).exE (q:=single x y)
    (Deriv.exFresh (p:=andF (entry 0 x.succ y.succ) (functional 0)) full room)
    (of_decide_eq_true rfl) (singleRoom x y)

theorem Env.oneEntry (h : Env Γ) (x y : Fin n) : Pf Γ (single x y) 688 := by
  let p := ordered x.succ y.succ 0
  have body := (h.next p).pack (x:=x.succ) (y:=y.succ) (w:=0) (get List.mem_cons_self)
  exact pad ((makePairs h.pair x y).exE (q:=single x y) body
    (of_decide_eq_true rfl) (singleRoom x y)) (by decide)

end Q5Bounds.Frontend.SetProof.AddSeed
end
