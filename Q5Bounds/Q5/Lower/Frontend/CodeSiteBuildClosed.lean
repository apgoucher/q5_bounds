import Q5Bounds.Q5.Lower.Frontend.CodeSiteBuildPair

/-! # Recovering the additional fields of the decoder's closed region
The omega witness contains every number. Three uses of the doubleton
lemma give the particular Kuratowski pair required by the term table.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Construct.Bounds
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_and depth_ex depth_rename)
open Strong (Pf K get extra carry fit room pad ap)
open Row.Unary.Lookup (powerLaw contains)
open Row.Rejection.Trail.Native (casesAt)
open Superhuge (subset both)
open private Line.rename_and Line.rename_comp Line.rename_number Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Line.downF Line.powersF Line.commonF Line.omegaF
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {U x y z a b c p w : Fin n} {P : HF.Formula n}
open private Strong.omegaPart from Q5Bounds.Q5.Lower.Frontend.CodeStrongAgreement
open private AddSeed.introduce AddSeed.step
  from Q5Bounds.Q5.Lower.Frontend.CodeAddSeedPair
open HistoryAgreement.Graph (within pairClosure)

open DecoderLookup (orderedDepth numberDepth)

private theorem db (x y z : Fin n) : depth (doubleton x y z) = 7 := rfl

private theorem dbP (x y : Fin n) : price (ex (doubleton x.succ y.succ 0)) + 64 ≤ K :=
  room (by rw [depth_ex,db]; decide)

private theorem withinP (U x y : Fin n) : price (within U x y) + 64 ≤ K :=
  room (by rw [within,depth_ex,depth_and,orderedDepth,depth]; decide)

private theorem omegaSize (U : Fin n) :
    depth (Strong.omegaBody (0 : Fin (n+1)) U.succ) ≤ 120 := by
  have h : depth (rename (fun _ => U) Line.omegaF) ≤ 123 := by
    rw [depth_rename]; decide +kernel
  rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and,depth_ex] at h
  exact Nat.le_of_add_le_add_right h

private theorem liveNumber (A : Region Γ U) (j : Pf Γ (number x) 0) :
    Pf Γ (.mem x U) 128 := by
  let B := Strong.omegaBody (0 : Fin (n+1)) U.succ
  have w : Pf Γ (ex B) 72 := by
    have h := Strong.omegaPart A.proof
    rw [Line.omegaF,Line.rename_ex,Line.rename_and,Line.rename_and] at h
    exact h
  have y : Pf (B :: Γ.map (rename Fin.succ)) B 0 := get List.mem_cons_self
  let Δ := B :: Γ.map (rename Fin.succ)
  have s : depth B ≤ 120 := omegaSize U
  have sy : price B ≤ K := fit (s.trans (by decide))
  have m : Pf Δ (.mem 0 U.succ) 24 := y.left sy
  have r : Pf Δ (Strong.numbers 0) 48 := (y.right sy).right (fit (by
    rw [show B = andF (.mem 0 U.succ) (andF (AddAdvance.induct 0) (Strong.numbers 0)) from rfl,depth_and] at s
    omega))
  have h : Pf Δ (both (.mem x.succ 0) (number x.succ)) 50 :=
    (r.allE x.succ).enlarge (max_le le_rfl (fit (by simp only [depth,both,depth_and,numberDepth]; decide))) le_rfl
  have p : Pf Δ (.imp (number x.succ) (.mem x.succ 0)) 74 := h.right (fit (by simp only [depth_and,depth,numberDepth]; decide))
  have l : Pf Δ (number x.succ) 0 := Strong.raise B j
  have t := ap p l
  have z := down (x:=x.succ) (a:=0) (A.map (Strong.bind Γ B)) m t
  exact pad (w.exE (q:=.mem x U) z (room (by rw [depth_ex]; omega))
    (of_decide_eq_true rfl)) (by decide)

private theorem doubletonAgain (A : Region Γ U) (b : Pf Γ (doubleton x y z) 0)
    (hx : Pf Γ (.mem x U) 2050) (hy : Pf Γ (.mem y U) 2050) :
    Pf Γ (.mem z U) 6150 := by
  let X := HF.Formula.mem x U
  let Y := HF.Formula.mem y U
  have e := Force.comp (Force.addContext Γ X) (Force.addContext (X :: Γ) Y)
  have k := doubletonLive (x:=x) (y:=y) (z:=z) (A.map e)
    (extra _ (extra _ b)) (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  exact (k.inlineProof (extra X hy)).inlineProof hx

private theorem pair (A : Region Γ U) (h : Order.pairLaw n ∈ Γ)
    (hx : Pf Γ (.mem x U) 0) (hy : Pf Γ (.mem y U) 0) :
    Pf Γ (within U x y) 6330 := by
  let a := doubleton x.succ x.succ 0
  let Δ := a :: Γ.map (rename Fin.succ)
  let b := doubleton x.succ.succ y.succ.succ 0
  let Ξ := b :: Δ.map (rename Fin.succ)
  let c : HF.Formula (n+3) := doubleton 2 1 0
  let Θ := c :: Ξ.map (rename Fin.succ)
  have h' : Order.pairLaw (n+1) ∈ Δ := AddSeed.step h
  have h'' : Order.pairLaw (n+2) ∈ Ξ := AddSeed.step h'
  have e := Force.comp (Force.comp (Strong.bind Γ a) (Strong.bind Δ b)) (Strong.bind Ξ c)
  let i := x.succ.succ.succ
  let j := y.succ.succ.succ
  have l : Pf Θ (.mem i U.succ.succ.succ) 2000 := pad (carry e hx) (by decide)
  have r : Pf Θ (.mem j U.succ.succ.succ) 2000 := pad (carry e hy) (by decide)
  have C : Region Θ U.succ.succ.succ := A.map e
  have z := doubletonLive (x:=i) (y:=i) (z:=2) C (get (.tail _ (.tail _ List.mem_cons_self))) l l
  have v := doubletonLive (x:=i) (y:=j) (z:=1) C (get (.tail _ List.mem_cons_self)) l r
  have live := doubletonAgain (x:=2) (y:=1) (z:=0) C (get List.mem_cons_self) z v
  have t : Pf Θ (ordered i j 0) 72 :=
    (AddSeed.introduce (Γ:=Θ) i j 2 1 0 (.tail _ (.tail _ List.mem_cons_self))
      (.tail _ List.mem_cons_self) List.mem_cons_self).enlarge (by decide) le_rfl
  have u := (live.andI t (fit (by rw [depth_and,orderedDepth,depth]; decide))).exFresh
    (fit (by rw [depth_ex,depth_and,orderedDepth,depth]; decide))
  have g : Pf Ξ (within U.succ.succ x.succ.succ y.succ.succ) 6234 :=
    ((AddSeed.make h'' 1 0).enlarge (show AddSeed.K ≤ K from by decide) le_rfl).exE (q:=within U.succ.succ x.succ.succ y.succ.succ) u
      (dbP _ _) (withinP _ _ _)
  have k : Pf Δ (within U.succ x.succ y.succ) 6282 :=
    ((AddSeed.make h' x.succ y.succ).enlarge (show AddSeed.K ≤ K from by decide) le_rfl).exE (q:=within U.succ x.succ y.succ) g
      (dbP _ _) (withinP _ _ _)
  exact ((AddSeed.make h x x).enlarge (show AddSeed.K ≤ K from by decide) le_rfl).exE (q:=within U x y) k
    (dbP _ _) (withinP _ _ _)

theorem closed (A : Region Γ U) (h : Order.pairLaw n ∈ Γ) :
    Pf Γ (rename (fun _ => U) Line.closedF) 6400 := by
  have n : Pf Γ (.all (.imp (number 0) (.mem 0 U.succ))) 134 := by
    have y := liveNumber (x:=0) (A.map (Strong.bind Γ (number 0))) (get List.mem_cons_self)
    exact (y.impI.allI (Δ:=Γ)).enlarge (by
      simp only [max_le_iff,le_refl,price,depth,numberDepth,K]; decide) le_rfl
  have p : Pf Γ (pairClosure U) 6342 := by
    let X := HF.Formula.mem 0 U.succ
    let Y := HF.Formula.mem 0 U.succ.succ
    let Δ := X :: Γ.map (rename Fin.succ)
    have e := Force.comp (Strong.bind Γ X) (Strong.bind Δ Y)
    have k := pair (x:=1) (y:=0) (A.map e) (AddSeed.step (AddSeed.step h))
      (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
    exact ((k.impI.allI (Δ:=Δ)).impI.allI (Δ:=Γ)).enlarge (by
      simp only [max_le_iff,le_refl,price,depth,within,depth_ex,depth_and,orderedDepth,K]
      exact of_decide_eq_true rfl) le_rfl
  have q : depth (rename (fun _ => U) Line.closedF) ≤ 950 := by
    rw [depth_rename]; decide +kernel
  rw [Line.closedF,Line.rename_and,Line.rename_and] at q ⊢
  have f := fit (q.trans (by decide))
  refine pad (A.proof.andI ?_ f) (by decide : max 0 6366 + 24 ≤ 6400)
  exact n.andI p (fit (by simp only [depth_and,depth,numberDepth,pairClosure,within,depth_ex,orderedDepth]; decide))

end Q5Bounds.Frontend.SetProof.Prepared.Construct.Bounds
end
