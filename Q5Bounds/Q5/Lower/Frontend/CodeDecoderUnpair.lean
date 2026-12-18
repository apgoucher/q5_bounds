import Q5Bounds.Q5.Lower.Frontend.CodeSetSupply
import Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairCut

/-! # The decoder split from one Separation instance and a successor proof -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Source.Forcing.Arithmetic (prodF)
open Source.Forcing.Arithmetic.Test (pairF)
open SetArithmetic (rename three)
open GraphKit (depth depth_and depth_rename depth_ex)
open AddSeed
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {i j x y z t u X B : Fin n} {p q : HF.Formula n}

open AddAdvance (induct)
open Iteration (starts closed existsNext zeroMem stepMem)

private theorem Cut.begins (a : Cut Γ X B d) : Pf Γ (starts B) (d+189) := by
  let p := zeroMem X.succ 0
  have b := (a.next p).zero (i:=0) (get List.mem_cons_self)
  have t : Pf Γ (starts X) 24 := a.domain.left (of_decide_eq_true rfl)
  exact pad (Deriv.exE (p:=p) (q:=starts B) t b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.moves (a : Cut Γ X B d) (m : Pf Γ (.mem i B) 0) :
    Pf Γ (existsNext B i) (d+189) := by
  have h : Pf Γ (closed X) 24 := a.domain.right (of_decide_eq_true rfl)
  have f : Pf Γ ((HF.Formula.mem i X).imp (existsNext X i)) 26 :=
    (h.allE i).enlarge (of_decide_eq_true rfl) le_rfl
  have t := ap f ((a.read m).left (partPrice ..))
  let p := stepMem X.succ i.succ 0
  have b := (a.next p).stepAt (i:=i.succ) (j:=0) (AddSeed.raise p m) (get List.mem_cons_self)
  exact pad (Deriv.exE (p:=p) (q:=existsNext B i) t b
    (of_decide_eq_true rfl) (of_decide_eq_true rfl)) (by omega)

private theorem Cut.inductiveProof (a : Cut Γ X B d) : Pf Γ (induct B) (d+219) := by
  have c := (a.next (.mem 0 B.succ)).moves (i:=0) (get List.mem_cons_self)
  have f : Pf Γ (closed B) (d+195) := c.impI.allI.enlarge (of_decide_eq_true rfl) le_rfl
  exact pad (a.begins.andI f (of_decide_eq_true rfl)) (by omega)

private theorem Cut.result (a : Cut Γ X B d) (m : Pf Γ (number z) 0) :
    Pf Γ (hit z) (d+245) := by
  have f : Pf Γ ((induct B).imp (.mem z B)) 2 :=
    (m.allE B).enlarge (of_decide_eq_true rfl) le_rfl
  have h := ap f a.inductiveProof
  have r := ap ((a.atRow z).left (rowPrice ..)) h
  exact pad (r.right (partPrice ..)) (by omega)

theorem atNumber (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (sep : Order.closed n separation ∈ Γ)
    (b : Pf Γ (Order.closed n first) d) (s : Pf Γ (Order.closed n nextF) d)
    (m : Pf Γ (number z) 0) : Pf Γ (hit z) (d+341) := by
  let p := induct (0 : Fin (n+1))
  let q := subsetLaw (1 : Fin (n+2)) 0
  let Δ := p :: Γ.map (rename Fin.succ)
  let Θ := q :: Δ.map (rename Fin.succ)
  have x : Pf Δ p 0 := get List.mem_cons_self
  have t := atSet (Γ:=Δ) (.tail _ (freshLaw sep)) 0
  have c : Cut Θ 1 0 d :=
    ⟨get List.mem_cons_self,AddSeed.raise q x,raiseClosed q (raiseClosed p b),
      raiseClosed q (raiseClosed p s)⟩
  have h := c.result (z:=z.succ.succ) (AddSeed.raise q (AddSeed.raise p m))
  have zf : Pf Θ (rename Fin.succ (hit z.succ)) (d+245) := by
    rw [renameHit]
    exact h
  have l := Deriv.exE (p:=q) (q:=hit z.succ) t zf
    (by change price (subset (0 : Fin (n+1))) + 64 ≤ K; rw [price,subDepth]; decide)
    (by rw [price,hitDepth]; decide)
  have r : Pf Γ (ex p) 0 := get seed
  have zl : Pf Δ (rename Fin.succ (hit z)) (max 10 (d+245) + 48) := by
    rw [renameHit]
    exact l
  exact pad (Deriv.exE (p:=p) (q:=hit z) r zl
    (of_decide_eq_true rfl) (by rw [price,hitDepth]; decide)) (by omega)

theorem byInduction (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (sep : Order.closed n separation ∈ Γ)
    (b : Pf Γ (Order.closed n first) d) (s : Pf Γ (Order.closed n nextF) d) :
    Pf Γ (Order.closed n unpair) (d+347) := by
  let p := number (0 : Fin (n+1))
  have t := atNumber (Γ:=p :: Γ.map (rename Fin.succ)) (z:=0) (.tail _ (freshLaw seed))
    (.tail _ (freshLaw sep)) (raiseClosed p b) (raiseClosed p s) (get List.mem_cons_self)
  change Pf Γ (rename Fin.elim0 (.all (.imp (number 0) (hit 0)))) (d+347)
  rw [rename,rename,renameHit]
  apply t.impI.allI.enlarge _ le_rfl
  simp only [p,price,depth,hitDepth]
  exact of_decide_eq_true rfl

/-- Both arithmetic seeds are proved in the same set environment. -/
theorem seedLaw {v : HF.Formula 0} (E : Env Γ) (a : Pf AddSeed.theory v 820) :
    Pf Γ (Order.closed n v) 820 := by
  apply (a.subst (Fin.elim0 : Fin 0 → Fin n)).weaken
  intro u h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  simp only [AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact E.r
  · exact E.s
  · exact E.t
  · exact E.m
  · exact E.ext
  · exact E.pair

theorem firstFromSets (E : Env Γ) : Pf Γ (Order.closed n first) 1158 := by
  let a := Order.closed n GroundMatrix.Terms.Addition.seedF
  let b := Order.closed n GroundMatrix.Terms.Multiplication.seedF
  have u := beginAt ((E.push a).push b) (.tail _ List.mem_cons_self) List.mem_cons_self
  apply u.supplyAll (e:=820) le_rfl
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact seedLaw E AddSeed.multiply.initial
  rcases List.mem_cons.mp hp with rfl | hp
  · exact seedLaw E AddSeed.add.initial
  exact get hp

/-- The remaining arithmetic premise is the successor computation.
    In particular no seed or uniqueness laws for the two graphs are
    required as extra hypotheses of the parser. -/
theorem split (E : Env Γ) (seed : Order.closed n NumberSetup.seed ∈ Γ)
    (sep : Order.closed n separation ∈ Γ)
    (step : Pf Γ (Order.closed n nextF) (2^224)) : Closed Γ unpair :=
  (byInduction (d:=2^224) seed sep (pad (firstFromSets E) (by decide)) step).enlarge
    (by decide) (by decide)

theorem forParser {Λ : List (HF.Formula 1)} (E : Env Λ)
    (seed : closedAtInput NumberSetup.seed ∈ Λ)
    (sep : closedAtInput separation ∈ Λ)
    (step : Pf Λ (closedAtInput nextF) (2^224)) :
    Closed (Prepared.inputs Λ) unpair :=
  Deriv.weaken (Θ:=Prepared.inputs Λ) (split E seed sep step) (fun _ h => .tail _ (.tail _ h))

end Q5Bounds.Frontend.SetProof.DecoderArithmetic.Unpair
end
