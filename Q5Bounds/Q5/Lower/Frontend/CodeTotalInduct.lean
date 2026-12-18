import Q5Bounds.Q5.Lower.Frontend.CodeTotalStep

/-! # Closing one ground induction on levels -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Greatest.Permutation
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Force (Pf K get ap pad carry comp)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_ex depth_rename)
open Order.Compose (iffF)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {G T M x y z v w u a b p q : Fin n} {t : Target}
    {P Q R : HF.Formula n}
open Q5Bounds.Frontend.SetProof.Order (EqEnv extra)

namespace Total
open GraphKit.Orders (inLevelF dep_in)
open Order.Compose (Goal done Hit renIn)
open Order.Compose.Rank (Layer)
open Decide
variable {ν α β : Fin n}
open Order.Compose (inOfMem)

theorem Inputs.atStage (a : Inputs Γ t b M G T)
    (s : Stage Γ b M α) (prev : Pf Γ (previous G b α) 0) :
    Pf Γ (atLevel G α) (2^234+57) := by
  have i := Order.added (inLevelF 0 α.succ) Γ
  have h := carry i prev
  rw [renPrev] at h
  have u := (a.map i).step (s.map i) h (x:=0) (get List.mem_cons_self)
  exact (done u).imp.all ((atSize ..).trans (by decide))

theorem Inputs.induction (a : Inputs Γ t b M G T)
    (law : Order.closed n inductRule.sentence ∈ Γ) :
    Pf Γ (allLevels G b) (2^234+66) := by
  let R := previous G.succ b.succ 0
  let E := HF.Formula.mem (0 : Fin (n+1)) b.succ
  have i := comp (Order.added R Γ) (Force.addContext _ E)
  have z := a.map i
  have p := z.atStage (Stage.middle (α:=0) z.high (get List.mem_cons_self))
    (get (.tail _ List.mem_cons_self))
  refine inductAt (d:=2^234+65) law ?_
  refine (done p).imp.imp.all ?_
  have := prevSize G.succ b.succ 0
  have := atSize G.succ 0
  simp only [R,E,depth,Function.comp_apply,id]
  omega

theorem Inputs.top (a : Inputs Γ t b M G T)
    (law : Order.closed n inductRule.sentence ∈ Γ) :
    Pf Γ (atLevel G b) (2^234+69) := by
  have i := Force.addContext Γ (allLevels G b)
  have j := Force.addContext (allLevels G b :: Γ) (previous G b b)
  have z := a.map (comp i j)
  have p := z.atStage (Stage.top z.high) (get List.mem_cons_self)
  have h := topPrior (get (Γ:=allLevels G b :: Γ) (u:=allLevels G b) List.mem_cons_self)
  have k := (atSize G b).trans (show 72 ≤ 1000 by decide)
  have r := cite h ((prevSize ..).trans (by decide)) k p
  exact cite (a.induction law) ((allSize ..).trans (by decide)) k r

theorem result (h : CheckRank.Frame Γ b M) (a : Pf Γ (atLevel G b) (2^235))
    (l : Pf Γ (.mem x M) 0) : Pf Γ (ex (entry G.succ x.succ 0)) (2^235+51) := by
  have v := useAt (Hit.mk a ((atSize ..).trans (by decide))) (inOfMem h.lev l)
  refine Witness.use (Q:=ex (entry G.succ x.succ 0)) (e:=36) v ?_ ?_ ?_
  · have := valueSize G b x
    rw [value,depth_ex] at this
    omega
  · rw [depth_ex,entryDepth]; decide
  intro m Δ f i y u
  rw [Line.rename_ex,Graph.entryEq]
  refine Goal.witness y ?_ (by rw [depth_ex,entryDepth]; decide)
  rw [Graph.entryEq]
  exact done u.entryAt

end Total
end Q5Bounds.Frontend.SetProof.Greatest.Permutation
end
