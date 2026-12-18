import Q5Bounds.Q5.Lower.Frontend.CodeSearchOpsSetup

/-! # Computing the actual ground output of an arithmetic graph at zero

These specializations take the graph as a proof in the verifier's
environment. They do not assume the output is a particular variable
or even distinct from either of the other two slots. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open Force Decide
open Decide.Numericity (CheckRules)
open GraphKit (depth depth_rename)
open SetArithmetic (rename two three)
open DecoderArithmetic.Values (Data rel renRel)
open GroundMatrix.Terms
open Atoms.EqLogic (eqAt)
open private CodeInduction.Line.rename_number from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {w : Site n} {p a b c x y z u : Fin n} {R : HF.Formula 3}
attribute [local irreducible] Force.tr checkAt

def law (R : HF.Formula 3) : HF.Formula 4 :=
  .imp (rel R 3 2 1) (.imp (rel R 3 2 0) (.eq 1 0))

def allUnique (R : HF.Formula 3) : HF.Formula 0 := .all (.all (.all (.all (law R))))

private theorem fromClosed {P : HF.Formula 0}
    (s : Iteration.Opening.Data Γ) (q : AddSeed.Pf Iteration.assumptions P d) :
    Pf Γ (Order.closed n P) d := by
  refine ((q.subst (Fin.elim0 : Fin 0 → Fin n)).weaken ?_).enlarge (by decide) le_rfl
  intro u h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  simp only [Iteration.assumptions,AddSeed.theory,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s.seed
  · exact s.sep
  · exact s.env.r
  · exact s.env.s
  · exact s.env.t
  · exact s.env.m
  · exact s.env.ext
  · exact s.env.pair

theorem commonValue {e : Nat} (s : Iteration.Opening.Data Γ) (small : depth R ≤ 200)
    (unique : AddSeed.Pf Iteration.assumptions (allUnique R) d)
    (u₀ : Pf Γ (rel R a b u) e) (out : Pf Γ (rel R a b c) T) :
    Pf Γ (.eq u c) (max (max (d+8) e) T+2) := by
  let ρ : Fin 4 → Fin n := Fin.cases c (three u b a)
  have j : price (law R) + 4*4 ≤ K := by
    simp only [price,law,rel,depth,depth_rename,K]
    omega
  have q := Deriv.specialiseBlock (n:=0) (m:=4) (ρ:=Fin.elim0) (p:=law R)
    (fromClosed s unique) ρ (fun i => i.elim0) j
  rw [law,rename,rename,renRel,renRel,rename] at q
  have h : Pf Γ ((rel R a b u).imp ((rel R a b c).imp (.eq u c))) (d+8) := q
  exact pad (ap (ap h u₀) out) (by omega)

def start (R : HF.Formula 3) (j : Fin 2) : HF.Formula 2 :=
  (number 1).imp ((empty 0).imp (rel R 1 0 j))

private theorem beginAt (s : AddSeed.Env Γ) (small : depth R ≤ 200) (j : Fin 2)
    (seed : AddSeed.Pf AddSeed.theory (.all (.all (start R j))) 820)
    (num : Pf Γ (number a) T) (z₀ : Pf Γ (empty b) 0) :
    Pf Γ (rel R a b (two b a j)) (T+2) := by
  have h := DecoderArithmetic.Unpair.seedLaw s seed
  have j₀ : price (start R j) + 4*2 ≤ AddSeed.K := by
    have e : depth (empty (0 : Fin 2)) ≤ 10 := by decide
    have k : depth (number (1 : Fin 2)) ≤ 100 := by decide
    simp only [start,price,depth,rel,depth_rename,AddSeed.K,Addition.cap]
    omega
  have u := Deriv.specialiseBlock (n:=0) (m:=2) (ρ:=Fin.elim0)
    (p:=start R j) h (two b a) (fun i => i.elim0) j₀
  rw [start,rename,CodeInduction.Line.rename_number,rename,renRel] at u
  have t : Pf Γ ((number a).imp ((empty b).imp (rel R a b (two b a j)))) 824 :=
    u.enlarge (by decide) le_rfl
  exact pad (ap (ap t num) z₀) (by decide)

theorem zeroAdd (s : Iteration.Opening.Data Γ)
    (num : Pf Γ (number a) T) (z₀ : Pf Γ (empty b) 0)
    (out : Pf Γ (rel symbols.add a b c) T) : Pf Γ (.eq a c) (T+4) := by
  have h := DecoderArithmetic.Values.addSize
  have l := beginAt s.env h 1 AddSeed.add.initial num z₀
  exact pad (commonValue s h (Iteration.pureAdd Iteration.addNext) l out) (by decide)

theorem zeroMul (s : Iteration.Opening.Data Γ)
    (num : Pf Γ (number a) T) (z₀ : Pf Γ (empty b) 0)
    (out : Pf Γ (rel symbols.mul a b c) T) : Pf Γ (.eq b c) (T+4) := by
  have h := DecoderArithmetic.Values.mulSize
  have l := beginAt s.env h 0 AddSeed.multiply.initial num z₀
  exact pad (commonValue s h ForcedUnique.productProof l out) (by decide)

end Q5Bounds.Frontend.SetProof.Search.Reflection.Operation.Forward
end
