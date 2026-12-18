import Q5Bounds.Q5.Lower.Frontend.CodeAddAdvanceSteps

/-! # An update of a functional graph

The graph law here is independent of arithmetic. It asks only that a
functional graph can be updated at one key while preserving entries at
other keys. It does not assume a number or an iteration predicate.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.AddAdvance
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename)
open GraphKit (depth depth_rename depth_and depth_ex)
open GroundMatrix.Terms.Addition (cap Fact advanceF)
variable {n d e : Nat} {Γ : List (HF.Formula n)} {x y z u v w : Fin n} {p q : HF.Formula n}
open AddSeed
variable {a b c g h i j t : Fin n} {r : HF.Formula n}

def patched (g v w h : Fin n) :=
  andF (functional h) (andF (entry h v w) (retain g h v))

def patch (g v w : Fin n) := ex (patched g.succ v.succ w.succ 0)

def patchF : HF.Formula 0 := .all (.all (.all (.imp (functional 2) (patch 2 1 0))))

theorem patchedDepth (g v w h : Fin n) : depth (patched g v w h) = 34 := by
  simp only [patched, depth_and, functionalDepth, entryDepth, retainDepth]
  rfl

theorem patchDepth (g v w : Fin n) : depth (patch g v w) = 37 := by
  rw [patch, depth_ex, patchedDepth]

structure Basis (Γ : List (HF.Formula n)) : Prop where
  env : Env Γ
  reg : Order.closed n noCycle ∈ Γ
  update : Order.closed n patchF ∈ Γ

theorem Basis.push (k : Basis Γ) (p : HF.Formula n) : Basis (p :: Γ) :=
  ⟨k.env.push p, .tail _ k.reg, .tail _ k.update⟩

theorem Basis.fresh (k : Basis Γ) : Basis (Γ.map (rename Fin.succ)) :=
  ⟨k.env.fresh, List.mem_map_of_mem (f:=rename Fin.succ) k.reg,
    List.mem_map_of_mem (f:=rename Fin.succ) k.update⟩

theorem Basis.next (k : Basis Γ) (p : HF.Formula (n+1)) :
    Basis (p :: Γ.map (rename Fin.succ)) := k.fresh.push p

theorem Basis.make (k : Basis Γ) (f : Pf Γ (functional g) 120)
    (v w : Fin n) : Pf Γ (patch g v w) 121 := by
  have z : Pf Γ (.all (.all (.all (.imp (functional 2) (patch 2 1 0))))) 0 := get k.update
  have b : Pf Γ (.imp (functional g) (patch g v w)) 6 := by
    apply (((z.allE g).allE v).allE w).enlarge _ le_rfl
    simp only [price, depth_rename, depth, functionalDepth, patchDepth, K, cap]
    decide
  exact ap b f

structure Parts (Γ : List (HF.Formula n)) (g h y v w : Fin n) : Prop where
  keep : Keep Γ g h y v
  func : Pf Γ (functional h) 24
  last : Pf Γ (entry h v w) 48

theorem Basis.parts (k : Basis Γ) (s : Pf Γ (successor y v) 256)
    (p : Pf Γ (patched g v w h) 0) : Parts Γ g h y v w := by
  have a : price (patched g v w h) ≤ K := by rw [price,patchedDepth]; decide
  have b : price (andF (entry h v w) (retain g h v)) ≤ K := by
    rw [price, depth_and, entryDepth, retainDepth]
    decide
  have t := p.right a
  exact ⟨⟨k.env,k.reg,selfMember k.env s,pad (t.right b) (by decide)⟩,
    p.left a,t.left b⟩

end Q5Bounds.Frontend.SetProof.AddAdvance
end
