import Q5Bounds.Q5.Lower.Frontend.ForcingHeadSitePlan
import Q5Bounds.Q5.Lower.Frontend.ForcingRetainedOrder

/-! # Opening the five pairs of order witnesses from the retained graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private bounds from Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC
open private room from Q5Bounds.Q5.Lower.Frontend.ForcingBearingRead
namespace Five
variable {n d : Nat} {Γ : List (HF.Formula n)} {a : Fin 8 → Fin n}
  {Ω : List (HF.Formula 1)}

def add (Γ : List (HF.Formula n)) (x : Fin n) :=
  rename (three 0 1 x.succ.succ) orderBody :: Γ.map (rename (shiftSlots n 2))

theorem into (Γ : List (HF.Formula n)) (x : Fin n) :
    Force.extend (shiftSlots n 2) Γ (add Γ x) :=
  fun _ h => .tail _ (List.mem_map_of_mem h)

private theorem push (h : Pf Γ (rename a matrix) 0) (x : Fin n) :
    Pf (add Γ x) (rename (shiftSlots n 2 ∘ a) matrix) 0 := by
  rw [← Line.rename_comp]
  exact carry (into Γ x) h

private theorem takePair {v : HF.Formula n}
    (h : Pf Γ (rename a matrix) 0) (x : Fin 8) (lo : 1 ≤ x.val) (hi : x.val ≤ 6)
    (size : price v + 64 ≤ K)
    (body : Pf (add Γ (a x)) (rename (shiftSlots n 2) v) d) :
    Pf Γ v (max 256 (d+96)+3) := by
  let u := rename (three 0 1 (a x).succ.succ) orderBody
  have sm : depth (telescope n 2 u) ≤ 556 := by
    rw [telescopeDepth,show depth u = depth orderBody from depth_rename _ _]
    exact Nat.add_le_add_right bounds.1 _
  exact openBlock (n:=n) (m:=2) (u:=u) (v:=v)
    (orderAt h x lo hi) body (room sm (by decide)) size

def atU (Ω : List (HF.Formula 1)) := add (retained Ω) 2
def atLambda (Ω : List (HF.Formula 1)) := add (atU Ω) 5
def atA (Ω : List (HF.Formula 1)) := add (atLambda Ω) 8
def atV (Ω : List (HF.Formula 1)) := add (atA Ω) 11

/-- The first ten slots are the pairs for b, v, a, λ and u, each in
carrier then relation order. The last nine are the original graph and input. -/
def context (Ω : List (HF.Formula 1)) := add (atV Ω) 14

theorem extension (Ω : List (HF.Formula 1)) :
    Force.extend (shiftSlots 9 10) (retained Ω) (context Ω) :=
  Force.comp (into (retained Ω) 2) (Force.comp (into (atU Ω) 5)
    (Force.comp (into (atLambda Ω) 8) (Force.comp (into (atA Ω) 11) (into (atV Ω) 14))))

private theorem roomMap {m : Nat} {v : HF.Formula m} (sm : price v + 64 ≤ K)
    (f : Fin m → Fin n) : price (rename f v) + 64 ≤ K := by
  rw [price,depth_rename]
  exact sm

/-- Each pair costs 96 for the two existential rules and 3 for the cut. -/
theorem eliminate {v : HF.Formula 9} (sm : price v + 64 ≤ K)
    (body : Pf (context Ω) (rename (shiftSlots 9 10) v) d) :
    Pf (retained Ω) v (max 256 d + 495) := by
  have h : Pf (retained Ω) (rename Fin.castSucc matrix) 0 := get List.mem_cons_self
  have j := push h 2
  have k := push j 5
  have l := push k 8
  have m := push l 11
  have b := takePair m 6 (by decide) (by decide) (roomMap sm (shiftSlots 9 8))
    (d:=d) (by rw [Line.rename_comp]; exact body)
  have c := takePair l 5 (by decide) (by decide) (roomMap sm (shiftSlots 9 6))
    (d:=max 256 (d+96)+3) (by rw [Line.rename_comp]; exact b)
  have e := takePair k 4 (by decide) (by decide) (roomMap sm (shiftSlots 9 4))
    (d:=max 256 d+198) (by rw [Line.rename_comp]; exact pad c (by omega))
  have f := takePair j 3 (by decide) (by decide) (roomMap sm (shiftSlots 9 2))
    (d:=max 256 d+297) (by rw [Line.rename_comp]; exact pad e (by omega))
  exact pad (takePair h 2 (by decide) (by decide) sm f) (by omega)

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
