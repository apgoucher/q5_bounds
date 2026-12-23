import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionOpen
import Q5Bounds.Q5.Lower.Frontend.CodeInitialOrder

/-! # Exclusion in the seven-name graph context

Only the contradiction with one concrete, bounded failure is needed.
The local argument receives the graph at the actual witness assignment,
the first order law, and any additional paid inputs under that assignment.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit
open GraphKit.Premise (atIndex)
open Force (Pf K pad carry comp)
open Measure.Pinned (registered)
open Hierarchy.FirstHead (bad)
open Source.Forcing.Realize.Critical (container)
open private renameId from Q5Bounds.Q5.Lower.Frontend.CodeSetBlock

private theorem costs {n} (E : Fin n) (P : HF.Formula 2) (s : depth P ≤ 510)
    (p : HF.Formula n) (hp : p ∈ [registered E (.move (ex P)),registered E (.reflect P),
      registered E (.move (boundedBy P))]) : price p ≤ K := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  all_goals
    apply capGap
    rw [registered,depth_rename]
    apply (Clause.depth_law _).trans
    simp only [Clause.complexity,Clause.arity,boundedBy,depth_and,depth_ex,depth,depth_rename]
    omega

theorem priceTests {n} (E : Fin n) (p : HF.Formula n) (hp : p ∈ testsAt E) : price p ≤ K :=
  costs E container short p hp

open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

/-- Paid inputs that depend only on the graph name. Replacing the
other six names with the local representatives preserves such inputs. -/
def Stable (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {m} (f g : Fin 7 → Fin m), f 0 = g 0 → Φ.map (rename f) = Φ.map (rename g)

theorem Stable.append {Φ Ψ : List (HF.Formula 7)} (a : Stable Φ) (b : Stable Ψ) :
    Stable (Φ ++ Ψ) := by
  intro m f g h
  rw [List.map_append,List.map_append,a f g h,b f g h]

theorem closedSame {m} (f g : Fin 7 → Fin m) (s : HF.Formula 0) :
    rename f (Order.closed 7 s) = rename g (Order.closed 7 s) := by
  have eq : f ∘ (Fin.elim0 : Fin 0 → Fin 7) = g ∘ Fin.elim0 := funext fun i => i.elim0
  rw [Order.closed,Line.rename_comp,Line.rename_comp,eq]

theorem Stable.closedMap {α : Type} (rs : List α) (sentence : α → HF.Formula 0) :
    Stable (rs.map (fun r => Order.closed 7 (sentence r))) := by
  intro m f g _
  rw [List.map_map,List.map_map]
  exact congrArg (fun a => List.map a rs) (funext fun r => closedSame f g (sentence r))

theorem Stable.consClosed {Φ : List (HF.Formula 7)} (s : HF.Formula 0)
    (a : Stable Φ) : Stable (Order.closed 7 s :: Φ) := by
  intro m f g h
  rw [List.map_cons,List.map_cons,closedSame f g,a f g h]

theorem Stable.change {Φ : List (HF.Formula 7)} {m} {f g : Fin 7 → Fin m}
    {Ω : List (HF.Formula m)} (s : Stable Φ) (e : f 0 = g 0) (i : Force.extend f Φ Ω) :
    Force.extend g Φ Ω := by
  intro p h
  have z : rename g p ∈ Φ.map (rename g) := List.mem_map_of_mem h
  rw [← s f g e] at z
  obtain ⟨p',h',t⟩ := List.mem_map.mp z
  exact t ▸ i p' h'

theorem testsMap {n m} (f : Fin n → Fin m) (E : Fin n) :
    (testsAt E).map (rename f) = testsAt (f E) := by
  simp only [testsAt,List.map_cons,List.map_nil,registered,Line.rename_comp]
  rfl

def Challenge (Φ : List (HF.Formula 7)) : Prop :=
  ∀ {n} {Γ : List (HF.Formula n)} {f : Fin 7 → Fin n}, Force.extend f Φ Γ →
    Initial.Context Γ (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) →
    Pf Γ (atIndex Orders.both (f 5)) (2^241) →
    ∀ p t η r x C D T, LocalFailure Γ (f 1) (f 5) p t η r x C D T → Pf Γ .bot (2^251)

private theorem denyDepth {u : HF.Formula 7} (s : depth u ≤ 623) :
    depth (u.imp .bot) ≤ 750 := by
  rw [depth,depth]
  omega

private theorem denyAt {m d : Nat} {Ω : List (HF.Formula m)}
    (f : Fin 7 → Fin m) (p : HF.Formula 1)
    (h : Pf Ω ((atIndex p (f 5)).imp .bot) d) :
    Pf Ω (rename f ((atIndex p 5).imp .bot)) d := by
  change Pf Ω ((rename f (atIndex p 5)).imp .bot) d
  rw [renIndex]
  exact h

theorem pure {Θ Φ : List (HF.Formula 7)}
    (high : High Θ) (stable : Stable Φ) (body : Challenge Φ) :
    Pf (testsAt 0 ++ Φ ++ Θ) ((bad 5).imp .bot) (2^252) := by
  let Ξ := testsAt 0 ++ Φ ++ Θ
  have j : Force.extend id Θ Ξ := by
    intro p hp
    rw [renameId]
    exact List.mem_append_right _ hp
  have i : Force.extend id Φ Ξ := by
    intro p hp
    rw [renameId]
    exact List.mem_append_left _ (List.mem_append_right _ hp)
  have inc : ∀ p ∈ testsAt (0 : Fin 7), p ∈ Ξ :=
    fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  have short := denyDepth (Hierarchy.FirstHead.badDepth (5 : Fin 7))
  apply pad (high j (d:=max 2100 (2^251+342)+50) short ?_) (by decide)
  intro m Ω f h Y l c o
  have use : ∀ p ∈ testsAt (f 0), p ∈ Ω := by
    intro p hp
    rw [← testsMap f] at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact h q (inc q hq)
  let r : Fin 7 → Fin m := Fin.cases (f 0) (Fin.cases Y
    (Fin.cases (f 2) (Fin.cases (f 3) (SetArithmetic.three Y (f 5) l))))
  have more : Force.extend r Φ Ω := stable.change (f:=f) rfl (comp i h)
  apply denyAt f (ex container)
  refine eliminate (d:=2^251) c.toCore use ?_
  intro n Γ g t
  have ord := carry t o
  rw [renIndex] at ord
  exact body (comp more t) (c.map t) ord

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
