import Q5Bounds.Q5.Lower.Frontend.CodeInitialReflect
import Q5Bounds.Q5.Lower.Frontend.CodeInitialCore
import Q5Bounds.Q5.Lower.Frontend.CodeInitialRawSection
import Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput

/-! # Localizing a purported first failure of dependent choice

Move the existential, reflect at the image of the first rank, and
move the *bounded* existential back. The parameter and the bounding
set follow the two known edges of the same graph.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CutoffCompactness ScopeCalculus MoveLive
open CodeInduction CodeInduction.Quot
open GraphKit
open SetArithmetic (rename two three)
open Force (Pf get ap pad carry)
open Measure.Pinned (registered binary)
open Source.Forcing.Realize.Critical
open Hierarchy.FirstHead (bad)
open private Initial.reflectExists Initial.unbounded
  from Q5Bounds.Q5.Lower.Frontend.CodeInitialReflect
open private Stored.grow from Q5Bounds.Q5.Lower.Frontend.ForcingGraphEdgeBackRow
open private activate from Q5Bounds.Q5.Lower.Frontend.ForcingGraphIndexClosedInput
variable {n : Nat} {Γ : List (HF.Formula n)} {E W R L Y κ l : Fin n}

open private Source.Forcing.Realize.Critical.sets
  from Q5Bounds.Q5.Lower.Frontend.GenericZFDCDepth

private theorem bound (B C : HF.Formula 2) (Q : HF.Formula 3) (P : HF.Formula 9)
    (b : depth B ≤ 430) (c : depth C ≤ 430) (q : depth Q ≤ 430) (h : depth P ≤ 450) :
    depth (ex <| ex <|
      andF (rename (two 0 3) B) <| andF (rename (two 1 3) C) <|
      ex <| ex <| ex <| ex <| ex <|
      andF (.mem 3 7) <| andF (.mem 4 7) <| andF (.mem 2 8) <| andF (.mem 0 5) <|
      andF (rename (three 1 2 2) Q) P : HF.Formula 2) ≤ 510 := by
  simp only [depth,depth_and,depth_ex,depth_rename]
  omega

theorem short : depth container ≤ 510 := by
  have s : depth Source.Forcing.Realize.Critical.failure ≤ 91 := by
    simp only [Source.Forcing.Realize.Critical.failure,depth,depth_and,depth_ex,depth_rename]
    decide +kernel
  obtain ⟨c,b⟩ := Source.Forcing.Realize.Critical.sets
  exact bound _ _ _ _ c b Checks.small
    ((forceDepth Source.Forcing.Realize.Critical.failure (0 : Fin 9) 5 6 (three 3 4 1)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 4 s) 86))

attribute [local irreducible] container

def testsAt (E : Fin n) : List (HF.Formula n) :=
  [registered E (.move (ex container)), registered E (.reflect container),
    registered E (.move (boundedBy container))]

private theorem test {t : Test} (i : t ∈ witnessTests container) : t ∈ standard requests :=
  inLift (.tail _ (List.mem_append_left _ i))

theorem paid : Stored.S scope seven (testsAt 0) (2^253+2^243) := by
  refine ⟨liveSeven,?_⟩
  intro p hp
  have s := short
  rw [Line.read_ambient]
  simp only [testsAt,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (moveAt (ex container) (by decide)
      (by rw [depth_ex]; omega) (test (.head _))))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (Stored.grow (reflectVia (P:=container)
      (s.trans (by decide)) (test (.tail _ (.head _))))))
  · rw [registered,Local.ambientRename]
    exact Stored.grow (activate (moveAt (boundedBy container) (by decide)
      (by simp only [boundedBy,depth_ex,depth_and,depth,depth_rename]; omega)
      (test (.tail _ (.tail _ (.head _))))))

theorem localize (c : Initial.Core Γ E W R L Y κ l)
    (inc : ∀ p ∈ testsAt E, p ∈ Γ) (src : Pf Γ (bad κ) 0) :
    Pf Γ (ex (andF (.mem 0 W.succ) (binary container 0 κ.succ))) 2100 := by
  change Pf Γ (Premise.atIndex (ex container) κ) 0 at src
  rw [Initial.unbounded] at src
  exact Initial.reflectExists short c.ranks.1 c.ranks.2.2 c.part.wr c.domain c.part.back
    (get (inc _ (.head _))) (get (inc _ (.tail _ (.head _))))
    (get (inc _ (.tail _ (.tail _ (.head _))))) src

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
